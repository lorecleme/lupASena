import time
import statistics
import random
# ============================================================================
# python
from typing import Callable, Union
import time
# Type definitions
State = frozenset # Set of propositions: ('on', 'A', 'B'), ('clear', 'C'), etc.
Goal = frozenset # Set of goal propositions that must be true
Action = tuple # ('move', block, to, from) e.g., ('move', 'A', 'B', 'table')
# ============================================================================



# ============================================================================
# CORE PLANNING FUNCTIONS
# ============================================================================
def astar(initial_state, goal, heuristic):
    import heapq

    nodes_opened = 0
    start_h = heuristic(initial_state, goal)
    if start_h == float('inf'):
        return [], 0

    # node_store[idx] = (state, parent_idx, action)
    node_store = [(initial_state, -1, None)]
    open_list = [(start_h, 0, 0)]  # (f, g, idx)
    nodes_opened = 1

    closed = set()
    best_g = {initial_state: 0}

    while open_list:
        f, g, idx = heapq.heappop(open_list)
        state, parent_idx, action = node_store[idx]

        if state in closed:
            continue
        closed.add(state)

        if goal.issubset(state):
            path = []
            cur = idx
            while node_store[cur][2] is not None:
                path.append(node_store[cur][2])
                cur = node_store[cur][1]
            path.reverse()
            return path, nodes_opened

        on_pairs = []
        clear_set = set()
        for p in state:
            if p[0] == 'on':
                on_pairs.append((p[1], p[2]))
            elif p[0] == 'clear':
                clear_set.add(p[1])

        new_g = g + 1

        for (x, z) in on_pairs:
            if x not in clear_set:
                continue
            for y in clear_set:
                if y == x or y == z:
                    continue

                # Delta-based frozenset construction (no full copy)
                remove = {('on', x, z)}
                add = {('on', x, y)}
                if y != 'table':
                    remove.add(('clear', y))
                if z != 'table':
                    add.add(('clear', z))
                new_state = (state - remove) | add

                if new_state in closed:
                    continue
                if best_g.get(new_state, float('inf')) <= new_g:
                    continue

                h = heuristic(new_state, goal)
                if h == float('inf'):
                    continue

                best_g[new_state] = new_g
                node_idx = len(node_store)
                node_store.append((new_state, idx, ('move', x, y, z)))
                heapq.heappush(open_list, (new_g + h, new_g, node_idx))
                nodes_opened += 1

    return [], nodes_opened

def trial_based_lrta_star(initial_state: State,
    goal: Goal,
    heuristic: Callable[[State, Goal], float],
    max_trials: int = 10,
    max_steps_per_trial: int = 100) -> tuple[list[Action], int, int]:

    # Initialize V once before all trials
    V = {}
    def get_v(state):
        if state not in V:
            V[state] = heuristic(state, goal)
        return V[state]

    total_visited = set()
    
    for trial in range(1, max_trials + 1):
        state = initial_state
        path = []
        
        for _ in range(max_steps_per_trial):
            total_visited.add(state)
            
            if goal.issubset(state):
                return path, len(total_visited), trial
            
            # Generate successors inline
            on_pairs = {(p[1], p[2]) for p in state if p[0] == 'on'}
            clear_set = {p[1] for p in state if p[0] == 'clear'}
            
            best_action = None
            best_successor = None
            best_value = float('inf')
            
            for (x, z) in on_pairs:
                if x not in clear_set:
                    continue
                for y in clear_set:
                    if y == x or y == z:
                        continue
                    
                    # Apply move(x, y, z) inline
                    new_state = set(state)
                    new_state.discard(('on', x, z))
                    if y != 'table':
                        new_state.discard(('clear', y))
                    new_state.add(('on', x, y))
                    if z != 'table':
                        new_state.add(('clear', z))
                    new_state = frozenset(new_state)
                    
                    val = 1 + get_v(new_state)  # cost 1 + V(successor)
                    if val < best_value:
                        best_value = val
                        best_action = ('move', x, y, z)
                        best_successor = new_state
            
            if best_action is None:
                break  # no applicable actions
            
            # LRTA* update: V(s) <- max(V(s), best_value)
            V[state] = max(get_v(state), best_value)
            
            path.append(best_action)
            state = best_successor
        
        # Check if goal reached at end of steps
        total_visited.add(state)
        if goal.issubset(state):
            return path, len(total_visited), trial
    
    return [], len(total_visited), 0

# ============================================================================
# HEURISTIC FUNCTIONS
# ============================================================================
def h_max(state: State, goal: Goal) -> float:
    prop_first_layer = {}
    current_props = set(state)

    for p in current_props:
        prop_first_layer[p] = 0

    # Early exit
    if goal.issubset(prop_first_layer):
        return max(prop_first_layer[g] for g in goal)

    for layer in range(1, 1001):
        on_pairs = []
        clear_set = set()
        for p in current_props:
            if p[0] == 'on':
                on_pairs.append((p[1], p[2]))
            elif p[0] == 'clear':
                clear_set.add(p[1])

        new_props = []
        for (x, z) in on_pairs:
            if x not in clear_set:
                continue
            for y in clear_set:
                if y == x or y == z:
                    continue
                # 'on' effect
                prop = ('on', x, y)
                if prop not in prop_first_layer:
                    prop_first_layer[prop] = layer
                    new_props.append(prop)
                # 'clear' effect — only if not table
                if z != 'table':
                    prop = ('clear', z)
                    if prop not in prop_first_layer:
                        prop_first_layer[prop] = layer
                        new_props.append(prop)

        if not new_props:
            return float('inf')

        current_props.update(new_props)

        if goal.issubset(prop_first_layer):
            return max(prop_first_layer[g] for g in goal)

    return float('inf')

def h_ff(state: State, goal: Goal, return_relaxed_plan: bool = False):
    """
    Compute h_FF in a single forward pass + deque-based backward extraction.
    """
    from collections import deque

    # ------------------------------------------------------------------ #
    # 1. Single-pass relaxed planning graph                               #
    # ------------------------------------------------------------------ #
    prop_first_layer: dict = {}
    achiever: dict = {}
    current_props = set(state)

    for p in current_props:
        prop_first_layer[p] = 0
        achiever[p] = None

    if goal.issubset(prop_first_layer):
        if return_relaxed_plan:
            return 0, []
        return 0

    for layer in range(1, 1001):
        # Build fluent index once per layer (list, not set — faster to build)
        on_pairs = []
        clear_set = set()
        for p in current_props:
            if p[0] == 'on':
                on_pairs.append((p[1], p[2]))
            elif p[0] == 'clear':
                clear_set.add(p[1])

        new_props = []
        for (x, z) in on_pairs:
            if x not in clear_set:
                continue
            for y in clear_set:
                if y == x or y == z:
                    continue
                action = ('move', x, y, z)
                # Effects (relaxed — no deletes)
                effects = [('on', x, y)]
                if z != 'table':
                    effects.append(('clear', z))
                for prop in effects:
                    if prop not in prop_first_layer:
                        prop_first_layer[prop] = layer
                        achiever[prop] = action
                        new_props.append(prop)

        if not new_props:
            if return_relaxed_plan:
                return float('inf'), []
            return float('inf')

        current_props.update(new_props)

        if goal.issubset(prop_first_layer):
            break
    else:
        if return_relaxed_plan:
            return float('inf'), []
        return float('inf')

    # ------------------------------------------------------------------ #
    # 2. Backward extraction — deque replaces list.pop(0)                 #
    # ------------------------------------------------------------------ #
    plan_set: set = set()
    relaxed_plan: list = []
    visited_goals: set = set()

    # Seed queue deepest-layer goals first
    queue = deque(sorted(goal, key=lambda g: prop_first_layer.get(g, 0), reverse=True))

    while queue:
        g = queue.popleft()           # O(1) vs O(n) for list.pop(0)
        if g in visited_goals:
            continue
        visited_goals.add(g)

        act = achiever.get(g)
        if act is None:
            continue  # satisfied in initial state

        if act not in plan_set:
            plan_set.add(act)
            relaxed_plan.append(act)

            _, x, y, z = act
            for p in (('on', x, z), ('clear', x), ('clear', y)):
                if p not in visited_goals:
                    queue.append(p)

    h = len(relaxed_plan)
    if return_relaxed_plan:
        return h, relaxed_plan
    return h


def generate_instance(n_blocks, seed=None):
    """Generate a random block world instance with n blocks."""
    if seed is not None:
        random.seed(seed)
    
    blocks = [chr(65 + i) if i < 26 else f'B{i}' for i in range(n_blocks)]
    
    # Build random stacks for initial state
    fluents = set()
    remaining = blocks[:]
    random.shuffle(remaining)
    
    stacks = []
    while remaining:
        stack_size = random.randint(1, max(1, len(remaining) // 2))
        stack = remaining[:stack_size]
        remaining = remaining[stack_size:]
        stacks.append(stack)
    
    for stack in stacks:
        fluents.add(('on', stack[0], 'table'))
        for i in range(1, len(stack)):
            fluents.add(('on', stack[i], stack[i-1]))
        fluents.add(('clear', stack[-1]))  # top of stack is clear
    
    fluents.add(('clear', 'table'))
    initial = frozenset(fluents)
    
    # Build random goal stacks
    goal_fluents = set()
    goal_blocks = blocks[:]
    random.shuffle(goal_blocks)
    
    # Split into 2-3 goal stacks
    n_stacks = random.randint(2, 3)
    goal_stacks = []
    size = n_blocks // n_stacks
    for i in range(n_stacks):
        if i == n_stacks - 1:
            goal_stacks.append(goal_blocks[i*size:])
        else:
            goal_stacks.append(goal_blocks[i*size:(i+1)*size])
    
    for stack in goal_stacks:
        goal_fluents.add(('on', stack[0], 'table'))
        for i in range(1, len(stack)):
            goal_fluents.add(('on', stack[i], stack[i-1]))
        goal_fluents.add(('clear', stack[-1]))  # include clear fluent in goal
    
    goal = frozenset(goal_fluents)
    return initial, goal


block_sizes = [3, 4, 5, 6, 7, 8]
num_instances = 10

with open("results.txt", "w") as f:

    for num_blocks in block_sizes:

        times_hmax = []
        times_hff = []

        print(f"\n{'='*60}")
        print(f"{num_blocks} BLOCKS")
        print(f"{'='*60}")

        for i in range(num_instances):

            seed = i + 1
            initial, goal = generate_instance(num_blocks, seed=seed)

            # --- A* with h_max ---
            start = time.perf_counter()
            astar(initial, goal, h_max)
            elapsed_hmax = (time.perf_counter() - start) * 1000
            times_hmax.append(elapsed_hmax)

            # --- A* with h_ff ---
            start = time.perf_counter()
            astar(initial, goal, h_ff)
            elapsed_hff = (time.perf_counter() - start) * 1000
            times_hff.append(elapsed_hff)

            print(
                f"Instance {i+1:2d} | "
                f"h_max: {elapsed_hmax:10.2f} ms | "
                f"h_ff: {elapsed_hff:8.2f} ms"
            )

        avg_hmax = statistics.mean(times_hmax)
        avg_hff = statistics.mean(times_hff)

        f.write(f"\n{'='*60}\n")
        f.write(f"{num_blocks} BLOCKS (Average of {num_instances} instances)\n")
        f.write(f"{'='*60}\n")
        f.write(f"A* (h_max) avg time: {avg_hmax:.2f} ms\n")
        f.write(f"A* (h_ff)  avg time: {avg_hff:.2f} ms\n")

        print("\nAverage:")
        print(f"A* (h_max): {avg_hmax:.2f} ms")
        print(f"A* (h_ff):  {avg_hff:.2f} ms")