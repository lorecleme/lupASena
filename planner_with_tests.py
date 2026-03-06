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
# ============================================================================
# EXAMPLE USAGE
# ============================================================================
"""

if __name__ == "__main__":
    # Initial state: A on C, C on table, B on table
    initial = frozenset({
    ('on', 'A', 'C'),
    ('on', 'C', 'table'),
    ('on', 'B', 'table'),
    ('clear', 'A'),
    ('clear', 'B'),
    ('clear', 'table')
    })

    # Goal: B on A, C on B (tower A->B->C)
    goal = frozenset({
    ('on', 'B', 'A'),
    ('on', 'C', 'B')
    })

    print("\n=== A* with h_max ===")
    a_star_hmax_time_start = time.perf_counter()
    plan, nodes = astar(initial, goal, h_max)
    a_star_h_max_elapsed_time = (time.perf_counter() - a_star_hmax_time_start) * 1000
    print(f"Plan: {plan}")
    print(f"Nodes opened: {nodes}")
    print(f"Elapsed time: {a_star_h_max_elapsed_time:.6f} ms")



    print("\n=== A* with h_FF ===")
    a_star_hff_time_start = time.perf_counter()
    plan, nodes = astar(initial, goal, lambda s, g: h_ff(s, g, False))
    a_star_hff_elapsed_time = (time.perf_counter() - a_star_hff_time_start) * 1000

    print(f"Plan: {plan}")
    print(f"Nodes opened: {nodes}")
    print(f"Elapsed time: {a_star_hff_elapsed_time:.6f} ms")



    print("\n=== h_FF with relaxed plan ===")
    hff_relaxed_time_start = time.perf_counter()
    h_value, relaxed_plan = h_ff(initial, goal, True)
    hff_relaxed_elapsed_time = time.perf_counter() - hff_relaxed_time_start

    print(f"h_FF value: {h_value}")
    print(f"Relaxed plan: {relaxed_plan}")
    print(f"Elapsed time: {hff_relaxed_elapsed_time:.6f} ms")


    print("\n=== Trial-based LRTA* with h_max ===")
    lrta_with_hmax_start = time.perf_counter()
    plan, total_visited, trial = trial_based_lrta_star(
    initial, goal, h_max,
    max_trials=5,
    max_steps_per_trial=20
    )
    lrta_with_hmax_elapsed_time = (time.perf_counter() - lrta_with_hmax_start) * 1000



    if trial > 0:
        print(f"Goal reached on trial {trial}")
        print(f"Plan length: {len(plan)}")
        print(f"Plan: {plan}")
        print(f"Total unique states visited (all trials): {total_visited}")
        print(f"Elapsed time: {hff_relaxed_elapsed_time:.6f} ms\n\n")

    else:
        print("Failed after {max_trials} trials")
        print(f"Total unique states visited: {total_visited}")
        print("\n=== Trial-based LRTA* with h_FF ===\n")
        plan, total_visited, trial = trial_based_lrta_star(
                                    initial, goal,
                                    lambda s, g: h_ff(s, g, False),
                                    max_trials=5,
                                    max_steps_per_trial=20
                                    )
        print(f"Trial: {trial}, Plan length: {len(plan)}, States visited: {total_visited}")

"""
import random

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

# ── n-block instances ───────────────────────────────────────────────────────
num_blocks = 4
initial_5_1, goal_5_1 = generate_instance(num_blocks, seed=15)
initial_5_2, goal_5_2 = generate_instance(num_blocks, seed=10)
initial_5_3, goal_5_3 = generate_instance(num_blocks, seed=5)


instances = [
    (f"{num_blocks}-blocks instance 1", initial_5_1, goal_5_1),
    (f"{num_blocks}-blocks instance 2", initial_5_2, goal_5_2),
    (f"{num_blocks}-blocks instance 3", initial_5_3, goal_5_3),
]

with open("results.txt", "a") as f:
    for name, initial, goal in instances:
        f.write(f"\n{'='*60}\n")
        f.write(f"Instance: {name}\n")
        f.write(f"{'='*60}\n")
        
        # A* with h_max
        start = time.perf_counter()
        plan, nodes = astar(initial, goal, h_max)
        elapsed = (time.perf_counter() - start) * 1000

        f.write(f"  A* (h_max): plan_len={len(plan)}, nodes={nodes}, time={elapsed:.2f}ms\n")
        #f.write(f"  Plan: {plan}\n\n")
        print(f"  A* (h_max): plan_len={len(plan)}, nodes={nodes}, time={elapsed:.2f}ms")
        print(f"  Plan: {plan}")
        
        # A* with h_ff
        start = time.perf_counter()
        plan, nodes = astar(initial, goal, h_ff)
        elapsed = (time.perf_counter() - start) * 1000

        f.write(f"  A* (h_ff): plan_len={len(plan)}, nodes={nodes}, time={elapsed:.2f}ms\n")
        #f.write(f"  Plan: {plan}\n\n")
        print(f"  A* (h_ff): plan_len={len(plan)}, nodes={nodes}, time={elapsed:.2f}ms")
        print(f"  Plan: {plan}")
        
        # h_ff with relaxed plan
        start = time.perf_counter()
        h_val, relaxed_plan = h_ff(initial, goal, return_relaxed_plan=True)
        elapsed = (time.perf_counter() - start) * 1000

        f.write(f"  h_ff (relaxed): h={h_val}, relaxed_plan_len={len(relaxed_plan)}, time={elapsed:.2f}ms\n")
        f.write(f"  Relaxed plan: {relaxed_plan}\n")

        print(f"  h_ff (relaxed): h={h_val}, relaxed_plan_len={len(relaxed_plan)}, time={elapsed:.2f}ms")
        print(f"  Relaxed plan: {relaxed_plan}")
        
        # LRTA* with h_max
        print("\n=== Trial-based LRTA* with h_max ===")
        lrta_with_hmax_start = time.perf_counter()
        plan, total_visited, trial = trial_based_lrta_star(
        initial, goal, h_max,
        max_trials=5,
        max_steps_per_trial=20
        )
        lrta_with_hmax_elapsed_time = (time.perf_counter() - lrta_with_hmax_start) * 1000



        if trial > 0:
            print(f" Goal reached on trial {trial}")
            print(f"Plan length: {len(plan)}")
            print(f"Plan: {plan}")
            print(f"Total unique states visited (all trials): {total_visited}")
        else:
            print("Failed after {max_trials} trials")
            print(f"Total unique states visited: {total_visited}")

        print("\n=== Trial-based LRTA* with h_max ===\n")

        plan, total_visited, trial = trial_based_lrta_star(
                                    initial, goal,
                                    lambda s, g: h_ff(s, g, False),
                                    max_trials=5,
                                    max_steps_per_trial=20
                                    )
        print(f"Trial: {trial}, Plan length: {len(plan)}, States visited: {total_visited}")
        
