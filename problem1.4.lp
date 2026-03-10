%* JL: 38/50

See comments below
*%

% lupASena: Yavuz and Lorenzo.

% Problem 4a: AL System Description for the Block World domain.

% Sorts:  
% block(X)
% location(X) if block(X)

% Actions:
% pickup(X, B, A) - Arm A picks up block X from location B
% putdown(X, B, A) - Arm A puts down block X onto location B

% Causal Laws:
% pickup(X, B, A) causes holding(X, A)
% pickup(X, B, A) causes -on(X, B) if B != t
% pickup(X, B, A) causes -onTable(X) if B = t
% pickup(X, B, A) causes -clear(X)
% pickup(X, B, A) causes clear(B) if B != t

% putdown(X, B, A) causes on(X, B) if B != t
% putdown(X, B, A) causes onTable(X) if B = t
% putdown(X, B, A) causes -holding(X, A)
% putdown(X, B, A) causes clear(X)
% putdown(X, B, A) causes -clear(B) if B != t

%JL: state constraints are IF conditions, no CAUSE
% State Constraints:
% holding(X, A) causes holdingAnyBlock(A)
% -holdingAnyBlock(A) causes handEmpty(A)
%JL: above?

% Executability Conditions:
% impossible pickup(X, B, A) if -clear(X)
% impossible pickup(X, B, A) if -on(X, B) (or -onTable(X))
% impossible pickup(X, B, A) if holding(Y, A)
% impossible putdown(X, B, A) if -holding(X, A)
% impossible putdown(X, B, A) if -clear(B) where B != t

%JL: there are several other exec conditions missing
% Concurrent Execution Constraints:
% impossible pickup(X1, Y1, A), pickup(X2, Y2, A) if X1 != X2
% (Stating that an arm cannot pick up two different blocks at the same time)



% Problem 4b.

% types
block(a). block(b). block(c).
location(t). 
location(X) :- block(X).
#const num_arms = 2.
arm(1..num_arms).


% Fluents
fluent(defined,above(X,Y)) :- block(X),block(Y).		% 2^3x2^3=64 possibilities
fluent(defined,holdingAnyBlock).		% 1 possibility
fluent(defined,handEmpty(A)) :- arm(A).		% 2 possibility
fluent(inertial,clear(X)) :- block(X).		% 2^3=8 possibilities
fluent(inertial,onTable(X)) :- block(X).		% 2^3=8 pos
fluent(inertial,on(X, Y)) :- block(X), block(Y).	% 2^(3+3)=64 pos
fluent(inertial,holding(X, A)) :- block(X), arm(A).     % 2^3^2=16 pos



% All actions
%% 'putdown with two arguments'
action(putdown(X, B, A)) :- block(X), location(B), arm(A), X != B.

%% 'pickup with two arguments'
action(pickup(X, B, A)) :- block(X), location(B), arm(A), X != B.


% States are indexed by their trajectory position

% Causal laws (direct effects of the actions)
% Putdown effects
holds(onTable(X), T+1) :- occurs(putdown(X, t, A), T), arm(A), step(T).
holds(on(X, B), T+1) :- occurs(putdown(X, B, A), T), block(B), arm(A), step(T).
holds(clear(X), T+1) :- occurs(putdown(X, B, A), T), location(B), arm(A), step(T).
-holds(holding(X, A), T+1) :- occurs(putdown(X, B, A), T), location(B), arm(A), step(T).
-holds(clear(B), T+1) :- occurs(putdown(X, B, A), T), block(B), arm(A), step(T).

% Pickup effects
holds(holding(X, A), T+1) :- occurs(pickup(X, B, A), T), location(B), arm(A), step(T).
-holds(onTable(X), T+1) :- occurs(pickup(X, t, A), T), arm(A), step(T).
-holds(on(X, B), T+1) :- occurs(pickup(X, B, A), T), block(B), arm(A), step(T).
-holds(clear(X), T+1) :- occurs(pickup(X, B, A), T), location(B), arm(A), step(T).
holds(clear(B), T+1) :- occurs(pickup(X, B, A), T), block(B), arm(A), step(T).


% State constraints - static causal laws
% Indirect effects
%JL: you're missing the argument A in holdingAnyBlock
holds(holdingAnyBlock, T) :- holds(holding(X, A), T), block(X), arm(A), step(T).
holds(handEmpty(A), T) :- -holds(holdingAnyBlock, T), arm(A), step(T).

holds(above(X,Y), T) :- holds(on(X, Y), T), step(T).
holds(above(X,Y), T) :- holds(on(X, Z), T), holds(above(Z, Y), T), block(Z), step(T).

-holds(clear(Y), T) :- holds(on(X, Y), T), block(X), block(Y), step(T).

% Executability conditions laws
% to discard answer sets where preconditions are not met by the action

% Putdown preconditions
-occurs(putdown(X, B, A), T) :- -holds(holding(X, A), T), block(X), location(B), arm(A), step(T).
-occurs(putdown(X, B, A), T) :- -holds(clear(B), T), block(B), block(X), arm(A), step(T).

% Pickup preconditions
-occurs(pickup(X, B, A), T) :- -holds(clear(X), T), block(X), location(B), arm(A), step(T).
-occurs(pickup(X, t, A), T) :- -holds(onTable(X), T), block(X), arm(A), step(T).
-occurs(pickup(X, B, A), T) :- -holds(on(X, B), T), block(X), block(B), arm(A), step(T).
-occurs(pickup(X, B, A), T) :- holds(holding(Y, A), T), block(Y), block(X), location(B), arm(A), step(T).

% Stating that an arm cannot pick up two different blocks at the same time
:- occurs(pickup(Y, C, A), T), occurs(pickup(X, B, A), T), block(X), block(Y), location(B), location(C), step(T), arm(A), X != Y.

% Inertia axioms
holds(F, T+1) :- holds(F, T), not -holds(F, T+1), fluent(inertial,F), step(T).
-holds(F,T+1) :- fluent(inertial,F), -holds(F,T), not holds(F,T+1), step(T).

% Consistency enfoced by clingo
% :- occurs(A,T), -occurs(A,T), action(A).
% :- holds(F,T), -holds(F,T).

% CWA defined fluents
-holds(F,T+1) :- fluent(defined,F), not holds(F,T), not holds(F,T+1), step(T).

% CWA for action execution
-occurs(A,T) :- action(A), not occurs(A,T), step(T).

% Planning module
#const s=3.
step(0..s).
% Inertial fluents that are true in initial state
initial(on(b, c)). initial(onTable(c)). initial(onTable(a)).
initial(clear(b)). initial(clear(a)). 
% Setting the initial state 0
holds(F, 0) :- initial(F).
% Completing the set
-holds(F,0) :- fluent(inertial,F), not holds(F,0).

% Execute an action at each step until a goal has been found
1{occurs(A,T):action(A)}num_arms :- step(T), not goal_upto(T).

% Goal 1
goal(T) :- holds(onTable(c),T), holds(on(a, c), T), holds(on(b, a),T).

% Goal 3
%goal(T) :- holds(onTable(a),T), holds(onTable(b),T), holds(onTable(c),T).

% Goal 2
% goal(T) :- holds(above(b,a),T).

% Goal 3
% goal(T) :- -holds(onTable(c),T), step(T).

goal_upto(T) :- step(T), goal(T1), T1<=T.

success :- goal(T).
:- not success. 

#show occurs/2.
%#show holds(F):holds(F,T),goal(T).
% #show holds(F):holds(F,T),goal(T).