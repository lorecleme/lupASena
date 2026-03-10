%* JL: 42/50

See comments below
*%

% lupASena: Yavuz and Lorenzo.

% Problem 5a: AL System Description for the Block World domain.

% Part 5(a): Extended AL System Description for Heavy/Light Blocks
%
% Sorts:
% lightblock(X), heavyblock(X) are sub-sorts of block(X).
%
% Causal Laws:
%
% For Light Blocks (Single Arm):
% pickup(X, B, A) causes holding(X, A) if lightblock(X)
% pickup(X, B, A) causes -on(X, B) if lightblock(X), B != t
% pickup(X, B, A) causes -onTable(X) if lightblock(X), B = t
% pickup(X, B, A) causes -clear(X) if lightblock(X)
% pickup(X, B, A) causes clear(B) if lightblock(X), B != t
%
% putdown(X, B, A) causes on(X, B) if lightblock(X), B != t
% putdown(X, B, A) causes onTable(X) if lightblock(X), B = t
% putdown(X, B, A) causes -holding(X, A) if lightblock(X)
% putdown(X, B, A) causes clear(X) if lightblock(X)
% putdown(X, B, A) causes -clear(B) if lightblock(X), B != t
%
% For Heavy Blocks (Simultaneous Execution):
% pickup(X, B, A1), pickup(X, B, A2) causes holding(X, A1), holding(X, A2) if heavyblock(X), A1 != A2
% pickup(X, B, A1), pickup(X, B, A2) causes -on(X, B) if heavyblock(X), B != t, A1 != A2
% pickup(X, B, A1), pickup(X, B, A2) causes -onTable(X) if heavyblock(X), B = t, A1 != A2
% pickup(X, B, A1), pickup(X, B, A2) causes -clear(X) if heavyblock(X), A1 != A2
% pickup(X, B, A1), pickup(X, B, A2) causes clear(B) if heavyblock(X), B != t, A1 != A2
%
% putdown(X, B, A1), putdown(X, B, A2) causes on(X, B) if heavyblock(X), B != t, A1 != A2
% putdown(X, B, A1), putdown(X, B, A2) causes onTable(X) if heavyblock(X), B = t, A1 != A2
% putdown(X, B, A1), putdown(X, B, A2) causes -holding(X, A1), -holding(X, A2) if heavyblock(X), A1 != A2
% putdown(X, B, A1), putdown(X, B, A2) causes clear(X) if heavyblock(X), A1 != A2
% putdown(X, B, A1), putdown(X, B, A2) causes -clear(B) if heavyblock(X), B != t, A1 != A2
%
% Executability Conditions:
%
% impossible pickup(X, B, A) if -clear(X)
% impossible pickup(X, B, A) if -on(X, B)
% impossible pickup(X, B, A) if holding(Y, A)
% impossible putdown(X, B, A) if -holding(X, A)
% impossible putdown(X, B, A) if -clear(B), B != t
%
% Constraints on Concurrency:
% impossible pickup(X, B, A), pickup(Y, C, A) if X != Y
% (One arm cannot pick up two different blocks)

%JL: in addition to the previous missing constraints, a new constraint is needed: 3 different arms cannot pickup a block

% Problem 5b: Method for translating the extended AL system description into ASP.


%   General rule to convert extended causal law schemes to ASP 
% 
%   Each law of the form "causes / if" is translated as:
%   
%   holds(fluent(X, A0, ... , Am), T+1) :- occurs(a(X, l, a), T), h(p0, T), . . . , h(pm, T), lightblock(X), step(T) 
%   holds(fluent(X, A0, ... , Am), T+1) :- occurs(a(X, t, A1), T), occurs(a(X, t, A2), T), h(p0, T), . . . , h(pm, T), heavyblock(X), arm(A1), arm(A2), A1 != A2, step(T) 
%   
%   to cover both light and heavy blocks.
%
%
%



% types

% For this exercise we have two kinds of block, heavy and light. We can define them as follows:


block(X) :- lightblock(X).
block(X) :- heavyblock(X).
heavyblock(a). lightblock(b). lightblock(d). lightblock(c).

location(X) :- block(X).

location(t). 


#const num_arms = 3.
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

% Causal laws HEAVY BLOCKS/LIGHT BLOCKS ---- NEW LOGIC ADDED
% Putdown effects

%
%   General rule to convert extended causal law schemes to ASP 
% 
%   Each law of the form "causes / if" is translated as:
%   
%   holds(fluent(X, A0, ... , Am), T+1) :- occurs(a(X, l, a), T), h(p0, T), . . . , h(pm, T), lightblock(X), step(T) 
%   holds(fluent(X, A0, ... , Am), T+1) :- occurs(a(X, t, A1), T), occurs(a(X, t, A2), T), h(p0, T), . . . , h(pm, T), heavyblock(X), arm(A1), arm(A2), A1 != A2, step(T) 
%   
%   to cover both light and heavy blocks.
%
%
%
%
holds(onTable(X), T+1) :- % like before but it must be a light block, otherwise the putdown does not succeed    
    occurs(putdown(X, t, A), T), 
    lightblock(X), % new condition added
    arm(A), 
    step(T).

holds(onTable(X), T+1) :- % case for heavy blocks
    occurs(putdown(X, t, A1), T), 
    occurs(putdown(X, t, A2), T), 
    heavyblock(X), % new condition added
    arm(A1),
    arm(A2),
    A1 != A2, % making sure arms are different
    step(T).

holds(on(X, B), T+1) :- % lightblock case.
    occurs(putdown(X, B, A), T), 
    lightblock(X), % new condition added
    block(B), 
    arm(A), 
    step(T).

holds(on(X, B), T+1) :- % heavyblock case.
    occurs(putdown(X, B, A1), T), 
    occurs(putdown(X, B, A2), T), 
    heavyblock(X), % new condition added
    block(B), 
    arm(A1),
    arm(A2),
    A1 != A2,
    step(T).


holds(clear(X), T+1) :- % lightblock case, like before but with the new condition for light blocks
    occurs(putdown(X, B, A), T), 
    lightblock(X), % new condition added
    location(B), 
    arm(A), 
    step(T).


holds(clear(X), T+1) :- % heavyblock case.
    occurs(putdown(X, B, A1), T), 
    occurs(putdown(X, B, A2), T),
    heavyblock(X), % new condition added
    location(B), 
    arm(A1),
    arm(A2),
    A1 != A2,
    step(T).

-holds(holding(X, A), T+1) :- %lightblock
    occurs(putdown(X, B, A), T), 
    lightblock(X), % new condition added
    location(B), 
    arm(A), 
    step(T).


-holds(holding(X, A1), T+1) :- %heavyblock
    occurs(putdown(X, B, A1), T), 
    occurs(putdown(X, B, A2), T),
    heavyblock(X), % new condition added
    location(B), 
    arm(A1),
    arm(A2),
    A1 != A2,
    step(T).

-holds(clear(B), T+1) :- % adding lightblock condition to the old rule
    occurs(putdown(X, B, A), T), 
    block(B), 
    lightblock(X), % new condition added
    arm(A), 
    step(T).

-holds(clear(B), T+1) :- % heavyblock
    occurs(putdown(X, B, A1), T), 
    occurs(putdown(X, B, A2), T),
    block(B), 
    heavyblock(X), % new condition added
    arm(A1),
    arm(A2),
    A1 != A2,
    step(T).

% Pickup effects
holds(holding(X, A1), T+1) :- % at t+1, 
    occurs(pickup(X, B, A1), T), % first arm picks up the block,
    occurs(pickup(X, B, A2), T), % second arm picks up the block at the same time,
    heavyblock(X), % ensuring that the block is heavy,
    location(B), %location typical
    arm(A1), % defining the first arm,
    arm(A2), % defining the second arm,
    A1 != A2, % ensuring that the two arms are different
    step(T). %happens at step before


holds(holding(X, A1), T+1) :- % at t+1, 
    occurs(pickup(X, B, A1), T), % first arm picks up the block,
    lightblock(X), % ensuring that the block is heavy,
    location(B), %location typical
    arm(A1), % defining the first arm,
    step(T). %happens at step before

-holds(onTable(X), T+1) :- %basically like before but it must be a light block, otherwise the pickup does not succeed
    occurs(pickup(X, t, A), T), 
    lightblock(X), % new condition added
    arm(A), 
    step(T).

-holds(onTable(X), T+1) :- %new rule in case theres a heavyweight block
    occurs(pickup(X, t, A1), T), 
    occurs(pickup(X, t, A2), T), 
    heavyblock(X), % new condition added
    arm(A1), 
    arm(A2),
    A1 != A2,
    step(T).

-holds(on(X, B), T+1) :- %old rule modified with the new condition for light blocks
    occurs(pickup(X, B, A), T), 
    lightblock(X), %new condition added
    block(B), % needed for the on(X, B) fluent
    arm(A), 
    step(T).

-holds(on(X, B), T+1) :- %new rule for heavy blocks
    occurs(pickup(X, B, A1), T), 
    occurs(pickup(X, B, A2), T), 
    heavyblock(X), % new condition added
    block(B), % needed for the on(X, B) fluent
    arm(A2),
    arm(A1),
    A1 != A2, 
    step(T).
  
-holds(clear(X), T+1) :- %make sure that it is clear JUST if there is one arm involved and it was a light block!
    occurs(pickup(X, B, A), T), 
    location(B), 
    lightblock(X), % new condition added
    arm(A), 
    step(T).

-holds(clear(X), T+1) :- % If it was a heavy block, then it means that two arms were involved
    occurs(pickup(X, B, A1), T), 
    occurs(pickup(X, B, A2), T), 
    location(B), 
    heavyblock(X), % new condition added
    arm(A1),
    arm(A2),
    A1 != A2, 
    step(T).

holds(clear(B), T+1) :- % old rule modified with the new condition for light blocks
    occurs(pickup(X, B, A), T), 
    lightblock(X), % new condition added
    block(B), 
    arm(A), 
    step(T).


holds(clear(B), T+1) :- % new rule for heavy blocks, like before.
    occurs(pickup(X, B, A1), T), 
    occurs(pickup(X, B, A2), T), 
    heavyblock(X), % new condition added
    block(B), 
    arm(A1),
    arm(A2),
    A1 != A2,
    step(T).


% State constraints - static causal laws
% Indirect effects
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
%JL: this next constraint is good but not listed in your domain description
:- occurs(putdown(X, B, A), T), occurs(putdown(X, C, A), T), block(X), location(B), location(C), step(T), arm(A), B != C.

% added constraint for a lightblock, only one arm can pick it! because one is enough
% DELETED THIS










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
#const s=4.
step(0..s).
% Inertial fluents that are true in initial state

holds(onTable(a),0).
holds(clear(a),0).
holds(onTable(c),0).
holds(on(b,c),0).
holds(on(d,b),0).
holds(clear(d),0).


% Setting the initial state 0


-holds(F,0) :- fluent(inertial,F), not holds(F,0).


% Execute an action at each step until a goal has been found
1{occurs(A,T):action(A)}num_arms :- step(T), not goal_upto(T).

% Goal ex5 - 

goal(T) :- holds(above(c,a),T), holds(above(b,a),T), holds(on(d,a),T).



goal_upto(T) :- step(T), goal(T1), T1<=T.

success :- goal(T).
:- not success. 

#show occurs/2.
#show holds(F):holds(F,T),goal(T).
% #show holds(F):holds(F,T),goal(T).