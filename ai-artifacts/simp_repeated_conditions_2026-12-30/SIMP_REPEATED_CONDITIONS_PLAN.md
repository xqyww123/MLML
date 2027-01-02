# The simplifier proves a condition once in a call: plan

Feature: generic_mksimps (`contrib/generic_mksimps`, branch `Isabelle2026/generic_mksimps`). State: committed
on 2027-01-01 on the feature's branch (5616736), with the tests and the README section; merged into extended_cong
(1647e11), search_visibility (b123bb9) and concept (09cefac); not yet in dev_patches and daily.
Probes, the prototype and the review are in `ai-artifacts/simp_repeated_conditions_2026-12-30/` (not committed):
`proto.ML` and the tests `t_*.ML`; the review of 2026-12-30 in `review/` (`verdict.md`, `debate.md`), its probes `rv_*`;
two reports of Fable agents (`fable_assumptions_report.md`, `review/fable_C8_report.md`) with probes `fa_*`, `fb_*`.

## 1. The problem

A conditional rewrite rule is applied after its conditions are proved, each by a call of the simplifier of its own, one
level deeper (`rewritec`, `solve_all_tac`). Nothing remembers a condition. So:

- A condition that is asked while it is being proved is proved again, down to `simp_depth_limit` (40). Where the proof
  asks for it twice at each level, that is 2^40. The rule `x ∈ {y ∈ A. P y} ⟹ x ∈ A` does so: 1,023 conditions at
  limit 10 (0.36 s), no end at the default.
- A condition that failed is tried again wherever it comes up. The absorption laws of an ideal with `a ∈ carrier`
  as first premise take over 10 s on a false goal with 12 factors.
- A condition that was proved is proved again wherever it comes up: under each premise of a goal, each level of
  bounded quantifiers, each branch.

Stock Isabelle2026 has all three. `simp_loop_detection` does not cover them: it looks at the rewrite steps of one call.
Real cases: `ai-artifacts/holc_A1_2026-12-16/flt_plan_research/rules12/` (reports 03, 04, 08, 12). Proofs that work
today reach the limit this way too: in a replay of AFP `MFOTL_Monitor/Table` and HOL-Algebra `Congruence`, `Order`
a condition was asked while being proved 4,013 times.

## 2. What exists

- HOL4 (`simpLib`) does not solve a condition that is on the stack of conditions being solved ("looping - cut"; the
  stack is limited to 4) and keeps nothing for conditions; its `Cache.sml` keeps successes and failures by context
  for decision procedures. ACL2 has the ancestors check, and its rw-cache keeps failed hypotheses; it is cleared for
  each literal and records nothing under a backchain limit.
- On 2026-12-15 the owner agreed (「赞同你的建议」) not to cut recursion through conditions in the loop detection
  (`EXTENDED_CONG_LOOP_DETECTION_PLAN.md`, section 5, item 6). The way left open there, a switch of its own, is this plan.
- The concept package has rules for the same recursion in its search (section 2 of
  `ai-artifacts/concept_B4_recursion_2026-12-25/PLAN_BACKTRACKING_2026-12-29.md`). Rules 1, 2 and 3 are taken
  over (4.3, 4.4). Rule 4 is taken with its effect, applied when a failure is looked up (4.4). Rule 5 (what was proved
  always answers) is taken for theorems (4.5).
- extended_cong keeps answers for the conditions of its own rules within one call (`prove_condition`): theorems
  wherever their locally assumed hypotheses are assumed, failures by the set of assumed propositions and the depth.
  It stays (6.1); 4.5 follows its rule for theorems.

## 3. The principle and what it assumes

**A further hypothesis never makes a condition unprovable** (the owner, 2026-12-31: 「多一条假设总是对 condition
solving 有益的，不考虑因为多了一条假设而 condition solving 反而无法被证明的混沌情况。只要并行稳定即可」). So, under one
simpset, a theorem answers wherever its hypotheses are in force, and a failure, or a condition being proved, answers for
the same condition under the same or fewer hypotheses. With the option off the code is today's. With it on, a
simplification gives today's result under these assumptions, with the exceptions they name:

1. **Functions answer alike.** Within one outermost call, a function that the simplifier was given (simproc, congproc,
   solver, subgoaler, looper, mksimps function or handler, the term order), called twice on the same arguments,
   answers the second time as the first. Two contexts count as the same arguments also if they differ in the simp
   depth, in the conditions being proved, in the counters of `Simp_Steps` and `Simp_Visits`, in the option
   `simp_trace`, in context data other than the simpset and the options, and by a renaming of the variables that the
   simplifier made for binders which keeps their order.
   - The rules that a mksimps function makes from a hypothesis do not depend on the solver lists of its context
     (4.2, point 1: the solver lists are the one part that changes without a new number).
   - In mutual mode, what a mksimps handler did to the context for a premise `P` is visible while `P` itself is
     rewritten, where `P` is not among the hypotheses. Pitfall (7) of `add_mksimps_handler` already forbids code to
     use it there, and code that keeps it answers alike. A handler that changes a part of the simpset or an option
     for `P` (takes a procedure out) cannot keep it; with one, a failure from that place answers where the part is as
     before (the implementation's probe `impl/extra.txt`: proved with the option off, open with it on).
   - This is stronger than what the loop detection assumes, which claims nothing once a procedure has given a rule.
     That restriction cannot be taken over: HOL's own simprocs give rules while ordinary conditions are proved.
   - Code that changes other context data and then simplifies uses `reset_simp_depth`.
   - A simproc with a state breaks it: one that fires once, or one with a budget (with theorems kept a budget never
     runs down, and a simplification that ends today does not end). Such code puts the option off (6.3).
2. **The depth limit.** Where `simp_depth_limit` refuses no rule today, the result is the same. Where it does, the
   result can be another one, also if today's is the same at every limit: today the innermost level refuses every
   conditional rule, here only the rule whose condition recurs is refused. A proof found at the default limit can be
   lost (`rv_tests_11`; `t_sem.ML`, "Q b known, through 6"). The way to the result can also be longer, up to not
   ending: the rules after the recurring one are tried with all the depth left, where today they are met first at
   the innermost level, which refuses them (`rr_fail_7`: 41 conditions today at limit 40, no end here; the same
   rules without the one that leads back do not end today either). Such a proof, or such a quick one, exists only
   because the limit refused a rule; the general design assumption of `CLAUDE.md` lets a design ignore that. If the
   trial of section 9 finds a real proof of either kind, the question comes back to the owner.
3. **More depth never proves less** (the same general assumption): a failure that names a depth answers deeper.
4. **Groups of one shape.** A second group of hypotheses of the same shape, about variables that the condition does
   not mention, changes nothing (4.2, point 3). Constructed cases where it does: a rule that takes two elements of one
   set from hypotheses that nothing relates (`fa_4.ML`).
5. **Order.** The order in which hypotheses were assumed, and the order of the variables of two different groups,
   change nothing. They can where two hypotheses with a condition or a quantifier have left sides that unify, or
   where the conditions of rules are implications that assume two hypotheses on one term (`fa_2.ML`). In 33,208
   conditions of library proofs no outcome differed; the only difference of order met was the place of a premise
   `True`. In reserve, if the trial finds a failure of this kind: the order is kept among hypotheses whose left sides
   unify (measured: the counts of section 7 do not change).
6. **More hypotheses never hurt** (the owner's assumption above). Where it fails, today's simplifier behaves
   otherwise: a hypothesis is a rewrite rule, and a further one can rewrite a term of the condition before the rule
   that proved it is tried. A rule is then applied if its condition was proved before in the call, and not otherwise;
   and a condition that failed under more hypotheses is not tried under fewer, where it could be proved. So in a
   simplification that reaches no limit the result can differ from today's:
   `P (f c) ∧ (A = B ⟶ Q (f c))` with the rules `c ∈ A` and `x ∈ A ⟹ f x = g x` becomes `P (g c) ∧ (A = B ⟶ Q (g c))`, today `Q (f c)` stays. The result can depend on the order of the parts of a
   goal, and with a rule that needs the term as it was a goal proved today stays open (`rv_c8def_1.ML`, case 4).
   A simplification that ends today can also fail to end: with the rules `0 < rank x ⟹ f x = step x (f (pred x))`,
   `rank x = 0 ⟹ pred x = x` and `0 < rank a`, the goal `P (f a) ∧ (rank a = 0 ⟶ Q (f a))` is proved today with 5
   conditions; here the first rule is applied under `rank a = 0` too, `pred a` becomes `a`, and `f a` is there again
   (`rr_D8_1.ML`; with the two parts exchanged it ends; the same rules do not end today on `pred a = a ⟶ Q (f a)`).
   In the other direction: `(A = B ⟶ Q (f c)) ∧ P (f c)` with the same `c ∈ A` and `x ∈ A ⟹ f x = g x` leaves `P (f c)`,
   today `P (g c)`. Under `A = B` the condition `c ∈ A` becomes `c ∈ B` and fails, and this failure answers for `c ∈ A`
   without the hypothesis, although it is a fact. It takes a condition with a term that the hypothesis rewrites and that
   the rule's left side does not mention.

Assumptions 4 and 5 were accepted by the owner (2026-12-30, 「那我接受」) and found reasonable in a second look by a
Fable agent. Parallel tactics inside a condition are not assumed away: see 4.6 and section 5.

## 4. The design

### 4.1 Which conditions

Conditions that have no schematic variable, of term or type, and are proved by `solve_all_tac`: the conditions of
rewrite rules and of the rules that simprocs give, in every call made by the tactics and conversions of
`Simplifier`. A condition with a schematic variable is proved as today: its proof chooses a value, so its result is
more than "proved" or "failed". The premises of congruence rules have schematic variables.

### 4.2 When two conditions are the same

A condition is asked under a simpset. Below, *since* means: since the simpset got its number (point 1).

1. **The same simpset.** A simpset gets a number at the outermost call, and where a call of `rewrite_cterm` (or of
   extended_cong's `prove_conditions`) begins with options of the context, or with a part of the simpset other than
   the solver lists, that are not those of the call around it.
   - Of the options, the three that the simplifier puts itself do not count: `simp_trace`, which only prints, and
     `inner_body` and `visible`, which every `rewrite_cterm` puts to the same values. Every other option counts.
   - Premises that the simplifier assumes afterwards, with the rules made from them, keep the number. So the rules of
     all hypotheses assumed since were made under one simpset.
   - The premises that the simpset had when it got its number, and the variables made for binders before that,
     belong to it and are compared as they are.
   - The solver lists are compared at the request, by `eq_solver`: `solve_all_tac` puts the solvers at each
     condition, and so does the subgoaler of the concept package's closings, with lists built anew each time.
   - Two requests are under the same simpset if the number and the solver lists are the same.
2. **The same condition**, in beta-eta normal form, up to a renaming, which keeps their order, of the variables made
   for binders since. The simplifier gives each binder a new variable at each level, so without the renaming nothing
   would recur. Made since are those that the context has fixed since (`Variable.is_newly_fixed`): opening a binder
   fixes its variable. A variable that only has the form of a binder's name is compared as it stands.
3. **The same hypotheses, as one set of groups.** A hypothesis is a premise that the simplifier has assumed since.
   The variables of the condition count as fixed. Hypotheses that share another variable made for a binder since,
   directly or through others, are one group; a hypothesis without such a variable is a group by itself. A group is
   taken up to a renaming of its own variables that keeps their order among themselves and to the variables of the
   condition. Neither the order of the groups counts, nor a group that comes again.

A condition is asked *under fewer hypotheses* than another request for it if points 1 and 2 hold and its set of groups
is contained in the other's. Below, that a condition *covers* a request means: it is the same condition, under the
same or more hypotheses.

Consequences:

- A hypothesis that is assumed again is a repeated element, and no new one.
- A second group of the same shape is not new. Under `∀x∈A` the simplifier assumes `x ∈ A` for a new `x` at each
  level; with whole premise lists compared, the cancelling law of an injective map does not end (`J3`).
- Any other new hypothesis makes another condition, which is proved (rule 2 of concept): under `∀i<n` the condition
  `0 < n` is proved from `i < n`, also where it has failed outside (`t_witness.ML`).
- A condition `H ⟹ C` is not the condition `C` under the hypothesis `H`: after the rewriting, the solvers and loopers
  get the goal on the context from before `H` was assumed, and some read only the premises of the goal. Taking the
  two for one loses proofs found today (`rv_c15def_1`).

### 4.3 The order of the answers; a condition asked while it is being proved

A request is answered by the first of these that applies: a kept theorem (4.5); a condition being proved that covers
it (here); a kept failure that covers it (4.4). Otherwise the condition is proved.

A condition that is covered by one being proved fails at once: the rule is not used there, and the next rule is tried
(rule 1). The attempt that asked notes that something was left out on account of the one being proved. If several cover
the request, it notes the outermost: a failure that names it answers as long as that one is being proved, while one
that names an inner one is lost when the inner one is proved.

### 4.4 A condition that failed

A failure is kept with what it rests on: the conditions being proved on whose account something was left out in it
(its own recurrences not counted), and, if something was refused for `simp_depth_limit` in it, the simp depth at
which it was asked. The attempt around a failed one takes over what that failure rests on, whether the failure is
kept or not. An attempt that proves its condition passes nothing on.

A kept failure answers a later request that it covers, which then fails at once, if it names no depth, or the request
is at that depth or deeper, and each condition that it names is covered there by one being proved, or has a kept
failure that answers there by this same test. A condition met before in the look-up, under the same hypotheses, counts
as being proved. The attempt that asked takes over the conditions being proved that the look-up came to, and a depth if one of the
failures used names one.

Several kept failures can cover one request. The look-up takes one for each condition and does not go back: that of
the condition itself, or else the newest that covers it, among those whose depth allows it. So it meets each condition
once. To try them all could take exponential time and saves nothing: on 401 random rule sets it asks 33,971
conditions, taking one 34,238, and without failures under more hypotheses 48,838 (`proto4.ML`, `p4_cmp.ML`).

An answer found by following names is not stored as a failure of its own. In the build of HOL 45 names were followed
beyond the condition asked, in 111,936 look-ups; below the limit a look-up passes about `simp_depth_limit`² / 2 names
at most; and what would be stored answers at fewer places than the failure it came from.

A kept failure is never changed; a later failure of the same condition takes its place. It says that the condition
is not proved where the conditions it names are left out, at its depth or deeper, and a later proof does not make
that false: a request for the condition itself meets the theorem first (4.3).

That a failure answers under fewer hypotheses is rule 3 of concept, by assumption 6. Without it a condition that is
asked under ever other sets of hypotheses takes exponentially many attempts: k rules `(h_i ⟹ a) ⟹ a` (section 7).

### 4.5 A condition that was proved

Its theorem is kept under the simpset (4.2, point 1: the number and the solver lists) and its proposition, beta-eta
contracted, with those of its hypotheses that the simplifier has assumed since. It answers a later request for this
proposition under this simpset wherever these hypotheses are in force, whatever else is assumed, at any depth.
Theorems are looked up by the proposition alone; the groups of 4.2 are not described for a request that a theorem
answers. The theorem is brought to the form of the rule's premise, from which it can differ by beta-eta (as
extended_cong's `conform`).

A theorem is kept only if each of its other hypotheses is declared in the context where the simpset got its number
(`Thm.undeclared_hyps`, the test that `Goal.prove` applies). One with another hypothesis is not kept: code inside may
have assumed it in a context of its own, or a premise or rule may rest on it undeclared, and nothing would discharge
it where the theorem answers. A hypothesis assumed since is recorded also if that context declares it: a call can
begin while a premise is being rewritten, which the context declares and which is not in force there.

A theorem rests on no condition being proved and on no depth; it does rest on assumptions 1 and 6.

To have the theorem, such a condition is proved as a goal of its own (`Goal.init` of the premise, as extended_cong
does) and the rule's premise is discharged with it. The premise taken from the rule carries the sort hypotheses of the
whole instance of the rule, also those of type variables that the condition does not mention. The theorem would bring
them to every rule that it answers for, and a proof ends with "Pending sort hypotheses" if such a sort has no instance
(found by the random comparison, `trial/x6_small.ML`). So a theorem answers only where each of its sort hypotheses is
among the sorts of the premise that asks, follows from one of them, or has an instance; otherwise the condition is
proved again and the new theorem is kept.

### 4.6 Limits, exceptions, parallel tactics

- **`simp_depth_limit`.** Wherever something is refused for it, the attempt at the condition being proved is
  marked. A failure names a depth only if its attempt has this mark, its own or one taken over (4.4). The test is
  one exported function, used by `rewritec` and by extended_cong's `prove_condition`; it marks whenever the context
  has a condition being proved, also where the option has been put off inside.
- **Exceptions.** An exception that passes through the proof of a condition (a bound reached, `LOOP`, an interrupt,
  a timeout) keeps nothing of this condition; for the attempt around it, it counts as a failure (4.4).
- **Bounds.** Where a condition fails while `Simp_Steps.room` or `Simp_Visits.room` of its context is negative (an
  open counter has reached its bound, and code inside has caught the exception), its failure is not kept.
- **Parallel tactics.** A mark belongs to the attempt in which something was left out, not to the condition: two
  threads can be inside one attempt, and two attempts at one condition can run at once.

### 4.7 The call that the records belong to

The conditions being proved, the failures and the theorems are a further part of the depth component of the simpset.
One function starts the records, where a call of `rewrite_cterm` (or of extended_cong's `prove_conditions`) begins:
on a simpset without records it begins a call; otherwise it keeps the number there or takes a new one (4.2, point
1). A condition asked on a simpset without records is proved as today. So the outermost call begins one;
`reset_simp_depth` and `put_simpset` of a stored simpset start with none; a simplification that the concept package
or extended_cong's `rewrite_premises` starts on such a simpset shares nothing with the one around it; a context kept
after a call holds no records once its depth is put back. Calls made inside on the given context share the records.
A conversion that a simproc calls shares the records, but not the answers of the tactic around it: the conversions
of `Simplifier` hand over the solvers in the reverse order (as stock Isabelle does), so the solver lists differ. The
order is part of the computation, since the first solver that succeeds is kept; without it a proof is lost
(`rc_defR16_2.ML`). The cost is at most one more proof of a condition for the second order.

### 4.8 The option and the trace

The option `simp_conditions_once`, of type bool, on by default (the owner, 2026-12-30: 「默认开，名字用
simp_conditions_once」). It is exported by `provide_feature` beside the loop detection's. Under `simp_trace` one line
each, followed by the condition (texts approved by the owner, 2026-12-30):

- a condition left out: `The condition is being proved - not tried again:`
- a failure that answers: `The condition has failed before - not tried again:`
- a theorem that answers: `The condition was proved before:`

### 4.9 Counters, loop detection, README

- A condition that is answered counts its nodes as events of `Simp_Visits`, as every attempt at a condition does,
  and no visit; it takes no step of `Simp_Steps`. So a bound on `Simp_Visits` still ends the backtracking through the
  solutions of an earlier condition, as the README promises.
- The counts of an outermost call stay a function of its arguments. A call started inside on the given context
  shares the records and can count less; on `reset_simp_depth` it counts the same everywhere. The README's recipe
  for a cache shared between calls says so.
- The loop detection is not touched.
- README: a new section (what the option does and how to put it off; the measurements, each row with its rules and
  today's time beside it, taken on the real code; what can change, with the examples of assumptions 2 and 6, those
  that do not end among them, how to recognise each (the trace; the loop detection, which names the rule in the
  example of assumption 6) and the ways out (the option off for that step; the direct rule tried first); what is
  not covered; the cost). The owner asked for the data
  (2026-12-30: 「需要在 README 中把 “原型实测” 这个表格和（也许更多的）详细数据给出以支撑这个 feature 的 motivation」).
  Sentences to change: the list of facilities and the Isar syntax (lines 17 to 23), 239, 398 ("recursion through
  conditions"), 447 to 450, 493 to 496, and the matching comments in `raw_simplifier.ML` (180 to 184, 782 to 784)
  and in `Generic_Mksimps_Test`. The test "conditions that fail" of `Simp_Steps_Test` gets two rules with different
  conditions, so that it still tests the doubling.

## 5. Code

In `src/Pure/raw_simplifier.ML` unless said otherwise.

- **The shared numbering.** A structure beside `Hashed_Termtab`, a pure value: numbers for propositions (the same
  for `aconv` ones) and for sets of such numbers, one number for each set whatever the route (`empty`, `number`,
  `lookup`, `extend`, `members`; a look-up that finds its number allocates nothing). It is cut out of extended_cong's
  `prop_number`, `add_member`, `set_number`, `set_members` and their tables (the owner, 2026-12-30: 「同意去和
  extended cong 会话商量，把它那段集合编号的代码搬到 generic_mksimps 里共用」); the form is agreed with the session
  "extended cong", which replaces its part by it at its merge and keeps `root`, `steps`, `subsets`, `last` and
  `Assumed_Set`. Here the value is part of what the call keeps. Its name is `Prop_Numbers`.
  Beside it, also cut out of extended_cong as pure functions and used by both for theorems: whether given numbers are
  all members of a set; a list of values with numbers, newest first and at most 64, with the search for the first whose
  numbers are all members. The tables stay with each feature, since the keys differ.
- **The hypotheses of a theorem** that were assumed since are found by comparing terms (`inter`, `subset` with
  `aconv`), and only these get numbers: to look all hypotheses up by their hash is dear where a rule rests on many.
- **Two sets for a context**: that of all hypotheses assumed since, as they stand, for the theorems (4.5); that of
  the groups, for failures and for the conditions being proved (4.2).
- **The records**, in the depth component of the simpset: what the call keeps and changes (the tables of failures
  and of theorems, the numbering), in one `Synchronized.var` made where the call begins; the conditions being
  proved, a list in the simpset, each entry with the marks of this one attempt in a `Synchronized.var` of its own;
  the number, the context under which it stands (with the simpset and the options), the context where it was taken
  (for the test of 4.5 and for the variables made since), and the hypotheses assumed since.
  - The number of the set of hypotheses is made at the first request that needs it, as a `Synchronized.cache` and
    not as a `lazy`: to force a lazy value takes the global lock of the futures, on which threads that simplify at
    the same time wait (section 7).
  - The number of the simpset is 0 where a call begins; only a later one in the same call is a `serial ()`.
- **The function that starts the records** on a context. `rewrite_cterm` uses it after it has put its two options,
  and extended_cong's `prove_conditions` where it installs its cache; both are in this file.
  - Where the simpset has no records, it begins a call.
  - Otherwise it compares the rules, the premises and every other part of the simpset except the solver lists and
    the depth component by `pointer_eq`, and the options. If one differs, the records get a new number, this
    context, and no hypotheses assumed since.
  - The options: the tables by `pointer_eq`; if they differ, by value, after the three options that do not count
    (4.2) are put to fixed values on both sides (an option never put has no entry; `Config` gets one small function
    for the comparison). Where they are equal by value, the number stays and the records take over the table met.
  - `add_rrules` in `bottomc` (premises assumed) notes the context as it then is, with its simpset and its options, and
    keeps the number; a mksimps handler may return a changed one.
- **The solver lists** are compared at the request, by `eq_solver`; the call numbers the pairs of solver lists it
  has met. A request compares nothing else of the simpset.
- **The key** of a condition is three numbers: that of the simpset (with that of the solver lists), that of its set
  of groups, and that of the condition with its variables renamed, a proposition of the shared numbering like the
  groups. No term stands in a key, in a name of a failure or in a mark. The groups are described lazily, once for
  each premise list and each set of variables that conditions under it mention; for a condition without such
  variables, once for the list.
- **The key of a theorem**: the number of the simpset, that of the solver lists, and that of its proposition as it
  stands. A proposition without a number has no theorem, so the look-up allocates nothing; it gets its number when
  its theorem is kept.
- **A look-up of a failure** follows the names in the table of failures. For failures under more hypotheses there is
  beside it, for each condition under one simpset (the key without the set of groups), the list of the sets of groups
  under which it failed, the newest first and no more than 64. A set of groups is compared with another by their
  members (`Prop_Numbers.subset`; a set keeps its size, so that two of equal size are told apart at once, and the
  greatest member, the newest, is looked up first), and only where the condition and the simpset are the same. No step goes over the table.
- **The depth test**: one exported function that tests the limit and marks (4.6).
- **`condition: Proof.context -> cterm -> (Proof.context -> thm option) -> thm option`**, exported: the condition
  proved by the function given, on a context in which it counts as being proved, through 4.3 to 4.6. Where it answers, it counts the nodes of the condition (`count_term`), in place of the attempt, which counts them itself;
  so the counts of a simplification in which nothing recurs are today's. On a simpset without records it proves the
  condition as today. Its only caller is `solve_all_tac`.
- **`solve_all_tac`** (`simplifier.ML`): with the option on, a first premise without schematic variables goes through
  `condition`, with the subgoaler on `Goal.init` of it as the function. The premises with schematic variables share
  one application of the subgoaler to the context, as all premises do today: a solver can visit all premises of the
  simplifier as soon as it gets the context (`lin_arith` does).

## 6. Other features

### 6.1 extended_cong

Agreed with the session "extended cong":

- `prove_condition` and the stores of a call stay as they are and do not go through `condition` (its prover is
  `solve_all_tac`, which would meet the condition as one being proved). Its kept failures stay valid: a cache belongs
  to one call of `rewrite_cterm`, and the conditions being proved are fixed for the life of that cache; the marks of
  an attempt are only added to until it ends. Its comment on the cache gets that clause.
- Its merge needs: the depth test of 4.6 at the first line of `prove_condition`; the shared numbering; the function
  that starts the records called in `prove_conditions` where that installs its cache, since its relation solver
  asks conditions without a call of `rewrite_cterm` between (`rr_d9def_2`); its two simpset parts (`ext_congs`,
  `condition_solvers`) among the parts compared where a call begins.
- The entailment engine's context data (registered relations and entailment rules) counts as one more part of the
  simpset, though it is read from the context: compared by `pointer_eq` where a call begins, and noted anew in
  `add_rrules` with the number kept. Within a call only a mksimps function or handler for a premise can change it,
  and what such a function does depends on the premise, so the hypotheses assumed since determine it, except while
  that premise itself is rewritten (assumption 1, the clause on mutual mode); no comparison at the request. The
  function that starts the records and `add_rrules` are written so that a
  value read from the context can join; extended_cong adds one function that tells whether two contexts agree in
  these data. Rules found by the theory's tables (symmetry, transitivity) are left out.
- Not cut: a recursion that stays within `prove_condition` through entailments or condition solvers alone. Any
  recursion that passes through the prover is cut (5 conditions at limit 40 for one of its rules, `rv_c10def_2`).
- Tests for its merge: `rv_c10def_2`, `rv_c10def_3`, `rr_d9def_2`.

### 6.2 concept

- The package needs no change. Every simplification that it starts for itself has a stored simpset or a reset
  depth (`closing_simpset`, the selector Simpset; read by concept B1 and B4), so each begins a call (4.7).
- A search that a solver of the package starts inside a condition gets nothing of the simplification around it. Its
  answer is kept as that of any solver, under assumption 1. B1 and B4 read the code for it: the goals around a
  search, its distance and nesting are fixed for the whole call; a counter that refuses raises an exception (4.6);
  the one solver with a budget that is used up (`concept_fact lookup`) is taken out by the package's subgoaler
  before a condition is proved, and conditions go through that subgoaler here too.
- The subgoaler of the closings (`with_final_solver`) puts the solvers at each condition. The first level of
  conditions has the final solver and the levels below have not: two pairs of solver lists, and conditions recur
  from the second level on. The subgoaler changes nothing else, so the closings keep their number.
- The library's rules stay as they are written.

### 6.3 Packages with simprocs that keep a state

Assumption 1 fails for the once-firing simprocs of auto_sledgehammer (`add_once_simprocs`, `library/looping_simp.ML`)
and Isa-Mini (`thms_to_once_simprocs`; `SIMPLIFY_GOAL_AND_PREMISES'` with extra simprocs), and for the budget of
phi-system (`enhance_with_lemmas`, `guard_cache.ML`). These turn the option off where they add their simprocs,
with `Looping_Simp.without_conditions_once`: auto_sledgehammer af18eba and phi-system d372c445 (this session; the owner,
2027-01-01); Isa-Mini 7484204, also for its targeted simprocs (the session "AoA Simplify"; the owner, 2027-01-02:
「让 AoA Simplify 改在 proof.ML 那一行」).

The interactive mode of `simp_trace_new` is code of this kind too: the user's replies need not be the same the second
time, and "redo" asks for the condition again. `Simplifier_Trace.recurse` puts the option off in that mode, and only in
that mode; the other modes ask nobody.

## 7. Measured with the prototype

Stock Isabelle2026, limit 40, with `proto2.ML`: 4.2 to 4.6 of this plan as a subgoaler (report and list of files:
`review/proto2_report.md`). It has no number of the simpset from rules and options, no counting, and terms as keys.
Conditions asked are counted, those with schematic variables left out; the times are medians of three runs on a
loaded machine. "No end" is no end in 3 s. Where today ends, the goal that is left is the same.

| case | today | failures kept | and theorems kept |
|---|---|---|---|
| 1 / 4 / 16 subsets written out, false | no end | 5 / 68 / 1,040 conditions, 3 / 8 / 72 ms | the same |
| 1 subset at limit 10 | 1,023 conditions, 1,089 ms | 5, 3 ms | the same |
| 16 subsets, proved by the last one | no end | 1,056, 94 ms | the same |
| `M1`, `M2`, `I2`, `S2`, `S3` of rules12/03 | no end | 5 to 10, 2 to 8 ms | the same |
| `J1`, cancelling law with `inj_on`, a fixed map | no end | 22, 15 ms | 18 |
| `J3`, the law at 1, injectivity stated at 1 | no end | 56, 26 ms | 20, 19 ms |
| `J3` for a family of maps, under `⋀i.` or `∀i∈I.` | no end | 56 | 20 |
| absorption, carrier first, 8 factors, false | 5,784, 2,525 ms | 125, 108 ms | 62, 19 ms |
| absorption, carrier first, 12 factors, false | no end | 259, 62 ms | 94, 31 ms |
| absorption, true, 12 factors | 139, 74 ms | 139, 92 ms | 139, 119 ms |
| k rules `(h_i ⟹ a) ⟹ a`, k = 4 / 5 / 6 / 7, failures only under the same hypotheses | no end from k = 3 | 260 / 805 / 2,310 / 6,279 | the same |
| the same, failures under fewer hypotheses too (`proto3.ML`) | no end from k = 3 | 60 / 105 / 168 / 252 | the same |
| 8 / 16 / 24 subsets, one of the rules with a growing condition | no end | | 829 / 4,997 / 15,693 |
| 42 subsets, a group larger than the limit | no end | | 150,402, 9.4 s |
| product of 8 elements, 8 / 16 / 32 further premises | 441 / 605 / 1,094 ms | | 46 / 47 / 129 ms |

- The product proves 23 conditions with the theorems of 4.5. If a theorem answered only the same condition, it would
  prove 207 / 391 / 759 (78 / 161 / 950 ms), and `J3` would take 50 conditions.
- Library proofs, design against today, each first-level condition compared. AFP `MFOTL_Monitor/Table`: 5,222
  compared, 0 outcomes differ; 7,027 conditions asked instead of 14,121 (with schematic variables: 2,276 instead of
  7,239); 8.2 s instead of 14.9 s. `FuncSet`, `Congruence`, `Order`, `Lattice`: 2,042 compared, 0 differ; 2,629
  instead of 4,100; 2.0 s instead of 3.6 s.
- Theorems under more hypotheses (assumption 6): in 11 library theories 409 answers of this kind; today's simplifier
  fails at none of these places (positive control: 2 of 2).
- Random rule sets with equations between terms, limits 2 to 6, the goal left and the hypotheses compared: 3,754
  sets, 43,351 conditions today, 23,556 here. In the 960 sets where today makes no call deeper than the limit,
  nothing differs. 6 sets differ, each where today refuses a rule for the limit and today's own result changes
  with the limit (assumption 2; one of them with assumption 6 as well).
- The inputs that lost a proof in the review behave as the fixes intend, those run: see the report. Not shown by a
  subgoaler: those that need the number of the simpset or the options (`rv_same_3`, `rv_bound_1`, `rv_C7_4`, `rv_C7_5`).
- Two costs where many conditions name each other, measured apart by the second review (`rr_def_D10_*`). Terms as
  keys: 32 / 64 subsets take 1,046 ms / 17.3 s, with numbers as keys (section 5) 182 ms / 1.2 s, at the same counts.
  The names looked up grow faster than the conditions (16 / 24 / 32 subsets: 1,040 / 2,328 / 4,128 conditions,
  4,352 / 14,400 / 33,792 names); nothing is stored back all the same (4.4).
- Where nothing recurs, terms and numbers as keys cost the same, and keeping failures costs within the spread
  (product with 32 premises: 889 ms against 818 ms today).
- The second review ran the text of 4.2 as it then was: with a number for each first-level condition, 16 subsets
  take 16,912 conditions instead of 1,040. Point 1 of 4.2 is written so that the number stays there.
- Three steps of the concept library that do not end today (`module_hom.thy`, lines 233, 297, 299; no end in 120 s,
  one thread, the tree of concept B1 with its two switches on): 77 to 90 ms, 40 to 105 ms, 40 to 140 ms, no goal
  left (`lib3/REPORT.md`). The cause is one condition asked inside its own proof: `x ∈ carrier M` leads by two rules
  to `x ∈ kernel M N f`, and `mem_kernel_iff` back to `x ∈ carrier M`. Rule 1 (4.3) alone cures them.

### On the real code

Measured on cslh19 with the final code (`review/impl_report_3.md`, files in `impl2/logs`). Baseline: the option off in
the same process, one thread, CPU time with garbage collection, medians of 15 pairs with the order turned round.

- **HOL**, 20 threads, four rounds in rotation, CPU time: 906 s off (890 to 920), 830 s on (819 to 851).
- 545 statements of theorems of Main together: 393 ms off, 375 ms on. For a single statement the median is 0.3 % more,
  the 95 % quantile 5.1 % more.

| shape | size | Main, off | Main, on | `HOL_basic_ss`, off | on |
|---|---|---|---|---|---|
| conditions that fail | 1 / 256 / 4096 | 0.180 / 26.9 / 428 ms | 0.185 / 27.9 / 453 | 0.0065 / 1.27 / 20.8 | 0.0079 / 1.79 / 32.2 |
| conditions that are proved | 1 / 256 / 4096 | 0.117 / 9.81 / 159 | 0.122 / 10.7 / 182 | 0.0098 / 2.05 / 34.5 | 0.0123 / 2.78 / 51.1 |
| premise and condition about each bound variable | 2 / 32 / 128 | 0.414 / 9.34 / 166 | 0.437 / 11.4 / 191 | 0.0292 / 1.26 / 16.5 | 0.0387 / 2.53 / 37.5 |
| conditions that each assume a hypothesis | 1 / 64 / 1024 | 0.285 / 13.7 / 218 | 0.303 / 14.8 / 246 | 0.0131 / 0.738 / 11.9 | 0.0175 / 1.18 / 22.6 |
| facts that each make a new premise list | 2 / 32 / 128 | 0.342 / 8.12 / 161 | 0.354 / 9.33 / 183 | 0.0205 / 1.02 / 14.5 | 0.0264 / 1.83 / 28.6 |
| 64 conditions, a rule on 5 / 20 declared hypotheses | 5 / 20 | 2.58 / 2.62 | 3.01 / 4.04 | 0.516 / 0.512 | 0.842 / 1.86 |
| absorption, true | 4 / 24 factors | 3.44 / 73.9 | 2.17 / 32.1 | | |
| product of 8, further premises | 0 / 16 | 4.57 / 87.8 | 1.96 / 13.8 | | |

- Added per condition, from size 1 to 4,096: 1.4 to 2.8 µs where it fails and 2.5 to 4.1 µs where it is proved in
  `HOL_basic_ss`, 2 to 6 µs in Main; about 1 to 1.5 µs for each hypothesis described, at size 8 as at 256. Nothing
  grows faster than the logarithm of the size but the excepted case, about 1 µs for each hypothesis of a theorem.
- Records at the end of a call: 48 to 54 words per failed condition, 38 to 41 per proved one, up to 4,096 conditions;
  written-out subsets 178 to 205 words (16 to 36 subsets).
- Written-out subsets, false goal, simpset of Main, CPU: 16 / 32 / 36 subsets 32 / 64 / 72 conditions tried, 11.5 /
  66.1 / 97.4 ms; 40 / 64 subsets, where the nest passes the limit, 1,639 / 3,535 conditions, 898 / 3,174 ms.
- **Every simplification of a session computed with the option off and on** (`review/trial_report_3.md`): HOL,
  HOL-Library, HOL-Computational_Algebra, HOL-Number_Theory, HOL-Algebra, HOL-Analysis, ZF, Sequents
  and AFP `Table`: 131,535 outermost calls with a condition compared, 0 results differ. 1,422,354 conditions
  asked with it off, 599,773 tried with it on. A failure answered 133,755 times only by its further hypotheses,
  and today's simplifier proves the condition at none of these places; a theorem answered 20,790 times
  under other hypotheses, and today's simplifier fails there at 22, with the same final result.
- AFP Simpl, Jinja, MFOTL_Monitor, Munta_Model_Checker build with the option on. Munta_Model_Checker alone: 2,052 s CPU,
  against 1,972 s in a run of the first code. AutoCorres2 fails with the option on and off alike, by the ∧ handler.
- 20,000 random rule sets: 31 results differ and one does not end where today refuses a rule for the limit (assumption
  2), 4 differ by assumption 6, 5 take more visits with the same result; none falls under no assumption.
- 427 goals of concept B1's library and the library itself, with the prototype (`review/lib24_report.md`,
  `review/lib403_report.md`): of 24 goals that do not end in 30 s today 18 end, in 0.03 to 0.21 s; the other six are
  loops of rewriting. The other 403 goals and 2,617 of the 2,620 commands of the library give the same result, the
  goals in 22.7 s in place of 33.6 s CPU; the three others are the steps of `module_hom.thy` above.
- The concept library with the final code, by the session "concept migration" (`ai-artifacts/holc_A1_2026-12-16/
  flt_plan_research/simp_once_1231/REPORT.md`), on a trial merge at the level of dev_patches:
  - Nothing proved is lost. Fast variant: 2,654 commands succeed and 23 fail in both modes, 39.2 s off, 35.5 s on; of 20
    goals that do not end in 10 s 14 end, the other 407 have the same outcome, 15.7 s off, 9.9 s on. Probes of rules12:
    130 lines end only with the option.
  - `library_next`: 616 s off, 626 s on; six lines are slower by 1.7 to 3.5 (hom.thy 55: 5.7 to 20.1 s). There the
    package's search runs to its bound of 1,000 goals, to which goals answered from its table count; with the option on
    the conditions are not asked again, and the bound goes into new work. Passed on to concept B1.
- The trial merge (made by the session "extended cong") builds all sessions of the daily list; three theories of
  `Concept_Search_Test` need new counts (fewer goals, the same solutions), which concept B1 writes at the merge.

## 8. Known costs, and not in this change

- Conditions with schematic variables, and provers other than `solve_all_tac`, are as today. Keeping the failures of
  such conditions up to the names of the variables was measured on 2027-01-02 (`schematic/table.txt`): over HOL and
  five libraries of it, and the concept library with its goals, 2.7 million are asked and 67,397 times one fails that
  has failed before under the same or more hypotheses. That is 54.8 s of 2,524 s in the simplifier (2.2 %), at most
  1.2 s in one call. To fail at once where such a condition is being proved would lose proofs: 14,637 of 113,101 are
  proved there.
- Assumption 2: a proof that exists only because `simp_depth_limit` refused a rule can be lost, also at the default
  limit, or can take much longer, up to not ending. In return a costly failing condition beside a recurrence is
  paid once, where today it is paid at every level if the recurring condition is not proved (131 conditions
  against 2,173).
- Assumption 6: a rule can be applied at a place where today its condition fails. The result can be another one and
  depend on the order of the parts of a goal, a goal proved today can stay open, and a simplification that ends
  today can fail to end.
- Where the limit is reached, a kept theorem can prove a goal that is open today (`F z ∧ G z` at limit 3).
- A recursion that makes a new condition at each level ends at `simp_depth_limit` as today: growing terms
  (`Suc ?m < ?n`), ever new hypotheses. A condition is then tried at most once for each depth where nothing is proved
  in between. k rules `(h_i ⟹ a) ⟹ a` cost 252 conditions at k = 7 and do not end from k = 8 on, where the nest passes
  the limit (at limit 400: 1,092 conditions at k = 12).
- A simplification inside with changed options, or with any changed part of the simpset but the solver lists,
  shares nothing with the one around it. A proposition that was in force with its rules before the call and is
  assumed again counts once as new.
- A theorem that rests on a hypothesis put in undeclared (plain `Thm.assume`, as in `old_recdef.ML`, or `add_prems`
  of such a fact) is not kept; `Thm.assume_hyps` cures it. In a context with `Thm.unchecked_hyps` the test of 4.5
  lets everything pass, as Isabelle's own check does there.
- A theorem proved under one name of a bound variable is not used under another name.
- A theorem with a sort that has no instance, from a type variable that occurs only in the conditions of a rule, does
  not answer for a rule without this sort: the condition is proved once more.
- A conversion called in a simproc shares no answers with the tactic around it (4.7).
- Describing the hypotheses of a premise list is linear in its hypotheses. So is the test of a theorem's hypotheses
  (`Thm.undeclared_hyps`) in their number, for each theorem that is kept.
- Where nothing recurs, a condition costs 2 to 6 µs more. The ratio rises slowly with the number of conditions in
  one call (deeper tables, more live data): at 4,096 conditions 1.06 where they fail and 1.14 where they are proved in
  Main, 1.56 and 1.47 in `HOL_basic_ss`.
- A rule with several conditions without schematic variables applies the subgoaler to the context once for each,
  today once for the rule: each attempt has a context of its own. 1.05 to 1.10 for 2 to 32 conditions with as many
  premises.
- A group of conditions that depend on each other and is deeper than `simp_depth_limit` is tried once at each depth:
  76 attempts for 38 subsets, 1,560 for 39.
- A subgoaler with a side effect is not called for a condition that is answered.

## 9. Tests and measurements before the commit

- The plan has had its two reviews (`review/verdict.md`, `review/verdict2.md`); the second asks for no further one.
- **Tests** in `Generic_Mksimps_Test` (a new theory), each with the option on and off, comparing the resulting
  theorems by `Thm.eq_thm`: the cases of section 7; families of maps under `⋀i.` and `∀i∈I.`; a premise put by
  `add_prems` (`rv_same_1`, `rv_same_5`); an option changed inside (`rv_bound_1`, `rv_same_3`); rules added by a
  simproc (`rv_C7_4` to `rv_C7_6`); a kept theorem with a hypothesis about a bound variable, and one that differs
  from the premise by beta-eta (`rv_c20d_1`); a failure and a theorem of one condition (`rv_c20d_6`,
  `((E z ∨ True) ∧ F z) ∧ G z` at limit 3); a group of conditions larger than the limit, and one growing condition
  among subsets; an exception through a condition and a bound caught inside (`rv_c22def_1` to `rv_c22def_3`); a
  subgoaler that makes the solver lists anew; a context kept from a call; a condition with a schematic variable and
  a conditional rule from a simproc; the three trace texts; `PARALLEL_ALLGOALS` inside a condition (`rv_c27def_1`);
  a once-firing simproc and a budget, on and off; the endless solver under a bound of `Simp_Visits` (`rv_c17d_1`);
  equal counts of a filling at two places on `reset_simp_depth`; `trancl` with a condition `H ⟹ C` (`rv_c15def_1`);
  the documented changes (`rv_tests_11`, the cases of `rv_c8def_1`, the pairs of `fa_2.ML` and `fa_4.ML`).
  From the second review: a part of the simpset changed inside a call (`rr_identity_1`, `rr_dD2_1`); a procedure,
  and a solver, taken out inside (`rr_D3def_1`); theorems with declared and undeclared hypotheses (`rr_theorems_5`
  to `rr_theorems_7`, `rr_D4def_1`, `rr_D4def_3`); a failure that is not kept and still passes on (`rr_fail_6`);
  the condition counts of "16 subsets" and "absorption" from an ordinary visible context, which show that
  first-level conditions keep one number; as documented changes under a bound on `Simp_Visits`, `rr_fail_7` and
  "guard 1" of `rr_D8_1` in both orders.
- **Random rule sets** with equations between terms (`rv_dC5_2.ML`), a fixed seed and number of sets, ended by a
  bound on `Simp_Visits`: the whole resulting theorem is compared. Each set that differs is listed with the
  assumption it falls under; one that falls under none stops the commit.
- **A trial that only records** (not committed): each first-level condition computed with the option on and off,
  today's answer used, each difference written to a file, with the answers that rest on assumptions 4 to 6 counted
  and today's simplifier run at each answer of assumption 6. The run with the option on has a bound on
  `Simp_Visits`; a condition that reaches it, or that counts more than today, is written to the file too. A
  difference in a simplification that reaches no limit is a bug, unless it is an answer of assumption 6 and today's
  simplifier fails at that place. Positive controls: `rv_tests_11`; `rr_fail_7` at limit 10 (259 conditions against
  11 today).
- **Sessions** for the trial and for the build with the option on against off: HOL, `Generic_Mksimps_Test`,
  HOL-Library, HOL-Computational_Algebra, HOL-Number_Theory, HOL-Algebra, HOL-Analysis, ZF, Sequents; from the AFP
  Jinja, Simpl, MFOTL_Monitor, Munta_Model_Checker, AutoCorres2 (the last two change options inside simprocs).
- **The cost where nothing recurs:** on against off in one process, in pairs with the order turned round, CPU time,
  medians, with the timing code of `simp_visits_2026-12-29/bench/cost`. Goals: statements of theorems of Main, and
  four shapes at doubling sizes (conditions that fail; premises about a bound variable; conditions that each assume a
  hypothesis; facts that each make a new premise list), thousands of failing conditions, written-out subsets at 16 to
  64 (the look-ups that follow names), and a rule that rests on 5 and on 20 declared hypotheses; each in the simpset
  of Main and in `HOL_basic_ss`, where no arithmetic solver hides the cost. The size of the records at the end of a
  call is recorded. Accepted if, in both simpsets, the time added per condition and per hypothesis described grows with
  the size of a shape no faster than today's time for the same condition or the logarithm of that size, and the CPU
  time of HOL and of the statements of Main together lies within the spread of runs with the option off; the ratios are
  reported beside it. Excepted is the test of a theorem's hypotheses (`Thm.undeclared_hyps`), which is linear in their
  number (section 8). Measured once more after the changes that follow from the two code reviews.
- The cases of rules12 with the concept library, by the session "concept migration", among them goals that the
  package's closings prove.
- Code review as usual.

## 10. Decided, and open

- Decided by the owner: the option, its name and default; the trace texts (4.8); the README carries the measurements
  (4.9); the numbering is shared with extended_cong (section 5); assumptions 4 and 5 accepted; assumption 6 is the
  owner's own (section 3).
- Left to this session by the owner (2026-12-30, 「交给你自决」): how rule 3 is used (4.4). It is used as concept has it.
- Stable under parallel runs, as the owner requires: each outermost call has records of its own, and in HOL the parallel
  tactics (`simp_all`, `auto`) start outermost calls, none runs inside the proof of a condition. A parallel tactic
  inside a condition is covered by 4.6.
- The code has had its two reviews (`review/verdict3_code.md`; `review/verdict4_code.md` for the fixes, rule 3 and the
  sort hypotheses). No question is open, and the second asks for no further one.
- The structure for the shared numbering is `Prop_Numbers` (the owner, 2026-12-31: 「Prop_Numbers 这些名字你自决，我觉得可以」);
  names of this kind inside the code of this feature are left to this session.
