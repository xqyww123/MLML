# Implementation plan: names and declarations of copies, dynamic import, and its cache

Scope: the package `contrib/concept` (zone E, with one function of zone A and one field in zone A's xOF: `Concept.fill` in concept's
private tree, `src/Pure/concept.ML`, set by `Rule_Attributes.xOF` in `rule_attributes.ML`); the Isabelle feature
`contrib/sledgehammer_fact_trigger`; in auto_sledgehammer, `strip_subgoal` in `run_mepo_and_render` (3.2; committed, a1c2afd), and part 4's
side there: the method `not_visible`, its use in `render_fastforce` and the label `From_Trigger` in `run_mepo_and_render`, after the port of the
new fastforce branch (section 6).
The design and the owner's decisions are in `CONCEPT_E_COPY_CACHE_DESIGN.md` (Chinese; "the draft" below), zone E's design in
`CONCEPT_DESIGN_E_IMPORT.md` ("E"). Where the two differ, the draft is newer.
Status: reviewed and accepted. Part 1 is committed (`contrib/concept` 3cf0a69). Part 2 is committed (Isabelle2026/sledgehammer_fact_trigger cb819e9,
package 2ce9d53) and merged down to concept's tree (8085d04 and f10b8a1, with `contrib/concept` 3320922 and 006d886); concept's stock tree
stands at the merge of its bases (now 1637cef). Parts 3 and 4 are committed (2026-12-26, section 6 steps 6 and 7): the field `rule` in concept's
private tree (Isabelle2026/concept 15c18a5), then `contrib/concept` c93b103 (`rule = rule`) and 2748455 (the trigger, the cache, the recorded uses).
Daily has the field since its move to b131924 on the same day.
Part 4's auto_sledgehammer side is `contrib/auto_sledgehammer` a38fd1d (section 6 step 5, 2026-12-25). They waited for the experiments of
`concept_E_import/trigger_experiment_2026-12-18/ruling.md`: part 3 for their verdict on gain and harm, part 4 for the one on the cache.
Parts 1 and 2 are independent of each other; part 3 needs part 2 and step 5 of section 6 (part 4's side in auto_sledgehammer); part 4 needs part 3.
The new fastforce branch is in the repository: ported under its own plan (`concept_E_import/fastforce_port_20261224/PORT_PLAN.md`, with phi's
verdicts; the owner kept the theory attempts and approved the six option names, 2026-12-25), committed as `contrib/auto_sledgehammer` 98b62ee
(section 6, step 4, done). The names part 4 uses (`render_fastforce`, `staged_fastforce`, the origins, the attempts "plain", "proof" and
"theory") are those of the port.
All experiments have run (2026-12-23). X3(b)
(`concept_E_import/trigger_experiment_2026-12-18/x1/x3/b_decision_20261223/REPORT.md`) sent question 2 of the ruling to the owner, with one
recommendation, "a `fastforce` text records nothing". The owner chose it on 2026-12-23 (「好的，赞同你的建议」): a `fastforce` text records
nothing; Sledgehammer's texts and the user's own `xOF`/`of_concept` record as before. How part 4 does it is in section 4 (a method
`not_visible ‹m›` in auto_sledgehammer, decided by Fable agents, name approved by the owner on 2026-12-24); its review
(`concept_E_import/review_part4_20261224/`) put the order of section 6 right and asked for no re-review.
X3(b) and phi read M2's fourth campaign, which the owner accepted on 2026-12-23
(「认可第四轮，不重跑」). The try0 correction is the patch feature `Isabelle2026/try0_interrupt_fix` (released `/1`), a base of
sledgehammer_fact_trigger since its release 4.
cap-256 passed its control, so the cap at 256 goes in; that run was the remake of X1's lists the ruling asked for
(`concept_E_import/trigger_experiment_2026-12-18/x1/cap_256_host_20261223/HOST.md`; 3.2).
The owner's standard for replays, 2026-12-20 06:41 UTC: 「原生的 Sledgehammer 就做不到对每一份证明文本都能重放呀」, then 「对，按这个标准继续推进」
(option C of `x1/P/structured_ruling.txt` section 4: copy names give the expected theorem; generation, cache and naming bring no new replay failure;
a call counts as proved only with at least one text that replays). It supersedes `x1/P/confirmed_results.md`:35 ("do not commit"). By it X2's
verdict is "keep" on every row (N-abs 10 → 14, N-tr 54 → 69 of 73; B-L1 48 → 47, O-abs 78 → 78, time ratio 1.0041; the theory attempts +19 on the need
cohort, no loss). Parts 3 and 4's package side were redone and landed as section 6 says (`concept_E_import/part34_redo_20261225/`), on package 2e19454.
The owner approved, 2026-12-26: the three new files `concept_import_cache.ML`, `concept_import_trigger.ML` and
`tests/Dynamic_Import/Dynamic_Import_Test.thy` (「可以」, with 「批准提交与推送」), and the names: the option `concept_import_cache`, the structures
`Concept_Import_Cache` and `Concept_Import_Trigger`, the session `Concept_Dynamic_Import_Test`, the trigger name `concept_import`
(「可以，照原样定下」). phi
(`concept_E_import/fastforce_impl/phi_decision_20261223/REPORT.md`): the fastforce branch's whole is kept, 12 proof facts stay, and
"proof, long" goes (rows 13 and 11 of `concept_E_import/fastforce_design_2026-12-18/ruling.md`).
auto_sledgehammer's fastforce branch is being redesigned: the owner leaves its design to Fable agents, without his approval ("a fast prover by MePo
and fastforce: premise selection and a simplification-based prover"). The Fable judge's ruling is
`concept_E_import/fastforce_design_2026-12-18/ruling.md`: plain fastforce and the attempts with facts become two entries of the race, and theory
facts come from Sledgehammer's own pool. The stages at 24 and 50 go, and with them the repair of their pool
(`concept_E_import/trigger_experiment_2026-12-18/setup/stature_decision.md`). So X2's part on auto_sledgehammer measures the new branch
(the ruling's M1 and M2), with today's stages only as a baseline; X2's part on Sledgehammer does not wait for it.

## 0. Decided, not to be reopened

- The owner: the naming rule and the two conditions for declarations (part 1); the interface of the trigger may change; copies are
  made on demand during premise selection and kept with low priority; the cache has two kinds of entries; the Python side belongs to
  the package concept; no release of anything without his order.
- Measured on zone A1's prototype of the trigger and of MePo (`concept_A_dynamic_rank_2026-12-17/item1/REPORT.md`, `REPORT_followup.md`):
  kept-apart acceptance leaves the other facts as today (1260 of 1260); candidates need one common frequency table; the order is "applies, then
  used, then size"; no value may be missing in the goal.
- The limit is `min (64, max_facts div 4)`. It was raised to 128 for a while, because on the prototype's lists three goals of a library with 1300
  lemmas at one structure need copies at the ranks 85, 85 and 86. The real MePo file counts candidates with the same statement once; there those
  copies are the 46th and 47th accepted, and with 128 no goal is proved sooner. So it went back to 64 by the condition fixed in advance
  (`concept_A_dynamic_rank_2026-12-17/checks/REPORT_M123.md`, check M2).

## 1. Part 1: which copies get declarations and names

### 1.1 Declarations
A copy with a schematic variable, of terms or of types, in one of its concept premises gets a declaration of a kind only when, for what a
match of this kind's tool binds:
1. every schematic variable, of terms and of types, of all its concept premises occurs in it;
2. it contains at least one subterm whose type is the type of a concept.

- Any other copy is not affected: one without a concept premise, as `use_concept` makes at fixed structures, and one whose concept premises
  have no variable, as at a conditional instance without parameters (`concept cnd ⟹ ?x + 0 = ?x`). Such a premise names its structure
  itself and asks the same at every match. `use_concept` could not bring these rules back, since it skips a group that an open site has on
  the same term (`sites_of_group`).
- The handler states what a match binds. The record `handler` gets one more field,
  `rules: Proof.context -> thm -> {prems: term list, bound: term list} list`: the rules that the tool makes of the theorem, each with its
  premises and the terms that a match binds. Each rule is judged by its own premises, since a tool may rename the variables of the copy. Every
  rule must meet both conditions. No entry means that this rule does not judge the declaration, which then counts as meeting it.
  - `simp`, `iff`: each of the `rewrite_rules`; bound: the left side and, for a statement of a registered relation, the relation (E 5).
  - `cong`: one entry; bound: the relation of the conclusion and the left side (`concl` and `lhs` of what `Simplifier.read_cong` gives).
  - The classical half of `iff`: `iff_left`. `intro`, `elim`: `matching_position`. `dest`: `first_premise`. One entry each.
  - `concept_intro`, which keeps its own acceptance rules in zone B, and `rule`: no entry.
  - The field `part`, by which a copy is compared with the general form, stays as it is.
- Where: one function in `concept_import.ML`, asked in `import_notes` beside `matched_pruned`, once for each addition whose handler declares
  at the place. `Add` requires the handler's `needed` and this rule. A declaration forced by `[concept_export]` requires neither (E 3.2: the
  marker is literal). `needed` keeps its meaning. So the rule holds at every place where copies are declared, and for handlers of other
  packages.
- An instance in a concept passes on to its concept what its handler needs and only this rule refuses: at a global instance the concept premise
  may have no variable left (`concept (ngm.nall nzi) ⟹ ngv UNIV`). There it is judged again. A view passes everything on, as today.
  Where the rule of the note is refused at its own place, no tool has it. At a host its copies are then compared, for `needed` and for
  "changed", with the rule of the concept and not with the rule of the note.
- The old exception for header assumptions is replaced by this rule, which accepts every copy that the old one accepts. `simp_needed` is then
  `sound_rewrite_rules` alone, and `Concept_Package.left_shows_instance` goes: it had no other use.
- The mark `header` then has no reader and goes too: the field of `judged` and of `note`, and the parameter of `own_note`,
  `theorems_of_facts` and `notes_of_facts`. The tests that read it ask whether the rule of the note, or the rule it originates from, is one of
  `Concept_Package.header_rules`.

### 1.2 Names
Names are given to facts, not to single theorems. At an import site, and by `use_concept K:`, the copies of a fact get its name when
- the fact is marked `[concept_export]`, as today; or
- the fact has a name, and for at least one of its copies all of these hold: some handler judges a declaration of it there, so that it is
  made anyway; it is changed; and at least one of the judged declarations meets 1.1, whether or not its handler needs it.
  Example: `unitsI [intro]` at `int.group` is not declared, because its conclusion is unchanged, but it is named.

All copies of the fact made there are then bound, in the order of the notes, except trivial and empty ones, as today. They are made anyway
for the declarations of the fact, and a mark that comes later finds the name complete. Of several facts by one name, only the copies of
the one that the name means are asked (the existing filter `meant`).

- A copy is *changed* when its statement is not an instance (one-way matching, types included) of the general form, both taken without all
  their concept premises (`Concept_Reasoner.is_concept_premise`), not only the one that is filled. This is one exported function (its signature below),
  next to `needed_by_part` in `concept_import.ML`; 3.1 to 3.3 and part 4 use the same one. `concept_premise` is exported too.
  - Since `contrib/concept` b1d63fe (the owner's ruling, design E 3.2): a copy is changed too where its statement is an instance of
    the general form only with `?S` on a term `w` other than the filled structure term and `C w` cannot be proved there. The
    function is `Concept_Import.is_changed : theory -> {general, copy, holds} -> bool`; the caller gives `holds`, the test of `C w`
    in its own context (record_use, the trigger's choice and `copy_at`, the estimate of `Concept_Match`).
- No copy is made for a name. A lemma without a declaration and without the mark gets none (`foo[xOF K]`, `foo[of_concept "…"]`).
- The rules for names stay those of E 7.4 as implemented for marked lemmas: the segment of the concept, the first bound name stays, several
  theorems of one fact. Propositions are not compared: two lemmas whose copies at a site have the same proposition both get their names there.
- `note` gets the binding of its fact whether marked or not, and a flag for the mark; today `export: binding option` says both. Where the fact
  has no binding (`declare foo [simp]`), the name hint gives it, as today for a marked note. For an unmarked note it does so only when the
  hint names the fact that is declared: that fact has the theorem, up to renaming (`Facts.lookup`, `Thm.equiv_thm`; asked before the concept
  premise is moved), all its theorems are declared in the same command, and it lies directly below the theory or the concept of the note.
  - So header notes (`C ?S ⟹ A ≡ True`) and rules made by `of_concept` or xOF, which keep the hint of the rule they are made of, have no name.
  - Nor has `declare foo(2) [simp]`: a fact is named as a whole. Nor `declare (in ring) add.foo [simp]`: as `foo` it would hide the `foo` of the
    ring, and the copy of the view has its own name `add.foo`. These two clauses are to be confirmed by the owner.
- A name that an earlier theory has bound for the same copies stays; a later `declare` does not bind it again. In a proof a second
  `use_concept K:` hides the names of the first, as `have` does.
- The binding of a header assumption is the one written in the header, without the segment of its concept that the stored fact has: the copy
  is `x.C.a`, short `x.a` (E 7.4).
- A copy that only has a name is not held at the site: a site holds what it declares and the copy of a note with inner attributes
  (E 7.3), and `of_concept` and xOF make every copy now (E 10.3). The table `named` of a site keeps with each name, next to the
  concept, the keys of the copies bound by it: `named: (string * term list) Symtab.table`. `Index` holds the named copies, by the
  proposition of the rule as its note has it (E 7.3). Setting a name, dropping it in `complete_sites` and merging two sites stay as
  they are. (`contrib/concept` 0be96bc, `concept_E_import/of_concept_make_now_20261229/OF_CONCEPT_MAKE_NOW_PLAN.md`.)
- In the context of an instance a short name may now mean the named copy, whose concept premise on the instance is gone; a premise on another
  structure stays. `r[of_concept _]` and `r[of_concept]` return such a copy as it is, and so a rule without a concept premise; with a
  proposition the approved error stays. To be confirmed by the owner.
- One function gives the name that the copy that a concept fact means for a rule has at its site, if any:
  `name_of_copy: theory -> thm -> term -> Thm_Name.T option`. It takes the proposition of the concept fact, so nothing has to be
  proved to ask it. It looks the rule up, as its note has it, in `Index` (E 7.3), also where the copy came through a view with a
  qualifier. A copy whose name went to a newer site or was taken has none. Parts 3 and 4 ask this function.
- This replaces E 3.2's first rule and section 14 item 12.3. E's rule that a copy with the proposition of a named copy is not bound is dropped.

### 1.3 The mark for the semantic search
- The copies that an import binds to a name or hands to a declaration carry a tag (`Thm.tag_rule`); an exported test reads it. `of_concept`
  and xOF make an unmarked copy.
- `iff` makes its classical rules by inferences that drop all tags; the search leaves out classical rules without a name hint, so nothing is needed.
- Agreed with the owner of the search plan (`PATTERN_PLACEHOLDER_PLAN.md` 7.1, 10.3). The function that makes copies for search results comes
  with part 3.

### 1.4 Tests
- `tests/Import`, declarations:
  - the pairs of the draft's section 9: at a sub-structure of an abstract structure `𝟭 ∈ ?H` and closure declared, and at an integer
    sub-structure not; `?H ≠ {}` not; a view; each kind of declaration;
  - a conditional instance with a number parameter: the rules whose match shows no structure are neither declared nor named, and
    `use_concept` at a fixed number declares them;
  - a conditional instance without parameters: the declarations stay as today (the checks at `cnd`, at `mc` and at the dual of `natle` are kept);
  - a nested instance with a parameter that only the relation of a statement has: its cong rule and its simp rule of that relation are both
    declared;
  - a handler registered as by another package, with `needed_by_part`: its declaration is left out where 1.1 fails;
  - `[concept_export]` literal.
- `tests/Import`, names:
  - `unitsI [intro]` at `int.group` is named and not declared; a lemma without a declaration has no name; `use_concept K:`;
  - a declared lemma with a second concept premise, as `two_blk9`: at an instance whose field is not marked `[simp]` the copy is not changed and
    has no name; where it is changed it has one;
  - a header assumption with `[simp]` at an instance without a premise: `x.a` means the assumption and not `A ≡ True`; one without an
    attribute gets no name;
  - in a block, `foo [simp]` together with `declare foo[of_concept "…", simp]`: at a site opened later `x.foo` is the copy of `foo` itself;
  - a fact of two theorems with a declaration, the first unchanged at the site and the second changed: both are bound, in order;
    `declare foo [concept_export]` afterwards changes nothing at the open site, and a site opened later has both in the same order;
  - a merge; the function that tells whether a copy has a name, on a copy that has its name and on one whose name went to a newer site
    (`Merge2_E`).
- The mark: on a named copy, on a member of a named collection and on a rule of the claset; not on what `of_concept` and xOF give.
- The recorded outputs (`*.out`) that change are read one by one; the report lists each change with its reason.
- The design documents follow. In E: 3.2, the second item of 3.6, the mark in 4.1 and 8.6 (and `bound` in 4.1), the item on header notes in section
  5, 14 item 12.3, 15 item 33. In `CONCEPT_DESIGN_A_DECLARATION.md`: the entry of `left_shows_instance` goes; zone A is told.

## 2. Part 2: the feature sledgehammer_fact_trigger

In `src/HOL/Tools/Sledgehammer/sledgehammer_mepo.ML` (and its README, tests, and the two lists of the package).

```ML
type candidate =
  {name : unit -> string, thm : thm lazy, prop : term, stature : stature,
   apart : {theory : string, order : int} option}

type trigger_input =
  {ctxt, hyp_ts, concl_t, new_consts, rel_consts, accepted,
   new_accepted : lazy_fact list,
   facts : lazy_fact list}      (*the facts that MePo was given*)
```

`new_accepted`: the facts that the round just before this call accepted, in the order accepted; empty in the first call, which runs before round
0. So `accepted` is `rev new_accepted` followed by the earlier `accepted`. Reason: a trigger is a pure function, and concept's trigger of zone B
takes structure terms from the facts accepted in the round before (the owner, 2026-12-21, at the request of concept B1).

`apart = NONE` behaves exactly as today. For `SOME {theory, order}`:
1. It is scored with the pseudo-constant of `theory` instead of the goal's theory.
2. Its frequencies come from the pool's table plus the occurrences in all distinct kept-apart candidates offered before the same round, so that
   candidates offered together are weighed alike. The table is stored with the candidate, as `Generated` does today, and does not change
   afterwards. The other items keep their tables.
3. In a round, after `take_most_relevant` has run on the other items, it is accepted when its weight reaches the threshold and, where the limits
   left other items out, the weight of the last item taken.
4. Over the whole call at most `min (limit, max_facts div 4)` are accepted, best weight first, then smaller `order`. `limit` is a
   configuration option of the feature, default 64. `0` switches them off.
5. It adds nothing to the choice of the other facts: no constant to the relevant ones, no step of the threshold, no place of `remaining_max`, no
   entry in a trigger's `accepted` or `new_accepted`. A round in which only such candidates pass counts for the others as a round in which nothing passed.
6. Position: by weight within its round, before another item of equal weight, among themselves by `order`.
   Then, on the whole list and before `insert_special_facts`: a kept-apart candidate is put out only when no more of them than of the other items
   stand before it; otherwise it waits, and the following other items move up. Waiting ones keep their order, and all follow when no other item is
   left. So the first n places hold at most ⌈n/2⌉ of them, none moves forward, no other item moves back, and the cut list holds the same facts.
   Reason: 64 copies of equal weight at the top filled every slice of up to 64 facts, and a goal that all provers solve with today's list was lost.
   Zone A1's acceptance runs confirmed this step at fixed cuts of the prototype's lists. Its check M3, with the production trigger and the real
   file through whole default calls, MaSh on and off, keeps it: both placements prove all 13 goals every time, and on the six goals where copies
   move the step is never later (`concept_A_dynamic_rank_2026-12-17/checks/REPORT_M123.md`). Gain and harm on real text are measured by the
   experiments.
7. The merged list goes through MePo's `insert_special_facts` as it stands. `ext` and the set axioms are added when the goal or an accepted fact, a
   copy included, calls for them; they go to index 45 of the merged list and always fit within `max_facts`. One clause changes: a list that gets no
   special facts is cut too (`insert_into_facts accepts [] = take max_facts accepts`). `thm` is forced only for accepted candidates, `name` only for
   returned ones.
8. `origin` stays `From_Trigger`, so the mesh and MaSh's list treat them as generated facts.
9. Kept-apart candidates with the same `prop` up to renaming count once, as ordinary candidates do today: the first one offered stays, and a later
   one is not counted into the table of point 2 either. The two kinds are not compared with each other, so each has its own table of the
   statements seen.

Invariant, tested through `mepo_suggested_facts_with_origin`, also with an ordinary candidate that has the `prop` of a kept-apart one: leave the
kept-apart candidates and the four special facts out of the result. What remains is a prefix of what MePo returns without these candidates, the special
facts left out there too, and all of it when the result is shorter than `max_facts`.
Also tested: on a goal with `∈`, with more candidates than the limit and `max_facts` = 50, the set axioms are in the result; a kept-apart candidate
offered before a later round, with a constant that occurs neither in the pool nor in an earlier candidate; a round 0 that is tried again after only
kept-apart candidates passed, with several pool facts of equal weight.

Template: zone A1's measured copy `concept_A_dynamic_rank_2026-12-17/item1/dmepo.ML`, for the rules only. The change is made inside Isabelle's file as it
is, and the difference to that file is kept small.
- Taken over, inside `iter`: the split of a round's passing items into kept-apart and other ones; the weight `cut`; the round in which only kept-apart
  candidates pass; the running limit, and the removal of the remaining kept-apart candidates once it is used up.
- Left out: `cand`, `Apart`, `entry`, `segment`, `options`, `sort_cands`, `merge_round`, `finish`, `limited`, `take_others`, `chop_others`, the
  template's final cut, and the iteration and pass numbers. They served the measurement, or point 7 makes them unnecessary.
- A kept-apart candidate is a `Generated` item whose `#apart` is set; it comes from the triggers, through `add_candidate`. The order of point 6 is MePo's
  own sort by weight, which is stable, applied to the accepted kept-apart items (sorted by weight, then `order`) followed by the other accepted items.
- When round 0 is tried again after only kept-apart candidates passed, it goes on with that round's rejected items, put back in their old order
  (`relevant` collects them reversed, and the order decides between facts of equal weight). So candidates need no identifiers.
- `iter` returns each accepted fact with whether it was kept apart, for the last step of point 6; MePo's trace messages stay.

Around it:
- A feature of Isabelle is changed only in its private tree, by the rules of the skill `isabelle-patch-feature`. The change reaches concept's tree by
  merging the chain sledgehammer_fact_trigger, default_fact_qualifiers, global_form, generic_mksimps, extended_cong, search_visibility, concept.
  Each merge is committed only in a clean tree. No release. The owner has this session make every merge of the chain (2026-12-21).
- Outside the feature three places write a candidate, and all pass `apart = NONE`: the trigger `concept_selector` in `concept_type.ML`, whose pattern
  also gets the fields `facts` and `new_accepted`, which it ignores; concept B1's trigger in `concept_fact.ML`, which B1 changes in step with the merge
  into concept; and `Test/Test_Fast_Mepo_Trigger.thy` of auto_sledgehammer, whose opening text then says that it needs an Isabelle with this field.
- The names `apart`, `facts`, `new_accepted` and the option `sledgehammer_mepo_max_apart` are approved by the owner (2026-12-21). The README text is
  not yet.

## 3. Part 3: dynamic import

### 3.1 The type layer's functions (zone A1)
`CONCEPT_A_GOAL_MATCHING_PLAN.md`, reviewed on its own and accepted: `structures` and `matches` in a new file `concept_match.ML`, loaded after
`concept_import.ML`. Required of them:
- A fact of the pool counts as global unless it has no name hint or its name hint is a local one (`local.…`). The stature does not say it:
  auto_sledgehammer's pool marks every fact `Local`. The trigger passes the facts that are not global; chained facts with a local name hint or
  none are among them.
- In the structure term, the variables that the context does not fix and the variables bound inside a goal term are schematic, as `redexes` in
  `concept_type.ML` makes them (the same function is used). Only the structure term is changed, not the goal terms. A structure whose concept fact is
  then not proved without conditions is dropped.
- The concept fact of a match, `A u`, is proved by the function behind the attribute `concept_fact`, so that the theorem handed over and the theorem
  of the name agree.

### 3.2 The trigger (zone E, in a new file `concept_import_trigger.ML`, after `concept_match.ML`)
- Registered with `Sledgehammer_MePo.add_trigger`; answers only the call before the first round.
- Drops, before it asks for the estimate,
  - pairs whose copy has a name at its site (the function of 1.2, asked in the selector Simpset's writing of the structure term);
  - pairs that the cache refuses (3.3);
  - pairs of a structure read from values that miss a value in the goal and are not used.
- Drops, after it,
  - pairs without an estimate (not valid, `True`, or not changed);
  - candidates whose `prop` is, up to renaming of schematic variables (`Sledgehammer_Fact.normalize_vars`), the proposition of a fact of `facts`
    that is not global. These are the copies that `use_concept K:` has named, which no site records (at a term whose site has a premise, or
    that has no site), and copies that the user has noted. A copy chained in place, `using r[of_concept "D t"]`, keeps the name hint of `r`,
    counts as global and is not recognized: one place is lost (`concept_E_import/part34_redo_20261225/decision_fable_2.md` 2.5).
    Also the proposition of a copy that an import has named (the mark of 1.3): at `group.sub int.group H` a rule that does not speak of `H`
    states what its named copy at `int.group` states. Where an estimate differs from its copy, one place is lost and nothing else.
- Candidate:
  - `name` is the pool's name of the rule with the attribute `of_concept "A u"`, joined by `Sledgehammer_Util.add_attribs_to_name`. The text is printed by
    `Concept_Type.text_of`, once per structure; a structure without a text that reads back is dropped, as the trigger `concept_selector` does.
  - Where the cache holds a valid copy of the rule at this `A u`, `thm` is that copy and `prop` its proposition, β-η-contracted as the estimate is
    (MePo's score depends on the form). Else `thm` is lazy, the function
    behind the attribute (`of_concept_copy`) applied to the proved `A u`, and `prop` is the estimate.
  - `stature` is (Global, General). `theory` is that of the rule, read from its name and not from the theorem, which auto_sledgehammer's pool
    transfers to the current theory.
  - `order` ranks by applies, used, size. The list is returned in this order, so that of several candidates with the same estimate the used one stays.
- At most 256 candidates are offered, the first of the order (`val max_candidates = 256`, between the sort and the numbering; no option). The rule
  `trigger_experiment_2026-12-18/ruling.md` section 2 (b) asked for the cap with X1's lists made again; cap-256 (2026-12-23) did that and passed its
  control (`x1/cap_256_host_20261223/HOST.md`), so no further remake is made (`concept_E_import/part34_redo_20261225/decision_fable.md` 2.2).
- The set of known propositions (the second item of "Drops, after it") is built β-η-contracted, as the statement it is compared with.
- auto_sledgehammer's `run_mepo_and_render` takes `hyp_ts` and `concl_t` from `ATP_Util.strip_subgoal`, as Sledgehammer does (committed, a1c2afd;
  before it, the parameters of the subgoal were passed as loose bound variables, whose types are lost, so no structure that contained one was found).
- In the same file, for the semantic search: the copy of a rule at a concept fact, perhaps under parameters and conditions, with the name by which a
  proof text gives it (its name at a site, else the attribute on the rule). It records no use.

### 3.3 The cache (in a new file `concept_import_cache.ML`, before `concept_import.ML`, whose attribute records the uses)
- A `Synchronized.var` with two tables, 1024 entries each, least recently used first:
  - *used*: the key is (rule name and index, skeleton of `A u` without its types: `Concept_Type.skeleton … 0`, each argument a variable of its own),
    the value is the time of last use. It holds no copy.
  - *made*: the key is (rule name and index, `A u` itself, types included), only where the structure is closed and the fact has no hypotheses. The value
    is the time of last use, the selector Simpset of the theory in which the copy was made, and the result: the copy without its context, or, where
    it turned out trivial or not changed (1.2), a refusal with the `Context.theory_id` of that theory.
- An entry of *made*, copy or refusal, is valid in the theory it was made in and in those that descend from it (`Context.subthy_id`, as in
  `Concept_Type.cache`), as long as their selector Simpset is the same one (`pointer_eq`, as `Selector_Simpset.merge` compares), and for a rule that
  states what the rule it was made of states: the entry keeps that proposition, and a hit asks `aconv` (`record_copy` and `copy_made` take the rule
  besides the place). An entry that is not valid is ignored, and the next making replaces it. A hit refreshes its own entry only while it is still
  the one read (`touch`). The type layer only exports `selector_simpset_of`.
- A pair counts as used when its skeleton is in *used*. It is refused only by a valid refusal for its own `A u`: the skeleton does not decide whether a
  copy is trivial (`m_closed` is trivial at `group.sub int.group UNIV` and not at other subgroups). A copy that turns out trivial or not changed is
  handed out that once. At a structure that is not closed nothing is remembered; there the tests on the estimate have to do.
- The cache is ordinary state of the ML process, so a batch build saves it in the session image. This is wanted: the uses recorded in a library are
  there for the sessions built on it. Nothing empties it at the end of a build (tested: `trigger_experiment_2026-12-18/setup/REPORT.md`, test 5).
- Attributes never read the cache.
- Part 3 already records uses: its attribute `of_concept` does; part 4 adds xOF. A caller that does not hide the context, as Mirabelle or a harness
  that calls `Sledgehammer.run_sledgehammer` itself, records the facts of the proofs that it preplays. A run that must not depend on history sets
  `concept_import_cache = false`.

### 3.4 Tests
- Two goals in a row at two closed arguments of one instance (`int_mod 5`, `int_mod 7`), and at two types of a polymorphic instance, where each gets the
  copy that its name denotes; a trivial copy does not refuse the rule at another argument (the test's analogue: a refusal at `md 5` that does
  not refuse at `md 7`); after a `[concept_import_simp]` rule is added, a stored copy and a refusal are no longer used.
- A subgoal `⋀n. …` about an instance with the parameter `n`, through Sledgehammer's route: the name evaluates to the candidate's theorem, and the
  proof text proves the subgoal. Through auto_sledgehammer's route: by hand before the landing (section 6), in the theory of the by-hand check of section 4.
- Added to the held test: more than 256 offered pairs give 256 candidates numbered 0 to 255; after a call that made the copy of a rule at `md 5`, a fact
  with that rule's name hint and the statement of another gets no made copy there, and its candidate's theorem agrees with its name
  (`concept_E_import/part34_redo_20261225/decision_fable.md` 2.3); with `concept_import_cache = false` a call leaves
  `copy_made` empty and a recorded use does not change the order; `r[where x = e, of_concept "D t"]` records nothing.
- A name must give its candidate's theorem (the owner's standard for replays, status lines): the test's check that they agree stays on every
  offered candidate.
- In a proof with `use_concept K: "D t"` the trigger offers no rule whose copy `K` has named, and still offers the other rules at `t`; with
  `use_concept "D t"`, which names nothing, it offers them all; on auto_sledgehammer's pool a global instance does not count as given by the proof.
  Tested at an instance whose site has a premise (a conditional instance at a number): there the fact has no name of the site. At a site without
  a premise the copies have the site's names, `K` names none of them and the list is that of the theory (tested at `md 6`).

## 4. Part 4: recording uses

- An evaluation of xOF or `of_concept` in a context that is visible (`Context_Position.is_visible`) records a use when all of these hold:
  - Read from the rule as given to the attribute, since xOF may instantiate the variable of its first concept premise by filling another premise
    first: it has the name of a global fact and is an instance of it; it has a first concept premise of Pure, on a variable (an iff as given has
    none, and a concept premise that only reading the conclusion as a rule gives is none, so nothing is recorded there; the trigger offers a rule
    only by its first concept premise of Pure); the copy has no name at a site at that premise (the function of 1.2).
  - Read from the rule as it is where the fact fills its premise i: i is its first concept premise, and the copy is changed against it (1.2) and
    not trivial.
  - The skeleton is not a variable.
  Not `is_really_visible`: Isabelle evaluates the facts after `simp add:`, `intro:` and the like once only, and marks this evaluation as not real.
  Not recorded: a rule that has lost its name before, as in `r[where x = e, of_concept "D t"]`.
- xOF hands over the rule as it was given, because filling the other positions loses the name (E 10.2). `Concept.fill` gets one
  more field, `rule: thm`, meaning as in `Rule_Attributes.unfilled`: the rule as given. `Rule_Attributes.xOF` sets it where it calls the hooks
  (`rule = rule` in the record that `fun by hook …` builds). Since contrib/concept 1ef56be (zone A, 2026-12-23) xOF annotates its hook argument as
  `Concept.fill` and there is no `Rule_Attributes.fill`; the held copies `concept_E_import/part4_final/rule_attributes.ML` and
  `part4_uses_2026-12-18/rule_attributes.ML` still edit that type and are redone. The rule being filled stays the state of the hooks.
- The subscriber of `Concept.Copy_Rule` in `concept_import.ML` records the use. It reads the name, and whether the rule is an instance of the global
  fact, from `rule`. It reads the other conditions from the rule being filled: whether `i` is its first concept premise, and whether the copy is
  changed against it.
- Minilang's xOF calls the same hook, so its uses are recorded without a change there.
- A `fastforce` text of auto_sledgehammer records nothing: the owner, 2026-12-23, "Narrow" in question 2 of
  `concept_E_import/trigger_experiment_2026-12-18/ruling.md` (「好的，赞同你的建议」).
  Sledgehammer's texts and the user's own `xOF` and `of_concept` record as before.
- The owner, 2026-12-24: 「我建议要通用地设计，auto_sledgehammer 是不应该有任何特定于 concept 机制的东西」.
  So in recording uses the two packages share one thing only, and it is Pure's: whether the context is visible (`Context_Position`, the
  configuration option `visible`). Decided by Fable agents: `concept_E_import/narrow_fable_20261223/decision_fable.md` and `decision2_fable.md` (the latter under this requirement).
- auto_sledgehammer's existing concept code stays as it is: the owner, 2026-12-24, asked about each piece (「这些都没有问题」). That code is
  `Auto_Sledgehammer_Concept_Hooks` through the dynamic dispatcher, `with_concept_cache`, the reduction by `concept_fact (no_inst)` and
  `Test_Concept_Preprocessing`; it answers `decision2_fable.md` section 8 item 2.
- The condition of a recorded use does not change: the attribute is evaluated in a context that is visible. The package concept has no code for
  auto_sledgehammer. This condition is Isabelle's own way to tell the user's text from an evaluation that a tool makes: the `sledgehammer`
  command, `try0` and Nunchaku hide the context where they try methods (`Try0_HOL.silence_methods`); a locale hides it where it activates its notes.
- auto_sledgehammer gets a proof method `not_visible ‹m›` (the owner approved the name, 2026-12-24): the method text m, read and run in a
  context that is not visible. It passes the facts of the goal through and leaves the context of the proof state as it is, like
  `once_simprocs`: its parser sets `visible` to false and reads m with `Method.text_closure`; the method runs m by `Method.evaluate_runtime` in
  that context, as it must, since the facts after `insert` are evaluated again at the run (m is read a second time there, as under
  `once_simprocs`). It has no code and no comment about the package concept; its comment and description say the same as this item.
- What a context that is not visible means holds for m as a whole, its facts and its run: no warnings of the simplifier or the classical
  reasoner, and no markup of the names and facts inside the text where it stands in a theory (`Method.read` still marks the method
  language and its combinators, whatever the context).
- `render_fastforce` writes `(Auto_Sledgehammer.not_visible ‹…›)` around a text that names a selected fact: one that MePo took from the theory's
  pool or from a fact trigger (`From_Theory`, `From_Trigger`). A copy reaches a text only so, or from the user.
  A text with given facts only, the user's and the proof's, keeps today's form and is evaluated in sight as today.
- `run_mepo_and_render` labels the facts that MePo returns and that are not of its pool `From_Trigger`, as `staged_fastforce` does for "proof".
  Their roles do not change.
- So nothing is recorded wherever such a text is evaluated: at the trial, when the whole call verifies it, at a replay from a proof store
  (of `auto`, of `fast_mepo_tac`, of AoA, of PLPR), at Isa-Mini's replay of a recorded text, and in a theory into which the text is copied.
- Why the text and not the evaluator: verification and the proof stores handle the text of any branch alike, and a record of the proof store has
  no field for the branch. The proof store, its record and `eval_prf_str` do not change.
- Why no flag of its own for recorded uses: a tool that counts evaluations has to ask whether the context is visible anyway, and a second flag
  would be a second condition for every such tool. Why not the dynamic dispatcher: no value has to pass between the two packages.
- On the new branch the trial runs out of sight anyway (`concept_E_import/fastforce_design_2026-12-18/ruling.md`, 2.6); part 4 does not depend on it.
- Known limit: a fact with `xOF` or `of_concept` that the user gives to `auto_sledgehammer` is recorded where the search evaluates the user's
  facts, and in every text without selected facts. Inside a text with selected facts it is not recorded at a replay.
- No text in a proof store names a copy today (552 store files read), so no stored text changes meaning. Section 6 keeps it so: the method is in
  auto_sledgehammer before the trigger of part 3 puts copies into `fastforce` texts. So D1's and D2's rule for today's `render_fast_mepo_proof`
  is not needed, and it is not written: the port removes that function.
- The draft's sentence 「存下的 `fastforce` 文本以后重放时，里面的副本都算用过（多算几条，接受）」 (section 3) is superseded by these points.
- A configuration option switches the cache off: attributes record nothing, and the trigger neither reads nor fills it. What the trigger offers then
  depends only on the goal, the context and the pool.
- Test: `r[xOF f a]`, with an ordinary fact `a`, records the same key as `r[xOF f]`.
- Tests of `not_visible` (`decision2_fable.md` section 7):
  - `Test_Staged_Fastforce.thy`, on stock Isabelle: a probe attribute inside `not_visible ‹…›` is not applied in sight, in theory text and through
    `replay_mepo_proof`; the same text without the method is (positive control); a method after it in a sequence is in sight; with
    `once_simprocs` inside the text still proves its goal.
  - The same theory: the context that `replay_mepo_proof` hands back after a `not_visible ‹…›` text is visible; a chained fact reaches the
    inner text (an assert that fails if the facts are dropped).
  - The same theory: "plain" and "proof" texts keep today's form, a "theory" text begins with `(Auto_Sledgehammer.not_visible`, and a user's
    added fact in a "plain" text is applied in sight at a replay.
  - `Test_Fast_Mepo_Trigger.thy`, a goal that the triggers' facts prove: the proving text names `g_eq2[ff_probe]` and begins with the method,
    and `ff_probe_in_sight` stays false after `replay_mepo_proof` in a visible context; positive control: the same text with the method taken
    out sets it (the ref reset in between). The check after the attempt stays.
  - The same theory: the `run_mepo_and_render` block on `gP 2 ⟹ gP (Suc 2)` also asserts that the text begins with
    `(Auto_Sledgehammer.not_visible`: the only test of the label `From_Trigger`.
  - Part 4's commit in auto_sledgehammer adds no line that names concept to its `.ML` and `.thy` files.
  - By hand, in the copy of concept's tree before the landing (section 6, through `staged_fastforce`): a copy in a "theory" text leaves
    `Concept_Import_Cache.is_used` false after a replay in sight; `by (simp add: r[of_concept "D t"])` makes it true.

## 5. Left out

- The Python side; `xwhere`; goal premises as a source of structures; copies on a skeleton with conditions; any change of MaSh; the semantic search's side
  (its `existing_copies`, `version` and the dispatcher's registration come with its consumer).
- A gate that lets one value be missing: measured with the common frequency table, it brings one more needed lemma in on two goals and about 60
  unneeded copies on three others.
- Places kept for copies that were never used. Known limit: where 64 used rules of one structure all apply to the goal, a rule that was never used
  does not get in, whatever the order.
- Overlap with the template trigger, to settle with B10 when B6's union is built: at a structure whose fields have values, this trigger and
  Sledgehammer's template trigger can offer the same law at the same concept fact (`…[of_concept …]` and `…[template_inst … K]`), and MePo
  does not notice; one of the two has to yield (B6's unification plan 2.12;
  `concept_B6_unification_2027-01-01/skipped_items/decision_fable.md`).

## 6. Order, checks, commits

1. Part 1 in `contrib/concept`, full test build, commit.
2. Part 2 in its private tree, its test session, commit; then the chain of merges (done). The field `rule` of `Concept.fill` moves to the landing of
   steps 6 and 7 (below).
3. Zone A1's functions.
4. The port of the new fastforce branch to `contrib/auto_sledgehammer`, under its own plan (`concept_E_import/fastforce_design_2026-12-18/ruling.md`
   section 4 item 8; phi's verdicts).
5. Part 4's side in auto_sledgehammer, as a commit of its own: the method `not_visible`, its use in `render_fastforce`, the label `From_Trigger` in
   `run_mepo_and_render`, and their tests (section 4). It needs nothing of the package concept: its tests run on stock Isabelle and on a tree
   with the fact trigger.
6. Part 3, not before step 5: from part 3 on, the trigger's copies reach `fastforce` texts and `of_concept` records where a text is evaluated in
   sight, and a text without the method stored in a proof store would record at every later replay.
7. Part 4 in the package (xOF records), landed with part 3. Steps 6 and 7 are done (15c18a5; c93b103, 2748455).

How steps 6 and 7 are done (decided by a Fable agent, `concept_E_import/part34_redo_20261225/decision_fable.md`, on the inventory beside it;
reviewed, `part34_redo_20261225/review_plan/judge.json`):
- Redone from the held code's deltas (`concept_E_import/exp_pkg/`, never whole files) against `contrib/concept` HEAD, in a clone of the package without
  other sessions' uncommitted work, and a copy of concept's private tree (5fd02e7) under its own `ISABELLE_IDENTIFIER`.
- First a control build of HEAD alone in the clone, on the copy as it is (HEAD does not compile on a Pure with the field). Its failures, if any,
  are listed and told to their owners. Then the field goes into the copy.
- `Concept_Type.skeleton` is called with `0`; the hunk of `concept_type.ML` is dropped (in HEAD since 3320922).
- The field `rule`: a commit of its own in the private tree (`rule` in `Concept.fill`). In the package two commits: first `rule = rule`
  (`rule_attributes.ML`) with `...` in the subscribers of `Concept.Fill_Premise` (`concept_package.ML`) and `Concept.Copy_Rule`
  (`concept_import.ML`); then parts 3 and 4 as one commit. The first is compiled with `Concept` in the copy too.
- Runs before the commit, in the copy; they pass when they add no failure to the control's:
  - `Concept` and the test sessions with the change;
  - auto_sledgehammer's `Test/` theories (`Test_Concept_Preprocessing` gets the production trigger);
  - the by-hand theory of section 4, in an ad-hoc session with parent `Auto_Sledgehammer`, `sessions Concept` and `options [parallel_proofs = 0]`
    (its checks read the cache after proofs in theory text);
  - in the same theory, auto_sledgehammer's route, modelled on the last block of `Test_Fast_Mepo_Trigger.thy`: with the production trigger,
    `staged_fastforce` on setup test 3's G1 `⋀n x. g n 0 (g n 0 x) = x` at `md n` (T3's world and goals, not its pool). A "theory" attempt whose
    facts include a copy (`From_Theory`) proves the subgoal; its text begins with `(Auto_Sledgehammer.not_visible` and proves the subgoal at
    `replay_mepo_proof`; `is_used` stays false after that replay in sight and becomes true after `by (simp add: r[of_concept "D t"])`.
    If no attempt with a copy proves the goal, it comes back for a ruling: copies would never reach auto_sledgehammer's texts.
    Not `run_mepo_and_render`, which the decision named: its production callers pass pools of local facts, on which the trigger offers nothing;
  - the cost of one recorded use, in place of the ruling's three builds with the cache on and off: `r[of_concept …]` and `r[xOF …]` evaluated a
    few thousand times in sight, the cache on and off, and the number of such evaluations in the test session that has the most of them.
    Back for a ruling if recording adds more than half the evaluation's own time, or more than 1 % to that session (that number times the
    added cost);
  - one console probe of `Concept_Import_Trigger.candidates` on W_Alg (back for a ruling above 20 ms without structures or 125 ms a
    structure). Done: without structures 6–12 ms; one structure 29–63 ms; the goal with two 78–120 ms in four runs and 168 ms in one under load
    (`part34_redo_20261225/decision_fable_2.md` 1).
- No remake of X1's lists, no rerun of X2 or X3, none of the ruling's three builds. Then one code review of the whole landing; fixes, and the
  affected runs again.
- The landing, in this order:
  1. Not before the owner's order to move daily (the new files and the names are approved, status lines). He gave it on 2026-12-26
     (「可以，提交后紧接着移动 daily」).
  2. Told before:
     - zone A, which owns `rule_attributes.ML` and `concept_package.ML`;
     - concept B2, whose uncommitted work is in `concept_import.ML`, and to whom word was promised before `of_concept_copy` is exported and the
       attribute `of_concept` calls `record_use` (`concept_E_import/HANDOFF_2026-12-20.md`:208);
     - every session on concept's tree and on daily (the notice of the move of daily, SKILL 3.5 step 2, goes out here);
     - the sessions that keep private copies of the package (the semantic search's under `contrib/Semantic_Embedding/ai-artifacts/`).
  3. Holding concept's build lock (`~/.isabelle/Isabelle2026-concept/build.lock`) once, from the first edit to the end of step 4: the field's
     hunks into concept's private tree, then the package hunks into the shared working tree, by exact edits; other sessions' hunks stay unstaged.
  4. `Concept` and the test sessions on concept's tree. B1's and B2's uncommitted work is in the tree; the commit message says so, as 5cb9cb2 does.
  5. Commits: the field in the private tree; then the two package commits, each staged to equal its counterpart in the clone
     (`git diff --cached --quiet --ignore-submodules=none <commit>` exits 0). The tree pointers stay as HEAD has them.
  6. Push both to origin.
  7. Move daily at once, by SKILL 3.5 (dev_patches first). The shared tree builds `Concept` from the same package directory, and daily's Pure
     has no field `rule`, so from the landing on `Concept` does not compile on daily until daily moves.
- If the package HEAD or concept's private tree has moved since the clone and the copy were made, our commits are redone on top of them in the
  clone and the copy, and `Concept` and the test sessions are built again there; the other runs repeat only where that changed our hunks.
- Told afterwards: the keepers of `CONCEPT_DESIGN_INDEX.md` 5.5 (the type `fill`) and of `CONCEPT_PLAN_INDEX.md` (`Concept.Fill_Premise`);
  concept B2, zone A and the semantic search, that the package is testable (`existing_copies` is the semantic search's); the sessions that run
  evaluations (a run that must not depend on history sets `concept_import_cache = false`).

- Each part gets a code review before its commit. New files wait for the owner's approval, file by file. Builds run on this machine: one at a
  time, at least 8 threads, `nice`, in a systemd scope. Builds in concept's tree hold `~/.isabelle/Isabelle2026-concept/build.lock`, which zone A1's
  timed runs hold too; before a build in another tree zone A1 is asked.
- New tests compare behaviour; time is checked for part 1 (the import tests' total) and part 3: X1's figure on cslh19 (trigger 31.4 ms at the 95th
  percentile, `trigger_experiment_2026-12-18/x1_ruling.md`:34) stays the measured value, and the redone code gets the W_Alg probe above.
