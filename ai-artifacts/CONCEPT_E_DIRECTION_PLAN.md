# Plan: which declarations import withholds — the direction check and the pattern test

By concept E2 (a fork of concept E). Begun 2026-12-24, rewritten 2026-12-26. All times are UTC.
Part 1 is implemented: `contrib/concept` 92e8c2b, 2026-12-27; the test sessions pass (section 7, "Order").
Part 2 is implemented: `contrib/concept` 9183139, 2026-12-29; the 14 test sessions pass (section 9).
The candidate before part 1 was written on the package's f5b6714 (`W/impl`; section 8) and carried over to 4489498 (`W/port2`); trial variants before it.
Design E has both tests and what becomes of a withheld declaration, in English, written by the list of 4.6 on 2026-12-26 (committed together with this plan;
proofread by two Fable agents, their findings applied); since 2026-12-27 it has `generals` and step 2 following the note's way back (3.2, 3.3).

- Design E = `ai-artifacts/CONCEPT_DESIGN_E_IMPORT.md`. IM = `contrib/concept/concept_import.ML` at 9b14435.
- B3's plan = `ai-artifacts/TEMPLATE_RULE_PLAN.md` (template rules; built, `contrib/template_rules`).
- `W` = `ai-artifacts/concept_E_import/direction_20261224/`: scratch, never committed; trial variants, probes, reports (`W/README.md`).
  How the design came about (proposals, discussions, rulings) is in `W/PLAN_before_2026-12-26.md`, this plan before its rewrite, and in the reports named in section 8.
- Words as in design E: note, copy, import site, general form, original rule, criterion, handler, host, view, nested concept instance, instance context, premise q, marked note.
  *What a match binds* of a rule that the tool of a declaration makes of a theorem (design E 4.1, the handler's `rules`):
  the left side for `simp`, `iff` and `cong`, with the relation where the rule rewrites under one;
  the matching position for `intro`, `elim` and `dest`; the compared premises for `trans` and `sym`.
  *Withheld*: not declared on account of one of the two tests of section 2.

**Status.**
- Settled by the owner, each stated at its item:
  - the direction check (2.1–2.6), adopted 2026-12-24 13:21:27,
    「可以，采用方向检查，建议先写一个单独的方案，在方案评审通过后再写入原本的 E 区计划第五节（写后要 run Fable agents to proofread）」;
    it is in design E, section 5;
  - a withheld declaration gives no warning (2026-12-24, 「接受」);
  - the pattern test beside it (2.7, 2.8), his idea of 2026-12-25,
    「也许我们可以引入一个机制允许声明一些 patterns，当看到这些 patterns 就认为是过度宽泛而不应该被作用 the attribute 而是应该 `[template [attribute]]`」;
    both tests (「我目前的直觉是两种方法都要」), the direction check as reviewed and without an exemption;
  - the pattern design: restrictions 1 and 2 of 2.7 (「接受前两个限制」), the two prefixes
    (「`?var_X` 的语义依旧为 匹配了一个 schematic variable」, 「用 `?bare_var_`」), the shipped pattern (「自带的用严的那条」),
    and E2's reading of the design in five points, confirmed on 2026-12-26 13:31:46 (「这五条对啊」; 2.7 items 1 and 3–6, 2.8);
  - clause (b) read strictly (2.7 item 6); what a pattern without a variable with a prefix withholds (2.7 item 7);
    the attribute `concept_import_too_general` and its texts (2.8);
  - the unit-group copy is withheld at its site and goes to the host with the note
    (「被拦下了只是不作用 the attribute … 但依旧可以记在 note 中，向后传递」, said of that copy; the outcome accepted, 4.2);
  - the lemma that a template application gives goes through the selector Simpset (9.11);
  - of part 2: only the first import site that withholds registers (9.4); the binding that zone E passes (9.10);
    which withheld declarations are registered (9.12);
  - for the time being: what is withheld and what is registered stay as they are, after the cost of the templates was measured (9.8, 9.9; 2026-12-28).
- Decided by E2 on his leave, not approved by him: 3.1, 4.2, 9.1, what follows from 2.7 item 7 (4.2, 9.1, 9.5, 6.16),
  and that part 1 lands before part 2 (2026-12-24 16:09:04, 「都可以，但最后 B3 E2 都要做的，你自决好了」).
- Decided by E2 on his leave (2026-12-29): what a deletion does to a registered rule (9.7;
  「这个我觉得其实无所谓，所以交给你自决，我认为可有可无」);
  that a rule keeps its first name, and that a declaration made again registers it again (9.6, 9.10;
  「交给你自决。我觉得都可以，最好按方便的简单的来」).
- Decided by Fable agents since, reported to him, not approved by him: `generals` and step 2 follow the note's way back (3.2 step 2, 3.3),
  which closes cost item 15; one pattern per attribute, how `del` prints and warns (2.7 item 8); what a pattern deleted between two sites leaves (6.11);
  the numbers of a fact of several theorems (design E 3.2).
- Reviews: the check, twice (`W/review_1`, `W/review_2`); sections 2.7–9 while they read a pattern as marking a variable (`W/review_3/judgement.md`);
  the corrected text (`W/review_4/judgement.md`): the design holds, its rulings are made here, no further round.
  The batch of runs it wanted is made on `syn_final4` (section 8), and the text as edited was read against the rulings by a fresh agent.
  The candidate's code and tests (`W/review_5_code/judgement.md`): one defect, comments, blind and missing checks, three sentences of text;
  all applied in the candidate's third round and here, no further round.
  The change of the candidate that makes `generals` and step 2 follow the note's way back (`W/review_6_way_back/judgement.md`): no defect;
  a tidy-up of the code, one test and corrections of text, made in the candidate's fifth round and here, no further round.
  The code and tests of part 2 (`ai-artifacts/concept_E_import/part2_20261229/review/result.json`): 20 concerns, 10 rulings;
  all that are zone E's are applied in the code and in section 9, no further round.
- **The library behind the figures.** The chain that concept B1 measures (sections 6 and 8) has homomorphisms as concepts with global instances
  (`mk_hom`, `mhom`, `ghom`, `rhom`, `modhom`) and views (`*_hom.source_*`, `*_hom.target_*`).
  The owner has decided that homomorphisms are ordinary definitions (to B3, 2026-12-26 07:03:44, 「我们已经把 ring_hom 讨论定为一个普通 definition 了」;
  `holc_A1_2026-12-16/flt_plan_research/hom_layers/DECISION.md`). So every figure at those sites describes the measured form, not the library to come;
  the four substructure sites are not touched by it.
  Import sites that remain (concept migration's account, as B3 passes it on; not checked by E2):
  the substructure instances (`group.subgroup`, `monoid.submonoid`, `ring.subring`, `module.submodule`), the component `ring.add`,
  the bridge `ring_tc`, and the ring and module quotients as far as they take their additive part from the group quotient.
  The corpus for the gate meanwhile: `group_development/` group, monoid_quotient, subgroup_others, whole_subgroup, coset, quotient, eq_one_sym;
  `ring_module/` ring, ring_sub, ring_calc, ring_quotient, module.
- Open: section 11.
- Part 2 (section 9) uses B3's package (`contrib/template_rules` 9a5a051) and concept's record for it (`contrib/concept` 32fc47a).
  What concept itself hands to the templates (9.11) is zone B's step and does not exist yet (section 11).
- **The direction of the template mechanism** (the owner weighed on 2026-12-26 07:24 whether the locale system is reused in its place;
  to E2 afterwards: 「方向已经定下了，请跟 B3 交流」). As B3's records have it (`TEMPLATE_RULE_PLAN.md` sections 5, 6, 9;
  `concept_B3_activation_2026-12-24/B3_handover_2026-12-25.md`, entries of 2026-12-26 08:05–10:59), confirmed by B3 to E2 on 2026-12-26 after 11:03.
  He has not said "no locale system" in one sentence: every decision he made after his question is one inside the template mechanism,
  and the Fable verdicts behind it (`locale_route_fable_1.md` … `_3.md` there) are his to overturn.
  Nothing of it touches part 1 or import itself (nested concept instances, views, global instances, `use_concept` are as they were):
  - not into locales; the package stays, and zone E's withheld copies still become template rules (B3's plan, section 9);
  - a chain rule is declared with `template_chain`, at distance 0 `template_chain!` (09:02:38); `apply_templates` in a rule's list is an error;
  - the attribute `apply_templates` is for the temporary use — a proof, the header of a block — and is an error where it is applied to a theory (09:28:29, 09:30:41);
  - the command `template_instantiation` is for the lasting use on a theory and a local theory (09:07:08):
    it makes the first layer and what `template_chain!` brings in (09:33:24); `(saturated N)` goes on to the end (10:32:26, 10:35:06);
  - no completion below theory level: a rule declared later meets only the facts recorded in the theory (B3 on his leave, 09:36:32);
  - concept hands on the concept facts that its forward extraction puts into the table, not what it proves backward on demand (B3 on his leave, 09:44:52);
  - the flag `auto_apply_templates_at_context` (default off; on in concept migration's work and in TAT): the opening of a context or of a concept or
    instance context applies templates to its assumptions under `forward_app_limit_at_context` (10:34:19, 10:42:17).
    With it off, concept's opening of a block or an instance context hands its axiom over as before, under the ordinary limit (11:08:55; 9.8).
  Section 9 is in line with these.
- Waiting on this plan:
  - B4: zone B's relaxation of its open item 待定 #12, and the second part of its change of what a give-up inside the closing of a condition does,
    go in only after this import is in the package. B4 measures on `W/syn_final/concept_import.ML` (106 declared copies at 24 sites on the library);
    `W/syn_final2` declares the same copies wherever the user declares no pattern.
    Tell B4 when the code is committed, and whenever a decision changes the declared copies.
  - concept E holds off on the two design files until the edit of design E is committed.

## 1. The problem

- A nested concept instance may give a field as a bare parameter: `concept_instance (in group) subgroup: group where carrier = "H" … for H`.
- The copy of semigroup's `closed [simp]` at `group.subgroup` is then
  `concept (subgroup ?S ?H) ⟹ ?x ∈ ?H ⟹ ?y ∈ ?H ⟹ ?x *⇘?S⇙ ?y ∈ ?H`.
  Its left side `?x *⇘?S⇙ ?y ∈ ?H` has the left side of the rule on the same structure, `?x *⇘?S⇙ ?y ∈ carrier ?S`, as an instance, with `?H := carrier ?S`.
- So simp tries the copy on every goal on which it tries the rule, and on every other `_ * _ ∈ A`; each time it searches for `concept (subgroup ?S A)`.
  On the rule's own goals the copy gives nothing: the search fails, or it succeeds and the result is the rule's.
- A failing closure goal `A ⊆ carrier ⟹ x ∈ A ⟹ y ∈ A ⟹ x * y ∈ A` in concept B1's run (section 8), today → with the check:
  group 0.13 s, abelian_group 1.6 s, the ring's `+` 3.7 s → each under 0.001 s.
  The module layer is not in that run; concept migration's own probe has 9.0 s there (one run, load 13).
- The two conditions of "shows its structure" (design E 5) let this copy through, as a match binds `?S` and `?H` and `?S` is a structure.
  They rest on the estimate that a wasted search costs about 0.5 ms and is rare; neither holds, since the most frequent goal is `_ ∈ carrier G` itself.
- The owner's idea (in concept B1's session, 2026-12-24 11:59:44, as B1 passed it on):
  「此外另一种思路是 import 是不是应该检查方向，是否 imported rule's conclusion/major premise 不应该 match the original rule's conclusion/major premise？」
- The direction check needs a rule of the tool that is written in the copy's constants. It does not see the copy that is too general
  where the instance is written in the host's own constants (`br.times ?S x y ∈ ?I`), where the operation is one that the host lacks,
  and for a rule of an ancestor where the copy writes no structure of the ancestor's type (three unit laws `?f 𝟭 = 𝟭` on the ported library).
  The pattern test reads the copy alone and sees these. It does not see the unit-group kind (6.2), which the check sees. So both.

## 2. The two tests

Items 1–6 are the direction check as reviewed; 7 and 8 are the pattern test.

1. **Instance.** As in section 5: one-way matching, with types. The terms that one match binds are compared together, under one substitution.
2. **The rules that the tool has, and one of them on a structure of the copy.**
   The tool has the general form and, for a note made at a site, also the original rule of the concept, on which the declaration was written.
   The copy is compared with each of the two by itself.
   Let `?S` be the structure term of the first concept premise of that rule, a variable.
   For a rule `t` that the tool makes of the copy and a rule `g` that it makes of that rule: `g` with `?S` replaced by a subterm `u` of what a match of `t` binds,
   `u` without loose bound variables and of a type that is an instance of the type of `?S`, the types of `g` instantiated with it.
3. **More general.** A rule `t` that the tool makes of the copy is more general than a rule that the tool has when both hold:
   - `t` is an instance of no rule that the tool makes of that rule;
   - some rule that the tool makes of that rule, as it is or on a structure of the copy, is an instance of `t`,
     by a match that puts a term which is no variable for a variable of the copy's concept premises (`?H := carrier ?S`).

   There the tool, on a goal of the rule, would search for a concept fact about a value that nobody wrote: `concept (subgroup S (carrier S))`.
   A copy whose concept premises have no variable is never more general in this sense.
   A rule whose only concept premise is its first one gives such a copy at an instance without a premise q, at one with only an `if` clause,
   and by `use_concept` at a fixed structure (also where a field is the identity: `?x ∈ {2..} ⟹ ?x ≠ 1`).
   A rule with a further concept premise, its own or that of a nested concept instance, keeps that premise's variables there.
4. **The check.** A declaration that its handler needs is not declared where a rule that the tool makes of its copy is more general than a rule that the tool has (2.3).
   One such rule is enough, as one rule that shows no structure is: a declaration is not split.
5. Why the second form of item 2 is needed: a rule of an ancestor has `?S` at the ancestor's type.
   `semigroup.closed` reads `mult ?S ?x ?y ∈ carrier ?S` with `?S` a semigroup; the copy at `group.subgroup` has
   `monoid.semigroup (group.monoid ?S)` at that position, which no match takes to a variable.
   The plain comparison alone left exactly `closed` and `one_closed` declared in the run `Strict_World` (section 8).
   The original rule is needed for a note that came through a view: at an instance in `group` of a concept with a view `source_monoid`
   the note reads `mult (source_monoid ?𝒮) ?x ?y` and the copy `mult (group.monoid ?S) ?x ?y ∈ ?H`;
   only `semigroup.closed` itself, on the structure that the copy writes, is an instance of the copy (run on a small world, section 8).
   It reaches a rule of an ancestor only where the copy writes a structure of the ancestor's type.
6. The reason, for design E: import puts a declaration into the writing of a place; it does not widen where the rule is tried.
   The more general statement is a rule about the parameters of an instance (the set of a substructure, the map of a homomorphism).
   It takes effect where a fact about a particular substructure is handed over: by `use_concept` today.
   On the place's own structure a copy may be more general than the rule, as a field given as `λx. x` disappears from it; that is the writing of the place, and it is declared.

**Examples for the direction check** (the first concept premise left out on the right):

| copy, what a match binds | the rule's | verdict of the check |
|---|---|---|
| `concept (subgroup ?S ?H) ⟹ … ⟹ ?x *⇘?S⇙ ?y ∈ ?H` | `?x *⇘?S⇙ ?y ∈ carrier ?S` | more general (`?H := carrier ?S`): not declared |
| `concept (subgroup ?S ?H) ⟹ 𝟭⇘?S⇙ ∈ ?H` | `𝟭⇘?S⇙ ∈ carrier ?S` | not declared |
| `concept (submodule ?S ?U) ⟹ … ⟹ ?a ⋅⇘?S⇙ ?v ∈ ?U` | `?a ⋅⇘?S⇙ ?v ∈ carrier ?S` | not declared |
| `concept (mhom ?M ?K ?f) ⟹ ?f 𝟭⇘?M⇙ = 𝟭⇘?K⇙` | `η ?S 𝟭⇘msource ?S⇙ = 𝟭⇘mtarget ?S⇙` | not declared (`?f := η ?S`) |
| `concept (inclusion ?S ?H) ⟹ … ⟹ ?x *⇘?S⇙ ?y ∈ ?H`, at an instance in `group` of a concept with a view `source_monoid` | the note's `mult (source_monoid ?𝒮) ?x ?y ∈ carrier …`; the original `?x *⇘?S⇙ ?y ∈ carrier ?S` | not declared (by the original rule) |
| `concept (subgroup ?S ?H) ⟹ ?H ≠ {}` | `carrier ?S ≠ {}` | not declared (today: the first condition of "shows its structure") |
| `concept (bm.units ?S) ⟹ … ⟹ (mult ?S ?x ?y = mult ?S ?x ?z) = (?y = ?z)` | `(mult ?G ?x ?y = mult ?G ?x ?z) = (?y = ?z)` in a group | not declared (`?S := bg.bm ?G`); the unit-group kind, 6.2 |
| `concept (subgroup ?S ?H) ⟹ … ⟹ 𝔯⇘group.subgroup ?S ?H⇙ ?N ?x ∈ ?H` | `𝔯⇘?S⇙ ?N ?x ∈ carrier ?S` | declared: on `group.subgroup ?S ?H` the rule's ends in `carrier (group.subgroup ?S ?H)`, no instance of `… ∈ ?H` with the same `?H` |
| `concept (x ?n) ⟹ 0 ≤ mult (x ?n) ?x ?y`, at an instance with `norm = λx. x` (transparent) and `mult` not transparent | `0 ≤ mult ?S (norm ?S ?x) (norm ?S ?y)` | declared: the match gives `?n` itself |
| `… ⟹ nrel ?S ?N (fold_on ?A ?x) _`, a rule under the relation `nrel ?S ?N` | `rel ?S (fold_on (carrier ?S) ?x) _` | declared: another relation |
| `concept (quot ?S ?N) ⟹ … ⟹ swM ?S ?N ?x ?y ∈ swK ?S ?N` | `mult ?S ?x ?y ∈ carrier ?S` | declared: other constants |
| `- (- ?x) = ?x` at `int.group` | `inv ?S (inv ?S ?x)` | declared: no variable in a concept premise |
| `ring ?S ⟹ … ⟹ plus ?S ?x (zero ?S) = ?x` at the view `ring.add` (the example of 3.4) | `mult ?S ?x (one ?S)` | declared: other constants |

7. **The pattern test.** It reads the copy alone.
   Let `r` be a rule that the tool makes of the copy (the handler's `rules`), `V` the schematic term variables of the concept premises of `r`,
   and `B` what a match of `r` binds.
   1. Only variables of `V` count (the owner: restriction 1). A variable in no concept premise never counts: no template rule could give it a value.
   2. Only `B` is read (restriction 2).
   3. **Places that a pattern names.** A declared pattern *fits* a subterm of `B` by the one-way matching of item 1 (`Pattern.match`, with types, up to eta),
      the bound variables of `B` taken as fixed, where every variable of it named `?var_…` or `?bare_var_…`, if it has any, gets a variable of `V`.
      An occurrence of a schematic variable in `B` is at such a place where
      - (a) a declared pattern fits a subterm of `B` and the occurrence is what one of these variables got.
        What `_` and the other variables of the pattern got is read on like the rest of `B`.
        Every declared pattern that fits counts, whether or not it also matches (item 4): "bare" is defined by the places, so a place cannot ask for it;
      - (b) built in: an application of a variable of `V` whose arguments are not distinct bound variables (outside Isabelle's higher-order patterns):
        its head, and each argument that is itself a schematic variable. The other arguments are read on.
      A variable is **bare** in `B` when it occurs in `B` and every occurrence of it is at such a place.
   4. **A declared pattern matches** a subterm of `B` where it fits and every variable of it named `?bare_var_…` got a variable that is bare in `B`.
      `r` is **too general** where a declared pattern matches a subterm of `B`, or where a variable of `V` that has an occurrence at a place of clause (b) is bare in `B`.
      The test fires when some rule of the copy is too general. A declaration is not split. The verdict is of the rule.
   5. The two prefixes are the owner's: `?var_X` matches a schematic variable; `?bare_var_X` matches a schematic variable that is bare.
      A pattern may have none of them or several (item 8). With several it matches only where every one meets its condition,
      so `sp3 ?var_A ?bare_var_B _` does not match `sp3 ?K ?J t` where `?J` is not bare;
      with none it matches wherever it fits (both confirmed by the owner, 2026-12-26 13:39:11, 「1，2 对」).
      Bare: every occurrence of the variable is at a place that a pattern names, so `?H` in `x ∈ ?H ∧ y ∈ ?H` is bare;
      put to him with this example on 2026-12-25 12:52:53 and 12:54:58, before he chose the prefix and the strict pattern (13:12:28, 「用 `?bare_var_`，自带的用严的那条」).
   6. Clause (b) reads as a `?bare_var_` place, as the four Fable agents proposed it: the owner, 2026-12-26 11:21:48, 「可以，按严的读法」.
      The detail on the argument stood in the text he approved (2026-12-26 11:09:45, 11:21:48).
      His requirement with it (11:08:33): `?f x` for a term `x` that is no bound variable is too general — 「应该算」; clause (b) has it so, a constant,
      a fixed variable, a schematic variable or a compound term as argument alike (run on the library: `?f 𝟭⇘?M⇙ = 𝟭⇘?K⇙`).
      It is Isabelle's own line: a term whose head is a variable is indexed as a variable (`Pure/net.ML`), and a left side that is no pattern
      is matched first-order, so `?f ?x` fits any application, with `?f` the function and `?x` its last argument (`Pure/raw_simplifier.ML` 318).
   7. What follows, under the shipped pattern `_ ∈ ?bare_var_X`:
      - `x ⊗⇘?G⇙ y ∈ ?H`, `br.times ?S x x ∉ ?I`, `?x ∈ ?I ∧ br.times ?S ?x ?x ∈ ?I`, `{x ∈ ?H. binv ?S x = x}`: too general.
      - `?f 𝟭⇘?M⇙ = 𝟭⇘?K⇙` and `?f ?x`: too general, by clause (b) at `?f`.
        An application whose head is in no concept premise is no such place, so `?P ?a` is not too general on account of `?a` (item 1).
        `λx. P (?f x)`: not, by this test; where the direction check has a rule it still withholds such a copy (`?f := η ?S`, 2.3).
      - `𝔯⇘group.sub ?G ?H⇙ ?N ?x ∈ ?H`: not too general, as `?H` also stands inside the structure term. Once a user declares `_ ∈ ?var_X`, it is.
      - A variable of `V` that does not occur in `B` stays with "shows its structure", condition 1.
      - A copy whose concept premises have no schematic term variable (2.3 says where such copies arise) is withheld by nothing that reads `V`:
        not by the direction check, a pattern with a variable with a prefix, or clause (b).
        **A pattern without a variable with a prefix withholds it wherever it fits**: the owner, 2026-12-26 15:26:33,
        「拦，维持 patterns 的语义不变。你可以说大多数情况用户不会写不带前缀变量的 pattern，但一旦写了，不要瞎搞，维持自然语义」.
        A rule with a further concept premise is judged also at an instance without q and in `use_concept`:
        `⟦bg (bm.usub kmon ?K); …⟧ ⟹ km ?x ?y ∈ ?K` is too general (the shipped pattern at `?K`).
8. **What the user declares.**
   - An attribute with one term pattern: `declare [[concept_import_too_general "_ ∈ ?var_X"]]`; `del` before the pattern removes it,
     and `add` may be written before it, as with the package's other attributes (`Attrib.add_del`); neither takes a colon.
     One pattern, as the approved texts are in the singular (a Fable agent, 2026-12-26, on the candidate's open points; `W/impl_report.md`).
     The name is the owner's choice (2026-12-26 13:03:16, 「可以，用 concept_import_too_general」): `concept_import_` as the package's `concept_import_simp`;
     "too general" is the direction check's own word (2.3) and Isabelle's, and stands for his 过度宽泛. The trial writes `too_wide`.
   - A pattern is an Isabelle term pattern, read as B3's `template` patterns are (`Args.term_pattern`): `?x` schematic, a plain name fixed, type variables schematic,
     `_` anonymous — also under a binder, where it stands for any term, with the bound variable or without: `∑x∈?bare_var_A. _`.
   - **A pattern may have any number of variables named `?var_…` or `?bare_var_…`, none included; neither case is an error.**
     (The owner, 2026-12-26 13:21:57, 「此时为何报错？这依旧是合法的呀？只要 pattern matching 就认定为过宽」.)
     What such patterns withhold: 2.7 items 4, 5 and 7.
   - The package declares one pattern: `_ ∈ ?bare_var_X`. Clause (b) needs no declaration.
   - Theory data, merged by union: every judgement of import runs in the theory's own context, `use_concept` in a proof included (design E 4.1, 6.4).
     The attribute takes effect in the theory only (design D 11.2): at theory level, in a concept's block and in an instance context it acts on the theory;
     in a locale or class it gives the warning; in a proof it is an error.
     A pattern written in a concept's block reaches the theory with what the block fixes generalised: the block's structure becomes
     a schematic variable without a prefix (run on the candidate; the same Fable agent: the natural meaning, as a pattern is theory data).
   - Patterns are compared up to the names of their variables, the prefix kept. `del` of a pattern that is not declared gives a warning, as `simp del` does.
   - A pattern acts on judgements made after it; a site is not judged again (design E 8.5). A library declares its patterns before its instances.
   - For one rule written by hand the author writes B3's `[template […]]` himself.
   - **The user-visible texts of the attribute**, approved by the owner word for word (2026-12-26 13:33:16, 「3. 可以 / 4. 可以 / 5. 可以」).
     They are variants of approved sentences (`concept_reasoner.ML`: `note_deletion`, `warn_local_context`, `on_theory_as`) with
     "concept_import_too_general pattern" as their subject; `⌂` is the position. The pattern is printed on a line of its own, without quotes.
     - the warning of a `del` that takes nothing out:

           Not a declared concept_import_too_general pattern:
           _ ∈ ?var_X
     - the warnings in a local context (a locale, a class):

           A concept_import_too_general pattern⌂ cannot be added to a local context; it takes effect only in the theory
           A concept_import_too_general pattern⌂ cannot be deleted in a local context; the deletion takes effect only in the theory
     - the errors in a proof:

           Cannot declare a concept_import_too_general pattern inside a proof context
           Cannot delete a concept_import_too_general pattern inside a proof context
   - **The description of the attribute**, the text that `print_attributes` shows: the owner's draft of 2026-12-27, made exact by E2,
     approved by him: 02:42, 「好，就这样定了」, of the two forms of its fourth sentence; 04:47, 「可以」, of the whole;
     06:58, 「批准」, of the first sentence as it stands here.
     It does not use the word "import", which no text defines for users (his point), and says "component", as the package's user-visible texts do
     (the owner, 2026-12-06; `CONCEPT_PLAN_INDEX.md` 10.1); by the same rules terms stand in double quotes and the last sentence has no full stop.
     It is one string, of these sentences in this order:
     1. `The concept system copies the rules of a concept to its instances and to the components whose type is that concept,
        and rewrites them into the terms used there; a transparent component is replaced by its value.`
     2. `This rewriting can make a rule too general.`
     3. `For example, the copy "group (subgroup ?G ?H) ⟹ ?x ∈ ?H ⟹ ?y ∈ ?H ⟹ ?x * ?y ∈ ?H", declared as a simp rule, makes simp try to prove
        "group (subgroup G H)" at every goal of the form "x * y ∈ H".`
     4. While part 2 is not built: `This attribute declares a term pattern: a copy that the pattern matches counts as too general,
        and its declarations (simp, intro, …) are not applied to it; the copy keeps its name.`
        From part 2 on, after "too general,": `and its declarations (simp, intro, …) are not applied to it at once: they are kept as a template
        and applied to the instance of the copy once a concrete concept fact (e.g. "group (subgroup G H)") is provided.`
     5. `Example: declare [[concept_import_too_general "_ ∈ ?var_X"]].`
     6. `In a pattern, a variable named ?var_… matches only a schematic variable of the copy that occurs in one of its concept premises (?H above).`
     7. `A variable named ?bare_var_… matches such a variable only if all its occurrences in the matched part of the rule are at positions
        that declared patterns mark in this way; so it does not match ?H in "rep (subgroup ?G ?H) ?x ∈ ?H".`
     8. `The system itself declares "_ ∈ ?bare_var_X"`
     - The whole text is the description (E2's choice): the package has no user manual to hold it; it moves there when there is one.
     - The candidate still has it empty; it goes in when the candidate is carried onto the package's head (section 7).

## 3. The criterion with the two tests

1. **Asking the two tests again with variables left out.** Both tests read `V`, the schematic term variables of the copy's concept premises:
   - the direction check counts a match of the second condition of 2.3 only where it gives a term that is no variable to a variable of `V`.
     All such matches count: every rule of the copy, the rule of the tool as it is and on each structure of the copy, the general form and the original rule;
   - a pattern's `?var_…` or `?bare_var_…` variable, and the variable of clause (b), must be a variable of `V` (2.7 items 1, 3 and 4).
   To ask the tests with some variables left out is to ask them with `V` less those variables.
   It says whether the declaration would still be withheld once terms that are no variables have been put for those variables, the copy otherwise as it is written.
   Neither what stands inside such a term nor what a site's rewriting then makes of the copy is asked:
   the rewriting can end the fit of a pattern (cost 6.16) or bring a bare variable back (`bq.v`, 4.4).
   It decides what goes to the host (4.2) and the trigger premise (9.1).
   - The check is lifted when every variable that got a term that is no variable is left out; a pattern with several variables with a prefix
     as soon as one of them is left out, since the pattern then no longer fits; a pattern with none is never lifted, as it does not read `V`
     (the owner's ruling, 2.7 item 7). So what it withholds stays at its site (4.2), and its trigger premise is said apart (9.1).
   - Decided by E2 on the owner's leave (4.2), from a Fable agent's design (`W/fable_chain_redesign.md`; the judge of `W/reexamine/`).
     Not taken: a set of variables kept for each withheld declaration, "the variables on whose account it is withheld",
     which cannot be stated for a pattern with no variable with a prefix or with several.
2. **Order in `decide`**, for an addition whose handler names its rules
   (`simp`, `iff`, `intro`, `elim`, `dest`, `trans`, `sym`, `cong`, handlers of other packages), on a copy at an import site or at a fact in a proof:
   1. As today: a deletion; not declared at this place; the matched premises all pruned.
      A marked note is declared as written and asked no test, where the mark is read: at an import site, and in a proof under a name, `use_concept K:` (design E 3.2, 9).
   2. **The place has its own copy of a rule that the note's own site compared the note's rule with.** The note was made at a site;
      that rule is one of the two of step 4 at that site, the general form it took (item 3) or the original rule;
      the lookup chain of the place (a site, or the fact of `use_concept`) has the concept that the rule belongs to (for a note, the concept whose note it is);
      and the note's rule is more general than that rule (2.3). Not declared, not passed on, no template rule.
      This is asked of the note's rule, not of the copy, so it also takes copies whose concept premises have no variable, as at a global group.
      The copy keeps its name. The goals so lost are in 6.2.
      (Without it a global group gets the unit-group cancellation copies beside its own rule with the same left side:
      9 declared copies at `kgrp`, as today, against 7; run, `Team_R2_Group`.)
      Only the lookup chain is asked, not what the place holds: comparing with the site's other copies is in section 10.
      Before 2026-12-27 the step asked for the original rule alone (item 3, last paragraph).
   3. As today: a restatement of the original rule; `needed`.
   4. **Withheld**: the pattern test fires, or the direction check fires (against the general form and, for a note made at a site, the original rule).
      Both are always asked.
   5. As today: shows its structure, so declared; else not declared and passed on as today (design E 3.4, 3.5).
3. **`generals`** (which rule a site compares its copy with, the general form): the last rule on the note's way that a site could declare.
   - A note made at a site was made from a rule of the concept or from a note of an earlier site. For a rule of the concept it is the rule itself.
     For such a note it is the note's rule, if that rule shows its structure and neither test withholds it against the two rules that its own site
     compared it with (step 4 there): the general form of what it was made from, found in the same way, and the original rule.
     Otherwise it is the general form of what the note was made from.
   - "Could declare" asks no more than that: a declaration on hold or stopped by step 2 does not travel; a rule whose matched part
     the rule before it takes is covered by that rule; `[concept_intro]` names no rules and is not asked.
   - One case is not seen: a `simp` or `iff` copy that a site leaves out because its rewriting has taken a variable out of the left side
     and left it in the right side (design E 5; concept E's rule since `contrib/concept` e844375). `generals` does not ask this,
     so the rule of such a copy may stand as the general form. No mechanism is added for it (review 6, on the wider clause before e844375,
     which left out every copy with a premise of its own that has a variable the left side lacks).
   - Nothing is stored on a note (4.2): the tests are asked again along the way, with the patterns now in force (6.11),
     of the note's rule in the host's variables.
   - This is the owner's 「始终跟上次 import 成功的那个比对」 (2026-12-25 04:11) but for the case just named.
   Decided on 2026-12-27 by two Fable agents with one neutral brief, on the measurements of section 8 (`W/fable_item15_measured_1.md`, `_2.md`;
   the second first took `generals` alone and changed after reading the first). Reported to the owner; not approved by him.
   Before, `generals` and step 2 asked for the original rule alone: a rule that its own site had withheld only against the note it was made from
   was taken as declared there (the former cost item 15), which its Fable agent had found not natural (`W/costs_natural/item_15.md`).
4. **What stays as it is.**
   - A declaration written together with `[concept_export]` is applied to every copy as written, without the criterion, where the mark is read (step 1);
     one written in another command is judged as usual. It is the library author's way to force a declaration; for closure it brings the cost of section 1 back.
   - A copy whose concept premises have no variable (2.3) is withheld only by a pattern without a variable with a prefix (2.7 item 7).
     So under the shipped pattern `use_concept` at a fixed substructure declares the closure rules on it as today;
     once a user has declared a pattern such as `_ ∈ _`, it does not (cost 6.16).
     In part 2 the rule comes there as an instance of the template rule of the instance's site, where the fact is applied to the templates (9.5).
   - `use_concept` has no rule of its own: at a structure of a host it reads the host's notes and judges them as a site of the host does (design E 9), step 2 included.
     So `use_concept "bm (f M)"` does not bring the rules about an arbitrary `?H` under `concept (bm.usub (f M) ?H)`, which stayed at `bm.usub`;
     it withholds those of a rule with a further concept premise of its own; and it declares the cancellation on `bm.units (f M)`, which went to the host.
     On a variable (`bm M`) it imports nothing, as today.
   - The copies of a concept's own rules at its own structure variable (design E 3.9): neither test is asked.
     Such a copy is the author's own declaration in the other writing of the same structure; the rule itself stays declared (4.5),
     and a `simp` rule is brought into that writing without any test. Design E calls this step no import site, so this is no exemption inside a test.
   - The two conditions of "shows its structure" (section 5), for a copy that neither test withholds.
   - The comparison on another structure (`on_other_structure`) and the test for a restatement of the original rule:
     a copy that they keep is an instance of the general form, so the direction check is silent on it (2.3, first condition); the pattern test reads it like any other.
   - The premise q stays in front (6.4). Deletions are unchanged for declared copies.

## 4. What becomes of a withheld declaration

1. **At the site.** Not declared. No warning. The copy is named as design E 3.2 says; the name looks at neither test:
   `group.subgroup.closed` stays bound, and `simp add: group.subgroup.closed` works on goals that write the operation as this copy does.
   In part 2 the site registers the copy as a template rule (section 9).
2. **To the host.** A withheld declaration goes to the host with the note, as the declaration it is,
   exactly where the two tests, asked with the structure variable of the host left out (3.1), do not withhold it —
   at a nested concept instance and at a view alike. Each site of the host puts its own structure term for that variable and judges its copy anew (section 3).
   - **Decided by E2 on the owner's leave** (2026-12-26 13:56:24, 「我没赞同，但交给你自决了」; `W/fable_host_report.md`, `W/fable_chain_redesign.md`, `W/reexamine/5.md`).
     The owner's own proposal of 2026-12-25 04:07:51 was that a withheld declaration is still recorded in the note and passed on, each site judging anew;
     it is what happens for the host's structure variable, and is not taken for the rest (the bullets below; section 10).
   - A pattern with several variables with a prefix: it goes on where one of them got the host's variable and nothing else withholds.
     At a site of the host that puts a structure there the pattern no longer fits, so the copy is declared, also where another of the variables
     had got a parameter (`concept (bm.ue kmon ?e) ⟹ s3host (bU kmon) ?e`; run): the pattern asks for all of them.
     An author who means the parameter alone writes `_` for the structure (`s3host (bU _) ?bare_var_E`); then the declaration stays.
   - A pattern without one is never lifted (3.1): a declaration that it withholds stays at the site, at a nested concept instance and at a view alike,
     with or without parameters. The host gets no note on its account; its sites have neither copy nor name for it (item 3)
     and ask the same pattern of the copies they do make.
     Decided on the owner's leave after his ruling of 15:26:33 (a Fable agent, `W/fable_chain_ruling.md`): the rule above needs no clause for it.
     Not taken: that it goes on and each site matches the pattern anew, for this kind of pattern alone. It differs only at a site that writes
     the matched subterm in constants of its own, where the pattern no longer fits and the copy would be declared (cost 6.16).
   - Otherwise it stays at the site: no site of a host puts anything for another variable (`make_copy` resolves the note's first premise only).
   - This keeps back what a later site would declare wrongly; it does not promise that some site declares what goes on.
     Where a match leaves a parameter open (the row `bm.gunits` of item 4) none does; the note is then today's,
     as for a declaration that only shows no structure (design E 3.5).
   - A copy under 3.2 step 2: not passed on. A declaration that is not needed, or that only shows no structure: as today (design E 3.4, 3.5).
   - Nothing is carried on a note: no verdict, no kind of withholding, no comparison with the site's other copies.
   - It replaces the sentence of design E 5 as written on 2026-12-24 that at a view every declaration goes along,
     and rules 1 and 2 of the Opus team's ruling (from a view always; from a nested concept instance only where it has no parameters).
   - The owner accepted the outcome for the unit group (2026-12-25: his question of 12:38:11, 「第一站拦、往后传的话，还是会过度拦截吗？」,
     and, shown the table, 12:39:51, 「这不是我们所期望的吗？这不是好事吗？」); the rest is E2's decision (above).
   - Why not from a view always (run, `Syn_W_View`): a declaration withheld by the check at the view `c7b.bv`, where `?K` got a term, goes on, and the later view `c7c.cv`
     declares `⟦c7c ?S; concept (bm.cut (c7b.bv (c7c.cv ?S)) ?K)⟧ ⟹ swQ ?K (c7c.cu ?S)` as `[simp]`;
     the goal `c7c T ⟹ swQ A (c7c.cu T)`, for a set that nobody stated, is then taken by simp. Under this rule there is no such copy.
   - Why not everything, judged anew: a site of the host puts a term for the host's structure variable and for nothing else.
     So where the declaration stays because the check, a pattern's variable with a prefix or clause (b) got another variable,
     that variable is as open in every later copy, and a later judgement can only repeat the first site's verdict or miss it. It misses it where the check
     is blind and no pattern names the place: `swQ ?H (br.runit ?S)` is `[simp]` at `br.mul` (run in three variants; `W/syn_f3_d/syn_f3_hole_uni.log` 738).
     In `tests/Import` five such copies would be declared again at the views `ngd.add` and `wrap.m` (`ngp ?H (ngd.zero ?S)` and three more, `tagc ?H (tick (wrap.unit ?S))`),
     each beside the view's own copy of the same rule, of which it is the more general form (`ngp (ngm.carrier (ngd.ngm ?S)) (ngd.zero ?S)`;
     `W/work/decl_base.txt` 264–267, 295 beside 319–321, 323, 427): the waste of section 1 again.
     What the shipped pattern withholds it withholds again at every site of the host, as no site rewrites `∈`;
     there the two answers declare the same copies and differ only in the names (6.7).
     A pattern of the user's that writes a constant which a site replaces by its own no longer fits there, and judged anew the copy would be declared.
     Where a variable with a prefix got a parameter, that is again the miss just described; for a pattern without such a variable it is the loss of 6.16.
3. **Names at the host's sites.** Where the note went on: as design E 3.2. For what stayed there is neither copy nor name (design E 3.5: a name alone makes no note).
   Today such a copy has a name only at a view where the copy differs from the note's rule (design E 3.2, second condition; `br.mul.usub.m_closed` is bound on `base`,
   `bp.pm.usub.m_closed` at a view that keeps the host's writing is not): `module_hom.target_module.module.submodule.semigroup.closed` in the ported library as measured.
   Instead: `r[of_concept "…"]`, `use_concept`, and in part 2 the instance of the first site's template rule.
4. **The cases** (run in the trials unless marked; `P` the pattern test, `D` the direction check).
   The third column names, for the reader, the variable that the pattern's variable or the check's match got; no rule reads it (3.1).

   | shape | example | withheld by, on account of | to the host | at the host's sites |
   |---|---|---|---|---|
   | closure at a substructure with a parameter | `concept (group.sub ?G ?H) ⟹ … ⟹ x ⊗⇘?G⇙ y ∈ ?H` | P and D, `?H` | no | neither copy nor name |
   | the same on a concrete substructure | `use_concept K: "gg (gg.sub M H)"` | by neither under the shipped pattern: no variable; by a pattern without a variable with a prefix that fits (2.7 item 7) | — | declared as today; under such a pattern not declared, named `K.…` |
   | names substructure and parameter | `brep (bm.usub ?S ?H) ?x ∈ ?H` | not withheld | as today | as today |
   | the unit group, no parameter | `concept (bm.units ?S) ⟹ … ⟹ (mult ?S x y = mult ?S x z) = (y = z)` | D, `?S` | yes | declared and named at `kmon`, `br.mul`; not declared at a group (3.2 step 2); withheld again at a view of a host without a field of its own (`bq.v`) |
   | the same, the instance's concept adds only assumptions | a `bcm` in `bm` (6.2) | not withheld | as today | as today (run at a view, `Freq_B` `c3`; nested: run 5) |
   | a unit group cut down by a parameter | `concept (bm.gunits ?S ?g) ⟹ mult ?S (one ?S) (one ?S) = one ?S` | D, `?S` | yes | not declared, not named: a match does not bind `?g` |
   | the view of a host without a field of its own | `dh ?S ⟹ dfz (carrier ?S) = one ?S` | D, `?S` | yes | declared at `dhi` |
   | a parameter that a view lays bare | `c7a ?S ⟹ concept (bm.cut (c7a.av ?S) ?K) ⟹ … ∈ ?K` | P, `?K` | no | neither copy nor name |
   | the law of a map at a global instance | `concept (ghom ?G ?K ?f) ⟹ ?f 𝟭⇘?G⇙ = 𝟭⇘?K⇙` | P by clause (b), `?f` (D is blind here; at `mhom`, section 2, it is not) | no host | — |
   | an instance in the host's own constants | `concept (br.isub ?S ?I) ⟹ … ⟹ br.times ?S x y ∈ ?I` | P, `?I` (D is blind) | no | neither copy nor name |
   | a rule of a block with a concept premise of its own | `⟦br ?S; bg (bm.usub (br.mul ?S) ?K); …⟧ ⟹ br.times ?S x y ∈ ?K` | P, `?K` | no | the same at a global instance (`kmon`, run) and by `use_concept` at a fixed structure (run 4) |
   | a parameter where no pattern names the place, the check has a rule | `concept (gg.sub ?S ?H) ⟹ swQ ?H 𝟭⇘?S⇙` | D, `?H` | no | neither copy nor name |
   | the same where the check is blind | `concept (br.isub ?S ?I) ⟹ swQ ?I (br.runit ?S)` | not withheld (limit 6.4) | as today | as today |
   | a block's rule at the concept's own structure variable (design E 3.9) | the lower writing of a rule of the block | not asked (not run: the trial asks both tests there, section 5) | — | declared as today |
   | a marked note | `[simp, concept_export]` | not asked | as today | declared as written |

5. **A declaration that an author writes by hand** takes effect as written, in a block or an instance context as elsewhere: it is no copy, and nothing withholds it.
   Decided by the owner, 2026-12-31 (「同意，手写的声明照作者写的生效，不拦」), on his question whether `subgroup_mem [simp]` should not be withheld and go by a template rule.
   - So neither import nor the target asks the two tests of the global form of a lemma, and the copy at the concept's own structure variable (3.4) stays unasked too.
   - An author who wants the template rule alone writes `[template [simp]]` and no `[simp]`.
   - Measured on the library being rewritten (2026-12-31, `concept_E_import/trigger_20261230/out`, `mem_now_*`, `census_b1`):
     of 5,111 simp rules and 780 classical rules up to `maps.thy` two have a concept premise with a variable that no match binds,
     `subgroup_mem` and `submonoid_mem`, written `subgroup H ⟹ x ∈ H ⟹ x ∈ carrier`.
     Up to `kernel_image.thy` their `[simp]` takes 144.2 s of CPU against 4.6 s without it, where 7 commands more fail.
     The cost is the search for the open `?H`. Zone B1's change of simp's solver ends it (5.9 s with `[simp]`, none of the 7 fails);
     the owner has signed it, as B1 reports (2026-12-31).
6. **Texts of design E that change** (written by hand on 2026-12-26 and 27).
   What E2 writes into design E is in English, its passage of 2026-12-24 included; the Chinese text of others stays
   (the owner, 2026-12-26: 「计划用英文写」; on the mixture, 「暂且这样吧」, 「算了，就保持中英文混杂吧。安全起见」).
   The words are this plan's: direction check, pattern test, too general, bare, withheld.
   - Section 0: an entry for each of the two tests, that of the direction check with 「方向检查」 beside it, as designs B and E cite it by that name;
     and one for "withheld", defined once as not declared on account of one of the two tests of section 5.
   - 2.3: "more general than a rule that the tool has" is no longer the one reason; at an instance in the host's own constants the pattern test withholds.
   - 3.2, third condition: neither test is looked at. 3.4 and 3.5: the rule of 4.2, with the examples of the new test instances (section 7);
     in the last example of 3.5 it is the pattern test that withholds `x + y ∈ ?K`.
     3.9: one sentence after 「各 handler 的 `needed` 照常判」: neither test is asked there.
   - 4.1, the line on `rules`: the pattern test reads them too.
   - Section 5: the bullet for the pattern test; the sentence on what goes to the host becomes 4.2, and the sentence of 3.1 on asking the tests
     with variables left out goes along with it; the list of copies that the check does not see becomes limit 6.4;
     `generals` (3.3), the sentence on a view's note that was itself made elsewhere extended to a nested concept instance; the rule of 3.2 step 2;
     the bullet on copies without schematic term variables says that only a pattern without a variable with a prefix withholds such copies;
     「`use_concept` 在固定的结构上挂的照旧」 stays with that exception.
     Under 「看不出结构的」 the example `0 ∈ ?K` on the integers moves to the line of copies that do not get as far as the two conditions;
     `P {0..?n}` stays as the example of condition 2.
   - 8.5 names a pattern declared or removed later among what causes no new judgement.
   - Section 9: what stays at `group.sub` by 4.2 (`?H` is still there once the host's variable has a structure); what goes on by 4.2 is a note of the host.
   - The attribute (2.8): its place; section 14 item 15 "not implemented yet" for both tests.
   - Section 15 item 57: the costs of section 6, with 6.7 and 9.10 in place of its sentence on names.
     Both 【待定】 there go: the `dh` kind becomes 6.9 with its remedies,
     the unit-group kind becomes 4.2 and 6.2 with the condition that the instance's concept has a type of its own.
     The lines on `using` follow 6.1 and 9.8; the sentence 「`use_concept` 在变量上不导入，只剩照名字写」 becomes 6.9. 6.11 joins section 15 item 17.
   - 「待定」: item 9 goes; item 7 speaks of both tests. References to this plan's numbers are checked.
   - `CONCEPT_DESIGN_INDEX.md` 2.3 names both tests.
   - Design D 11.2 and 12.9 have the attribute among the registrations that take effect in the theory only, with its four sentences of a local context
     and of a proof (zone D, MLML 40be8483); the warning of `del` is zone E's own sentence and goes into design E.
   - Fable agents proofread all of design E afterwards.

## 5. Code

- The candidate `W/impl` (section 8) is this section written on the package's f5b6714, reviewed; it is carried onto concept B2's batch when that is in.
  Beyond the points below it decides clause (b) with `Pattern.pattern`, and finds the part of a pattern that stands at an eta-contracted term
  under any number of the pattern's binders.
  For 3.2 step 2 and 3.3 two functions follow a note's `id`: `compared_rules` gives the rules with which the site that made the note compares its rule,
  `last_declarable` the last rule on the way that a site could declare. `generals` is `last_declarable`; step 2 asks the lookup chain
  for the concept of each rule of `compared_rules`, read from its first premise (`table_concept`); `compared_rules` is computed once for both.
  The walk starts from the note at hand and looks up only a note before it that was itself made at a site: its table by `source_table`,
  the note in `notes_of`. The table by `id` stays inside `valid_notes`: handing it through takes a further argument in several functions,
  for a lookup that is part of 0.04 to 0.06 s in a run of `tests/Import` (the judge of `W/review_6_way_back`).
- IM. The direction check as reviewed is `direction_h.diff` (61 lines added, 6 changed against 9b14435): one function beside `shows_structure`
  that reads the handler's `rules`, takes the rules of the compared theorem with the structure variable marked through `marked_parts`
  (called as `on_other_structure` calls it), and matches `?S` against each subterm of what a match of the copy binds.
- The trial of this design is `W/syn_final4/concept_import.ML` (section 8): `syn_final3` (203 differing lines against `syn_final2`; `W/trial_final3_report.md`)
  with the three changes of review 4 (47 lines added, 25 removed; `W/trial_final4_report.md`).
  It has the pattern test per rule, with a variable of `V` asked where a pattern is fitted and of the head in clause (b) (2.7 item 3),
  and one function `withheld`, beside `shows_structure`, that says whether a declaration is withheld,
  for a rule and the rules that the tool has, with the variables to leave out as its argument (3.1):
  `decide` asks it of the copy — with none left out, then with the host's structure variable left out (4.2) —
  and `generals` asks it of the note's rule with the original rule; 3.2 step 2 keeps the check alone.
  The code differs from the trial in these points:
  - a declared pattern is fitted with `Pattern.match`; what a variable with a prefix got is a variable up to `Envir.beta_eta_contract`, as in the check;
    the pattern is eta-contracted once when it is declared and the matched terms once before the walk;
  - the table of patterns is theory data; its attribute (add, `del`) goes through `Concept_Reasoner.setup_attribute` and `on_theory_as`,
    with one more line in that signature so that the texts say "pattern" and not "rule";
    the warning of `del` comes the same way, from `note_deletion` generalised as `on_theory_as` generalises `on_theory`
    (`note_deletion_as`, with its record of applied deletions, so that one application reaching the visible theory twice warns once);
    it prints the pattern as it was read (`Term.show_dummy_patterns`, as `find_theorems` does), not as it is stored;
  - a constructor of `kind` for the concept's own structure variable (no host, no site), passed by `import_at_own`; `decide` skips the branch of the two tests for it.
    The case is not recognised by the empty name or by `prefix = NONE`;
  - one new action, named by its effect (`Stay`, not the trial's `Covered`): a declaration that is neither declared at the site nor passed on, from a view either
    (`Skip` goes on from a view, `Hold` makes the site store the copy). It is given in two cases: 3.2 step 2, before the criterion,
    and a withheld declaration that stays (4.2). A withheld declaration that goes to the host gets `Unshown`, which has that effect.
    The comment on the datatype gives both reasons for the new action and adds to `Unshown` the withheld declaration that goes to the host (4.2).
  The trial's switch and its trace are not taken over.
- The other parts, as in the trial: the shipped pattern; the direction check and the pattern test take the variables that count (3.1)
  and the matched terms from the handler's `rules`;
  the two tests are one branch of `decide` after `needed` and before `shown`;
  variables are compared by name, as the copy, the rules made of it and the host's note differ in the indexes of their variables.
- It holds for every handler that names its rules. A handler with no rules is not asked.
- No change to the signature, the handler type, `judged`, `part`, `needed_by_part`, any handler, `shows_structure`.
- Not in part 1: a verdict of its own for a withheld copy, the copy held under its key, the registration (9.6).
- None of these points changes a declared copy on the library, in `tests/Import` or in `tests/Instance` (by reading and the traces);
  the gate of section 7 checks it.
- The code lands on `contrib/concept` main after concept B2's uncommitted work on IM is in, or together with B2 if it is not,
  and after parts 3 and 4 of the dynamic import (concept E, landing on 2026-12-26: `concept_import_cache.ML`, `concept_import_trigger.ML`,
  the field `rule` in Pure's `Concept.fill`; `CONCEPT_E_DYNAMIC_IMPORT_PLAN.md`).
  The dynamic import asks neither `decide` nor `generals` (`concept_import_trigger.ML`, `concept_import_cache.ML`, read at f5b6714):
  a copy made on demand declares nothing, so neither test applies to it, and a rule that stayed at its site can still be offered as `r[of_concept "…"]`.
  The variants in `W` are the package at 9b14435: to load on the new Pure each needs the field `rule`,
  one line in each of `concept_import.ML`, `concept_package.ML` and `rule_attributes.ML` (`syn_final3` and `base3` have it).

## 6. Costs and limits

Each item was judged by a Fable agent on the owner's order of 2026-12-26 (`W/costs_natural/`): fifteen stand;
item 15 was found not natural and is gone since `generals` and step 2 follow the note's way back (3.2, 3.3).

1. **Every withheld declaration is a default rule again only through a template rule (part 2).**
   Until B3's mechanism exists, at a concept instance with a bare parameter, nested or global, the default simpset and claset lose the withheld rules.
   - On the ported library as measured 44 of 150 declared copies go (run, section 8):
     39 memberships in a bare set parameter — closure under product, unit, inverse, sum, zero, negation, scalar multiple —
     19 at the four substructure sites and 20 at the views of the homomorphisms; and the five laws of a map
     (`?f 𝟭 = 𝟭` at `mhom`, `ghom`, `rhom`, `modhom`; `?f 𝟬 = 𝟬` at `rhom`).
     With homomorphisms as ordinary definitions (status) the 19 at the substructure sites remain; the other 25 are at sites that the library to come does not have.
   - Nine proof steps of the library fail. The fact that each needs is stated in its context: an assumption of the lemma
     (`subgroup N` or `subgroup M` at `coset.thy` 15, 20, 28 and `equality.thy` 64; `normal M` at `equality.thy` 38, 40, 42),
     or a condition of the `concept_instance` whose obligation it proves (`ring_sub.thy` 19, `module.thy` 64).
   - In the probe `Strict_World` 14 closure goals on a known substructure, all proved today, are left (section 8).
   - It holds wherever the substructure is known from: a premise of the goal, a fact in the proof,
     only a rule that the search for q uses (`x * y ∈ kernel G K f`), and the substructure's own instance context
     (in `context gg.sub` three goals proved today are left).
   - Remedies before part 2:
     - in a proof, `use_concept` at the fact, for all rules of the place but what a pattern without a variable with a prefix withholds (item 16)
       (on the library 9 ms at a subgroup fact, 22 ms at a subring, 40 ms at a submodule) —
       but for a rule with a further concept premise, which stays withheld on account of that premise's variable: for it `simp add: r[of_concept "…"]`;
     - one rule at the structure: `r[of_concept "…"]`; in the instance context `simp add: closed[of_concept _]`;
     - the copy by its bare name (`simp add: group.subgroup.closed`), where the goal writes the operation as that copy does;
     - in the instance context, a bundle of the copies written once at theory level and opened with it (`context group.subgroup opening b begin … end`).
   - No remedies, as each brings the rule of section 1 back for the whole theory: `declare closed[of_concept _, simp]` in the instance context;
     a lemma restated there with `[simp]`; the mark `[simp, concept_export]`.
   - With part 2: restored where a fact without premises on the substructure has been applied to the templates — at the opening of its instance context always;
     at a concept fact of a theory always (9.11); at a fact that a lemma assumes or `using` gives, with a flag on, in Minilang, or by hand; the rest in 9.8.
     HOL-Algebra: the same outside the locale and after `interpret`; inside `locale subgroup`, `m_closed` is a simp rule.
2. **The unit-group kind**: a nested concept instance without parameters in a host that is an ancestor of the instance's concept,
   where that concept has a type of its own (it adds a field, or is declared `(no_type_reuse)`), as
   `concept_instance (in bm) units: bg where carrier = "bU 𝒮" mult = mult one = one inv = "binv 𝒮"`.
   Its rules that are written in the host's fields alone are withheld at its site and go to the host.
   Run (`Syn_Final_Cut`, today's package against `syn_final`), cancellation on units by plain simp, all proved today:

   | where | under this design |
   |---|---|
   | a global instance of the host that is no group (`km a b = km a c`) | proved |
   | a host with a field of its own (`br.times R a b = …`, `bh`) | proved |
   | a general `bm M` | left |
   | `bm M` with a further condition (`bcomm M`) | left |
   | a concept on `bm` without a field of its own (`bmr M`) | left |
   | a place that is itself a group: `bg G` or a global group, the goal with `a ∈ bU (bg.bm G)`; a ring's addition | left (3.2 step 2); with memberships in the carrier the group's own rule proves it |

   - `bm M ⟹ mult M (one M) (one M) = one M` likewise: proved at `kmon`, `lmon`, `br`, left at a general `bm M`.
   - Where it is left, the fact `bg (bm.units M)` must be in the context's table: by `use_concept "bg (bm.units M)"` today,
     at a structure that is no variable also by `use_concept` at the host's fact; in part 2 by any entry of that fact into the table.
     Opening the block of `bm` hands over `bm 𝒮` only. At a global group the remedy is the copy by its name, `simp add: kgrp.units.l_cancel` (run 3).
   - The owner, shown the table with its last row for an abstract group (「群 `bg G`，目标里写 `a ∈ bU …`｜证不出」): 2026-12-25 12:39:51,
     「这不是我们所期望的吗？这不是好事吗？」.
   - The last row also holds where the place's own copy is of a rule on the note's way (3.2 step 2); the owner has not been shown this case.
     Run (`OptG_Core`, on the unchanged package and on the variants of section 8): `kf` has the cancellation through its view `kf.cm`,
     and `br` has a nested concept instance `core: kf` on its units, whose copy of that law is withheld at `br.core` and goes to `br`.
     - At a global `kfg: kf` with transparent fields the copy that came through `br.core` is not declared beside `kfg`'s own:
       one rule with the left side `lm ?y ?x = lm ?z ?x` where the unchanged package has two. The goal with `a, b, c ∈ bU (br.mul (kf.br kfg))`,
       proved by `simp` on the unchanged package, is left, and proved with `simp add: kfg.core.cm.r_cancel`; the goal in the carrier is proved.
     - At a global `kf` whose `times` is not transparent the goal in the units is left whether or not step 2 follows the way back:
       the copy is not needed there beside the rule of `kf.cm`, and the rule of `br.core`, declared on the unchanged package, is withheld at its site.
       `simp add: br.core.cm.r_cancel` proves it.
     So with step 2 on the way a global `kf` has no second rule either way; with step 2 on the original rule alone it had one
     exactly where its fields are transparent (section 10).
   - An author who wants unit cancellation as a default at every monoid states it as a lemma of the host's block (`lemma (in bm) units_l_cancel [simp]`),
     which puts the search at every product equation back by his own choice.
   - Where the instance's concept adds only assumptions (an `abelian_group` in `group`), nothing is withheld and the copy is declared as today:
     the concept's own rule has the same left side, `?S` for `?S`, so the copy is not more general (2.3, first condition).
     It adds a search for the instance's fact at the same goals. A global abelian group with transparent fields has the copy beside its own rule, as today.
   - The new library has one instance of this kind, `monoid.units` (`library_1230/group.thy`). Import registers no template rule at it (run, 2026-12-30).
     The library states cancellation on the units as lemmas of the monoid's block, `Units_l_cancel [simp]` and `Units_r_cancel [simp]`, as above.
     What makes simp climb at it is another matter: design E section 5, step 4a, and section 15 item 65.
     FLT's `monoid.unit_subgroup` has its set as a parameter (`carrier = "H" … for H`) and belongs to item 1.
3. **Withheld whether or not a rule of the host overlaps it.** The shipped pattern withholds a membership in a bare set parameter whatever stands left of `∈`,
   also where the direction check has no rule to compare with: `br.times ?S x y ∈ ?I` at `br.isub` (the host's own constants),
   `binv ?S x ∈ ?H` at `bm.usub` (an operation the host lacks), `c7a.at ?S x y ∈ ?K` at `c7a.av` (a parameter that a view lays bare).
   `br R ⟹ bm (br.isub R K) ⟹ a ∈ K ⟹ b ∈ K ⟹ br.times R a b ∈ K`, proved today, is left (run); remedies and part 2 as in item 1.
   No declared copy on the ported library or in `tests/Import` changes on its account.
4. **The limit that remains.** A parameter at a place that no pattern names stays declared where the check is blind
   (`swQ ?I (br.runit ?S)` at `br.isub`), without a word. The remedy is one pattern, declared before the instances; an earlier site is not judged again.
   It is today's behaviour: no goal is lost, and the price is the search at goals of that shape.
   (At a site already judged, as in an imported library, the declared copy may be deleted as design E 10.4 gives it;
   to be said here once the probe named in `W/costs_natural/item_04.md` has confirmed it.)
5. **The unit-group copy is declared again** at a global instance of the host, at the host's views,
   and by `use_concept` at a structure of the host that is no variable — except where the place has its own copy (3.2 step 2).
   Today the copy at `bm.units` itself starts this search at every product equation of every structure;
   under the design, at a view that keeps the host's writing, it starts one search per product equation there.
   Excepted is a view of a host without a field of its own: there the copy still writes the product on the bare variable, is withheld again and goes on (4.4).
   No quiet-machine timing exists; it holds up neither this item nor the code (the gate of section 7).
   The known order of magnitude: the same copy declared at its own site adds 0.2–0.9 ms per simp call where it is tried (`W/fable_nested_report.md` item 4).
6. **A copy withheld at a global instance.** Until part 2 the user has `use_concept` at a fact on the instance, for a parameter of the instance;
   `r[of_concept …]` for a rule with a further concept premise, where `use_concept` does not bring the rule; and the copy's name where it shows a structure.
   The command that declares a global instance hands its fact to the templates (9.11), but that fact fills no trigger premise of a copy withheld
   at this instance: it is about the instance and not about the substructure `?K`, or it has the instance's conditions as premises;
   in part 2 the template rule is instantiated at a fact on the substructure, where the copy is registered (9.12).
   `⟦bg (bm.usub kmon ?K); …⟧ ⟹ km ?x ?y ∈ ?K` shows no structure; a pattern withholds it, so it is registered too (9.12).
   That copy is not declared today either, so against today this item costs nothing beyond item 1.
7. **Names.** The host's sites have neither copy nor name for what stayed (4.3): 626 names at the end of the library's last theory against 641 today.
   The 15 are at the views of the homomorphisms (inferred from the copy listings; no log lists names), which the library to come does not have (status).
   In part 2 the template instances are exposed by name instead (9.10).
8. **A copy that names its substructure and its parameter both stays declared** under the shipped pattern (7 on the library).
   It is tried only where the goal writes that substructure.
   Today's package declares these copies as well, so nothing changes for a user; the 7 are at `group.subgroup` (2), `ring.subring` (3) and `module.submodule` (2),
   so the figure holds for the library without homomorphism concepts. It is the owner's choice of the shipped pattern
   (2026-12-25 13:12:28, 「自带的用严的那条」), with `_ ∈ ?var_X` as the user's way to withhold them.
9. **The view of a host without a field of its own** (`concept dh = "dm" + v: "dg" where carrier = carrier one = one inv = "λx. x"`): no exemption.
   The ground is the owner's reasoning of 2026-12-25 01:57:18 on the same shape (`bb`): with an exemption the simplifier would ask at every such equation
   whether the structure is of the view's concept, and without it the rule comes back as a template rule at the fact.
   `dh M ⟹ dfz (carrier M) = one M`, proved today, is left.
   Before part 2 the fact to use is the view's: `use_concept "dg (dh.v M)"`, or for one rule `dz[of_concept "dg (dh.v M)"]`, or the name `dh.v.dz`;
   `use_concept "dh M"` imports nothing, as its structure term is a variable (design E 9). (Run 2, section 8.)
   In part 2 it is enough that the fact `dh M` is applied to the templates; opening the block of `dh` hands its axiom over.
   How often: none in the package's tests, the ported library or the FLT plan; 1 of 50 shells of HOL's base locales (`W/fable_frequency_report.md`).
10. The check reads terms only. A copy more general than the rule on a structure where the rule's concept does not hold is withheld as well.
    The reason: the tool chooses a rule by its terms before it solves any premise, so the copy would be tried on that structure's goals
    whether the rule's concept holds there or not. What the user has instead is what item 1 says.
11. A pattern acts on judgements made after it (2.8).
    A pattern declared between two sites on a note's way leaves the earlier site's copy declared; the later site judges with the pattern,
    and as nothing is carried on a note (4.2) it also asks the tests about every site on the note's way with the pattern now in force (`generals`, 3.3).
    So in part 2, by 9.4, the later site takes the earlier one for the site that registered, and its withheld copy gets no template rule;
    the author declares the pattern first, or marks the earlier copy `[template […]]` by hand.
    The other order, a pattern deleted between two sites: nothing withheld comes back (2.8), and a site judged after the `del` is judged
    as if the pattern had never been declared, since `generals` and `decide` read only the note and the patterns in force.
    What stayed at the earlier site is no note of the host afterwards either; the host's sites have neither copy nor name, as before the `del`.
    Where the withheld declaration went to the host (4.2), `generals` (3.3) at a later site of the host no longer finds the note's rule withheld
    and takes it as declared at the earlier site; where the later site's copy is an instance of it, the copy is neither declared nor named,
    while the sites of the host judged before the `del` have theirs
    (run on the candidate, `Import_Test`: the world `em`, `em.ue`, `k1` before the `del` and `k2` after it).
    It takes a pattern with a variable with a prefix that got the host's structure variable.
    The author who deleted the pattern because the copy is not too general declares the earlier site's copy by its name:
    after `declare em.ue.e_law [simp]`, `simp` proves the law at `k2`, and not before (run, the same world).
    No mechanism is added for either order (the second judged natural by a Fable agent on the owner's standard for costs, `W/fable_pattern_del.md`).
12. Part 2: no template rule where the copy has no trigger premise (9.1, 9.5, 9.11): no single concept premise frees the declaration
    and leaves every other variable of the concept premises to a match, or,
    under a pattern without a variable with a prefix, none holds every variable of the concept premises; the declaration is then only withheld,
    and the rule is used by the copy's name, `r[of_concept "…"]`, or a `template` written by hand on the named copy.
    A further declared pattern, of any kind, can move the trigger premise or leave a copy without one, since one premise must answer
    everything that withholds the declaration (9.11). It takes a copy with two concept premises that hold different variables.
    Further costs of part 2:
    - what 9.4 costs — only the first site registers, so in its shape (b) the block of the later host has no rule until the view's fact is handed over;
    - a declaration that only the direction check withholds, that shows no structure and that a rule from before covers gets no template rule (9.12);
    - an instance's `trans` or `sym` is attached without the test of design E 4.4 (9.2).
13. **A lemma written by hand with a declaration in a block or an instance context is not judged by import** (4.5).
    Its declaration stays for the whole theory as written, with the cost of section 1, as today.
    Its copies are judged like any others, so a pattern that its shape matches withholds them
    (`own_closed` of run 4: a simp rule on `mult ?S x y ∈ ?K`, withheld at `br.mul`, named `br.mul.own_closed`).
    A lemma of an instance context has no copies (design E 3.3). The author who means a template writes `[template […]]` himself (2.8).
    Nor does the target ask the tests of it: decided by the owner, 2026-12-31 (4.5).
14. Against the check alone, `tests/Import` has one note fewer: the `elim` copy of `carrE2`, which before only showed no structure,
    is withheld by the pattern test and stays. No declared copy changes.
    It records a difference in the test output and is no cost to sign: no site of `b0` could declare or name that copy under either design,
    since nothing is put for `?A`, and in part 2 it becomes a template rule at `b0.part` (9.12).
15. No longer a cost. It was: a declaration that its own site withheld only against the note it was made from was taken as declared there,
    so at a later site of the host that keeps the host's writing its copy was neither declared nor named.
    `generals` and step 2 now follow the note's way back (3.2 step 2, 3.3): the copy is declared and named at such a site
    (run: `dhi`, `xmon`, `brg`, `bw.r`; section 8). What step 2 on the way takes at a global `kf` is in item 2.
    The shape takes a note that came through a site before: none in the ported library (run, section 8), where nothing withheld goes to a host;
    in the package's tests the note made at `dh.v` from the rule of `dg.dcut` (section 7).
16. **A pattern without a variable with a prefix withholds wherever it fits, also where the concept premises have no variable**
    (2.7 items 5 and 7; the owner's ruling).
    A user who declares `_ ∈ _` has no closure rule declared at a view, at a nested concept instance, at a global instance,
    or after `use_concept` at a fixed substructure. At the view `ring.add` that takes `ring ?R ⟹ … ⟹ ?x + ?y ∈ carrier ?R`,
    which the shipped pattern and `_ ∈ ?var_X` let pass (read; the same shape run at `br.mul`, `Syn3_Patterns`: the goal at `br R` is left).
    It is the pattern's meaning as written; the package ships no such pattern.
    Such a declaration also never goes to a host (4.2): a site of the host that writes the matched subterm in constants of its own, where the pattern
    would no longer fit, has no copy either. Run (`Syn3_Cancel_*` on `syn_final3`): under `bm.mult _ _ _ = bm.mult _ _ _` the unit-group cancellation
    is withheld at `bm.units` and stays; `kmon.units.l_cancel` and `br.mul.units.l_cancel` are not bound, and `km a b = km a c ⟷ b = c` on units of `kmon`
    and the like at `br.mul`, proved without the pattern, are left. The same pattern written with a variable with a prefix for the structure
    (`bm.mult ?var_S _ _ = bm.mult _ _ _`) goes on to the host: both names are bound and both goals proved, as without the pattern.
    The user keeps the copy's name wherever the copy is made (4.1; `K.…` after `use_concept K:`) and `r[of_concept "…"]`.
    The concept's general rule stays declared, but it does not take these goals where the place writes them in constants or parameters of its own (run).
    In part 2, where the copy has a trigger premise (9.1; item 12), the template rule of the first site gives the instance at a fact that fits it,
    also after `use_concept` (9.5): at a substructure a fact on it; for the cancellation above a fact on `bm.units kmon`;
    at a view a fact of the host, which the declaration of a global instance hands over itself (9.11).
    The copy of a concept's own rule at a global instance without parameters has none: it is a default rule again only by hand,
    or once the pattern is given a variable with a prefix (`_ ∈ ?var_X` fires on no copy without a variable).

## 7. Tests and order of work

**Tests** (`tests/Import/Import_Test.thy`; no mutation tests).

For the direction check, as planned on 2026-12-24:
- Turned: `monoid.sub: one_in`, `monoid: the note of one_in at sub …`, and at `ngm.nsub` the unit, closure, the dest rule, the simp half of iff.
  Now: not declared at the site; no note of the host; the name bound; declared after `use_concept` at a fixed set.
- What they tested moves to one new nested concept instance of `ngm` whose copies name the ambient structure and the parameter both, `carrier = K ∩ carrier` (transparent):
  declared there; at `nzi` neither declared nor named, as the match shows no structure. It is also the new example for design E 3.5.
- `a declared copy has it in the claset and in a collection` keeps its subject, the import mark on declared copies; its specimen becomes `0 ∈ {0..9}` at `nzi`.
  `a handler as of another package`: the collection has `0 ∈ {0..9}`, and neither `ngm.one ?S ∈ ?H` nor `0 ∈ ?H`.
- `monoid.sub: the note made there is not imported there` moves behind `twice [concept_export]`, where `monoid.sub` still gives its host a note.
- New labels only: `zint: one_in at sub …` and `nzi at nsub: …` (the host has no note of the rule);
  `ngm.nsub: a rule that leaves the ambient structure open …` (withheld); `ngm.nsub: the facts whose rules are declared are named` (named, though not declared).
- New:
  - a rule of an ancestor at a nested concept instance with a bare carrier (the case of 2.5; it tells the check from the plain comparison);
  - a concept with a view of a monoid, and an instance of it with a bare set `H` in a child concept of `monoid`: the copy of `closed` is not declared there
    (the host is a child concept, so that it writes the structure with another constant than the view: the comparison with the original rule);
  - at a nested concept instance with a bare carrier, an extended cong rule and a `simp` rule of a registered relation:
    declared where the instance gives the relation as a constant of its own, not declared where the relation stays;
  - a copy that names substructure and parameter (declared);
  - a global instance with a field given as the identity: the copy is declared at the site;
  - an instance with a parameter and a condition, one field the identity and the operation not transparent (the row of section 2): declared;
  - in the existing `context monoid.sub`: the unit goal is proved with the rule at `[of_concept _]`, and after `use_concept` in a proof there;
  - the `dh` example of 6.9: at `dhi` the copy is a simp rule; at `dh.v` withheld and named; in a proof with `dh M`, declared after `use_concept "dg (dh.v M)"`.
- Unchanged and still passing in the trial: the relation copies of `nqm.quot` and `rel.q13` (`Calculation_Test`), `tests/Instance`.

For the pattern test and what goes to the host:
- The rows of 4.4 that no test has:
  - the unit group: withheld at its site; declared and named at a global instance, at a view with constants of its own
    and at a view that keeps the host's writing (`concept 'a bp = pm: "'a bm" + tag :: 'a`); withheld again, named and passed on at a view of a host
    without a field of its own (the shape of `bq`); at a global group no simp rule and named, cancellation with memberships in the carrier proved;
  - a unit group cut down by a parameter: at the host's sites not declared, not named;
  - a parameter that a view lays bare (the earlier planned test at `ngw.v` becomes this: no note of `ngw`);
  - the law of a map at a global instance, also where the law is an ancestor's;
  - an instance in the host's own constants (membership, under a negation, in a conjunction, under a binder);
  - a rule of a block with a concept premise of its own: at a view, at a global instance without q, and after `use_concept` at a fixed structure
    whose copy still writes a structure (`bm (br.mul R)`): declared in none;
  - a parameter where no pattern names the place, with and without a rule for the check.
- `use_concept` at a structure term of the host that is neither a variable nor a site: the cancellation on its units is a simp rule afterwards,
  and no simp rule has `concept (… ?H)` with a conclusion `… ∈ ?H`.
- The patterns:
  - the two prefixes side by side on one copy; a pattern of the user's own with each; `del`; `del "_ ∈ ?bare_var_A"` removes the shipped pattern and leaves `_ ∈ ?var_X`;
  - a pattern with two variables with a prefix (`?var_A`, `?bare_var_B`), as 1a–1c of `Syn3_Patterns`: both conditions holding, withheld;
    `?bare_var_B` got a variable that is not bare, declared; it got a variable that is in no concept premise (2.7 item 1), declared;
  - the same pattern and the host: both variables parameters of the instance, withheld and stays, no note of the host;
    one of them having got the host's structure variable and the other a bare parameter (`P (U ?var_S) ?bare_var_E` for a law `P carrier one`
    at an instance shaped like `bm.ue`, where the check is silent), withheld there, a note of the host, declared at a global instance of the host;
    the same pattern with `_` for the structure, withheld and stays, no note of the host;
  - places named by a pattern that fits and does not match (2.7 item 3), at an instance with carrier and unit bare parameters
    and the rest in the host's own constants (`br.mx` of `Syn3_Patterns`), under the shipped pattern and `s3two ?var_A ?bare_var_B _`:
    `(x ∈ carrier ∧ s3two carrier x (inv one)) = P x` is declared, as the second pattern does not fit;
    `(x ∈ carrier ∧ s3two carrier one (inv one)) = P x` is withheld by the shipped pattern, as the second fits though it does not match;
  - a pattern without a variable with a prefix: at an instance with a parameter the copy is withheld; a copy without a variable in its concept premises —
    at a global instance, and after `use_concept` at a fixed structure — is withheld too (2.7 item 7); withheld at a view, it stays;
    no copy and no name at the host's sites; names bound at the site, at the global instance and under `K:`;
  - a pattern declared after an instance does not change that instance;
  - a pattern with a binder (`∀x∈?var_A. _`) for a copy in the host's own constants whose body uses the bound variable inside a larger term: withheld;
  - a pattern declared in a concept's block withholds at a later instance; the warning in a locale; the error in a proof;
    and what `on_theory_as` gives by design D 11.4 and 11.5: a bundle that carries the declaration into a context warns once per stored declaration;
    an Eisbach method that writes the attribute is silent where it is defined and gives the error where it is used.
- A law `P carrier one` of the richer concept under a pattern of the user's own at the place of the structure term, `one ?var_S`, removed with `del` afterwards:
  at the unit-group instance the pattern's variable gets the host's structure variable and nothing else withholds — not declared there, declared at a global instance
  of the host and at the view that keeps the host's writing; at the instance with a bare parameter the check gives the parameter a term as well — it stays,
  and the host's sites have no copy.
- The owner's counterexample beside clause (b), at one instance in the host's own constants with `inv` a bare parameter `f`, where the check is blind:
  `{x ∈ carrier. inv x = inv one} = {one}` is declared, as `?f` is also applied to the bound variable and so is not bare (2.7 items 3 and 6);
  `inv one = one` is not.
  And for an applied variable that is in no concept premise: `Q (F one) carrier` with `F` the law's own variable, at an instance with `one` a bare parameter
  and the carrier in the host's constants (`bm.ue` of `Syn3_Patterns`), is declared.
- One declaration that makes two rules, the first no longer withheld once the host's structure variable is left out, the second still withheld then
  (`mult one one = one ∧ swQ carrier one` at a nested concept instance with a bare carrier): it stays, no note of the host.
- From the code review (review 5), all in the candidate's `Import_Test`:
  - step 2 of the order (3.2) where a declaration could be passed on: at a view of a group (`bv.grp`) the cancellation on the units is not declared,
    named `bv.grp.units.cancel` and no note of `bv`, while the closure on the units is a note of `bv`; the group's own cancellation is proved at `bv V`.
    In a proof, after `use_concept K` at a group `bg (bm.usub (bmk n) H)`: no simp rule, named `K.units.cancel`;
  - a `?bare_var_` variable under two binders of the pattern (`bO (λx y. bN ?bare_var_A _ _) _`): a law whose copy is eta-contracted through one binder
    and one contracted through both are withheld and named; the second law with another constant is declared;
  - the comparison with the general form of a note made at a site: the rule declared at a nested concept instance `dg.dcut` (`carrier = K ∩ carrier`)
    has a copy at the view `dh.v` that the direction check withholds against that rule alone, not against the original rule:
    not declared, named `dh.v.dcut.dz`, a note of `dh`;
  - the law of a map where the check is blind: with the map's components refined by views (`A: bg where bm = S`) both laws are withheld
    by the pattern test alone and named;
  - a fact of two theorems, the first of which stays at a view: both at the view, the second alone at a global instance of the host (design E 3.2);
  - a pattern deleted between two sites (6.11), in a world of its own;
  - a check that a copy is named and not declared writes its text once (`withheld`); the texts of a view print `?𝒮`.
- For the note's way back (3.2 step 2, 3.3):
  - at `dhi` the copy of the rule of `dg.dcut` that came through `dh.v` is a simp rule and named `dhi.v.dcut.dz`;
  - a rule that comes to a site through two others, in a world of its own (that of `OptG_Core`: `kf` with the cancellation through its view `cm`,
    `br` with the nested concept instance `core: kf` on its units): at a global `br` and at a component the copy is declared and named and its goal proved;
    at a global `kf` with transparent fields one rule with the left side, the goal in the carrier proved, the goal in the units left
    and proved with the copy by its name; at a global `kf` whose operation is not transparent the goal in the units left;
  - a rule that two sites in a row withhold, at `bm.units` and at the view `bq.v`: at `bqi`, a global `bq`, its copy is declared and named `bqi.v.units.cancel`.
- In `Own_Import_Test` (3.4): an `[intro]` rule with a concept premise of its own over a bare parameter, and an `[intro]` rule
  `P (dm.carrier (dg.dm (dh.v 𝒮)))` in a concept shaped like `dh`: the copy at the own structure variable is there, and `blast` proves the goal in the lower writing.

**Order.**
1. This plan: reviewed, its runs made (status); the owner decides what is left to him (section 11).
2. Design E, the texts of 4.6, by hand; Fable agents proofread; the owner's leave; commit.
3. Code in IM and tests (section 5); code review. Gate:
   - the test sessions pass with the new tests;
   - the declared copies of `tests/Import`, with the tests as they stand before the edits above, before and after on the same base:
     exactly the 24 lines of `diff W/work/decl_base.txt W/work/decl_h.txt` go and none comes;
     a difference in a test added since 9b14435 is named in the report with its reason;
   - one run of concept migration's chain with B1's runner: the declared copies are those of `v34_copies.txt`, the last theory has 626 fact names
     (variants that sent more to the host had 667 and 693), and no step fails that is not one of the nine.
     These figures are of the chain with homomorphisms as concepts; if the chain is moved to the library's new form before the code lands,
     today's package and the trial are measured on the new chain first, and the gate takes those figures.
   - No time condition.

   Done, 92e8c2b, by the owner's order of 2026-12-27 (「同意，构建并在全部通过后提交推送」). The gate as it came out:
   - `Concept` and the 14 test sessions pass on concept's tree at 033dd4e;
   - the 24 lines go and none comes, on ee26232, whose `concept_import.ML` and `tests/Import` are those of 4489498; no test added since 9b14435 turned;
   - the chain in its form `lib_now`, by the no-build loader on 4489498: 106 declared copies at 24 sites (before: 150), 626 fact names (641), the nine steps (none);
     the lists of copies and of failing steps are those of the runs of section 8.
   - The attributes inside `[concept_export [A…]]` (`CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md`, in the package since ee26232) are asked neither test, in any call,
     also in `use_concept` without a name, where a declaration beside the mark is judged; tests in `Inner_Attribute_Test`.
4. Notice to B4, concept migration, B1, B3, concept E and zone C: what the default simpset and claset lose (6.1), the names (6.7), the nine steps, the attribute of 2.8.
   Sent on 2026-12-27.
5. Part 2, when its conditions hold (section 9).

## 8. What was run

Everything is in `W` (`W/README.md`); runs by B1's loader (console on the HOL heap of concept's tree, no build) unless said otherwise. Loaded machines: times compare by their order of magnitude.

- **Variants**, each the package at 9b14435; up to `syn_final2` only `concept_import.ML` is changed:
  `direction_h` (the check as reviewed; B1's V14), `team_j_site` (the Opus judge's ruling; V30; 24 differing lines against `direction_h`),
  `syn_final` (the two tests, the strict reading under the one prefix `var_`; V34; 188 differing lines against `team_j_site`),
  `syn_final2` (the same with the two prefixes: 37 differing lines against `syn_final`; `fable_team/syn_final2_report.md`).
  `syn_final3` (the pattern test per rule, and one function `withheld` that takes the variables to leave out; 203 differing lines against `syn_final2`;
  besides, one line in each of three files for the new Pure; `W/trial_final3_report.md`), with it `syn_final3_off` and `base3`.
  `syn_final4` (the three changes of review 4: 47 lines added and 25 removed against `syn_final3`; `W/trial_final4_report.md`)
  is the trial of this design (section 5). "The trial" without a name means `syn_final4`.
- **Reports:** `review_1`, `review_2` (the two reviews of the check), `review_3/judgement.md` (the review of 2.7–9);
  `fable_frequency_report.md` (how often the view shape and the unit-group shape arise);
  `PROPOSAL_withheld_declarations.md`, `fable_chain_report.md`, `fable_site_report.md` (two Fable agents on what goes to the host);
  `team_discussion/judgement.md` (the Opus team's ruling); `PROPOSAL_wide_rules.md`, `fable_team/checks.md` (the four Fable agents and their checks);
  `fable_team/syn_final_report.md`, `fable_team/syn_final2_report.md` (the trials);
  `fable_part2_report.md` (a Fable agent's decisions on 9.4, 9.10 and 9.12; its probes `Fab3_Shapes`, `Fab3_Hom`, logs `syn_final2/fab3_shapes.log`, `fab3_trace/fab3_hom.log`).
- **The ported library** (concept B1 on cslh19; `ai-artifacts/concept_B1_mepo_2026-12-20/simp_search/measure/`, report `v34_REPORT_2026-12-25.md`; E2 checked copies and trace counts).
  It is the chain in the form with homomorphisms as concepts (status); 16 of its 24 sites are their global instances and views
  (`hom.*`, `monoid_hom.*`, `group_hom.*`, `ring_hom.*`, `module_hom.*`, and the five instances). The other 8 are
  `group.subgroup`, `monoid.submonoid`, `ring.add`, `ring.subring`, `ring.quotient`, `module.R`, `module.submodule`, `module.quotient`:

  | | today (V0) | the check alone (V14) | both tests (V34) |
  |---|---|---|---|
  | declared copies at 24 sites | 150 | 109 | 106: V14's less the unit laws `?f 𝟭 = 𝟭` at `ghom`, `rhom`, `modhom` |
  | failing proof steps | 0 | 9 | the same 9 |
  | fact names at the end of the last theory | 641 | 626 | 626 |
  | 252 timings (some of them the same goal under several settings), sum in s (least of the runs; V14 and V34 two rounds each) | 188.0 | 12.13, 11.99 | 11.59, 11.49 |
  | largest timing in s | 9.60 | 1.86, 1.78 | 1.79, 1.74 |
  | the chain's load in s (sum over all files) | 13.94 | 10.22, 10.03 | 10.65, 9.50 |

  - 82 of the 252 are proved under each of the three, and no outcome differs. The set holds no provable closure goal on a known substructure
    and no law of a homomorphism, so it shows the time saved, not the loss of 6.1; the nine steps and `Strict_World` show that.
  - V14 and V34 ran alone at load 4–8, V0 the day before at load 1–4.
  - With the first part of zone B's search prototype and the check (earlier form): 3.3 s; with that part alone on today's import: 68.7 s.
  - The nine steps: `coset.thy` 15, 20, 28; `equality.thy` 38, 40, 42, 64; `ring_sub.thy` 19; `module.thy` 64.
  - The trace of V34: 168 withheld judgements, 58 traced to the pattern test and 110 to the direction check; all stay.
    V34 did not ask the check where the pattern test had named another variable than the host's; the check alone (V14) withholds 41 of the same 44 declared copies.
    The splits between the two tests given below for `tests/Import`, `tests/Instance` and the probes have the same bias.
  - Every declaration of V0 that V34 withholds (44) is withheld by the pattern test.
    The 110 of the check are 101 copies at `rhom` (56), `modhom` (41), `ghom` (4): rules of the source and target structures,
    such as `⟦concept (rhom ?R ?K ?f); ?x ∈ carrier ?R⟧ ⟹ ?x +⇘?R⇙ 0⇘?R⇙ = ?x` (on account of `?R`), which today's package does not declare either
    (a match does not bind `?K` and `?f`). So on the library the check changes no declared copy.
    20 of the pattern test's 58 are likewise not declared today (the laws of the map at the homomorphism sites).
  - The library tells the Opus judge's two variants (V30, V31) apart from V14 only in the names: 109 declared copies each.
- **`tests/Import`** (17 theories) and **`tests/Instance`** (12):
  - under the check 24 declared-copy lines fewer than today (`diff W/work/decl_base.txt W/work/decl_h.txt`), all with a bare parameter where a match binds;
    the rule of 2026-12-17 drops 11 more, relation copies of quotient-like instances;
  - under `syn_final` and `syn_final2` the same declared-copy lines as under the check; the output equals `team_j_site`'s but for the one note of 6.14;
    29 withheld judgements, 16 traced to the pattern test, 13 to the check; the same eight failing checks, those that section 7 turns or moves;
  - the pattern test alone leaves 10 of the 24 declared (three independent runs) and the unit-group copy at its site;
  - `tests/Instance` passes: 37 withheld judgements, all traced to the pattern test.
- **Probes** (28 theories on `syn_final` and `syn_final2`): 97 withheld judgements, 62 traced to the pattern test, 35 to the check; 18 go to the host, all by the check.
  - `Syn_W_View`: the run of 4.2 for views.
  - `Syn_F1_Pre`: a parameter that only the check names, beside the host's variable that a pattern names. Its pattern `bm.one ?var_S` is artificial:
    it names the place of a structure term, which the shipped pattern cannot, as a concept's structure is never a set or a function.
    On `syn_final2` the copies of `f1pq` at `bm.units`, `bm.cunits` and `bmr.runits` are withheld by the pattern test alone and go to the host;
    at `bm.usub` the check names `?H` too and the declaration stays, so `br.mul` has no copy `… ⟹ f1pq ?H (br.runit ?𝒮)`.
  - `Syn_Final_Cut`: the table of 6.2 and the row "a unit group cut down by a parameter" of 4.4.
  - `Syn_Final_Points`: a copy where the first match of the check and all its matches give different variables; a copy where no concept premise holds all the variables.
  - `Syn_F2_Shape`: shape (a) of 9.4. `Team_C6_View2`: the shape of the former cost item 15 (3.3). `Team_R2_Group`: the copies at a global group (3.2 step 2).
  - `Syn_Final2_Prefix` (on `syn_final2`): the two prefixes side by side. Under the shipped pattern `brep (bm.shp ?S ?H) ?x ∈ ?H` is declared and its goal proved;
    once `_ ∈ ?var_X` is declared, the same copy at a later instance is withheld on account of `?H`. Likewise `swQ ?bare_var_A _` against `swQ ?var_A _`
    on `swQ ?H (brep (bm.X ?S ?H) one⇘?S⇙)`. `del` takes a pattern back.
  - Where the check is blind, per simp call: closure in `br` beside the `br.isub` copy 1.9–2.2 ms against 0.7–0.8 ms without it;
    `inv G 𝟭 = 𝟭` in a group beside the unit-law copy 1.3–1.8 ms against 0.41–0.45 ms.
  - Cost per judgement: the pattern test 13–41 µs, the check 50–130 µs (counters of two trials).
- **The five runs that the review wanted** (2026-12-26 04:27–04:37, on `base` and `syn_final2`; `W/work/Rev3_*.thy`, logs `rev3_*`, `W/review_3/runs_report.md`).
  Each shows what the plan says:
  1. `Rev3_Use`, `use_concept V: "bm (mkm n)"` at a structure of the host that is no variable (3.4, 6.2, 6.5): the cancellation goal on `bU (mkm n)` is left before the call
     and proved after it; the simp rules that mention `mkm` afterwards are the two cancellation copies under `concept (bm.units (mkm n))` and `concept (bm.cunits (mkm n))`,
     none under `bm.usub`; `V.units.l_cancel` is bound. On `base` the goal is proved before the call.
  2. `Rev3_View`, the remedy of 6.9: after `use_concept K: "dh M"` the goal `dfz (dm.carrier M) = dm.one M` is left; after `use_concept V: "dg (dh.v M)"` it is proved,
     `V.dz` is bound, and `dg.dz[of_concept "dg (dh.v M)"]` reads `dfz (dm.carrier M) = dm.one M`.
  3. `Rev3_C1`, a global group (6.2): `a ∈ bU (bg.bm kgrp) ⟹ … ⟹ (gm a b = gm a c) = (b = c)` is proved on `base`, left on `syn_final2` by plain simp
     and proved there by `simp add: kgrp.units.l_cancel`. The same goal at an abstract `bg G`, and with the units only known to lie in the carrier, is left as well.
     The six goals at sites of the host that are no groups stay proved.
  4. `Rev3_Trig`, a rule with a concept premise of its own after `use_concept V: "bm (br.mul R)"` (4.4):
     on `base` `⟦bg (bm.usub (br.mul R) ?K); …⟧ ⟹ br.times R ?x ?y ∈ ?K` is a simp rule; on `syn_final2` it is withheld on account of `?K`, no simp rule, and `V.own_closed` is bound.
  5. `Rev3_Bcm`, a nested concept instance of a concept that adds only assumptions (4.4, 6.2): at `bm.cen` the copy
     `concept (bm.cen ?S) ⟹ … ⟹ (mult ?S y x = mult ?S z x) = (y = z)` is declared, with no withheld judgement; at `kbcm` it stands beside `kbcm`'s own copy.
     `base` gives the same copies.
- **The trial of the corrected reading, `syn_final3`** (an Opus agent's code and probes, `W/trial_final3_report.md`; run by E2's queue on
  2026-12-26 17:22–18:06 on the heaps of concept's tree as rebuilt that day; no `CMD FAIL` but the two that `syn_final2` has as well):
  - What was run on `syn_final2`, again, but for `Fab3_Shapes` and `Fab3_Hom` (run on `syn_final4`, below):
    28 probe theories 97 judgements, the seven single theories 106 against 105, the `Rev3` theories 20,
    `tests/Import` 29, `tests/Instance` 37 — goes or stays, trigger premise and declared copies the same on every line but one.
    The one: `sp3 ?var_A ?bare_var_B _` on `concept (br.mix ?S ?H ?e) ⟹ sp3 ?H ?e (brep (br.mix ?S ?H ?e) ?e)`, where `?e` is not bare —
    withheld before, declared now, and its goal proved (2.7 item 5). The five patterns without a variable with a prefix that gave the error are accepted.
    The trace's columns for the test and its variables differ on 124 lines (mostly `P` now `PD`): both tests are always asked.
  - `Syn3_Patterns`. Two variables with a prefix: one condition failing (the variable not bare; the variable in no concept premise), declared;
    both holding, withheld and stays;
    one of the two having got the host's variable (`s3host (bU ?var_S) ?bare_var_E` at `bm.ue`), to the host, and declared at `kmon` and `br.mul`,
    where the pattern no longer matches (`bU kmon`).
    No variable with a prefix (the owner's ruling, the switch on): withheld and stays at an instance with a parameter, at one without, and at the view `br.mul`;
    at `kmon` the copy without a concept premise is withheld with its name bound and no trigger premise; the global instance `kbr` and the view `bq.qr`
    of the host have neither copy nor name; after `use_concept K:` at a fixed `bm.usub M H` both rules are withheld, `K.par` and `K.vw` bound, the goals left.
    Trigger premise for it: the first in 17 lines, the second in 3 (the rule of a block whose own concept premise holds every variable),
    none in 6 (no concept premise, or none that holds every variable) — as 9.1 says.
    With the switch off (`syn_final3_off`), the reading that the owner ruled out: from a view it goes on and is declared at `kbr`.
  - `Syn3_Cancel_None`, `_Plain`, `_Var`: cost 6.16.
  - `Fab4_Host` on `base3` and `syn_final3` (4.3): `br.mul.usub.m_closed` is bound on `base3` and not on `syn_final3`; `kmon.usub.m_closed` on neither;
    `br R ⟹ … ⟹ br.times R a b ∈ H` by plain simp proved on `base3`, left on `syn_final3`, proved on both by
    `bg.m_closed[of_concept "bg (bm.usub (br.mul R) H)"]` and after `use_concept K:`.
- **The trial with the three changes of review 4, `syn_final4`** (an Opus agent's code and probe, `W/trial_final4_report.md`, `W/syn_final4.diff`;
  `concept_import.ML` alone differs from `syn_final3`; the queue of 2026-12-26 19:28–19:41 on the same heaps; no `CMD FAIL` but the same two;
  E2 checked the lines named here against the logs). The three changes: a pattern is fitted only where its variables with a prefix get variables of `V`
  less those left out; clause (b) asks the same of the head (2.7 item 3); the trace's trigger premise has the second clause of 9.1.
  - `Syn4_Patterns` (`Syn3_Patterns`, whose part gives the same lines as before, with the seven laws of the judgement's "Runs wanted"): each as expected.
    - At `br.mx` under `s3two ?var_A ?bare_var_B _`: `(x ∈ carrier ∧ s3two carrier x (inv one)) = P x` is declared, also at `bm.usub`
      (`syn_final3` withholds it); `(x ∈ carrier ∧ s3two carrier one (inv one)) = P x` is withheld by the shipped pattern and stays.
    - At `bm.ue`: `Q (F one) carrier` with `F` the law's own variable is declared (`syn_final3` withholds it);
      `(s3host carrier one ∧ s3w one) = P one` under `s3host (bU ?var_S) ?bare_var_E` and `s3w ?bare_var_E` is withheld, goes to the host
      and is declared at `kmon` and `br.mul` (`syn_final3`: stays); `s3hb carrier one` under `s3hb (bU _) ?bare_var_E` is withheld and stays, no note of `bm`.
    - At an instance `br.mi` with `inv` a bare parameter `f`: `{x ∈ carrier. inv x = inv one} = {one}` is declared and its goal proved;
      `inv one = one` is withheld and its goal left.
  - Against `syn_final3`, the lines of withheld judgements (`W/work/syn4_f4z.py`): the 28 probe theories 97, the seven single theories 105,
    the `Rev3` theories 20, `tests/Import` 29, `tests/Instance` 37, `Syn3_Patterns` 48, `Syn3_Cancel_*` 13, `Fab4_Host` 14 —
    goes or stays, trigger premise and declared copies the same on every line but three, where the trigger premise is 2 in place of 1:
    the copies at `s.group`, `s.comm_group` and `s.marked` of `Core_Test3` with two concept premises (9.1, second clause).
  - `Fab3_Shapes` (14 withheld judgements, against `syn_final2`) and `Fab3_Hom` (126, against `fab3_trace`; 9.4, 9.10, 9.12):
    goes or stays and trigger premise the same on every line.
  - The trace's column of the variables that withhold each alone (read by no rule, 4.4) differs on 6 lines at `br.img`
    (`?e` is no longer named beside `?f`: with `?f` left out clause (b) has no head in `V`), and names no variable at the second law of `br.mx`
    and at the law of `bm.ue` that goes to the host (with one variable left out, the pattern with two no longer fits, so the other is not bare).
- **The candidate of part 1, `impl`** (Opus agents' code and tests in five rounds, `W/impl_report.md`, `W/impl.diff`; the package at f5b6714,
  loaded without a build; `impl_base` the same commit unchanged; E2 checked the figures named here against the logs).
  The figures are of the third round unless another is named. Since the fourth, `generals` and step 2 follow the note's way back (3.2, 3.3):
  `Import_Test` 519 checks, none wrong; every listing equal to that of variant B below; the gate the same 24 lines; the failing commands the same.
  The fifth is the tidy-up of review 6 and one check more (section 7, `bqi`): `Import_Test` 520 checks, none wrong; with the fourth round's tests
  the 47 listings of `tests/Import`, `tests/Instance` and `tests/Reasoner` are the fourth round's byte for byte, so the gate was not run again.
  - The change: `concept_import.ML` 320 lines added and 51 removed, `concept_reasoner.ML` 35 and 23 (`on_theory_as` exported, `note_deletion_as`),
    `Concept.thy` 5 (the shipped pattern); tests in `Import_Test`, `Own_Import_Test` and `Reasoner/Local_Context_Warn_Test`.
  - `tests/Import` 17 theories without a failing command, `Import_Test` 505 checks, none wrong; `tests/Instance` 12, `tests/Reasoner` 18,
    `Item_Rules` 189, `Rule_Attributes`, `Methods`, `Match`, `Dynamic_Import`, `Type_Names` without a failing command.
    The failing commands elsewhere are the base's, with the same messages: `Declaration` 3, `Search` 1, `Notation` 8, `Item_Values` 1.
  - The gate on declared copies, the final code with the base's tests against the base: 505 lines become 481; exactly the 24 lines of
    `diff W/work/decl_base.txt W/work/decl_h.txt` go and none comes (`W/work/impl_gate_round3_old_tests.diff`).
    The base has two lines more than 9b14435, from tests added since; both stay.
  - Against the trial `syn_final4`, the first round's code: all 573 lines of withheld judgements the same (`W/impl_tools/cmp.py`; the implementer's count).
    The later rounds changed the attribute, the place of a pattern's variable under binders, and comments.
  - The defect that review 5 found, seen before its repair: under `bO (λx y. bN ?bare_var_A _ _) _` the copy `bO (bN ?I) (br.runit ?S)`,
    contracted through both binders, was declared (`W/impl/round3_two_binders_present_at.log`); withheld since.
  - Decided on the candidate's open points by Fable agents (`W/fable_impl_questions.md`, `W/fable_fact_numbers.md`, `W/fable_pattern_del.md`):
    2.7 item 8, 6.11, design E 3.2.
  - On the ported library (2026-12-27, an Opus agent, `W/lib_run_report.md`, files `W/work/lib_run/`; loaded without a build; E2 checked the counts,
    the nine steps and the comparisons in its files). The chain of the set `proofs` of 2026-12-25, on the copy of the library used then and on today's;
    the figures are the same on both.

    | | the package unchanged (f5b6714) | the candidate (fifth round) |
    |---|---|---|
    | declared copies at the 24 sites | 150 | 106 |
    | failing proof steps | 0 | 9 |
    | fact names at the end of the last theory | 641 | 626 |

    - The 106 copies are those of `v34_copies.txt` byte for byte, the 150 those of V0; the nine steps are the nine of section 6; the 15 names are those of 6.7.
    - The candidate's third round (A) and the variant G give the same as the fifth round (B) in everything listed: copies, failing steps, names,
      notes made at sites, the simpset and the imported classical rules at the end.
    - Where A and B could differ: of 1314 judgements that reach step 2, 502 are about notes made at two or more sites in turn;
      `generals` gives the same rule under A and B at each, and step 2 holds at none. So the library does not have the shape of the former cost item 15.
    - This is the library item of the gate of section 7 for the candidate, but for the runner: the gate names B1's runner on a built heap.
  - Not run: a session build; the timing sets of the library; `tests/Locale_Hiding`; `Notation/Rewrite_Test` (the loader does not resolve `HOL-Library.Rewrite`).
- **The note's way back, measured** (2026-12-27; Opus agents, `W/impl_b_report.md`, `W/impl_g_report.md`; all on the candidate's third round,
  loaded without a build). A = the candidate, `generals` and step 2 asking for the original rule alone; G = `generals` alone following the way back
  (`W/impl_g`, 15 lines added and 6 removed without comments); B = both (`W/impl_b`, 23 and 9).
  - The gate on declared copies (the base's tests): the same under A, B and G, the 24 lines go and none comes.
  - `tests/Import` with the candidate's tests: 505 checks, none wrong, under each; B and G have one declared copy more than A,
    `concept (dg.dcut (dh.v dhi) ?K) ⟹ dfz (?K ∩ dm.carrier dhi) = 0` at `dhi` (named under A too). `tests/Instance`, `tests/Reasoner`: no difference.
  - Probes (`OptB_Dhi`, `OptB_View2`, `OptG_Core`; "base" the unchanged package):

    | site | what | base | A | G | B |
    |---|---|---|---|---|---|
    | `dhi` | the goal `dfz (K ∩ dm.carrier dhi) = 0` by `simp` | proved | left | proved | proved |
    | `xmon` | the closure copy of `bg.cent`: declared, named | no, no | no, no | yes, yes | yes, yes |
    | `xmon` | its goal with `simp del: mem_Collect_eq` (plain `simp` leaves it everywhere) | proved | left | proved | proved |
    | `brg`, `bw.r` | the cancellation in the units: declared, named; its goal | no, no; proved | no, no; left | yes, yes; proved | yes, yes; proved |
    | `kfg` (a global `kf`, transparent) | rules with the left side `lm ?y ?x = lm ?z ?x` | 2 | 2 | 2 | 1 |
    | `kfg` | the goal in the units | proved | proved | proved | left; proved with `simp add: kfg.core.cm.r_cancel` |
    | `kfn` (the same, `times` not transparent) | the copy through `br.core`: declared; named | no; no | no; no | no; yes | no; yes |
    | `kfn` | the goal in the units | proved | left | left | left |

    At `brg`, `bw.r` and `kfn` the base proves the goal by the general rule of `br.core`, which the two tests withhold at its site.
  - Time, a stopwatch in `import_notes` over the `tests/Import` run (2554 calls, 2.2 to 3.7 s of a run of 125 to 200 s wall):
    `generals` and step 2 together take 0.17 to 0.30 s under A, 0.28 to 0.42 s under B, 0.31 s under G.
  - On the ported library A, G and B give the same (the candidate's entry above).
  - Not run under B or G: the other test directories; a chain of four or more sites.
- **Earlier runs of the check** (2026-12-24; details in `W/PLAN_before_2026-12-26.md` section 8):
  - `Strict_World`: 14 closure goals on `gg.sub` go from proved to left (4 at theory level, 3 in the block, 4 in a proof before `use_concept`, 3 in `context gg.sub`),
    the same 14 under `syn_final`; after `use_concept` all are proved. Under the plain comparison `closed` and `one_closed` stay declared at `gg.sub`.
  - `Ctx_Probe`: the remedies of 6.1 in `context gg.sub`. `Anc_Probe`: the comparison with the original rule. `View_Probe`: the example of 6.9.
  - `Hook_Probe`: an instance as the instantiation leaves it and as `selector_simplify` writes it (9.11).
  - `use_concept` at one fact: subgroup 8.5–9.3 ms, subring 21.5–21.7 ms, submodule 40.1–40.8 ms; after it closure on that substructure is proved by simp in 0.1–1.1 ms.

## 9. Part 2: a withheld declaration becomes a template rule

Built on the owner's word of 2026-12-29 (「可以，开始实现，并在 concept 的树上构建测试」), committed on his approval of the same day.
B3's mechanism is `TEMPLATE_RULE_PLAN.md`; its section 9 has this part.
The owner to B3, 2026-12-24 13:12:54: 「也许被这一道新的闸门拦住的就自动转为你这边的 auto rule」.
Acceptance of this part includes the library chain with each of the two flags of item 8 alone and with both off,
and tests of the trigger premise, which the chain does not test (all its 168 withheld judgements have the first premise).
The tests are `tests/Import/Withheld_Template_Test.thy` and `Withheld_Merge_A`, `_B`, `_C`. Each case hands a fact over in a proof:
- the second premise, as the first does not end the withholding: the parameter that a view lays bare —
  `wv M` alone gives no rule, `wm (wm.cut (wv.av M) A)` gives the rule for `A`;
- the second premise, as the first leaves a variable that no match binds: `in_sub` at `wg.sub` —
  `wg (wg.sub M N)` gives no instance of it, `wg (wg.sub (wg.sub M N) A)` does;
- the second premise, for a pattern without a variable with a prefix, on a copy that the check withholds as well:
  `q_own` at `wv.av`, where the check alone would give the first;
- the third premise, as a premise of the rule's own gives no value: `inner` at `wg.sub` —
  `wg (wg.sub M N)` gives no instance of it, `wg (wg.sub (wg.sub M N) A)` gives `?x ∈ A ⟹ ?x ∈ N`;
  the same law as `[intro]`, and with the matched premise first as `[dest]`; a member of a family gives nothing until its fact is stated;
- none, so no template rule is registered: `q_apart` at `wv.av`;
- a concept fact of a theory (item 11), handed over by `template_instantiation`: closure is proved by simp,
  with the closure rule declared before the fact and after it.
  With a `[concept_intro]` lemma and no command it waits for zone B's step (item 11).

1. **What.** Where a test withholds a declaration at a site, the site registers the copy as a template rule;
   its attributes are the withheld declarations as they go with the copy (4.6).
   **Trigger premise:** the first concept premise of the copy such that, with its variables left out (3.1), the two tests do not withhold the declaration,
   and a match binds every other schematic variable, of terms and of types, of the concept premises.
   Only a match counts: a premise of the rule's own, which determines such a variable for a declared copy
   (the first condition of "shows its structure"), does not determine it here.
   Where there is none, no template rule is registered (item 5).
   In words: the first concept premise whose fact, once given, leaves an instance that is no longer too general
   and whose concept premises have no variable but those that a match binds.
   **Where a pattern without a variable with a prefix withholds the declaration**, which is never lifted (3.1), the trigger premise is instead
   the first concept premise that holds every schematic term variable of the copy's concept premises, whatever else withholds the declaration:
   such a premise ends every other withholding too, since the check, the patterns with such a variable and clause (b) read only these variables (3.1).
   Where there is none, no template rule (item 5).
   The instance gets the attributes as written, without a test (item 2); that is the owner's 「替换为 `[template [attribute]]`」.
   - A copy without a concept premise has no trigger premise: the usual copy of a concept's own rule at a global instance without parameters (`int.group`).
   - **Decided by E2 on the owner's leave** (2026-12-26 13:58:11, 「全部交给你或者 Fable agents 自决了」; `W/fable_chain_redesign.md`, `W/fable_chain_ruling.md`,
     `W/reexamine/5.md`; the second clause of the first sentence by the judge of review 4, `W/review_4/judgement.md`).
     For a pattern with several variables with a prefix, by the first sentence: the first concept premise that holds one of them
     and leaves every other variable of the concept premises to a match.
     Not taken: the copy's first concept premise whatever it holds, which for `⟦br ?S; bg (bm.usub (br.mul ?S) ?K)⟧ ⟹ P ?K (br.runit ?S)`,
     withheld by `P _ _` alone, gives at a fact `br R` a default rule with `?K` open, the shape that the user declared too general;
     no template rule at all for a pattern without such a variable, the letter of "never lifted", which would make such a pattern a deletion;
     and one sentence for all cases.
   - At every first site, where q qualifies by the sentence that applies, it is q, the copy's first premise.
   - Where the first premise leaves a variable that no match binds, it is a later one:
     at `⟦concept (s.group ?G ?H); concept (group.at_sub (s.group ?G ?H) ?Ha)⟧ ⟹ one ?G ∈ ?H` it is the second.
   - A variable that the tool would take from a fact at hand, through a premise of the rule's own, is such a variable.
     At the substructure sites the copies of `subgroup_mem [simp]: x ∈ H ⟹ subgroup H ⟹ x ∈ carrier`,
     `⟦concept (subgroup⇘?S⇙ ?Ha); ?x ∈ ?H; group (subgroup⇘subgroup⇘?S⇙ ?Ha⇙ ?H)⟧ ⟹ ?x ∈ ?Ha`, are triggered by the third premise:
     `group (subgroup⇘subgroup N⇙ A)` gives `?x ∈ A ⟹ ?x ∈ N`, and `subgroup N` gives no instance of them.
     - Decided by a Fable agent, 2026-12-30 (`concept_E_import/trigger_20261230/fable/decision.md`), on B5's finding;
       built and landed on the owner's word, 2026-12-30 (「可以，构建并在全部通过后提交推送」; `contrib/concept` 13ed656).
     - Not taken: the first premise, which a premise of the rule's own would allow. Its instance `⟦?x ∈ ?H; group (subgroup⇘subgroup N⇙ ?H)⟧ ⟹ ?x ∈ N`
       takes `?H` from every fact `_ ∈ _` at hand and searches, at each goal `_ ∈ N` (figures in item 9).
     - Not taken either: no template rule for such a copy. It loses the membership where the fact on the inner substructure is stated, for no time that was measured.
     - Cost: where the inner substructure is known only through a fact with premises (`⋀A. A ∈ F ⟹ group (subgroup⇘subgroup N⇙ A)`),
       the membership in `N` is proved only once that fact is stated for the one at hand, as for closure (item 8). No step of the library is of this kind.
   - At a view, for a parameter of a note that came through a nested concept instance, it is the instance's premise, the second:
     `c7a ?S ⟹ concept (bm.cut (c7a.av ?S) ?K) ⟹ …` is triggered by a fact on `bm.cut (c7a.av M) A`;
     concept's hook then removes `c7a M` where concept's search proves it (item 11).
   - For a rule of a block whose own concept premise holds the variable, it is that premise:
     `⟦br ?S; bg (bm.usub (br.mul ?S) ?K); …⟧ ⟹ br.times ?S x y ∈ ?K`, the second of four.
     At `kmon`, a global instance without q, it is the first: `⟦bg (bm.usub kmon ?K); …⟧ ⟹ km ?x ?y ∈ ?K`
     (this copy shows no structure; a pattern withholds it, so by item 12 it is registered).
   - Triggered by `c7a ?S` or `br ?S` alone, the instance would be the rule that is too general again, on one structure.
     In the traces of `syn_f4_z`, by the first clause: the first premise in 148 of 157 withheld judgements, the second in 9;
     with the second clause 145 and 12 (the three copies `s.group`, `s.comm_group` and `s.marked` of `Core_Test3`; run on `syn_final4`, section 8).
   - B3's interface can name any premise (item 6).
2. **Effect.** At a fact that fits the trigger premise and is applied to the templates, B3's package makes the instance and applies the attributes to it:
   `x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H` for the fixed `H`.
   The copy's other premises stay on the instance as conditions, except the concept premises that concept's hook removes (item 11).
   The attributes are applied as written, as a locale does at `interpret`, so the test of design E 4.4 for `trans` and `sym` is not made on an instance.
   Cost: where Calculation already has a rule that gives the instance's conclusion without the instance's further conditions,
   `also` leaves those conditions or `symmetric` reports multiple unifiers, as after a stock `interpret`.
   It takes a relation given as a parameter or a relation rule of the unit-group kind; neither was seen.
   The two `trans` declarations withheld in `tests/Import` (`rel.q13`, `rel.q13b`) are no such case: they state their membership conditions first
   (design E section 15 item 44). The ported library has no `trans` or `sym` copy.
3. **Why import does it.** The rule to instantiate is the site's copy. The general rule cannot carry the mark: `semigroup.closed` would give an instance at every semigroup fact.
   The named copy can also be marked by hand once the mechanism exists, one line per rule and site: 14 lines for the migration library's four substructure sites,
   again for each later rule and substructure, with nothing shown where one is missing. Bringing a declaration to the sites is what import is for (design E section 1).
4. **Which sites register** (a Fable agent's decision, 2026-12-26, `W/fable_part2_report.md`;
   approved by the owner, 2026-12-26 16:27:39, 「按 Fable 的决策来」):
   only the first import site on the note's way that withholds a declaration registers it.
   A site registers nothing for a note made at a site whose own rule the two tests withhold against the two rules that its own site compared it with,
   which is what `generals` already asks (3.3).
   The other answer was "each site that withholds".
   - The two differ only where a declaration is withheld on account of the host's structure variable at two import sites in a row.
     A later site replaces the note's first premise and keeps the others, so there are two shapes.
   - (a) First withheld at a nested concept instance: `bm.units`, then the view `bq.v` of a host without a field of its own (run, `Syn_F2_Shape`).
     The copy still has `concept (bm.units (bq.v ?𝒮))`. Each site: a fact `bq M` triggers the rule; of the like at `bm` the owner said 「不触发是对的」.
     The first only: nothing at `bq M`; a fact on `bm.units (bq.v M)` triggers the first site's rule.
   - (b) First withheld at a view: `dh.v`, then a view `w: "dh"` of a further host `dw` without a field of its own (run, `Fab3_Shapes`).
     The copy no longer has `dh ?𝒮`. Each site: `dw M` triggers the rule. The first only: the block of `dw` has no rule until a fact `dh (dw.w M)` is handed over
     (run: the goal is left at `dw M`, also after `use_concept "dw M"`, and proved after `use_concept H: "dh (dw.w M)"`).
   - A third shape: first a view, then a nested concept instance of the host's concept (`dm.y`; run). Under "each site" one fact `dh (dm.y M)` triggers both rules.
     The shapes compose: the note made at `dm.y` is withheld a third time at `dw.w`.
   - None of the shapes is in the package's tests or the ported library.
   - Why the first only: shape (a) under "each site" is what the owner refused at `bm`, and an unwanted default rule is taken back by nothing,
     while a rule left out is brought by one stated fact. It costs at most one more judgement, for a declaration that is withheld at a later site in a row.
   - Cost: in shape (b) the block of `dw` has no rule until `dh (dw.w M)` is handed over; in the third shape opening the instance context of `dm.y` gives the rule
     only if concept hands on `dh (dm.y 𝒮)`.
   - Since the instance goes through the selector Simpset (item 11), the rule of `group.subgroup` serves a subgroup of `int.group` and of `ring.add R` alike.
5. Where the copy has no trigger premise (items 1 and 11), the declaration is only withheld.
   Whether the place gives a premise q makes no difference.
   Not registered either: a copy under 3.2 step 2; in a proof (`use_concept`, `of_concept`).
   In a proof the rule is a default rule again only as an instance of a template rule that an import site registered, at a fact applied to the templates (item 8):
   after `use_concept K: "group (subgroup G H)"` the fact `K` gives the instance of the copy registered at `group.subgroup`.
   The copy of a concept's own rule that a pattern without a variable with a prefix withholds at a global instance without parameters
   has no such site and is only withheld (cost 6.16).
6. **Verdict and interface.** In `decide` the branch of the two tests gets a verdict of its own.
   By its place it is given only to a copy that the handler needs, the tool's own tests included; which of them are registered is item 12.
   The registration is a step of the call, through the ML interface of B3's package. Part 1 adds neither that verdict nor a hook.
   For the trigger premise (item 1) the first condition of `shows_structure` is a function that takes the variables to leave out
   and the terms that give values; the trigger premise hands it only what a match binds. Part 1 is untouched by it.
   The interface is B3's (`TEMPLATE_RULE_PLAN.md` section 8: `add_rule`, `del_rule`). Zone E passes the binding (item 10), the number of the trigger premise
   in the theorem as given, no chain, and the list. It relies on this: another list is a further rule; an equal key replaces the binding only,
   and an empty binding leaves a binding given before as it is (zone E never takes a name away without `del_rule`);
   `del_rule` takes the same record as `add_rule` and removes the one rule with that key (proposition, trigger premise, chain, list; the binding is not compared);
   two lists are the same where, attribute by attribute, the checked name, the contents of the argument tokens and the values that can be compared are equal;
   attributes made by `Attrib.internal` compare equal, so several ML attributes for one theorem and trigger premise go into one list;
   `add_rule` completes at theory level only, so a copy registered at an import site, which is on a theory,
   reaches the facts recorded in the theory (zone E registers none in a block or a proof, item 5).
   (B3's plan section 8 as of 2026-12-26, after its re-review; these points wait there for the owner.)
   Zone E's own way: the site holds each withheld declaration under the key of design E 7.3, with its trigger premise and the deletions that item 7 keeps with it,
   and the lists that it has registered.
   What is registered for a proposition and trigger premise is always all the declarations that the site holds as withheld for them, whichever note gave them, as one list,
   each followed by the deletions kept with it (item 7).
   A call that touches this registers the copy once, after its notes: for each trigger premise, `del_rule` of the rule with each list
   that the site had registered and that no longer stands, then `add_rule` with the list that stands, where a declaration is left.
   `add_rule` is called also where the list is the same as before: the rule may have got its first name (item 10),
   or the user may have deleted it with `[template del]`; a declaration that is made again then registers it again, as it declares a declared copy again.
   All registrations of a call on a theory are made inside `Template_Rules.together`, so a recorded fact is handed over once for all of them.
   So a user's own `[template […]]` on the same copy with another list is left alone; one with a list equal to zone E's is one rule with it and goes with its deletion.
   A changed list is a new rule, and the completion hands the recorded facts over again for it (each instance is made again, also after a deletion).
7. **Deletion.** The user deletes a declaration of the rule of the concept, `declare (in semigroup) closed [simp del]`, and import brings the deletion to every copy.
   Wanted: a later fact no longer gives the `simp` rule, and `intro` stays.
   - Each handler names its tools: `simp` has simp; `intro`, `elim`, `dest` and `rule` have the classical rules; `iff` has both;
     `trans`, `sym`, `cong` and `concept_intro` have one each; a handler of another package has its own.
   - A deletion ends a withheld declaration of its key where it, with the deletions already kept with that declaration, has all tools of the declaration.
     Where it has some of them, it is kept with the declaration and follows it in the list. Where it has none, nothing changes.
     So `[simp, intro]` with `simp del` leaves `[intro]`; `[iff]` with `simp del` gives `[iff, simp del]`, and with `rule del` after that no rule.
     Only `iff` has more than one tool, so only `iff` meets the middle case.
   - A declaration made again stands afresh, without deletions; another declaration leaves the deletions where they are.
   - The changed list is registered (item 6). Instances already made stay, except that `simp del` behind `iff` takes the simp rule of those at recorded facts back,
     as the new list is applied to them too (read, not run).
   - Decided by a Fable agent and the judge of the code review; left to E2 by the owner (Status).
   - Not taken: every deletion appended to the list, which needs no tools but would delete, at each instance, the user's own rule of the same proposition;
     comparing the names of the attributes alone; ending a declaration at any deletion that shares a tool; a half of `iff` as an attribute of its own.
   - Cost: `iff del` also ends an `intro`, `elim` or `dest` that the user declared apart on the same theorem;
     where `simp del` or `rule del` stands behind `iff`, it takes back at each instance the user's own rule of the same proposition, as at `interpret`.
8. **What it restores, and what stays lost.** A withheld declaration works again where a fact without premises on the substructure has been applied to the templates.
   **Measured 2026-12-27**, with the parts not written yet emulated (`concept_B5_templates_2026-12-27/REPORT.md`; the flag settings by E2, `W/README.md`):
   - with `auto_concept_extraction` on, alone or with the two flags of the templates, the ported library has no failing step, the nine steps with their text unchanged;
     `iso.thy` 64 reverses an equation that is now a simp rule by itself and is written with `simp flip:`;
   - with every flag off the seven steps named below fail;
   - 192 timed goals, with B5's change: 2.03 s without withholding, 1.00 s with it and the templates; no outcome differs; the library's 24 files 8.99 and 7.22 s;
   - gained: at an assumed homomorphism `f (x * y) = f x * f y`, `f (inv x) = inv (f x)` and `f x ∈ carrier` are proved.

   **Measured 2026-12-29 on the implementation**, the library to `module_hom.thy` with its text unchanged; zone B's step (item 11) does not exist yet.
   Failing steps:

   | flags on | without the registration | with it |
   |---|---|---|
   | none | 9 | 9 |
   | `auto_concept_extraction` | 9 | 9 |
   | `auto_apply_templates`, with or without the other two | 9 | 3 |

   - The 3 are `equality.thy` 38, 40, 42. They pass with one declaration in the library, `normal N ⟹ subgroup N` as `[template_chain!]`; without the registration it cures nothing.
   - `ring_sub.thy` 19 and `module.thy` 64, in an obligation, are restored by `auto_apply_templates`.
   - So until zone B's step exists, what is said below of `auto_concept_extraction` alone and of the obligations with every flag off is the design, not the state.
   - The library's own declarations can cure most steps without the registration: that chain rule with the closure conditions of `group.subgroup`
     as `[template [simp]]` leaves `ring_sub.thy` 19; concept migration reports that its full set cures this one too (not run together).
     The registration spares writing them for each rule and substructure (item 3).
   - The rewritten library of concept migration (24 files, 2026-12-30, all flags on, all proofs run) has no failing step,
     with its own closure declarations of `group.subgroup` and `monoid.submonoid` as template rules and without them: 181.6 s each, run side by side.
     It keeps its `[template_chain!]` declarations of the conditions.

   What stays lost, of what the declared copies prove today:
   - a premise of the goal that only simp or another proof method assumes (the owner to B3, 2026-12-26 03:34:34, 「接受 1. simp 和证明方法内部」);
     stated with `assumes` it is a fact and is applied. In `Strict_World` 7 of the 14 goals are written so, the other 7 are restored; none of the library's nine steps is.
     The owner on E2's question whether to stop withholding for this, 2026-12-27: 「我并没有被说服，未来的 TAT 是一定会写成
     `lemma assumes N: "subgroup N" and "x ∈ N" "y ∈ N" shows "x * y ∈ N"` 的」, 「应该少用 "==>"」. So withholding stays.
     He then asked for a stricter withholding, for the cost of applying templates (2026-12-27 13:47:31). Three Fable agents and the measurements of item 9
     found no reason to change what is withheld or what is registered; accepted by him for the time being, 2026-12-28 02:37:53, 「暂时同意，之后可能会改变」;
   - with both flags off (the default), a fact that a lemma assumes or that `using` gives: nothing applies the templates to it.
     Seven of the nine steps are of this kind. The other two are in the obligation of a `concept_instance`, whose conditions concept takes in whatever the flag
     (design C 8.1), so concept's own application (item 11) restores them.
     With `auto_concept_extraction` on all seven are restored: `normal M` puts its condition `subgroup M` into the intro table, and that entry is applied to the templates.
     With `auto_apply_templates` alone only the stated fact is applied: this serves the four steps on `subgroup`, not `equality.thy` 38, 40, 42.
     The method `use N in …` passes no hook; this matters only for a fact that is not in the context already.
     The owner's choice, as B3 reports his words to it (2026-12-24 16:10:52): 「建议在移植的库里开启 auto_apply_templates / 需要的话开 auto_concept_extraction 也行 /
     等移植结束后在 TAT base 中全部关闭」. So the ported library's theories turn on `auto_concept_extraction` (the case 「需要的话」) beside `auto_apply_templates`,
     and the nine steps are proved with their text unchanged.
     Changed by the owner, 2026-12-27, on the measurement above: 「赞同 TAT base 里保留 auto_concept_extraction 打开」.
     So after the port only `auto_apply_templates` is turned off in the TAT base;
   - a substructure that the search finds only through a fact with premises (`kernel G K f`; `0 < n ⟹ group (Zmod n)`; `⋀H. H ∈ A ⟹ subgroup H G`);
     run for the last: closure is proved once `have "subgroup N"` states the fact for the one at hand.
     How often existing proofs need it (counted by reading, `W/fable_withhold/count_REPORT.md`): 7 of 118 uses of closure in six files of HOL-Algebra,
     2 of 27 in six AFP files; 7 of these 9 are a member of a family of subgroups, none is a kernel.
     For the membership rule of a substructure it is the same one level further in (item 1);
   - the unit-group kind at a general host: the fact `bg (bm.units M)` must enter the context's table (6.2).
   The substructure's own instance context is restored: the axiom that opening a block or an instance context hands over is applied to the templates
   (the owner to B3, 2026-12-24 14:39:46; B3's plan section 5), so the withheld copies are instances on the fixed `H` there, as in `locale subgroup`.
   A concept fact of a theory (`lemma K_sub [concept_intro]: "subgroup G K"`) is restored as well, whichever of the lemma and the rule is declared first (item 11).
   There is also the flag `auto_apply_templates_at_context` (default off) for the assumptions at the opening of a context or of a concept or
   instance context, under the limit `forward_app_limit_at_context`. With that flag off, concept's opening of a block or an instance context hands its axiom over as before,
   under the ordinary limit `forward_app_limit` (100); the flag only raises the limit at the opening and hands over the assumptions that are no concept facts
   and those of an unnamed `context … assumes … begin` (the owner to B3's recommendation, 2026-12-26 11:08:55, 「赞同，按你建议来」, as B3 reports it).
   So in `context group.subgroup` the withheld closure rules are instances with every flag off.
   Design C 11.1 ("nothing is made at opening") is reworded by zone C, and the cost per opening is measured (design B 21); zone E adds nothing beyond the registration of item 1.
9. **Cost.** Withheld copies per site in the migration library under the check: `group.subgroup` 4, `monoid.submonoid` 3, `ring.subring` 7, `module.submodule` 5.
   Measured 2026-12-27 with the parts not written yet emulated (`W/fable_withhold/growth_REPORT.md`, `DATA.md` there):
   - about 0.2 ms an instance, linear; over the whole library 518 instances, 0.13 s of 7.2 s.
   - With what simp then does with the instances, 2026-12-30, the new library `library_1230` (24 files; cslh19, CPU, one thread, side by side)
     takes 39.6 s, and 39.4 s with no registration at all; no step fails in either.
     It took 58.6 s while a premise of the rule's own counted for the trigger premise (item 1):
     15 of the 49 rules, the copies of `subgroup_mem` and `submonoid_mem`, then made simp search at each goal `_ ∈ N`.
   - On the implementation (2026-12-29, CPU, median of three commands): one command with 100 rules that one site withholds takes 0.77 s, without the registration 0.85 s;
     where the theory has recorded five facts on the substructure 1.91 s and 0.65 s, as it makes 500 instances.
     With four facts 50, 100, 200 and 400 rules take 0.9, 1.7, 3.4 and 5.6 s: linear.
     The library to `module_hom.thy` (median of three, load 12 to 17): 21.2 and 20.8 s with every flag off, 24.5 and 21.9 s with the three on;
     the runs of one setting differ by 3 to 7 s.
   - One fact noted, everything included, ms:

     | fact | declared (B5's change) | withheld, with templates |
     |---|---|---|
     | `subgroup N` | 1.6 | 0.9 |
     | `subring S` | 2.9 | 2.6 |
     | `submodule U` | 2.5 | 2.1 |

   - With 10, 30 and 60 further closure lemmas `[simp, intro]` on primitive operations in `group` and as many in `ring`,
     auto on a failing goal `x * y ∈ A` in a group takes, ms (the first figure without further lemmas):
     declared 44, 121, 278, 508; withheld 5.6, 6.1, 6.8, 6.8. The growth comes from `[intro]`; simp does not grow in either.
     `subring S` noted, withheld: 2.6, 8.6, 21.8, 41.4.
   - The number of rules at one fact follows the primitive operations of the structure, not the lemmas of the library.
     Run (`W/README.md`, 2026-12-28): `x * y * z ∈ carrier` gives one rule at each of three sites;
     the closure lemma of a defined operation (`pow x n`, `commutator x y`) gives none, as its copy names the substructure (`pow (subgroup S H) x n ∈ H`).
     In HOL-Algebra's 2669 lemmas 31 closure lemmas are marked simp or intro in their statement; of those on groups and rings
     only `inv_closed` is on a primitive operation, beside the closure assumptions of the locales.
     A fact meets the rules of its own site and of the sites of the conditions that it hands on; further kinds of substructure cost it nothing (measured).
   For comparison, stock `interpret` at a subgroup fact on design E's corpus: 6.2 ms (`CONCEPT_E_IMPORT_PLAN.md`, 2026-12-07; another machine).
10. **Exposure of the instances to Sledgehammer's premise selection.** The mechanism is B3's and waits there for the owner;
    the binding that zone E passes is approved (below).
    The owner's aim (to B3, 2026-12-24 16:17:28): 「最终目的肯定是要实例化后的产物能被 premise selection 发现」.
    - A registration carries a binding (B3's plan section 8), the rule's name below the fact's name: an instance at `K` is bound as `K` followed by it.
      An empty binding means no name: the instances of that rule are bound under no name, and the registered theorem keeps its name hint,
      which the package reads only to name the rule in its messages.
      The attribute `template` reads the hint itself and passes the binding. An instance without a name carries no name hint,
      so the simp trace shows it without a source.
    - **Which binding zone E passes. Approved by the owner, 2026-12-26 16:31:09 (「按 Fable 的决策来」; `W/fable_part2_report.md`):**
      the name by which design E 7.4 binds the copy below the prefix of a place, which is what `use_concept K:` binds it by below `K` —
      the `E` segment and the segments of the view or nested concept instance that the note came through, mandatory where the registering site has them mandatory.
      It is taken from the note's fact, as a registered copy need not have a name at the site.
      Of several names that notes give one copy the rule keeps the first, so `lemmas my_rules [intro] = closed` does not rename `K.closed`;
      a rule without a name takes the first that a later note gives.
      The i-th copy of a fact of several theorems gets `_i` at its last segment, B3's form for the i-th theorem of a rule;
      B3 forms a binding passed by a caller as `Proof_Context.note_thms` names import's copies and leaves `_i` as given (noted by B3 for its implementation).
      A copy that design E 3.2 gives no name (a header note, a fact without a name, a hidden fact) is registered with the empty binding.
    - An instance whose proposition another rule has already bound under the same fact is made again, counted, and its list applied
      ("not made a second time" is per rule; B3). Under its full name nothing is bound where that name already holds this very theorem;
      where the name holds another theorem under the same fact, the instance takes the next name of the sequence (`K.closed'`).
      So a subring fact with its conditions `subgroup` and `submonoid` handed on makes 14 instances for 7 propositions,
      and each further nested instance above it makes the 7 once more (measured). B3 makes no test across rules
      (`concept_B3_activation_2026-12-24/equal_propositions_fable.md`), and zone E accepts the cost for now:
      over the rewritten library (2026-12-30) import's rules make 1397 of the 5415 instances, 351 of them a second time and none a third,
      about 0.07 s of 130 s to make; most at `normal N` and `ideal I`, which are declared `= "subgroup …"` (transparent) and have that subgroup as a condition.
      The largest application has 49 instances, below the limit of 100 (`W/fable_withhold/register_once.md`; sections 10 and 11).
    - So instance and copy have one full name and one proposition, whichever binds second, and no order between `use_concept K:` and the handing over of `K` is needed
      (run, `Fab3_Shapes`: the copy is `dh.v.dz` at the view and `H.v.dz` after `use_concept H: "dh (dw.w M)"`).
      At a subring fact `K` the instances are `K.closed`, `K.add.closed`, `K.one_closed`, `K.add.one_closed`, `K.add.inv_closed`.
      Not taken: the empty binding (product and sum closure would both be `K.semigroup.closed`, the second `K.closed'`); no name at all.
      Cost: for a fact of several theorems `K.foo_i` (instance) and `K.foo(i)` (copy after `use_concept K:`) are two names of one proposition.
    - The names lost at the host's sites (6.7) are not restored as names: where the substructure's fact was applied, the instance is in the pool;
      where none was applied nothing replaces them, and MaSh does not learn unnamed local facts.
11. **The owner's decisions on template rules that bear on this part** (2026-12-25, as B3 reports them unless said otherwise; `TEMPLATE_RULE_PLAN.md` 4.1):
    - A rule is instantiated at a fact with premises only where the trigger premise's own assumptions close all of them (06:29:47);
      so a withheld copy gives no instance at a fact with premises. `apply_templates` is an error there, `apply_templates?` silent.
    - Post-processing hooks replace the list of solvers (09:18:33): a registered function `Proof.context -> thm -> morphism` on each finished instance,
      before the rule's attribute list. Concept registers one hook. It removes each concept premise without a schematic term variable
      that concept's search proves in the context of the application. Any other concept premise stays on the instance as a condition:
      `c7a M` where it is not known there, `concept (subgroup G ?H)` at a fact `ghom G K f`, where a match binds `?H`.
      Such an instance may be declared: item 1 chooses the trigger premise so that a match gives every variable still left in the instance's concept premises.
    - **Decided by the owner with E2, 2026-12-25 10:28:15** (「要。」): the lemma that a template application gives goes through the selector Simpset
      before the attributes are applied. So concept's hook, after removing the concept premises,
      does what `make_copy` does after resolving the first premise (the rewriting by `selector_simplify`, `True` pruned; design E 6.4 step 3), with the same function.
      Run (`Hook_Probe`): at a global instance with transparent fields the instance is `bm.mult kmon ?x ?y ∈ J` as the instantiation leaves it and `km ?x ?y ∈ J` after the rewriting;
      the goal `km a b ∈ J` is left with the first and proved with the second. At a variable structure and at a host with a field of its own the goal is proved with either.
    - Tags (09:41:02, 「这两件事是一定要修的」): an instance takes the rule's `Rule_Cases` tags, the package corrects `consumes` at each instantiation;
      concept's hook corrects the tags where it removes a premise (`make_copy` has that code); the export of a block rule without a `consumes` tag is concept A's.
    - Names of instances carry the rule's qualifier (`hf.group.hom_mult`, 09:26:39); see item 10.
    - Nothing is designed for instances that nobody made; no fact trigger (06:41:47). E-1 stands (08:56:50).
    - Concept applies the templates to each concept fact that enters the intro table of a context (2026-12-24 13:31:15; B3's plan section 5):
      in proofs, in unnamed contexts, and at the opening of a block or an instance context.
      Not inside simp and proof methods (2026-12-26 03:34:34).
      Every entry that concept puts into a theory's table (a `[concept_intro]` lemma, the fact of a global instance, what concept's forward extraction derives)
      is handed over too, without a command and whatever the flags. Each gets its own first layer and what `template_chain!` brings in;
      the completion at theory level goes as deep (the owner to B3, 2026-12-26 12:44:06; B3's plan sections 5 and 6).
    - One trigger premise per rule (15:06:23). So for a withheld copy that has no trigger premise (item 1),
      no template rule is registered; its declaration is only withheld, as in item 5
      (`registries_fable.md` section 3; 0 of 168 withheld judgements on the library, 4 sites of the probe `Syn_Final_Points`).
    - Two template rules of one lineage are two rules: each makes its instance and applies its list (`registries_fable.md` section 4c).
    - 2026-12-26 03:35:45: the templates are a feature of their own on which the concept feature depends (repository `xqyww123/isabelle-template-rules`).
    - 2026-12-26, on the limit `forward_app_limit`: the first layer from a fact handed over is always carried out, also beyond the limit
      (06:25:43, 「从 root 开始的第一层前向作用是始终进行的，即便 BFS limit 已经超过」; 06:32:15); the completion at theory level is taken (06:19:06);
      a chain rule can hand on at distance 0, written `template_chain!` since 09:02:38, so that what it gives counts as the first layer of the fact
      (06:29:30, 06:38:54), with its guard (06:43:10).
      A rule declared after a fact was handed over is always applied at that fact, whatever its width (07:44:42, 「赞同第一层永远完整」, as B3 reports it);
      his ruling of 2026-12-25 15:06:23 holds below the fact.
      Outside a proof: the command `template_instantiation` makes the first layer and what `template_chain!` brings in, `(saturated N)` goes to the end (status).
    - 2026-12-26 07:58:10 and 08:25:53, his requirements: `template` may be executed several times at any level, the BFS of an application not;
      a template application in a concept context has the effect of one made directly on the theory, in a locale context that of `interpretation` or `sublocale`.
    - His words (06:38:54): "template application", and "instantiation" for one rule made into an instance at one argument.
12. **Which withheld declarations are registered. Approved by the owner, 2026-12-26 16:11:47 (「按 Fable 的决策来」; `W/fable_part2_recheck.md`):**
    a declaration that a pattern withholds is registered; one that only the direction check withholds is registered where it also shows its structure,
    or where no rule from before does what the copy does.
    The last case since 2026-12-31: decided by a Fable agent, left by the owner to E2 (「好，交给你自决了」). It ends what he had approved for `?H ≠ {}`.
    Computed at the site from what `decide` has: the pattern test fired, or `shown`, or the handler's `needed` asks for the copy
    also with the original rule as the general form, and with each rule that the note's own site compared its rule with (3.2 step 2).
    - Why for a pattern: by his design a pattern is a declared statement that rules of this shape become `[template [attribute]]`;
      a user's pattern that does nothing on a copy it matches would be wrong, and the instance asks for no value that neither its trigger premise
      nor a match gives (item 1).
      So a law that mentions only a parameter (`?f ?x ∈ carrier ?K`) comes at the fact, as `interpret` gives it.
    - Why where no rule from before does what the copy does: the instance at the fact is then the only form in which the author's declaration works there.
      `carrier ≠ {}` of a monoid, declared `[simp]`, has at `subgroup` the copy `concept (subgroup ?S ?H) ⟹ ?H ≠ {}`.
      The carrier is transparent, so the goal has the bare `H`, and `carrier ?S = {}` does not meet it.
      An author who writes `[simp]` cannot foresee that this law stays out while `1 ∈ H` comes.
    - Why not for the rest of what the check withholds: such a copy repeats, at a parameter structure, a rule that meets the same goals;
      its instance would be tried beside that rule at every fact.
      Examples: `extension ?S ?F ⟹ ?x ∈ ?F ⟹ 1 * ?x = ?x` beside `monoid.l_one`,
      and `fhi ?R ?K ?f ⟹ 𝟭⇘add ?K⇙ ∈ carrier ?K` beside the rule that the view `rr.add` declares (92 of 96 rules at one fact in `Fab3_Hom`).
      The second shows why the original rule alone is not enough: it does not match `𝟭⇘add ?K⇙ ∈ carrier ?K`, the rule of the earlier site does.
    - Measured 2026-12-31 on concept da10632 (`concept_E_import/register_20261231`), registered template rules:

      | | before | now | every withheld declaration | the original rule alone asked |
      |---|---|---|---|---|
      | library_next to `maps`, with goals after Lagrange | 56 | 59 | 59 | 59 |
      | … commands that fail | 26 | 21 | 21 | 21 |
      | … instances made | 2,681 | 2,870 | 2,870 | 2,870 |
      | library_1230 | 121 | 121 | 144 | 121 |
      | `Fab3_Hom` | 13 | 13 | 105 | 101 |

      The three more are `?H ≠ {}` at `submonoid`, `subgroup` and `normal`. No difference in time is seen.
    - Limit: the rules asked reach one site back on the note's way. A copy that repeats only a rule from further back gets a template rule that is not needed;
      none in these runs.
    - On the library to come: 19 rules at the four substructure sites (`group.subgroup` 4, `monoid.submonoid` 3, `ring.subring` 7, `module.submodule` 5),
      at most 7 at one fact, all declared today. Counted in lemmas they are 14 (3, 2, 5, 4; at most 5 at one fact):
      the other 5 are the form `P ≡ True` of a membership of the unit or zero, which the trace lists beside `P`.
    - Not taken (put to the owner as the other option): everything that only the check withholds is registered, his sentence to the letter
      for both tests; its price is the repeating copies, at an instance whose parameters are whole structures and at `ring.extension` (the table).
13. **Merges.** Nothing is registered for them. The list is in B3's key (item 6), so the merged theory has the rules of all parents,
    and the completion gives each recorded fact the list it lacks, in either order of the imports.
    Cost: where the lists differ, a copy has two rules and its instances are made twice, until the site next registers it afresh:
    the site's record of the lists it has registered is merged by union, so that registration deletes both (item 6).
    What the site holds as withheld is merged too, the deletions of both parents with each declaration, so the next list has the declarations of both.
    Also in B3's store: the same text naming a dynamic fact that differs in the two parents is two rules after the merge.

## 10. Considered and not taken

- **The plain comparison only** (a rule of the copy matches a rule of the general form as it is): misses every rule of an ancestor (2.5).
- **The check inside `needed_by_part`, by the handler's `part`** (an earlier variant of the check): two places to ask it, `cong` apart, and the relation of a rule left out of the comparison.
- **A separate rule for copies without variables in their concept premises:** the clause on the match (2.3) covers them, and the place's own structure with them.
- **The rule of 2026-12-17 14:44:53** (every variable of the concept premises inside a structure term of what a match binds): the same times,
  but it also withholds the relation rules of quotient-like instances and the names; 14 failing steps against 9.
- **The premise q behind the rule's own premises** (E-1, Fable 2026-12-24): moves the cost between goals; stays rejected.
- **Substructure carriers not transparent**: the same times, 18 failing steps, and the user's goals keep `carrier (subgroup G H)`.
- **Asking whether the rule's concept holds on the structure tried** (as `on_other_structure` does): a search at import for a case not seen.
- **The pattern test alone:** the smallest design, no rule on what goes to the host at all. It leaves 10 of the check's 24 lines of `tests/Import` declared
  and the unit-group and `dh.v` copies at their own sites. The unit-group copy there the owner refused
  (「那你是要把 … 加入进 simp，然后每个 `(mult ?S x y = mult ?S x z)` 地方都要查一下是不是 bm.units 吗？」);
  for the `dh.v` copy the ground is his reasoning of 2026-12-25 01:57:18 on the same shape (6.9).
  A second declared pattern takes 2 of the 10 back and nothing else: a pattern is a remedy shape by shape.
- **The direction check alone, with rules for a chain of import sites** (`chain_k`, `chain_s`, `site_m`): the blind forms of section 1 stay.
- **The check for the host's variable only, parameters wholly to patterns** (`syn_f4_x`): 10 copies of `tests/Import` declared again.
- **Asking the check only where the pattern test is silent** (`syn_final`, `syn_final2`): it saves under 15 ms on the library and leaves variables unseen
  that decide the host question and the trigger premise.
- **An exemption for a variable that is a whole structure term** (`direction_i`), and **declaring the unit-group copies at their own site** (`nest_n`): 6.2, 6.9.
- **Everything goes to the host and is judged anew** (`direction_c`, `team_j_uni`; the owner's proposal of 2026-12-25 04:07:51 taken for every withheld declaration);
  **from a view always** (the Opus judge's rule): 4.2.
- **`generals` and step 2 asking for the original rule alone** (the candidate up to its third round; the former cost item 15):
  a later site takes a rule for declared that its own site withheld, so the copy is neither declared nor named there (`dhi`, `xmon`, `brg`, `bw.r`).
- **`generals` alone following the note's way back** (`impl_g`): no goal lost at `kfg` against today, but a global `kf` then has the copy
  of `br.core` beside its own exactly where its fields are transparent, and not where `times` is kept (run, `kfn`);
  `needed` and step 2 would read different rules.
- **The verdict, or `template [a]`, carried in the note** (`site_m`): later sites make and name the copy and judge nothing. It keeps the names of 6.7.
  Its price: a verdict carried on every note, copies and names made at every later site (604 calls of `import_notes` on `tests/Instance` against 498),
  and with a registration at each of them several rules of one lineage are instantiated at one fact. It is the alternative to 4.2.
- **Comparing a copy with the site's other copies:** with copies of any original it withholds rules that overlapped before any import (four worlds, run);
  with copies of the same original it sees nothing where the site has no comparable copy. The pattern test sees `br.times ?S x y ∈ ?H` on the copy itself.
- **The pattern test as a third condition of "shows its structure":** name, travel and template are the consequences of the direction check's bullet, not of that one.
- **A pattern that must fit the whole of what a match binds:** `… ⟹ br.times ?S ?x ?x ∉ ?I` (`intro`) and `(?x ∈ ?I ∧ br.times ?S ?x ?x ∈ ?I) = swP ?x` stay declared at `br.isub`.
  A matcher that does not fix bound variables misses `swQ {x ∈ ?I. swP x} (br.runit ?S)`.
- **An error for a pattern with no variable with a prefix, or with several** (`syn_final2`; review 3): not the owner's design (2.8).
- **Clause (b) for the head only:** the argument's place fits anything as the head's does, and `?f ?x` is the owner's own example; no run depends on it.
- **The first premise, the last premise that import put in front, or two premises as trigger premise:** 9.1; one trigger premise is the owner's (9.11).
- **Places derived from the instance's `where` clause, or from types, instead of from patterns:** no line found that separates `?K ∩ carrier ?G` from `?H`;
  the author has no say; it serves no lemma written by hand.
- **Every copy at a site with parameters as a template rule only:** loses the declared copies that name the substructure and all copies at quotients.
- **Withholding nothing, on the strength of B5's change:** auto grows with every closure rule (9.9);
  192 timed goals 2.0 s against 1.0 s, the library 8.7 s against 6.7 s (`W/fable_withhold/athand_REPORT.md`).
- **The copy declared, its premise on the substructure closed only by what is at hand** (a fact or a premise of the goal, HOL's `ASSUMPTION`; prototype, same report):
  no work at a fact; it proves closure where `subgroup N` is a premise of the goal and for a family `⋀K. K ∈ A ⟹ subgroup K`.
  But auto grows as if nothing were withheld (28, 109, 272, 494 ms in the row of 9.9), 192 goals take 1.1 s and the library 7.6 s,
  `simp del` does not reach the declared rule, and there are no instances for premise selection.
  Not measured: this for `simp` alone, with `intro` withheld.
- **A narrower test for the closure rules:** three Fable agents found no line that separates them from one another (`W/fable_withhold/view_1.md` … `view_3.md`).
- **A site leaves out the copies that its conditions already bring** (`subring S` hands on a subgroup and a submonoid; B3's proposal adds chain rules for the conditions):
  7 instances instead of 14 at `subring S`. Without chain rules a subring fact handed over by hand with `auto_concept_extraction` off would give none of the closure rules;
  with them there is a second way to hand conditions on beside extraction. For the later step see section 11.
- **More patterns shipped by the package:** each further one is a library's own choice.
- **The table of patterns in B3's package:** the test reads the handlers' `rules` and the notion of a concept premise, which are concept's.

## 11. Open

**For the owner:**
1. Reported to him, for him to object; not approved: the former cost item 15 is closed by `generals` and step 2 following the note's way back
   (3.2 step 2, 3.3), decided by two Fable agents on the measurements of section 8.
   Shown to him on 2026-12-27 with the consequence of 6.2 (one cancellation rule in place of two at a global `kf` with transparent fields,
   and one goal there that takes the copy by its name); he did not object.
   The alternative that keeps both rules there: step 2 on the original rule alone (section 10).
   On the ported library the choice changes nothing (section 8).
2. What is withheld and what is registered are accepted for the time being (9.8, 2026-12-28); he may come back to them.
   Each site registers its withheld copies also where a condition of the site brings the same instances (9.10):
   decided again by a Fable agent on 2026-12-30, on the count of the rewritten library.
   Signs to look again, by E2:
   - an application at a fact of a library reaches `forward_app_limit` (100; the largest today has 49) and would not without the instances
     that import's rules make a second time, or import's rules give one proposition three times in one application (today at most twice):
     then the copies that conditions already bring are left out (section 10).
     Their share among all instances is no sign: a tenth of all is under a thousandth of the library's time;
   - a site has more than about ten withheld rules (today `ring.subring` 10, `module.submodule` 7, `group.subgroup`, `group.normal` and `ring.ideal` 6 each);
   - a library takes visibly longer with the registration than without it, side by side, simp's use of the instances included (today 39.6 and 39.4 s, 9.9).
   Both the count and this time are taken again when zone B's step is built.

**For zone E, seen and not decided; no library meets them today:**
- Condition 1 of "shows its structure" lets a premise of the rule's own give a variable its value (design E section 5).
  For simp that is a fact at hand. An `[intro]` copy with such a premise can make `fast` and `blast` run without end;
  whether the clause should hold for the simplifier alone is open.
- A copy that no test withholds and that shows no structure is neither declared nor registered, as `f ` ?H ≠ {}` at an instance whose carrier is an image.
  The library does meet it: on the subset of 2027-01-02, 79 such copies have a trigger premise, 65 of them at `ring.extension`, where simp proves 60
  from the ring's own rules; no step changes if they are registered. A Fable agent decided not to register them
  (`concept_E_import/intro_bare_set_copies_20270102/decision_3b_fable.md`).
- "Needed" (design E section 5) compares a copy with the last rule on the note's way alone.
  So at a global instance a copy can be declared that repeats a rule from further back; 9.12 asks those rules only where a copy is withheld.
  Read from the code, not run. A change here changes which copies are declared.
- Step 4a (design E section 5) judges a declaration marked `?` (`intro?`, `elim?`, `dest?`) as the unmarked one,
  though a `?` declaration reaches only the method `rule`, not blast or Classical's search
  (review of 2027-01-02, `concept_E_import/intro_bare_set_copies_20270102/review/ruling.md`, intro-3-3). Read from the code, not run.

**For other zones:**
- Zones B and E, with B3: the names of 9.10 coincide only if concept hands on `subgroup⇘add⇙ S` under a segment `add`; B3's `hand_on` takes it as `qualifier`.
  For an entry that came through a view the segment is the base name of the view's constant, mandatory; the view of the major parent gives none.
  An entry that came from a condition of the instance has to take the segment of the view that gives the same term; whether zone B's step can is not run.
- Zone B: a fact of a host does not reach a trigger premise about the concept of its view (shape (b) of 9.4);
  concept hands on the concept facts that its forward extraction puts into the table, and whether a view's fact gets there is the extraction's matter.
- B1: one quiet-machine timing of a product equation at a view that keeps the host's writing, with and without the unit-group copy (6.5).
- B3: the registrations of section 9 as they are decided
  (the figures at the homomorphism sites that it was told on 2026-12-26 are of the measured form of the library).
- Zone B: concept's own application of the templates (item 11 of section 9), decided and not built. The cases that wait for it are written as a test,
  `ai-artifacts/concept_E_import/part2_20261229/wait/Withheld_Walk_Test.thy` (scratch), which zone B has.
- Concept migration: whether the library keeps its own closure declarations beside the registration; it proves everything without them (9.8).
