# Plan: the attributes written inside `concept_export` (`[concept_export [A…]]`)

- Zone E's file `contrib/concept/concept_import.ML`; the plan is concept B2's. Written 2026-12-26.
- It replaces section 2.9 of `CONCEPT_IMPORT_ARGUMENT_MORPHISM_PLAN.md` and what rests on 2.9 there (that plan's header on 2.9,
  its sections 3, 5 to 9 and 12 where they speak of 2.9). Step 1 of that plan (arguments go with the copy) is committed and stays.
- Source: the design of a dedicated Fable agent,
  `concept_simplicity_audit_2026-12-22/import_arg_review/concept_export_admitted_design_fable_2026-12-26.md` ("the design"; runs R1, R2 there),
  with its five items settled: item 1 by the owner; items 2, 3, 4 by dedicated Fable agents in his place
  (`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/CE2`, `CE3`, `CE4`, each `REPORT_fable_2026-12-26.md`); item 5 is the record of section 2.9.
- State: nothing of it is implemented. The working tree holds the earlier implementation of 2.9, uncommitted
  (`concept_import.ML`, `tests/Import/Argument_Test.thy`); this plan replaces it. Package base: 2748455 (after zone E's dynamic import;
  `concept_import.ML` is the same in 4f0f9eb).
  The line numbers below are those of 34f8984, as the design has them, unless a place says "at the base"; they are checked again on
  the base before the code is written.
  Reviewed twice (section 10 step 1); the rulings of both are entered; the plan is accepted.
- Words. *The copy*: the lemma at a place as `make_copy` gives it, `pm.foo[of_concept "pm zq"]`. *The theorem at hand*: inside a bracket,
  what the attributes before left of the copy. *The lemma's own command*: the command that states the fact. *A later command*: `declare`,
  unnamed `lemmas`, `unbundle` on a fact that exists. *Beside*: written in the same list as `concept_export`, outside its bracket.
- Example setting: `concept 'a pm = carrier + mult + one`; `zq` an instance (the integers, `+`, `0`); `lemma (in pm) a_eq: "mult x one = pg x"`;
  at `zq` the copy is `?x + 0 = pg ?x`.

## 1. The owner's decisions, in his words

2026-12-25 (UTC):
- 08:59:17, 09:01:51: 「我建议必须 总是一条 note，总是一份副本。改动大一些」.
- 09:42:19: 「语义上 export 中的 attribute 就是在 export 后才施加的」, 「决定：inner attribute 绝对不能在导出前就施加在 global form 的 lemma 上啊！」;
  what the user writes wrongly for a copy: 「那也是用户写错了」.
- 10:24:15: 「标准行为是什么？按标准行为来」, on the inner attributes of a statement at theory level, which reach the hook unread:
  the import does not read them a fourth time; it takes what Isabelle's own application at the store read (rule 10).
- 10:50:22: 「这是标准做法吗？要按标准做法来」.
- 11:41:51 「同意，请讲下一个」, to: at a copy each inner attribute is applied once per context, in the order of writing, on the theorem and the
  context the one before left.
- 11:53:34 「接受，请讲下一个」, to: no name at a level of an open block; the name is the theory's.
- 12:32:49 「接受，请讲下一个」, to a sentence worded by us on inner attributes with a handler; made exact in rule 4.

2026-12-26 (UTC):
- 08:45:56 「concept_export 的第 4 点接受」, to a sentence worded by us on inner deletions; made exact in rule 5.
- 10:43:55: 「接受 标签写在 concept_export 里面时，pm.t22a[of_concept "pm M"] 不带它们」.
- 10:47:11 「接受，请讲下一个」, to: an inner `concept_intro` is registered once per copy, not gathered with the call's batch.
- 10:52:52 「接受，请讲下一个」, to: at a copy the declarations beside come before the inner ones, each group in its order of writing.
- 10:59:58 「接受，请讲下一个」, to: the order among inner attributes counts
  (`[concept_export [cases set: pm.carrier, consumes 1, case_names a b]]` registers the copy without the tags).
- 12:01:41 「接受，不改代码，请讲下一个」, to: the variable names of a named copy may depend on what an attribute reads.
- 12:03:02 「可以」, to: at each instance a lemma has one copy; a later command stays a note of its own and its attributes act on the copy.
- 12:04:04 「接受，请讲下一个」, to: the theorem that a later command's inner attributes return is not kept.
- 12:05:42: 「我认为要放开，在 export 后作用 simplified 是很正常的，而且用户可以自主决定是否承担这些代价」: any attribute may stand inside.
- 12:20:30, 12:22:07, on `pm.a_eq[of_concept "pm zq"]` returning what the inner attributes left:
  「为什么反过来了？」, 「> of_concept 有存货就拿存货 / 这本身没啥问题，但你给我反的，那你这缓存系统是不是有 bug 啊」.
  What `of_concept` and xOF take from a site is a cache of what they make on the spot.
- 13:09:48 「赞同你的建议」, to: a later command's inner attributes start from the copy, not from the theorem under the name `zq.a_eq`.
- 13:01:37: his easier questions go to dedicated Fable agents, one each; rules 4, 5 and 6 were settled so and told to him.

## 2. The rules

In one sentence: at each place a command `… foo [B…, concept_export [A…]]` of `pm` does with `A…` what Isabelle does with them on the copy:
the lemma's own command as `lemmas zq.foo [A…] = pm.foo[of_concept "pm zq"]`, any other command as `declare pm.foo[of_concept "pm zq", A…]`.

1. What a site keeps. Per lemma and structure term, the copy as made, and nothing that an inner attribute returned.
   `site_copy = {copy, held, declarations}` stays as committed (CI 126–129): `copy` is what `of_concept` and xOF take; `held` every reading of
   the copy that the site has held; `declarations` the additions by note, now also the inner ones. The site holds the copy of a note that is
   marked, declares, is on hold, or has inner attributes (CI 1631, one disjunct more). The theorem under the name is in the theory's facts only.
2. The lemma's own command. The declarations beside act on the copy, by today's rules; then the inner attributes, in the order of writing,
   the first on the copy, each on the theorem and context the one before left (`Thm.apply_attribute`). In the theory what the last one leaves
   is bound as `zq.foo`; at a level of an open block it is entered nowhere; in a proof with a name it is `K.foo`.
   Every judgement of the import is on the copy: whether there is one, trivial or empty (CI 1426), the name of an unmarked fact, rule 4.
3. A later command. As rule 2, except that what its inner attributes leave is not bound and not kept. They start from the copy, not from the
   theorem under the name. Every place starts from the same theorem, the copy, which every place has or makes; so old and new
   instances agree where the inner attributes read nothing of the context that changed in between (section 3 item 13).
   Run with Isabelle's own commands (R2 336–337, 370–371): after `lemma (in pm) a_eq [concept_export [symmetric]]`, a later
   `[concept_export [symmetric, simp]]` makes `pg ?x = ?x + 0` a simp rule, and `[concept_export [simp]]` makes `?x + 0 = pg ?x` one.
4. An inner attribute with a handler is judged as the same attribute written beside `concept_export`: once per note and place, on the copy,
   before the list is applied, wherever it stands in the list (design E 3.2: no copy; on hold; at a site the variable test of `concept_intro`).
   Where it is to be declared, the handler declares it on the theorem at hand; what the handler itself tests while declaring
   (Calculation, a `cong`) it tests on that theorem. One without a handler is applied itself.
   An inner attribute on hold at a view or nested instance is left out of the host's note, as one beside is.
   An inner `concept_intro` is registered one at a time; additions waiting in the batch are handed over before an inner list with a deletion.
5. Deletions. A deletion is handed every reading that the site holds of the theorem it is applied to.
   Beside (`declare (in pm) foo [simp del]`): the copy, every reading held (design E 4.6, unchanged; CI 1646–1655).
   Inside, with a handler: the theorem at hand; where it still states the copy (`Thm.eq_thm_prop`), every reading held; after a statement
   change, the theorem at hand alone. Inside, without a handler (`cases del`): the attribute itself on the theorem at hand.
   `concept_intro del`: as today, by the attribute's name under the key. What each removes (✓ removes, – leaves; R a rule attribute):

   | the deletion | `simp` beside | inner, before any statement change | inner after R (`[concept_export [R, simp]]`) |
   |---|---|---|---|
   | `declare (in pm) foo [simp del]` | ✓ lemma and copies | ✓ copies; Isabelle's warning once, for the lemma | –; the same warning |
   | `declare (in pm) foo [concept_export [simp del]]` | ✓ copies only | ✓ | –, no word |
   | `declare (in pm) foo [concept_export [R, simp del]]` | – | – | ✓ at old and new instances |
   | `declare zq.foo [simp del]`, `zq.foo` being R of the copy | – | – | ✓ at `zq` |
   | `simp del: pm.foo[of_concept "pm zq"]` | ✓ at `zq` | ✓ at `zq` | –, Isabelle's warning |

   An R that reads the context (section 3 item 13) gives the last column only where it gives the same theorem in both commands;
   elsewhere the deletion meets another theorem and leaves the rule, saying nothing. That is so where the context it reads changed
   between the two commands, and at every instance for an R that reads what the addition declared: after
   `[concept_export [simplified, simp]]`, the `simplified` of `[concept_export [simplified, simp del]]` runs on a simpset that holds
   the rule just added and takes the copy to `True`, at `zq` and `zn` alike, as Isabelle's `declare t [simplified, simp]` followed by
   `declare t [simplified, simp del]` does.

6. Failure at a copy. The approved line of design E 13.1 ("The above error occurred while importing …") follows every failure of a step at
   a copy (a declaration through its handler, an attribute applied itself, an inner attribute), whatever the ML exception; only an interrupt
   passes untouched. Above it stands what Isabelle's toplevel prints for the exception (`Runtime.exn_message` with the step's context).
   The line and which command fails do not change. A result that cannot be named fails at the naming with Isabelle's text, no line.
7. Reading. `concept_export`'s parser checks the names and applies each inner attribute once to the free dummy theorem; what it reads
   stays in the mark's tokens, which the mark's application closes (in a block, Isabelle's partial evaluation; at theory level, rule 10);
   what an attribute returns for the dummy is not looked at (the refusal of rule attributes has lapsed).
   Arguments read into tokens (facts, typed terms) are read where written and go with the copy. Text that an attribute keeps and reads itself
   (`where x = "t"`, `of "t"`, `of_concept "P"`) is read where the attribute is applied, in that context.
   After a rule attribute the tags and the name hint are what Isabelle's inference leaves (none); the named theorem gets its hint and the tag
   `concept_imported` where it is bound. A result `True` is bound as it is. The lemma at the concept's own variable gets no inner attribute.
   At theory level by rule 10.
8. Views and nested instances. The note for the host carries the hosted form of the copy as made, the declarations beside that are kept as
   today, the inner list carried in that form without the attributes on hold at that place (rule 4), `marked`, the name below the host,
   and whether its command states the fact. At every place, however many steps the lemma came by: first the copy, then the inner attributes.
9. The record. One note per theorem per command. Two fields more on a note: the inner attributes (`Token.src list`), and whether the
   note's command states the fact (`not (Binding.is_empty b)`); only the lemma's own inner attributes give the named theorem.
   `lemmas (in pm) bar [concept_export [consumes 1]] = foo` states `bar`: `zq.bar` has the tag, `zq.foo` not; both share the one copy.
10. A statement at theory level (design E 3.7; `lemma foo [concept_export [A…]]: "pm G ⟹ …"`). The theory target hands the hook the
    sources as written (generic_target.ML 429–430); Isabelle's own applications read the inner list into refs that nothing closes.
    The concept patch's `theory_target_notes` makes the global facts' sources assignable around `Attrib.global_notes` and closes them
    afterwards, as `Element.activate_i` does (element.ML 499–510), and hands the closed sources to the hook in one more field beside
    `facts`, only where a hook is registered (the fourth-reading report's way 1, as the owner decided it; the stock path is untouched).
    `facts` keeps the sources as written. `theory_noted`, the hook's only subscriber, takes the source of `concept_export` from the
    new field and every other source from `facts`. The import reads no inner attribute itself, and rule 7 holds at theory level as
    in a block. The other sources of such a statement arrive as today, unread (design E 4.6, section 15 item 48).
    The owner decided this way on 2026-12-25 at 10:24:15 (section 1); the patch change and the rebuild of the tree's heaps wait for his order.
    Gate: `import_arg_impl/probe_store_tokens/REPORT.md`, measured on the earlier parser, and run again on the parser of rule 7 (section 9).

## 3. What the user bears (told to the owner; his 12:05:42)

1. A copy has another shape at each place (premises in front, premises pruned): `[concept_export [OF mem]]` is right at one instance and
   "OF: no unifiers" at another.
2. A wrong inner attribute is accepted at the lemma and fails the command that makes the copy (a later `concept_instance`), with rule 6's line.
3. Text arguments are read at each copy: `where x = "0"` can instantiate an instance's parameter; `where x = "pm.one 𝒮"` fails at a level.
4. `zq.foo` is what the attributes left: possibly `True`, without tags, with variables like `?x1`.
5. After a rule attribute: no `consumes`, no case names, no name hint on the rules declared.
6. A declaration made inside after a statement change is removed only by a bracket with the same attributes before the deletion,
   where they give the same theorem there (item 13), or at the instance by the name (rule 5's table).
7. A later bracket does not see what the lemma's own bracket did (tags, a changed statement): after `[concept_export [case_names a b]]`,
   a later `[concept_export [consumes 1, cases set: pm.carrier]]` registers a rule without the names. Tags that are to count go beside.
8. Rule 4's judgement does not see what the list did before the attribute: `[concept_export [rotated, dest]]` on
   `x ∈ carrier ⟹ Q x ⟹ tag x` declares no `dest` at a site that pruned the first premise (remedy `declare zq.t3 [dest]`); on
   `Q x ⟹ x ∈ carrier ⟹ tag x` it declares `dest` on `Q ?x ⟹ tag ?x` there. An inner `consumes` is not seen by it.
   `[concept_export [where N = "zk", concept_intro]]`: the copy leaves `?N` without value, so nothing is registered though `where` filled it.
   The reverse, a list that leaves a variable without value where the copy leaves none, registers an entry that mostly costs search time
   (0.083 to 0.105 ms per unprovable goal under its key; design B, the cost of such an entry).
9. A rule attribute also runs at each level and in `use_concept` without a name, where its theorem is entered nowhere.
10. A result with a free variable cannot be named ("Malformed global fact … Illegal fixed variable").
11. Deletions: a warning where the deletion worked (`lemma (in pm) d_eq [concept_export [simp]]`, then `declare (in pm) d_eq [simp del]`:
    the copies' rules go, and Isabelle warns once for the lemma itself; the quiet writing is `[concept_export [simp del]]`);
    an inner deletion that meets nothing says nothing; after an equation in between (design E 8.5) a deletion standing after a rule
    attribute reaches only the reading computed now (inferred, not run; remedy at the instance by the name, where the declaration
    came from the lemma's own bracket);
    `declare (in pm) foo [concept_export [simp del]]` on a lemma not marked before also marks it.
12. The variable names of a named copy can depend on what an attribute reads (his 12:01:41).
13. An inner attribute is applied in the theory as it is when the place takes the note, after the steps of the same call before it:
    at an instance that exists, at the command; at one declared later, at its declaration; at a merging theory, at its start.
    One that reads the context (`simplified` without rules reads the simpset; text in `where`, `of`, `of_concept "P"` reads the syntax
    and the concept facts then) can give another theorem at an old instance than at one declared after: another `zq.foo`, other
    declarations, and a later deletion after it meets one and not the other.
    It also reads what those steps declared, at every instance: `[concept_export [simplified, simp]]` is not undone by
    `[concept_export [simplified, simp del]]` at old or new instances (rule 5).
    The same kind as design E 4.2's exception for `trans` and `sym`.
    Remedy: `simplified` with its rules written, in both brackets (`clear_simpset` drops the rules, the added one among them, so it
    reads less of the context); or the deletion at the instance by the name, where the declaration came from the lemma's own bracket
    (a later command's inner attributes leave no name, rule 3).
    Inferred from simplifier.ML 1711–1714, raw_simplifier.ML `mk_rrule` (`mk_eq_True`) and `clear_simpset`, `apply_steps` and
    `complete_sites`; not run. It follows from his rulings (no application before the export; any attribute; the site keeps only the
    copy); his 12:03:02 was given on `simp` and `intro`, where it holds. To be told to him.
    Run since (the implementation, test 6): after `[concept_export [simplified, simp]]` then `[concept_export [simplified, simp del]]`
    the rule stays at the old and at the new instance.
14. In the context of an instance the names of a lemma are read under the instance first (design C section 17 item 17, signed;
    design A 7.4). So in `context zq`, for a lemma with an inner list, `foo`, `pm.foo` and `zq.foo` are one theorem, what the list left,
    and `[of_concept _]` returns it unchanged (with the instance's premise filled where the instance has a condition or stands in a
    concept). The copy without the inner attributes is there the rule's name with the theory, `Thy.pm.foo[of_concept _]`; outside the
    context it is `pm.foo[of_concept "pm zq"]`, as he ruled.
    - What the user loses: in `context zq` the name `pm.foo` is no way to the copy. Without an inner list the names are read the same
      way; the two theorems are then the same.
    - In `context zq`, `pm.foo[of_concept "pm zq"]` is an error (`The rule "…" has no concept premise at all`), as for every lemma that
      has a name at the instance, with or without an inner list (design E 10.5; a committed test pins it for `monoid.r_one'`).
    - `simp del: pm.foo[of_concept _]` in `context zq` removes a simp rule declared after the list's last change of the statement
      (`[symmetric, simp]`); one declared before it (`[simp, symmetric]`) gives Isabelle's warning, and the rule's name with the theory
      removes it.
    - Decided in his place by a dedicated Fable agent (`owner_items_2026-12-26/CE5/REPORT_fable_2026-12-26.md`, 2026-12-26; run on
      the implementation): no code; the expectation of test 13 was wrong. Not taken: `of_concept _` going back to the concept's rule
      (an attribute would replace the theorem a name gave; a second path at premised instances; `simp del: foo[of_concept _]` would
      miss the rule that `[symmetric, simp]` declared); no `pm.`-qualified name at sites (a change of Pure's reading of names, against
      the signed item of design C). To be told to him.

## 4. Costs

- Each inner attribute runs once per copy per context: the theory and, in an ordinary command, two levels.
  Per application to a copy with three premises (µs CPU less GC, least of 5 rounds, one thread, load 9.3 to 12.4, one run;
  `import_arg_impl/any_attribute/timing1.log`); the last column is one copy in a command (theory and two levels):

  | | in the theory | at a level or in a proof | one copy in a command |
  |---|---|---|---|
  | baseline: `simp`, a declaration | 72.4 | 29.1 | 131 |
  | baseline: making the copy (`copy_at`) | 592, once | | |
  | `rotated` | 1.9 | 2.1 | 6 |
  | `OF` one fact | 37.9 | 11.7 | 61 |
  | `symmetric` | 77.2 | 41.6 | 160 |
  | `where x = "0"` | 255.5 | 215.6 | 687 |
  | `simplified`, one subterm | 299.1 | 259.5 | 818 |
  | `simplified`, arithmetic proves the statement | 1382 | 1646 | 4674 |
  | `of_concept "pm zk"` inside | 1085 | 998 | 3082 |

- A later command: per instance one copy computation (0.13 to 0.23 ms, cslh19, 2026-12-12; 0.59 ms through `copy_at`) and its inner list
  once per context. A later bracket with rule attributes alone does nothing.
- An inner deletion: per context one comparison of two propositions and one handler call per reading handed (`simp del`: 124 µs).
- Rule 6: one `Exn.result` frame for each step; nothing more on a step that succeeds.
- Rule 4: in the theory an inner `concept_intro` is one registration for each copy, not one for the batch of the call: about 15 to 76 µs
  more for each extra registration, with the same entries (measured, `import_arg_impl/probe_intro_batch/REPORT_2026-12-26.md`; accepted
  by the owner 10:47:11). Nothing more at a level or in a proof. An inner list with a deletion first hands over the waiting batch, as
  every deletion does: one more registration where additions wait.
- The other costs that the code review listed (its ruling J4, items 1 to 14: the parser's runs at the mark's own command, `inner_of`,
  `name_of_copy` for every named copy whose key is held, theorem arguments inside the list, each audit fix, the two note fields,
  rule 10's two passes over the sources of every theory-target note) are stated by reading in
  `import_arg_impl/inner_impl/code_review/ruling.md`.
- Measured on the implementation (M6, `import_arg_impl/inner_impl/m6/REPORT_opus.md`, 2026-12-26/27; console, 8 threads pinned to
  the 8 slower cores, whole commands timed from parsed transitions, a full GC before each sample, 84 samples for each figure,
  medians in ms; the spread between consoles is 10 to 15 %, so an effect above about 2 % would show; GC is not in the figures):
  - What a lemma without a list pays (the package at 958d0f2 against the changed one, the same text; a concept with 100 lemmas
    `[concept_export]` and 100 `[simp, concept_export]`): no measurable difference.

    | command | before, ms | after, ms | difference, ms |
    |---|---|---|---|
    | a new instance (200 copies bound) | 166.1 | 162.1 | −4.0 |
    | one more `[concept_export]` lemma with 1 / 10 / 50 instances | 39.8 / 47.6 / 79.6 | 39.8 / 47.3 / 78.0 | +0.1 / −0.3 / −1.6 |
    | one more `[simp, concept_export]` lemma with 1 / 10 / 50 instances | 40.5 / 49.1 / 86.5 | 40.3 / 48.8 / 86.8 | −0.2 / −0.3 / +0.4 |

    The same in a block of the concept and for a theory-level statement (differences −0.5 to +0.5 ms).
    A first series without pinning showed the changed package 16 to 34 % slower, its control without lemmas included: the consoles
    ran at different speeds; the pinned series with two reference commands that run no concept code shows none.
  - What a list costs (the changed package; the baseline is the same lemma with the bare mark): for each copy about 0.1 ms for
    `[symmetric]` and 1.1 ms for `[simplified]` (one subterm rewritten).

    | command | bare mark, ms | `[symmetric]`, ms | `[simplified]`, ms |
    |---|---|---|---|
    | a new instance with 100 such lemmas | 85.2 | 96.5 | 198.1 |
    | one more such lemma with 1 / 10 / 50 instances | 41.4 / 49.1 / 83.1 | 41.5 / 50.9 / 87.5 | 42.8 / 59.9 / 137.2 |

  - Not measured: theory-level statements with a list and rule 10's passes (not in the package before the tree is rebuilt).
- `name_of_copy` (section 5): one fact lookup and one comparison per reading held, only where a name is found.
- The table at the head of this section is of the attributes applied outside the import; M6's figures above are of whole commands.

## 5. Code (`concept_import.ML` and, for rule 10, the Isabelle patch; lines of 34f8984 unless a place says "at the base")

- `type note`, signature, comment (34–36, 69–78), `trim_note` (174–177), `notes_of` (302–307): the two fields.
- `site_copy` (126–129): the type as it is; the comment says that nothing an inner attribute returns is kept.
- `datatype step` (1298–1299): a third kind, the inner list of a copy: the rule, the copy, `through_body`, per attribute
  (handler, source) / (handler, source, readings held) / source, and whether what it leaves is named.
- `import_notes` (1369–1716): values over `sources @ inner` (1418); a copy where the note has inner attributes (1420); the inner attributes
  judged by `decide` as those of a marked note (1472–1490; body unchanged; an inner `Hold` or `Unshown` gives no item); `on_hold` and
  `additions` count the inner sources by the same actions (1623–1626); the names keep which note's list gives the named theorem,
  and a later note no longer decides it: the base's "the copy of the later note takes the place of the first" no longer holds for
  the named theorem (1529–1546); held where the note has inner attributes (1631); the new step after the note's own steps (1640–1662); the host's note gets
  the inner list carried, without the held ones (`kept`, 1672–1680), and the boolean (1695–1704).
- `importing` (2040–2051): the rule of the new step.
- `apply_steps` (2057–2069): the new step by `fold (uncurry o Thm.apply_attribute)`; a deletion with a handler gets
  `if Thm.eq_thm_prop (th, copy) then held else [th]`; it gives what each naming step left; every exception but an interrupt is caught
  (`Exn.result`) and printed by `Runtime.exn_message (Runtime.exn_context (SOME ctxt) exn)` above the approved line (2063).
- `complete_sites` (2078–2149): the steps before the names (2138–2143); the names for what was left.
- `import_at_own` (2200–2231): notes go in without inner attributes. `complete_recorded` (2235–2244): what the steps left at a level is not used.
- The mark (2320–2327): the parser reads the inner list. `fact_binding`, `own_note`, `theorems_of_facts` (2336–2383), `deletion_notes`
  (2481–2491), `theorem_notes` (2542–2575): the two fields.
- `declared_above` (2888–2911): handled declarations over `sources @ inner`. `import_at` (2978–2982): the names for what was left.
- `name_of_copy` (2720–2726 at the base 2748455). Under rule 2 the name `zq.foo` can hold a theorem other than the copy, and three
  committed readers take a name as naming the copy: the trigger's `candidates` and `copy_at` (`concept_import_trigger.ML` 105, 134–137)
  and `record_use` (`concept_import.ML` 2792). So, inside the `Symtab.get_first` (the next name of the same key is then tried),
  a name counts only where the theorem bound under it (`Global_Theory.get_thm_name` at the name's index) states one of the readings
  in the site's `held` under the key, up to the renaming of schematic variables (as the file compares elsewhere), not plain `aconv`.
  Where the site holds nothing under the key, the name counts as today; by rule 1 every note with inner attributes is held.
  Against `held`, not `copy` alone: a name from before an equation in between keeps counting, as at the base.
  `named`, the trigger and `record_use` stay unchanged; their comments already state the contract. The diff goes to zone E with section 8's.
- `theory_noted` (2587–2610 at the base; rule 10): for each source, the closed one from the new field where it is the mark, the one
  from `facts` otherwise, before `as_stored`; the two fields have the same shape; about 5 lines.
- Optional: the comment of `type declaration` (85–87 at the base): `copy` is the theorem at hand for an inner attribute.
- Unchanged: `make_copy`, `carried_source`, the handlers, `merge_copies`, `stored_copy`, `copy_at`, `of_concept`.
- Size: about 150 to 190 lines touched (inferred), without `name_of_copy` and `theory_noted`. `concept_package.ML`: none.
- The Isabelle patch (rule 10), `generic_target.ML`: the hook's argument type gets one field, in the signature (53–56) and the
  structure (417–420); `theory_target_notes` (421–430) changes by about 6 lines (the sketch of section 4 of
  `import_arg_review/concept_export_fourth_reading_fable_2026-12-25.md`).
  It rebuilds every heap of the tree, so it is built on the owner's order.
- For another zone to know: Minilang calls `import_facts` with no handler of its own (`contrib/Isa-Mini/library/proof.ML` 3616):
  after rule 6 it gets an `ERROR` where it got a `THM`.

## 6. Tests (`tests/Import/Argument_Test.thy`, written again; `zq` exists before each command, `zn` is declared after)

1. `[concept_export [symmetric, simp]]` at an instance, a view, a nested instance, the host's instance, `use_concept K:`: the simp rule
   and `zq.foo` are the symmetric theorem; `pm.foo` unchanged and no simp rule; `pm.foo[of_concept "pm zq"]` is the plain copy with the
   lemma's tags, equal in statement and tags to the one at an assumed `pm M`; the entry has the plain copy, `held` of length 1.
2. `[concept_export [simp, symmetric]]`: the simp rule is the copy, `zq.foo` the symmetric theorem.
3. After `[concept_export [symmetric]]`: a later `[concept_export [symmetric, simp]]` gives a simp rule that states `zq.foo`,
   and at `zn` one that states `zn.foo` (the symmetric theorem); a later `[concept_export [simp]]` one that states the copy; one entry.
4. `[concept_export [case_names a b]]`, later `[concept_export [consumes 1, cases set: pm.carrier]]`: the registered rule has `consumes 1`
   and no names at `zq` and `zn`; `zq.foo` and `zn.foo` the names and no `consumes`; so also at the host's instance of a view declared
   after both commands, and `K.foo` in `use_concept K:` after both; with the tags beside the registered rule has them.
5. A lemma without attributes, later `[concept_export [consumes 1]]`: `zq.foo` and `zn.foo` exist without the tag.
   `lemmas (in pm) bar [concept_export [consumes 1]] = foo`: `zq.bar` has it, one entry.
6. The fifteen cells of rule 5's table, at `zq` and `zn`; Isabelle's warning counted in the second and third columns of its first row.
   The pair after an equation in between (section 3 item 11), built on `tests/Import/Import_Test.thy` 1208–1231.
7. A counting attribute: per copy one application per context, from the copy, for the lemma's own and for a later command; none to the lemma.
   None at the concept's own variable, on a lemma that `import_at_own` takes (the setting of the committed `ghom7` with `arg_term_h`):
   no application there, and `copies_at_own` holds the copy as without the list.
8. Failures: `[concept_export [symmetric]]` on a non-equation, the lemma first: accepted, the instance fails with the `THM` text and the
   line; the instance first: the lemma's command fails with both. `where y = "0"` on a pruned variable: the `ERROR` and the line.
   The text "line 124 of Isar/calculation.ML" is not pinned.
   Beside the mark, failing at a copy only: a stand-in attribute without a handler and a stand-in handler, each raising `THM`
   (as `xl_boom` and `xl_all_boom` raise `ERROR`, `Import_Test.thy` 2389–2430): the `THM` text and the line.
   `[concept_export [where x = "w"]]` with `w` free: the instance's command fails with "Malformed global fact" and
   "Illegal fixed variable", without the line.
9. Rule 4: `[concept_export [THEN conjunct1, dest]]` where the premise is pruned: no `dest`, the copy held, the named theorem what the list
   leaves; where it is kept: `dest` on it. `[concept_export [rotated, dest]]` both ways round (section 3 item 8).
   `[concept_export [consumes 2, elim]]` against `[consumes 2, concept_export [elim]]` at a site that prunes the first premise.
   A view with `carrier = UNIV`: the host's note has the inner list without the held `dest`; the host's instance declares none.
   `[concept_export [R, trans]]` where Calculation covers the theorem at hand and not the copy, and the reverse.
   `[concept_export [where …, concept_intro]]` at a site: by the copy.
   `lemma (in pm) ci [concept_intro, concept_export]`, then `declare (in pm) ci [concept_export [concept_intro del]]`: no entry of the
   copy at `zq`, nor at `zn` where both notes come in one call (the beside case is `Import_Test.thy` 1139–1158, pn9).
10. `[concept_export [simplified]]` on `mult one one = one`: `zq.foo` is `True` and bound; `pm.foo[of_concept "pm zq"]` is `0 + 0 = 0`.
11. `use_concept` without a name: the inner declarations are made, nothing is named. Inside `context pm begin … end`: the simp rule of
    test 1 is known in the block; no local fact `zq.foo`.
12. The host's note: the hosted copy, the inner list, both flags; the host's instance names its own copy with the list applied once.
13. In `context zq`: `foo` and `pm.foo` are `zq.foo`, with and without `[of_concept _]`; the rule by its name with the theory,
    `[of_concept _]`: the copy. In the context of an instance that stands in a concept: `pm.foo[of_concept _]` is what the list left
    without the instance's premise; by the name with the theory, the copy made now. (Section 3 item 14; the check as first written,
    "`pm.foo[of_concept _]` is the copy", was wrong.)
14. A merge: the later command in one theory, an instance in another; in the theory importing both the instance is as `zn`.
15. The outputs of the other test sessions unchanged.
16. `name_of_copy`, at `zq` and `zn`. After `[concept_export [THEN conjunct1]]`, after `[symmetric]`, and after test 10's `[simplified]`:
    `name_of_copy` gives none; `Concept_Import_Trigger.candidates` offers `pm.foo[of_concept "pm zq"]`; `copy_at` gives the copy with
    its attribute, or none where the copy says nothing new; a use is recorded.
    After `[simp]` and after `[consumes 1]`: the name. After `[simp]` the trigger offers nothing for that rule at the instance,
    neither the `of_concept` form nor the name (asked by zone E, on which the dynamic import relies; run at `zq` and `zn`).
    After an equation in between, the name bound by the first note: in the pn7 setting (`tests/Import/Import_Test.thy` 1208–1217,
    which test 6 builds on), after the second `declare (in pointed) car_simp [simp]`, `name_of_copy` gives the name of `pn7.car_simp`.
    That the first note binds it is inferred, not run; if it does not, the same check goes beside test 6's pair with a first note
    whose inner list leaves the statement alone.
    `foo [concept_export]` with `lemmas (in pm) bar [concept_export [symmetric]] = foo`: `zq.foo`.
17. At theory level (rule 10): `lemma foo [concept_export [OF pm.mem, simp]]: "pm G ⟹ …"`. The argument at `zq` is the copy of `pm.mem`,
    and the results are as for `lemma (in pm)`. A term reader that counts its calls, written inside the mark, is called as often as
    the same reader written beside the mark on the same statement in an attribute without a handler, which the import never reads
    (Isabelle's applications, generic_target.ML 383, 423 and 384: 3 for its one theorem; a reading by the import would make it 4).
    The count does not grow at `zn`'s declaration.
    `arg_term_h` written beside the mark: in the note its source holds no value, and its term is read again at each copy, as today.
18. The fixes of section 8. Each fix's diff carries a check built from its probe, put in the test theory where its subject is already
    tested (probes in `concept_audit_zones_2026-12-26/confirm_import/probes/`; the tag probe is
    `concept_simplicity_audit_2026-12-22/import_arg_impl/probe_dummy_kinds/copy_tags.thy`).
    - I1: `concept_instance hp … for H :: "'b set"` declares, and its copies have hk's shape; after `use_concept "r8 (hr8 A0 x0)"`
      the proof's simpset gains no rule (`i1_landing.thy`, `i1_proof.thy`).
      A second case, found by zone E on f5b6714 (`concept_E_import/audit_import_20261226/work/Impl_Map.thy`, 2026-12-26): an instance
      of a concept with two views (`h2: "('a, 'b) bmap" … for G :: "'a bm" and K :: "'b bm"`) whose parameter `K` has the name, at
      another type, of the parameter `K :: 'a set` of an instance in a concept (`bm.cut`) that it reaches by a view: `concept_instance`
      fails with `TYPE … Variable has two distinct types`; its twin with the parameter named `L` passes. It passes with I1's hunks
      alone (zone E's runs on 34f8984 + c93b103, `fixi1.diff` there). The check: `h2` declares.
    - I2: the `?n` and `?m` lines are empty; a second call on `?j` binds nothing (`i2_aconv.thy`).
    - I4: `r_one[of_concept]` gives the control's result in `context zint` with a fact `zint_axiom: "True"`, with
      `zint_axiom: "monoid zn"`, and with `conjI[of_concept]` there; in `context cnd` before and after the shadowing
      (`i4_own_fact.thy`, `i4b_cond.thy`).
    - I5: after `attribute_setup` of `simp` and of `extract_concepts`, the homonym is not applied, the header-rule note carries
      `Pure.simp`, and the new instance gets its copy (`i5_attr_name.thy`); in a theory of its own, because it shadows `simp`.
    - Tags: `zq.r1` of `lemma (in pm) r1 [case_names "" no, concept_export]` reads its cases without an exception;
      `two_cases[xOF mz_if]` puts `yes` and `no` on the two case premises, not on `?A` (the two cases promised to the owner with the fix).
    - The `Thm.assume` places: the `import_facts` case of section 8 (case B2 of zone E's `P_H1.thy`). I7 to I9 are spelling and get no check.

## 7. Design E and the earlier plan

- Design E (the wording is its keeper's; the places the design's section 4 lists and those it missed, lines as on disk
  2026-12-26 12:30 to 12:55 UTC):
  section 0's line on the copy; 3.2 (112–139); 4.2 (339–347, 356), 765; 4.6 (435–439); 6.1 (575–581); 640, 752; 7.3 (772–778);
  section 9 (896–899); 10.1 (943–948); 10.4 (986–988); 10.5 (1003–1006); 13.1 (1114–1119); section 14 item 12.4 closed;
  section 15: section 3 above and the cost table as new items. With CE4: 3.4 (174) and 3.5; 4.4 (385, 399); section 5 (490–493).
  - 4.2 gets a second exception beside `trans` and `sym`: inner attributes that read the context (section 3 item 13); it covers
    an inner list within a call too, which runs after the declarations before it (4.2's line 341 holds for the copy, not for the
    theorem at hand).
  - 3.7 (282): the hook also hands over the sources closed after the store; at theory level the list of `concept_export` is taken
    from them. 4.6 (431) and section 15 item 48 stay true, except for the list of `concept_export`, which holds what the store read.
  - 4.1 (323) and 4.3 (361): an inner declaration's `declare` gets the theorem at hand.
  - 10.3 (965, 968) and 10.5 (1016), qualified as 10.4 is: what `of_concept` returns is the theorem declared beside, or declared inside
    before a statement change.
  - 「有名字的副本」 (3.2, 7.4, section 9 with 932, 10.5): the theorem under the name.
  - 10.5 (1125 to 1126), one line more: with an inner list that changes the statement the two readings of `foo[of_concept _]` differ:
    the name gives what the list left, the rule's name with the theory gives the copy. 10.5 (1136), `simp del: foo[of_concept _]` in
    the instance's context: which declaration it removes under each reading. 932 and section 15 item 34: 「指副本」 is the theorem
    under the name. (Section 3 item 14.)
  - Design C 11.6 (1152 to 1154) and section 17 item 17 (1824): the same one line, for design C's keeper.
  - Its section 7 line on `name_of_copy` ("not committed … Not decided here") is settled by this plan's section 5.
  - Design E writes `declare X[of_concept …] [simp]` with two brackets at five places, which Isabelle refuses; the writing is one bracket.
- `CONCEPT_IMPORT_ARGUMENT_MORPHISM_PLAN.md`: its section 2.9 and the parts named in this plan's header are superseded by this plan;
  the approved text for the refusal of rule attributes (its section 9 item 14) has lapsed.

## 8. Made with it: the fixes of the audits in the same file

Each is its own change, with its diff sent to zone E before the commit (agreed 2026-12-26); base 2748455.
- From concept A's audit, confirmed by runs (`concept_audit_zones_2026-12-26/confirm_import/REPORT_opus_2026-12-26.md`; diffs `I1.diff` … `I9.diff`
  there, on 34f8984): I1 (the copy's key and group land on the frozen term; thaw merges variables of one name), I2 (`aconv` in
  `sites_of_group` and in `read`), I4 (`own_fact` finds the axiom fact by name; the ruling's fix with the binding renamed
  `val {rule = instance_rule, ...}`, and rebased onto the `of_concept` attribute as zone E's landing left it), I5 (`simp` and
  `extract_concepts` resolved by name in the user's context; `check_src`), I7, I8, I9 (spelling). I1's `declared_above` and I2's
  `same_group`, `sites_of_group`, `import_at` lie in the part this plan rewrites. I3 and I6 are not in the batch (I3 is zone E's question).
  The report's "no test differs" was measured in a console harness where 28 checks are blind (section 10 step 2); step 2's run covers them again.
  Zone E's own confirmation (`concept_E_import/audit_import_20261226/REPORT.md`, with `fixall.diff`, `fixh1.diff`, probes in `work/`;
  lines there as 34f8984 / 4f0f9eb) adds:
  - I2: all three places compare up to the names of schematic variables, with `Pattern.equiv` through one `same_group thy`; `read` is
    not one-way (decided by zone E's Fable agent; `concept_E_import/audit_import_20261226/i3/decision_fable.md`, section
    "I2: how `read` compares", with the three edits and the tests to add).
  - I4: confirmed for a fact in a proof (`have zint_axiom: "True"` makes `r[of_concept]` raise `Option`; `have zint_axiom:
    "monoid (shifted 5)"` silently gives the copy at `shifted`); a theory-level `lemma zint_axiom` in `context zint` does not shadow
    the fact (refuted there). Test 18's I4 cases are taken from zone E's probes where the two reports differ.
  - I5: the checked sources go just above `concept_declared`. I1's `judged` edits (4f0f9eb 1417–1421, the key line 1510) sit next to
    the part this plan rewrites: merged by hand.
  - I3 is zone E's own change in `process` (f7de140 line 1982), outside this plan's hunks.
- `Thm.assume` (zone E's item H1, confirmed by its agent):
  - `proof_holds` (4f0f9eb line 1255): reachable from a user's text (`work/P_H1_min.thy`: "Undeclared hyps: kc K … for the goal
    statement: vn K = 0"). The change: `val (prems, ctxt'') = fold_map (Thm.assume_hyps o Thm.cterm_of ctxt') (Thm.prems_of fact') ctxt'`,
    then `ctxt''` is used.
  - `prepare_parts` (4f0f9eb line 957): not reached by the probes, not shown unreachable; the same change is right there:
    `fold_map (Thm.assume_hyps o Thm.cterm_of ctxt0) (the_list ambient') ctxt0`.
  - Line 1001 of 4f0f9eb (996 before) is not the same case: every hypothesis is discharged before the equation is composed. No change.
  - Test 18's case for it: the `import_facts` case, case B2 of zone E's `work/P_H1.thy` (`import_facts` at a fact with a premise).
    Since f7de140 the small probe `P_H1_min.thy` (`use_concept`) passes without the change, because its failure came first in
    `concept_reasoner.ML`, which that commit repaired; case B2 still fails at f7de140 with "Undeclared hyps" and passes with
    `fixh1.diff` (concept B1's runs, `concept_B1_mepo_2026-12-20/h1_check/logs/`, p1 and p2).
- `of_concept` where the condition that is left stands under a wrapper (found by concept B1, 2026-12-26; the same on every commit
  it looked at, last f7de140; `concept_B1_mepo_2026-12-20/finding4_final/fin/REPORT_2026-12-26.md`, "The two exceptions", 2):
  with `quse: "kc S ⟹ qk S"`, `qsI: "(⋀x. qH x ⟹ kc (qt x)) ⟹ kc qs"` and `qtI: "qR x ⟹ kc (qt x)"`, both `[concept_intro!]`,
  `lemmas q3 = quse[of_concept "kc qs"]` raises `THM … implies_elim: major premise`; `quse[OF [[concept_fact "kc qs"]]]` works.
  - Cause (B1's agent, read and run): `prepare_parts`, about lines 926 to 928: `Assumption.add_assumes` gives the premise
    `⋀x. qH x ⟹ qR x` with its `⋀x` made schematic, and `Drule.implies_elim_list` needs it exactly as it stands.
  - Tried by B1's agent: `map Thm.assume cprems` in line 928 makes the text run (one copy at 2748455, no test directory).
  - The change to make, by H1 above (the premises are to be declared too): `fold_map Thm.assume_hyps`, as `assuming` of
    `concept_fact.ML` does at f7de140 for the same reason. That variant was not run: it is run in step 2 before it is kept.
  - Test 18's case for it: the text above, with the copy's statement checked.
- Two defects of the tags on a copy in committed code (found 2026-12-26): `drop_cases` leaves one case named ""; `copy_at`'s `shift` is 0
  where the rule stores no count. Both by `Rule_Attributes.keep_cases`, the rule the owner decided for xOF (design A 8).
  - With it, decided by zone E's Fable agent (`concept_E_import/consumes_zero_20261227/decision_fable.md`, 2026-12-26; the code
    review's J17 and c2): a stored `consumes 0` and no stored count mean the same, no own premise consumed; the concept premise that a
    copy fills is one of the consumed premises: where the stored count does not reach it, the count grows by one, from 0 as from any
    other number, whether the premise was moved to the front or stands there already. In code: one helper for the move, used by
    `make_copy` and `concept_premise_in_front`, with the condition `i >= n` (it was `n > 0 andalso i >= n`).
    xOF's count is then 1 in every order of filling (run by that agent); `two_cases18[xOF mz_if18]` stays 2; design A 8 and
    `keep_cases` are not touched. Design E 231 stands; 270 and 6.4 step 5 (763) change, by zone E.
  - Its checks: the pair `pa18 x ⟹ monoid M ⟹ P18 M x` with `[case_names a]`, untagged and with `[consumes 0, case_names a]`, filled
    at premise 2: the same count and case placement; the note of a theory-level `consumes 0` rule stores 1; a pair on the order of
    filling. The uncommitted draft's test 22 of `Argument_Test.thy`, which pinned 0, is superseded with the draft.

## 9. Not verified, and what to run

- Nothing of the changed import has run. Run with a stand-in attribute beside `concept_export`: the list applied from the copy in the theory
  and at the levels, old and new instances, deletions inside. Run with Isabelle's own commands: what the lemma's own and a later command mean.
- From reading only: the names of a theory round entered after its steps, and that no step of a round reads the names of that round
  (its entries are stored before the steps, as at the base, so an inner attribute that reads stored copies, such as an inner
  `of_concept`, sees them; by rule 1 they equal what it would compute; the code review, J12);
  the handlers' `declare` on a theorem that a rule attribute made; rule 4 after a reshaping attribute; rule 5 where the site holds
  two readings; six cells of rule 5's table; the catch-up at a merging theory; `use_concept K:` on a fact with hyps.
- A probe for those six cells and for the pair after an equation in between is prepared (`owner_items_2026-12-26/CE2/body1.thy`); it runs
  before the code is written.
- Rule 10: the gate probe was run again on the parser of rule 7 (2026-12-26, `import_arg_impl/inner_impl/gate_probe/gate1.log`; after
  the diffs were written, which the code review noted, J6): passed. The mark on a binding and on a fact reference, with one and with two
  theorems: after the store the inner heads hold names, the term a Term, the fact a Fact, the text of `where` none; without
  `init_assignable` every token holds none. The theory-level path does not run before the patched tree is rebuilt.
- Section 3 item 13 is inferred, not run. The pair `[simplified, simp]` then `[simplified, simp del]` is run at `zq` and `zn` with the
  stand-in of the CE2 probe before the code is written.
- Not looked at: PIDE markup of inner arguments; zone B's `concept_attribute`.
- After the change: the build with the test sessions; the measurement M6 with the arms `[concept_export [symmetric]]` and
  `[concept_export [simplified]]` against `[concept_export]`.

## 10. Order of work

The owner, 2026-12-26 06:26:26 UTC: 「建议要先写方案，走方案评审后再动代码，动完代码要代码评审」.
1. Review of this plan (two-turn adversarial debate). The first is done (2026-12-26;
   `concept_simplicity_audit_2026-12-22/import_arg_review/inner_plan_review_1/ruling.md`): 13 of 14 concerns accepted, all settled by
   the keeper and entered here. The narrow re-review, on rule 10 with its patch change, on `name_of_copy` with its test, and on
   the reworded rule 3 with section 3 item 13, is done too (`inner_plan_review_2/ruling.md` beside the first): 5 concerns, all
   accepted for the keeper and entered here; the criteria are met and no further review is asked for.
2. An Opus agent rewrites 2.9 in `concept_import.ML` and `Argument_Test.thy`, on the base as it then is, makes the fixes of section 8,
   each as its own diff, and the patch change of rule 10. It runs them in the console harness, printing as a build does (the print
   mode PIDE, isabelle_process.ML 139), on a heap whose Pure has the field `rule` of `Concept.fill` (15c18a5 or later; the heap of
   the `confirm_import` harness predates it). First on the base, where it must give no WRONG line; then after the rewrite and after
   each fix, again none. That the print mode removes the 28 false WRONG lines of the earlier harness (margin line breaks in printed
   terms) is inferred until that first run. Outputs are compared after normalising paths and note serials (`compare.sh`);
   `tests/Dynamic_Import` is among the console runs.
3. Code review. The diffs of section 8 and of `name_of_copy` and the list of design E's sentences go to zone E.
   Done 2026-12-26 (`import_arg_impl/inner_impl/code_review/ruling.md`: no correctness defect, 22 rulings, no re-review asked).
   The upheld ones are in the second round of the implementation (`inner_impl/REPORT_round2_opus.md` and its two addenda; the
   whole change is `inner_impl/all_2.diff`, the package half of rule 10 `inner_impl/rule10_package_2.diff`).
   Zone E has read the final diffs and has no objection; it writes design E's sentences in one batch after the owner's leave.
4. Concept B2 builds the test sessions; the rebuild of the tree's heaps for rule 10 is on the owner's order; M6 (done, section 4).
   Before any rebuild, the test sessions are built once from the package without the change and their outputs kept as the base
   (the code review, J18: the console harness does not load every theory a build loads).
   Done 2026-12-27 (`import_arg_impl/inner_impl/batch/`): two copies of the package, f5b6714 with own-steps, without and with
   `all_2.diff`, each built with all 13 test sessions in a user directory of its own. Both builds pass with no WRONG and no FAIL line.
   Of the 348 outputs both write, one differs, `import_test.out` (59 lines more for the new checks, none less); the two new
   theories' outputs are added; `tests/Import` has 776 ok lines without and 925 with the change, and its 19 outputs of the build
   equal the console's up to file paths.
   After the rebuild (2026-12-27, 07:01 to 07:20 UTC, the tree's own heaps; `inner_impl/landing/build/build.log`): Pure, HOL, Concept
   and every test session pass, no WRONG and no FAIL line; test 17 passes at theory level (0 failures). Against the build of 8c91517
   only `import_test.out` differs (65 lines more, none less) and the three new theories' outputs are added; every other output is
   equal up to paths and serial numbers. Against the batch build with the change, only the 6 lines of concept B1's second case.
5. The owner's order for the commit; then design E's text by its keeper, with his leave where a user-visible text changes.
   Ordered 2026-12-27 06:51:29 UTC (「第 4 条 可以」, to: change the tree and rebuild its heaps, replace the old draft, commit and push
   both after a passing full build, approve the three new test theories and this plan). Landed: the concept Isabelle tree 033dd4e
   (rule 10), `contrib/concept` ee26232 (on 89e607a; it records the tree at 033dd4e). Besides the reviewed diffs it holds the
   approved description and a test of concept B1's second case (`tg[of_concept "⋀j. U j ⟹ kd (mp (gg j))"]`, repaired by the wrapper
   fix; run on the reviewed copy first, `inner_impl/landing/probe/b1_fixed.log`). The old draft was checked equal to its archive first.
   Design E's text is with its keeper (told 2026-12-27).
   - At the landing (the code review, J19): the package's working tree holds an uncommitted draft of the superseded 2.9 in
     `concept_import.ML` and `tests/Import/Argument_Test.thy`, archived as `import_arg_impl/inner_impl/old_2_9_implementation.diff`.
     Before the diff of this plan is applied, the keeper checks that the working tree's two diffs still equal the archive; replacing
     them discards uncommitted changes in the shared tree and is done under his order for this step. The plan's diff does not touch
     `Argument_Test.thy`, so the draft's sections there go with the draft.
   - When steps 2 and 3 are committed relative to rule 10 is his choice (the code review, J7): without rule 10 an inner list on a
     theory-level statement is accepted and has no effect at any instance, without a message, where the base refuses it.
   - `concept_export`'s description, a text users see (`"marking a rule of a concept: every site binds its copy by a name"`), no longer
     says what a site binds for a lemma with an inner list, and its words "site", "copy" and "a rule of a concept" are not a
     user's. The owner wrote another and approved it on 2026-12-27 05:11:17 UTC (「就这么定了」; his text of 05:06:03 with the terms
     of its example corrected; `mult` stays a "component" there: 「field 是内部术语，对外用 component」; the whole paragraph goes into
     the attribute's description; the other two cases that need an instantiation are left out by his word). It lands with steps 2
     and 3, as the third argument of the `Attrib.setup` of `concept_export`, one string:

     ```
     A lemma with attribute [concept_export [attributes]] instructs the concept system to instantiate the lemma on the concept
     instances that need instantiations, apply the attributes to the result, and bind it to the name <instance>.<lemma>. A concept
     instance typically does not need an instantiation because the lemma should generally cover the instances. Example: a lemma
     about `monoid.mult ?S ?x ?y` covers an instance about `monoid.mult (group.monoid S) x y`. An exception is that an instance
     can declare transparent component definitions like `mult = a_const`, in which case `monoid.mult ?S ?x ?y` doesn't cover
     `a_const x y`, and this is where an instantiation is required to transform the original lemma about `monoid.mult ?S` into
     `a_const`.
     ```

     The line breaks above are the plan's; in the string the sentences follow one another with one space. The square brackets of
     `[concept_export [attributes]]` are his on purpose (no quotes there); the backticks are those of his text.

## 11. Considered and not taken

- A later command starting from the theorem under the name: a line saying `symmetric` would give the unreversed equation; two rules;
  it needs the named theorem stored for places without a name.
- Handing the closed sources over in the hook's field `facts` itself, without a new field (rule 10): every counted source of a
  theory-level statement would arrive with values and be carried, changing design E 4.6 and item 48 and zone B's C10, and a
  theory-level `[cong "R"]` would pay the carrying pass. A separate decision (the fourth-reading report, line 135); not taken here.
- The site holding what the inner attributes leave: the store would return another theorem than computing (overruled by the owner).
- The site holding both the copy and the named theorem: a second kept theorem that no rule reads.
- A deletion handed the readings held and the theorem at hand together: `[concept_export [THEN r, simp del]]` would also delete a `simp` beside.
- An inner deletion on the theorem at hand alone: after an equation in between it would miss the reading that carries the declaration.
- Rule 4's exceptions judged on the theorem at hand: "on hold" has no reading on a theorem that a user's attribute made.
  Dropped after a rule attribute: needs the kind of each attribute, and fails the instance's command where the reshaped theorem does not fit.
- The site keeping every theorem an inner declaration got: a table through all steps.
- A second trivial test, restoring the name hint or tags, zeroing variables after a rule attribute: a repair of what the user's attribute made.
- Skipping a rule attribute at a level or in a proof without a name: needs the kind of each attribute.
- A later note using the held copy without computing its own: kept as a saving if a measurement asks.
- Reading the text of `where` and `of` at the lemma; testing the list on a copy at the concept's own variable: against 09:42:19.
- The import hiding Isabelle's warning of section 3 item 11: a special case.
