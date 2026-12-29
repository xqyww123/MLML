# Plan: template rules (`[template … [A₁, …, Aₙ]]`, `[apply_templates]`)

By B3 (a fork of concept B1, made by the owner for this design). Started 2026-12-24; reorganized 2026-12-25. Times are UTC; a time
without a date is 2026-12-24. Status: under discussion with the owner; the package is committed in
`contrib/template_rules` (9a5a051, on origin), and section 14 has what is in it and what is still to add;
there is no design document; the feature's patch of Pure for the hook and for the header's
flag is committed on the feature's branch (cfae52c, on origin; section 8). The review of
2026-12-26, its re-review,
the decisions on the three joined stand-ins and the decisions on the points that the implementation met
(`impl_decide_2a_fable.md`, `impl_decide_2b_fable.md`, `impl_decide_2c_fable.md`,
`impl_decide_2c_d_fable.md`, `impl_decide_2d_fable.md`, `impl_decide_left_fable.md`,
`impl_decide_left_2_fable.md`, `impl_decide_sat_fable.md`, `impl_decide_sat2_fable.md`,
`impl_decide_sat3_fable.md`, `impl_decide_sat4_fable.md`) and on the package's texts and names
(`decide_texts_fable.md`) are entered, and so are the decisions of the reports after the second stage of
the implementation, of the review of the package's code and of that review's re-review (section 12 item
51), and those of the third stage, of its review and of the reports that followed it (section 12 item 52).
B3 refines the design and builds it; the owner discusses it with B3 (his words to concept migration, 12:35:26, 12:44:45).
This file states the design as it stands. It is not a log: what is replaced is removed; section 11 keeps a line where needed.

- Status tags: `[owner]` decided by the owner, his words quoted as he wrote them, with the time; `[waits]` decided by an
  agent's report or by B3, waiting for the owner, his to overturn; `[open]` undecided. A tag holds for the points under it
  unless they carry their own. A point without a tag is a fact with its source, or a task marked "To design".
  Where the owner left a point to B3, the point is tagged `[owner]` with his words of leave, and says what B3 took.
- `D/` is `ai-artifacts/concept_B3_activation_2026-12-24/`: the reports, cited by file name, their probes, and the text before the
  reorganization (`TEMPLATE_RULE_PLAN_before_reorganization.md`), whose step numbers the reports cite.
  `A/` is `ai-artifacts/holc_A1_2026-12-16/flt_plan_research/activation/`; M3 is `A/m3_prototype/REPORT.md`.
- The review of this plan of 2026-12-26 is `D/review_1/`. Its rulings (`ruling.md`) are cited as "ruling R1" to
  "ruling R35"; they are not the refusals R1–R5 of 4.2. The runs behind a ruling are in `D/review_1/judge` and in
  the directories `D/review_1/defense_…`. Twelve of the rulings are decided by four reports in `D/`, cited by
  file name, with the ruling's number where it is needed (`review_decide_names_fable.md` R26):
  `review_decide_names_fable.md`, `review_decide_declaring_fable.md`,
  `review_decide_applying_fable.md`, `review_decide_mechanisms_fable.md`; their runs are in
  `D/review_1/decide_names`, `decide_declaring`, `decide_applying`, `decide_mechanisms`. The other 23 the
  review leaves to B3, as the author of this plan (section 12 item 37). What a ruling or one of the four
  reports decides is `[waits]`, except where a later word of the owner is quoted at the point.
- The re-review of 2026-12-26 is `D/review_2/`. Its rulings (`ruling.md`) are numbered S1 to S21 and are cited
  with the concern's id (`review_2/ruling.md` S4; walk-1). The concerns with their cases are `concerns.md`,
  the defenders' runs `defenses.md` and the directories `D/review_2/defense_…`, the judge's joined copies of
  the stand-in `D/review_2/judge`. All of them settle with B3, as the author of this plan; what a ruling
  decides is `[waits]` (section 12 item 45).
  `Z/` is `ai-artifacts/concept_simplicity_audit_2026-12-22/`, the reports of concept's zone B.
- The implementation's reports are `impl_stage1_opus.md`, `impl_stage2a_opus.md`, `impl_stage2b_opus.md`,
  `impl_fix_2a_opus.md`, `impl_stage2c_opus.md`, `impl_fix_2b_opus.md`, `impl_fix_2c_opus.md`,
  `impl_stage2d_opus.md`, `impl_check_q1_opus.md`, `impl_fix_2d_opus.md`, `impl_followups_opus.md`,
  `impl_loop_text_opus.md`, `impl_texts_opus.md`, `impl_sat_opus.md` and `impl_left_opus.md` in `D/`
  (section 14). The design
  points that the stages met are decided by `impl_decide_2a_fable.md` (the stand-in made into the
  package, and the dest rules), `impl_decide_2b_fable.md` (the loop detection), `impl_decide_2c_fable.md`
  with `impl_decide_2c_d_fable.md` (the stage of the probe: one rule at one argument, and the messages of
  the form by hand), `impl_decide_2d_fable.md` (the stage of the index of the opened arguments and of
  the generated names), `impl_decide_left_fable.md` (the points left by the implementation: the sequence
  of names of one fact, a command in a named locale, what the command's declaration writes) with
  `impl_decide_left_2_fable.md` (three points left by the port of those decisions into the package),
  `impl_decide_sat_fable.md` with `impl_decide_sat2_fable.md` (concept's step inside a saturated
  application, and what follows from the cut of a loop of template rules there),
  `impl_decide_sat3_fable.md` (concept's step in a walk of one layer, and the walk of the command
  written again), `impl_decide_sat4_fable.md` (the entries of a fact handed to concept itself, and a
  declaration at theory level) and
  `decide_texts_fable.md` (the package's texts and names, and two words), cited by file name with the
  point's number in the report (`impl_decide_2b_fable.md` A 1). Their runs are in
  `D/impl_decide_2a/work`, `D/impl_decide_2b/work`, `D/impl_decide_2c/work`, `D/impl_decide_2d/work`,
  `D/impl_decide_left/work`, `D/impl_decide_sat/work` and `D/decide_texts`, on copies of the package in
  the console of the stock worktree, without a build; `d5`, `d6`, `d7`, `d9l` and `d8` there are the
  copies that have the decisions of the second, of the third, of the fourth, of
  `impl_decide_left_fable.md` and of the first three reports on the saturated form; `d10` of
  `D/impl_decide_left/work` and `p2` of `D/impl_decide_sat/work` are copies of the package of
  `impl_left_opus.md` with the changes of `impl_decide_left_2_fable.md` and of
  `impl_decide_sat4_fable.md`. What they decide is `[waits]` (section 12 items 13, 25 and 47 to 50).
- After the second stage of the implementation: `impl_decide_sat5_fable.md` (five points left at the
  saturated form; runs in `D/impl_decide_sat/work/p3`), `equal_propositions_fable.md` (two rules that
  give one proposition, and the copies of a law at the sites of a hierarchy; `D/equal_propositions`),
  `list_values_fable.md` with `list_ml_fable.md` (the values of an attribute list at an instance;
  `D/list_terms`). The review of the package's code is `D/code_review/`: its rulings (`ruling.md`) are
  numbered C1 to C34 and are cited as `code_review/ruling.md` C7, and the defenders' runs are in
  `D/code_review/run`. Three of its points are decided by `review_points_fable.md` (`D/review_points`).
  The short re-review of the code is `rereview_opus.md`, with the findings F1 to F7; what it left is
  decided by `rereview_decide_fable.md` and `rereview_decide_2_fable.md`
  (`D/code_review/rereview/decide`). What was made of them in the package is in `impl_five_opus.md`,
  `impl_review_opus.md`, `impl_points_opus.md`, `impl_values_opus.md`, `impl_values_2_opus.md`,
  `impl_rereview_opus.md`, `impl_rereview_2_opus.md` and `impl_rereview_3_opus.md`, and the session of
  the tests in `impl_test_session_opus.md` (section 14). A body named "of the package" is a body of
  the package's `tests/`. What these reports decide is `[waits]` (section 12 item 51), except where a
  later word of the owner is quoted at the point.
- The third stage of the implementation, the header's flag with the two flags and concept's record with
  the way of fitting: `impl_stage3a_opus.md` and `impl_stage3b_opus.md`. The four choices that it left at
  the way of fitting are decided by `impl_decide_way_fable.md` (`D/code_review/stage3/decide`). The
  review of the stage and of the values of a list is `review_stage3_opus.md`, with seven findings
  (`D/code_review/stage3/work`). They are decided by `review_stage3_fable.md`
  (`D/code_review/stage3/decide2`), which also decides the three kinds of faults that the checks of the
  tests reported (`check_faults_opus.md`); by `given_key_fable.md` for its third finding
  (`D/code_review/stage3/decide3`); and by `after_diff_fable.md` for three points met when the
  decisions were put into the package (`D/code_review/stage3/decide2/p3g`). What was made of them in
  the package is in `impl_review3_opus.md`, whose runs are in the package's `tests/out/review3`. What
  these reports decide is `[waits]` (section 12 item 52), except where a later word of the owner is
  quoted at the point.
- *Pristine* is `origin/Isabelle2026/pristine` (unpatched). The *shared tree* is `contrib/Isabelle2026` (branch
  `Isabelle2026/daily`; patched, the concept patch among others). The *concept tree* is the feature's own tree,
  `contrib/concept/worktrees/Isabelle2026-concept`. The *stock worktree* is
  `contrib/isabelle-base-features/worktrees/Isabelle2026-try0_interrupt_fix-stock` (unpatched).
- Design A, B, C, E: `ai-artifacts/CONCEPT_DESIGN_A_DECLARATION.md`, `…_B_REASONING.md`, `…_C_INSTANCE.md`, `…_E_IMPORT.md`.

## 1. What the package is

- A *template rule* is a theorem with the attribute `template … [A₁, …, Aₙ]`. One of its premises is its *trigger premise*.
- `[owner]` A template rule has one trigger premise only. 2026-12-25 15:06:23:「2. 一个」 (to "one parameter only, or
  several kept"; `one_trigger_premise_fable.md`); and 2026-12-26 15:42:37, to "several trigger premises need
  not come back":「好吧，我想是因为会有爆炸的原因」. The other premises stay on the instance; every instance is
  finished when its rule is applied to one argument, and no instance waits for a further argument (section 11
  has what was given up; which rules are not to be template rules, 3.2).
- The attribute `apply_templates` on a fact (in a proof `note fact[apply_templates]`), and in a theory or a local
  theory the command `template_instantiation` (section 6), give the fact to the template rules as *template
  argument*: where a template rule is applied to it (the argument resolved into the rule's trigger premise) an
  *instance* is made, and `A₁, …, Aₙ` are applied to each instance.
- `[owner]` It generalizes the requested `[concept_attribute]` (concept B2's `CONCEPT_ATTRIBUTE_PLAN.md`) to facts of any predicate:
  13:12:54「建议扩展 concept_attribute 到任意的不只是 concept 的 premises. 那么也许 concept_attribute 的名字应该改一下」.
- `[owner]` The act is explicit; who calls it automatically is each caller's business (section 5):
  13:18:59「我建议 the instantiation of templates 不是自动的，而是通过 `declare fact[apply_template]` 去拿 fact 去实例化 template rules' premises 并作用其 attributes」.
- First users: the laws of homomorphisms as plain predicates (`A/library_rules.md`); the cong rule of the `[concept_attribute]`
  request; the copies that import's direction check withholds (section 9).

## 2. Names and words

- `[owner]` Attribute `template`; a theorem that has it is a *template rule*. The name is his, 13:15:33:
  「你觉得叫作 `[template N [attributes..]]` 好吗？」. Its parameter is at most one pattern (3.1).
- `[owner]` *Trigger premise*: 13:18:59「另一种思路是令 template 的参数为 patterns 我们从 rule 中通过 match 来识别 trigger premises（我们以后就这样叫那些 premises 吧）」.
- `[owner]` Attribute `apply_templates` (15:00:04「赞同 [apply_templates]」), an attribute of its own beside `extract_concepts`
  (13:32:31「我想 apply_template 是 [extract_concepts] 之外的第二个 attribute」). Flag `auto_apply_templates` (15:39:30, in 4.2).
- `[owner]` Attribute `template_chain`, written `template_chain!` for the distance 0. Command
  `template_instantiation`, for a theory and a local theory, and its form `template_instantiation (saturated N)`.
  His words are in 3.2 and in section 6.
- `[owner]` The argument `(limit N)` of `apply_templates` (`apply_templates (limit 700)`,
  `apply_templates? (limit 700)`); the flag `auto_apply_templates_at_context`; the option
  `forward_app_limit_at_context` (sections 5 and 6). 2026-12-26 10:42:17:「赞同这三个名字」. Its default is
  500, as concept B2 reports his words, 2026-12-26 16:08:46:「高上限的默认值改为 500」.
- `[owner]` *Template argument*: the fact given to `apply_templates`, and each part of it. *Template argument dest rule*, short
  *template dest rule*: a theorem that opens a connective of a template argument (`conjunct1`, `spec`, `bspec`, `mp`),
  registered with the attribute `template_argument_dest`. It is not called a template rule.
  15:00:04「赞同。但总觉得应该有更好的名字；trigger 是有名字的，那 fact 这边，我们不如叫 template argument？于是 `[template_argument_dest]`？
  请不要叫 template rule，而是叫 template argument dest rule 或者简写 template dest rule」.
- `[owner]` The word is "attribute", not 标记: 14:01:02「你直接叫 attribute 就好」.
- `[owner]` The words are *template application*, and for one template rule made into an instance at one
  argument *instantiation* (standard `RS` of the argument into the rule's trigger premise, 4.1 step 3).
  2026-12-26 06:38:54:「严厉批评你滥造 fill 术语！必须统一回 template application」「你这里可以说 instantiation」;
  2026-12-25:「请统一你我的语言，不要擅自造词！」; 2026-12-26 06:32:15:「请你不要自己造术语」.
  The word he rejects there is no term of this design: it stands only in his quotes and in the name of
  concept's function `fill_concept_premise`.
- `[owner]` No term is coined without his approval; the rule stands in CLAUDE.md by his order. 2026-12-26 06:38:54:
  「在 CLAUDE.md 中非常精简地给一条英文规则：制造任何术语前必须得到我的批准！」.
- In examples `hom`, `grp`, `img`, `DS`, `ds`, `magma`, `opn`, `Q` and the like are constants of the probes.
- Not used: "strict" and "the same shape"; they have no definition.
- A *family* is an argument with a variable, read as one fact for each value of it
  (`?i ∈ I ⟹ monoid_hom (G ?i) K (f ?i)`).
- `apply_template` and `auto_apply_template` are no names of the design. They stand only in his words quoted here,
  for `apply_templates` and `auto_apply_templates`.
- An application is *by hand* in the form `apply_templates` and *automatic* in the form `apply_templates?`, whoever
  writes it; Minilang, AoA, concept at its table and the flag's hook use `apply_templates?` (4.1 step 1).
- A *post-processing hook* is the function that concept exports (section 8) and that the application calls
  on every instance before the rule's attribute list is applied (4.1 step 6).
- The *walk* (section 6) and its words:
  - a *fact handed over* is its root; a walk has one, or several where a caller hands facts over together;
  - a *node* is a fact that one of the packages takes (for the templates an argument); a node's *step* is what
    its package does with it; what a step hands over is of the next *level*;
  - the *width* of an argument is what was counted under it in the walks that passed through it;
  - the *count* of a fact handed over starts at its width and is held against the *limit*; where several
    facts are handed over together, each has its count;
  - the limit is the option `forward_app_limit`; for a BFS begun in the header of a block it is
    `forward_app_limit_at_context`, and where the attribute is written with `(limit N)` it is N, which then
    stays with that fact in that proof or block (`[owner]`, section 6);
  - the *estimate* of a node is what its step is expected to count;
  - a hand-on is *at distance 0* where a chain rule with `!` makes it (his 距离 0, section 6): what is handed on
    at distance 0 belongs to the step that hands it on, any other hand-on to the next level.
  - `[owner]` The word *walk* stays. 2026-12-26 09:41:57:「walk 可以保留」.
- The *probe* (4.1 step 3, section 6): the count, made before `RS`, of how large the instance would be. The word
  renders his 探测 (2026-12-26 06:25:43:「在真的 application 前去探测到是否此 application 会爆炸」). `[owner]` It is
  not called "the reading" (2026-12-26 09:41:57:「the reading 要改」); that word stands only in the reports
  cited here and in the file name `nested_bound/reading.ML`.
- A *chain rule* is a template rule declared with the attribute `template_chain` (3.2); its *qualifier* is the name
  argument written there.
- Words that the reports use and that he has not approved as words, `[waits]`:
  - the *record* (4.1 step 10): the data of a context in which the walk and the template step keep what was
    opened, met, given and named; an argument in it is a *recorded argument*;
  - a rule is *met* at an argument where its instantiation there is settled (4.1 step 10);
  - *handed on*: handed over by a step, by a chain rule or by a list inside a walk, to the next level or at
    distance 0; an argument *handed on and not opened* is one that the record has as handed on and that no walk
    has opened (section 6);
  - a *way of fitting* (section 8): a function that concept exports and that gives, for a part, rules by
    which the part fits further trigger premises (concept's: through definitions, ancestors and registered
    entailments);
  - the *completion* (section 5), at theory level only: the handing over again of the arguments recorded in a
    theory, at the declaration of a rule on that theory, at a change of its table of dest rules, and at the
    beginning of a theory that merges theories;
  - the *default form* and the *saturated form* of `template_instantiation`, a *saturated application*, and
    an argument *recorded as saturated*, that is one with a fact handed over saturated in its set of facts
    (section 6; `saturated_fable.md`; 4.1 step 10);
  - the *lasting record* of a context and the *set of facts* of an argument (4.1 step 10, where each is
    defined; the words are those of the re-review's judge, `review_2/ruling.md` S1 and S4). Both stay,
    decided by B3 under his leave of 2026-12-27 07:15:53 (section 12 item 13; `decide_texts_fable.md` D):
    "lasting" is the word of the division he confirmed, the command for the lasting use (section 6,
    2026-12-26 09:30:41); the set of facts is the set of the facts handed over whose walk reached the
    argument.
- Not words of the design (`review_decide_mechanisms_fable.md`): the *stamp* of the declarations, a form that
  *covers* a form, and the classes *N* and *W* of rules with the *nest* of a rule. They stand only in the
  reports cited here and, for what was not taken, in section 11 and in the cost tables of section 6 that
  compare with it.

## 3. Declaring template rules and template dest rules

### 3.1 The pattern selects the trigger premise

- `[owner]` The trigger premise is found by matching a pattern against the rule's premises (13:18:59, section 2;
  13:53:46「我担心 patterns 是否控制太弱？/ 我原本想的是给几个 pattern，然后第一个连续的无跳过的按序 match 的 premise 子串就识别为 trigger」).
  With one trigger premise (section 1) `template` takes at most one pattern. It is written after the word `on`
  (`[owner]`, 3.2).
- `[owner]` A pattern that fits no premise is an error. 13:57:46:「2. 赞同」, to the rule「找不到这样一串就报错」
  (a run of premises for several patterns; with one pattern the run is one premise).
- `[waits]` The trigger premise is the first premise that the pattern fits; a second pattern is an error
  (`one_trigger_premise_fable.md` §0, §6 item 3).
- `[owner]` In the pattern a name such as `K` is a fixed variable and `?K` a schematic one; `_` is anonymous.
  14:01:02:「这里出现的 K 不是 fixed variables 吗？你要表示 schematic variables 的话不应该写 … `?K` … 吗？」.
- `[waits]` How the pattern is read and matched (`pattern_reading_fable.md` §2, §5; stand-in
  `pattern_reading/p_emul.ML`, runs a1–a10 on the stock tree; concept's route emulated, its code read):
  - The pattern is a term argument of the attribute, a proposition read in pattern mode by Isabelle's own means
    (`Args.named_term`). Isabelle reads it where the attribute is written and again for the copy of a lemma that
    it stores in the theory. The copy that `lemmas` or `declare` stores on the theory gets the pattern as it
    was read in the block (`review_2/ruling.md` S20; declaring-2). Elsewhere the value is carried by Isabelle's
    morphisms, in a block of a concept by concept's export. The package adds no reading or carrying of its own.
  - `x` is the variable `x` fixed in the context where the pattern is read, else the rule's variable `?x`; `?x` is
    the rule's variable `?x` where the rule has one of that name, else it stands for anything; `_` stands for
    anything. A name that is not fixed where the text is read and is a constant there means the constant
    (`review_2/ruling.md` S21; declaring-3). So a premise is written as the statement has it (`"hom K L g"`),
    with the two limits of "Names are those of the stored rule" below, or as the stored rule prints it
    (`"hom ?K ?L ?g"`), with `_` for what is left open. Types need no writing.
  - The source that Isabelle keeps has the pattern over the variables of the rule
    (`review_stage3_opus.md` 4; `review_stage3_fable.md` 4; body iv8 F to J of the package). At the
    declaration a name of the pattern that the context does not fix and that a variable of the rule
    has, with its type, is written back to the pattern's token as the schematic variable
    (`Token.assign`), by the function that does so for the terms of the list (3.2). The pattern still
    selects the premise as it was read, by the names (below), so a misspelt name is the error as
    before.
    - Why: kept free, the name is the context's wherever a locale or a block fixes it later. A lemma of
      a locale `L` with `[template on "S x v"]` then has its rule in `L` and in a child locale with a
      parameter `v`, and silently none where the child is interpreted; the same below
      `sublocale D < s: L v` (run rc2 of `D/code_review/stage3/decide2/base`, a copy of the package
      without this). The pattern of an inner `template` (3.2) is a term of the outer list and meets
      it sooner: with `ts` declared `[template [template on "S x v" [simp]]]`, the command at
      `hv: P v` in a locale that fixes `v` registers the instance by `S v v`, and the interpretation
      at `d` has no rule `m.hv.ts`.
    - Where the type of the name is not the type of the rule's variable, as it can be for a pattern
      whose types are left open, the name stays as it is; a parameter of another type does not take
      its place (rc2 3: a polymorphic rule, a child locale with `v :: nat`; that the two types can
      differ is inferred).
  - The pattern fits a premise if it matches it (`Pattern.matches`) with the variables and type variables of the
    rule taken under their names on both sides. The names are those that Isabelle gives when it stores the
    theorem (`Drule.zero_var_indexes`), as for the terms of the list (3.2): `THEN`, before `template` or in the
    same list, leaves the rule's variables an index (`?j1`). Without it `lemmas r [template on "H j z h"
    [simp]] = hk [THEN cd]` fails with `Undefined attribute: "simp"` (found by `list_facts_fable.md`; body iv11).
  - Why by names: for a lemma in an unnamed context Isabelle reads the attribute's text again at the theory,
    where `G`, `K`, `f` are not fixed, and a free `G` does not match the rule's `?G` (run a2 B1: Isabelle's plain
    reading selects no premise there). With every name that is not fixed standing for anything, the pattern
    `"hom K L g"` selects the first `hom` premise and a misspelt name passes silently (a1 A3, A8).
  - To be seen by him: with `?K` standing for anything always, a premise copied from the printed rule
    (`"hom ?K ?L ?g"`) is all wildcards and selects the first `hom` premise (a8 H3; `"hom ?K _ _"`, a1 A5), and after concept's export a
    fixed variable of a block arrives as a schematic one and would stand for anything (a4 D7). His example
    `"monoid_hom _ ?K _"` selects the same premise under both readings.
  - A trigger premise with parameters or assumptions (4.3) is selected by a pattern for its conclusion, written
    with the parameters' names (`"hom (G i) K (f i)"`, `"hom (G _) K (f _)"`, `"hom _ _ _"`), or by a pattern for
    the whole premise, written with `⋀` or `⟹`, which tells two premises with one conclusion apart (a5 E10). An
    assumption of a premise never selects it.
  - Names are those of the stored rule: where Isabelle renamed a variable (`comp[OF _ comp]` has `?Ka`), the
    pattern says so or is an error (a1 A13). Two limits follow from it (`review_2/ruling.md` S20; declaring-2;
    runs of `D/review_2/defense_declaring-2`):
    - A name introduced by `defines` is not in the stored rule. The pattern has its right-hand side or `_`:
      with `defines "H ≡ Suc G"`, `[template on "A (Suc G)"]` or `"A _"`; `"A H"` is the error "the pattern
      fits no premise", in a block and in the statement of a lemma.
    - In the `inductive` or `inductive_set` command that defines a predicate or a set, a pattern cannot name
      it: it is the same error. The rule is declared afterwards, `declare ev.s [template on "ev n"]`. Every
      rule of such a command concludes with a fact of the predicate, the kind that is not to be declared a
      template rule (3.2).
    - Not taken: the pattern exported as the theorem is. With `defines` the stored rule has no `H`, so the
      error is right by his point below (14:01:02); with the pattern exported the declaration is accepted and
      after `end` the theory silently has no rule (run on the reviewer's copy).
  - Cost: reading the pattern is Isabelle's reading of a term, 261–476 µs; the selection 1.1–4.2 µs for 2 to 6
    premises; a whole `declare comp [tpl "hom K L g"]` 1.28 ms against 0.30 ms without a pattern. Paid per
    declaration and per application Isabelle makes of it; nothing at `apply_templates`.
- `[owner]` The premise is looked for in the rule as it is stored, that is after export, with the premises of the
  context in front:
  14:01:02「但很多时候恰恰要作为 trigger 的就是导出后才有的那条 contextual concept premise 呀」.
  - So `"group 𝒮"` selects the axiom of a block and `"monoid_hom G K f"` the assumption of a context; a premise
    written in the block is selected by a pattern that fits it alone (`"subgroup ?H"`, not `"group _"`).
- `[waits]` No pattern (`pattern_reading_fable.md` §3): the first premise of the rule as it is stored. At theory
  level the first premise of the statement; in an unnamed context its first assumption; in a block of a concept
  the block's axiom; in a locale, in a proof and in a statement (the header of a block, the elements of a goal)
  the first premise of the theorem as it stands there (a locale's own assumption is never a premise of a fact
  that carries attributes). A theorem without premises is an error.
- `[waits]` The form inside a context (`pattern_reading_fable.md` §4; rulings R13 and R19, with the runs of
  `D/review_1/defense_user-semantics-2` and d1 of `D/review_1/defense_elegance-reuse-1`):
  - In a local theory (`Local_Theory.level ctxt > 0`) that is neither a proof nor a statement (`not
    (Variable.is_body ctxt) andalso not (Proof_Context.is_stmt ctxt)`, the test that concept has,
    `concept_reasoner.ML` 3225) and that lies in no block of a concept (below, "In a block of a
    concept"), the trigger premise is selected in the theorem as the export will have it: the
    assumptions of the enclosing unnamed contexts as premises again, in front (`Assumption.export` to the
    target), the fixed variables fixed. The level is asked first (`standin_findings_fable.md` B 14): a context
    made from a theory, in which Isabelle or an ML caller applies an attribute, passes the two other tests,
    and `Local_Theory.target_of` fails there with "Missing local theory context" (`local_theory.ML` 138–141).
  - The template rule kept in that context is the lemma as it stands there. Only where the selected premise is
    an assumption of the context is that one assumption put back, as the last premise (`Thm.implies_intr`,
    then `Thm.permute_prems`), and it is the
    trigger premise. The other assumptions of the context stay hypotheses, so an instance made in the block
    carries none of them as a premise. With k premises added by the export and the premise selected at
    position i: for i > k the lemma as it stands, with trigger premise i − k; for i ≤ k the lemma with that
    assumption put back, its last premise and the trigger premise. The assumption is the one whose exported form in HHF normal
    form (`Assumption.export_term`, then `Drule.norm_hhf`) is the selected premise: the export of a theorem
    normalizes to HHF and the export of a term does not, so without the second step an assumption
    `A c0 ⟹ (⋀x. B x)` is not found (`review_2/ruling.md` S20; declaring-2).
  - Where a premise is put back, the lemma's name hint and its `Rule_Cases` tags are kept
    (`Rule_Cases.save`); `Thm.implies_intr` alone loses them (run d1). Nothing is computed for
    `consumes`: Isabelle counts the premises that a rule consumes, and its cases, from the first on, and
    the assumption stands behind them. So an instance has the tags of the lemma as it stands in the
    block, and none that the lemma lacks (`code_review/ruling.md` C17; body tg3 of the package): `lemma
    n6 [consumes 1, …, template]` whose trigger premise is an assumption of the block keeps `consumes 1`,
    and `lemma rl [template on "hm _" [cases pred: ev]]` gives an instance with `consumes 1` and the
    cases that `note own = rl [cases pred: ev]` gives in the block.
    - Not taken: the assumption put back in front, with `consumes` raised by one. A lemma without the tag
      then got `consumes 1`, lowered to 0 on the instance, and `cases pred` and `induct pred` set the
      number only where no tag is there: the instance had `consumes 0` and a case too many, and
      `proof cases` with it failed in the block. Of 50 attribute lists of HOL with `induct`, `cases` or
      `coinduct` `set:` or `pred:`, 23 have no `consumes`.
    - Known: an error in the list prints such a rule with the assumption last (`⟦ev ?x; P c0⟧ ⟹ R ?x`).
  - So before `end` the context has the rule, which it would not have from the theory's copy (a2 B9, B10). Cost:
    the export, 1.5–1.8 µs, and at most one `Thm.implies_intr`.
  - Run d1: in a block with `mhom G K f` assumed, a rule kept with every assumption of the context as a premise
    gives an instance that keeps the premise `mhom G K f`, and `by simp` fails where a locale of the same
    content succeeds. With only the trigger premise put back it passes in every case of that run: two
    assumptions, `defines`, nested blocks, `consumes`.
  - In a statement, as in a proof, and in a context that is no local theory at all (level 0), the rule is the
    theorem as it stands there (`standin_2_findings_fable.md` C 12): an assumption `h: P ⟹ Q` of a
    header or of a goal declared with `template` is the rule `P ⟹ Q`, and a pattern selects among its own
    premises. With the assumptions put back there, the rule's premise would be the assumption itself.
  - The assumptions of a locale and of a proof are no premises of the rule as it is stored; a pattern that means
    one fits no premise. For the exported rule of a locale: `declare L.foo [template …]` at theory level.
  - In a block of a concept nothing is done for it: concept applies the attribute to the rule it stores, in the
    theory and at every level of the block (`concept_package.ML` 1622–1628, 2226–2228; run on concept's
    tree with the package loaded in a console, `D/code_review/run/defense_C20`, also in an unnamed
    context inside the block; on the tests' emulation the body bd1 of the package). The test of this
    point says so: in a block of a concept the theorem is not still to be exported (`is_exported` asks
    `block_of`, section 8; `code_review/ruling.md` C20), and the second check of a declaration (below)
    is not made there.
    - Not taken (the package that `D/code_review` read): the stored theorem exported once more by the
      package. In an unnamed context inside a block of a concept the rule kept in the block then had the
      block's premise and the context's assumption twice
      (`⟦mon ?S'; A ?ka ?ka; mon ?S; A ?k ?k; A e ?x⟧ ⟹ B e ?x`), and `template del` there removed the
      rule from the theory and left it in the block.
  - A pattern that fits no premise, and no pattern at a theorem without premises, are errors of the declaration:
    the declaring command fails and nothing is stored (a6 F1–F6). Where they are raised is the one rule for the
    errors of a declaration, below. A second pattern is a syntax error of the attribute.
  - `[owner]` Whether a declaration completes below theory level is left to B3. 2026-12-26 09:36:32:
    「7. 交给你自决了」 (7: in a block whose header has `[apply_templates]`, whether a rule declared there with
    `template` is at once applied to the header's fact). Taken: no completion below theory level. A rule
    declared with `template` on a theory completes the facts recorded in that theory: those handed over by
    `template_instantiation`, and the entries that concept hands over there (the completion at theory level,
    section 5). A fact handed over by the attribute (the header of a block, a proof) is not met at the
    rule's declaration; it meets the rule when it is handed over again. In the block the lemma's own
    declarations are written beside `template` (`[template [simp], simp]`).
    `[waits]` So below theory level the package makes nothing at the declaration of a rule; in detail
    (`reconcile_fable.md` §4, run x4): a rule is a rule of the context from its declaration on and meets a fact
    that is handed over after it; a fact handed over before it meets it when handed over again.
    - In an unnamed context the instance at the context's assumption is made when the assumption is handed over
      after the lemma. That is done by the flag's hook at a later `using h`, by Minilang, or by hand in the
      nested header `context notes h [apply_templates] = h begin … end` (ruling R14).
      `declare h [apply_templates]` in the block does not do it: it is applied to the theory too and is the
      error of section 6. Run x4, whose stand-in has no such error: after `lemma l8 [template simp]` in
      `context fixes p assumes h [apply_templates?]: "R0 p"`, the goal that `l8` proves fails by `simp` until
      `declare h [apply_templates?]`; a second context of that form proves it at once.
    - In a locale the declaration is one of the locale and comes, at the lemma and at each activation, in the
      order of the locale's text.
    - In a block of a concept the instance at the block's axiom exists from the next opening on; in the rest of
      the declaring block only if concept hands the axiom over again after it stores the lemma, which is for
      concept's zones A and C (`Concept_Package.Noted` is invoked at that place, `concept_package.ML` 2233–2237,
      for a block of a concept only, not for an instance context). That hand-over must go to concept's node
      through the walk, not to the extraction alone: the extraction gives nothing for a fact it has taken, and
      it is the walk's record that opens the earlier entries for the new rule (`concept_integration_fable.md`
      §5, run p3 S1). In an unnamed context inside a block of a concept nothing is put back: the stored
      rule already has the unnamed context's assumption (above, "In a block of a concept").
    - Not taken: the list applied to the form inside the block. In a block of a concept the attribute never gets
      that form in a context that is kept; on stock it would make an instance at an assumption nobody handed over.
    - A rule declared inside a block that is open completes the theory's facts on the theory only; what that
      block then has of the instance is in section 5 ("The completion", "Where"; ruling R2).
  - `[waits]` One rule for the errors and warnings of a declaration (`review_decide_declaring_fable.md` R3; runs
    a1–a3 of `D/review_1/decide_declaring` on a stand-in attribute, stock tree; run q1 of
    `D/review_1/defense_isabelle-facts-3`), of a template rule (the pattern fits no premise; no pattern and no
    premise; R5; the atomic check; a fact named in its list, below) and of a dest rule (no premise; the
    guard's test at registration; premises that the export added, below):
    - Every check is made at each application that Isabelle makes of the attribute, on the rule as that
      application has it. Where a check fails, the rule is not registered in that context.
    - The error is raised in one place: the application to a really visible proof context
      (`Context_Position.is_really_visible`). The declaring command fails and nothing of it stays. In every
      other application nothing is said: a theory, visible or not; the levels of a block; a copy that Isabelle
      evaluates and drops; an activation of a locale's facts; a bundle. No error or warning of a declaration
      is raised on a theory.
      - `[owner]` Where the error is raised is told by the visibility of the context (`Context_Position`),
        and with that the rule is his: an error only where the user writes the declaration, and a copy that
        fails elsewhere is silently no rule. 2026-12-26 16:02:54:
        「7. 你是要用 visible position 去做是吗？若是，赞同」.
    - In that application, in a local theory that is neither a proof nor a statement (the test of "The form
      inside a context"), the checks are made a second time on the theorem as Isabelle exports it to the target
      (`Local_Theory.standard_morphism` to `Local_Theory.target_of`), the pattern carried by the same morphism.
      A rule that is right in the block and wrong in the form in which Isabelle exports it is then an error at
      its command, at theory level and inside a locale alike (a3 G2: an unnamed context that fixes the head of
      the trigger premise). The check does not see what Isabelle makes anew at the theory for a `lemma` in an
      unnamed context, where it reads the attribute text again and applies the attributes before `template`
      again (`review_2/ruling.md` S21; declaring-3; "Known with it", below).
      In a context that is no local theory at all (level 0) the second check is not made
      (`standin_2_findings_fable.md` C 12).
    - A dest rule whose exported form has premises in front that the export added is an error at its command
      (`review_2/ruling.md` S19; declaring-1; runs B1–B7 of `D/review_2/defense_declaring-1`, on a stand-in
      attribute). Its first premise as stored would be an assumption of the context, so the theory would get a
      dest rule that opens the assumption's predicate and not the connective written: after
      `context fixes G assumes g: "grp G"`, `lemma [template_argument_dest]: "mem x (prd G H) ⟹ mem x G"`
      and `end`, the parts of `grp G0` would be `mem ?x (prd G0 ?H) ⟹ mem ?x G0`. It is the rule above, right
      in the block and wrong as exported, for a dest rule; the second check has both theorems.
      - The ways: state the dest rule at theory level or in a locale, or write
        `notes [template_argument_dest] = …` in the header of the block; there it acts on the rule as written
        and leaves nothing in the theory.
      - Accepted as before: a context that only fixes variables, a locale, the header's `notes`. An unnamed
        context with an assumption inside a locale is the error.
      - `[owner]` The text of the error, approved word for word; one form, since "its first premise" is one
        premise however many the export adds. Of the two drafts put to him, the first, 2026-12-27
        06:56:21:「第一稿」.

            The template dest rule
              "mem ?x (prd G ?H) ⟹ mem ?x G"
            cannot be declared in a context with assumptions: outside the context its first premise would be
              "grp G"
            Declare it in the theory or in a locale, or with "notes" in the header of the context
    - A fact named in the list of a template rule, and a term or type that the list carries
      (`standin_3_findings_fable.md` C 2; runs c2, p2 and pt of `D/joined_standin_3/decide`; for a term,
      `list_values_fable.md` and body iv2 of the package). Isabelle carries the values of a list
      wherever it carries the
      attribute's source by a morphism: to the levels of a block and to a locale (`generic_target.ML`
      222–229, 445–451), and from a locale to its interpretations. It does not carry them to the theory's
      copy of a `lemmas` or `declare` in an unnamed context: the theory applies the attribute with the list
      as it was read in the block (`theory_target_notes`, 407–409), as it has the pattern (above).
      - At each application: no fact named in the list has a hypothesis that the context does not have
        (`Thm.undeclared_hyps`). Where it fails the rule is not registered in that context, as with every
        check.
      - In the second check, where the target is a theory: no fact named in the list has a hypothesis that
        the theory does not have, or a variable that the block fixes; and no term or type that the list
        carries has a variable that the block fixes or a type variable of the block. Where it fails it is
        an error at the command: the rule is right in the block and wrong as the theory gets it. A fact of
        the theory, a fact of the block that rests on none of its assumptions and fixed variables, and a
        term with nothing of the block, pass.
      - The ways: state the rule in a locale, which carries the values; or, for a rule of the block alone,
        `notes r [template … […]] = …` in the header of the block or of a nested block, where it acts on
        the list as written and leaves nothing in the theory.
      - "The export changes the fact" is no test: the export puts every assumption of the block on every
        theorem.
      - On the stand-in (run c2): `lemmas` and `declare` with `[OF xy]` in a block that assumes `xy` are
        the error, and neither the block nor the theory has the rule; so is a list that names a fact with
        a variable of a block that only fixes variables. `[OF refl]` in a block with an assumption is
        accepted and works on the theory; accepted too are the rule in a locale, which an interpretation
        gets with its values, and an unnamed block with an assumption inside a locale. The same rule by
        `notes` in the header, or in a nested header in the body, works in the block and leaves no rule on
        the theory.
      - `[owner]` The error at the command is accepted, and its text is approved word for word, in the
        singular and in the plural. 2026-12-27 06:54:28:「第 5 条 (1) 接受 (2) 批准」.

            The attribute list of the template rule
              "⟦hm ?f; ?x = ?y⟧ ⟹ ?f ?x = ?f ?y"
            uses the fact
              "x = y"
            which depends on this context; the rule cannot be kept outside it. Declare the rule in a locale, or with "notes" in the header of the context

            The attribute list of the template rule
              "⟦hm ?f; ?x = ?y⟧ ⟹ ?f ?x = ?f ?y"
            uses the facts
              "x = y"
              "y = z"
            which depend on this context; the rule cannot be kept outside it. Declare the rule in a locale, or with "notes" in the header of the context
      - `[waits]` A term that the list carries is one that an attribute assigns to its token (`Args.term`,
        as the `cong "eq"` of extended cong), the pattern of an inner `template` among them; a type is
        taken as the term `TYPE(…)`. With a variable of the block it is the same case as the fact: the
        theory's copy would keep the variable as one that nothing fixes. With a type variable of the
        block, as a term over a variable of the rule whose type the block fixes, the theory's copy would
        keep that type where its rule has a type variable, and no instance could give the term its
        values (3.2). A type variable of the block is one that the block's context has declared and the
        target has not. The text is the approved one with "term" for "fact", in the singular and in the
        plural; the term is printed as the list has it (section 12 item 13):

            The attribute list of the template rule
              "P ?x ⟹ S ?x ?y"
            uses the term
              "g ?x w"
            which depends on this context; the rule cannot be kept outside it. Declare the rule in a locale, or with "notes" in the header of the context

            The attribute list of the template rule
              "P ?x ⟹ S ?x ?y"
            uses the terms
              "f w"
              "g ?x w"
            which depend on this context; the rule cannot be kept outside it. Declare the rule in a locale, or with "notes" in the header of the context
        - Run iv2 C1 to C10: in a block that fixes `w :: nat` and `v :: 'a`, a list with `g x w` or with
          `R a v` is the error, and so are `R a` on a rule stated over `'a`, the type `'a list` and an
          inner `template on "Q w"`. A rule stated over another type variable, a rule that is general in
          the block, the pattern `Q v` of a variable of the rule, and a block inside a locale are
          accepted; the same list by `notes` in the header works in the block and leaves no rule on the
          theory.
        - Where the trigger premise is an assumption of the block (above), a term of the list with a
          variable of the block is this error too, also where that variable is the rule's as the theory
          has it: `context fixes x assumes a: "P x" begin lemma g [template on "P x" [shows_arg "f x"]]:
          "S x y"`. In the block `x` is the block's. The rule is declared after the block, where the
          assumption is a premise and `x` is the rule's variable: `declare g [template on "P x"
          [shows_arg "f x"]]` gives `f d` at `P d` (`list_ml_fable.md` 3; body iv6 G). The two ways that
          the text names do not serve here: in a locale the pattern fits no premise, and `notes` leaves
          nothing on the theory.
        - Not taken: to accept it at a `lemma`. There Isabelle reads the text again at the theory, and
          the theory's copy would get `f ?x` (run ivg of `D/list_terms/v2/ml_nocheck`: `f d` at `P d`);
          by `lemmas` or `declare` the theory's copy gets the block's `f x`, and a variable of the block
          that the rule does not have stays in it at a `lemma` too. The same text would be accepted by
          one command and refused by the other.
        - Not taken: a check of every variable of such a term in every context. The pattern of an inner
          `template` names variables of the rule that no context fixes (body p8).
    - A warning of a declaration (a dest rule that opens trigger premises of rules registered before) is given
      in a really visible proof context only. Errors and warnings have one place. In a local theory that is
      neither a proof nor a statement the warning is computed on the exported form too, as the checks are
      (`review_2/ruling.md` S19): in `context fixes G`, a dest rule with the first premise `mem x G` disables
      on the theory a rule with the trigger premise `mem ?x ?G` registered before, and the form in the block,
      with `G` fixed, does not show it (run B3 there).
      - It prints a template rule by its name where it has one (section 8, "The registered theorem is never
        changed"), else by its proposition on a line of its own; several rules stand one per line. The dest
        rule being declared is printed by its proposition, as in every text of a declaration
        (`impl_decide_2a_fable.md` A 3; it is his rule of 2026-12-26 12:03:38 for the two approved texts of
        section 6, taken for this warning). Its text is in section 12 item 13.
    - Errors of the attribute's text (a second pattern; `apply_templates` or `template_chain!` in a list; an
      error while a list is read, 3.2) are raised where the text is read, in any context. `add_rule` from ML
      checks nothing.
    - Why a really visible proof context and not also a visible theory: a visible theory does not tell the
      user's command from Isabelle's own applications. `Locale.add_facts` passes a new fact to the
      interpretations the theory has, without hiding the theory (`locale.ML` 667–684). So with
      `interpretation dv: order …` first, the correct `lemma (in order) l2 [template]` would fail as a whole on
      the interpreted form, whose first premise is a conjunction (q1); and in plain Main
      `lemma (in ordering) st [template]: "less a b ⟹ less_eq a b"` would be refused, because `gcd_nat`
      (`GCD.thy` 2009–2011) has the strict order as a conjunction (a1 A1). Really visible is where Isabelle's
      own declarations speak (`raw_simplifier.ML` 455–456, `classical.ML` 297–309); `pred_set_conv` leaves a
      malformed rule out everywhere and speaks only there (`inductive_set.ML` 296–303).
    - Known with it:
      - A rule of a locale is checked on the locale's form. At an interpretation where its trigger premise
        becomes a conjunction or gets a variable at its head, it is silently no rule there, whichever of the
        lemma and the interpretation comes first. The lemma and the interpreted fact exist in both orders.
      - For a `lemma` in an unnamed context the pattern is read again at the theory (above), and a fixed
        variable of the block that has the name of a constant of the theory is that constant there. So
        `context fixes inv :: "nat ⇒ nat" begin lemma l [template on "inj inv"]: …` has its rule in the block
        and silently none after `end`: the theory's copy is a copy that fails elsewhere (his word of
        2026-12-26 16:02:54, above). Isabelle's own `where` changes its meaning there in the same way. The
        ways: `_` for that name, or `lemmas`, which reads the text once. A definition or a notation of the
        block in the pattern is an error at such a `lemma`; the ways are the same (`review_2/ruling.md` S21;
        declaring-3; runs M1, M2, N1–N3 of `D/review_2/declaring` and P4, P5, S1, S2 of
        `D/review_2/defense_declaring-3`).
      - A bundle is silent everywhere: at its definition, at `include`, `includes` and `unbundle`, in a theory
        too. A wrong rule in a bundle is silently no rule.
      - A command that applies attributes on the theory alone has no such application (`specification`;
        `Attrib.global_notes` from ML). A wrong rule there is silently no rule.
      - The assumption of a concept's header: concept declares it once in a context that is visible and not
        really visible, then stores it on the theory. A wrong rule there is silently no rule; whether concept
        applies it where it is really visible is zone A's.
      - In the last three places an error of a declaration becomes silent: a bundle in every form, a command
        that applies attributes on the theory alone, the assumption of a concept's header. They stand beside
        his 「2. 赞同」 of 13:57:46 (above: a pattern that fits no premise is an error) and under his word of
        2026-12-26 16:02:54 (above). At every command where the user writes the attribute the errors stay
        errors.
    - Not checked: the stand-in reads no pattern, so "the pattern carried by the same morphism" is inferred;
      nothing ran on concept's tree; the cost of the second check, one export per declaration in a block.
  - Not covered: a theorem of the theory declared inside an unnamed context that fixes variables of its own
    names (the pattern selects premise 1 in the context and premise 2 at the theory, a8 H2).
    `[waits]` A theorem of the theory declared without a pattern in an unnamed block with an assumption takes
    that assumption as its trigger premise ("No pattern", above), and the command at the assumption gives the
    rule itself (`standin_findings_fable.md` C 4; run x2 of `D/joined_standin`): write the pattern.
    Inside an unnamed block with assumptions, an `interpretation` of a locale whose lemmas are template rules,
    and `includes` of a bundle with a template rule at a goal or at a nested header, still take the block's
    assumption as the first premise (ruling R13; stock Isabelle has no mark that tells these from the storing of
    a lemma at a level). What ran right there: `interpret` or `include` in the proof, and
    `notes law0 [template …]` in the header or at the goal in place of `includes`.
- Costs: a pattern left open with `_` takes the first premise it fits, silently; a premise is selected exactly by
  writing it out. `[waits]` No warning where a pattern fits several premises (Isabelle takes the first silently for
  `OF`, `elim`, `dest`; `pattern_reading_fable.md` §6 decision 5).

### 3.2 The attribute list

- `[owner]` Rule attributes in the list act on each instance (`[template [simplified, simp]]`); 13:32:31「批准推翻」 reverses
  `CONCEPT_ATTRIBUTE_PLAN.md` C2 / 2026-12-22 12:51:24 (rule attributes act once, at the declaration).
  13:26:07「`[template [attributes]]` 中的 attributes 可能应该要允许放用于改变 rules 而非 declarative 的 attributes，例如 `[template [simplified, simp]]` 是否很合理？」
- `[owner]` The list is read once where it is written, values carried by a morphism: his decision of
  2026-12-22 12:34:56 in concept B2's session stays, as `CONCEPT_ATTRIBUTE_PLAN.md` 2 records his words:
  「不是有 morphism 吗，你可以在实例化 concept premises 的时候构造 morphisms 然后去作用去变换 the attributes 啊」.
  The whole list is
  executed on each instance, in order, threading the theorem. `[concept_export [A]]` reads its list alike (design E 3.2).
  `[waits]` The values are carried wherever Isabelle carries the attribute's source by a morphism; it does
  not carry them to the theory's copy of a `lemmas` or `declare` in an unnamed context (3.1, a fact named
  in the list or a term that the list carries; `standin_3_findings_fable.md` C 2).
  `[waits]` At an instance the terms and types that the list carries get what the variables of the trigger
  premise stand for there (`list_values_fable.md`, `list_ml_fable.md`; bodies iv1 to iv6 of the
  package): with `[template [shows_arg "f x"]]` on `P ?x ⟹ S ?x ?y` the attribute gets `f d` at `P d`.
  This is the owner's "values carried by a morphism" at the instance. The form is that in which Eisbach
  gives the text of a `match` the values of its variables (`match_method.ML` 207–222, 281–284).
  - What gets them: every term and every type that a token of the list has as its value, at any depth:
    in the list of an inner `template`, in its pattern, in a bracket at a fact. The type variables of the
    trigger premise get their values too, also one that no variable of the premise has in its type; for
    that the premise of the values (`values_thm`) has each of them as `TYPE`.
  - An attribute given by ML (`Attrib.internal`, `Attrib.internal_declaration`) is a function of the
    morphism and gets them through it: a term or type that it maps by its morphism gets the values, a
    fact that it maps stays as it is (iv5 A5, A6; section 8).
  - A fact of the list does not get them: a fact has variables of its own, often with the names of the
    rule's. With the facts instantiated too, `[THEN sym]` fails at an instance of `bool` of a rule whose
    conclusion is an equation of `nat` ("RSN: no unifiers"), and `[OF qx]` with `qx: Q ?x` gives `S d d`
    for `S d ?v` (run iv4 on the copy `D/list_terms/v2/f1`, which instantiates the facts too). Eisbach
    leaves the facts of a text alike.
    - `[waits]` It is the theorem that its name gives where the list is read, the same at every instance; neither
      package computes anything for it from the instance (`list_facts_fable.md`, run with both packages and a
      stand-in for concept's record). Isabelle carries it where it carries the attribute's source: a fact of a
      locale becomes the interpretation's (its run s1). Concept's morphism maps it to itself (zone B's TR2).
    - A lemma of a concept's block is in a list its global form, as everywhere in the block: `[OF one_mem]` with
      `one_mem` of `ring` brings `ring R` back as a premise of the instance. Where concept does not know
      `ring R`, the instance still has the block's premise in front, which the list, read on the block's form,
      did not have: `OF` then meets that premise, and there is a warning and no instance. The same where concept's
      writing has changed the premise that the fact is to meet.
    - Such a fact is used on the rule before `template`: `lemmas r' [template on "…" […]] =
      r[of_concept _, OF _ foo[of_concept _]]` in the block. This is for concept's documentation of the record;
      without concept the two writings give the same (inferred).
    - `foo[of_concept _]` in a list is an error at each instance outside the block: a bracket at a fact is applied
      at the instance, after the morphisms, and `of_concept` reads its text there.
    - Not taken: the fact at the structure of the instance, as design E 4.6 has it for a copy. A rule about a
      homomorphism has two structures, and a fact meant for the other one would then fail; it does nothing where
      the structure is not known; it costs about 110 µs for each fact at each instance (its 2.4, emulated).
  - The variables of the list. Where the list is read, the terms and types that the run has assigned get
    the variables of the rule back for the fixed ones (`Variable.import_inst_revert`), under the names
    that `Drule.zero_var_indexes` gives the rule, and are written back to the tokens (`Token.assign`):
    the source that Isabelle keeps has them, and every later application gets them. These names are
    the ones under which a local theory stores the rule between two applications of the attribute
    (`Goal.norm_result`); so the list of `lemmas r [THEN conjunct1, template […]] = pp`, read on
    `P ?x1 ⟹ P ?x1`, fits the stored `P ?x ⟹ P ?x`.
    - At each registration the terms and types of the list get their variables named from zero, each
      term by itself (`Term_Subst.zero_var_indexes`), as Isabelle names those of each term at an
      interpretation (`Expression.prep_goal`, `expression.ML` 553–558). Isabelle exports a term of a
      source by itself, and a variable that a block fixes gets an index above those that the term has:
      beside the rule's `?x` the block's `w` is `?w1` in the term, while the theorem is stored with `?w`
      (`Goal.norm_result`). So the list of a rule stated in a block inside a locale is over the rule's
      variables again: `context L begin context fixes w begin lemma r1 [template [shows_arg "g x w"]]:
      "Q2 x w ⟹ S x y"` gives `g d (f e)` at `Q2 d (f e)` after the block's `end`, in the locale opened
      again and at an interpretation; so do a type variable of the block, and an instance made in such
      a block whose list has an inner `template` (`review_stage3_opus.md` 1; body iv7 of the package).
      Without it the attribute gets `g d ?w1` there, and a rule attribute makes the instance
      `S d (g d ?w)`.
  - So a schematic variable of the list with the name of a variable of the trigger premise is that
    variable. Isabelle reads no schematic variable in the term of an attribute (`[shows_arg "f ?q"]`:
    "Unbound schematic variable: ?q"), and the variables of the trigger premise are fixed while the list
    is read. A type variable that the text has of its own (`K :: 'a itself ⇒ bool` written as `K`) is
    schematic after Isabelle's export of the list, under the name it got where the list was read. That
    name is none of the trigger premise's: its type variables are fixed there under their own names, as
    its variables are, and Isabelle names a new type variable apart from those of the context
    (`Type_Infer.fixate`). So it stays as it is at an instance, also where it has the name of a type
    variable that the rule has outside its trigger premise. And a type of the list names a type variable
    of the trigger premise by its name, where the context does not have that name already: on a rule
    over `?'b`, `'b list` gives `nat list` at `R 0 0` (iv6 T1 to T4); in a block that fixes `v :: 'b` it
    is the block's type and the error of 3.1. An attribute can assign a variable of its own making; the
    one case found is under "Known" below.
  - At an instance, where a term or type of the list has a schematic variable or the list has an
    attribute given by ML: the instance and the
    values get their variables from zero together (`Drule.zero_var_indexes_list`), as a note stores the
    instance; the rule's variables are matched against the values (`Thm.first_order_match`); a morphism
    on terms and types transforms the list (`Token.transform`). The hooks' morphisms come after it (4.1
    step 6). At an argument with a variable of its own, `P (Suc ?u)`, the attribute gets `f (Suc ?u)` on
    the instance `S (Suc ?u) ?y`, in the command and in a proof.
  - A name in a term of the list that the context of the reading does not fix and that a variable of
    the rule has, with its type, is that variable, as in a pattern (3.1): where the list is read it is
    written back as the schematic variable of that name, with the variables of the trigger premise
    (`review_stage3_opus.md` 4; `review_stage3_fable.md` 4; `after_diff_fable.md` 2; bodies iv8 A to
    E and iv1 D1 of the package). A variable of the rule that the trigger premise does not have gets
    no value; it is the instance's own variable of that name, since a resolution leaves the rule's
    variables their names and renames those of the argument: `[shows_arg "g x y"]` on
    `P ?x ⟹ S ?x ?y` gets `g d ?y` on `S d ?y`, and `g (Suc ?ya) ?y` on `S (Suc ?ya) ?y` at
    `P (Suc ?y)`. A name that the rule does not have stays free, and a name that the context fixes
    is the context's.
    - Where the text leaves the type of such a name open, the name has the type of the rule's
      variable: the reading declares that type for the name (`Variable.declare_constraints`), as the
      names of the trigger premise's variables have theirs by being fixed. With
      `uu: PP (x::nat) ⟹ TT x (y::nat)` and `h2 :: 'b ⇒ nat`, `[shows_ty "h2 y"]` gets `h2 ?y`, as
      `[shows_ty "h2 (y::nat)"]` does (iv8 K1, K2). Without it `y` is read at a type of its own and
      stays free (run sr4 P4 of the package's `tests/out/review3`). The name written at another type
      is so an error of the text, inside the error of the list (below), as it is for a variable of
      the trigger premise (K4). A name that the context has keeps the context's type (K5).
    - Known: a variable whose type has a type variable that the trigger premise lacks, as `?y :: ?'b`
      of `tt: PP ?x ⟹ TT ?x ?y`. No text gives it that type: `'b` in the text is another type, and
      `?'b` is Isabelle's error `Illegal schematic type variable` (run kq1 Q1 of
      `D/code_review/stage3/decide2/p3g`). The name stays free, and a locale that fixes it later
      takes it (iv8 K3; sr1 N4 of `review3`: `h2 True` at an interpretation). The way: the rule at
      one type, `lemmas tn [template [shows_ty "h2 y"]] = tt [where 'b = nat]` (kq1 Q3). Not taken:
      all type variables of the rule fixed for the reading; an attribute of the list could then no
      longer instantiate them (inferred).
    - Known: a name that a proof has free and does not fix is the rule's variable too, where
      Isabelle's `[where y = y]` keeps the proof's (runs sr1 N6 and N8 of `review3`;
      `impl_review3_opus.md` 4).
    - Why: left free, the name is the context's wherever a locale, a block or a proof fixes it later.
      With `ps [template [shows_arg "g x y"]]`, the command at `h: P y` in a locale that fixes `y`
      then gives `g y y`, and its interpretation at `c` gives `g c c` (run rc1 of
      `D/code_review/stage3/decide2/base`, a copy of the package without this).
    - Not taken: the names closed in the patterns alone, as the review has it (the copy
      `decide2/revfix` gives `g y y` there, iv8 A1 to C1). Not taken: the names closed where the list
      is read alone, without the pattern's token; the pattern of a rule that a user declares in a
      locale is then not served (3.1; rc2 on that state).
  - The variables are fixed with their types while the list is read (`Variable.declare_term`), and the
    type variables under their names, for which `Variable.import_inst` invents names. Without the first
    a term of the list was read at another type than the rule's variable has (`R a` over `'b`). Without
    the second the text's own type variable got the name `'b` beside a rule over `?'b`, and an instance
    gave it the rule's type: `K :: bool itself ⇒ bool`.
  - Carried: by a locale to its interpretations, the locale's side instantiated by Isabelle and the
    rule's by the instance, a type variable of the locale included, also with `rewrites` and below a
    `sublocale` (iv2 R1, V1 to V3); by a bundle; to the theory's copy of a rule of an unnamed block,
    where the term has nothing of the block (3.1); into a proof; through a merge of two theories (iv5
    M1 to M4).
  - The key of a rule (section 8) has these terms over the rule's variables, so it does not depend on
    the names that a reading fixed: the same list read at the theory and in a proof that fixes `x` is
    one rule, where it was two.
  - Cost: at an instance of a list without such a term or type and without an attribute given by ML, as
    `[simp]`, one look at the tokens of the list, 0.014 to 0.019 µs; a hand-over of 200 instances with
    `[simp]` takes 236–249 µs of CPU for each before and 238–245 µs after (the least of 160 runs, four
    rounds each, load 6–8). With such a term, 4.1 µs more at an instance without a variable of its own
    and 10.9 µs with one; the resolution that gives the instance takes 2.7–3.9 µs. A list with an
    attribute given by ML takes the instantiation at every instance, also where its function does not
    use the morphism, which the package cannot see.
  - Known:
    - A term that an attribute puts into a fact of the list (Eisbach's `of` in `OF qw[of "f x"]`) has the
      instance's own variables as variables of that fact, as in every fact:
      `S (Suc ?u) (f (Suc ?ua))`.
    - Eisbach's `of` and `where` keep, with the term, the variable that gets it. At a fact of the list
      whose variable has the name and the type of a variable of the trigger premise
      (`OF qx[of "f x"]` with `qx: Q ?x`), the instantiation takes that variable for the rule's, and
      every instance is the error of an attribute list (4.1 step 9; "exception TERM … dest_Var").
    - A fact written by its proposition with a variable of the rule (`OF ‹Q x›` in a proof) keeps the
      variable that the reading fixed: the instance is `S 2 x__`, with a variable that nothing fixes,
      and nothing is said (`impl_values_2_opus.md` 5; a probe, no body). A fact is left as it is.
    - Isabelle exports each term of a list by itself, so the names from zero are each term's own
      (above, "At each registration"). Where a variable that a block or a `for` fixes has the name of
      a variable that the theorem has and the term lacks, the term's variable gets the name of the
      theorem's other one: `lemma (in L) r1 [template [shows_arg "f z"]]: "Q2 x z ⟹ S x y"` with
      `interpretation l: L "f x" for x` gives `f (f d)` for `f (f e)` at `Q2 d (f e)`; with `for w` it
      is right. So too after a block in a locale: with `fw: RR n m ⟹ S w m`,
      `context fixes w :: nat begin lemmas r [template [shows_arg "f w"]] = fw [where m = w] end`
      leaves the rule `RR ?n ?wa ⟹ S ?w ?wa` with the term `f ?w`, which gets `f ?w` for `f 4` at
      `RR 3 4`; with `fv: RR n m ⟹ S v m` it gets `f 4`, and in the block both are right (body
      iv7 G; run sr6 of the package's `tests/out/review3`). It arises only in a locale; on a theory
      the declaration is the error of 3.1. Nothing is said. The package cannot mend it, as the
      source is transformed by Isabelle: where the attribute is applied again, the theorem and the
      term no longer tell which variable was the block's (`review_stage3_opus.md` 6;
      `after_diff_fable.md` 3; runs ra5 1, 1b and ra18 2 of `D/code_review/stage3/work`).
    - A declaration of the list with a term, at the copies of an instance outside the block in which
      the command made it, where the fact has a variable that the block fixes. In the block all is
      right, and so are the rule attributes of the list, which are evaluated there. On the theory, for
      an unnamed block, Isabelle applies the declaration with its term as the block has it
      (`Generic_Target.notes`, `theory_target_notes`), as it does for `lemmas foo [att "f w"] = h`:
      with `ps [template [shows_arg "f x"]]`, `context fixes w assumes h: "P w" begin
      template_instantiation h` applies `shows_arg` on the theory at `P ?w ⟹ S ?w ?y` with `f w`. An
      inner `template` of the list registers on the theory a rule whose list has the block's `w`
      (`g w 7` at `S d 7`), and no rule where the block's variable has the name of the inner rule's
      other variable. At the outer levels and in a locale the term is exported by itself and has the
      block's variable under the index 1; an inner `template` is right there, as its list is named
      from zero at its registration (above). Nothing is said: the error of 3.1 is for a declaration
      that the user writes. The ways: the attribute in the header, which leaves nothing on the theory
      (section 7); a locale, which carries the values; the command after `end`
      (`review_stage3_opus.md` 5; `review_stage3_fable.md` 5; runs ra8 and ra13 5 of
      `D/code_review/stage3/decide2`).
      - Not taken (the review's fix): the terms exported with the theorem, by a function around each
        declaration of the note that tells the theory's application from a level's, 25 lines. The case
        needs a declaration with a term of the instance's values, in practice an inner `template`, and
        the command at a fact of an unnamed block; the documentation says not to write the command
        at an assumption of its own block.
  - Not taken. The variables of the list as free variables, instantiated as a locale's are
    (`Element.instantiate_normalize_morphism`): the names that the reading fixes belong to its context,
    and Isabelle's exports would turn them into variables of each term apart. The rule's variables at
    an index above every other of the list, as Eisbach has those of a `match`: the index would have to
    be found again at each instance, while Isabelle stores the rule from zero. The variables of every
    instance from zero: it costs at `[simp]`.
  `[waits]` How the list is read (ruling R4; the runs of `D/review_1/defense_isabelle-facts-4`; the form is that
  of `CONCEPT_ATTRIBUTE_PLAN.md` 2.3):
  - It is read by running it once, with nothing visible, on the instance that the rule gives at its own trigger
    premise: in the body of a proof, the premise's variables fixed, with their types, the premise
    assumed and discharged without lifting (`Variable.set_body`, `Thm.assume_hyps`, `Drule.compose`;
    `code_review/ruling.md` C18; body li1 of the package). So the assumptions of the trigger premise
    are no premises of that instance, as at an application (4.3), and an inner `template` is read on
    the instance as it stands, at the theory, in a locale and in a proof alike. Each source goes through the step that
    `Attrib.partial_evaluation` itself makes (`Token.init_assignable`, apply, `Token.closure`), and every
    source is kept, those of rule attributes too; then its terms and types get the rule's variables
    back (above). A list whose sources are already checked is taken as it
    stands, so interpretations and later applications do not read it again.
    - Not taken (the package that `D/code_review` read): the premise assumed in a context that still
      counts as a local theory, and resolved into the rule by `RSN`. The assumptions of the trigger
      premise then came back as premises of the instance, so that `[OF pc]` behind such a premise was
      refused ("OF: no unifiers") and `[simp]` at `(⋀f. P f ⟹ Q (f c0)) ⟹ R (Suc 0)` was "RSN: multiple
      unifiers"; and an inner `template` took the assumed premise for an assumption of a block and read
      its own list at a wrong instance.
  - An error while the list is read is an error of the attribute's text (3.1): it is raised where the list is
    read, in any context, and the declaring command fails (`standin_findings_fable.md` A 2; section 12 item
    39). Such errors are an attribute name that does not exist, an argument that does not read (an undefined
    fact) and a list that cannot work on the rule's own instance (`where x = c` for a variable that the
    trigger premise fixes; `OF sc` where no premise fits).
    - Every exception that an attribute raises there, an interrupt apart, is this error (`abs_def` at a
      rule that is no equation raises `TERM`), and its text names the instance on which the list ran,
      since what an attribute says is about that instance: `[where x = 0]` on `P x ⟹ S x y` says "No such
      variable in theorem: "?x"" of the instance `S x ?y`. A `THM` gives its message alone, so that
      "OF: no unifiers" stays one line (`code_review/ruling.md` C21; bodies t1 and li1 of the package).
      The text is in section 12 item 13.
    - It is not under the one rule for the errors of a declaration (3.1). That rule is for the checks of the
      theorem, which Isabelle repeats on forms that the user did not write. The list is read once (his
      decision of 2026-12-22, above), at the first application in which the rule passes its checks, and that
      application belongs to the command in which the user wrote the list. An interpretation, an activation
      and an included bundle get the list with its sources checked and do not read it. So this error, too,
      comes only where the user writes the declaration.
    - It cannot be put off to the really visible application with Isabelle's sources. They keep what the
      first reading assigned, so a list that failed silently is taken as checked by every later application,
      and the rule is registered with it (run x1 of `D/joined_standin`: `[where x = 0]`, `[OF sc]`,
      `[THEN sc]`, `[OF nofact]`, `[where z = 0]` all accepted). With the sources reset after a failure, no
      later application can read them (`Undefined attribute: "OF"`, run p2 of `D/joined_standin/decide`).
    - Known with it: a bundle whose rule has a wrong list is an error at the bundle's definition (the rule's
      own checks stay silent in a bundle, 3.1). For a `lemma` in an unnamed block Isabelle reads the attribute
      text again at the theory (below), so a list that names a fact of the block is "Undefined fact" at that
      lemma, as for every attribute. `lemmas` and `declare` read the list once; there a fact that rests on
      the block's assumptions or fixed variables is the error of 3.1, since the theory's copy gets the list
      as read in the block (`standin_3_findings_fable.md` C 2).
    - Run p2, on the same texts: raised where read, all six wrong lists fail at the command
      (`FAILS: template: the attribute list: OF: no unifiers`) and the right one passes. Under the one rule a
      bundle with `[OF nofact]` is silent at its definition and `include` registers the rule with that list;
      under the one rule with the sources reset, a `lemma` in a block with `[template on "A x" [OF pos]]` is
      accepted and after `end` the theory has no rule, silently.
    - Not checked: `specification`; the assumption of a concept's header; PIDE.
  - Accepted with it: a list that fits only some instances (`THEN rc` with `rc: Q c ⟹ …`) is refused at the
    declaration. The user narrows the rule first: `declare r [of c, template [OF sc, THEN rc, simp]]` (run).
  - `of` and `where`. Isabelle has them twice. Pure's keep their terms as text and read it again wherever
    they are applied. Those of `HOL-Eisbach.Eisbach`, which stand for Pure's in every theory that
    imports it, read once and keep the terms as values. In a list Eisbach's get the values of each
    instance as every term of the list does (above; body iv3): `[template [where y = "f x"]]` gives
    `S d (f d)` at `P d`, and `where y = "g x z"` in a locale gives `S c (g c 5)` at an interpretation.
    Pure's cannot get them: the text is read at the instance, where a variable of the rule, of a locale
    or of a block is another variable or none. With a term without such a variable they work
    (`where y = "f c"`). With one, the command that hands the fact over fails ("Malformed global fact …
    Illegal fixed variable"), for a variable of a locale the `interpretation` does, and in a proof the
    instance has a free variable that nothing fixes (runs W1, W4 and W8 of body ivp in
    `D/list_terms/v2/explore`; lt0 of `D/list_terms`).
    `[owner]` Nothing is checked for them and nothing is refused; the package does not import Eisbach.
    2026-12-28 02:24:24:「第 18 条 这是 Isabelle 自带的 of 和 where 的问题，我建议不予考虑，A. 不检查」
    (A, of the ways put to him: nothing is checked).
    Before `template` they act once, on the rule: `[of _ a, template [simp]]`, and
    `[of x "f x" for x, template [simp]]` for a term of the rule's own variables (run rf1 W1 to W5 of
    `D/list_terms/v2/refusal`). Facts, as in `OF foo` or `simplified foo`, are carried, with the one
    limit and its check of 3.1 ("a fact named in the list, and a term or type that the list carries").
    Not taken: Pure's two an error where the list is read, at any depth, by their full names, with the
    ways out in its text (`refusal.diff` there; `code_review/ruling.md` C11); the package importing
    `HOL-Eisbach.Eisbach`, which would change the two attributes for every theory on it, outside lists
    too.
  - Reused from the reader of an attribute list (`list_of`) in B2's uncommitted `concept_import.ML`: its
    first test and its checking of the sources. That reader's refusal of an attribute that changes the
    theorem stays with `concept_export`; the reader here refuses nothing by kind (about 15 lines in the run).
  `[waits]` The list as written is part of what identifies a rule: the same theorem declared with another list
  is a further rule, and both are applied (section 8; `review_decide_declaring_fable.md` R28).
- `[owner]` A chain rule is declared with an attribute of its own, `template_chain`. The distance 0 (section 6)
  is written `template_chain!`; the qualifier (section 7) is written at `template_chain`. 2026-12-26 09:02:38:
  「赞同 改成 template_chain，距离 0 写成 `template_chain!`」「赞同 qualifier 写在 template_chain」.
  - It takes a pattern and a list as `template` does: `[template_chain! add on "ring_hom _ _ _" [simp]]`.
    `!` is parsed as at `intro!` (`Args.bang`).
  - `[owner]` A chain rule hands on the theorem as it comes out of its attribute list, the one that is named
    and declared, not the instance as `RS` gave it. 2026-12-26 09:47:06:「第3问赞同」.
  - `[owner]` Whether `apply_templates` in the list of a `template` is read as a chain is left to B3.
    2026-12-26 09:36:32:「不能依旧用当时的特殊处理把这里的 apply_templates 识别为 template_chain 吗？ /
    不过我不反对保留 template_chain，只是此时 `[template [apply_templates]]` 要报错。这个问题交给你自决了」.
    Taken: `template_chain` stays the one way to declare a chain rule; `apply_templates` written in the list
    of a `template` is an error, raised where the rule is declared (the declaration reads its list). The text
    of that error is his wording, 2026-12-26 09:40:35:

        The attribute "apply_templates" cannot be used in "template"; use "template_chain" to declare a chain rule

    `[waits]` (B3's, under his leave of 2026-12-27 07:15:53, section 12 item 13; `code_review/ruling.md`
    C33; `review_points_fable.md` 3; body d1 of the package, c1 9a to 9d) His text is for the list of a
    `template`. In the list of a `template_chain`, with or without `!`, the error is

        The attribute "apply_templates" cannot be used in "template_chain"; a chain rule does not need it

    At a deeper nesting the text is that of the attribute in whose list `apply_templates` stands, not
    of the outermost: `[template [template_chain [apply_templates]]]` gives this text, and
    `[template_chain [template [apply_templates]]]` gives his.
    Not taken: his text at `template_chain` too, which sends the user to the attribute that he has
    written; "the instances of a chain rule are handed on without it", with a word that he has not
    approved as a word (section 2); the first half alone, which does not say that nothing is lost.
  - `[owner]` `template` and `template_chain` may be written in the list of a rule. They are there what they
    are everywhere: when the list is applied to an instance, the instance is registered as a template rule,
    or as a chain rule, of the context in which the list runs, with the inner list as its list. Nothing is
    built for it. `template_chain!` in a list is an error at the outer declaration. 2026-12-26 15:42:37:
    「第 5 点建议还是允许吧」 (point 5: this).
    `[owner]` The text of that error. 2026-12-26 16:06:54:「6. 批准」; the square brackets are his on purpose,
    2026-12-26 15:59:57:「6. 我是故意用中括号取代引号的，这样更清晰」:

        The attribute "template_chain!" cannot be used in "template"; use [template_chain!] directly and do not put it into the [template]

    `[waits]` (B3's) Where the outer attribute is `template_chain`, its name is printed in both places where
    this text has `template`. At a deeper nesting it is the attribute in whose list `template_chain!` stands,
    not the outermost: `[template [template_chain [template_chain!]]]` prints `template_chain`
    (`standin_2_findings_fable.md` C 11, a proposal for his text; section 12 item 38).
    `[waits]` The points below are the report's (`review_decide_declaring_fable.md` R9; run c1 of
    `D/review_1/decide_declaring`, with nested sources on stand-in attributes; runs w2 of
    `D/review_1/walk-limits` and d2 of `D/review_1/defense_walk-limits-4`, read; section 12 item 3):
    - In a proof the instance is a rule of that context from then on and meets the facts handed over after it.
      On a theory its registration completes as every registration there does. What a chain rule made by a list
      hands on is a next level under the limit; under the default form of the command it is recorded as handed
      on and not opened.
    - Its checks are made at each instance, where the list runs in a context that is not visible: an instance
      that fails them is silently no rule (3.1).
    - The error for `template_chain!` in a list is raised where the outer rule is declared, at any depth of
      lists, as `apply_templates` in a list is. The parser of `template` and `template_chain` reads its list
      and parses the package's own attributes in it with its own parser. The text of the error is his
      (above).
    - So every rule with `!` comes from a declaration of the user's or from `add_rule`: the rules with `!` of a
      context do not grow with a walk, and the guard of section 6 bounds what comes in at distance 0. A rule
      with `!` made by a list would be a new rule at every opened argument, never yet on the chain:
      `comp [template [template_chain!]]` at two facts `hom G0 G0 _` did not end (w2: 193,174 instances when
      stopped), where the same list without `!` stops at the limit after 111 instances.
    - Contract of `add_rule`: a list given from ML holds neither `apply_templates` nor `template_chain!`
      (the whole contract: section 8).
    - What it gives: the instance of two facts (`one_trigger_premise_fable.md` §6 item 2;
      `standin_findings_fable.md` A 7). `comp [template [template [simp]]]` gives `hom A C (g ∘ f)` for `hf`
      and `hg`: on a theory in both orders, in one command or in two (runs d1 and p4 of
      `D/joined_standin/decide`; the command writes the record before the note, section 6). In a proof, in a
      block with fixed variables or assumptions and in a named locale it is made only for facts that arrive
      in that order, since nothing completes there; the command written again makes what is lacking (run
      p8). The example shows the mechanism only: by his point below, composition is not to be declared a
      template rule.
    - Known (`standin_findings_fable.md` C 2; run d1): an instance of a rule that a list made is named
      `K.[…].t` with the first instance's whole name as optional segments; it takes the short form `K.t` and
      can leave the instance of the outer rule at `K` without a name that reads it. After `hf` and `hg` the
      composite is bound `E.hg.E.hf.E.comp`; its short forms take `hg.comp` and the full name `E.hg.E.comp`,
      so `hg`'s own instance of `comp` reads by no name. Nothing is built for it.
    - In a block with assumptions an inner `template` is written with a pattern for the instance's own
      premise; without one it takes the block's first assumption (3.1), and the instance of two facts is
      then never made (`standin_findings_fable.md` C 3; run p8: with `[template [template on "hom _ C g"
      [simp]]]` it is made). A list that fails for lack of that pattern (`[template on "P _" [template
      [OF sc]]]`) is not refused at the declaration, where the inner list is read on the instance as it
      stands (above); it is the warning of an attribute list at the instance (4.1 step 9;
      `code_review/ruling.md` C18).
    - Known, in a block of a concept (`standin_2_findings_fable.md` C 16): in the walk of the command the list
      registers the instance as it stands there, a rule of the walk's context alone; the command's note
      registers its stored form at the theory and at every level of the block, through concept's `notes`
      (3.1). The two have different keys, so the completion that the registration on the theory makes can make
      an instance of that rule a second time. It binds no name, since the name given under the fact has this
      very theorem, and its list is applied a second time. Nothing is built for it (his 2026-12-26 15:42:37).
      Run b1 L of `D/joined_standin_2/decide`: in four texts the same four theorems under the same names, and
      in three of them 7 instances made in place of 6.
    - Known: a rule with `template_chain` in its list, at maps that compose without end, runs to the limit in a
      proof, with the stop said, and is the error of the saturated form. It makes a rule of every instance it
      opens.
  - `[owner]` Which rules are not to be template rules: a rule whose conclusion is a fact of a predicate, such
    as composition, `hom A B f ⟹ hom B C g ⟹ hom A C (g ∘ f)`, is not to be declared a template rule.
    2026-12-26 15:42:37:
    「我感觉它不应该是 template，不然在一个有 3 个 hom 的 context 下可能会有 6 个 hom 出来，会爆炸对吗」.
    `[waits]` Beside it (B3's): such a rule is a backward rule (`[intro]`), used where a goal asks for the
    composite. The laws of `g ∘ f` need no instance of it, since `comp_apply` is a simp rule. Of the three
    kinds that section 11 lists as lost with one trigger premise (composition, the closure of a transitive
    relation, restriction along a tower) each has a fact of a predicate as its conclusion.
- `[owner]` The pattern is written after the word `on`, at `template` and at `template_chain`:
  `[template on "pattern"]`, `[template_chain! add on "…" [simp]]`. 2026-12-26 09:30:41:「2. 确认」.
  `[waits]` With it (run n3 of `D/command_name`, parsing only): a term that follows without `on` is refused, so
  the qualifier and the pattern are told apart; `on` and `del` as a qualifier are written in quotes
  (`[template_chain "del"]`). A qualifier is a name made of identifiers, read with its position
  (`Parse.binding`, `Long_Name.is_identifier`); a text in quotes that is none is no qualifier, so a
  pattern without `on` is refused also where no qualifier stands in front, and no qualifier gives a name
  that cannot be written (`code_review/ruling.md` C22; body nq1 of the package).
  `template_chain del` is the deletion (section 8), and `[template_chain! del]` is
  Isabelle's syntax error, as `[intro! del]` is (`review_2/ruling.md` S16; key-3; runs of
  `D/review_2/defense_key-3`).
- Known (`pattern_reading_fable.md` §1 E, run a9): for a `lemma` in a stock unnamed context Isabelle reads the whole
  attribute text again in the theory, so a list there cannot name a fact or a fixed variable of the context
  (`[simplified pos]` fails with "Undefined fact"); with `lemmas` and `declare`, and in a block of a concept, the
  list is read once, but the theory's copy of an unnamed block gets it as read in the block, so a fact that
  rests on the block is an error there too (3.1; `standin_3_findings_fable.md` C 2); such a rule is written
  by `notes` in a header, or in a locale. It is Isabelle's limit for every attribute.
- Cost: `simplified` runs the simplifier once per instance, and its result depends on the context of the application.

### 3.3 Template dest rules, and the checks

- `[owner]` `apply_templates` first takes the argument apart, by a general mechanism as mksimps has one: a table from a connective
  to the theorems that open it, covering `∧`, `∀`, `Ball` and what a user registers with `template_argument_dest`.
  And a trigger premise must be atomic: no dest rule, the users' included, opens it; else an error at the declaration of the rule
  (as design B 28, sentence 5, for `[concept_extraction]`).
  14:46:35「apply_template 遇到合取要拆开，要类似 mksimps 有一个通用的拆分机制去涵盖 HOL.All, Ball 以及用户可能的别的 connective /
  且需要检查，trigger premises 必须是原子的，不可被这些拆解（包括 user 拆解）拆开」.
- `[waits]` The table and the dest step (`dest_table_index_fable.md` §1, §2; prototype `dest_table_index/p_proto.ML`,
  runs t1, t7, t8 on the stock tree):
  - The table is `Thm.item_net_elim`: theorems indexed by their first premise (`Thm.major_prem_of`), kept and
    merged as `Calculation` keeps its `trans` rules (`calculation.ML` 33–39, 98–102). The connective of a dest rule
    is the constant at the head of its first premise. A theorem without a premise is no dest rule (an error).
  - One dest step on a fact applies each dest rule whose first premise matches the fact's conclusion, in the
    order of declaration, by `RS` with the fact's variables fixed; a rule that `RS` refuses is passed over. The
    results replace the fact; a fact that no rule applies to is a part. This is in place of `mk_atomize`'s "all
    rules of the constant or none", and rewords the sentence of the guard below that he approved.
  - The taking apart is the recursion of `Simpdata.mk_atomize` (`HOL/Tools/simpdata.ML` 105–123) over the results,
    with the depth. On the default rules it gives what `mk_atomize` gives (19 facts, t1 D1).
  - The default rules are declared with the attribute in the package's theory: `conjunct1`, `conjunct2`, `spec`,
    `mp`, `bspec`.
  - Why not a table by head constant with all or none: with the users' rules `IntD1`, `IntD2`, `SigmaD1`,
    `SigmaD2`, `CollectD`, all of the constant `Set.member`, nothing is opened any more (`an ∈ Sn ∩ Sn2` stays
    whole, t1 D2); and removing a rule can then start a loop (t1 D9). A fact that needs no step costs by the net
    0.18 µs where it is ground and 0.32–0.46 µs where it has a variable; by head constant, where a user's rule
    has that constant, 0.22–0.25 or 0.93–0.95 µs for the ground fact and 11–12 µs for the one with a variable
    (`dest_table_index_fable.md` §1.3 (b)).
  - `template_argument_dest del` removes a dest rule from the table of the context (`Attrib.add_del`,
    `Item_Net.remove`, as `trans del`). Nothing is checked and nothing is said, also where the rule is not in the
    table. It is the way out where a merge of theories made two rules go round (t1 D7); the template rules that
    the dest rule had disabled work again. It does not survive a later merge with a theory that has the rule
    (read, not run). On a theory it is a change of the table like any other, and the opened arguments of the
    theory are completed for it (section 5, "A change of the table of dest rules"; ruling R24); where the
    rule is not in the table, the table is as it was and nothing is completed (`impl_decide_2a_fable.md`
    D 5).
  - A dest rule declared in a locale applies inside it; at an interpretation its instance enters the theory's
    table through the same registration (t7 M5, t8).
  - A dest rule declared in an unnamed context whose export adds premises in front is an error at its
    command, and its warning is computed on the exported form too (3.1, the second check;
    `review_2/ruling.md` S19; declaring-1).
  - In a block of a concept the package sees the stored form, so a lemma of the block registered as a dest
    rule opens the block's axiom: such a lemma is stated at theory level. `declare` of a theorem that exists
    already works in the block, since concept stores a theorem without hypotheses as it is. No check is
    added (`review_2/ruling.md` S19; concept's `Global_Facts.existing`, `export_thm` and `notes` read, nothing
    run on concept's tree; section 13).
  Defaults as `[simp]` has them: `∧`, `∀`, `⟶`, `Ball`.
  - `[owner]` `⟶` and `Ball` stay among the defaults. 2026-12-25 06:29:47:
    「我认为默认拆解规则里还是有必要放 ⟶ 和 Ball 的」.
    A part with premises that they give (`∀i∈I. hom (G i) K (f i)` gives `?i ∈ I ⟹ hom (G ?i) K (f ?i)`) is taken by a
    rule whose trigger premise has assumptions that close them (`⋀i. i ∈ ?I ⟹ hom (?G i) ?K (?f i)`) and is skipped at
    every other (R1).
  - `mk_atomize` recurses without a measure, so a user's dest rule whose result it opens again (`?s = ?t ⟹ ?t = ?s`) does
    not end (run: with `sym` in the table it runs until stopped); "each step removes a connective" holds for the default
    entries only.
  - `[owner]` The guard (`dest_limit_fable.md`), with the name of its option.
    2026-12-25 03:21:47, on the design and on the name:「1. 这个设计可以」「2. 可以」.
    - A limit on the depth: the number of dest steps from the argument to the fact at hand, on one branch (one dest step
      applies all dest rules of the connective at the head). Default 100, a configuration option,
      `template_argument_dest_limit`. 101 conjuncts nested to one side pass, 102 do not.
    - Also at the registration of a dest rule: the rule itself is taken apart with the table that has it; reaching the
      limit there is an error and registers nothing. This alone misses a rule that goes round only on an instance
      (`R c0 ?y ⟹ R ?y c0` on `R c0 c0`) and two rules that meet by a merge of theories.
    - `Simpdata.mk_atomize` has no place for a depth, so the package has its own copy of those 12 lines with the depth as an
      argument of the recursion. Cost of the depth: not measurable (29.1 against 29.5 µs for `∀x∈S. A x ⟶ B x a ∧ Q x`).
    - Not taken: a count of steps over the whole fact (40 conjuncts `∀x∈S. A x ⟶ B x i` are 119 steps at depth 41); a test
      for a repeated proposition (misses rules that grow).
    - `[owner]` Not covered: a rule that doubles the fact at each step. The steps are bounded, their cost is
      not (on the prototype of `dest_limit_fable.md` depth 20 takes 0.19 s, 24 takes 3.0 s, 26 takes
      11.9 s). No size bound is added. 2026-12-25 04:28:11:
      「接受 dest 防护不管"每步翻倍"的 rule」.
      With the test at registration (the next point) a rule that doubles as written or as exported
      (`Q ?x ⟹ Q (pr2 ?x ?x)`) is an error at its command. Not covered stays a rule that goes round and
      doubles on an instance alone (`R3 x x y ⟹ R3 c0 x (pr2 y y)`), at an application: the rule is
      registered, and at a fact that it fits (`R3 c0 c0 c1`) the taking apart doubles the fact at each
      dest step up to the limit, and only then comes the guard's warning.
      - `[waits]` What the doubling costs by the depth, on the package, for a taking apart that runs to
        the limit (run a1 of `D/impl_decide_2a/work`, with `Q ?x ⟹ Q (pr2 ?x ?x)`; CPU, load 3–6): 0.4 s
        at 16, 7.8 s at 20, 32 s at 22, 69 s at 23, with a heap of 1.9 GiB at 22 and 4.0 GiB at 23. So at
        the default limit such an application does not return and runs the prover out of memory within
        minutes (inferred). Run at an application: the `R3` rule at `R3 c0 c0 c1` at the limit 3, which
        gives the guard's warning and no instance (the body a1 of the package's `tests/`, O5).
    - `[owner]` The test at registration ends, with an error at once and at any limit, as soon as the rule
      under registration itself opens a part of its own result (`impl_decide_2a_fable.md` A 1). The limit
      on the depth stays for a loop among rules already in the table. So a rule that doubles the fact at
      each step, as written or in its exported form, is this error at its command; of his point "Not
      covered" above there stays a rule that goes round and doubles on an instance alone
      (`R3 x x y ⟹ R3 c0 x (pr2 y y)`), at an application. The figures, why the test is exact and what
      is not checked: the next two points. The text, one form, approved word for word:

          The template dest rule
            "?s = ?t ⟹ ?t = ?s"
          is not registered: it opens its own result, so taking a fact apart with it does not end

      2026-12-27 03:06:47, on the check and on the text:「采纳这条检查，文案批准」.
    - `[waits]` What the test gives (`impl_check_q1_opus.md`, on the package: the body a1 of its `tests/`,
      cases O1 to O7, with the bodies g2 and s19; the decision's run a1b of `D/impl_decide_2a/work`):
      - Refused, each with the approved text and its own proposition, at the default limit and at the
        limit 1: `sym`, `conjI`, `Q ?x ⟹ Q (Suc ?x)`, `Q ?x ⟹ Q (pr2 ?x ?x)`; of two rules that go round
        together (`Q ?x ⟹ C1 ?x`, `C1 ?x ⟹ Q ?x`) and of two that double together
        (`Q ?x ⟹ A (pr2 ?x ?x)`, `A ?x ⟹ Q ?x`) the second, in both orders (O1).
      - Registered at the default limit: the five default rules, `IntD1`, `IntD2`, `Q (Suc ?x) ⟹ Q ?x`,
        `R c0 ?y ⟹ R ?y c0` and `R3 ?x ?x ?y ⟹ R3 c0 ?x (pr2 ?y ?y)` (O4).
      - The exported form (the checks are made a second time on it, 3.1; `impl_decide_2a_fable.md` A 1).
        A rule that ends as written in a block and opens its own result as exported is this error at its
        command, printed with the exported proposition, which the user did not write.
        `lemma l [template_argument_dest]: "mem x G ⟹ mem x (prd G G) ∧ grp G"` in `context fixes G`
        prints `"mem ?x ?G ⟹ mem ?x (prd ?G ?G) ∧ grp ?G"`, and nothing is on the theory after `end` (O2;
        g2, E8). A rule whose exported form goes round without growing (`R c y ⟹ R y c` in
        `context fixes c`; g2, E4) is an error at its command likewise. Such a rule is accepted where
        the variable stays fixed: in a locale, and by `notes [template_argument_dest] = …` in the header
        of the block.
      - Where the limit comes first. At each dest step the test asks for the rule's own result before
        it asks for the limit, but the limit can be reached on the way to that result. A rule that opens
        its own result only deeper than the limit is the guard's error at registration, the limit's
        (section 12 item 13), and not this one:
        `A ?x ⟹ B ?x ∧ (∀y. R ?x y ⟶ A y ∧ B y)`, whose own result lies four default dest steps deep,
        is this error at the limit 100 and the limit's at the limit 1 (O7). It is an error and registers
        nothing either way.
      - A loop among rules already in the table is left to the limit. With `Q ?x ⟹ C1 ?x` and
        `C1 ?x ⟹ Q ?x` brought together by a merge, `B ?x ⟹ Q ?x` is the limit's error, at the limits
        100 and 1, and is registered after the `del` of one of the two (O6). Known, inferred and not
        run: where a merge brings together two rules that double together, the registration of a third
        rule that leads to them runs to the limit, at the cost of the doubling (his point "Not covered").
      - In a bundle a rule that the test refuses is silently no rule, as every wrong rule there (3.1):
        the bundle is accepted, and `unbundle` on a theory says nothing and leaves no rule (O3).
      - Why the test is exact (inferred): a dest rule matches one way with the fact's variables fixed, so
        what matches a fact matches every instance of it, and all matching rules are applied. Not
        checked: a higher-order rule that `RS` refuses on an instance and not on the general fact.
      - Not taken: a size bound (his point "Not covered"); no test on the exported form, with which the
        theory's own application of the attribute takes the exported rule apart in the same command all
        the same (run a1c of `D/impl_decide_2a/work`).
    - `[waits]` Cost of the test at each application that Isabelle makes of the attribute
      (`impl_check_q1_opus.md`; CPU, µs, the least of 50 at a load of 5.6–5.7, at the limit 100; between
      runs the figures moved by up to about 2.5 times). The taking apart alone and, in parentheses, the
      whole attribute in a visible proof context with the error's text: 2–4 (6–8) for a rule that is
      registered (the default rules, `IntD1`, `IntD2`, `Q (Suc ?x) ⟹ Q ?x`, `R c0 ?y ⟹ R ?y c0`, the
      `R3` rule); 12–24 (49–68) to the error for `sym`, `conjI`, `Q ?x ⟹ Q (Suc ?x)`,
      `Q ?x ⟹ Q (pr2 ?x ?x)` and the second of two rules that go round or double together; 51 (141) for
      the exported `mem` rule; 181 (451) for the rule of O7.
  - `[owner]` Where the limit is reached at an application: a warning, and the argument is dropped
    (`dest_limit_warning_fable.md`). 2026-12-25 03:31:54:
    「dest 防护到上限时报 warning 并丢弃，所有 caller 都如此；AoA 下 AI agent 看不到这条 warning，接受」.
    - At every caller, by hand included, and for what a chain rule hands on: the taking apart stops at once, no part of
      the argument is tried on any rule, the command goes on.
      `[owner]` Nothing is entered in the record of step 10. 2026-12-25 11:07:31, on this and on the cost
      below:「同意」.
      `[waits]` What the record has of an argument opened before stays, with its instances and names. Of a
      hand-over that is dropped and was never opened, the name given and the N of `(limit N)` are not kept
      either. Below a saturated fact a dropped argument leaves the fact not whole, with the guard's warning
      and no error; the command written again makes it whole (`impl_decide_2a_fable.md` A 2; run g3 10, 10a
      and 10b of `D/impl_decide_2a/work`). What takes a dropped argument up again: section 5, "What is left".
    - It warns also when automatic (R1 and several unifiers are silent there: they are ordinary events, this is not).
    - Its reasons: it is the package's own rule (4.2: no refusal of an argument is an error); an automatic application was
      not asked for at that fact; the work stays bounded; the test at registration, which stays an error, catches the
      rules that go round in general.
    - The consequence, accepted by him: under AoA nobody in the conversation sees the warning. Minilang's
      reporter passes its own messages to the AI agent (`contrib/Isa-Mini/library/proof.ML` 855–859: four
      kinds and `Internal of exn`, which the packer of `Agent/agent_server.ML` 442–534 turns into about
      twenty more) and no Isabelle warning: nothing in Isa-Mini reads the warning channel
      (`decide_texts_fable.md` A, read). So for such a fact the agent gets no instances and is not told. To
      have it seen there is a change of Minilang.
    - `[owner]` Accepted with it: while a table at fault stays, each fact with that head costs the steps up to the
      limit (0.35–1.7 ms) and a warning.
      - Measured on the package, with `sym` in the table: 2–3 ms (`impl_decide_2a_fable.md` D 7, run a1).
- `[waits]` The atomic check (`dest_table_index_fable.md` §3; runs t2, t6 M4, t9): a trigger premise is atomic if no
  dest rule opens it when it is taken as a fact, its parameters as variables and its assumptions as premises
  (`Variable.gen_all`, as `Simpdata.mksimps` takes a premise). So the check reads its conclusion, and a dest rule
  opens it where the rule's first premise matches that conclusion (one-way: `?x ∈ ?A` stays atomic with `IntD1`
  registered). Its assumptions are not looked at: a dest step leaves the premises of an argument as they are, so
  they meet the assumptions unopened (with `IntD1`, `IntD2` registered, a rule whose assumption is
  `i ∈ ?II ∩ ?JJ` is applied to `∀i∈I∩J. hom (G i) K (f i)`, t2 A4). A rule with a trigger premise whose
  conclusion a dest rule opens is applied to no part (t9). Cost of the check at a declaration: 12–48 µs.
- `[owner]` A dest rule registered after a template rule whose trigger premise it opens gives a warning, not an error: those rules
  are disabled for good in the contexts that have the dest rule. A merge of two theories is not checked.
  15:00:04「此时报警应该就够了？说明这些 rules 将被具有此 dest rule 的 context 下被永久禁用」;「赞同两个 theory 合并时不查」.
- `[waits]` `template_argument_dest` may be written in the list of a rule (`impl_decide_2a_fable.md` D 3; run b
  D1 and D1' of `D/impl_decide_2a/work`). It is there what it is everywhere: the instance is registered as a
  dest rule of the context in which the list runs. Its checks are made at each instance, in a context that
  is not visible: an instance that fails them is silently no rule, and the warning for template rules that
  it disables is not given. On a theory the change of the table is completed when the walk has ended
  (section 5). Nothing is built for it: the reader of a list refuses nothing by kind (3.2).
  - The runs. On a theory `declare mk [template [template_argument_dest]]`, then the command: 2 instances,
    the instance itself and `M a0 Sa` by the completion, and the table has `?y ∈ Sa ∩ Tb ⟹ ?y ∈ Sa`. In a
    proof the fact handed over after it is taken apart by it.
  - Not run: such a list by the command in a block or in a locale.

## 4. Applying templates to an argument

This section is one step of the walk (section 6): the opening of one argument. Each step below carries its status.
The order at one application of a rule to an argument is that of `assumption_and_solvers_fable.md` 5: R2; `RS`
with the step of 4.3; R1; R3.
`[owner]` It is the Fable agent's to decide and goes through the review of the plan. 2026-12-25 11:05:20:
「这个交给 Fable agent 自决，但我看了一下应该没啥问题，最后要过方案评审」.
Of it, R3 after the step is `[owner]` (4.2, (c)).
The bound on one instance (section 6) stands in that order before `RS`: at every rule the size of the instance
is probed before `RS`, and the probe's answer decides whether `RS` is called (step 3).
Then, on the instance: the values for the terms and types of its attribute list (`[waits]`, 3.2); the
post-processing hooks (`[owner]`, step 6); the look-up of the propositions that the
rule has given (section 6); where another instance is about to be made, the question of the loop detection
(section 6); the name; the attribute list (step 9).

### 4.1 The steps

1. **Taking apart** (3.3). Each part is an argument of the steps below.
   - `[owner]` A rule is applied to an argument with premises only where its trigger premise's own assumptions close
     all of them (4.3). So no instance carries a premise that an argument brought, except as the value of a
     variable of the rule: where an assumption of the trigger premise is a variable, the rule itself takes
     the argument's premise (`[waits]`, `impl_decide_2c_fable.md` A 5; 4.3). Elsewhere the rule is not applied
     (R1, 4.2); what is then said is by the form of the attribute (below). 2026-12-25 06:16:43 and 06:29:47:
     「我认为需要引入一个简化：argument 必须是无假设的」
     「赞同这个例外 argument 的假设只有在被 trigger premise 自己的假设全部关掉时才允许。那这样的话，我赞同第一问改为不报错而是不出声地跳过」.
     - It is Isabelle's own way: `interpretation` and `interpret` take terms and prove the instantiated specification
       in the current context; a condition stands in the context or is another locale (`sublocale`), never a premise
       of what is given; free variables of the terms become schematic (`Isar_Ref/Spec.thy` 712, 743–776).
     - It is his ruling of 2026-12-21 13:48:02 for `[concept_attribute]` (`CONCEPT_ATTRIBUTE_PLAN.md` L1), with the one
       exception; the ruling of 2026-12-24 15:00:04 between the two is in section 11.
     - Lost: a fact with a condition stated at theory level gives no instance (`0 < ?n ⟹ group (Zmod ?n)`). In a proof
       the condition stands in the context (`assume "0 < n"`, then `have "group (Zmod n)"`).
   - `[owner]` The attribute has two forms: `apply_templates` raises an error at such an argument, `apply_templates?`
     skips it without a word. Minilang and concept's table hand every fact over, with `apply_templates?`.
     2026-12-25 06:34:48, 06:35:10 and 06:35:21:
     「赞同出声」「甚至我们可以有 `[apply_templates]` 报错版和 `[apply_templates?]` 静默版」
     「建议始终交但用 `[apply_templates?]`」
     「建议敲定 `[apply_templates?]` 为设计」.
   - `[owner]` What each form does exactly (`two_forms_fable.md`; run on a stand-in, shared and stock tree alike).
     2026-12-25 08:05:33, on its points 1–3, 5–7 and 11:「赞同」「好」; on a fact to which no rule is applied:
     「建议此时只是 warning」.
     - One distinction: "by hand" is the form `apply_templates`, "automatic" the form `apply_templates?`, whoever
       writes it. R3 and the passing over of a fact that is itself an instance go with `?`.
     - `apply_templates` raises one error, about the fact: a part of it has a premise and no rule is applied to it.
       It is raised once, after all parts are tried, lists every refused part, and leaves nothing of the command.
       A part that makes an instance at one rule and is not closed at another is no error. Adding a template rule
       can only remove the error.
     - `apply_templates` gives a warning where no rule is applied to any part of the fact, and a warning at
       several unifiers.
     - `apply_templates?` raises no error and gives only the warnings that both forms give: the dest limit (3.3),
       the bound on one instance, a walk that stops and a loop (section 6), an error in a hook (step 6) or in
       an attribute of the list (step 9).
     - `[waits]` Where the messages of the form by hand are given (`impl_decide_2c_fable.md` C; bodies rs4
       and z5 of `D/impl_decide_2c/work/d6`). They are the error for a part with a premise, "No template
       rule applies …" and the warning at several unifiers.
       - Given: at every hand-over by hand whose context is really visible. That is the attribute
         `apply_templates` in a proof, at the `assumes` of a goal and in the header of a block; and the
         command `template_instantiation` in both its forms, wherever it is written (a theory,
         `context begin … end`, a block with fixed variables or assumptions, a named locale, a block of a
         concept, an instance context). The command's context is its local theory, at theory level too.
       - They are about the fact handed over and the rules of now, at each such hand-over (the next
         point).
       - `[waits]` A fact of several theorems (`impl_decide_2c_d_fable.md`; body z7 of
         `D/impl_decide_2c/work/d6`, and s01 b4, on the package). Each theorem of a fact is a fact handed
         over of its own, as it has its own name `K_i` (section 7) and as Isabelle applies an attribute
         theorem by theorem. The messages of the form by hand are decided for each theorem, by the
         command as by the attribute.
         - A theorem to no part of which a rule is applied gives "No template rule applies …" with its
           own proposition, also where another theorem of the same fact gets instances. A theorem at
           which a rule is applied gives nothing. With `lemmas g = gu gp`, `gu: U a`, `gp: P a` and the
           rule `P ?x ⟹ Q ?x`: `template_instantiation g` makes `g_2.ra` and says
           "No template rule applies to the template argument "U a""; so does
           `note g [apply_templates]`, and so does `template_instantiation gu gp`.
         - Where no theorem has a rule, each gives its warning, in the order of the fact.
         - The error for a part with a premise is that of the first theorem that has such a part;
           nothing of the command is left.
         - The ways without the warning: hand over the theorem that is meant
           (`template_instantiation g(2)`); in a proof, `g [apply_templates?]`.
         - This is not the rule for parts: the parts of one theorem are the package's own taking apart
           and cannot be handed over one by one; the theorems of a fact can.
         - Not taken: nothing said for a theorem where another theorem of the same fact gets an
           instance. The attribute sees one theorem at a time and cannot do it. The command alone could:
           then `template_instantiation g` and `note g [apply_templates]` would differ, and so would
           `template_instantiation g` and `template_instantiation gu gp`.
       - Not given: in the automatic form, whoever writes it; by a completion (section 5); where the
         context is not really visible; at an argument below the fact handed over, in a walk by hand
         too; at a fact dropped at the dest limit, which has that warning alone (3.3).
       - So the command written before the rules gives the warning, and the rule declared later makes
         its instance by the completion without a word. `template_instantiation zh` with `zh: hom a` and
         no rule says "No template rule applies to the template argument "hom a"";
         `declare law [template]` after it makes `zh.law`; with the rule first nothing is said. A
         theory's instances do not depend on the order (section 5); what is said does. The error for a
         premise stands in the same order: `template_instantiation fam` before the rule that would close
         its premise is the error.
       - In a named locale and in a block with assumptions, where nothing is completed, the warning is
         the only notice that the command made nothing: the rule declared later makes nothing there, and
         the command written again makes the instance.
       - Not taken: the command silent where no rule applies. The form by hand would be two forms (his
         one distinction, above), and the same fact with the same rules would give a message by the
         attribute and none by the command.
       - Not taken: the command silent only where its fact is completed. A message would need the test
         of what the command's declaration carries (section 6).
     - `[waits]` At a fact that was opened before (ruling R18; the runs of
       `D/review_1/defense_user-semantics-8`; on the package `impl_decide_2c_fable.md` A 3, bodies rs4 and
       z3 of `D/impl_decide_2c/work/d6`): the error and the two warnings of the form by hand are decided at
       each hand-over by hand, from the fact and the rules of now, whatever the record says.
       - Before the step of the fact handed over, each rule that the index gives at a part is tried
         there, from the probe to R1, for the messages only: rules met and rules due alike, and nothing
         is made of it. Then the step applies the rules that are due.
       - A rule is applied to a part, for the messages, where it has a unifier there and R1 does not
         refuse it: an instance made or given before, several unifiers, a count above the bound (section
         6), an error in a hook or in the list.
       - So the same fact with the same rules gives the same message, whether the flag, an earlier use,
         a lower limit or another fact's walk opened it first, and a fact that an automatic application
         passed over silently still gives its error by hand. Nothing is stored for it.
       - Cost, at the fact itself and by hand only (run z3; CPU, least of 15, the least of three runs
         at a load of 4.8–5.5, the first of which gave about twice these times; the baseline is the same
         hand-over without the rules tried for the messages):

         | Hand-over by hand, 40 rules at the fact | With the rules tried for the messages, µs | Without (baseline), µs | Per rule, µs |
         |---|---|---|---|
         | a fact without premises, first time (40 instances made) | 1,420 | 1,251 | 4.2 |
         | the same fact again (nothing new) | 186 | 34 | 3.8 |
         | a family at trigger premises with an assumption, first time (40 instances) | 1,908 | 1,566 | 8.6 |
         | the same family again | 386 | 51 | 8.4 |

         One rule at one argument: the probe 1.1–2.1 µs, `RSN` 1.7–3.0 µs, with the `TERM` premise
         1.9–3.2 µs, all of it with the step and the values 3.7–8.4 µs.
     - `[waits]` With a way of fitting (section 8; `impl_decide_way_fable.md` 1; bodies wf1 B3 to B5 and
       wf4 Q1 of the package): for the messages of the form by hand a part and what the way gives at it
       are one. A rule that is applied to what the way gives at a part is applied to that part.
       - `hG: grp G0` with the one rule `mon ?M ⟹ WM ?M` makes `hG.wm` and says nothing. The family
         `fam: ?i ∈ I0 ⟹ grp (Gf ?i)` with that rule alone is the error; with a rule that closes its
         premise, at `grp` or through the way at `mon`, it makes that instance and says nothing,
         whatever another rule leaves.
       - The error for a premise lists the part, never what the way gives at it: "Your template
         argument" is the fact's own part, and the premise is the part's.
       - The warning at several unifiers prints what the way gives (`"mon (gm G0)"` for `hG`), as it
         prints the part and not the fact handed over (section 12 item 13): the proposition that has
         the unifiers with the trigger premise.
       - It keeps his two rules for the error (above): a part that makes an instance at one rule and is
         not closed at another is no error, and adding a template rule can only remove the error.
       - Not taken: only the part itself counts. `hG` would make `hG.wm` and say "No template rule
         applies …", and `fam` would be the error at a rule that closes its premise through the way
         (inferred).
       - Not taken: what the way gives judged as a part of its own. A part is resolved with a rule of
         the way only where a template rule has its conclusion (section 8), so `fam` with a rule that
         closes it at `grp` would become the error when `mon ?M ⟹ WM ?M` is declared (inferred): the
         choice that his point 3 on `two_forms_fable.md` §6 did not take.
     - The errors and warnings of the two forms are given only in a proof context that is really visible
       (`Context_Position.is_really_visible`, as the simplifier's warnings), since Isabelle applies an attribute
       written once several times: at the theory, at each activation of a locale, in a bundle.
       Not under this rule, since they are given on a theory or at the command: the error of the attribute
       where Isabelle applies it to a visible theory (section 6, 2026-12-26 09:28:29 and 11:58:28); the error
       and the warnings of `template_instantiation (saturated)` (section 6); `[waits]` what a completion
       says, which is given on the theory (section 5).
       `[waits]` An example (`open_ends_fable.md` §9 (c), run e8 of `D/open_ends` on the stock tree): for
       `lemma K [apply_templates]: …` of a theory, Isabelle's first application of the attribute is the
       partial evaluation of the attributes (`Attrib.partial_evaluation`, `Isar/attrib.ML` 331–376), made in a
       context that is visible and not really visible (`Context_Position.not_really`); the next is on the
       theory. Without the rule the BFS of the first application would give the messages of the form by hand
       (the error for a premise, "No template rule applies …") before the theory raises the error that says
       what to write (section 6). The other places where the BFS runs unseen are the activations of a stock
       named locale, an included bundle, and the evaluations that Isabelle makes and drops of an attribute
       written among the arguments of a method (accepted by him, 2026-12-26 15:28:07, section 6).
     - Callers: Minilang, AoA, concept's table and the flag's hook use `?`. What a chain rule hands on has the
       form of the application in which its instance is made.
     - Syntax: one attribute `apply_templates` with `?` as its argument, parsed by `Args.query` as `intro?` is;
       accepted wherever an attribute list is written (run s1). Not inside a method expression
       (`by (use K[apply_templates?] in simp)`), where `?` is a method combinator; `intro?` has the same limit.
     - The ML values of the two forms: `apply_templates` and `apply_templates_query`, after
       `Context_Rules.intro_query`. `[waits]` Each takes an optional limit and an optional name (section 6).
     - `[owner]` That `?` cannot be written inside a method expression is accepted; a declaration attribute such as
       `apply_templates?` has no place among a method's arguments. 2026-12-25 08:14:25:
       「不应该在 method 的 argument 中使用 `apply_templates?` 之类的 declarative attributes. 那就接受吧」.
       The cause is in how Isabelle collects the tokens of a method (`method.ML` 714–716, 739; `parse.ML` 449–464): the
       filter that keeps `?`, `+` and `|` out of a method's arguments holds inside brackets too, so the attribute's
       own parser is never reached.
     - `[owner]` The texts, approved word for word, 2026-12-25 08:14:25:「批准」. The error, for one argument with
       one premise:

           Conditional template instantiation is not allowed. Your template argument
             "0 < ?n ⟹ hom {?n} B g"
           contains a premise that cannot be discharged.

       For one argument with several premises its last line is `contains premises that cannot be discharged.`; for
       several arguments it reads `Your template arguments`, each argument on a line of its own, then
       `contain premises that cannot be discharged.`
       The warning for a fact to which no rule is applied, not taken apart and taken apart into several parts,
       approved word for word in this form, 2026-12-26 06:56:40:「赞同」:

           No template rule applies to the template argument
             "grp A"

           No template rule applies to any part of the template argument
             "grp A ∧ grp B"

       `[waits]` The warning for several unifiers is in section 12 item 13 (`impl_decide_2c_fable.md` C;
       `decide_texts_fable.md` B 10): `Failed to apply template rule "sev" to the following template
       argument`, the argument, `because the argument and the trigger premise of the rule have multiple
       unifiers`, with his form for a rule without a name.
2. **R2** (4.2), tested before the rule is applied.
3. **Applying a rule to an argument is standard `RS`** `[owner]`, of the argument into the trigger premise of the
   template rule: 2026-12-25 02:01:37「赞同填法是标准的 RS」.
   - `[owner]` The result, in his letters. The template rule is `(⋀xs. PT1 ⟹ … ⟹ PTm ⟹ trigger) ⟹ P1 ⟹ … ⟹ Pn ⟹ C`, the
     argument `PA1 ⟹ … ⟹ PAk ⟹ argument`; `RS` lifts the argument over `xs` and `PT1 … PTm`. 2026-12-25 02:40:21:
     「当 template 为 `(⋀xs. PT1 ==> ... PTm ==> trigger) ==> P1 ==> ... ==> Pn ==> C` 时候」
     「在 trigger 上作用 argument `PA1 ==> ... PAk ==> argument` 得到的是」
     「`(⋀xs. PT1[\sigma] ==> ... PTm[\sigma] ==> PA1[\sigma]) ==> ... ==> (⋀xs. PT1[\sigma] ==> ... PTm[\sigma] ==> PAk[\sigma]) ==> P1 ==> ... ==> Pn ==> C`」.
     The first k premises of the result are the *new premises*; σ is the unifier. With m = 0 and no `xs` they are
     `PA1[σ] … PAk[σ]`.
   - Run (h2 in `D/hhf/`): where `RS` leaves the argument's variables as they are, the instance is the one that
     the instantiation with the argument's variables fixed gives (section 11, not taken).
   - `[owner]` No unifier: nothing is made, silently (`hhf_fable.md` 2.2). 2026-12-25 11:05:20:「同意」.
   - `[waits]` How `RS` is called (`impl_decide_2c_fable.md` A 1; body z1 of `D/impl_decide_2c/work/d6`, on
     the package). The inference is that of `RSN`: `Thm.biresolution` of the argument into the trigger
     premise, exactly one result (`Seq.chop 2`), `Thm.solve_constraints`. It is given the context of the
     walk, as `biresolve_tac` and the attribute `symmetric` give theirs (`tactic.ML` 91;
     `Isar/calculation.ML` 120). `RSN` itself gives none, and the unifier then reads its options and its
     visibility from the theory (`thm.ML` 726–728, 2665–2669), as `OF` and `THEN` do.
     After the step of 4.3 the instance is freed of flex-flex pairs (`Drule.flexflex_unique`), as
     Isabelle does for every theorem that it stores: with such pairs it is another proposition for the
     record (4.3; `code_review/ruling.md` C10; body ff1 of the package).
     - So the probe and `RS` read one context. The unifier's options (`unify_search_bound`, the trace
       options) are those of the context in which the fact is handed over; the probe's answer is the
       answer of `RS`; the unifier prints nothing in a walk, which is not visible.
     - With `RSN` itself, at `unify_search_bound` 0 on the theory and 60 in the proof:
       `Q (?f c0) ⟹ QQ (?f d0)` at `Q (gg d0)` makes nothing and prints "Unification bound exceeded" in
       an automatic hand-over; by hand it prints it twice, with "No template rule applies …" between.
       Given the context it makes `QQ (gg d0)` and says nothing.
     - With `RSN` itself, at the bound 1 everywhere: `Q (?f (?g c0)) ⟹ W2 ?f` at `Q (gg c0)` has one
       unifier and two branches of the search past the bound. An automatic hand-over prints the
       unifier's warning twice and makes nothing (R3); by hand and at the command it comes four times.
       Given the context nothing is said.
     - Known: nothing in a walk says that the unifier's search passed its bound, by hand either; the
       fact then has fewer instances, or "No template rule applies …". Under Isabelle's default options
       no case is known in which the search passes the bound after one unifier is found.
     - Not taken: `RSN` as it is, with the printing stated as known. Where the probe finds a unifier
       and `RSN` none, the rule counts as refused by R1: by hand "No template rule applies …", or the
       error for a premise, for a cause that is the unifier's bound.
     - Not taken: the probe reading the theory as `RSN` does. A proof's own options would not hold in
       it, and `RS` would still print.
   - `[waits]` The probe before `RS`, for the bound of section 6 (`nested_bound_fable.md` §3; stand-in
     `nested_bound/reading.ML`, runs n3, n4, n9; at which rules it is made, `review_decide_mechanisms_fable.md`
     R21, taken under his leave of 2026-12-26 06:54:04). The size of the instance is probed before `RS` at
     every application of a template rule to an argument, after the index and R2: in both forms, at every
     level, the step of the fact handed over included. Not at a dest step, at the resolution with a rule of
     the way of fitting, or at the step of 4.3.
     - The probe's answer decides the application. No unifier: the rule is not applied, silently. Two
       unifiers: "several unifiers" as decided in this step, and `RS` is not called. One unifier and a count
       above 100,000: the instantiation is not made (section 6). Otherwise `RS` is called. The size of what
       `RS` gave is not compared.
     - The probe calls the unifier in the context of the walk, which is not visible; `RS` is called in the
       same context (above, "How `RS` is called").
     - It takes the unifiers that `RS` would find: the argument's conclusion lifted over the parameters of
       the trigger premise (`Logic.lift_abs`) against the trigger premise's conclusion under its parameters,
       with the flex-flex pairs of both theorems (`Unify.unifiers`); at most two, as `RSN` does.
     - For one unifier it counts the symbols (`size_of_term`) of the proposition that `RS` would give, in
       β-normal form under the unifier, without building a term: the premises in front of the trigger premise,
       the argument's premises lifted (`Logic.lift_all`), the premises behind, the conclusion. Above 100,000 it
       gives up. The `TERM` premise of R3 (4.2), which `RS` builds too, is not counted: it holds the values
       of the trigger premise's variables, which are no part of the instance (`impl_decide_2c_fable.md`
       A 2).
     - Each β-step counts as one symbol. Counting symbols only, the probe does the reductions of `RS` itself:
       at `MC ?n ?m ⟹ Q (?n ?m (λx. x) c0)` with Church numerals, whose instance has 3 symbols, it took 36 s at a
       fact of 38 symbols and did not end in 60 s at 44; with β-steps counted it gives up in 3.6–6.4 ms. On
       applications of the usual kind nothing changes (an instance of 80,002 symbols has 201 β-steps).
     - It is the package's own, about 45 lines: Isabelle has the pieces and no function that sizes a normal
       form without building it (`RS` normalizes with `Envir.norm_term`, `thm.ML` 2539–2552). The pair, the start
       environment and "one result per unifier" are those of `bicompose_aux` and `RSN` (`thm.ML` 2591–2592,
       2616–2623, 2665–2669).
     - It agrees with `RSN` in 32 rows (the size where `RSN` gives a theorem, "no unifier" and "several
       unifiers" where it raises `THM`): arguments with a schematic variable at trigger premises with parameters
       and assumptions, arguments with one and two premises, a polymorphic rule at two types, the trigger premise
       as second premise; and in 72 rows of single applications and 4,000 random pairs. On theorems of Main read
       as rules and arguments (run b2 of `D/review_1/decide_mechanisms`), 31,327 pairs, none differs: the same
       size, no unifier in both, several unifiers in both, or (20 pairs) the run's limit of 2 seconds reached
       by `RSN` and by the probe alike.
     - The unifier's search is made twice at every application, by the probe and by `RS`. By hand, at the
       fact handed over, four times: the rules tried for the messages make both as well (step 1).
   - `[owner]` Where the trigger premise has assumptions (m ≥ 1), the new premises are then closed by them (4.3).
   - No premise of an argument stays on an instance (step 1), except as the value of a variable that the
     rule has as an assumption of its trigger premise (`[waits]`, 4.3).
   - `[owner]` Where a trigger premise stands in a rule is no matter of this package: the instantiation is standard `RS` with
     nothing special; where concept puts a concept premise is concept's export. 2026-12-25 03:43:13 and 03:44:54:
     「我感觉这个问题本质是 concept 导出时是否应该把 concept premise 放在更合适的位置，其实跟 template 机制无关，对吗？」
     「同意，转给 Fable agent」.
   - `[owner]` **Where concept puts the concept premise of a rule that leaves a block:** as implemented, for every
     rule. Nothing is asked of concept's zones A (export), B (`consumes`, proof methods) and E (copies, notes), and the
     attribute `forward_format` is withdrawn (section 11). 2026-12-25 08:31:00 and, on the decision of
     `after_simplification_fable.md`, 2026-12-25 08:56:50:
     「我不理解，我们都简化了设计要求 argument 不带参数了，那为何还不能准照现有实现呢？」
     「1. 同意 2. 撤掉 forward_format」.
     - The form as implemented: the block's premise in front, for every rule, and counted in `consumes`
       (`Concept_Package.shift_consumes`). `mon.pw.cases` is `⟦mon ?S; pw ?S ?a; base; step⟧ ⟹ ?P` with consumes 2, and
       `using _ pw_a` is written before `cases` (design B). Proof methods find concept premises by content and
       put the subgoals they leave first (`concept.ML` 105–173).
       It is Isabelle's place for a contextual premise, 2026-12-25 03:41:04:
       「我不是很赞同，Isabelle 里通常是把 contextual premises (concept premises) 等放到最开头的」;
       the export of a locale does the same (run s1 of the report, on the stock tree). One place for every rule is the
       uniform storage he asked for, 2026-12-25 04:51:39:「是的，同一形状的 rule 的存法应该一致」.
     - Why nothing moves: with step 1 no instance carries a premise that an argument brought, and that case was the
       only reason for moving the premise (`[waits]`: where a variable of the rule takes an argument's
       premise, step 1, the premise stands where the rule has the variable, and none in front;
       `impl_decide_2c_fable.md` A 5). The place of the concept premise does not reach the instance: with the
       block's premise in front, at position 2 and last, the instance is the same theorem (9 rules, run a2).
     - With that form an instance is right for rules with `dest`, `elim`, `sym`, `trans`, `simp`, `intro` in the
       list, for rules of `inductive`, `fun`, `coinductive`, `obtains` with `consumes`, `case_names`, `cases pred:`,
       `induct pred:` in the list, for two concept premises, for a trigger premise that is not the block's, and for a
       trigger premise with an assumption, instantiated at an argument with a schematic variable (runs a2, a3, a5;
       the application is emulated there).
     - `[owner]` Tags: the instance takes the `Rule_Cases` tags of the template rule, with the number corrected; the
       package corrects it at the instantiation, a post-processing hook for what it removes
       (`post_processing2_fable.md`).
       2026-12-25 09:11:23, and 09:35:36 on that point:
       「instance 上的 consumes 和 case_names 为何不能从模板上来，consuming number 可以加加减减修正一下」「1. 赞同」.
       The package reads the tags as Isabelle does: the premises behind the first n, n the `consumes` number, are
       the cases. So where the trigger premise stands behind them, the package drops that case's name; and a
       hook owes the theorem back with its tags in step. 2026-12-25 09:35:36 and 09:41:02:
       「这个是做的到的呀，premises 抛除开头的 consuming number 剩下的不就是 cases 吗？」「赞同，转给 concept 的区」.
       - The package, at the instantiation of a rule `th` whose trigger premise is at position k, giving
         `th'`: `Rule_Cases.save th th'`, and `Rule_Cases.add_consumes ~1` where k ≤ `Rule_Cases.get_consumes th`.
         Isabelle does the like: `of` and `where` end with
         `Rule_Cases.save` (`rule_insts.ML` 166), `Project_Rule.projects` with `Rule_Cases.save` and
         `Rule_Cases.add_consumes k` (`project_rule.ML` 34–51).
       - `[waits]` For the command in a local theory (ruling R1; `code_review/ruling.md` C5; bodies tg1 and
         tg2 of the package): the note of a local theory drops the tags that stand on the theorem, in
         every local theory below the theory's own level, `context begin` included. There one attribute
         of the command's note puts the `Rule_Cases` tags of the theorem back, the case names and the
         names of their hypotheses with `consumes`, and `consumes` is raised by the premises that the
         export puts in front (section 6, "How the command runs in a local theory", step 4). A rule
         with case names and no `consumes` gets no number, as a lemma of the block gets none.
       - A post-processing hook hands the theorem back with its tags in step, for what it removes itself: the number
         down by one for a removed premise that stood among the consumed ones, the name dropped for a removed case.
         Concept has that code in zone E's copy function (`concept_import.ML` 1040–1046, 1140–1160).
         The package does nothing after the hooks: the number shifted by the change in the number of premises is
         wrong where a removed premise stands behind the consumed ones (run q1 row 13).
       - A `consumes` or `case_names` in the template's list comes last and wins; it is the way to override.
         The author writes the rule's tags once, before `template` in the rule's list:
         `[consumes 2, case_names img, template on "hom 𝒮 K f" […]]`; for a rule of `inductive` or `fun`,
         `declare pw.cases [template [cases pred: pw]]` and nothing else (run q1 rows 2, 2′).
       - Where the trigger premise is a case (position k > n), the package drops the (k − n)-th name of
         `case_names`. Without that the name stays on the instance and no case can be used (run q1 row 12;
         on the package the body tg2, by `Rule_Cases.cases_hyp_names`).
       - `[owner]` Required of concept, to be fixed by its zones (2026-12-25 09:41:02「但这两件事是一定要修的」):
         - A block rule with case names and no `consumes` tag (`split0` with `case_names is_e not_e`; `cases` and
           `induct` of `fun`) is stored as `⟦mon ?S; case; case⟧` without the tag (run q1 rows 5, 7). By Isabelle's
           reading the block's premise is then the first case, and concept's tree reads it right only by content
           (`Rule_Cases.concept_get`). The export gives such a rule a `consumes` tag that counts its concept premise
           (`contrib/concept` 5cb9cb2, as concept A reports): every rule with case names that
           a block stores gets as its `consumes` the number `Rule_Cases.concept_get` reads for it. Its limits: a
           `cases pred` / `induct pred` declared later on such a rule keeps the stored number; `case_names`
           written at theory level on a rule with a concept premise is not covered; nor is an attribute in the
           lemma's own list, which sees the rule before the export puts the tag. An open item of concept B2, not
           of the record: the tree's `case_names` attribute would put the count too (concept A's proposal).
         - Concept's hook: where it removes a premise (a concept premise, or one that the selector Simpset turned
           into `True`, step 8), it corrects the tags.
       - What the other way, the template's list setting the tags (`after_simplification_fable.md` §5 item 3), gets
         wrong: where concept's simplification turns a consumed premise into `True` and prunes it, the right number
         differs from structure to structure, and a list has one number (run q2 row P2: `x ∈ car G9` with
         `car G9 = UNIV`; zone E's design 6.4 step 3 and 6.6 prune so today). It loses the names of a generated rule
         unless the author copies them into the list; for a rule whose consumed premise is a stated concept premise
         the list must say `consumes 0` (run q1 row 8).
         Row P1 of that run, a case premise pruned, arises only with `False_implies_equals` added to the selector
         Simpset for that run, a rule of the kind zone E's design 6.6 tells authors not to add.
     - As implemented, and no matter of this design: a fact whose premises are given by hand with `OF` or `xOF`, and
       zone E's copies, have the brought premise in front (`mon.memD[OF fam]` with `fam: ?i ∈ I ⟹ mon (G ?i)` is
       `⟦?i ∈ I; ?x ∈ car (G ?i)⟧ ⟹ …`); `using _` is written before `cases` on a stored rule; on a stored rule whose
       stated premise is a concept premise, `using T0` resolves the block's premise and leaves `mon ?T` open with no
       error; the subgoal of a concept premise stands first.
     - Not run: zone E's withheld copies as template rules; Minilang's `CASE_SPLIT` and `INDUCT`; `case_product` and
       `coinduction` on an instance.
     - A trigger premise that is a plain predicate stands where its author wrote it, who writes it behind the premise
       that `dest` and `elim` resolve with a fact (`⟦?x ∈ ?B; sub ?A ?B⟧ ⟹ ?x ∈ ?A`), in a block too.
   - `[owner]` Several unifiers, where standard `RS` raises `THM` (pristine `thm.ML` 2665–2669): the instantiation is
     skipped, with a warning in the form `apply_templates`, silently with `apply_templates?`. 2026-12-25 08:05:33:「好」.
     Why not the first unifier (`unifiers_opus.md`): it is no named kind in general; where both terms are higher-order patterns there is exactly one
     unifier, the most general; otherwise projections are tried before imitation, and of several none is most general (in 9 of
     its 14 such cases the first is less general than the last or not comparable with it).
     `RS`, `OF`, `THEN` fail on several; `mk_atomize` then does not apply the rule.
     `[owner]` The results are not listed or counted: there can be infinitely many.
     2026-12-25 11:06:14:「你要数啥？RS 可能有无限解的！」.
     How (not his words, B3's from the code): as `RSN` does (`Seq.chop 2`, `thm.ML` 2665–2669), at most two are
     taken from the sequence, and a second one means "several".
     So duplicates are not removed first as `COMP` does: `COMP` lists all results (`Seq.list_of`, then
     `distinct Thm.eq_thm`; `drule.ML` 702–706).
     Lean, for comparison (`lean_unifier_opus.md`): its unifier never enumerates; it assigns one solution or fails.
     For a higher-order pattern that is the most general unifier; otherwise *first-order approximation* (`foApprox`):
     `?f ?x =?= g a b` gives `?f := g a`, `?x := b`, one solution and not a most general one. On the cases of
     `unifiers_opus.md` it is mostly the second of Isabelle's results, in three cases none, and it fails in cases where
     Isabelle has exactly one unifier. Isabelle has that rule for matching only (`Pattern.match`, `Thm.match`), not
     for unification of two sides.
4. **R1** (4.2), tested on the argument as the instantiation and the step of 4.3 leave it.
5. **R3** (4.2), in an automatic application, tested at the same point.
6. **Post-processing hooks** `[owner]`. The package has no solving mechanism; post-processing hooks take the place of
   the list of solvers (section 11). 2026-12-25 08:41:51, and 09:18:33 on the six points of
   `post_processing_fable.md` §4 (emulated on concept's tree, the morphisms on the stock tree):
   「我现在觉得给 template application 做一个 solving 机制有点奇怪，语义上似乎说不过去」
   「也许我们该做的是 post-processing hooks 然后 concept 注册一个 hooks 去把不带有 schematic variables 的 concept premises 消除」
   「赞同 用 post-processing hooks 取代 solver 表 / 赞同 hook 返回 morphism / 赞同 只在做完的 instance 上跑 /
   赞认同 concept 只消不带 schematic variable 的 concept premise / 赞同 hook 里出错：不做这条 instance，报 warning，其余继续 /
   批准 warning 的文案 / 赞同 名字：术语叫 post-processing hook」.
   - The points approved:
     - A *post-processing hook* is a function `Proof.context -> thm -> morphism`: it is given the context of
       the application, not visible, and an instance, and gives a morphism. The package applies its
       morphism to the instance and to the values of its attribute list (`Attrib.transform_facts`), as
       Isabelle transforms a locale's facts at an interpretation (`locale.ML` 517–529; premises removed by
       `Element.satisfy_morphism`, rewriting by `Element.eq_morphism`).
       Run s1: with a hook that rewrites `f c` to `g c`, an attribute of the list written with `f x` gets `g c`; with
       hooks as functions on the theorem alone it gets `f c` on an instance that says `g c`.
     - Hooks run once on each instance: after the instantiation, the step of 4.3, R1 and R3; before the name and the attribute
       list. (Not among the points he approved: the question of the loop detection comes after the hooks and
       after the look-up of the propositions given, `impl_decide_2b_fable.md` B 5; runs ld3 6a, 6b and dz1 Z4
       of `D/impl_decide_2b/work/d5`. Nor this: the terms and types of the list have their values before
       the hooks run, and the hooks' morphisms act on the instance and the list after it, 3.2;
       `list_values_fable.md`, body iv1 K1.)
     - A hook cannot refuse an instance, drop it or make several. What it leaves stays on the instance as a condition.
     - An error raised in a hook: no instance is made at those arguments, nothing is entered in the record of step 10,
       a warning is given, the application goes on (as he ruled for `[concept_attribute]`, 2026-12-24 04:56:02).
       `[waits]` So the rule is entered nowhere at that part of the argument, not as met either, and the fact handed over
       again tries the instantiation again (`reconcile_fable.md` §6 item 10, run x1 I6;
       `review_decide_mechanisms_fable.md` R22; the reports' decision, his to overturn, section 12 item 20).
       The warning's text, approved word for word: `Error in post-processing the template instance ‹instance›:`
       followed by the error.
       `[waits]` The marks `‹` and `›` are printed as they stand, around the instance, as in the text of
       `[concept_attribute]` that he changed on 2026-12-22 (`CONCEPT_ATTRIBUTE_PLAN.md` section 10, read;
       `impl_decide_2a_fable.md` D 1).
     - Concept's hook removes each concept premise without a schematic term variable that concept's
       search proves (`Concept_Fact.concept_fact_tac {instantiate = false, conditions = false, …}` on the instance as a
       proof state, the premise its subgoal in HHF form). Then it puts the instance through the selector Simpset
       (step 8).
       Runs p1, with `hom0: hom G0 K0 f0` at the block rule `⟦mon ?S; hom ?S ?K ?f; ?x ∈ car ?S⟧ ⟹ ?f ?x ∈ car ?K`:
       `mon G0` known, the instance becomes `?x ∈ car G0 ⟹ f0 ?x ∈ car K0`; `mon H0` not known, it stays;
       `⋀i. i ∈ I ⟹ mon (G i)` is removed by the family `?i ∈ I ⟹ mon (G ?i)`; `mon (Gu ?i)` stays although it holds for
       every `?i`; `mon ?T` stays.
       Cost per instance (run p3; least of 7, load 5.8–8.1; one instantiation is 6.7 µs): no concept premise 0.2 µs;
       one proved 79 µs; one not proved 22 µs; one under `⋀` with an assumption and a plain one, proved, 271 µs; a
       premise with a variable, passed over, 0.4 µs (searched instead: 37–86 µs where it fails).
     - Hooks run before the list: the list applied before the hooks loses its `consumes` and `case_names` (run p2
       (b)). A hook hands the theorem back with its `Rule_Cases` tags in step (step 3, "Tags").
     - The same in both forms of the attribute. R3 is tested before the hooks.
     - Names: the word *post-processing hook*.
     - `[waits]` The package finds the hook the dynamic dispatcher's way, as the field
       `post_processing: Proof.context -> thm -> morphism` of the record `Concept.template_rules` (section
       8): it is looked up at each instance, in the theory of the context, and where the record is absent an
       instance is not post-processed. The package has no table of hooks, no
       `Template_Rules.add_post_processing` and no priority (`dispatcher_shapes_fable.md` §3; decided by
       B3, to whom he left it, 2026-12-27 05:12:35:「交给你自决」; section 12 item 43).
       His 「追认」 of 2026-12-26 07:42:26 was given for `Template_Rules.add_post_processing` with the
       hooks ordered by a priority, in a table of the package's own in the form of the project's `Hooks`;
       it is not taken (section 11).
   - `[owner]` What a hook does to an instance is its own business, and the package checks nothing of it (ML users are
     trusted). Said of a solver's giving variables values, 2026-12-24 13:26:07:
     「也许这个可以交给 solver 自决，concept fact solver 肯定不实例化，但万一之后的别的某个想实例化呢？」.
   - `[owner]` A hook that proves a premise finds the premise's hypotheses in its subgoal, in HHF form: the instance is
     the proof state, the premise its subgoal with its own parameters and assumptions; nothing is handed over apart
     from the subgoal, and the Subgoal mechanism is not written again by hand. This rejects the steps that
     `variable_import_opus.md` and `hhf_fable.md` 2.2 had (`Variable.import`, `Assumption.add_assumes`,
     `Thm.assume_prems`, export). Said of the solvers, 2026-12-25 02:19:40 (its first paragraph alone at 02:18:18):
     「solver 的 type signature 中都没有传入 i ∈ I 和 hom (G i) K (f i) 这些 hypothesis 的位置。你的设计对吗？/
     是谁想出来 Assumption.add_assumes、Thm.assume_prems 这种大聪明的？连 Subgoal 机制都不知道？自己手写了一遍 Subgoal 机制？？？/
     更荒唐的，Isabelle 中的标准处理是你这样把 hypothesis 都拆下来单独给 tactic/solver 吗？难道不是 HHF？」
7. No step: with one trigger premise every instance is finished at its instantiation (section 1). A premise that
   post-processing leaves stays on the instance as a condition.
8. No step of the package. `[owner]`, decided in E2's session for concept: concept's post-processing hook, after
   removing the concept premises, puts the instance through the selector Simpset before the attributes are
   applied (`Concept_Type.selector_simplify` in the receiving context, then the premises that became `True` pruned,
   as zone E's copies are made, design E 6.4 step 3; the tags corrected, step 3). 2026-12-25 10:27:54 and 10:28:15,
   as E2 reports them (`CONCEPT_E_DIRECTION_PLAN.md` 9.11):「所以这个问题是产出的 lemma 要不要过 selector simpset 是吗？」「要。」
   E2's run (`concept_E_import/direction_20261224/work/Hook_Probe.thy`): the instance of a withheld copy at a fact
   about a global instance is `… ⟹ bm.mult kmon ?x ?y ∈ J` after the instantiation and `… ⟹ km ?x ?y ∈ J` after
   `selector_simplify`; as a simp rule only the second proves the goal `km a b ∈ J`.
   - `[waits]` Concept's hook writes a term of the attribute list as it writes the instance's conclusion, under the
     premises left after the removal, so the pattern of an inner `template on "…"` in the list still fits its
     premise (zone B's `concept_template_rules_record/decisions/TR3/REPORT_fable_2026-12-29.md`).
   - A known limit of it, as for zone E's copies: a premise is written under the premises before it only. A pattern
     fits its premise only where that premise stands behind those that its rewriting uses. Example: `P2 (pf 𝒮 x) y`
     stated before `x ∈ carrier`, with a rule that rewrites `pf` under that condition: the inner template gives the
     list's warning and there is no instance. The author puts the condition first, or writes `_` in that place.
9. `[waits]` The name, the list, the tag (`walk_record_fable.md` §5–§7; runs r3, r4 on the stock tree). At one
   argument the rules go in the order of declaration, at one rule the parts in their order. For each instance,
   after the hooks, the look-up of the propositions given and the question of the loop detection (section 6):
   - The names are fixed when the walk ends, before the binding, by the questions of section 7 ("Binding an
     instance"): once for the instances that are one fact, in the order of making of the first of them. One
     fact are the instances that the parts of one argument, or the entries handed on under one fact, give at
     one rule (`review_2/ruling.md` S3; command-3, names-4; runs of `D/review_2/defense_names-4`).
     - The questions are asked of all of them together, as they came out of their lists, the theorems that
       are named and declared (his 2026-12-26 09:47:06, 3.2; `standin_2_findings_fable.md` A 3).
     - "These very theorems" means each of them: N holds them where each is among N's theorems, up to the
       names of schematic variables (section 7, "Binding an instance"), and n was
       given to them where each is among the propositions entered with n. There nothing is bound
       (`standin_findings_fable.md` A 4). Each is among them, not the two lists equal: where one part was
       handed over before under another fact, only the other part is made, and the name that holds it binds
       nothing.
     - Only then is the name entered, relative to the fact and with all their propositions, in the names
       given under that fact (`[owner]`, section 7).
     - While a list runs, each part carries as its name hint the name that the same questions give at that
       moment for the first instance of its fact. For the entries that concept hands on under one fact the
       hint is the fact's name without a number, and the note at the end puts the number (ruling R32,
       section 7).
       - `[waits]` What the hint is for (`code_review/ruling.md` C25; body nh1 of the package): `hand_on`
         reads `K` from the hint of the theorem that it gets (section 5), and the command's note keeps a
         hint that is there, so the declarations of the list have the instance under its own name for
         good. Not taken: the names chosen once, when the walk ends, with the first name of the
         sequence as the hint while the lists run. With `sh: SM p ∧ SM q` through a chain rule to one
         law whose list hands the instance to another package, and a rule `R` at the entry, the
         instance behind `sh.leC'` is then `sh.Lib.leC.R'` and `sh.Lib.leC'.R` is "Undefined fact"; and
         after the command with `[simp]` the theory has two simp rules that are both called
         `sh.Lib.leD`.
     - So a fact of several parts has one name wherever a fact of one part has one: the command written
       again in an open block at `kk: P c ∧ P d`, a second block with the same assumption `P n ∧ P m`, and
       the command at an interpreted fact `i.h` after the locale's each bind no second name (the reviewers'
       cases X3, X3b and p5 case 1).
   - The attribute list is applied, in order, threading the theorem (`Thm.proof_attributes` in a proof,
     `Thm.theory_attributes` in a theory), in a context that is not visible, in both forms and at every level, as
     Isabelle activates a locale's facts (`locale.ML` 556–564). A chain rule queues the theorem as it comes out
     of the list (`[owner]`, 3.2). The command runs in a local theory, which is neither: there the list is
     evaluated once by `Attrib.partial_evaluation`, and the declarations that it leaves over are applied in
     the walk's context and carried by the command's note (ruling R1; section 6, "How the command runs in a
     local theory").
   - The name is put on the result again, and the tag is put, by the package: every inference of the kernel gives
     a theorem without tags, so a tag put before the list is lost at `simplified` (r3 A5). In the command's
     note the tag has two states, one while the declarations left over run and the final one (section 6,
     "How the command runs in a local theory", step 4).
   - When the walk ends the instances are bound under their names, those farther from the fact handed over
     first: the deeper levels first; within a level those reached through more hand-ons at distance 0 first
     (counted from the node through which the way entered that level; `standin_2_findings_fable.md` C 4);
     among these in the order of making. So the instances at the fact itself are bound last (`[owner]`,
     section 7), also where a rule with `!` brings instances into its level (`standin_findings_fable.md` A 5;
     run n3 O of `D/joined_standin`: `h.law` reads the fact's own instance, where by the order of making it
     reads the instance behind the rule with `!`). They are bound in a proof and on a theory by notes without
     attributes, by the command in a local
     theory by its one note with the declarations left over (section 6). So no note is made inside a step, and
     concept's function on indexed facts is never re-entered. In a proof the note is outside
     statement mode, and an instance without a name is not noted (section 7).
   - This is Isabelle's own note cut at its seam: `note_thms` and `Global_Theory.apply_facts` do name, attributes,
     name, store (`proof_context.ML` 1137–1146). It follows from what he decided: the names `t`, `t'`, `t'1`, …
     follow the order of making (2026-12-25 12:41:50), so the order of the names is that of making; a chain
     rule must queue its instance before the next level, so the list runs at making; the instance at the fact
     itself is bound last (2026-12-25 10:40:12), so the binding waits, and the names are fixed just before it
     (the first point of this step). Between making and binding an instance's declarations act while its
     name is undefined (r3 A3).
   - An error of an attribute of the list, not an interrupt, is caught (it can arrive as `THM`): the context is as
     before that instance's list, nothing is bound, queued or counted, the rule counts as met there, a warning is
     given, the rest goes on (`CONCEPT_ATTRIBUTE_PLAN.md` L6). The warning is
     `Error in applying the attribute list to the template instance ‹instance›:` followed by the error
     (section 12 item 13).
     `[waits]` An instance cannot leave its list with a hypothesis that its context does not have through a
     list that a user wrote: the checks of a declaration refuse a rule whose list names such a fact (3.1;
     `standin_3_findings_fable.md` C 2). No test is made at each instance. Not taken, the test there
     (`Thm.undeclared_hyps` on the instance, which then counts as a list that failed; `review_2/ruling.md`,
     "Met in passing"): it does not see a block that only fixes variables, where the command at a fitting
     fact fails as a whole with "Illegal fixed variable" (run c2 X3 of `D/joined_standin_3/decide`). A list
     given from ML is under the contract of `add_rule` (section 8).
     `[waits]` Known for the command (`standin_findings_fable.md` B 15; run n3 L of `D/joined_standin`):
     `Attrib.partial_evaluation` refuses a list in which a rule attribute follows a mixed attribute
     (`[case_names a, simplified]`: "Mixed dynamic attribute followed by static rule"), as `lemmas` does. Such
     a list makes its instance in a proof and on a theory; by the command it fails at every instance: the
     warning, no instance, the rule met. The rule attributes are written first
     (`[simplified, case_names a]`). No test is made at the declaration.
   - The package's own errors and warnings are decided outside the list, by the context of the hand-over that
     began the walk. A duplicate `[simp]` in a really visible context would warn and cost 132 µs against 24 µs
     (r4), for an instance the user did not write.
   - The package assumes nothing about what an instance means; whether an attribute takes a theorem is that attribute's
     business (sections 9, mksimps, and 11). The owner's concern, 13:42:29, and his decision for mksimps, 13:58:38
     (section 9):
     「我的顾虑是，template 作为一个通用的机制，到底是否应该假设 `A ==> A` 这种形式就是无意义的 rule，是否过度假设，过度激进了？」
   - Cost per instance with `[simp]` and a name: 32–34 µs made this way, 32–48 µs by one note (r3).
   - `[waits]` The cost of the names by the number of instances of one walk (`impl_decide_2d_fable.md` D;
     runs dt1, dt2 and dt6 of `D/impl_decide_2d/work`, on the package and on the copy `d7`). The design
     asks for a number of look-ups for each instance that does not grow with the instances of the walk.
     The names given in the walk are kept by the fact under which they are given, that is by `K` and its
     proposition (section 7; `code_review/ruling.md` C7 and C15), the names not yet bound by their full
     name, and the instances that are one fact by their argument, their fact and their rule, grouped
     once, when an instance is made. A rule that fits all n recorded facts (CPU, single runs at a load
     of 5–6; the baseline is the package as `impl_stage2d_opus.md` has it, where each of these is a
     search through all instances of the walk or all facts of the record):

     | Recorded facts, each fitted by the rule | Baseline, ms | With the tables (`d7`), ms | `d7`, µs an instance |
     |---|---|---|---|
     | 100 | 29.8 | 11.8 | 118 |
     | 300 | 188.5 | 35.7 | 119 |
     | 1,000 | 1,989 | 156 | 156 |
     | 3,000 | 20,476 | 565 | 188 |
     | 10,000 | not run | 3,254 | 325 |

     - `[waits]` One fact with many instances of one rule (`impl_decide_left_fable.md` A; runs at1 to at3
       of `D/impl_decide_left/work`, on the package and on the copy `d9l`). Each takes the next name of
       the sequence `t`, `t'`, `t'1`, … (section 7). What the search needs of a sequence stands with the
       running walk, not in the record: for each sequence (by the fact under which the names are given, the chain qualifiers
       with the name of the rule, and the rule) how many names from the first the walk has found given,
       without a gap, and the propositions that they were given to. The search begins behind these
       names. Within them only the question "given to these very theorems" could end it, and it cannot
       where none of the theorems is among those propositions or among the propositions that got a name
       in this walk; where one is, the search begins at the first name. So the questions of section 7
       are asked as before and give the names they gave. A sequence that the record has from earlier
       walks is gone through from its first name once in a walk that adds to it.
       One saturated fact with a chain of k levels through k chain rules without names, small
       propositions, and a law with a name at each level, so k names of one sequence (CPU, two single
       runs each at a load of 11–14; the baseline is the package of 2026-12-27 07:23 UTC, which tries
       the sequence from its first name each time):

       | Levels | Baseline, ms | The search begun behind the names found given (`d9l`), ms |
       |---|---|---|
       | 500 | 1,080–1,098 | 449–666 |
       | 1,000 | 4,770–6,052 | 617–756 |
       | 2,000 | 19,491–21,450 | 1,760–2,682 |
       | 4,000 | not run | 4,485–7,664 |

       The column `d9l` also has the widths summed when the walk ends (step 10). With that alone and the
       names tried from the first: 2,181 ms at 1,000 levels and 18,236 ms at 2,000 (one run).
       - Not taken: the same two things kept in the record, with the names given under a fact (the
         direction of `impl_decide_2d_fable.md` D). The names that a walk gives are entered in the
         record when the walk ends (the first point of this step). A sequence that grows within one
         walk, which is the one that costs, would be tried name by name all the same unless the walk
         kept them too; and the record's join at a merge and the difference that the command's
         declaration writes would each have to keep the count right.
       - Not taken: the cost left to stand. A saturated application that does not end then reaches its
         error late (step 10, "How the widths are had").
10. The record.
    - `[owner]` (decided in sections 6 and 7, where his words are): a table of the arguments opened; with each
      argument its width; with each fact handed over, the names given under it.
    - `[waits]` (`walk_record_fable.md` §1; stand-in `walk_record/emul_r.ML`, runs r2, r5–r7, r10 on the stock
      tree) It is context data as the store of rules is (`Generic_Data`): a theory's at theory level, in a proof
      the context's own copy. Nested contexts inherit it; at the end of a block it is gone with the instances,
      their names and their declarations. What the command hands over in a block of a concept or in an
      instance context is kept in the theory's record under the block's name; that part is context data
      too, and a context of the block has it as it was when the block was opened (section 6, "a block of a
      concept", point 4).
    - `[waits]` The lasting record (`review_2/ruling.md` S1; command-1; runs of
      `D/review_2/defense_command-1`, and the repair run in the judge's joined copy
      `D/review_2/judge/emul_j.ML`; nothing on concept's tree). A context keeps, beside its record, the
      *lasting record*: what it had from the theory (with the block's part, in a block of a concept) and what
      the declarations of commands wrote. The word is the re-review's judge's and stays (section 2).
      - Walks of the attribute, of the hooks and of concept's hand-over write the context's record only.
      - Walks in a proof read the context's record.
      - The command, and a completion that opens a block, read the lasting record, the names given under a
        fact included.
      - The command's declaration writes both (section 6, "How the command runs in a local theory", step 3).
        In a proof context it writes them when the record is next read there (section 6, "What the record
        of a locale costs where the locale is opened"; `impl_decide_left_fable.md` B).
      - The two are one value until a walk of the first kind runs in the context; a theory has one record.
      - So the command makes its lasting instances whatever the header's attribute, the flag
        `auto_apply_templates_at_context` or concept's hand-over at an opening made in the block before it,
        and an instance that ends with the block is never "met" outside it. It is what his points on the
        lasting and the temporary use ask for (section 6: 2026-12-26 09:05:18, 09:30:41, 09:33:24).
    - `[waits]` An argument is known by its whole proposition, premises included, with the indexes of its
      schematic variables set to zero: `RS` raises the index at every level, so by `aconv` the instance
      `N (F ?i1)` is not the fact `N (F ?i)` that the user states (r2 K1, K2). A look-up costs 3.0–6.6 µs among
      100 to 10,000. A fact restated with another variable name is an argument of its own.
    - `[waits]` What is recorded (`review_decide_mechanisms_fable.md` R22, which presupposes rulings R7 and R8;
      runs c1 and c2 of `D/review_1/decide_mechanisms`: one set of cases, 668 lines of what a user sees, on five
      stand-ins of the walk, stock tree. Worked in: rulings R6 and R27, `review_decide_names_fable.md` R26,
      `review_decide_applying_fable.md` R16, `standin_findings_fable.md` A 3, A 4, B 2, C 5):
      - With each argument: its theorem; the fact under which its instances are named, that is `K` with its
        proposition (section 7), and the qualifiers on the way; its chain, for the loop detection alone
        (the guard of section 6 reads no chain from the record); its width; at each of its parts the
        rules met, the rules that R3 skipped and the rules withheld (below, "A rule is *met*"); the
        arguments its step handed on, each with the rules with `!` that handed it on (section 6) and, for
        the entries that concept hands on under one fact, its place in the order handed on (section 7); a
        node of another package that was handed on, with the two functions of its step (section 6); its set
        of facts ("The set of facts", below). The form of a hand-over, by hand or automatic, is recorded
        with the fact handed over and not with the argument, which other facts share ("The set of
        facts", below; `code_review/ruling.md` C2).
      - The name of an argument and the fact whose sequence of names it continues are those of the hand-on
        through which it is first opened: it takes them from the node that handed it on, with the chain
        rule's qualifier, whichever fact's walk opens it (ruling R6; run w1 I7 of `D/joined_standin`:
        `local.a.Probe.law_ea_1`). The name is then the same at every limit, and an instance carries the
        chain rule in its own name (his 2026-12-25 12:20:25, section 7). The chain of an argument is that of
        the step that first opens it, not of a step that only recorded it as handed on (ruling R6).
        An entry that another package hands on with a qualifier gives it to the argument as a chain rule's
        hand-on does (section 5, `hand_on`).
      - `[waits]` The data of a hand-on stands on the node (`impl_decide_2d_fable.md` C; run dd2 of
        `D/impl_decide_2d/work`, on the package and on the copy `d7`). A hand-on has its data once: the
        fact under which names are given (`K` and its proposition), the qualifiers on the way with the
        chain rule's, the argument whose instances at one rule are one fact, its place. A step that
        meets a proposition given before and goes on from what the first instance handed on (section 6)
        hands on that instance's hand-on, with its data: the argument is the first instance's, whichever
        argument's step reaches it now. The command's declaration carries each node handed on with its
        own data, through the morphism as the instance goes (section 6, "How the command runs in a local
        theory", step 3), and derives nothing again from the record.
        - What a user gets, with `k: SM ff`, `k': SM ff ∧ Y gg`, the chain rule
          `to_mono: SM ?f ⟹ mono ?f` and the law `leD`: after `template_instantiation k` the argument
          `mono ff` is `k.to_mono`, handed on and not opened. `template_instantiation (saturated 5) k'`
          opens it: its law is `k.leD`, and `k'.leD` is no name. The same with
          `template_instantiation k'` in between, and with the facts handed over on the theory from ML.
        - With two chain rules `ca` (qualifier `qa`) and `cb` (qualifier `qb`) that give `mono ff` at the
          two parts of `kk: SM ff ∧ SN ff`: the law is `kk.qa.leD`, by the saturated form alone and by
          the default form followed by the saturated one.
        - Not taken (as `impl_stage2d_opus.md` has it): the data derived again in the command's
          declaration, from the source of the argument that handed the node on and a search of the chain
          rules for the qualifier. It gives `k'.leD` where `k'` is handed over in the default form in
          between, and `kk.qb.leD` after the default form.
        - Not taken: a table of the arguments handed on and not opened, each with the data of its first
          hand-on. An argument would be named after the hand-on that came first, not after the one
          through which it is first opened (ruling R6).
      - With each fact handed over: the fact under which its names are given, `K` with the proposition
        (section 7; `review_2/ruling.md` S11; names-3); the limit of the stop of it that was last said, if
        any (section 6); the N of a `(limit N)` written on it (section 6); whether it was handed over
        saturated, with the N of that form, and whether by hand ("The set of facts", below).
      - With each fact under which names are given, by `K` and its proposition together, in a table of
        its own: the names given under it, relative to the fact, each with the propositions of the
        theorems it was given to, as they came out of their lists, and with the rule that gave it, by its
        key (section 7; `review_2/ruling.md` S9; names-1; `code_review/ruling.md` C7 and C15; bodies nm1
        and n4 of the package). An argument and a hand-on carry that pair (above), so a name is entered
        whether or not the record has the fact as handed over, and a sequence goes on at an argument
        that a declaration carried without the entry of its fact. For a fact handed over without
        brackets the pair is its own name and proposition, so the record keeps, with each fact handed
        over, the names given under it (his 2026-12-25 12:41:50, section 7).
        - Not taken (the package that `D/code_review` read): the names kept with the entry of each fact
          handed over, the pair found through that entry. After the command in a locale at a fact `h`
          and `interpret i: zmod a` in a proof, one `note i.h [apply_templates]` bound `i.h.rl` anew and
          left the instance that the interpretation had brought without a name, since the entry of a
          fact is carried only where its argument arrives unchanged. At a merge of two theories that
          have one proposition under two names (`foo[of 1]` in one, `g: "P 1"` in the other) the name
          of the first import took the names of both: `foo.r` moved from `Q 1` to `Q 2` at the next
          command and `foo.r'` was undefined.
      - With each rule the instances it has given, each by its proposition with the terms and types
        that its list had there (section 6, "What "already given" is where a list has values"), and
        with the arguments that the list handed on.
      - For the generated names: per shortened name, how many propositions have been given it (section 7).
    - `[waits]` (the same report) A rule is *met* at a part of an argument where its instantiation there is
      settled for both forms: an instance made; the proposition given before; several unifiers; R1; an
      error in the list; the instantiation not made at the bound of section 6 (`nested_bound_fable.md`
      §5). It is recorded by rule and part, the part by its proposition (`code_review/ruling.md` C16;
      body dp1 of the package): another table of dest rules gives other parts, and what is settled at a
      part stays settled (section 5, "A change of the table of dest rules").
      A rule that has no unifier with a part is entered nowhere (`code_review/ruling.md` C9; body nu1 of
      the package): a type can become an instance of a class later, and the rule fits then. It is asked
      anew at each hand-over and is due where it has a unifier now: after `instantiation nat :: cc` the
      command at `n5` gives `n5.zz`. Not taken: "no unifier" recorded as met; the rule was never tried
      again.
      A rule that R3 skipped is not applied again in an automatic walk and is applied by hand. A rule withheld at a loop is
      due only where the argument is itself the fact handed over (`walk_record_fable.md` §1.1 and
      `reconcile_fable.md` §3; run on the package, ld2 E2–E5 and ld3 2a, 2c, 4c, `impl_decide_2b_fable.md`
      D 3). A rule is withheld in a walk under the limit and in a saturated application (section 6, "Where
      the loop detection is asked"); from a saturated application, and from a completion at a saturated
      fact, it goes into the lasting record (`impl_decide_sat2_fable.md`). A rule whose instance failed in
      a hook is entered nowhere and is tried again.
    - `[waits]` (the same report) Nothing in the record says that a fact or an argument is settled for the
      declarations of now: no such mark stands with a fact or with an argument, and none is made at a merge. A
      fact handed over is walked through the record every time, and each argument is asked what it has to do
      (section 6, "The walk through the record"). Whether a fact was handed over by hand is read by the
      completion only, for R3 (section 5). A law declared at the deepest level of 97 instances costs 1
      instantiation and 0.09–0.15 ms, against 98 instantiations and 0.5–0.9 ms without the rules met
      (`walk_record_fable.md`).
      - What a fact handed over again costs where nothing is new (run c2; CPU, least of 7 rounds, load 20–26;
        the baseline is the first walk of the same fact in the same run, least of 3; the record kept in tables):

        | Arguments / instances below the fact | First walk (baseline), ms | Again, µs | Again, % of the first walk |
        |---|---|---|---|
        | 7 / 34 | 3.3–5.4 | 21 | 0.63 |
        | 31 / 154 | 17–18 | 131 | 0.76 |
        | 121 / 604 | 101–109 | 718 | 0.68 |
        | 341 / 1,704 | 639–702 | 2,709 | 0.42 |

        That is 3 to 8 µs per recorded argument below the fact. It is paid at each repeated hand-over, so at
        each `using K` while `auto_apply_templates` is on (section 5); at the limit 100 a fact has about 30
        arguments at most, about 0.13 ms.
    - `[waits]` (`open_ends_fable.md` §1, §4) The widths are written when a walk ends and its record is written,
      not at each instance (section 6). Beside the record, theory data holds the name of the theory at whose
      beginning the completion was made (section 5).
    - `[waits]` How the widths are had (`impl_decide_left_fable.md` G 1; runs at1 to at3 of
      `D/impl_decide_left/work`). What a step counts is added to the count of the fact handed over, which
      the limit reads, and is kept with the node. When the walk ends, each node gives what was counted at
      it and below it to the node above it on its way, from the latest node back; the sums are what is
      added to the widths. An argument that has two nodes on one way, as where another package hands its
      own fact on to the templates, is counted once, at the first of them (`code_review/ruling.md` C1;
      body wd1 of the package: the width is 40 where 40 instances were made, and was 41).
      Not taken (the package of 2026-12-27 07:23 UTC): what a step counts added at
      once to every argument on the way from the fact handed over. A chain of k levels makes k²/2 such
      additions, each a look-up by term.
      The chain of step 9 ("One fact with many instances of one rule") with the law without a name, so
      that no name is searched (CPU, single runs at a load of 11–14; the baseline is that package):

      | Levels | Baseline, ms | Summed when the walk ends, ms |
      |---|---|---|
      | 500 | 413–587 | 102–202 |
      | 1,000 | 2,154–2,258 | 376–710 |
      | 2,000 | 10,153–11,776 | 1,573–2,610 |
      | 4,000 | not run | 5,346–5,936 |

      With this and the search of step 9, a saturated application that does not end and that the loop
      detection does not cut (the runs are without the cut of section 6, "A loop of template rules in a
      saturated application": `G ?x ⟹ G (Suc ?x)` as a chain rule at `G 0`) reaches its error after 2.8 s
      at `(saturated 10000)`, 7.7 s at 30,000 and 23 s at the default 100,000. On the baseline: 15 s at
      10,000 and 72 s at 30,000 (62 s with the rule without a name); at 100,000 not run, by the curve of
      the three about six minutes (inferred).
      What is left still grows faster than the levels and is not looked into.
    - `[waits]` At a merge the tables are joined: rules met, skipped and withheld, by rule and part, what
      was handed on, propositions and names given, the set of facts of an argument: both; whether a fact
      was handed over by hand: by hand if either parent has it so (`code_review/ruling.md` C2); width,
      the limit of the stop last said, the N of
      a fact handed over saturated and the count of a shortened name: the larger (for the limit of a
      stop, `standin_3_findings_fable.md` D 2; it governs only whether a stop warning repeats; for the
      count, the last point below). Nothing is made at the merge (r7). An entry that two theories have
      from a common ancestor is one value and is not built again, and hand-ons are joined through a
      table (`pointer_eq` with `SAME`, as Isabelle's tables join; `code_review/ruling.md` C14; body jn1
      of the package). Where two parents have one fact under two `K`, each `K` keeps its own sequence
      of names (C7, C15; section 7). Of an argument that both
      parents have (rulings R27 and R6; the runs of `D/review_1/defense_implementability-5`):
      - a rule met at a part in one parent
        counts as met over one that R3 skipped there in the other, and over one withheld in the other (read in
        the package; `impl_decide_sat2_fable.md`);
      - of a hand-on that both parents have, the rules with `!` are joined;
      - its name, the fact whose sequence of names it continues and its chain are those of the first import
        that opened it, as in one theory the step that first opens an argument gives them; where a common
        ancestor has the argument, both parents have the same.
      So a `template_instantiation` in an imported theory keeps its effect whatever the order of the imports
      (in the runs, the three fixtures M, S and N give the same instances in both import orders, and N what one
      theory gives). A name can move with the order of two imports where the parents reached one argument from
      different facts (section 7).
      - The count of a shortened name (`impl_decide_2d_fable.md` A 3; runs gn1 H5 on the package and dd2
        G3 of `D/impl_decide_2d/work`): with the larger, the next proposition with that shortened name in
        the merging theory gets a number that neither parent has given. Each parent's own numbers stay. A
        fact that both parents have keeps the name of the first import (above), so two facts of the
        merging theory can have one generated name: with `E`, `E_2` for the propositions p1, p2 in one
        parent and for p2, p3 in the other, the merging theory has p2 and p3 both as `E_2` (in the other
        import order p1 and p2 both as `E`), and a new proposition is `E_3`. A rule declared there names
        their instances `E_2.t` and `E_2.t'` by the sequence of section 7; which is which follows the
        order of the imports.
        Not taken: the number of propositions that have the shortened name in the merged record (3
        above; the next would be `E_4`): it needs the propositions per shortened name in the record and
        tells nothing more. Not taken: the sum.
    - `[waits]` The set of facts (`review_2/ruling.md` S4; walk-1; runs C1–C3 of
      `D/review_2/defense_walk-1`; the judge's copy `D/review_2/judge/emul_u.ML` with a small saturated
      form; the saturated form itself is `saturated_fable.md`, section 6). It leads from an argument to
      the facts whose completion reaches it. The word is the re-review's judge's and stays (section 2).
      - With each argument, its *set of facts*: the facts handed over whose walk at theory level opened it,
        passed it or reached it to open it, also where no rule fits it yet. The argument enters the index
        (the next point) then too. At a merge, the union.
      - A fact handed over is recorded as handed over also where its walk only passes its own
        argument, which the walk of another fact opened and at which nothing is due
        (`impl_decide_left_2_fable.md` 2; run kx1 K3 and K4 of `D/impl_decide_left/work`): it is in
        the set of facts of that argument, and a completion hands it over again in its own form. The
        same holds for an entry of a fact handed to concept itself (section 5, "How the record has such
        a fact").
      - With each fact handed over: whether it was handed over saturated, and its N; of two numbers the
        larger, also at a merge. And whether it was handed over by hand: by hand if any of its
        hand-overs was, also at a merge. The form belongs to the fact handed over (his sentence of
        2026-12-26 12:00:17, section 5) and not to its argument, which the walks of other facts open
        and pass (`code_review/ruling.md` C2; body bh1 of the package). Not taken: the form of the last
        opening kept with the argument; it was lost, or taken from another fact's hand-over.
      - An argument is saturated where one of its facts is; it has no mark and no number of its own. So "an
        argument recorded as saturated" is, everywhere in this plan, an argument one of whose facts was
        handed over saturated.
      - The fact whose sequence of names an argument continues serves names only. Walks in proofs need not
        write the set: nothing completes below theory level.
      - In a completion the due arguments give their facts, and each fact is handed over again once, in its
        own form and under its own N (section 5).
      - Why the set is written also where no rule fits: kept only for arguments that some rule fitted, it
        lost laws in 1,177 of the 3,662 completions that the judge compared; written always, a completion
        driven by it chose the same facts as one that goes through the whole record in all 3,662, among
        them the 2 × 600 orders of a default and a saturated fact.
      - Why not the fact of the names: with one default and one saturated fact that meet at one argument,
        a late rule gave 8 or 5 propositions where the rules declared first give 7; the two import orders
        differed; and an N kept with the argument bounded the wrong fact (C1–C3).
    - `[waits]` With the completion of section 5 (`completion_fable.md`): the record also holds an index of the
      opened arguments by the terms with which the store of rules is asked for them (an `Item_Net`, merged as the
      store is), by which a rule finds the recorded arguments it may fit; and what is due at a merge is made at
      the beginning of the merging theory, not at the join of the tables. A rule is known in the record by its
      key (section 8): with a number per declaration, a theorem declared as a rule in two theories was two
      rules after their merge and 2 of 3 instances were made a second time (`completion/c2_first.out` M4).
      At 100,000 recorded arguments the join of the record's tables alone makes a merging theory begin in about
      0.8–1.0 s, with or without the completion (runs c3, c4, loaded machine).
    - `[waits]` What the index has for an argument (`impl_decide_2d_fable.md` A 1; runs dd1 and dt4 of
      `D/impl_decide_2d/work`, ix1 on the package). The conclusions of its parts under the table of dest
      rules and the dest limit of the moment at which they are entered: when the walk that reaches the
      argument ends on a theory, in the command's declaration, and anew at a change of the table of dest
      rules for the arguments that it changes (section 5). The parts that R2 passes over have no term.
      With a way of fitting (section 8) the index also has the conclusions of what every rule of the
      way gives at the parts, whether or not a template rule has that conclusion then: a rule declared
      later finds the argument by them (`impl_stage3b_opus.md` 1 and 2). The terms are the
      conclusions as the part gives them, not those of the way's rules, since a net is slow with many
      entries under one term (read). Random scenarios with a way of four rules, 560 operations on one
      theory and 870 with merges, give what an index gives in which every rule finds every argument
      (the body ix1 of the package has half of each).
      - `[waits]` An entry of the index is an argument with its terms, and two entries are one where
        both are the same (`review_stage3_opus.md` 2; `review_stage3_fable.md` 2;
        `after_diff_fable.md` 1; body ix2 of the package). Where concept is there, an argument is
        entered each time a walk on the theory, or the declaration of a command, goes through it,
        with the terms of then: what the way of fitting gives at an argument grows with an entailment
        registered since, and no package tells the walk of it (section 6). Entered with other terms
        the argument has an entry more, and a rule finds it by the terms of any. The entries of
        before stay, as the index only says where a rule is tried; so does one with the term that
        every rule finds (inferred). A change of the table of dest rules gives all entries of a
        changed argument the terms of then, so that they are one again (ix2 G). The command's
        declaration enters the arguments that its walk went through, not only those of which it
        writes something: a walk that makes nothing writes nothing. Without concept an argument is
        entered once, as its terms change only with the table of dest rules, whose change renews
        them (section 5).
        - At a merge of theories the entries of every parent stay, by `Item_Net.merge`: a rule
          declared in the merging theory finds an argument by what any parent had for it, in both
          orders of the imports (ix2 F1 to F5).
        - Cost of entering again: one taking apart more for each argument gone through again, which
          asks the way once more at each part. A command written again at 300 facts of two parts,
          which makes nothing, with concept's record there and a way that gives nothing: 39.3 ms,
          against 33.8 ms where no argument is entered again, 0.02 ms a fact (run tm6 of
          `D/code_review/stage3/decide2/p3g`; CPU, least of 60, three processes side by side, load 13
          to 14). With the way of the tests, which prints each part at which it is asked, 86.0
          against 58.7 ms, 0.1 ms a fact (tm7, load 18; 70–106 against 39–73 ms in 11 processes at a
          load of 9 to 27, `impl_review3_opus.md` 6): the difference is the way's own call. With
          concept's own way it is not measured.
        - Cost at a merge: the join of two indexes alone at 2,000 / 4,800 arguments in each parent
          (run tm5 of `p3g`; CPU ms, least of 10 in one process, load 17 to 19; in parentheses
          `Item_Net.merge` over entries that are equal by the argument alone). The same entries and
          one more: 10.9 / 28.9 (10.9 / 26.5). Every argument with a term more in the second parent:
          20.7 / 48.3 (13.0 / 31.7); in the first: 19.5 / 42.7 (14.8 / 32.3). The index then has an
          entry more for each such argument.
        - Not taken: an argument entered again without concept too, with three lines fewer; the
          command written again at 300 facts then takes 39.4 ms where it takes 31.0 (run tm1 of
          `D/code_review/stage3/decide2`, stock tree, least of 12, load 9 to 12).
        - Not taken: one entry for an argument, equal by the argument alone. At a merge the first
          import's entry then stays: with the entailment and the fact again in the second import
          only, a rule declared in the merging theory makes nothing and says nothing (ix2 F2 to F5
          differ on such a package). Not taken with it: the terms of both parents joined into that
          entry (`merge_index.diff`, `merge_index2.diff` of the package's `tests/out/review3`).
          They find what this finds. The first takes each entry that gets terms out of the net,
          which goes through all entries: 825 / 3,895 ms where every argument of the second parent
          has a term more, and 1.88 s for a command again at 3,000 facts after an entailment at
          each, where this takes 0.53 s (tm6). The second builds the net anew once: 38.5 / 86.8 ms
          there, 19.6 / 41.9 ms for one such argument, with about 30 lines more.
      - For an argument that the table and the limit of that moment do not take apart, the index has one
        term that every rule finds. Its parts are not known then, and the limit is an option: raising it
        is no declaration, and nothing renews an entry then (section 5, "Not completed"). Every rule
        declared later therefore asks such an argument. While it cannot be taken apart nothing is tried
        at it (3.3); once the limit lets it be taken apart, the rule is tried at its parts of then: after
        a raised limit a rule declared later reaches the fact by itself (dd1 B2: `declare rl [template]`
        makes `f.rl`).
      - So a rule finds by the index every recorded argument that it would find by going through all of
        them with the table and the limit of now: an entry has the terms of the table of now, or the
        term that every rule finds. A completion makes with the index what it makes without it (ix1 Y:
        1,430 random operations, changes of the limit among them).
      - Cost while a table at fault stays: each declaration of a template rule takes each such argument
        apart up to the limit and says nothing. With two dest rules that go round after a merge: 45 ms
        for a rule that fits nothing at 100 such recorded facts, 86–107 ms at 300 (0.3–0.45 ms a fact),
        0.7 ms after the `del` of one of the two (run dt4 T2; CPU, single runs at a load of 10). Each
        hand-over of such a fact costs the same (3.3).
      - Not taken: no term for such an argument. A rule declared after the limit is raised would not
        find it, and a completion would not make what going through all arguments makes. Not
        taken: the limit at which the taking apart failed kept with the entry; a mechanism for a state
        that the test at registration makes rare (3.3).
    - For the implementation: a recorded argument and a rule are transferred to the theory of the context before
      an instantiation, or an instantiation of a rule of one parent at an argument of the other fails without a
      word (`walk_record/r7_first.out`; `RSN` of two theorems of unrelated theories fails with "Cannot join
      unrelated theory certificates", `b2_first.out` of `D/review_1/decide_mechanisms`). The record stores its
      theorems through `Thm.trim_context`, as Isabelle's own tables do: without it each recorded theorem keeps
      the theory of its moment, 428 MiB in place of 19 MiB for one saturated fact at its limit (ruling R10,
      reported by `D/review_1/defense_walk-limits-5`). After 97 instances and 9 arguments the record holds
      27.5 KiB without the theorems.

### 4.2 The refusals R1–R5

- `[owner]` 15:39:30「赞同开关叫 auto_apply_templates / 赞同拒绝 12345 / 赞同用第 3 条取代 (a) /
  赞同(b) 作为第 4 条只放在 concept 那边；Minilang 下用户陈述的 fact 直接到包，只受第 3 条限制」.
  Of it stand the flag's name, R2 and R5, and that under Minilang a fact the user states goes straight to the package.
  The numbers 1–5 are those of `argument_premises_fable.md` (its section 0, point 2), whose way of instantiation
  is in section 11. R1 and R3 stand as his later decisions below have them, and R4 is no refusal of its own.
- **R1** `[owner]`. No rule is instantiated at an argument with a premise that the assumptions of the rule's trigger
  premise do not close (4.1 step 1). It is tested after the step of 4.3: the instantiation is dropped if a new
  premise is left. With
  `apply_templates?` nothing is said; with `apply_templates` it is an error (4.1 step 1).
  It covers an argument one of whose premises is its own conclusion (`A ⟹ A`).
- **R2** `[owner]`. No rule is instantiated at an argument whose conclusion is a schematic variable, or has one at
  its head: an explicit test before the instantiation, as `mk_atomize` leaves such a conclusion alone.
  2026-12-25 01:48:32「赞同 拒绝"结论是变量或以变量开头"的 argument」.
  Without it `False ⟹ ?P`, `?P ⟹ ?P` and induction rules fit every rule (run h2 D1–D4).
- **R3** `[owner]`, automatic applications only; by hand there is none (`r3_fable.md`). An instantiation is
  skipped if, after it, a variable that the template rule has in its trigger premise is *left open*: it still stands for
  a variable, or for a term headed by a variable. Skipped means: no instance, nothing is said.
  With (a), (b), (c) below. The wording approved on the earlier way of instantiation is in section 11.
  - On this definition, 2026-12-25 04:01:51:「R3.1 我不反对，可以同意」. It is accepted; if a better way is found, he
    is told (his meaning of 「我不反对」, confirmed for R3 on 2026-12-25 11:07:31:「可以」).
    On the way of computing, below, 2026-12-25 04:05:50:「R3.3 赞同，并赞赏此睿智」.
  - What it is for: an instantiation that leaves such a variable open gives an instance as wide as the rule
    (`⟦?g ∈ S; ?x ∈ G⟧ ⟹ ?g ?x ∈ K`).
  - The points:
    - It reads what the trigger premise's variable stands for after the instantiation, not which side was bound to
      which. So it
      does not depend on how the unifier writes `?f ≡ ?g` (run r1: 55 rows, the same answer whichever side has the higher
      indexes).
    - It covers a variable of one side identified with a variable of the other (`?g ∈ S ⟹ hom G0 K ?g` at
      `hom ?M ?K ?f`), and three things more:
      (a) a value headed by a variable: `hom (?F ?n) K f0` gives `?M := ?F1 ?n1`;
      (b) a variable that the instantiation did not touch, because a variable of the argument took the term around it:
      `grp ?A ⟹ hom ?A K f0` at `hom (addg ?R) ?K ?f ⟹ W ?R ?K ?f` gives `?A := addg ?R` and the instance
      `grp (addg ?R) ⟹ W ?R K f0`, as wide in `?R` as the rule;
      (c) with the step of 4.3, the variables of the trigger premise's assumptions count too, and R3 is tested after the
      step: `hom G0 K f0` at `⋀i. i ∈ ?I ⟹ hom (?G i) ?K (?f i)` leaves `?I` and gives
      `hom (DS ?I (λi. G0)) K (ds ?I (λi. f0))`.
    - Made: a value headed by a constant or a fixed variable, with or without variables inside (`?M := G ?i1` for the
      family `?i ∈ I ⟹ hom (G ?i) K (f ?i)`).
    - `[owner]` How it is computed: the rule carries one more premise `TERM (λz. z v1 … vn)` with the template rule's
      variables of the trigger premise. Every inference that instantiates the rule instantiates it too;
      after the instantiation its arguments are the values, R3 looks at their heads, and the premise is discharged. An Isar goal
      keeps its schematic variables so (pristine `Isar/proof.ML` 995–1017, `implicit_vars`).
      Cost: 6–8 µs once per rule at the declaration; per instantiation within 1 µs of his way.
      His way (unify the two conclusions outside `RS`) gives the same answers for `RS` alone at a template rule, at
      1–2 µs. It does not see the values that the step of 4.3 gives; and with parameters the bindings cannot be read one
      by one (`?g1 := λi. ?f`, or both sides get a new variable). Nor does his way go through a way
      of fitting. That the `TERM` premise reads right after such a way is the report's reasoning;
      `registries_fable.md` W5 ran it on a stand-in way; with concept's real way it is not checked (section 13).
    - Measured (run r3, synthetic goals): with the skipped instances of 64 facts `?g ∈ S ⟹ hom G0 K ?g` as
      `[simp, intro]`, `auto` on a goal it cannot prove takes more than 5 s against 0.0006 s; `?x ∈ ?K ⟹ ?x ∈ ?K` as
      `[intro]` makes `fast` run into the limit on every membership goal.
    - What it keeps out that a proof may want: laws for every member of a set (`⋀H. H ∈ A ⟹ subgroup H G`). In the two
      algebra libraries, of 100 quantified statements counted by eye 12 are of this kind; 33 are families and are made.
      The user states the member, or applies by hand.
    - Not R3's business: a trigger premise with a parameter and no assumption (`⋀i. hom (?G i) ?K (?f i)`) that takes a
      plain fact as a constant family; nothing is left open there; `[waits]` nor a fact without premises at
      a trigger premise with assumptions whose variables all get values (`c0 ∈ S0` gives
      `magma S0 (λx y. c0)`, 4.3; `impl_decide_2c_fable.md` A 5).
- **R4** `[owner]` is no refusal of its own: an entry of concept's table with a concept premise is an argument with
  premises and falls under R1. 2026-12-25 08:10:49:「R4 不再单列，可以」.
- **R5** `[owner]`, at the declaration of a rule. A trigger premise whose conclusion has a variable at its head is an
  error (15:39:30, above).
  `[waits]` For a trigger premise with parameters or assumptions (`dest_table_index_fable.md` §4.4, run t2 A3): R5
  reads the head of its conclusion under its parameters (`Logic.strip_assums_concl`, the judgment dropped). A
  schematic variable there is the decided error (`⋀x. x ∈ ?A ⟹ ?p x`). One of the trigger premise's own parameters
  there (`⋀p. p ?x ⟹ p ?y`) is an error too: no argument that passes R2 resolves into it (inferred; seven arguments were
  run). R5 is tested before the atomic
  check.
- `[waits]` The index of template rules (`dest_table_index_fable.md` §4; runs t3, t6, t7): the rules are kept in an
  `Item_Net`, each indexed by the whole rule and by the conclusion of its trigger premise under its parameters; the
  assumptions of a trigger premise are not indexed. An argument is looked up with its conclusion by
  `Item_Net.retrieve` (`Net.unify_term`), after R2, and the instantiation is tried at each rule given. The order among the
  rules is that of declaration: each rule is kept in the net with its number in that order, and the
  rules found at the parts of an argument are ordered by the number, as Isabelle orders the rules of
  `Bires.decls`, so that no look-up goes through all rules for the order, and a rule renamed keeps its
  place (`code_review/ruling.md` C12; body od1 of the package). At a merge the first import's rules, then
  those that only a later import has (`Item_Net.merge` puts the second parent's new entries behind,
  `item_net.ML` 67–70; `standin_findings_fable.md` B 4); with several imports, in the order of the import
  list (Isabelle merges the parents' data from left to right, `context.ML` 791, read;
  `standin_2_findings_fable.md` C 5). That order is not this report's, which
  leaves it open (its §4.1): it is the order by which the names `t`, `t'`, `t'1`, … are given (section 7, his
  「确认」 of 2026-12-25 12:41:50; `walk_record_fable.md`).
  - `Net.match_term` is wrong for 4.3: of 267 pairs of rule and argument at which resolution gives an instance,
    `unify_term` misses
    none and `match_term` 59, among them every argument with a schematic variable at a trigger premise with a
    parameter in a rigid position (`?x ∈ S0 ⟹ ?x ∈ R0` at `⋀x. x ∈ ?A ⟹ x ∈ ?B`). `unify_term` gives 6 pairs at
    which no instance is made.
  - A lookup costs 0.13–0.25 µs from 10 to 3000 rules, for each part; resolution with every rule 16–46 µs at
    100 rules and 360–1360 µs at 3000.
  - The whole rule as first index term is for the merge of two theories: with one trigger premise in 500 rules
    shared and 250 more each, 2.1–2.7 ms against 270 ms with the trigger premise alone.
- With `apply_templates?` no refusal of an argument is an error; with `apply_templates` R1 is one (4.1 step 1).
  R3 is for `apply_templates?`, R5 for the declaration of a rule.

### 4.3 Trigger premises with parameters or assumptions (`⋀x. A ⟹ B`)

- `[owner]` They are part of the design. 2026-12-25 02:03:56:
  「这是很重要的啊，你凭啥不做。“理由一：没有规则用它” 只是你没想到吧」.
- `[owner]` How a rule with such a trigger premise is instantiated: by standard `RS`, then a step that closes the
  new premises (step 3) by the assumptions
  `PT1 … PTm` of the trigger premise (`assumption_and_solvers_fable.md`). He accepts the design without holding it to be
  the best; a better scheme found later is put to him. 2026-12-25 05:51:10:
  「批准。我不反对的意思是我不确定这好不好，但可以接受这个设计。是暗示你如果之后发现了更好的方案啊的话跟我讲」.
  - The step: each new premise is closed by `assumption` with one of `PT1 … PTm`, where one unifies with its `PAj`; the
    order in which they are tried is the priority below. Where a new premise is closed by none, the instantiation is
    not made (R1).
    Where `PAj` and a `PT` have several unifiers, it goes as at `RS` (step 3, several unifiers): if nothing is made
    there, this `PT` does not close `PAj` and the next one is tried (row N14).
    The step belongs to the instantiation: it gives the trigger premise's variables their values, so it comes before R1 and
    R3.
  - At the rule `(⋀i. i ∈ ?I ⟹ hom (?G i) ?K (?f i)) ⟹ hom (DS ?I ?G) ?K (ds ?I ?f)` and the argument
    `?i ∈ I ⟹ hom (G ?i) K (f ?i)`, standard `RS` gives
    `(⋀i. i ∈ ?I ⟹ ?i1 i ∈ I) ⟹ hom (DS ?I (λi. G (?i1 i))) K (ds ?I (λi. f (?i1 i)))`, and the step
    `hom (DS I G) K (ds I f)` (`D/hhf/h1.out` row 1; the report's run a1, row 1).
    With a premise more, `⟦?i ∈ I; Q ?i⟧ ⟹ hom (G ?i) K (f ?i)`, nothing closes `Q ?i` and no instance is made (R1).
  - `[owner]` `PAj` is taken as atomic. So the assumptions of a new premise are `PT1 … PTm` and nothing else.
    2026-12-25 03:14:18:
    「PAj 为啥会是 ⋀x. Q ⟹ R 形状？你可以假设不会，PAj 一般都是 atomic 的。这样你的实现会容易一点。别钻牛角尖」.
  - `[owner]` Which `PT` is tried first for which new premise: his priority, run from the last.
    His priority, 2026-12-25 03:20:16, and the direction, 2026-12-25 03:31:54:
    「我建议你把第二条的限制改为优先：一个轮次，若第 i 个 PT 与第 j 个 PA 合一了，接下来看第 j+1 个 PA 时候优先从 i+1 个 PT 开始看，
    然后绕一圈回到第一个 PT 最后再看第 i 个，你觉得如何？」
    「赞同配对方向：用我的优先规则，从后配」.
    - The last new premise tries `PTm, …, PT1` in this order. When `PT` i has closed a new premise, the one before it
      tries `PT` i−1 first, goes on to `PT1`, then from `PTm` on, and tries `PT` i last.
      When no `PT` closes a new premise, the one before it tries them in the same order.
    - Why from the last: an argument's outer conditions come first, and the `PT` are the conditions next to the trigger
      premise's conclusion.
    - It matters where two new premises unify with the same `PT` or one new premise with two.
      At `(⋀x y. x ∈ ?S ⟹ y ∈ ?S ⟹ ?op x y ∈ ?S) ⟹ magma ?S ?op` and the argument
      `⟦?x ∈ S0; ?y ∈ S0⟧ ⟹ opn ?x ?y ∈ S0`, `RS` gives (the report's run a4)
      `⟦⋀x y. ⟦x ∈ S0; y ∈ S0⟧ ⟹ ?x1 x y ∈ S0; ⋀x y. ⟦x ∈ S0; y ∈ S0⟧ ⟹ ?y1 x y ∈ S0⟧ ⟹ magma S0 (λx y. opn (?x1 x y) (?y1 x y))`.
      Each new premise unifies with both assumptions, so there are four instances; one `assume_tac` on each takes
      `x ∈ S0` twice and gives `magma S0 (λx y. opn x x)` (row N2). The priority gives `magma S0 opn`.
    - Run (`priority_run_opus.md`, on the 37 rows of `assumption_and_solvers_fable.md`). N10,
      `⟦?i ∈ I; ?j ∈ I⟧ ⟹ hom (G2 ?i ?j) K (f2 ?i ?j)` at one assumption `i ∈ ?I`, gives
      `hom (DS I (λi. G2 i i)) K (ds I (λi. f2 i i))`. N5, `⟦?x ∈ J; ?i ∈ I⟧ ⟹ hom (G ?i) K (f ?i)`, gives
      `(⋀i. i ∈ I ⟹ ?x1 i ∈ J) ⟹ hom (DS I G) K (ds I f)`. N8, whose `PAj` is not atomic, is left as `RS` gives it.
      With R1 the rows that leave a new premise (N5, N8) give no instance.
  - What it was compared with is in section 11.
  - `[waits]` How the step is made (`dest_table_index_fable.md` §5; runs t4, t5): on the instance as a proof state.
    A new premise is tried against one `PT` alone: the other assumptions are deleted from that subgoal
    (`rotate_tac`, `eresolve_tac [Drule.thin_rl]`, as `filter_prems_tac` deletes assumptions, `tactic.ML` 205–218),
    then `assume_tac`, of which two results are asked; exactly one closes it. The step stops at the first new
    premise that no `PT` closes, and the instantiation is not made (R1). There is no clean-up after it: on the 43 rows it
    changed no theorem.
    - Isabelle has no function that selects an assumption by number; `Thm.assumption` gives the unifiers of all
      assumptions in one sequence. `Subgoal.FOCUS_PREMS` fixes the schematic variables that the step must give
      values to; `eresolve_tac` with the argument uses each `PT` at most once.
    - Against the run of `priority_run_opus.md` on 43 rows: 27 the same instance; 14 where that run left a new
      premise and the step gives no instance (R1); 2 where a pair has several unifiers and the step does not close.
    - Cost per instantiation, the step alone (m assumptions, k premises): nothing where m = 0 or k = 0 (0.1–0.5 µs);
      1.7–1.9 µs at 1 and 1; 13 µs at 2 and 2; 30–38 µs at 3 and 3; the resolution itself 2.0–8.1 µs.
  - `[waits]` A variable as an assumption of the trigger premise (`impl_decide_2c_fable.md` A 5; runs rs1 M3
    and z6 on the package). The assumptions of a trigger premise are unified as written, so one that is a
    variable, or has a variable at its head, closes any premise of the argument and takes it as its value.
    It is his exception as worded (4.1 step 1): the trigger premise's own assumption closes the argument's
    premise. No test is made at the declaration.
    - `(PROP ?P ⟹ hom ?M ?K ?f) ⟹ PROP ?P ⟹ img ?M ?K ?f` at `?i ∈ I ⟹ hom (G ?i) K (f ?i)` gives
      `?i ∈ I ⟹ img (G ?i) K (f ?i)`. The instance has the premise where the rule has `?P`; `consumes` is
      the rule's, lowered for the trigger premise. With two premises R1 refuses. At a fact without a
      premise `?P` is left open: R3 skips the instance automatically, and by hand it is
      `PROP ?P ⟹ img G0 K f0`.
    - An assumption with a variable at its head closes the premise as it stands, and nothing gives the
      argument's variable, lifted over the parameter, a value:
      `(⋀i. ?P i ⟹ hom (?G i) ?K (?f i)) ⟹ HP ?P ?G ?K ?f` at the same family gives
      `HP (λi. ?i1 i ∈ I) (λi. G (?i1 i)) K (λi. f (?i1 i))`, in both forms. A trigger premise with a
      parameter and no assumption does the same (4.2).
    - Not taken: an error at the declaration for such an assumption, like R5. It would refuse the first
      rule above, which gives a clean instance and is written on purpose.
  - `[waits]` A fact without premises at a trigger premise with assumptions gives an instance where the
    rule's variables all get values: `c0 ∈ S0` at
    `(⋀x y. x ∈ ?S ⟹ y ∈ ?S ⟹ ?op x y ∈ ?S) ⟹ magma ?S ?op` gives `magma S0 (λx y. c0)`, in both forms
    (`impl_decide_2c_fable.md` A 5; runs rs1 A4 and rs2 A4 on the package). Nothing is left open, so it is
    not R3's business. Such a rule fits every fact of its conclusion's shape; whether it is to be a
    template rule is its author's (3.2).
  - `[waits]` After the step, and before R3 is asked, the instance is freed of flex-flex pairs
    (`Drule.flexflex_unique`), as Isabelle does for a theorem that it stores; so are the theorem that
    comes out of the attribute list and the facts of the command. An instance with such pairs is another
    proposition for the record (`code_review/ruling.md` C10; body ff1 of the package). With it the case
    rs1 S E2 of the package is left open, as `WQ ?c (G (?i1 0)) K (f (?i1 0))`, where an instance was
    made with the pair on it, and at rs2 U14 `grp (?u c0)` becomes `grp ?u`.

## 5. Who applies templates

- **By hand** `[owner]` (section 6, where his words are): the attribute `apply_templates`, for the temporary
  use (in a proof; in the header of a block), and the command `template_instantiation`, for the lasting use in
  a theory and a local theory.
  - The attribute raises an error where Isabelle applies it to a visible theory, does nothing on a theory
    that is not visible, and acts in every proof context it is applied to.
    Its BFS runs under `forward_app_limit` in a proof and at the `assumes` of a goal, under
    `forward_app_limit_at_context` in the header of a block, and under N where it is written with `(limit N)`;
    that N then stays with the fact for its later automatic hand-overs (section 6, 2026-12-26 15:30:49).
  - The command makes the first layer of the fact handed over and what `template_chain!` brings in; written
    `template_instantiation (saturated) K` it goes on until nothing new is made.
  - What a chain rule hands on (section 6) has the form of the application in which its instance is made
    (4.1 step 1).
  - A rule declared after the fact was handed over, and a merge of theories: a fact handed over by the command
    on a theory, in a block of a concept or in an instance context gets the completion (under "Concept's own
    application" below; for the two blocks section 6, "a block of a concept"); a fact handed over by the
    attribute gets nothing at the declaration and meets the rule when it is handed over again (3.1).

  `[waits]` The attribute is a declaration attribute like any other, so what it does follows from where
  Isabelle applies it (`callers_fable.md` §5, run a1 on the stock tree with an attribute `mark` standing for
  it; run t2 of `D/theory_first_layer`; run n4 of `D/command_name`; `open_ends_fable.md` §8 and §9 (d), runs e8
  and e9 A of `D/open_ends` on the stock tree; `visible_theory_opus.md`, run v1 of `D/visible_theory`, for a
  theory that is not visible; the table of section 6 has each kind of command):
  - In a proof (`have`, `note`, `using`), at the `assumes` of a goal and in the header of a block (an
    assumption, the element `notes`) it is applied once, in a really visible context and never on a theory
    (t2 T4, T6, T7; n4). The instances are facts of that context and the lists act there. It speaks only
    where the context is really visible (4.1 step 1). "In a proof" is: where the fact is given before the
    method. Among the arguments of a method Isabelle applies the attribute 2 to 4 times
    (`review_decide_applying_fable.md` R17; section 6).
  - A `lemma` or `declare` outside a proof, at theory level or in a block, is applied four to six times: once
    or twice in the partial evaluation of the attributes (4.1 step 1), whose context is dropped, then on the
    theory, then on proof contexts that see the theory's data through `Proof_Context.theory_of`; in a
    `declare` the later ones carry no name hint (a1 T1–T4; t2 T1–T4). The application on the theory, which
    is visible there, is the error, and the command fails; in the applications before it the BFS has run
    (accepted, section 6): twice at a `declare` or `lemmas`, once at a `lemma`, an `axiomatization` or a
    `definition` (e8).
    For an attribute of another package that hands the fact over, the walks of these applications at theory
    level are of one layer and silent, and the one on the theory speaks (section 6, "One layer only").
  - In a stock named locale no application is on a theory while the theory has no interpretation of the
    locale, so the attribute is not refused there (section 6).
    It stays with the fact: instances are made where the fact is stated and again at every activation,
    without speaking, as its `[simp]` is declared again (a1 T6; t2 T5: five applications at the locale's
    assumption, three at a lemma, two for each fact at `context L begin`); in a bundle at every `include`.
    An `interpretation` or a `global_interpretation` at theory level applies it three times for each stored
    fact: on the theory, which is not visible there, so that the attribute does nothing (his decision of
    2026-12-26 11:58:28, section 6), and in two proof contexts that are not visible, where it acts. The
    command passes and the interpreted facts exist (t2 T5; e8; v1). `interpret` in a proof, `interpretation`
    inside `context begin … end`, and a `sublocale` whose target locale the theory does not interpret apply
    it in proof contexts only, where it acts. Where the theory has an interpretation of the locale, the
    attribute on a `lemma (in L)` is applied to the theory, which is visible there, and is the error at that
    lemma; the lemma first and the `interpretation` after it pass (e8; v1; section 6, the table).
  - The command at theory level, then the attribute in a proof at the same fact (e9 A; run t1 of
    `D/theory_first_layer`). The proof context has the theory's record: the fact and its first layer are
    passed, and nothing is made again. What the default form recorded as handed on and not opened is opened
    there, level by level under `forward_app_limit`, the count starting at the width the command counted,
    in either form of the attribute. Those instances are facts of the proof, named in the fact's sequence
    of names; the theory is unchanged. After the saturated form nothing is made.
    - After the default form: 2 made, 1 passed; the proof has 5 instances and its theory 3; `zh.hom_mult`
      reads in the proof and is "Undefined fact" in the theory; handed over again, nothing made. At the limit
      1: nothing made, 1 left, the stop said once. After the saturated form: nothing made, in both forms of
      the attribute.
- **Minilang and AoA** `[owner]` apply it to the result of each HAVE and OBTAIN and to the initial assumptions:
  13:31:15「Minilang/AoA 中会对每个 HAVE, OBTAIN，以及最初的 assumption 等每个都自动调用 `[apply_template]`」.
  - The place exists: `hand_over` in `contrib/Isa-Mini/library/proof.ML` (every new fact of a command and the assumptions at the
    start pass through it); today it applies the attribute that concept exports in its record `Concept.minilang`.
    The change is Minilang's zone.
  - `[waits]` Order (`callers_fable.md` §1; run h1 on a stand-in, stock tree): all facts of one command go to
    concept's extraction first, then all go to the templates, each theorem in the order of the batch, with
    `apply_templates?`. A batch is what one call of `note_thmss_handed` notes, the facts handed over at INIT, and
    the `if` assumptions of a HAVE. The two halves stand inside one `together`, so that the batch is the level 0
    of one walk (`reconcile_fable.md` §1; section 6), in place of that report's "each hand-over starts its own".
    - One by one, the instance depends on the order of the facts: at the rule
      `⟦mon ?S; hom ?S K f; ?x ∈ ?S⟧ ⟹ f ?x ∈ K` and a hook that removes a known `mon t`, `hom G K f` before
      `mon G` gives `⟦mon G; ?x ∈ G⟧ ⟹ f ?x ∈ K`, after it `?x ∈ G ⟹ f ?x ∈ K` (h1 M1–M4); and INIT's order is
      that of an index by proposition. With concept's real code: `post_processing_fable.md`, run p1.
    - With a walk for each hand-over an instance still depends on the order of the batch where its rule
      is instantiated at a concept fact of the batch (section 6, case B1).
    - Needed of Minilang's zone: the template half after the note that hands the batch to concept; the value
      `apply_templates_query` applied to each theorem with its name hint; no second note for it (a note would run
      the hook on indexed facts once more). Minilang's session does not import the package: it gets
      `together`, `apply_templates_query` and `is_instance` through the record `Template_Rules.minilang`
      (section 8; ruling R35).
    - Known with it: under `auto_apply_templates` the facts of one command are handed over one note after the
      other, so there the order counts (h1 N1, N2); the hook is called per fact, not per command.
- **The flag `auto_apply_templates`** `[owner]`, default off. When on, the hook on indexed facts applies `apply_templates?` at each note.
  13:31:15「此外需要一个 `[auto_apply_template]` configuration flag，默认关闭，一旦开启就会走那个已有的我们 hack 进去的 Isar 中的接口去自动对每个 note 调用 `[apply_template]`.
  这个机制可能依赖了 a feature package，但我们可以用 dyanmic dispatcher 的标准做法来支持。若 dynamic dispatcher 未被安装，那 `declare [[auto_apply_template]]` 时就报错」.
  - The hook is `Proof_Context.Indexed_Facts`, the hook of `auto_concept_extraction`, written for the concept patch
    (commit 66b51ce). By his decision of 2026-12-26 04:09:25 it is in the feature `template_rules` (section 8).
    `[waits]` One function is on it, the package's (`dispatcher_shapes_fable.md` §2; his words of 2026-12-26
    16:27:13 and 16:37:34, section 8). Concept adds none: it exports its function on indexed facts
    (`Concept_Reasoner.take_indexed`) as the field `indexed_facts` of the record `Concept.template_rules`
    (section 8), and the package's function calls it first. The hook's `add` takes a priority; the
    package gives 0, and nothing is ordered by it (`impl_stage3a_opus.md` 6).
  - `[waits]` "At each note" is: at each fact that a context indexes, which is a note in statement mode and the
    result that a block exports (`concept_integration_fable.md` §6 item 2; `Isar/proof.ML` 275–281 of the concept
    tree, read). An exported result is handed over like any fact, silently, since the context is not visible.
    Run on the package, on the feature's tree (body af1): `note`, `using`, `assume`, `have`, an exported
    result and the facts of a header are handed over, each theorem that is no instance; the facts of a
    theory and the opening of a locale are not.
  - Needed: one `@{provide_feature …}` line for the hook's `add`, in `src/Pure/template_rules_export.ML` of the
    feature's patch (section 8); the package asks for it with `@{optional_feature …}` (client syntax from
    `Performant_Isabelle_ML`).
    `[owner]` Adding the line: 15:34:00「赞同」. The line itself is B3's to decide (2026-12-26 03:26:40:「你自决」);
    B3 takes it as `callers_fable.md` §2 drafts it (the antiquotation takes a qualified name and by default the
    ML value of that name, `dynamic_dispatcher.ML` 142–178):
    `val _ = Theory.setup @{provide_feature Proof_Context.Indexed_Facts.add};`, of type
    `int -> (thm list -> Proof.context -> Proof.context) -> Context.generic -> Context.generic`.
    The line is written in the feature's private tree and is built and run there (section 8: the export is
    provided at the type asked for); the commit and the release of the feature are on his order, as for
    every feature.
  - `[owner]` The text of the flag's error names the feature and how to install it. 2026-12-26 03:26:40, his two
    wordings:
    「Cannot turn on auto_apply_templates: this Isabelle lacks the feature "<name>", run `conda install <package name>`」
    「auto_apply_templates is not available: this Isabelle lacks the feature "<name>", run `conda install <package name>`」.
    The feature it names is the templates' own (section 8; 2026-12-26 03:35:45). The text, approved word for word,
    2026-12-26 04:09:25 (「feature 名 template_rules 和上面这句报错文案 可以」):

        Cannot turn on auto_apply_templates: this Isabelle lacks the feature "template_rules", run `conda install isabelle-template-rules`
  - `[waits]` The flag is a boolean configuration option (`Attrib.config_bool`), and nothing else where the hook
    exists (`callers_fable.md` §2; runs f1–f3 on the stock tree). The package looks the hook up once, when it is
    loaded. Found: the option is registered and the package's function is added to the hook. Not found: the option
    is not registered, and its name is an attribute of the package with the syntax of a boolean option; it raises
    the error where it would turn the flag on and does nothing where it turns it off, so `= false` loads everywhere.
    - On the package (`impl_stage3a_opus.md`; one function, `setup_flag`, makes both flags): body af4 on
      the feature's tree (the syntax, the listing, scope, bundle, locale, interpretation, import, six
      merges) and body af_stock on the stock tree (the package loads; each error word for word; `= false`
      goes through; neither flag is listed as an option). Without the feature `print_attributes` shows
      the flag's name with the description `configuration option (not available)` (section 12 item 13).
    - Import, scope, locale, bundle and merge are those of every option. A theory that imports one that turned it
      on has it on and can turn it off; a TAT base that imports the library and turns it off wins in every order
      of imports (f2 TG2, TH2); of two parents that set it differently and do not import each other, the first in
      the import list decides (`config.ML` 144–146).
    - Facts of a theory are not indexed, so the flag does not reach a theory-level `lemma`. Turning it off takes
      nothing back.
    - Cost where both flags are off: two `Config.get` at each indexed fact, one for each flag. On the
      feature's tree an unnamed note of one theorem in statement mode, from ML, takes 1.47 µs with the
      package's function on the hook and 1.23 µs without it; a `note` command in a proof with 3,000 of
      them takes 40.7 and 40.6 µs (`impl_stage3a_opus.md` 4; CPU, the least of five runs each, load 6.8
      to 9.0). With `auto_apply_templates` on, a note of a fact that no rule fits takes 15 to 19 µs
      from ML, and 52 and 71 µs as a command (two runs).
    - Not taken: a plain option (no error can be raised at the declaration); an option whose one attribute is the
      package's (never listed by `print_options`); the option registered only where the hook exists and nothing
      else ("Undefined attribute" on stock, for `= false` too); a flag in data of the package.
  - `[waits]` At each indexed fact the package's function first calls concept's, where the record is found in
    the theory of the context, whatever this package's two flags say: concept's function has work with its
    own flag off too (`concept_reasoner.ML` 9038–9048). Then it acts for its own flags
    (`dispatcher_shapes_fable.md` §2; `callers_fable.md` §3; run h1 O1, O2: at the fact `mon G ∧ hom G K f`
    the other order leaves `mon G` on the instance; on the package body cr1 O1 and O2, with the record
    of the tests under concept's name). The order is written there, in one place; no priority is
    agreed between two packages. Each of the two hands the theorems over and each hand-over is a walk; the
    second starts at the width the fact has. Not taken: one walk with the fact as root for both packages; two
    functions on the hook, ordered by priorities; Pure asking both packages by name (section 11).
    - Cost, emulated on stock (run p1 of `D/dispatcher_shapes`; least of 7 rounds of 1,000,000 calls, load
      17–20, so orders of magnitude; µs per call): the lookup alone 0.074 found and 0.056 not found; one
      function that looks concept's record up and calls it 0.230, and 0.184 where no record is in the theory;
      two functions on the hook 0.169; one `Config.get` 0.073; an unnamed note of one theorem in statement
      mode 1.4 (run t1 of `callers_fable.md`). On the package, on the feature's tree with the real
      dispatcher (`impl_stage3b_opus.md` 4; CPU, the least of five runs, load 8.5 to 11.4): the look-up
      of the record 0.03; an indexed note with both flags off 1.255 without a record and 1.286 with a
      record whose function does nothing.
    - Known with it: concept's function cannot be on the hook without the package's (concept always imports
      the package); zone B's measurement "with concept's function off the hook" (section 6) needs another
      switch.
    - `[waits]` Pure's hooks to which only the package concept subscribes do not count as "between
      packages" and stay as they are, so this hook stays as stated here (decided by B3, to whom he left
      it, 2026-12-27 04:58:33:「交给你自决」; section 12 item 43, point 5, which has what is not taken
      with it).
  - Read in the concept tree, not run: a fact given by `using` is noted and indexed, so it passes the hook like a `note`
    (`proof.ML` 761–766, 196; `proof_context.ML` 1548–1556, 1584); the method `use N in …` notes nothing (`method.ML` 848–850).
    With both flags off nothing applies the templates at `using N` (`concept_reasoner.ML` 9036–9048 only returns rules to simp).
- **The flag `auto_apply_templates_at_context`** `[owner]`, default off. When on, the opening of a context, of
  a concept context and of an instance context applies `apply_templates?` to its assumptions, under the high
  limit `forward_app_limit_at_context` (section 6). 2026-12-26 10:29:22:
  「besides the flag for the auto application, 我想我们需要另一个 flag 以支持 context, concept/instance context 开块时
  自动对其 assumptions 作用 `apply_templates?` with a high limit」; 10:34:19:「两条是都定下」; the name, 10:42:17:
  「赞同这三个名字」.
  - `[owner]` It is turned on in concept migration's work and stays on in TAT, unlike `auto_apply_templates`,
    which is turned off in the TAT base when the port is finished ("The ported library" below). 2026-12-26 10:34:19:
    「新 flag 默认关，但在 concept migration 的工作中打开，且在 TAT 中继续打开」; 10:42:17:「你理解正确」.
  - `[owner]` With the flag off, concept's own application at the opening of a block of a concept or of an
    instance context stays as it is, under the ordinary limit `forward_app_limit` ("Concept's own
    application" below). The flag adds to it: the opening is under the high limit, and the assumptions that
    are no concept facts, and those of an unnamed context, are handed over too. 2026-12-26 11:08:55:
    「赞同，按你建议来」.
  - `[owner]` Without the feature's patch it cannot be turned on; the error is the approved sentence of
    `auto_apply_templates` with this flag's name in its place. 2026-12-26 10:42:17:「你理解正确」.

        Cannot turn on auto_apply_templates_at_context: this Isabelle lacks the feature "template_rules", run `conda install isabelle-template-rules`
  - `[owner]` The high limit holds for every BFS begun in the header of a block (section 6). So it holds also
    where the hook of `auto_apply_templates` hands a header's assumption over (`block_limit_fable.md` §6
    item 4).
    `[owner]` Unless `(limit N)` is written on that assumption: then N holds for it at the later automatic
    hand-overs too (2026-12-26 15:30:49:「4. 好」; section 6, at `(limit N)`).
    `[waits]` (`review_decide_applying_fable.md` R16) The clause is for a walk that a later declaration
    causes: in the ordinary case, after `h [apply_templates (limit 50)]`, the hook's hand-over of `h` finds
    nothing to do.
  - `[owner]` What is handed over under this flag: the assumptions of a header, those of `defines` included,
    automatically; the facts of the element `notes` not. A fact of `notes` is handed over where
    `[apply_templates]` is written on it by hand (`context notes K' [apply_templates] = K begin`).
    2026-12-26 11:59:57:「4. 按你建议来」 (4: this).
    `[waits]` In detail (`open_ends_fable.md` §6 (c); runs e6 and e9 C of `D/open_ends` on the stock tree):
    - Handed over: each theorem of each `assumes` clause, named or not, and the facts of `defines`, which
      are assumptions of the context. The test is that the theorem is among `Assumption.all_prems_of` of
      the context. Not handed over, beside the facts of `notes`: the facts of an included bundle. A fact of
      `notes` gets its instances also under `auto_apply_templates`.
    - Run e6: one header with `includes`, `assumes` (named, unnamed, two propositions, a conjunction, `⋀x`),
      `defines` and `notes` indexes 9 facts; all 7 assumptions (the definition `dd ≡ n + 1` among them) are
      among `Assumption.all_prems_of`, the two facts of `notes` are not. The test "is its own hypothesis"
      is wrong for `⋀x. Q x n`, which is indexed as `Q ?x n`. A bundle's fact is not indexed by the header
      (e9 C).
    - On the package, on the feature's tree (`impl_stage3a_opus.md`; body af2): such a header hands
      its 7 assumptions over and neither the facts of `notes` nor those of the bundle (C2); with
      `auto_apply_templates` on too, the facts of `notes` as well (C3); a header of a nested block
      hands over its own assumptions (C5); the header's flag set from ML does the same for a command
      of another package.
    - The names by hand and by the flag differ at a fact of `notes`. In
      `context notes K' [apply_templates] = k begin` the instance is `k.ra` (af2 C6); under
      `auto_apply_templates` it is `K'.ra` (af1 H). The attribute gets the theorem before the note
      names it and the hook after it; it is the naming by the name hint (section 7, "How an attribute
      knows a name"), as at `note K [extract_concepts] = L` ("How concept hands on", below).
    - An assumption with a parameter, `hall: ⋀x. R x n`, is handed over as `R ?x n` and rarely gets an
      instance under the flags: the form is automatic, and R3 skips an instantiation that leaves a
      variable of the trigger premise standing for `?x` (4.2; af2 C2: no `hall.rr`). By hand in the
      header, `assumes hall [apply_templates]: …`, R3 is not asked.
    - Known: an assumption of an outer block noted again in a nested header (`notes h' = h`) is among
      `Assumption.all_prems_of` and is handed over too. It makes nothing where `h` was opened before
      (af2 C5: no `h'.ra`); with the flag turned on only between the two headers its instances would
      be named under `h'` (inferred).
  - `[waits]` Where the feature's patch is missing (`open_ends_fable.md` §6 (a)): the mechanism is that of
    `auto_apply_templates` (above; runs f1–f3 of `callers_fable.md` for that flag; on the package body
    af_stock for both), made by one function of the package for both flags. Where the exports that the flag's function
    needs are found, the flag is a boolean configuration option (`Attrib.config_bool`) and nothing else.
    Where they are not, the option is not registered, and its name is an attribute of the package with the
    syntax of a boolean option; it raises the error above where it would turn the flag on and does nothing
    where it turns it off. The exports this flag needs are the hook's `add` and the reader of the header's
    flag, that is of the flag of the context that `context … begin` sets while it elaborates its header
    (section 6); both come with the feature's patch.
  - `[waits]` By which means the package acts in the header of `context … begin` (`open_ends_fable.md` §6
    (b)): through the hook on indexed facts, and it knows the header by the header's flag; both are needed.
    - The package adds one function to `Proof_Context.Indexed_Facts`, once, for both flags and for concept's
      function. At each indexed fact: first concept's function, where its record is found (above); then,
      with `auto_apply_templates` on, every theorem that is no instance is handed over with
      `apply_templates?`; else, with the header's flag set and `auto_apply_templates_at_context` on, the
      theorems that are assumptions of the context are handed over with `apply_templates?`; else nothing.
    - The limit is that of the fact handed over, read when the walk begins (`standin_2_findings_fable.md`
      C 2): `forward_app_limit_at_context` where the header's flag
      is set, unless a `(limit N)` is recorded with the fact (section 6; `review_decide_applying_fable.md`
      R16). So a header's assumption is handed over once, under the high limit, whichever of the two flags
      is on. The attribute written by hand on the same assumption comes first, and the hook's hand-over
      then goes through the record and finds nothing to do: without `(limit N)` the attribute's walk ran
      under the same high limit, and with `(limit N)` the hook's walk has N.
    - Known with it: the facts of one header are handed over one after the other, as under
      `auto_apply_templates` (run h1 N1, N2 of `callers_fable.md`).
    - Read: the patch invokes the hook exactly where a fact is added with `index = true` (feature tree,
      `Isar/proof_context.ML` 1119–1132), and a header's elements are activated in statement mode
      (`Isar/expression.ML` 510–519). A goal's `assumes` is indexed in the same way (e6), so the hook alone
      does not tell a header from it. `context L begin` indexes nothing, so the flag does not reach the
      opening of a named locale.
    - On the package, on the feature's tree (`impl_stage3a_opus.md`). Body hd1 has the change of Pure
      alone: the header's flag is set around `includes` and the elements of a header, in a nested
      block and in a block of a locale too, and not at a goal, in a proof, at `locale`, at `class`
      and at `lemma (in L)`; a header that fails leaves it off. Body af3 has the limits, with a chain
      of 120 rules: by hand and by either flag the high limit in a header and the ordinary one at a
      goal and in a proof; `(limit N)`, also at a later hand-over in the header; a rule declared in
      the block; a header that fails. Body af_stock has the ordinary limit in a header on the stock
      tree.
  - `[waits]` The opening of a block of a concept and of an instance context under this flag is for concept's
    zones A and C to design: where its own application stands, and which assumptions it hands over itself.
    What the package offers them is in section 8. No limit is given with a hand-over: the header's flag says
    which limit a walk begun there has (ruling R23).
  - `[owner]` A command with `(in C)` reads the high limit too. As concept B2 reports his words, 2026-12-26
    16:08:46:「我改变主意了，接受 lemma (in group) 享受高上限」.
    `[waits]` With it (ruling R23; as concept B2 reports): concept sets the header's flag at every opening,
    by its own path, exactly where `auto_apply_templates_at_context` is on (two lines in `as_statement`; no
    change of Pure by concept, which uses only the flag's setter and restorer and the flag as `Config.T`).
    The flag and the options are read in the theory at the opening, so an `opening b` does not act on that
    opening.
  - What is not checked of the change of Pure and of the hook under the header's flag is in section 13.
- **The ported library** `[owner]` turns `auto_apply_templates` on, and `auto_concept_extraction` too where needed; when the port
  is finished, `auto_apply_templates` is turned off in the TAT base and `auto_concept_extraction` stays on there.
  On how the library's plain Isar steps get their instances:
  16:10:52「建议在移植的库里开启 auto_apply_templates / 需要的话开 auto_concept_extraction 也行 /
  等移植结束后在 TAT base 中全部关闭」; on `auto_concept_extraction` in the TAT base, 2026-12-27 14:04:17, in E2's
  session:「赞同 TAT base 里保留 auto_concept_extraction 打开」.
  `auto_apply_templates_at_context` is on in concept migration's work and stays on in TAT (above).
  - The nine steps of the library that fail under import's direction check are plain Isar with both flags off (zone B's judgment,
    `concept_B1_mepo_2026-12-20/activation_judgment/zone_B_judgment_2026-12-24.md`, question 8); each gives its fact
    only by `using`. The cost with the flag on is to be measured in the library.
  - Which flag serves which of the nine, as E2 reports from the review of its plan (2026-12-26; the library text
    read, not run): four rest on an assumed `subgroup N` or `subgroup M` (`coset.thy` 15, 20, 28; `equality.thy`
    64), and `auto_apply_templates` alone serves them; three rest on an assumed `normal M` (`equality.thy` 38, 40,
    42) and need `auto_concept_extraction` too, since their trigger premise is about `subgroup` and it is concept
    that puts `subgroup M` into the intro table and hands it on; two are in the obligation of a
    `concept_instance` (`ring_sub.thy` 19, `module.thy` 64) and need no flag, since concept takes the conditions
    in there with extraction on (design C 8.1). So the library needs both flags, which his sentence covers.
    E2's plan asks for the library chain with each flag alone and with both off as an acceptance condition.
- **Concept's own application** `[owner]`: concept applies the templates each time it adds a concept intro rule to
  the table. 13:31:15, on chain rules:「很有趣的想法。其实我想，由于我们现在讨论的机制会是 concept 的依赖，
  我们可以在 concept 的前向激活中，或者说每次添加一个 concept intro rule 进表时自动作用 apply_template 你觉得好吗？」.
  His words name no kind of table. Of the narrowings below, (c) is accepted by him; for the table of a theory,
  (b), the completion at theory level is taken, and the template application there goes one layer
  (2026-12-26 12:44:06, section 6, "One layer only").
  - The table of a context: in proofs, in unnamed contexts, and at the opening of a block or an instance context,
    whose axiom enters the intro table. At an opening it is under the ordinary limit `forward_app_limit`,
    and under the high limit where the flag `auto_apply_templates_at_context` is on (above, 2026-12-26
    11:08:55).
  - R3 holds for this application (4.2). It is measured before it is fixed (design B 21).
  - `[waits]` (`callers_fable.md` §4, in the form of the one walk that B3 took under his word of 2026-12-25
    14:37:28, section 6) Concept hands to the templates every entry that its forward extraction of a fact
    handed over puts into the intro table of a context. It hands them over with `apply_templates?`. Each is
    a node of the next level of the walk that the fact started, under the fact's name and chain.
  - `[owner]` (a) A rule written in a block without a pattern (3.1) gets its instance at each opening of that
    block, where the axiom is such an entry; there is no special rule. It is B3's to take, with its two costs
    (design C 11.1 changes; what an opening costs, below). 2026-12-26 07:42:26:「既然都不用我定就别给我定了」.
    His reading, 2026-12-24 14:39:46:
    「打开块的时候，这条公理不是会加入到 concept intro rule table 中吗？那不是就会触发 `[apply_template]` 吗？」.
    What an opening costs is the rule's attribute list (100–280 µs per instance; the instantiation 4.4–6.7 µs); nothing is
    kept between openings.
  - (b) Where a theory's table is written (registrations, passes for rules declared late, completions, merges):
    concept hands the entries over there too, with the completion at theory level that he took (below).
  - `[owner]` (c) Not inside simp and proof methods (the handler of simp, the premises of `concept_fact`, host
    premises): there is no walk, and they run in a context that is dropped (for simp's handler more exactly:
    its context lives for that run and its work is cached; `concept_integration_fable.md` §6 item 3). 2026-12-26 03:34:34:
    「接受 1. simp 和证明方法内部」. For `[concept_attribute]` he ruled so on 2026-12-20 14:03:03
    (`CONCEPT_ATTRIBUTE_PLAN.md`:「1. 接受」, nothing is registered during simp). Lost: a premise of the goal that
    only simp assumes gets no instance.
  - `[owner]` On (b): two kinds of application are told apart: one inside a proof context lives in that local
    context only, one at the global theory lives under the theory. 2026-12-26 03:41:39:
    「于是我们区分两种 template application：在 proof context 内的 application 只活在 local context 内；在 global theory 的
    application 则能活在 theory 下」.
  - `[owner]` The completion at theory level (a rule declared after the fact; two theories merged) is taken: at
    the declaration of a template rule and at the beginning of a theory that merges theories, the recorded
    facts that the rule may fit and has not met are handed over again; concept hands the entries it writes
    into a theory's table to the templates. 2026-12-26 06:19:06:「采纳 theory 补全」. The other points of "The
    completion" below are the report's. Below theory level a declaration does not complete (3.1, taken under
    his leave of 2026-12-26 09:36:32).
  - `[owner]` In a completion, as in every walk, the first layer of forward application from the root is
    always carried out, also where the limit is passed. 2026-12-26 06:25:43, of the completion at theory
    level:「一如既往，从 root 开始的第一层前向作用是始终进行的，即便 BFS limit 已经超过」.
    How far a completion goes below the root is his later decision of 2026-12-26 12:00:17 (below).
    - `[owner]` It is the one rule of every walk and no new rule of the completion.
      2026-12-26 06:32:15:「这个规则不是统一的一如既往的吗？并不是什么新规则吧？」.
    - `[owner]` The first layer is always whole: a rule declared later is always applied at a fact handed over
      itself, whatever its width, and the count may pass the limit by it. 2026-12-26 07:44:42:
      「赞同第一层永远完整」. His ruling of 2026-12-25 15:06:23 (section 6), that an argument whose width is at
      the limit gets nothing from a rule declared later, holds below a fact handed over. With his decision
      of 2026-12-26 12:00:17 (below) it has no case left at theory level.
    - `[owner]` At an argument recorded as saturated (`template_instantiation (saturated)`, section 6) the
      completion goes on below it: what a new instance hands on is opened in turn, without
      `forward_app_limit`, until the limit of that form is passed; then a warning is given. 2026-12-26
      10:32:26:「2. 此时建议警告。补足直到超过 the limit 而后警告」; 10:35:06:「确认第 2、3 点按我的提议定下」.
      It is held against the count of its fact. 2026-12-26 11:17:10:「赞同按 fact 的总计数算」 (section 6).
      A round that the loop detection sees is cut there after one round, with the warning of a loop (section
      6, "A loop of template rules in a saturated application"). 2026-12-27 11:42:02:「16. 可以」.
    - `[owner]` How far the completion goes below a fact handed over: it gives what the rule declared first
      and the command written after give, so that a theory's instances do not depend on which of the two
      came first. 2026-12-26 12:00:17:「5. 按你建议来」 (5: this).
      - For a fact handed over by the default form of `template_instantiation`: its first layer, and what
        `template_chain!` brings in at distance 0; nothing below a chain rule without `!`, where the default
        form does not go.
      - For a fact handed over by `template_instantiation (saturated)`: everything, to the end, held against
        the fact's count, with the warning where the limit is passed (above; section 6).
      - `[owner]` For an entry that concept handed over on a theory: as for the default form. 2026-12-26
        12:44:06, with his words in section 6 ("One layer only outside a proof").
      - An example: `template_instantiation zh` with `zh: ring_hom ZZ Z5 red` and the chain rule
        `to_monoid: ring_hom R S f ⟹ monoid_hom (mult R) (mult S) f`. A law
        `hom_mult: monoid_hom G H f ⟹ f (x * y) = f x * f y` declared later is applied at
        `monoid_hom (mult ZZ) (mult Z5) red` where `to_monoid` has `!` or the fact was handed over
        saturated, and not where `to_monoid` is a `template_chain` without `!` under the default form.
      - `[waits]` Known beside his sentence, for him to know (`review_2/ruling.md` S6; walk-3; section 12
        item 45): it has an exception where the rules with `!` make a cycle. Where two ways then reach one
        argument at distance 0, the argument is taken on the way that arrives first, and a theory can have
        an instance in one order of declarations, imports and commands that it lacks in another (section 6,
        "What remains"). The way round is to hand over that argument itself. Where the rules with `!` make
        no cycle, as `group_hom ⟹ monoid_hom`, the sentence holds in every order.
      - `[waits]` Known beside his sentence too, for him to know (`impl_decide_sat2_fable.md`; run sat6 3g of
        `D/impl_decide_sat/work/d8`; section 12 item 50): at a saturated fact, a rule that goes round and
        is declared after the command gives a round more than the same rule declared before it, where an
        argument of its round was first opened by a longer way than the rule's own (section 6, "A loop of
        template rules in a saturated application"). Where one way leads to each argument of the round,
        the sentence holds in every order.
  - **The completion** `[waits]` (`completion_fable.md`, runs c1–c5 and i1 on a stand-in, stock tree; as
    `open_ends_fable.md` §1, §3 and §9 (b) have it with the decisions made since, runs e1 and e8 of
    `D/open_ends` on a stand-in, stock tree, no build; every timing was taken at a load of 8–28 on 14 cores,
    so the absolute times are not reliable; the counts are).
    - Where: at theory level only (3.1). What the command handed over in a block of a concept or in an
      instance context is recorded in the theory under the block's name and is due with the theory's own;
      the completion makes those instances in the block, which it opens on the theory (section 6, "a block
      of a concept").
      - In a block that is open when the completion runs (ruling R2; run j2 of `D/review_1/judge`, runs d1 of
        `D/review_1/defense_isabelle-facts-2` and of `D/review_1/defense_user-semantics-4`): the instance is
        there by its name at once; what its list declares (`[simp]`) acts in that block only after its `end`.
        The block's contexts took their copy of the simpset and of the record when the block was opened.
      - Isabelle's own locales do the same: after `interpretation i: L c`, a `lemma foo [simp]` written in an
        open `context L begin` gives `i.foo` by name at once, and `simp` uses it only after `end`.
      - The ways in the rest of the block: cite the instance (`simp add: K.law`); hand the fact over in the
        proof (`using K [apply_templates]`); or write the command again in the block. The command reads the
        lasting record of its context (4.1 step 10; `review_2/ruling.md` S1), makes what that record lacks,
        and binds no name that already holds these very theorems (section 6): the instance is then noted
        without a name, its list acts in the block and after `end`, and the command written once more makes
        nothing. The same in a block of a concept and in an instance context, whose contexts have the
        block's part of the record as it was at their opening (section 6, "a block of a concept", point 4,
        "Read"; `standin_2_findings_fable.md` A 1).
      - Known with the lasting record (`review_2/ruling.md` S1; runs rp1 and rc1 of
        `D/review_2/defense_command-1`): where a walk of the attribute, of a hook or of concept's hand-over
        made the first layer of a fact in the block before the command, as for a fact handed over in the
        header, the command makes that first layer a second time in the block and its list is applied
        again; the theory gets the same facts with and without the header's hand-over.
      - The same holds for an entry that concept hands over on a theory while a block is open (inferred).
      - His sentence of 2026-12-26 12:00:17 (above) is about a theory's instances: after `end`, and in every
        later block, both orders give the same.
    - When: at the declaration of a rule, in the application on a theory (`template`, `template_chain`,
      `add_rule`), the recorded arguments at a part of which the rule is not settled and has a unifier
      now (found by the index; `code_review/ruling.md` C9) are handed over
      again; at a change of the table of dest rules (below); at the beginning of a theory that merges
      theories the same, for each rule that not every parent has, once for the theory (below). A theorem
      declared again with another list is a rule that no recorded fact has met (section 8). A registration
      made while a walk runs on that theory (the list of an instance registers a rule, 3.2) is completed when
      that walk has ended; the walk is not entered a second time (`standin_findings_fable.md` B 11; run d1
      of `D/joined_standin_2`, the nested `template` with the rule declared last).
    - What is handed over again, by his decisions above:
      - a fact handed over, always: its first layer is made whole whatever its width, with what
        `template_chain!` brings in at distance 0;
      - an argument recorded as saturated: the completion goes on below it without `forward_app_limit`,
        held against the count of its fact, until the limit of the form is passed; then the warning.
        `[waits]` How (ruling R25; run j2 K1 of `D/review_1/defense_implementability-2`): the saturated fact
        itself is handed over again, saturated, in place of each argument that is due, so that the count, the
        limit and the names are the fact's own. It costs one pass over that fact's arguments for each late
        rule that fits (15 ms at 101 arguments on a stand-in that keeps its record in a plain list).
        `[waits]` Which fact that is (`review_2/ruling.md` S4; walk-1): the due arguments give their facts
        by the set of facts (4.1 step 10), and each of those facts is handed over again once, in its own
        form and under its own N: a fact of the default form with its first layer and distance 0, a
        saturated fact to the end, held against its own count. It is not the fact whose sequence of names
        the argument continues, which may be a fact of the default form;
      - no other argument below a fact handed over by the command: what a chain rule without `!` made
        under the default form stays recorded as handed on and not opened, unless a rule with `!` also
        reaches it at distance 0 (ruling R6, section 6);
      - at a fact that concept handed over on a theory, as by the default form of the command: its first
        layer and what `template_chain!` brings in at distance 0, nothing below a chain rule without `!`
        (his decision of 2026-12-26 12:44:06, section 6, "One layer only"). `[waits]` An entry that concept
        puts for an instance that a rule's list handed to it is behind the first layer and is not such a
        fact (section 6, "One layer only").
      - `[waits]` How the record has such a fact (`impl_decide_sat4_fable.md` 1; run nz1 of
        `D/impl_decide_sat/work/p2`, a copy of the package with the changes marked `DECIDE9`; the second package
        is the stand-in `Cpt5`). In the walk that a fact handed to concept begins, each template node that
        concept's step hands on is an entry, and an entry is a fact handed over to the templates (his 2026-12-26
        12:44:06: "handed over itself"). So it is opened as a fact handed over is, also where no rule is due at
        it, and the record then has it as an argument and among the facts handed over; and what the walk
        reaches at it or below it has the entry in its set of facts, not the fact handed to concept (4.1 step
        10). A rule declared later, and a merge, then find the entry due and hand it over again in one layer.
        - Without the two the entry is not completed (run nz1, `gk: gr a` declared `[extract5]`, the second
          package's rule `gr x ⟹ grp x`): a law at `grp` declared after the fact, a law at `gr`, a law at what
          a chain rule with `!` gives at the entry, and a merge of the fact and the law each make 0. The set of
          facts of `grp a` then has `gr a`, the fact handed to that package; the completion hands over again,
          as template arguments, the facts of that set that are among the facts handed over to the templates.
          `gr a` is not among them; and where it is, a rule having been applied at it as its own entry, its
          walk as a template argument does not reach the entry (X2'). With the two each case gives what the
          rule declared first gives.
        - `[waits]` An entry that the walk only passes, because the walk of another fact opened its argument
          before, is recorded as handed over too (decided by B3, from the point above and from 4.1 step 10,
          "The set of facts": a fact handed over is recorded so also where its walk passes its argument;
          `impl_decide_left_2_fable.md` 2). With the second package a stand-in:
          `template_instantiation (saturated 2) h0` has reached `grp a`; `declare gk [extract5]` with
          `gk: gr a` then passes the entry `grp a`; a rule declared later that fits `grp a` is made there, as
          where it is declared before both.
        - `[waits]` An entry that the declaration of a command carried below an instance is such an entry
          too, once its fact is handed to that package itself (`rereview_opus.md` F1; body eh1 of the
          package). With `tg [template [extract5]]`, `template_instantiation h`, where `h.tg` is `gr a`,
          and then `declare gk [extract5]` with `gk: gr a`: a rule declared later that fits the entry
          `grp a`, or one met at a merge, gives its instance there, as where the rule comes first or the
          fact is handed to that package before the command.
        - `[waits]` An entry that a walk under the limit refuses at the limit is not recorded as handed over
          (`impl_decide_sat5_fable.md` 2; body re1 of the package): its argument is not opened, and the
          record has a fact as handed over only with its argument. It is left as every node that the
          limit refuses: the stop is said and recorded for the fact handed to concept, the node of that
          fact has the entry as handed on, and the entry is opened when that fact is handed over again
          under a higher limit. A rule declared later does not reach it before.
          - No way of a user leads to such an entry in a record that a completion reads. On a theory a
            hand-over without a depth is of one layer, where the limit refuses no entry. A walk under the
            limit runs in a proof, in `context … begin`, in a named locale and in a header; no completion
            reads the record of such a context, and the part kept under the name of a block of a concept
            is written by the declarations of commands alone, which write a fact as handed over only
            where they write its argument. `Template_Rules.hand_over` gives no depth.
          - The walk's own function with the depth "under the limit" makes one on a theory (re1 A: the
            second package's step gives three entries at the limit 6, two template steps use the count up,
            the third entry is refused). Recorded as handed over without its argument, that entry made a
            rule declared later that fits it end in `exception Option` in the completion. Now the rule
            makes nothing there and nothing is said, and with the limit at 20 and the fact handed over
            again the entry has both its instances.
        - Nothing of this holds for an entry of an instance that a list handed to concept: it is not opened in
          a walk of one layer, and a law declared later makes nothing at it (X6; the sentence before this
          point).
        - Cost: an entry at which no rule is due has an argument, a place among the facts handed over and a
          node in the record, as a fact has that the command hands over where no rule fits. Not measured.
    - "Handed over again" is the walk's rule for an argument opened before (section 6). The form in which the
      fact was handed over decides R3 (by hand if any of its hand-overs was, also after a merge, 4.1 step 10); its instances
      continue the sequence of names of its fact; the list is applied.
      Nothing is made twice, nothing is taken back, no error is raised.
    - The completion at the beginning of a theory (`open_ends_fable.md` §1, run e1). It is one function of
      the package in `Theory.at_begin`, as Isabelle completes class relations and arities (`thm.ML`
      2692–2759) and `Plugin` data (`Tools/plugin.ML` 119–183).
      - It is made once for the theory. The function has nothing to do where the theory has one parent,
        where nothing is due, or where the completion of this theory has been made. Otherwise it records
        that it is made, hands over again what is due, once, and gives the theory back.
      - "It is made" is theory data that holds the long name of the theory at whose beginning the completion
        was made; a theory has made its completion where that name is its own. `Code` makes its data once
        per theory in this way (`Isar/code.ML` 466–483, read).
      - What it leaves is left as any hand-over leaves it and is not due again in that theory: an
        argument below a saturated fact whose count has passed the limit of its form; an argument dropped
        at the dest limit and an instance that failed in a post-processing hook, neither of which is
        recorded as opened (3.3, 4.1 step 6; inferred).
      - What is left is taken up when it is next handed over: by the command written again (for a saturated
        fact, with a larger limit), by a hand-over in a proof, or by the declaration of a later rule that
        fits a recorded argument of the fact. For a saturated fact "after such a warning" of section 6
        stands, and the merge's warning is given once for each fact, since the completion is made once.
        `[waits]` An argument dropped at the dest limit is taken up by no later template rule: no rule is
        tried at it while it cannot be taken apart (`impl_decide_2a_fable.md` A 2; run g3 10, 10a and 10b of
        `D/impl_decide_2a/work`). Where it was opened before, the record has it, and a change of the table
        of dest rules that gives it parts again hands it over again (below, "A change of the table of dest
        rules"); a template rule declared after the limit is raised finds it by the index and is tried
        at its parts of then (4.1 step 10, "What the index has for an argument";
        `impl_decide_2d_fable.md` A 1). Where it was dropped at its first hand-over, nothing is recorded
        of it (3.3), and no
        declaration reaches it: not a later rule, not the `del` of the dest rule at fault, not a raised
        `template_argument_dest_limit`. The fact is handed over again, by the command or in a proof.
        - The runs. A dest rule declared late that goes round on one of two recorded facts: the warning at
          once, the other fact completed (1 instance); a later template rule says nothing at the dropped
          fact; `del` reaches it (2 instances). A fact dropped at its first hand-over, and the same below a
          saturated fact: `del` makes 0, a later rule 0, the command written again 2.
        - In a document the usual repair stands before the command, which then runs again by itself; the
          difference shows only where the repair is written after it (inferred).
        - Not taken: a dropped fact recorded as reached without parts, so that `del` completes it. It
          changes his sentence of 2026-12-25 11:07:31 (3.3), serves one of the two causes only (a raised
          limit completes nothing either), and is a mechanism for a case that the test at registration
          makes rare.
      - It needs no order with concept's function there: `Theory.at_begin` applies its functions until none
        has anything to do (`apply_wrappers`, `theory.ML` 83–84, called at 203), and once loses nothing
        (inferred): after this completion, a rule and a recorded argument that have not met arise in that
        theory only by a declaration or a hand-over, and each settles its own pairs.
      - Where a completion leaves an argument below a saturated fact, the limit of that stop is kept with
        the fact as the limit of every stop is (section 6, "The walk through the record"), so that a walk in
        a proof under a limit not above it says no stop of its own. The warning of the cut completion is
        not under that rule: it is given at each declaration or merge whose completion is cut (section 6,
        "After such a warning"; `standin_3_findings_fable.md` C 1). The fact handed over again under a
        higher limit is walked through the record like any fact (`review_decide_mechanisms_fable.md` R22).
      - Run e1 (`emul_s.ML` of `D/saturated` unchanged): where the completion makes the first layer only,
        it ends by itself, and outside the saturated form no argument is left at a limit on a theory.
        At a saturated fact past its limit (2,000) with a law from another parent, held against the fact's
        count: made once, it makes 1 and leaves 326, with 655 instances in all; made again, each round
        makes 0 and leaves 326, and repeated until nothing is due it does not end.
      - Isabelle's locales are not completed at a merge (run i1 L2: an interpretation in one parent and a
        `sublocale` in the other leave `i.b_le` undefined in the merge, in both import orders).
    - What it says (`open_ends_fable.md` §3, run e8). A completion speaks as an automatic application: it
      never gives the messages of the form by hand (the error for a part with a premise, "No template rule
      applies …", several unifiers), whatever the form in which the fact was handed over; that form still
      decides R3.
      - At the declaration of a rule at theory level (a template rule, a chain rule, a dest rule, `add_rule`
        from ML) the completion is made in the application on the theory, and its messages are given
        there. The warning of a saturated completion that is cut (section 6) is given always, whatever the
        visibility, once for each fact. So is the warning of a loop where a template step cuts a round at a
        saturated fact (section 6, "A loop of template rules in a saturated application"), at the
        declaration whose completion cuts it (`impl_decide_sat2_fable.md`). The warnings that both forms
        give (the dest limit, the bound on one instance, an error in a hook or in an attribute of the list,
        a loop that a step of concept cuts, a walk that stops; of these, a walk that stops comes in a
        completion from a step of concept alone, section 6, "Where the loop detection is asked") are given
        where that theory is visible
        (`Context_Position.is_visible_global`, as the attribute's error reads it, section 6). These are
        warnings of a walk; the errors and warnings of the declaration itself are never given on a theory
        (3.1).
      - At the beginning of a theory: the warning of a saturated completion that is cut (section 6, the
        text for a merge), once for each fact; the warning of a loop where a template step cuts a round at
        a saturated fact, in the walk's text; and nothing else.
      - Below theory level nothing completes, so nothing is said. A batch build shows none of these.
      - Why. The warning of a cut saturated completion is given whatever the visibility, as an error is: it
        says that a fact declared whole is not whole. Given only where the theory is visible, it would be
        missing where an `interpretation` declares a locale's chain rule (section 11). The loop that a
        template step cuts at a saturated fact is under the same reason: it says the same of the fact, and
        without the cut its rule would run there until N and give that warning (run sat6 3d, 3f: the merge
        of two halves of a round, and an `interpretation` that declares the rule that goes round). A round
        that a step of concept cuts is said as in every walk, where the theory is visible. A theory gets one
        application per declaration, so one declaration gives the warning once for a fact; a later
        declaration whose completion is cut gives it again (section 6, "After such a warning"). The theory
        is visible in the user's own
        `declare`, `lemma`, `lemmas`, `axiomatization` and `definition`, also inside a block and at
        `lemma (in L)` of an interpreted locale; it is not visible at an `interpretation` or at the
        assumption of a class (e8).
        Isabelle gives a declaration's warnings in the really visible proof context and is silent on the
        theory (`raw_simplifier.ML` 406, 455, read); the completion works on the theory only, so that is
        the one place where it can speak. At the beginning of a theory nobody wrote anything, and every
        theory that first merges the pair would repeat the lines; the two warnings given there say that a
        fact declared whole is not whole any more.
    - Not completed: what a chain rule without `!` made at a fact of the default form (above); an
      instantiation that R3 skipped (c1 F); what a hand-over left (above, at the beginning of a theory); a
      post-processing hook or a way of fitting that only a later theory has (section 8); a
      raised limit, `template_argument_dest_limit` included; a type made an instance of a class after
      the command (`instantiation`), by which a rule that had no unifier with a part gets one. There the
      fact handed over again, by the command or in a proof, makes the instances; a merge makes them only
      for a rule that not every parent has (`code_review/ruling.md` C9; body nu1 of the package).
    - It reads the record, not the caller: every fact recorded in the theory is covered, whether the command
      `template_instantiation` handed it over or concept did, the entries kept under a block's name
      included (section 6, "a block of a concept"). Nothing enters a theory's record through an
      `interpretation`: the attribute does nothing on the theory there, and the record's declaration of a
      command written in a named locale keeps nothing in an application on a theory (section 6, "How the
      command runs in a local theory", step 3).
    - Concept hands every entry that it puts into a theory's table to the templates, with `apply_templates?`, on
      the theory, as for a context's table. The instances are facts of the theory. The template application
      there goes one layer, as the default form of the command (section 6, "One layer only").
    - Where the instances live is his sentence of 2026-12-26 03:41:39. A theory that first merges a rule and an argument
      binds the instance under its own name. Two such theories leave two facts with one proposition in a theory
      that imports both (run c2 M2). With the theory's name in the full name (section 7) that theory begins
      without an error; bound without the theory's name, as the stand-in first bound them, it fails with
      "Duplicate fact declaration". With the names of section 7 the two are `E1.fa.thy.R` and `E2.fa.thy.R`,
      for a fact `fa` completed in `E1` and in `E2`.
    - A change of the table of dest rules, on a theory (ruling R24; run d1 of
      `D/review_1/defense_elegance-reuse-6`; `code_review/ruling.md` C16; body dp1 of the package). One
      rule holds for a dest rule declared after facts were handed over, for one removed with `del`, and
      for a merge of parents whose tables differ. An opened argument of the theory is changed where its
      taking apart uses that dest rule: the rule declared or removed, at a merge a dest rule that a
      parent lacks which has the argument in its record. It gets its terms in the index renewed and is
      handed over again. What is settled at a part stays settled, since a rule is met by rule and part
      (4.1 step 10): the hand-over asks the parts that are new. Where no taking apart uses the rule,
      nothing happens, so the completion at a merge ends by itself (d1, case 6).
      - Below theory level nothing is made at a change of the table, and nothing is needed: in a proof
        and in a locale the next hand-over of a fact asks its parts that are not settled, in whatever
        order the table and the record arrived. With `f: P a ∧ W a`, `r [template]: P x ⟹ R x` and the
        dest rule `w: W x ⟹ P (Suc x)` declared after `f` was handed over, `R (Suc a)` is made in a
        proof, in a locale by the command written again, in a locale joined of two in both orders, at
        `interpret` of the two in both orders, and the whole fact is asked again after `del` in a proof
        (dp1).
      - An argument that the table of now does not take apart within the dest limit counts as changed at
        every change of the table. Its terms in the index are renewed (4.1
        step 10: the term that every rule finds), it is handed over again and dropped with the guard's
        warning (where the theory is visible; at the beginning of a theory silently), and its record and
        instances stay (`impl_decide_2a_fable.md` A 2; `impl_decide_2d_fable.md` B; run dd1 of
        `D/impl_decide_2d/work`).
        - With `f: P a`, the dest rule `P x ⟹ Q x b ∧ Z x`, the rule
          `rr: Q x x ⟹ W x` and the dest rule `d3: Z x ⟹ Q x x`: `d3` declared at the default limit
          gives `f.rr: W a` at once; declared at the limit 1 it gives the guard's warning, and after the
          limit is raised the command written again gives `f.rr` (dd1 B1, B2).
        - So the guard's warning comes at each change of the table while a recorded fact cannot be taken
          apart (dd1 B3: three changes, three warnings), as it comes at each hand-over of such a fact
          (3.3).
        - Not taken (as `impl_stage2d_opus.md` has it): "no parts" under both tables read as no change,
          and such arguments renewed in the index alone. Nothing is said at the limit 1, and after the
          limit is raised the command written again makes nothing: `rr` stays met from the parts of
          before.
      - Where a declaration leaves the table as it was (`del` of a rule that is not in it), no argument is
        taken apart and nothing is completed (`impl_decide_2a_fable.md` D 5). On the package the tables are
        compared as sets of rules, so a rule that is declared again while it is in the table completes
        nothing either: 0.33–0.44 ms for such a declaration at 1,000 recorded facts, against 8–25 ms with
        every recorded argument taken apart (`impl_fix_2a_opus.md`).
      - So a dest rule registered late (`IntD1`, `IntD2`) reaches the facts already handed over; rules
        declared afterwards find those facts by their parts; after `del` the template rules that the dest
        rule had disabled work again at the recorded facts too (3.3).
      - The one exception: an instance that a rule gave at the whole fact before the dest rule was declared
        stays. There the two orders differ, by surplus instances only (section 12 item 21).
      - Where such a completion is cut at a saturated fact, the warning names the dest rule (section 6), at
        `del` too.
      - Cost: at a change of the table each recorded argument is taken apart once, with the table of now,
        and asked whether the dest rule was used. For a dest rule that fits nothing, at 300 recorded
        facts `A i ∧ (B i ∧ C i)` with 8 rules: 6.5–9.5 ms at its declaration and 6–10 ms at its `del`;
        49–86 ms for a dest rule that opens a part of each fact (CPU, the least of 15 in each of three
        alternating runs at a load of about 20). At a merge it is paid for the recorded arguments of
        each parent that lacks a dest rule. The tables of what is settled, by rule and part, take about
        1.1 KiB more for an argument of three parts. Not designed: the arguments at which a dest rule
        can act found by an index of the conclusions of every fact met in their taking apart; a dest
        rule is declared rarely, and the cost is linear in the recorded arguments. Not run: the change
        at a saturated argument.
      - Not taken (the package that `D/code_review` read): a rule recorded as met at the argument,
        whatever its parts, and at a change of the table the parts compared with those under the
        former table, the rules met forgotten where they differ. Only a theory forgets so: in the
        example above `R (Suc a)` was lost for good in a proof and in a locale, also with the command
        written again and where the dest rule was declared on the theory after the locale. And the
        former table had to be kept and each argument taken apart twice (21–24 ms and 16–22 ms in the
        run above). Not taken: the rules met forgotten at a dest rule declared in a proof context
        too; the dest rule can come before the record of a locale is joined, and the declaration has
        nothing to forget then.
      - `[waits]` (B3's, from his decision of 2026-12-26 12:00:17) "Each opened argument" is: a fact handed
        over, and below a saturated fact every argument. An argument that the default form recorded as
        handed on and not opened stays so, as it would with the dest rule declared first and the command
        written after.
    - What is due is found by an index of the opened arguments (4.1 step 10), which has an argument from the
      moment a walk at theory level reaches it, also where no rule fits it yet; a due argument leads to the
      facts to hand over again by its set of facts (`review_2/ruling.md` S4). At a merge what is due is
      found from the rules that a
      parent lacks, not from the arguments (from the arguments: 34–45 ms at 10,000 recorded arguments). That
      looking from the rules misses no pair is inferred: a pair that has not met has a rule that some parent
      lacks, or the parent that has the argument has completed it.
    - Single cases timed: a rule new to one parent at arguments that met it in the other, 5.5–11.1 ms for 3
      rules at 1,000 arguments each (1.8–3.7 µs per argument); the index's merge at 100,000 recorded arguments,
      131–260 ms; 6,000 instances due at one merge, 1.5–1.6 s.
    - The cost of the mechanism. A declaration that fits no recorded argument: 6.7–21.6 µs with the completion
      against 6.3–21.0 µs without it, at 0 to 100,000 recorded arguments. The beginning of a theory: 0.002–0.006
      ms on one parent or on parents with one stock of rules; 0.012–0.052 ms with 50–100 rules new to a parent
      that fit nothing; `Theory.begin_theory` on Main itself takes 27–45 ms on one parent and 122–175 ms on two.
      The index: 2–9 µs and about 140 bytes per recorded argument; its merge 0.5–0.8 ms at 1,000 arguments and
      6–16 ms at 10,000.
      On the package, with the index (`impl_stage2d_opus.md` §2; ms, the median of 20 declarations at a
      load of 6–9; in parentheses the baseline, the package without the index), at 100 / 1,000 / 10,000
      recorded arguments `A i` handed over in the default form: a template rule that fits none, 0.22 /
      0.24 / 0.22 (0.84 / 8.6 / 139); one that fits one, 0.83 / 1.4 / 5.7 (1.3 / 7.5 / 119). A merge at
      10,000 where one parent has one rule more: 56 (341). A rule that fits all recorded arguments is
      not helped by the index (4.1 step 9, the cost of the names).
    - The cost of what it makes. An instance that is due costs what it costs in the other order: 83–275 µs each
      with `[simp]` and a name, against 75–228 µs with the rule declared first; about 1.6 KiB in a theory. Due at
      a merge, 10 / 100 / 1,000 instances take 1.0–2.3 / 13–26 / 137–316 ms. With concept handing over at the
      theory's table, every pair of a rule and a fitting global fact gets an instance in a theory.
    - About half the theories of an algebra library begin with a merge (HOL-Algebra 23 of 50, New_Algebra 53 of
      100; upper bounds, `completion/imports_survey.out`).
    - Needed of zone B: each entry that `write_theory` puts into the theory's table (`concept_reasoner.ML`
      1682–1692, read) handed over on the theory, also the entries that concept's own completion writes; zone B
      makes no completion of its own for template rules. An entry deleted from the table takes no instance back.
  - (d) Concept zone B's, not the package's: an item of an activation list that the gate or an item rule passes
    over is no entry and is not handed over. `subgroup N` is stored when `normal N` is handed over (read
    `concept_reasoner.ML` 4142–4149, 6411–6440; not run), and only where the count allows: at a full count the
    node refuses instance destructions and rules today (zone B's check, `concept_reasoner.ML` 6482–6484, 6550,
    6296). His decisions in concept B2's session are about that case (section 6, concept's node at a full
    count). What is said under "The ported library" of the three steps on `normal M` rests on it.
  - Needed of zone B: an output of the traversal in a proof for the entries it put (`take_in` returns `products`
    only); each entry handed over once, with its chain; the fact handed to the walk as the theorem concept
    received, with its name hint, so that the instances at a stated concept fact are named `K.R`; nothing from
    nested runs; from a theory's table as "The completion" has it.
  - `[waits]` How concept hands on, after zone B's check (`concept_integration_fable.md` §4, §5 and its addendum
    §1, §3; runs p3 S1, S3–S5 and p5 T2). Through one function of the template package:
    `hand_on: {fact: thm, name: binding option, qualifier: binding} -> thm list -> Context.generic ->
    Context.generic`.
    - `[waits]` `qualifier` is the qualifier of the names behind these theorems, as a chain rule has one
      (section 7): the segment of the nested instance or view that an entry came through, the empty
      binding for none (`equal_propositions_fable.md`; body eq2 N and Q of the package). It stands in the
      names of the instances at the argument and below it, behind the qualifiers that the fact has. The
      theorems handed on under one fact with one qualifier are one fact at a rule (ruling R32, section
      7); with another qualifier they have another name.
      - What it is for: an argument takes its name from the hand-on that first opens it (4.1 step 10), and
        in a walk concept's entry opens a condition before the site's chain rule hands it on. Without the
        qualifier the laws of `subgroup` at a fact `K: subring S` are `K.closed`, with it `K.add.closed`,
        as behind `template_chain! add`; and where a site registers its own copy `add.closed`, the
        second instance finds that name holding this very theorem and binds none.
      - What concept passes (concept B2's answer; the segments are those of zone E's binding,
        `CONCEPT_E_DIRECTION_PLAN.md` 9.10). For an entry that comes through a view: the base name of
        the projection in the item's `over`, and none for the major parent's view. Through a nested
        instance: the site's path, which import gives. From a user's rule: the empty binding. Open: an
        entry that comes through an instance's condition (section 13).
    - `fact` is the theorem concept received (`th` of `take_in`). The package reads `K` from it as for a fact
      handed over itself: the name the record has for that theorem as an argument, else the name given, else
      its name hint, else the generated name (section 7, at `K`; `standin_3_findings_fable.md` A). Each
      theorem of the list is an automatic argument, of the next
      level where a walk runs; else it begins a walk. Its origin is what `with_origin` around the call says.
      No limit is given with the hand-over (rulings R23 and R25): in a walk that it begins the limit of the
      fact is read as for every fact handed over, the N recorded with it, else the option's by the
      header's flag (section 6; `review_2/ruling.md` S5).
    - The place is the step of concept's node, after the traversal returns, from what it has put: for each
      registration the theorem `Form.thm_of (#fact registration)`, with its chain. Inside the traversal the
      fact exists only normalized, without its name hint. The error branch of `take_facts` hands nothing on.
    - `K` is read as the caller sees the theorem: `note K [extract_concepts] = L` gives `L.R` and the hook gives
      `K.R`, as for `apply_templates` itself; a result that a block exports reaches the hook without a hint and
      gets a generated name.
    - Handed on: every registration that the traversal has put, the fact, a companion and a base fact alike,
      with or without premises, and only entries that were added. With the completion: every entry that
      concept adds to an intro table, of a context, of a level of a block (`complete_layer`) or of a theory
      (`write_theory`), whichever writer adds it; for an entry of the theory's table the entry's theorem with
      the entry's name as its hint. Also from `concept_intro` in a proof and from the obligation context of an
      instance. Products are not handed on. With the decision of section 6 for an instance that a rule's list
      hands to concept, "only entries that were added" loses template instances in three rare orders
      (section 6, "One layer only", O1–O3).
    - `[waits]` What is recorded at a hand-on by concept (ruling R32; zone B's two reports of 2026-12-26,
      `Z/shared_walk_check/saturated/REPORT_fable_2026-12-26.md` and
      `Z/owner_items_2026-12-26/B3X/REPORT_fable_2026-12-26.md`, neither approved by the owner):
      - with each theorem handed on, its place in the order handed on, by which the binding at the end of the
        walk sorts the instances of one name (section 7);
      - the entries stand in the record as handed on by concept's node of the fact. That holds also under the
        node of concept of a template instance that a rule's list handed to concept, so that the saturated
        form and a hand-over in a proof open them (the second report, point 4);
      - not designed: what `hand_on` records where no walk runs, for the entries that concept adds below a
        fact outside a walk (its pass for a rule declared late; the first report, point 6). Suggested by
        `review_decide_mechanisms_fable.md` and not decided: `hand_on` enters them as handed on by concept's
        node of the fact; every later walk at the fact then reaches them, since a walk always goes through
        the record (inferred).
    - An entry is an argument by its own proposition; the record's key and "the same proposition from the same
      rule once" stand. An entry that is another form of the fact as written is a second argument: with a
      hook that brings both to one writing the second instantiation is made and dropped (2 instantiations,
      1 instance); without one the two are `h.law_r_1(1)`, `(2)` (S4).
    - For the completion: the facts due at one declaration are handed over again in one walk marked as a
      completion (`late`, section 6), in the record's order, each with the depth and the N that the record
      has for it (`review_2/ruling.md` S5; walk-2; section 6, the interface). In a block of a concept it
      stays one opening, one walk and one note. `[waits]` The record keeps the facts handed over in the
      order of their first
      hand-over; at a merge the first import's, then those that only a later import has, with several
      imports in the order of the import list (`standin_2_findings_fable.md` C 5); a completion takes
      them in that order (`standin_findings_fable.md` B 5; fixtures M, N, F of l1 and C4 of k1 in
      `D/joined_standin`). It is no serial number, which would follow the order in which sibling theories
      are checked. Handed over one by one instead, the parts of one fact get the names `h.late_a`,
      `h.late_a'`, where the rule declared first gives `h.late_a(1)`, `(2)` (p5 T2). The index of opened arguments holds, for each,
      the conclusions of what the way of fitting gives at it, so the way is asked when an argument is
      recorded. One more that is not completed (bodies ix2 E and wf2 L4 of the package): a rule that
      an argument reaches only through an entailment registered later; it is reached when the argument
      is next handed over, since what the way of fitting gives is asked each time a node is taken apart
      (section 6). `[waits]` At that hand-over the argument is entered in the index with the terms of
      then (4.1 step 10, "What the index has for an argument"), so a rule declared after it finds the
      argument: the fact, the entailment, the fact again and then the rule give what the entailment,
      the fact and the rule give, by his sentence of 2026-12-26 12:00:17 (`review_stage3_opus.md` 2;
      body ix2 A to D), also in a theory that merges the theory which has them with another, in both
      orders of the imports (ix2 F1 to F5). An entailment that comes to an argument by a merge is one
      registered later: with the entailment and the rule in one parent and the fact handed over in
      the other, the instance is made when the fact is handed over in the merging theory (ix2 F6, F7;
      wf2 M2).
    - For zone B to design: when a fact and what its extraction gave enter concept's lookup table under the
      walk. Inside `together` or a running walk a hand-over is only queued, so at Minilang's note concept's
      function on indexed facts runs before any extraction of the batch. The signature carries it without a
      new entry, by a node of a second kind handed over after the extraction nodes (S3: `L h0 g0`; with the
      table written by `at_end`, `G g0 ⟹ L h0 g0`).
    - For concept's zone A: a rule of a block with case names gets its `concept_consumes` tag behind the
      attributes of its list, and the declarations at the levels do not have it (`concept_package.ML`
      1606–1628, read). `template` in that list then registers the rule without the tag, and the instance of
      `⟦mon ?S; is_e ?S ?x ⟹ ?P; ¬ is_e ?S ?x ⟹ ?P⟧ ⟹ ?P` with `case_names is_e not_e` has the one case `not_e`,
      where with `consumes 1` it has `is_e`, `not_e` (run p4 T1). The tag has to be on the theorem before the
      declarations of its list are applied, at the store and at every level; the package cannot put it.
      As concept A reports on 2026-12-26: the reading is right; today `consumes 0` written before `template` in
      the list gives the tag (the tree's `consumes` attribute counts the concept premises; read, not run); the
      fix it sees, not decided, is in the tree's `case_names` attribute, which is zone B's (design B 10) and is
      in concept B2's pending item; `declare f.induct [template …]` in a block needs the same care.

## 6. The walk

A time without a date in this section is of 2026-12-25.

`[owner]` A template application goes breadth-first with a limit, as the forward activation of concept's intro
rules does; for each argument the width it has activated is recorded; chains are not restricted, and a chain may
come back to a rule. 11:33:17:
「我建议学习 concept intro rule 那边的前向激活，走 BFS 然后有一个上限，然后记录每个 argument 所激活了的宽度，每次再次激活一个 argument
的时候，如果其激活宽度还不够上限，从其开始再 BFS 直到走满上限」「如此一来我们也不用限制递归激活链条，可以任意递归，允许递归回已有的模板」.
`[owner]` It is one walk with concept's forward extraction, in the template package, under one limit; the form is
B3's to decide, and is taken as `shared_walk_fable.md` has it (below). 13:19:27, 13:23:04, 13:23:27 and 14:37:28:
「你能把 concept 前向激活的 BFS 与 template application 的 BFS 做成同一个，共享同一个上限吗？」
「例如一个 concept fact 前向提取出另一个 concept fact which 又会前向作用 some template / 所有这些全在同一个 BFS 中」
「concept 的 forward extraction 跟 template 的 forward application 全都统一」「我不反对；交给你自决」.
`[owner]` The limit is the option `forward_app_limit`, default 100. 14:47:53:「赞同默认 100，名字请你草拟」; 15:06:23:
「1. 批准 forward_app_limit」; 15:52:22:「要这个缩写 forward_app_limit」.
`[owner]` A BFS begun in the header of a block has the option `forward_app_limit_at_context`, default 500, in
its place, and the attribute written with `(limit N)` has N (2026-12-26; below, "Template applications outside
a proof").
`[owner]` A warning where a walk stops, in both forms, where the context is really visible (concept warns too:
`concept_reasoner.ML` 4840–4843). 12:26:49:「4. 好」. Its text is in section 12 item 13.
`[owner]` What counts: each instance 1 (12:25:36:「1. 赞同」), and more behind an argument larger than the fact handed
over, by the curve of `size_curve_fable.md` (stand-in `size_curve/emul_s.ML`, runs s1–s4; surveys s3a, s3n of
HOL-Algebra and HOL/New_Algebra loaded from source). The limit is not also the bound on size, as concept has it
(an argument at most the limit larger than the fact); the size enters the count by the curve. 12:29:11, and
13:16:06 on the form of the curve, on of what the size is taken, and on the unit 64 as a constant of the package:
「我建议你也许可以搞个曲线出来，term size 达到某些程度，isntance 就 + 2/3/4/5」
「所以最多 64 个 operators？够吗？于是你调大，然后搞出来几百多个 instances？」
「1. 赞同 2. 按 argument 比 fact 大多少 3. 赞同」.
The curve holds for concept's steps too, in place of concept's refusal by size, and the walk's interface is
flexible in what counts (the interface below). 14:47:53:「赞同。但 BFS 这边的接口要灵活，也许允许用户自己定义自己的计费」.
- Every instance finished in the step of an argument `a` counts `1 + g div 64`, `g` the number of symbols
  (`size_of_term` of the proposition) by which `a` is larger than the fact handed over, 0 if it is not larger. So an
  instance at the fact itself counts 1 whatever its size; behind an argument 64–127 symbols larger each counts 2.
- The curve has equal steps and no end: one that stops at 5, or whose thresholds widen, does not end a rule that
  doubles its fact (at the limit 64 the largest instance is 524,292 symbols with a curve that stops at 5).
- A step begins only if the count of the walk and what one instance of the step counts are together not above the
  limit; the fact handed over is always opened, and where it was opened before it is opened for the rules it
  has not met (the order, below). The size has no option of its own;
  the unit 64 is a constant of the package.
- At the limit 64 (run s4): a hierarchy of 34 instances is made whole at a fact of 5, 253 and 509 symbols (a count
  by the instance's own size makes 26 and 18 of them); a hierarchy of 24 whose arguments grow 40 symbols a level
  is made whole (concept's bound on size makes 10); the doubling rule with 4 laws gives 45 instances, the largest of 526
  symbols, in 3.7 ms.
- Real sizes: a law's instance at a fact has 24 symbols at the median and 123 at most in HOL-Algebra (21 and 301
  in New_Algebra); the conclusion of a chain-like theorem is more than 64 symbols larger than its premise in 0 of
  702 cases in HOL-Algebra and 4 of 558 in New_Algebra.
- Not taken: the size of the instance itself (at a fact of 253 symbols a hierarchy of 34 gives 26).
- `[owner]` What one step makes may get a bound, and the bound is to be smart; the way he names is by term size:
  an argument that reaches a certain size is not applied forward any more. 2026-12-26 02:12:38:
  「可以设界，但要智能」「为何不 term size？例如达到或超过一定程度就不再 BFS 前向作用了？」.
  `[owner]` Its form: the term size of the instance is probed before `RS`, against a fixed 100,000.
  2026-12-26 03:30:23:「fill 的上限按你建议来」 (the suggestion: this form).
  `[owner]` The probe before `RS` and `RS` stay two processes. 2026-12-26 06:38:54:「那就两个过程吧」.
  Unification and the building of the result are one function of the kernel, `bicompose_aux`, which the
  package cannot stop between the two; one process would mean a change of the kernel.
  `[owner]` At which rules the size is probed before `RS` is left to B3 and the Fable agents. 2026-12-26 06:54:04:
  「这一问题交给你和 Fable agents 自决了」. Taken under it (`review_decide_mechanisms_fable.md` R21; runs b1–b4
  of `D/review_1/decide_mechanisms` on the stand-ins of `nested_bound_fable.md`, stock tree; with
  `nested_bound_after_fable.md`, runs n10, n11):
  - The size is probed before `RS` at every application of a template rule to an argument (4.1 step 3). No
    class of rules is part of the design: there is no test at the declaration, nothing is kept with a rule
    for the bound, and the size of what `RS` gave is not compared.
  - Where the probe's count is above 100,000 the instantiation is not made: `RS` is not called and no
    instance is built, so the step of 4.3, R1, R3, the hooks, the name and the list are not reached; nothing
    is counted, named, bound or handed on. The rule is met at that argument. The approved warning is given;
    the template application goes on and is not recorded as stopped; both forms alike.
  - No attribute is applied to an instance above 100,000 and nothing spreads from it, at every rule. That is
    what his words of 2026-12-26 06:21:37 ask for, in the report's judgment and not in his:
    「不能在 instance 做出来后，发现其大小超过 100k 于是不对其作用 attribute 也不从其节点扩散？」. The design goes
    further than those words: such an instance is never built (section 12 item 1).
  - What the probe at every rule holds: an instance out of proportion to its argument (the law
    `MF ?F ⟹ Q (?F (λy. g2 y y))` at a fact of 24 symbols: 2,097,153 symbols built and dropped in 328 ms
    without the probe, 1.8 ms with it; run n11); a result in proportion to an argument that is itself large,
    and a large value from the unifier alone (a fact of 65,538 symbols under two chain rules and four laws
    per level: 6 instances, 28 instantiations not made, and the warning "Failed to apply 12 template rules …
    and 7 more"; run b1). So a fact handed over that is itself above the bound gets no instance whose
    proposition contains it.
  - What a user sees of it, against a size compared after `RS` (run b1: 17 cases under both ways, compared
    by the names in the order of making, the propositions, the rules not applied, the warning and the stop):
    16 cases are the same. In the 17th, constructed for it, a result of exactly 100,000 symbols with 2
    β-steps is refused by the probe with the approved warning. So an instance of at most 100,000 symbols is
    refused where its symbols and β-steps together pass 100,000: a band of a few symbols below the bound
    (inferred: an ordinary rule has few β-steps). His 「3. 不用动」 of 2026-12-26 10:48:23 (below) covers the
    text.
  - Not held: the unifier case, an argument whose variables repeat in a chain at a trigger premise with a
    variable twice. The unifier's own time doubles per pair (34 ms at 16 pairs, 216 ms at 18); plain `RS`
    and `OF` do the same. `[waits]` (`impl_decide_2c_fable.md` A 2) Where the doubled value stands in no
    part of the instance (`R2 ?a ?a ⟹ Q c0`), the probe counts 3 symbols and `RS` still builds the value,
    in the `TERM` premise of R3: 262,144 symbols at 16 pairs, 1,048,576 at 18, 4,194,304 at 20
    (0.25–0.47 s), doubling per pair. That holds also in the order of the pairs in which the unifier
    itself is linear (0.2 ms at 20 pairs without that premise). Run z2 of `D/impl_decide_2c/work/d6`,
    single timings at a load of 6.
    What a hook or the list makes of an instance is not measured again.
    An instantiation not made counts nothing, so those of one template application are bounded by (arguments
    opened) × (rules), not by the limit.
    - `[waits]` Not taken (the same report): the values counted in the probe. Counted with the instance,
      the bound halves for an ordinary rule (`PN ?a ⟹ Q ?a` at a fact of 50,000 symbols counts 100,002),
      and "term size" is not the instance's. Counted apart, `hom ?G ?H ?f ⟹ grp ?G` gives no `grp G` at a
      fact whose `?f` has 120,001 symbols, which `RS` makes in 6.5 ms (4.2 ms without the premise), and
      the approved text would call a result of 3 symbols too large.
  `[waits]` The check (`nested_bound_fable.md`; stand-ins `nested_bound/reading.ML` and `emul_n.ML`, runs n1–n9 on
  the stock tree; sizes and counts are exact, every time was taken at a load of 8–29 on 14 cores and holds in
  its order of magnitude only):
  - The bound that `step_bound_fable.md` infers for an instance, (size of the rule) × (size of the
    argument)^n symbols, n how deeply the rule applies a variable of its trigger premise to a term that has
    such an application again, does not hold. A rule that applies no such variable nested can make an
    instance out of proportion to its argument (run n1; in all 72 rows the size probed before `RS` is the
    instance's):
    `M2 ?f ?c ⟹ Q (?f ?c)` makes 5,120,001 symbols of an argument of 6,401;
    the homomorphism law `?f (mul ?G ?x ?y) = mul ?H (?f ?x) (?f ?y)` makes 2,106,367 of 6,144;
    `MF ?F ⟹ Q (?F (λy. g2 y y))` at `MF (λh. h (h (… c0)))` makes 8,388,609 of 26;
    `R2 ?a ?a ⟹ Q ?a`, which applies nothing, makes 262,143 of an argument of 100 whose variables repeat, by
    the unifier alone.
  - With the probe, the constructed rules D, E, F below end (D 19 instances, the largest 2,309 symbols; E 14,
    4,613; F 14, 16,853; runs n2, n2c).
  - An instance can be large although its rule applies nothing outside its trigger premise:
    `(⋀x. ?f (?f x) ∈ ?A ⟹ ?f x ∈ ?A) ⟹ closed ?A ?f` makes `RS` build 197,646 symbols of an argument of 519
    before R1 refuses the instantiation (run n3). The probe counts the whole proposition that `RS` would give,
    the assumptions of the trigger premise too (4.1 step 3).
  - Held by no probe: the unifier case above, and what hooks and lists make of an instance (`simplified` with
    six definitions turns 5 symbols into 131).
  - The probe before `RS`: 4.1 step 3.
  - The number is 100,000, a constant of the package as the unit 64 is, and no option; "term size > 100000"
    in the warning means the probe's count, in which each β-step is one symbol (4.1 step 3). Law shapes that come
    near it: the homomorphism law at structures of 127 symbols with a function that uses its argument 64
    times, 8,767; the Galois law `g (f (g (f x))) = g (f x)` where `f` and `g` use their argument 8 times, 8,325,
    and 16 times, 131,589. Not 10,000: three such shapes stand at 8,200–8,800.
  - At the bound (what is not made, counted or recorded: above, "Taken under it"), the other parts and
    rules at that argument go on. The rule is met at that argument (4.1 step 10), since the bound is the same
    in both forms and does not change (run n2b: met, a later hand-over makes its 3 instances, does not apply
    the rule again and does not repeat the warning; not met, the probe, the refusal and the warning come
    again). By hand the rule is probed again at the fact itself for the messages (4.1 step 1); above the
    bound it counts there as applied and gives no warning (`impl_decide_2c_fable.md` A 3; run rs3 Y2 on
    the package). There is no error by hand; the warning "No template rule applies to …" (4.1 step 1) is
    not given where the bound refused the only instantiation at a fact, since a unifier was found. Under
    AoA nobody sees the warning of the bound, as with the dest limit.
  - The warning of the bound: one warning for each fact handed over, for the instantiations not made below
    it in the walk, given when the walk ends, in both forms, where the context of the hand-over is really
    visible; it prints the fact handed over, not the argument. Facts handed over together each give their
    own, in the order handed over, as with the warnings of a stop and of a loop. An instantiation not made
    at an argument that two of them reach is said under the fact whose walk opened the argument
    (`impl_decide_2c_fable.md` A 4; run rs3 Y7 on the package: `template_instantiation h k`, two warnings).
    - The fact is printed in full, whatever its size (a fact of 65,538 symbols: 288,925 characters, 0.3 s;
      `impl_decide_2c_fable.md` D 1; run z4 of `D/impl_decide_2c/work/d6`).
    - `[owner]` Its text, approved word for word. His wording of 2026-12-26 06:16:30
      (「Failed to apply template "tri" to the following fact / "M (λx. g2 x x)" / becasue the result is too large
      (> 100000 operators)」), in three forms, 06:43:10:「批准 warning 文案」.
      One instantiation not made:

          Failed to apply template rule "tri" to the following fact
            "M (λx. g2 x x)"
          because the result is too large (term size > 100000)

      Several of one rule: the first line is
      `Failed to apply template rule "cloi_1" 31 times to the following fact`
      and the last `because the results are too large (term size > 100000)`.
      Two rules: the first line is
      `Failed to apply template rules "cloi_1" and "keri_1" to the following fact`
      and the last as for several of one rule. The fact printed is the fact handed over.
    - `[owner]` Three or more rules are listed one per line, at most five of them. 2026-12-26 09:44:52:
      「我建议一行一个」; 10:48:23:「我之前不是建议一行一个了，是有什么因素需要我改变主意吗？」; the cap and the text,
      10:59:22:「赞同最多列 5 条，赞同这条文案」. The text, for 17 rules:

          Failed to apply 17 template rules
            "a"
            "b"
            "c"
            "d"
            "e"
            and 12 more
          to the following fact
            "M (λx. g2 x x)"
          because the results are too large (term size > 100000)

      With 3 to 5 rules all are listed and there is no line `and N more`; with more, the first five are
      listed, in the order in which the rules were applied, and then the line `and N more`. The first line
      has the number of rules.
    - `[owner]` The words "(term size > 100000)" stay as they are, also where the count is reached by β-steps
      and the result itself is small. 2026-12-26 10:48:23:「3. 不用动」.
    - `[owner]` A rule without a name: where a rule has a name the texts above stand; where it has none, its
      proposition stands on a line of its own, in quotes, as the fact does; in a list of several rules (one
      per line) a rule without a name has its proposition on its line. Approved word for word, 2026-12-26
      12:03:38:「赞同这两条文案」 (the other of the two texts is that of a saturated completion that is cut,
      below):

          Failed to apply the template rule
            "ring_hom ?R ?S ?f ⟹ ?f 𝟬 = 𝟬"
          to the following fact
            "M (λx. g2 x x)"
          because the result is too large (term size > 100000)

    - `[waits]` Decided by B3 (`impl_decide_2c_fable.md` C; section 12 item 13): two rules of which one has
      no name are listed one per line, as three are, under the first line
      `Failed to apply 2 template rules`; a rule without a name whose instantiation is not made several
      times has `2 times to the following fact` as the line behind its proposition.
  - The cost of a probe is 0.55–1.15 of the instantiation it precedes: 0.8–1.1 µs beside an instantiation of
    1.5–1.9 µs at an argument of 3 symbols, 31 µs beside 40 µs at 512; a probe that gives up, 1.4–3.5 ms.
  - What the probe at every rule costs per instantiation, at the rules where a size compared after `RS`
    would be the other way (run b3 of `D/review_1/decide_mechanisms`; CPU, least of 7 passes per class, load
    9–11; 13,634 pairs of theorems of Main at which `RSN` gives a theorem; the baseline is plain `RSN` of the
    argument into the rule's first premise, in the same run; times in µs):

    | Class of pairs | Pairs | `RSN` (baseline) | Probe | Probe, then `RSN` | `RSN`, then its size |
    |---|---|---|---|---|---|
    | trigger premise a pattern, result up to 32 symbols | 9,317 | 7.74 | 5.06 | 12.81 | 8.26 |
    | a pattern, 33–128 symbols | 4,119 | 19.03 | 13.28 | 32.31 | 20.10 |
    | a pattern, above 128 symbols | 111 | 42.98 | 23.76 | 66.74 | 44.44 |
    | trigger premise no pattern | 77 | 29.31 | 19.94 | 49.25 | 29.58 |
    | the unifier searches long | 10 | 2,787 | 3,593 | 6,380 | 2,788 |
    | all | 13,634 | 13.60 | 10.41 | 24.01 | 14.29 |

  - The same on whole walks of the stand-in (run b4; median of 11–15 interleaved rounds, load 5.3–6.9; the
    baseline is the same walk with no bound; times in ms; "W" is the class of section 11; the last column is
    the report's paired quotient of the two ways, the probe at every rule to the other, which is not the
    quotient of the two medians in its line):

    | Case | Fact, symbols | Probe at every rule | Probe at W, size after `RS` elsewhere | No bound (baseline) | Quotient |
    |---|---|---|---|---|---|
    | H5, 154 instances, no rule in W | 3 | 6.37 | 6.87 | 8.85 | 1.036 |
    | H5 | 24 | 10.74 | 10.36 | 10.53 | 1.042 |
    | H5 | 64 | 11.52 | 11.16 | 11.28 | 1.039 |
    | H5 | 512 | 46.48 | 42.93 | 42.60 | 1.076 |
    | 40 laws of a structure, none in W | 3 | 2.36 | 2.46 | 2.32 | 1.015 |
    | 40 laws of a structure | 17 | 3.68 | 3.54 | 3.50 | 1.040 |
    | 40 laws of a structure | 129 | 13.89 | 13.25 | 13.21 | 1.045 |
    | homomorphism laws, 124 of 154 in W | 5 | 13.30 | 13.37 | 12.73 | 1.003 |

  - Where the bound acts, the probe is the cheaper way (run b1, single runs, load 11): a fact of 131,074
    symbols under two chain rules and four laws per level, 59.9 ms against 179.9 ms with the size compared
    after `RS`; the unifier case at 18 pairs, 79.4 ms against 129.7 ms.
  - Not run: concept's hook on an instance near the bound; rules whose proposition is not β-normal; arguments
    with flex-flex pairs; the timings on a machine that is not loaded
    (`nested_bound/run_n.sh n4b`, `n6b` are prepared).
  What `step_bound_fable.md` has on the need for the bound (stand-ins `step_bound/emul_w.ML`, `emul_l.ML`, runs
  t1–t8; the report's own decision was no bound, as for the dest guard). Every size here is a term size
  (`size_of_term`); nothing is printed.
  - Without the bound, the limit bounds the number of instances and, by the curve, the size of an argument
    that is opened (at most 6,336 symbols larger than the fact at the default 100); what a rule makes of an
    opened argument is not bounded.
  - How many rules apply a variable of their trigger premise nested (its §2, runs t5, t7; theorems with a premise headed by a constant
    and having a variable, that premise read as trigger premise): 1,668 of 20,144 in Main with HOL-Library,
    20 of 5,423 in HOL-Algebra, 83 of 5,475 in New_Algebra; of those whose conclusion has the premise's head
    and that have no other premise, 8 of 2,711.
  - The way he names (2026-12-26 02:12:38, above) is the report's "argument at most N larger than the fact"
    (run t4). At N = 512 it stops the two constructed rules E and F below in 1.1–1.7 ms (largest instance
    1,026 and 3,746 symbols); at 2,048 E is not ended, since one instantiation makes 268,435,458 symbols of an
    argument of 1,026. At 512 a hierarchy of 8 levels whose facts grow 88 symbols a level gives
    6 of its 23 instances at every limit (without it 12 at the limit 100 and 18 at 200).
  - The report's bound on an instance: at most (size of the rule) × (size of the argument)^n symbols, n how
    deeply the rule applies the variable of its trigger premise to terms that contain such an application
    again (`f (f x)`: 2). It does not hold as it stands (the check above): it holds where no applied variable
    gets an argument with a variable of the trigger premise in it and no value applies its own argument.
  - Without a bound, on constructed chain rules at the fact `M (λx. g2 x x)` of 6 symbols (run t1, t8):
    F, `M f ⟹ M (λx. f (g2 (f x) (f (f x))))`, does not end at the limit 100 (it stops in 4 ms at 64);
    E, `M f ⟹ M (λx. f (f (f x)))`, makes one instance of 268,435,458 symbols in 24–80 s, peak memory 4–8 GB;
    D, `M f ⟹ M (λx. f (f x))`, costs at most about 4 s at 100 (the letters are `nested_bound_fable.md`'s). The loop detection sees none of the three (run t3).
  - Such rules in the libraries: of 2,711 theorems whose conclusion has their premise's head and that have no other
    premise (Main with HOL-Library, HOL-Algebra, New_Algebra), 8 apply the variable twice nested, all equational,
    none growing at its own instance (run t5, t7).
  - The size of the instance probed before `RS` (the unifier, then the term size of the normal form counted
    without building it) against a fixed number, with a warning: at 100,000 symbols every case ended in 3–73 ms
    and the hierarchy above is whole; +0.6–37 µs per instantiation, nothing on whole walks; about 35 lines, a constant and
    a text. Built there for trigger premises without parameters or assumptions only; the check's probe covers
    them (4.1 step 3).
  - A finer check before a step, a bound read after `RS` alone (the instance is built first: not ended in
    12 s) and a time limit per instantiation do not hold a step or depend on the machine (run t4). The design
    compares no size after `RS` (above).
  - Isabelle bounds no term size in `RS` or the simplifier; concept bounds the theorem a step is applied to, not
    what the step makes. For zone B: with the curve in place of concept's refusal by size, concept's steps open the
    same arguments.
The absolute times of `bfs_activation/` b1–b5 and c1 are not to be cited: the stand-ins `emul_b.ML` and `emul_c.ML`
print every instance into a string even with the trace off (70 instances: 29 s with that line, 152 ms without,
run s1 P1 of `size_curve/`).
`[owner]` Loop detection (`loop_detection_fable.md`; stand-in `loop_detection/emul_l.ML`, runs l0–l4): concept's
`forward_loop_detection.ML` is taken over as it is; the code is reused, one copy, in the template package, and
concept depends on the package; the three shapes in which it stops a round of a run that would have ended by
itself are accepted. 2026-12-25 13:20:43:「赞同，建议重用代码，让 concept 依赖 template」「接受代价」.
The text of its warning is in section 12 item 13.
- It loads unchanged on stock HOL and names nothing of concept (run l0). One copy: the file moves into the
  template package, and concept, which depends on the package, takes it from there (a fact for concept's zone).
  In the package the file is byte for byte concept's (`cmp`; `impl_decide_2b_fable.md` C). `[waits]` Where
  the code that goes with it lives: section 8.
- A chain is kept for each argument; the detection is asked where a rule that is already on the chain is about to
  finish another instance and can make a fact deeper; at a loop that rule is withheld there, all else is made;
  each loop makes one round; a warning names the rule and the round. The limit stays for what it does not see.
- What it gives at the limit 64 (run l1, l2): `mono f ⟹ mono (λx. f x + 1)` with a law makes 3 instances and one
  warning, not 64; a hierarchy beside such a rule is complete, not cut (D18).
- Not ended by it: `f ↦ λx. f (f x)`.
- Cost where no rule meets its own instance: not measurable (0.19 µs per argument).
- The three shapes (its 3.4): a list or hook that would change a later instance of the round so that the run ends
  after two rounds; a rule that brings in a variable, which R3 would refuse at the third application; which of two
  chains reaches a proposition first.

`[waits]` Where the loop detection is asked (`impl_decide_2b_fable.md` A 1, runs on the copy of the package
`D/impl_decide_2b/work/d5`, the bodies p7, q2, s06, s18, w2, ld3, dz1; for the saturated form the point "A loop
of template rules in a saturated application", below, and `impl_decide_sat2_fable.md`):
- In a walk under the limit, by hand and automatic, at every node of it, also at what a rule with `!` hands on
  at distance 0: there a way can go on until the limit.
- In a saturated application, at every node of it, for a template step and for a step of concept: there a way
  can go on until N.
- Not for a template step below a fact handed over with its first layer only (the default form of the command,
  concept's entries on a theory, their completion). Such a walk ends by itself: on every way each rule with `!`
  acts at distance 0 once (the guard), and no template node is opened behind a template step. A round stopped
  there would be stopped in a run that ends. What the form gives is its first layer and what `template_chain!`
  brings in, whole (his 2026-12-26 09:33:24 and 06:43:10); the limit refuses no template step there either
  (below, "This default form in detail").
- A step of concept asks in every walk, below such a fact too: one layer is of the template application only
  (his 2026-12-26 12:44:06, below, "One layer only"), and concept's step is under the limit there, as it is in a
  saturated application (his words of 2026-12-27, below, "Concept's step inside a saturated application").
- So the default form of the command and the completion at a fact of that form withhold no rule at a template
  step and say no loop of template rules. The saturated form and the completion at a saturated fact do, and the
  rule withheld goes into the lasting record with the argument (4.1 step 10). A theory's instances depend on the
  loop detection where a round is cut at a saturated fact, and in what a step of concept that asked it hands on.
- Known: a rule with `!` that fits its own instance again and makes it larger. With `up [template_chain!]: G x ⟹
  G (Suc x)`, a law at `G` and `g0: G 0`, the default form gives `G (Suc 0)` at distance 0, the law at both, and
  by the guard `G (Suc (Suc 0))`, made and not opened: 4 instances, nothing said. In a proof the round is
  stopped at `G (Suc 0)`: 3 instances and the warning, with `!` and without; the saturated form gives the same
  3. `g0` handed over in a proof after the default form gives the law at `G (Suc (Suc 0))` and stops the round
  there, with the warning (run dz1 Z1), and so does the saturated form after the default form: a round more than
  the saturated form alone gives (run sat6 2c of `D/impl_decide_sat/work/d8`). `!` is made for rules that make
  no cycle.
- Not taken: the question asked below a fact handed over with its first layer only too. Then a rule with `!`
  that ends by its list (`R a b ⟹ R (gg b) (gg a)` with `simplified` and `gg (gg x) = x`) loses an instance by
  the default form and is said to go on "without end" (run dz1 Z2 on the copy `base` there: 3 instances and the
  warning, against 4 and nothing said); the surveys H, G2 and G, the cases TW and TL and the case of S18 (below)
  depend on the order of the declarations; and a form that ends by itself would rest on a warning that a batch
  build does not show.
- Not taken: no question below such a fact for a step of concept either. A step of another package that goes
  round inside itself then runs to the limit on a theory (run dz1 Z5 on the copy `layer` there: 20 entries
  and the stop, against 1 entry and the loop said), against his word that concept's own forward activation
  is not touched (2026-12-26 12:44:06, below, "One layer only").
- Not taken, not run: the chain begun again at a hand-on at distance 0, so that nothing is asked at distance
  0 in any walk. Under the limit a rule with `!` would then make two rounds, and a chain would no longer be
  the steps that led to its argument.

`[waits]` How it is asked and what is said (`impl_decide_2b_fable.md` A 4, B 3, B 4, B 7; runs ld2 and ld3
on the same copy):
- The detection knows a rule by its key (below, "The same rule"), given to it as a text that is equal for
  equal keys. A dest rule other than those of `∧` and `∀` is a step of its own, known by its proposition,
  and is never withheld.
- The detection's bound is the size of the fact handed over plus 64 times its limit (in a saturated
  application N for a template step; for a step of concept with a count of its own, in a saturated
  application and in a walk of one layer, its own fact and limit): under the curve no larger argument
  begins a step. It only cuts the trial of the next round.
- One warning for each fact handed over whose walk stopped a round, with its first three rounds; facts
  handed over together each give their own, in the order handed over, as the stop is per fact (run ld3,
  "3 two facts in one walk" and 6d).
- A loop is said in the walk that stops the round. A later walk that passes the argument does not ask
  again: the rule is withheld there and is not due (4.1 step 10), so nothing is said, also where a law
  declared since is made at the arguments of the round (run ld2 E2: 2 instances, nothing said).
  `loop_detection_fable.md` §3.3 has it said again (its run l4 E2, on a stand-in that kept no withheld
  rules); not taken: the rounds would have to be kept in the record to be said without a question. The
  argument handed over itself begins its chain: the withheld rule is applied, the next round is made, and
  the round after it is stopped and said (runs ld2 D1b, E3; ld3 2a'').
- One theorem declared a chain rule under two lists: a round has one step more (run ld3 2f: 3 instances,
  rounds stopped at 3 places; `impl_decide_2b_fable.md` D 4).

`[owner]` An instance whose proposition the same rule has already given is not made a second time; the recursion
goes on from the first. 12:41:50:「好的，我赞同」.
`[waits]` The look-up comes before the question of the loop detection (`impl_decide_2b_fable.md` B 5): the
detection is asked where another instance is about to be made. Where the proposition was given before,
nothing is asked or said, the rule is met there, and the walk goes on from what the first instance handed on
(run dz1 Z4 of `D/impl_decide_2b/work/d5`: `col: H x y ⟹ H (Suc x) 0`, the facts `H (Suc 0) 7` and then
`H 0 0`; at `H (Suc 0) 0` the next instance exists: 1 instance and nothing said, where the question asked
first says a loop at which nothing would be made).
`[waits]` What "already given" is where a list has values (`review_stage3_opus.md` 3; decided by a Fable
agent, to whom he left it, 2026-12-28 08:29:19:「交给 Fable 决策」; `given_key_fable.md`; bodies iv9 and
iv10 of the package, the bodies dk1 to dk5 of `D/code_review/stage3/decide3/b`, and the same on the copy
`a`, which asks by the proposition alone). An instance is known by its proposition together with the
terms and types that its attribute list has there (3.2), both as the hooks leave them. The rule has given
it where it has given that proposition with those terms and types. "The proposition given before" and
"the propositions given" are said of both together, here and in 4.1.
- A list without a term or type, as `[simp]`, is as his sentence has it: the proposition alone (iv9 D).
  So is a list whose terms the proposition determines (`[shows_arg "f x"]` on `Q2 ?x ?z ⟹ S ?x ?y`,
  iv10 B).
- The two differ where the list names a variable of the trigger premise that the rest of the rule lacks.
  `r [template [put_y "g x z"]]: Q2 ?x ?z ⟹ S ?x ?y` gives `S d ?y` before its list at `a1: Q2 d 1` and at
  `a2: Q2 d 2`. Both instances are made: `a1.r: S d (g d 1)`, `a2.r: S d (g d 2)`, in either order of the
  commands, by one command, in a proof (iv9 A and C; dk1 A1 to A5). Handed over again, nothing is made.
- Why. He agreed to his sentence when it was put to him that the second instance has the same attributes
  and that only its name is lost, after he asked whether anything is lost (12:41:08). It is section 8 at
  an instance: the same proposition with the same list is one, the values of the list compared. Isabelle
  does so where a declaration has a value beside its theorem: `Induct` knows a rule by its name and
  proposition (`induct.ML` 210–213), a locale an activation by the instance of its parameters
  (`locale.ML` 303–304); by the proposition alone where there is nothing else (`eq_rrule`).
- A list that only declares, `[shows_arg "g x z"]`: it is applied for `g d 1` and for `g d 2`, and `a1.r`
  and `a2.r` both read `S d ?y` (iv9 B). At one fact of two parts, `a12: Q2 d 1 ∧ Q2 d 2`, the two
  instances are one fact (4.1 step 9): `a12.r` holds `S d ?y` twice, once for each instance, and there
  is no `a12.r'` (iv10 A; dk5 A). Isabelle keeps equal theorems of a fact alike (`lemmas l = refl refl`).
  Known: `simp add: a12.r` says "Ignoring duplicate rewrite rule" and proves its goal.
  Not taken: equal theorems of one fact bound once; the command's note has each instance with its own
  declarations (below, step 4 of the command), so the two would have to be joined there.
- A chain rule hands on the result of each instance. Where the results are one proposition, the
  argument is opened once and nothing behind it is made again (iv10 C, D).
- The loop detection is asked for such an instance, as it is about to be made. With
  `col [template_chain [shows_arg "y"]]: H ?x ?y ⟹ H (Suc ?x) 0`, the facts `H (Suc 0) 7` and then
  `H 0 0`: the second gives 1 instance and its loop is said; without the term nothing is said, as above
  (iv10 E, F).
- The hooks come first: where a hook's morphism makes the values of two instances equal, the second is
  not made (iv10 I, J).
- The record has, with each rule, the proposition and these terms and types as one term: each as
  `Logic.mk_term`, in one conjunction, the indexes set to zero over the whole. A merge joins the tables
  (iv10 H), and the command's declaration carries the term through its morphism, also at an
  interpretation with `rewrites` (iv9 E; dk1 I, dk4 I4).
- Known: an attribute given by ML is not compared, as in the key of a rule (section 8): two instances of
  one proposition that differ only in what it makes of its morphism are one (iv10 G). A fact of the list
  is not compared: it does not get the values (3.2).
- No walk ends later for it, and no argument more is opened: a walk goes by arguments, known by their
  propositions, and a rule is settled once at each part of an argument.
- Cost (dk2; µs of CPU, the least of 6 runs of 10⁶ each, load 13–15; `Forward_Walk.key_of` takes 0.24–0.39
  at a small instance): a list without a term 0.03–0.08 more; with one term 0.2 more; with five 0.6–1.1
  more. An instance with `[simp]` takes 236–249 (3.2).
- Not taken:
  - The proposition alone. The second fact gets nothing and nothing is said; which of the two instances
    exists follows the order of the commands; two theories merged have both, one theory has one (dk1 A1,
    A2, H on the copy `a`).
  - The result of the list. It is known only when the list has run, and a list that only declares gives
    one result for two declarations.
  - The values of every variable of the trigger premise, as a locale has it. It takes his sentence back
    at `[simp]`, in the case it was given for: `a ≤ d` through `b` and through `c`, where the variable in
    the middle is one that the conclusion lacks.
  - A list that names such a variable refused at the declaration.
`[waits]` "The same rule" is per rule, and a rule is its key (section 8: its proposition, its trigger premise,
whether it is a chain rule and with `!`, and its list as written; `review_decide_declaring_fable.md` R28). It
is this key wherever a rule is told from another: the rules met, the propositions given, the guard of `!`,
the loop detection. Two different rules that give one
proposition under one fact handed over each make their instance: the second is made and counted, and its list
is applied (`open_ends_fable.md` §7 (b); run q1 Qc of `registries_fable.md`). The package makes no test by
proposition across rules. So a theorem declared with n lists makes and counts n instances at each fact.
- The second instance is named by the rule of section 7 as it stands: nothing is bound where the name, as
  given under the fact, already holds these very theorems; where it was given under the same fact to other
  theorems, the instance takes the next of the names `t`, `t'`, `t'1`, … (`standin_findings_fable.md` A 4;
  for a fact of several parts, 4.1 step 9).
- Why (ruling R31): of two rules that give one proposition at the same argument each keeps its name. With a
  test by proposition, which of the two names exists would depend on the order of declaration, and the
  missing one is "Undefined fact". The lists of two rules may differ. Isabelle binds equal theorems under
  different names as a matter of course. This is no promise that `K.R` exists wherever `R` applies at `K`: a
  fact whose proposition a walk reached before has no names of its own (section 7; section 12 item 18).
- `[waits]` The cost of it is for the registering side to remove (`equal_propositions_fable.md`; bodies eq1
  to eq3 of `D/equal_propositions`, on a copy of the package with a stand-in for concept's hook and
  hand-on; the body eq2 is in the package).
  - The case: every site of a hierarchy registers its copy of a law, and the fact of a site hands on the
    facts of the sites below it. `subring S` hands on `subgroup (add S)` and `submonoid S`, whose rules give
    again what the copies at `ring.subring` gave; a site nested above gives all of it once more (E2's
    counts, `growth_REPORT.md` 4: 14, 21 and 28 instances for 7 propositions; with 30 further laws each in
    `group` and `ring` 104, 171 and 238 for 67).
  - No test at a fact saves such an instance: its proposition is known only after the resolution and the
    hooks, and in the case the two propositions are equal only after concept's selector rewriting. The hook
    is called 238 times at the third fact in every form that was run.
  - Such an instance counts as any other. Under `forward_app_limit` 100, with the 30 laws, the two nested
    facts stop with the warning before the rules of `subring` are applied, and a law registered at
    `subring` alone is not made there (eq2 E). One hand-over in a proof takes 14.8, 25.4 and 35.6 ms of
    CPU at the three facts (lists `[simp, intro]`, the 30 further laws, the limit out of the way; the
    least of 60 at a load of 15 to 16 on 14 cores; a second run 17.4, 24.0 and 46.9; E2's times with
    concept's own hook, on another machine, 20.5, 32.4 and 44.4 ms).
  - Proposed to zone E, and not taken by it for now: a law is registered at one site of a hierarchy, and
    the sites above reach it through their conditions. A site registers each condition as a chain rule
    with `!`, the segment of the nested instance as its qualifier (`template_chain! add`), and concept
    hands a condition on with the same qualifier (section 5, `hand_on`). A site registers no copy whose
    instance at the site's own fact the rules registered before give, with the same list: the test by
    proposition, made once for a site, at its registration (eq3: 3 ms for a site of 7 copies, 17 to 25 ms
    for one of 67, single runs).
    - With it the three facts make 69, 70 and 71 instances, the chain rules' own among them, in 10.0,
      10.6 and 10.2 ms in the run above, and nothing is said at the limit. On a theory the default form
      of the command reaches them at distance 0, and a law declared later is completed there, in both
      orders (eq2 C). The names are `K.add.t` behind the condition with the qualifier and `K.t` behind
      one without (eq2 N, Q).
    - Zone E's decision (`ai-artifacts/concept_E_import/direction_20261224/fable_withhold/register_once.md`):
      every site registers its withheld copies as approved (section 9). The copies that a site's
      conditions bring are left out later, as a step of its own, when a library has a condition on a
      site that itself has such conditions or the duplicates pass a tenth of the instances of a library
      run. Its reason: the gain is under half a percent of the library's time today, and with the copies
      left out the laws at `subring S` come only where concept hands the conditions on.
- Not taken: a test by proposition across rules at each fact (`equal_propositions_fable.md`).
  - The instance not made where another rule has given its proposition with the same list, and nothing
    bound. Which of the two names exists then depends on whether the rule is declared before the fact is
    handed over or after it (eq4 on the copy `exp_var` there, in a proof: `k.r2` is "Undefined fact" in
    the one order and `k.r1` in the other); it stands beside his sentence of 2026-12-26 12:00:17 (section
    5). It takes 11.3, 15.2 and 15.4 ms in the run above.
  - The list applied once to a proposition, the instance made, counted and named as it is (13.0, 20.2 and
    24.6 ms). It saves the list alone, a third of an instance with `[simp, intro]`. For it the record
    keeps, by list and proposition, the theorem that came out, carried by a command's declaration and
    joined at a merge; and a `[simp del]` on an instance then holds against a later rule with the same
    list. It is the form to take up again if zone E stays with every site registering.
  - Isabelle makes no such test. Its tables keep a theorem once however often it is added, and work on
    it each time (`raw_simplifier.ML` 507–517, 620–634; `classical.ML` 372–380; `named_theorems.ML` 62);
    a fact is bound under each of its names; a locale passes over a registration that it has, not a fact
    (`locale.ML` 303–330, 613–625). One name serves premise selection, which drops all facts of one
    proposition but one (`sledgehammer_fact.ML` 374, 582–584); the second name is for whoever writes it.
  - Not taken either: every site registering, with names that coincide. The second instance then binds no
    name; it is resolved, post-processed and counted, and its list applied, as before (14.7, 25.8 and
    33.9 ms at the three facts, in the run that gave 17.4, 24.0 and 46.9 for every site registering).
`[owner]` The width is recorded for each argument. An argument activated again goes on from where it stopped
until its own width is at the limit; one whose width is at the limit gets, when handed over again, only its own
first layer, for the rules it has not met (below). His proposal of
11:33:17 (above), and 12:42:55:
「第一次我激活了 fact1 其激活了 fact2 但 fact2 身上只扩散了 30 小于 64 的上限，这次我直接激活 fact2，会让 fact2 扩散满 64 对吗？」.
So where `fact1`'s walk opened `fact2` and stopped with 30 counted under `fact2`, `fact2` handed over itself goes
on until 100 are counted under it, not for 100 more.
The count of a walk and the width of an argument are two numbers; the count of a walk starts at the width that
the fact handed over already has.
`[waits]` Which widths an instance adds to (`walk_record_fable.md` §1.2, run r5 A5; `reconcile_fable.md` §2, run
x3): what an instance counts is added to the count of the fact handed over and to the width of every argument
on its way from that fact. An argument above the fact handed over, known from an earlier walk, is not changed:
an instance made in the walk of `fact2` does not add to the width of `fact1`, whose earlier walk had opened
`fact2`. His words of 11:33:17 and 12:42:55 carry the downward direction and the going on to the limit, and say
nothing of an argument above.
- With the hierarchy of 97 (x3): `R0 p` at the limit 32 makes 44; `B p` below it, stated by the user and handed
  over, makes 41; the limit raised to 64 and `R0 p` again: 12 more and all 97 there, against 0 and the stop said
  where `B p`'s walk had raised `R0 p` to 85.
- The other way needs a table of parents, and a chain may come back, so that an argument stands above itself.
`[waits]` When the widths are written (`open_ends_fable.md` §4; stand-in `open_ends/emul_w.ML`, a copy of
`saturated/emul_s.ML` with marked additions, run e4 on the stock tree): when the walk ends, not at each instance.
What is recorded does not change (above).
- While a walk runs it keeps three things: one running count for each fact handed over, against which its
  steps are held (in a completion below a saturated fact, that fact is itself handed over again, section 5);
  with each node, what its own step has counted; and the node whose step handed it on in this walk, the
  first that reached it. Where facts are handed over together and a fact passes a node that another fact
  opened (below), the widths written at the end go by fact and node: a node passed is a visit that counted
  nothing itself, so that what is made below it is added to the fact that made it (inferred,
  `D/review_1/defense_walk-limits-2`).
- When the walk ends and its record is written, the nodes are gone through from the last visited to the
  first. Each adds to its width what its own step counted and what the nodes it handed on have added, and
  passes that sum to the node that handed it on. Where an argument has two nodes on one way, as where
  another package hands its own fact on to the templates, the sum is added to its width once, at the
  first of them (`code_review/ruling.md` C1; 4.1 step 10). A walk that ends in an error (the saturated command) writes
  nothing.
- The cost is one update per instance and, at the end, one visit of each node, linear in the depth; with the
  width of every argument on the way raised at each instance it is quadratic in the depth.
- Every use of the widths holds, since the numbers are the same: an argument handed over itself goes on from
  its own width (12:42:55); an argument at its limit gets nothing from a later rule (15:06:23); the count of
  a fact handed over again starts at its width; a completion below a saturated fact is held against that
  fact's count (2026-12-26 11:17:10). The sequence of names and the limit at which a fact's walk stopped are
  kept by fact and are not touched.
- Run e4: the widths of every recorded argument are the same in both ways on six fixtures: a three-level
  tree saturated (49 arguments); the same under the limit 100 with a stop; at the limit 30, then an argument
  below handed over itself, then the fact again at 100; a growing chain saturated with 2,000 and a
  completion that stops, with the fact's count (328 arguments, the largest width 2,005); two facts reaching
  one argument and a chain that comes back; the ring-homomorphism fixture in the default form, then
  saturated, then a late law.
- Time on the growing chain, in seconds, at a load of 10–12.6 on 14 cores (orders of magnitude). "Fact only"
  keeps a width for the fact handed over alone; the last column raises the width of every argument on the
  way at each instance (its figures at 30,000 and 100,000 are of run s9 of `D/saturated`).

  | Limit | Case | Fact only | When the walk ends | At each instance |
  |---|---|---|---|---|
  | 10,000 | to the error of the command | 0.86 | 0.73 | 6.41 |
  | 10,000 | to the stop of a completion | 0.88 | 0.78 | 5.74 |
  | 30,000 | to the error of the command | 3.15 | 2.26 | 40.7 |
  | 30,000 | to the stop of a completion | 3.38 | 3.91 | 35.0 |
  | 100,000 | to the error of the command | 8.33 | 7.44 | 226 |
  | 100,000 | to the stop of a completion | 11.53 | 12.92 | not run |

`[owner]` The first layer of a fact handed over is always whole: a rule declared after it was handed over is
always applied at it when it is handed over again, whatever its width. 2026-12-26 07:44:42:
「赞同第一层永远完整」 (section 5).
`[owner]` Below a fact handed over, an argument whose width is at the limit gets nothing from a rule declared
later, until the limit is raised. 2026-12-25 15:06:23:「4. 同意」. At theory level it has no case left: by his
decision of 2026-12-26 12:00:17 the completion goes below a fact handed over only at distance 0 and at a
saturated fact (section 5).
`[owner]` The tag on instances stays; it is B3's to decide, as a matter of the implementation (15:52:22:
「这个是与实现相关的，我交给你自决吧」). An instance of a rule that is no chain rule was never an
argument, so the table of arguments cannot tell it from the same proposition stated by the user; every automatic
application passes a tagged theorem over (section 7).
`[waits]` The walk of a template application (`bfs_activation_fable.md`; stand-in `bfs_activation/emul_b.ML`, runs
b1–b5 on the stock tree; the stand-in starts the count of a fact handed over at 0, which is not the width decided
above):
- Level 0 is the fact handed over; an instance that a chain rule hands on while the walk runs is an argument of
  the next level and is only queued.
- A fact handed over again is walked through the record every time. Something is made where a rule was
  declared since, where its walk left work and the limit is higher now, or where it was opened with
  `apply_templates?` and is now applied with `apply_templates`, for the instantiations that R3 skipped
  (below, "The walk through the record"; what the record holds for it: 4.1 step 10).
- Names are bound when the walk ends, those farther from the fact handed over first (the deeper levels first;
  within a level those reached through more hand-ons at distance 0 first, counted from the node through
  which the way entered that level; among these in the order of
  making); the attributes are applied when an instance is made (4.1 step 9).
`[waits]` From `walk_record_fable.md` §2–§4 (stand-in `walk_record/emul_r.ML`, runs r5, r8, r9):
- The form (`apply_templates` or `apply_templates?`) is that of the fact handed over, at every node that its
  walk reaches; facts handed over together each have their own (below; `standin_2_findings_fable.md` C 2).
  In a walk begun with `apply_templates` R3 is tested at no node; the error and the two warnings of that
  form are about the fact handed over, and at a node below it a refused argument is passed over without a word.
  A walk by hand opens again an argument that was opened automatically, for the rules it has not met and the
  rules that R3 skipped at it (r5 A3).
  `[owner]` What concept hands on is handed over with `apply_templates?` (06:35:10, 4.1 step 1); that report would
  have it take the form of a walk begun by hand, which is not taken without his word.
- Two attributes on one theorem (`apply_templates` and `extract_concepts`) are two hand-overs, joined by the
  record: one entry, the count of the second starting at the width the first left, the fact opened by the second
  package whatever the count, the chain kept, the stop said once. Where the limit cuts, all levels of the first
  come before level 1 of the second (r8 W1: at the limit 32, 75 or 50 instances by the order of the two, against
  44 in one walk; at 100 all give 97).
- When a level begins, each node of it is taken apart and its estimate read from the net for its parts, before
  the count is asked (below); the parts are kept for the step. Where the dest limit is reached the warning is
  given then and the argument is dropped, with no estimate and no step; nothing is recorded of it, so that
  the fact handed over again tries it again.
  - `[waits]` With a way of fitting (section 8; `impl_decide_way_fable.md` 2; bodies wf1 H and wf4 Q2 of
    the package). The way is asked when the level begins, and the rules that it gave are kept with the
    parts. The step asks the net anew and resolves each part with those of them whose conclusion has a
    template rule then. So a rule that the attribute list of an instance declares in the same level
    reaches what the way gives at an argument wherever it reaches a part: where the step of the
    argument runs after that instance is made.
    - With `k: K 7`, chain rules to `L 7` and to `grp G1`, a rule `sg ?T ⟹ WS ?T`, and
      `L ?n ⟹ mon ?M ⟹ WM ?M` declared `[template [template]]`: the step of `grp G1` makes `WM (gm G1)`
      in the same walk, as the step of `mon (gm G1)` does where the chain rule gives that fact.
    - Known, and not of the way: a node that has nothing to do when its level begins is passed (below,
      "The walk through the record"), so such a rule reaches neither its parts nor what the way gives
      at them in that walk. In a proof the fact handed over again makes the instance (wf4 Q2c); on a
      theory it is not run.
    - Cost: where something is due, the part is resolved with those rules twice, for the estimate and
      in the step (8.1 µs for six rules, `impl_stage3b_opus.md` 4), as its unifiers are probed twice.
    - Not taken: what the way gives fixed when the level begins. Run on a copy with that change
      (`D/code_review/stage3/decide/alt`): `WM (gm G1)` is made only where another template rule at
      `mon` stood when the level began, and it is made at the part `mon (gm G1)` where it is not made
      through the way.
- At a fact whose width is at the limit, in either form: its first layer is made for the rules it has not
  met; below it no step begins, and the stop is said only where a node below it is left with work.
`[waits]` The walk through the record (`review_decide_mechanisms_fable.md` R22, runs c1 and c2 of
`D/review_1/decide_mechanisms`; ruling R8, with the runs of `D/review_1/defense_walk-limits-3`). A fact handed
over is walked through the record every time; what the walk does at a node follows from what the node has
to do:
- When a level begins, each node of it is asked what it has to do before it is asked for the count: it is
  taken apart and its estimate is read (`taken`, in the interface below).
- A node below the fact handed over that has nothing to do (an estimate of 0) is passed whatever the count,
  whether or not it was opened before, and is never left. What it handed on in earlier walks is taken up as
  the record has it: at distance 0 on the way of this walk with the node, else at the next level (below, "The
  distance belongs to the hand-on"). The estimate of a node includes that of what lies at distance 0 from it
  on the way of this walk, since that belongs to its step; a node is passed only where both have nothing to
  do (`standin_findings_fable.md` B 16; run w2 T of `D/joined_standin/decide`, with `!` and a law declared
  late).
- A node with work whose step may not begin against the count is left, and the walk goes on with the others.
- The fact handed over itself always begins. So a law of the fact itself, declared after the fact's count
  has reached the limit, is made when the fact is handed over again (his 「赞同第一层永远完整」 of 2026-12-26
  07:44:42; run FL of c1).
- For the template step the estimate counts, at each part, the rules that the net gives and that have a
  unifier with the part, and those for what the way of fitting gives, less the rules met at that part,
  less in an automatic walk the rules that R3 skipped there, less the rules withheld there unless the
  argument is the fact handed over; times what one instance at it counts (`code_review/ruling.md` C9,
  C16: what is counted is what is really to do).
- A node whose package gives no estimate (concept's) is never passed: its step is called in each walk that
  reaches it and answers from its own record. The one exception is the walk of a command, which passes
  such a node where the record has it (below, "With the command's note"; `impl_decide_sat3_fable.md` 3).
- No package calls anything of the walk at a declaration of its own. What the way of fitting gives is asked
  each time a node is taken apart, so an entailment registered later is seen at the next hand-over.
- `left` is said by a step in two cases: where it refuses work for the count; and where it still holds work
  that it refused in an earlier walk and does not do under the limit of now either. It marks nothing on the
  node.
- The stop of a fact is said where its walk leaves work and no stop of it was said at a limit not below the
  limit of now. That limit is kept with the fact; it is given up when a walk under a higher limit leaves
  nothing. So a stop is said once for a limit and not again at the next hand-over, and a fact that is
  finished at its limit says nothing after the declaration of a rule about an unrelated predicate, since
  nothing is left (runs I7, U1, U2b of c1). A stop is recorded only where it is said
  (`code_review/ruling.md` C3; body st1 of the package): a walk that says nothing (a completion at a
  merge, the opening of a locale, an `interpretation`, the first walk of the command's note at a node)
  records no stop, so that the next walk that speaks says it and the user learns that something was
  cut. The cut of a completion at a saturated fact is always said, and so recorded. The error of the saturated command and the warning of a
  saturated completion that is cut are not under this rule (below, "After such a warning";
  `standin_3_findings_fable.md` C 1); the stop of a step of concept in a saturated application is under it
  (below, "Concept's step inside a saturated application"). In a walk of one layer the limit of such a
  step is that of the fact handed over: the stop is one and is said once, also where the step stops at
  the fact handed over and at an instance of an entry (`rereview_opus.md` F5; body sl1 of the package).
- What a user sees of it (run c1): the walk with these rules, and the same walk keeping in addition, with
  each fact and each argument, a mark of the declarations of its last walk (section 11), give the same 668
  lines, a merge of two theories included. Such a mark only saves the time of the walk through the record
  (4.1 step 10), and only while nothing was declared since the last walk.
`[waits]` Facts handed over together are the level 0 of one walk (`reconcile_fable.md` §1, stand-in
`reconcile/walk.ML`, run x2; `walk_record_fable.md` §3, runs r8 W3, W4, r9):
- A hand-over made where no walk runs begins a walk. `together f` begins one around `f`: the hand-overs that `f`
  makes, to whichever package, are its level 0, in their order; inside a running walk `together f` is `f`.
- Each fact handed over has its own count, which starts at its width, and goes through the nodes it reaches
  itself, each node once for each fact, held against its own count (ruling R7; run d1 of
  `D/review_1/defense_walk-limits-2`, on a copy of `reconcile/walk.ML`):
  - a node already opened in this walk is passed, as one opened in an earlier walk is, and the fact goes on
    to what that node handed on;
  - a node not yet opened begins for the first fact that reaches it and has room; its instances count to
    that fact; their names are the argument's own (4.1 step 10);
  - a node that a fact may not begin is looked at once more when the level is done: if another fact has
    opened it by then, it is passed; otherwise it is left, and the stop is recorded and said for that fact;
  - a node that was dropped (the dest limit), or at which an instance failed in a hook, is not tried a
    second time in the walk. A node that is dropped is passed like a node that has nothing to do: what it
    handed on in earlier walks is taken up as the record has it, and where what lies at distance 0 from
    it has work, the count is asked for that, as for every node (above, at the estimate;
    `code_review/ruling.md` C13; body dz3 of the package) (`impl_decide_2a_fable.md` B, GAP 1 of the
    stage of the dest rules; run b B1 and B1' of `D/impl_decide_2a/work`: in a proof a fact is opened, the
    dest limit set to 0 and a rule declared; the fact handed over again gives the warning and 2 instances
    at what it had handed on; at a saturated fact on a theory the completion gives the warning and makes
    2). Not taken: nothing below a dropped node; it would hold back rules at arguments that the fault does
    not touch.
  Each package opens the fact handed over in full; the levels below 0 ascend by estimate. The form and the
  stop with its warning are per fact handed over.
  - What it is for (d1, case A, at the limit 100): `big` has 99 laws and a chain rule to `C p`, `small` has 1
    law and a chain rule to `C p`, and `C p` has 3 laws. With a shared node counted to the first fact that
    reaches it, the batch big, small leaves `C p` at big's count: `small.law_c_1` is undefined, nothing is
    said at `small`, and `small` handed over again automatically makes nothing. With each fact going through
    the nodes itself, both orders of the batch give the same 105 instances and nothing is said.
- Minilang and AoA put one `together` around a batch: every fact to concept, then every fact to the templates with
  `apply_templates?` (section 5). Two attributes written on one theorem stay two hand-overs joined by the record
  (above); with both flags on, concept's function on indexed facts and the package's each hand the theorems
  of their one fact over together.
- Where it differs from a walk for each hand-over (x2). B1: at the rule `S ?h ?g ⟹ G ?g ⟹ L ?h ?g` with both facts
  concept facts, the batch `sub: S h0 g0`, `grp: G g0` gives `sub.t1` as `G g0 ⟹ L h0 g0` with a walk each (in the
  walk of `sub` concept hands its entry to the templates before `grp` has reached concept) and `L h0 g0` in one
  walk; in the other order of the batch both give `L h0 g0`. B3: of two facts of one batch with a chain from the
  one to the other, the law is named after the fact itself in one walk, after the fact that came first with a
  walk each; with a rule with `!` too, by the rule for level 0 (below, at `hand_over_chain`;
  `review_2/ruling.md` S7). Where the rule is instantiated at a plain fact, and for two unrelated facts, both ways give the
  same instances (B2, B4). How often B1 and B3 arise in real text was not counted.
- Known with it: under the flags the facts of one command are handed over one note after the other, and an
  instance made in an earlier command does not learn a fact of a later one.
- Cost: `together` is 7 lines on the queue a walk has; the count and the limit of the stop last said are tables
  by fact handed over; Minilang's `hand_over` puts its two halves inside `together`.
- Where nothing is cut the walk costs what the stop for chains did (0.93–1.02 times, run b5; a comparison of two
  runs of one stand-in, which its print line does not touch).
`[owner]` What concept hands on is left to B3. 2026-12-26 09:44:52:
「这个我认为你依据我的设计与指示足以自决了，你不确定的话 run a Fable agent」. Taken: concept hands on the concept
facts that its forward extraction puts into the table, which is what his sentence of 2026-12-24 13:31:15 names
(section 5); what concept proves backward on demand is not handed on (the wider reading of
`shared_walk_fable.md` section 7 point 5 is not taken).
`[owner]` The order of the walk: level by level; the forward application of the fact handed over is carried out
in full, also beyond the limit; then the node with the smallest estimated count is taken first; the next level
only when this one is done. His proposal of 14:37:28, and 16:02:49 on the four points of `level_walk_fable.md`:
「提议把 BFS 改成逐层的，初始 fact 的前向作用全部进行，即便会因此超预算；作用后如还有预算剩余，则选取（预计）前向作用预算最小的第一层儿子去
前向作用；当第一层儿子全都前向作用后再看孙子」
「1. 赞同」 (the estimate only orders; a step begins while one result of it still fits, and a step begun is
completed); 「2. 接受」 (a name of the sequence `t`, `t'`, `t'1`, … of section 7 can move with a declaration);
「3. 这个交给你设计了，你可以自决」 (the interface of what counts: B3's to decide, taken as the report has it
below); 「4. 好」 (at the limit 0 the fact's own step is made and nothing behind it).
The order as the report has it (`level_walk_fable.md`; stand-in `level_walk/emul_w.ML`, runs v1–v4 on the stock
tree; `level_walk/fix.thy`, runs c1–c3 with concept's real code):
- The walk goes level by level; what the step of a node hands over is of the next level.
- The nodes of a level are taken in ascending order of their estimates, equal estimates in the order of arrival;
  the estimates are taken when the level begins.
- The fact handed over is opened whatever the limit and the count; where it was opened before, for the rules
  it has not met (above: the first layer is always whole, 2026-12-26 07:44:42).
- Any other step begins only if the count and what one result of it counts are together not above the limit; a
  step begun is completed; a node that may not begin is left, and the walk goes on with the others. `[waits]` A
  node that has nothing to do is passed without the count being asked (above, "The walk through the record").
- The estimate only orders; it refuses nothing. It is given, like what a step counts, by who supplies the step.
  For a template argument it is the number of template rules that the net gives for its parts, times what one
  instance at it counts (1.4–1.7 µs for an argument with 41 rules; the order of a whole walk 0.03–0.04 ms).
  `[waits]` Of those rules it counts only the ones that the argument still has to try (above, "The walk
  through the record").
- What it gives (run v1 HV: a fact with 4 laws and chain rules to facts with 40, 25, 2, 6 laws, declared in that
  order, 3 laws below each, 97 in all): at the limit 64, 85 instances and all five arguments opened, against 75
  and three in the order of arrival; at 32, 44 against 49; at 16, 18 against 49 (the overrun of the order of
  arrival); at 100 both 97. With this order of the walk the order of declaration decides what a limit gives
  only between arguments of one level with equal estimates, as the additive and the multiplicative argument
  of a ring homomorphism have; there the one that arrived first is taken first (`review_2/ruling.md` S8;
  walk-5; run t1 of `D/review_2/defense_walk-5`: at the limit 10 the chain rule declared first decides which
  of the two arguments is opened, the stop is said, and the fact handed over again at 100 makes the 8 laws
  left; at the default 100 both orders give all 18 instances).
- Going on: the fact again at a higher limit passes the nodes opened before and takes the others in the same
  order; a node that was left, handed over itself, is the fact handed over and is opened in full; a node that was
  opened, handed over itself, goes on from its own width.
- Names: a name of the sequence `t`, `t'`, `t'1`, … can move with a declaration that changes which of two arguments
  of one level has the smaller estimate (run v3 NAMES); with equal estimates the names are those of the order of
  arrival.
- The interface (his words of 14:47:53; B3's to decide, 16:02:49): the walk fixes nodes, levels, the count, the
  limit, the order, when a step may begin, the widths, the loop detection's run and chains, the warning; who
  supplies a step defines the step, what it counts, and the estimate of a node (what one result counts; what the
  step is expected to count). The curve is offered as a function. For the template step, what one instance counts
  is a function kept in the context, the curve by default, replaced from ML (as the simplifier keeps its term order
  and subgoaler). It is a setter of the package's own context data and stays so beside the dynamic
  dispatcher's way of section 8 (`dispatcher_shapes_fable.md` §8): no package stands on the other side.
  Its ML signature (`registries_fable.md` §5, stand-in `registries/reg.ML`, runs s0, s1; `reconcile_fable.md` §3,
  compiled and run as `reconcile/walk.ML`, run x1, on the stock tree; as `review_decide_mechanisms_fable.md`
  R22 and ruling R25 have it, with the stand-ins `walk_nx.ML` of `D/review_1/decide_mechanisms` and `walk3.ML`
  of `D/review_1/defense_implementability-2`). His leave of 16:02:49 (「3. 这个交给你设计了，你可以自决」) is on
  who defines what a step counts, so what a step counts and estimates is B3's under it; the other entries
  (`together`, `begin_walk`, `at_end`, the loop entries) are the reports' decisions and `[waits]` (section 12
  item 20):
  - A node is a record `{kind, fact, form, one, taken, data}` (`data`: the next point). `kind`: the package
    that takes it. `form`: its own form, or none for the form of the node whose step handed it over.
    `one`: what one result of its step counts (none:
    the step bounds itself by the count and always begins). `taken`, called when the node's level begins, before
    the count is asked: the package takes the fact apart and gives `all`, what the step is expected to count,
    and the step with the parts in it. `all` = 0: nothing to do, and the node is passed. `all` = none: no
    estimate; the node is never passed (the one exception: above, "The walk through the record") and is last
    in its level. `taken` = none: the node is dropped (the dest
    limit); nothing is recorded, so the node is tried again at the next hand-over.
    - `[waits]` (`dispatcher_shapes_fable.md` §5) `one` and `taken` are given the fact:
      `one: thm -> walk -> Context.generic -> int option`,
      `taken: thm -> walk -> Context.generic -> {all: int option, step: step} option`. By the contract of
      `hand_over` a package passes the same two functions with every node of its kind, and they hold no
      theorem and nothing of one hand-over; what a step needs beyond the fact it keeps in its own record, by
      fact. The walk's record keeps a node of another package that was handed on as it was handed over: kind,
      fact, form and the two functions, the fact through `Thm.trim_context` (4.1 step 10), transferred to the
      theory of the context when the functions are called. The declaration of a command carries such a
      node with its fact through the morphism, the functions as they are ("How the command runs in a
      local theory", step 3; `code_review/ruling.md` C6). A later walk that takes the node up from the
      record calls them. Of a node that two parents have, the first import's stays. The contract is for
      another package. A node has one more field, `data` (`Any.T option`, Isabelle's
      universal type, as `Context` keeps its data, `library.ML` 1114, `context.ML` 117–119), for what its
      package keeps with one hand-over: names and terms, no theorem. The walk does not look at it, and a
      package that keeps nothing there gives none (`impl_decide_2d_fable.md` C). A template node has
      there the data of its hand-on from which the argument takes its name when it is first opened
      through it (4.1 step 10): the fact's name, the qualifiers on the way, the fact whose sequence it
      continues, the argument whose instances at one rule are one fact, its place. The command's
      declaration reads that data from each node handed on and makes the node anew with it through its
      morphism (below, "How the command runs in a local theory", step 3). The data is used only until
      the argument has a record; it is how "the hand-on through which it is first opened" is had without
      a further table (`impl_decide_2a_fable.md` B, of the stage of the stand-in). Not taken (as
      `impl_stage2d_opus.md` has it): the data inside the two functions of the node alone, where the
      declaration cannot read it.
    - Why the fact is an argument: a recorded closure that holds a theorem undoes the trimming of 4.1 step
      10 and replays data of the first hand-over in later walks (the stand-ins keep the node with closures
      that hold the fact, `walk3.ML` 158–170, 880, read).
  - `hand_over node context`: where no walk runs a walk begins; where one runs the node is of the next level.
    `together f`: the hand-overs of `f` are the level 0 of one walk (above). No entry is called at a
    declaration.
  - For a step: `form`, `level`, `limit`, `count` (that of the fact the node counts to; in a saturated
    application, and in a walk of one layer at an instance, the step of a node of another package has both
    of its own, below, "Concept's step inside a saturated application" and "Concept's node at a full
    count"), `add n`, `curve t`, `left`
    (said in the two cases given above, "The walk through the record"; it marks nothing on the node),
    `at_end action` (run when the walk has ended and its record is written: the fixing of the names and
    their binding are this, in the order of 4.1 step 9); `cond_warning msg` (as the simplifier's
    `cond_warning`, `raw_simplifier.ML` 835), a warning given where the context of the hand-over that began
    the walk speaks; for the loop detection `chain`, `extend`, `loop_at`, and `with_origin` around a
    hand-over.
    - `cond_warning` (`impl_decide_2a_fable.md` B, of the stage of the stand-in): the walk runs in the context of
      the hand-over that began it, made not visible, the steps of every package included; what a step has
      to say it says through the walk. Not taken: only the list, the hooks and the probe not visible; it
      needs a set and restore around each of them and gives a user the same messages. For concept B2 to
      confirm that its step needs no visible context (section 13).
    - The loop entries (`impl_decide_2b_fable.md` B 2). `chain walk (moves, part)` is the chain that ends
      at the part of the node's fact which these moves took out; `extend walk step chain` adds a step;
      `loop_at walk ctxt chain key` says whether the rule of the key, about to be applied at the end of the
      chain, is withheld. `with_origin origin f` says where the facts that `f` hands over come from:
      `Chain`, a chain that ends at the fact, or `Step`, the step that gave it, with the rule's key for the
      detection, its label, the rule with the trigger premise in front, the chain it was applied at and
      the conclusion it gave. A fact handed over there with a premise, or with another proposition than
      that conclusion, begins its chain again (runs ld3 6a and 6b: a hook or a list that changes the
      instance; the chain begins again, and the limit alone ends the walk). A `label` is what the warning
      prints for the rule of a step and whether that rule may be withheld; a dest rule may not.
  - For the template package's own use (ruling R25; run on `walk3.ML`, where no entry above changes with
    them and the code of the second package stays as it is):
    - `begin_walk {command, late, cause} f`, and one value that the package's own hand-over gives with the fact
      (`review_2/ruling.md` S5; walk-2; runs c1, c2, r5 and r5a of `D/review_2/defense_walk-2`; the judge's
      copy `D/review_2/judge/emul_s.ML`, with a small saturated form that has no loop detection). How far a
      walk goes below a fact is said per fact handed over, as count, limit, form and stop are; a walk has no
      limit and no depth of its own.
      - The value is one of three: first layer; under the limit; saturated with N. Without it the default
        holds: one layer on a theory and in the proof contexts of a declaration at theory level (below, "One
        layer only"; `impl_decide_sat4_fable.md` 2), under the limit elsewhere; the attribute
        `apply_templates` gives "under the limit". `together` is the walk with the defaults.
      - First layer: below this fact the walk opens only the fact itself and what is handed on at distance
        0 (the default form of the command, concept's entries on a theory, and their completion). For such
        a fact the limit refuses no template step and no stop of a template step is said; the widths are
        counted (`standin_2_findings_fable.md` C 3). Saturated with N: the saturated form.
      - The options of a walk. `late`: a completion; at a saturated fact a step that may not begin is
        then the warning and not the error. `cause`: what the warning of a completion names as its cause.
        No option tells a walk in a context that is not kept, the command's and the completion's in a
        block of a concept: such a walk passes a node of another package that the record has ("With the
        command's note" below), and it is told by its context, in which the walks keep what they see
        (`keep_seen`, `is_command` in `forward_walk.ML`; `impl_decide_sat5_fable.md` 3).
      - The command gives the same value with all its facts. A completion reads the value and the N of each
        due fact from the record (4.1 step 10), as it reads whether the fact was handed over by hand, and hands each
        due fact over once (section 5). So one fact has one value in a walk, and nothing is defined for two
        (`standin_3_findings_fable.md` B 5). Inside a running walk the value has no effect: what is handed
        over there belongs to the walk of its fact.
      - The limit of a fact handed over is the N recorded with it, in both forms of the attribute, else the
        option's (below, at the header of a block). `(limit N)` writes N in the record before the hand-over,
        and `apply_templates` by hand without it removes the recorded N (below, at `(limit N)`); the
        attribute gives the walk no limit. So `apply_templates (limit N)` keeps its N inside a `together`
        that an ML author writes (`standin_findings_fable.md` B 1; run p6 of `D/joined_standin/decide`:
        `h1` with `(limit 20)` and `h2` without, 30 rules later, handed over together, stop at 20 for `h1`
        alone, in both orders of the batch).
      - What it is for: after `template_instantiation (saturated 2000) h1`,
        `template_instantiation (saturated) h2` and `template_instantiation h3`, one late chain rule that
        fits all three is completed in one walk: each saturated fact to the end under its own limit, `h3`
        with its first layer, and the names those of the rules declared first, the parts of one concept
        fact numbered `(1)`, `(2)`. With depth and limit as options of the walk the saturated facts would
        get their first layer only; with a walk for each fact concept's entries would be named
        `h.late_a`, `h.late_a'` (section 5).
    - `hand_over_chain {rule, bang: bool} node`: the hand-over by a chain rule, with the rule's key and
      whether the rule has `!`; the walk decides on its way whether it is at distance 0 (below, "The
      distance belongs to the hand-on"; `standin_findings_fable.md` A 3, A 6). What is handed on at distance
      0 belongs to the step that made it and is not asked for the count, unless it is of the same level
      by another way: there it is asked for the count like any node of the level (`code_review/ruling.md`
      C31: the case arises only exactly at a limit that cuts, the cut is said, and a higher limit cures
      it; a table and a recursion for it are not built). It is opened when the node's own
      rules have been applied, before the walk goes on to another node, the nearer first. So the instance
      at the node itself is made first and takes the plain name (`[owner]`, section 7; run n3 S of
      `D/joined_standin`: `h.law` reads `k0 < s k0`, where opened inside the step it reads
      `s k0 < s (s k0)`). Without `!` it is
      recorded as handed on, and is opened only where the walk goes beyond the first layer.
      At level 0 the facts handed over together are the nearest: the own rules of all of them are applied
      first, then what lies at distance 0 from them is opened (`review_2/ruling.md` S7; walk-4; run a1 of
      `D/review_2/defense_walk-4`). So of two facts of one command or batch with a rule with `!` from the
      one to the other, the law is named after the fact itself, in every order in which they are listed and
      whether the law was declared before or after the command (case B3 above, with and without `!`):
      with `g2m [template_chain!]`, `template_instantiation fg fm` and `template_instantiation fm fg` both
      give `fm.closed`. A fact stated in a later command stays as section 12 item 18 has it.
    - Run (j0–j2 of `D/review_1/defense_implementability-2`): 97 / 85 / 44 / 18 / 8 instances at the limits
      100 / 64 / 32 / 16 / 0, as in run x1 (below); in four orders of declaration at the limits 3 and 100, the default
      form 3 instances each, with `!` 5 each, saturated 5 each; merges the same in both import orders. Not run
      there: concept's real code, `hand_on`, the loop detection in a saturated walk, R1–R5 proper, dest rules.
  - The walk keeps the record's part that is its own: with each fact that was a node, its width; with each
    fact handed over, the limit of the stop last said and whether it was handed over by hand; by kind
    and fact the
    chain of its first opening, what was handed on and by which rules with `!`, each hand-on with where it
    comes from, and with a node of another package that was handed on, its two functions (above). It keeps
    no mark of a withheld rule: the template step has the rules withheld in its own data, and a node of
    another package is never passed (`impl_decide_2b_fable.md` D 1 and D 2), but by the walk of a command,
    where its step is not run ("The walk through the record", above). It is the walk that keeps a
    stop from being said again, not the package. The rules met, the rules that R3 skipped, the rules
    withheld, the propositions and names given are the template step's own data and need no entry.
  - The tag is not the walk's: the template package exports `is_instance: thm -> bool`.
  - `[waits]` The step of another package (`concept_integration_fable.md` §3 and its addendum §2, after zone B's
    check; runs p3 S1, S2 and p5 T1 on `concept_integration/walk2.ML`, a copy of `reconcile/walk.ML` with
    marked changes; as `review_decide_mechanisms_fable.md` R22 has it):
    - It is a direct call (`dispatcher_shapes_fable.md` §5; ruling R25): the package hands its two functions
      in with each node, registers nothing, and nothing is looked up. Concept depends on the template
      package and calls it directly. Not taken: the step as a field of concept's record, looked up by the
      walk for nodes of concept's kind (section 11).
    - It keeps its own record of what it has taken. It gives no estimate, so its node is never passed: the
      step is called in each walk that reaches the node, and gives what is new by its own record (the one
      exception, the walk of a command at a node that the record has: above, "The walk through the
      record"). What a node
      handed on in earlier walks stays in the walk's record and is of the next level again, whether or not
      the step gives anything (S1: after a law declared later the step is called once and gives nothing; 1
      instantiation makes the law's instance at the entry of the earlier walk).
    - It says `left` where it refuses work for the count, and where it still holds work that it refused in an
      earlier walk and does not do under the limit of now either. So a fact that concept's limit stopped is
      taken apart again under a higher limit (S2: at the limit 3 the step refuses its fourth entry; at 100
      the step is called, gives the
      entry, and `h.law_d_1` reads). Needed of zone B's step for the second case: today the branch for a fact
      stopped at a limit not below the present one returns nothing silently (`concept_reasoner.ML` 7070–7089,
      read).
    - It calls nothing of the walk at its declarations. What its way of fitting gives is asked
      each time a node is taken apart, so for concept an entailment registered or deleted is seen at the next
      hand-over. Its other declarations change its own step or its hook, and an instance is not made again
      (inferred).
    - On a theory concept takes a fact apart again at every run (`concept_reasoner.ML` 7117–7122, read), and
      what it hands on again is dropped by the walk's record (p5 T1, three hand-overs of one fact: the step
      called 1, 1, 1 times; 2, 0, 0 instances). The walk counts nothing for a call; only `add` counts (run T1
      of c1: the step called 1, 1, 1 times and the width of the fact 4, 4, 4, with a stand-in step that adds
      only for new entries). For zone B to design: what a repeated call of that step costs, and that it adds
      nothing to the fact's count where it makes nothing new.
    - Inside the walk concept's stop and its loops go through `left` and `loop_at`; its own print sites are
      zone B's to remove there.
  - The template step: `one` is what one instance at the argument counts, `all` that times the number of rules
    that the argument still has to try (above, "The walk through the record"). Concept's step: its count
    becomes `count` and `add`, its limit `limit`, its chains `chain` and `extend`, its question `loop_at`.
    It gives no `one`, so it always begins, and no `all`, so it is taken last in its level (both below,
    "Concept's node at a full count"; the second is not decided in concept B2's session). The interface is
    the same whichever way that is decided.
  - Run through it (x1): the hierarchy HV gives 97 / 85 / 44 / 18 / 8 instances at the limits 100 / 64 / 32 / 16 / 0,
    as `level_walk/v1.out`; again at 32 nothing made, at 100 the 53 missing; a law declared at the deepest level, 1 instantiation;
    a node dropped or a hook failing, tried again when the fact is handed over again. A loop through both
    packages gives 1 instance with the chain passed through both, 16 and no loop seen with chains begun anew
    (`registries` s1 X1). The loop entries only compile in `reconcile/walk.ML`; theory level and merges were not
    run on it.
- Not taken: the estimate as a bound (a child is taken only if its estimate fits: 53 against 85 in HV at 64); a
  number per rule in `template`; an Isar option for what counts.
- The sentences of the option's documentation: section 12 item 13.
`[owner]` Concept's node in the walk: concept's extraction of a fact is one step, not a part per level. Decided in
concept B2's session, as concept B2 reports it (design B 38.1, MLML d77231f4), 16:03:41:「接受，请讲下一个」, to
"concept 对一条 fact 的前向作用在 BFS 里算一整步，不切成'每层交出一部分'".
- A node of concept is a fact handed to concept; its step is the whole extraction, counting into the walk's
  count; it hands on the entries that it put, as nodes of the next level. Every entry, by his word of 06:35:10
  (4.1 step 1:「建议始终交但用 `[apply_templates?]`」); zone B's report and `shared_walk_fable.md` have "the entries
  without premises" (an entry with a premise costs a lookup where nothing fits, and at an argument with a schematic
  variable, as `?i ∈ I ⟹ mon (G ?i)`, a rule whose trigger premise has assumptions can be instantiated).
  Concept B2 has every entry, also with premises, in design B 38.1 since 2026-12-26; how concept hands on is
  section 5 (`hand_on`).
- So of the order above, for concept: between the facts handed over all of it holds; inside one extraction
  concept keeps its own order.
- Lost with it: rules of concept that do not end and that the detection does not see take the count before the
  later levels (`shared_walk_fable.md` run w1 X3b; with the extraction as one step no order makes the 10 laws,
  `level_walk/` run c1). "In full, also beyond the limit" cannot be said of concept's whole traversal, which has
  no end where its rules do not end (181 ms at the limit 100, 7.6 s at 800, not ended after 91 s at 3200; c1 R1).
- Zone B's design of it (`Z/part_per_level/REPORT_fable_2026-12-25.md`; by
  reading, no run): a part per level could be had in one way only (the traversal cut at the two seams it has, its
  state kept between parts, in proofs only; about 100 lines of logic in concept) and can be added later without
  changing what is decided now. The shared count leaves concept's limit as it is (not "what is left"), so
  concept's refusal by size and the detector's bound keep their meaning until the stage in which concept's
  steps weigh the size by the curve (that report's stage 3). Its estimates for concept: the shared count and
  queue 110–170 lines; chains passing 90–140; the stage for the size 40–70.
- `[waits]` (ruling R11; figures reported by `D/review_1/defense_walk-limits-6`) Concept's count takes the
  curve in the same change in which it joins the walk's count, so before the high limit reaches concept's
  step; concept's refusal by size (`fits`) can stay until its own stage, as zone B decided. Without the curve
  a rule of concept that does not end and that the loop detection does not see costs 181 ms at the limit 100
  and 7.6 s at 800 (run c1 R1, below); with the curve the limit 700 is passed after 273 facts, in about 1 s.
  For zone B, as a note: concept's step reads `limit` and `count` from the walk when it begins, at each
  node; N does not reach it (below, at the saturated form).
- Concept's node at a full count, as decided in concept B2's session and as concept B2 reports his words
  there (design B 38.1):
  - In concept too the rules at the fact handed over itself always begin, whatever the limit and the count.
    2026-12-26 06:21:31:「可以」 (MLML 7b8c4e98, not implemented). On the template side this holds as decided
    (the fact handed over is opened in full; a node that was left, handed over itself, is opened in full).
  - A concept fact handed to concept while the walk runs, which is not the fact handed over (a template
    instance with `extract_concepts` in its list), is registered in the intro table and its activation list
    is done also at a full count; the rules at it do not begin and are stopped work; the count is passed by
    1 and the items its list forms. 2026-12-26 06:26:49:「接受，请讲下一个」 (MLML 0e7fe6d0).
  - `[owner]` In the default form of the command `template_instantiation` the step of concept at such an
    instance has a count of its own, as in a saturated application (below, "Concept's step inside a
    saturated application"), so the count of the fact handed over does not keep concept's rules there from
    beginning. In a proof the point above stands. 2026-12-27 11:40:32:「第 15 条 可以」.
    What it gives (run sat4 N6 of `D/impl_decide_sat/work/d8` with the switch `own_first_layer`; the second
    package is a stand-in): `template_instantiation h0` with 25 laws at the fact and the limit 20 begins the
    step at the instance `gr a` at 0 of 20; 26 made, nothing said.
    - `[waits]` How far it reaches, and what the count is. Decided by B3 under his leave of 2026-12-27
      12:33:21, to the question of how far it reaches:「计数这边交给你自决了」 (`impl_decide_sat3_fable.md` 1;
      run sat7 of `D/impl_decide_sat/work/d8`, the second package a stand-in). It holds in every walk of one
      layer, for an instance that a list hands to concept there.
      - The completion at a fact of the default form, at a rule declared later and at a merge: by his sentence
        of 2026-12-26 12:00:17 (section 5) it gives what the rule declared first and the command written after
        give. With the count of its own in the command's walk alone the three differ (run sat7 A: 25 laws at
        `H`, the limit 20, `tg: H x ⟹ gr x` with the second package's attribute in its list, that package's rule
        `gr x ⟹ grp x`): `tg` declared first leaves `grp a` in that package's table and says nothing; `tg`
        declared after the command begins the step at 26 of 20, leaves `grp a` out and says a stop; a merge
        leaves it out and says nothing. With the count of its own in the completion too, the table is the same
        in the three, also where that package's rules stop at the limit and where they go round (B, C).
      - An entry that concept hands over on a theory, and its completion: the template application goes there as
        the default form does (his 2026-12-26 12:44:06, below, "One layer only"). Run sat7 D: 22 laws at the
        entry `grp a` and `tq: grp x ⟹ q x` with the second package's attribute; on the theory the step at
        `q a` begins at 0 of 20 and that package's rule at `q` is applied; held against the count of the fact
        handed over it begins at 25 of 20 and is not.
      - The count is that of the saturated form without N (below, "How the walk gives it"): it begins at the
        width of the instance's fact; its limit is the one that a walk of the fact handed over would read, the N
        recorded by `(limit N)`, else the option's; what the step adds goes to both counts and to the widths; a
        `left` is the stop of a step under the limit, said and recorded for the fact handed over with that
        limit.
      - Concept's own forward activation of its facts is not touched: a fact handed to concept itself is no
        such instance, and its step counts with the fact (the first point above).
      - In a proof one count holds for the whole walk, the template steps too, and his point of 06:26:49 stands
        (run sat7 A, `h0` handed over in a proof: the step begins at 26 of 20, `grp a` is not made, the stop is
        said).
  - What ends growing rules on concept's steps is zone B's to decide. 2026-12-26 06:50:18:
    「第 4 点你自决好了。我觉得都可以」. Zone B changes nothing now: concept's refusal by size (`fits`) stays
    until its size stage is planned, after the bound of this section is settled (design B 38.1, MLML
    08238220).
  - `[waits]` (`open_ends_fable.md` §9 (a)) So a node of concept always begins, also at a full count (`one` =
    none; else a noted concept fact misses the intro table, design B 13.3), and no entry of the interface
    changes. That a package can refuse a step of its own by size beside the walk's counting is met by the
    interface as it stands (inferred): a step is the package's own function, and `left` is said only where
    the refusal is for the limit.
  - `[waits]` A node without an estimate is taken last in its level (`all` = none, the interface above). It
    is not decided in concept B2's session and is concept B2's to carry there (section 12 item 12).
The form of the one walk, as B3 takes it under the owner's word of 14:37:28 (`shared_walk_fable.md`; runs w0–w4 on
concept's tree with concept's real code, the template side a stand-in `shared_walk/fix.thy`):
- One walk, in the template package, under one limit. Every fact handed over, to concept's extraction or to the
  templates, by the user, by a list or by the other package, is a node of it and is taken at the next level by the
  package it was handed to. Neither package runs inside the other. One count, one option, one loop detection with
  one chain per node through both packages, one record of where a walk stopped, one warning.
- Each package supplies its step: the templates the opening of an argument, concept its extraction of the fact as
  implemented. A template instance counts as decided; concept's work counts in its own units (a concept fact 1 and
  the items formed, a batch 1, further work 1), weighted by the same curve, into the same number.
- Not as he put it, in four places. Concept's rules do not become template rules (concept keeps the fact's premises
  on the product and names nothing; R1 refuses an argument with a premise). Concept's extraction of one fact is one
  traversal to its end and as one step can take the whole count before the later levels (run w1 X3b; accepted,
  above). Inside simp and proof methods there is no walk: concept extracts alone under its nested limit and no
  template is applied. In the common case a concept fact puts no second concept fact into the table (`grp G0` puts
  `grp G0` only, run w0 X0).
- At the limit 64 (run w1). A loop through both packages (`gr x ⟹ grp (kk x)` in concept, `grp (kk x) ⟹ gr (ff x)`
  a template rule with `extract_concepts`): 64 instances and no loop reported with two walks, 32 with one count,
  1 with the chain passing. One fact that is a conjunction of 12 concept facts with 10 laws each: 130 instances
  and no warning with two walks; with one count 60 at 64, 90 at 100, all 130 at 200. The same with a chain that
  does not end at each: 832 against 51.
- What changes in concept is zone B's (design B 38.1). The report's statements about concept's code were checked by
  concept B2 (`Z/shared_walk_check/REPORT_2026-12-25.md`, 41 claims): no run is
  contradicted. Two of its facts bear on this design: in a proof the entries that concept puts never leave the
  traversal (`take_in` returns `products` only, `concept_reasoner.ML` 8583–8588, 9024–9031), so handing each entry
  to the templates needs a new output there; and concept's step runs past the count by design (5351–5363, 6088,
  6757), so "a step begins only while the count allows it" holds at the start of concept's step only.
`[owner]` A table of the arguments already opened is kept, with the width of each. 11:33:17:
「你说的是维护一个已经打开了的 arguments 的表是吗？若是，我赞同」, and in the same message
「记录每个 argument 所激活了的宽度」 (at the head of this section). The table rests on these words of his own,
the tag on his leave of 15:52:22 (above; section 7).

- A chain: a template rule whose instance is a fact is declared with `template_chain` (3.2;
  `ring_hom R S f ⟹ monoid_hom R S f`). What it hands on while the walk runs is only queued. A qualifier given
  there is a segment of the names (section 7). `[waits]` A chain rule is not applied to a family (R1; ruling
  R20): a law whose trigger premise is `⋀i. i ∈ ?I ⟹ monoid_hom …` is declared at `ring_hom` too where it is
  wanted there.
- `[owner]` A chain rule can say that what it hands on is at distance 0: the spreading from its instance is part
  of the spreading at the root and is no next level, so that the rules of `monoid_hom` act at a `group_hom` fact
  as its own do. It is written `template_chain!` (3.2). 2026-12-26 06:29:30:
  「我提议 chain `lemma [template [apply_template]]: ...` 要有一个参数允许把距离设置为 0：将这一层扩散透明地压入 root 上的
  扩散，而不算下一层」「这样可以把 monoid_hom 的 rules 无缝压入 group_hom 中」; 09:02:38:
  「赞同 改成 template_chain，距离 0 写成 `template_chain!`」.
  - `[owner]` The guard, since the step at the root is not under the limit: the same rule with `!` acts at
    distance 0 once on a chain; met again on that chain it counts as an ordinary next level. 2026-12-26
    06:43:10:「赞同 同一条 ! 规则在一条链上只按距离 0 用一次，再遇到就按普通的下一层算」.
  - `[waits]` (B3's) The chain rule's own instance is made and named as that of a chain rule without `!`;
    names do not change (a segment only where the chain rule has a qualifier); the distance is from the node
    that made the instance, so at a deeper node what a `!` rule hands on is part of that node's step.
  - `[waits]` The distance belongs to the hand-on, not to the argument that is reached, and whether a hand-on
    is at distance 0 is asked on the way of each walk (ruling R6, the runs of
    `D/review_1/defense_walk-limits-1` and `D/review_1/defense_implementability-3`;
    `standin_findings_fable.md` A 3, runs w2 and p7 of `D/joined_standin/decide`). It is his guard ("once on
    a chain", above) read on the way of the walk:
    - With each argument that a step handed on, the record has the rules with `!` that handed it on, if any
      (4.1 step 10); at a second hand-on of the same argument by the same step, and at a merge, they are
      joined (run w2 MJ of `D/joined_standin_2`). No distance is stored, neither with the hand-on nor with
      the argument that was reached, and no chain is read from the record for the guard.
    - A walk keeps, on its way from the fact handed over to a node, the rules with `!` that it has used at
      distance 0. What a node handed on is at distance 0 on that way where a rule with `!` handed it on that
      the way has not used; every rule with `!` that handed it on is then used on the way behind it
      (`standin_2_findings_fable.md` A 4). Every other hand-on is of the next
      level. A hand-on made now and one taken up from the record are told in the same way.
    - So what lies at distance 0 from a fact handed over is what the rules with `!` reach from it, each rule
      once on a way. Where the rules with `!` make no cycle (none leads, through rules with `!`, to an
      argument that it fits again), the guard refuses nothing, and what lies at distance 0 is the same in
      every order of the declarations, the imports and the commands (`review_2/ruling.md` S6; walk-3;
      inferred there). What `!` was made for, `group_hom ⟹ monoid_hom`, has no cycle. Where they make a
      cycle: "What remains", below.
    - An argument is opened wherever a walk reaches it at distance 0, also one that the record has as handed
      on and not opened by another way: in the same walk, at a later hand-over, in a completion; unless it
      is of the same level by another way, where it is asked for the count like any node of the level
      (above, at `hand_over_chain`; `code_review/ruling.md` C31).
    - A walk takes everything of one distance, with what `!` hands on there, before the next, and takes an
      argument once for each fact handed over, on the way that reaches it first. So within a walk the first
      arrival at an argument is the nearest one.
    - The name of an argument and the fact whose sequence of names it continues are those of the hand-on
      through which it is first opened (4.1 step 10).
    - What it is for. `to_add: ring_hom A B f ⟹ monoid_hom (addm A) (addm B) f` is declared `template_chain`,
      `g2m: group_hom A B f ⟹ monoid_hom A B f` is declared `template_chain!`, the law `hom_closed` stands at
      `monoid_hom`, and the facts are `zh: ring_hom ZZ Z5 red` and `gh: group_hom (addm ZZ) (addm Z5) red`.
      With the distance of its first arrival kept with the argument, `template_instantiation zh` then `gh`
      gives 2 instances and `gh.hom_closed` is undefined, and `gh` then `zh` gives 3. With the distance kept
      with the hand-on, `gh.hom_closed` is made in both orders, and adding a chain rule without `!` never
      removes a law. The two orders of `zh` and `gh` are a test (section 14).
    - What remains, known (`review_2/ruling.md` S6; walk-3; runs g1 and g2 of
      `D/review_2/defense_walk-3`): where the rules with `!` make a cycle and two ways of one fact reach an
      argument at distance 0, the argument is taken on the way that arrives first: the shorter one; of two
      equally long ones, by the order of the declarations and the imports. Where the other way has not used
      a rule with `!` that the first has, what that rule hands on behind the argument is a next level. So a
      theory can have an instance in one order of declarations, imports and commands that it lacks in
      another. Nothing is built for it (section 11).
      - The way round: hand over that argument itself.
      - It arises only where a rule with `!` fits again an argument that lies behind its own instance.
      - The runs: of the 120 orders of the reviewer's five rules, 60 give 7 instances and 60 give 9,
        wherever the command stands; with ways of different length (the defender's case S), one more rule
        with `!` declared before the command costs an instance (`W (s (t c))` is there with `sho` declared
        after the command or not at all); at a merge the import order and the place of the command decide
        (`W c` alone, or `W (s c)` too).
      - Beside his sentence of 2026-12-26 12:00:17 (section 5), which has this exception; he is to know it
        (section 12 item 45).
    - In three constructed cases with two ways every order of the declarations and the commands gives the
      same instances: 120 of 120 (G of w2), 120 of 120 (H; 6 instances in all 120 orders, where the second
      way alone would give 8) and 720 of 720 (G2). That holds for these three cases as run, not for every
      set of rules ("What remains", above). With the distance recorded at the
      hand-on and the chain of the first opening, 63 of 120, 24 of 120 and 378 of 720 orders differ, also
      where every rule is declared before the commands (`g0` then `b0` gives 5, `b0` then `g0` gives 7).
    - Two rules with `!` that hand one argument on from one node, among them one theorem declared a chain
      rule with `!` under two lists: all count as used behind it (`standin_2_findings_fable.md` A 4). With
      the first alone counted the order of their declarations decides (run w2 TW of `D/joined_standin_2`: 7
      instances in 60 of the 120 orders, 5 in the other 60; with all counted 5 in all 120), and a rule
      declared with two lists acts at distance 0 twice on one chain (run q2 TL of
      `D/joined_standin_2/decide`: the law at `G 0`, `G 1` and `G 2`; with all counted at `G 0` and `G 1`).
      What it costs is that of the two ways above: what the first rule hands on further down is a next
      level. The surveys G of w2, H and G2 of p7 give the same counts with it (120 orders 7, 120 orders 6,
      720 orders 8).
      So a chain rule declared with `!` under two lists that only declare acts at distance 0 once on a
      chain. A list that changes the theorem hands on another argument and is a rule of its own there
      (section 8, a rule is its key): each of the two acts at distance 0 once on a chain, as the changed
      theorem does when it is stated and declared by itself (`review_2/ruling.md` S18; key-5; run a of
      `D/review_2/defense_key-5`: `up` under the lists `[]` and `[THEN s]`, and `up` with the separately
      proved lemma `up2`, each give 15 instances and the same five laws, one result in all 24 orders of the
      command and the rules; under `[]` and `[intro]` 6 instances, laws at `0` and `0 + 1`). The guard
      speaks of the same rule, and a rule is its key, list included. For the order of the declarations
      where the rules make a cycle: "What remains", above.
    - The chain of the loop detection is not read on the way: the chain of an argument is that of the step
      that first opened it, kept with the argument (ruling R6; 4.1 step 10; "A chain is kept for each
      argument", above), and at a fact handed over it begins. Nothing at theory level depends on it, since
      no template step asks there; under the limit, which of two chains reaches an argument first decides a
      round, as he accepted with the three shapes (above). With the chain taken from the hand-on by which
      each walk reaches the argument, the ten bodies that have loops or two ways give the same
      expectations (`impl_decide_2b_fable.md` B 1; run on the copy `d5way` of `D/impl_decide_2b/work`, 473
      expectations); that would spare the chain kept with an opened argument, and it is not what concept
      does.
  - `[waits]` The rules with `!` of a context do not grow with a walk: `template_chain!` in the list of a rule
    is an error, so every rule with `!` comes from a declaration of the user's or from `add_rule`, and the
    guard above bounds what comes in at distance 0 (3.2; `review_decide_declaring_fable.md` R9).
  - The completion at a fact handed over by the default form of the command makes its first layer and what
    `!` brings in at distance 0, and nothing below a chain rule without `!` (his decision of 2026-12-26
    12:00:17, section 5).
- Chains are needed for plain predicates only: concept's own application covers what follows between concept facts, and the
  intro table never holds `ring_hom` or `monoid_hom`; design B 28's strict mode refuses a `[concept_extraction]` rule whose
  first premise is no concept fact (read, not run). Without chains the library states each law again at each predicate
  (about 8 for `ring_hom`, 5 or 6 for `module_hom`).
- Template applications outside a proof, and the attribute and the command for them.
  - `[owner]` A requirement: at any level `template` may be executed several times; `apply_templates` must not
    run the BFS several times. 2026-12-26 07:58:10 (`apply_attribute` there is `apply_templates`):
    「在任何层次里的 `[template]` 被执行多次我是能忍的，但在任何层次里 `[apply_attribute]` 要执行多次 BFS 我是不能忍，
    也许 apply_attribute 可以判定应该在哪个层级上启动 BFS？」
    And 2026-12-26 07:14:36, of a walk run in each of the contexts in which Isabelle applies the attribute and
    which it drops:「这个不能接受的。成本会太大」.
    `[owner]` How: the attribute chooses no context among those in which Isabelle applies it. It starts its
    BFS in every proof context it is applied to, and on a visible theory it raises its error (the next two
    points). 2026-12-26 09:28:29:「赞同 T」. Its uses are the two of the division below, a proof and the header of a
    block (2026-12-26 09:30:41:「1. 确认」), where Isabelle applies it once (`[waits]`, section 5 "By hand").
    Written elsewhere it ends in the error, before which the BFS may have run more than once, or it stands
    in a stock named locale, where it is not caught (both accepted with T, the next point).
    `[waits]` Where Isabelle applies it once in a proof, and where not (`review_decide_applying_fable.md`
    R17; run m1 of `D/review_1/decide_applying`; runs d1, d2 of `D/review_1/defense_user-semantics-7`):
    - Once, in a really visible context: where the fact is given before the method (`note`, `have`, `from`,
      `using`, `unfolding`, `supply`, `obtain`, `subgoal … using`), and in the header of a block.
    - 2 to 4 times among the arguments of a method (`simp add: K[apply_templates]`, `rule K[…]`,
      `(use K[…] in …)`, `(insert K[…])`). Isabelle evaluates the text of a method one to three times in
      contexts that are visible and not really visible and that it drops, then once for the proof. The
      attribute acts in each, so the BFS runs in each; it speaks only in the last (4.1 step 1). A fact handed
      over earlier in that context costs a walk through the record in each.
    - The writing that runs the BFS once is `using K[apply_templates] by simp`.
    `[owner]` That the BFS is repeated among the arguments of a method is accepted. It is a third exception
    to his requirement of 2026-12-26 07:58:10, beside the two accepted with T (before the error; a stock
    named locale). The design stays: the attribute acts in every proof context it is applied to, and the
    place is not refused. 2026-12-26 15:28:07:「1. 接受」 (1: this, with the counts of run m1:
    `by (simp add: K[apply_templates])` 4 times, `by (use K[apply_templates] in simp)` 3,
    `apply (rule K[apply_templates])` 2, `using K[apply_templates] by simp` once). By his word of
    2026-12-25 08:14:25 a declaration attribute has no place among a method's arguments (4.1 step 1).
    - The documentation says to write the attribute on a fact given before the method. Its sentence, as
      drafted (documentation is B3's to decide, section 8): "Write `apply_templates` on a fact given before
      the method, as in `using K[apply_templates] by simp`. Among the arguments of a method
      (`simp add: K[apply_templates]`) Isabelle evaluates it several times."
  - `[owner]` The attribute `apply_templates` stays. It raises an error where Isabelle applies it to a theory
    (a visible one, the next point) and acts in every proof context it is applied to; the temporary use in
    the header of a block is kept. 2026-12-26 09:28:29:「赞同 T」, T being: "the attribute raises its error
    only on a theory, in every other context it acts; the temporary use in the header of a block: kept;
    misuse not caught: the attribute written in a stock named locale". Accepted with it: in a stock named
    locale the attribute written on a lemma, a `declare` or the locale's assumption is not refused there;
    and before the error the BFS may have run more than once (2026-12-26 09:21:25:「在报错时可以作用 BFS 多次」).
    The text of the error is his wording, 2026-12-26 09:36:32:「8. 要干脆一点」, followed there by the text:

        The attribute "apply_templates" can only be used in a proof or in the header of a context; use the command "template_instantiation" here

  - `[owner]` The error is raised on a visible theory only. Where Isabelle applies the attribute to a theory
    that is not visible, the attribute does nothing; so the activation of a locale's stored fact at an
    `interpretation` or a `global_interpretation` at theory level is no error. On a visible theory (the
    user's own `declare`, `lemma`, `lemmas`) the error is raised. This narrows T by "visible".
    2026-12-26 11:58:28:「3 按你建议来」 (3: under T a stock named locale whose facts carry the attribute
    cannot be interpreted at theory level; the recommendation: this rule).
    `[waits]` "Visible" is read by `Context_Position.is_visible_global`, as run e8 of `D/open_ends` reads it
    (`open_ends_fable.md` §3, §8); what the attribute does at each kind of command is in the table below.
    `[waits]` The rule as run (`visible_theory_opus.md`; run v1 of `D/visible_theory`, a stand-in of the
    attribute under the rule, in the console of the stock worktree, no build; B3 read `v1.out`). The
    activations that Isabelle makes at theory level pass, and the interpreted facts exist; the user's own
    commands on a visible theory are all the error; the table below has each kind. Known with the rule:
    - One command of the user's own is not refused: `open_bundle b begin declare K [apply_templates] end`,
      also with `lemmas`, `lemma` or `unbundle` in it. At `end` the attribute reaches a theory that is not
      visible (`bundle.ML`, `conclude`) and does nothing, without a word. The one-line form
      `open_bundle b = K [apply_templates]` is the error. Only `Locale.activate_facts` and `Bundle` apply
      attributes to a theory made not visible (read: every `set_visible` in `src`).
    - In a stock named locale the order decides. A fact with the attribute added to a locale that the theory
      already interprets is the error at the user's own command (`lemma (in L) K [apply_templates]`: the
      partial evaluation, a proof context, then the theory, which is visible), since `Locale.add_facts`
      passes the new fact to the theory's interpretations without hiding the theory. The lemma first and
      the `interpretation` after it pass. A class always has an interpretation, so
      `lemma (in c) K [apply_templates]` is always the error.
  - `[owner]` The attribute takes its limit as an argument, by which the user sets the limit by hand. It is
    written `(limit N)`: `apply_templates (limit 700)`, `apply_templates? (limit 700)`. 2026-12-26 10:29:22:
    「建议给 apply_templates 一个参数以允许用户手动设置 limit」; 10:34:19:「两条是都定下」; the writing, 10:42:17:
    「赞同这三个名字」.
    `[owner]` `(limit N)` sets the limit of the fact it is written on, in that proof or block; it is not the
    limit of one application only. N holds for that fact at its later automatic hand-overs too.
    `apply_templates` written on the fact again without `(limit N)` returns it to the option's limit. His
    point on the header's limit (section 5: "The high limit holds for every BFS begun in the header of a
    block") has with it the clause "unless `(limit N)` is written on that assumption". 2026-12-26 15:30:49:
    「4. 好」 (4: this).
    `[waits]` In detail (`review_decide_applying_fable.md` R16; run l1 of
    `D/review_1/defense_user-semantics-6` and run l2 of `D/review_1/decide_applying`, on a stand-in):
    - Written with `(limit N)`, in either form, N is recorded with the fact handed over (4.1 step 10) before
      the hand-over, and the walk that the attribute begins reads it there, so that it has the limit N; the
      attribute gives the walk no limit (`review_2/ruling.md` S5; the interface, above).
    - An automatic hand-over of that fact that is written without `(limit N)` has that N as its limit, in
      place of the option: the hook under either flag, concept's function on indexed facts, Minilang and
      AoA, `apply_templates?`.
    - `apply_templates` written on the fact without `(limit N)` has the option's limit (in the header of a
      block `forward_app_limit_at_context`), and the recorded N is removed. `(limit M)` written again
      records M.
    - N is in the record, which is the context's: it holds in the proof or block where it was written and in
      the contexts inside it, and is gone at their end. It is per fact handed over: every other fact has the
      option, also an argument below the fact when the user states it and it is handed over itself (l2 G4).
      The attribute never writes a theory's record, so no merge joins two N.
    - Messages are unchanged. The stop warning of the walk at N is said once; the automatic hand-over that
      follows makes nothing and says nothing.
    - The ML values of the two forms are the attribute and record N alike. A walk begun otherwise from ML
      (`begin_walk`, `together`) has no limit of its own: each fact handed over in it has the N recorded
      with it, else the option's (`review_2/ruling.md` S5).
    - So where a flag is on, the user can lower the limit of one fact as well as raise it. With
      `auto_apply_templates_at_context` on, `context assumes h [apply_templates (limit 50)]: "R0 p" begin`
      stops near 50 and stays there (l1: the hook's hand-over at 700 then makes nothing; with N for one
      application only it makes 12 more). In a proof inside the block `using h` makes nothing; after `end` a
      lemma that assumes the same proposition gets its 97 instances (l2 G1).
    - To know for the text of the stop warning, which is his: a later automatic walk can stop at the user's
      own N (l2 G2: `(limit 20)` that does not cut, then 30 rules declared, then `using h` under the hook:
      13 made and the stop warning).
    - The sentence of the documentation, as drafted (documentation is B3's to decide, section 8):
      "`(limit N)` sets the limit of the fact it is written on, in that proof or block: later automatic
      applications to the fact keep to N. `apply_templates` written on it again without `(limit N)` returns
      it to the option."
    `[waits]` The order of the arguments is `apply_templates` [`?`] [`(limit N)`] [`K`], each optional:
    `apply_templates? (limit 700) K` (`open_ends_fable.md` §5; run e5 of `D/open_ends` on the stock tree,
    parsing only). It is the order of `template_instantiation (saturated N) K` and of `rule_format (no_asm)`:
    the mark of the form, the option in parentheses, the name.
    - `limit` is no keyword. `N` is any natural number, 0 included. Parsed as

          Scan.lift (Scan.optional (Args.query >> K true) false --
            Scan.option (Args.parens (Args.$$$ "limit" |-- Parse.nat)) -- Scan.option Parse.binding)

    - Any other order, a second name and a malformed option are Isabelle's own "Bad arguments for attribute"
      (`K (limit 700)`, `K ?`, `(limit 700) ?`, two options, `K L`, `(limit)`, `(limit -1)`, `(limit = 5)`,
      `limit 5`).
    - The ML values of the two forms take the two optional arguments, a limit and a name, as
      `Context_Rules.intro_query` takes its number.
    - All eight forms parse, with or without spaces (`apply_templates?(limit 700)K`); only `?K` needs a
      space (section 7). They parse in `have`, `using`, `from`, a goal's `assumes`, a header's `assumes` and
      `notes`, `simp add: K[…]`, and `(use K[apply_templates (limit 5) K] in simp)`; with `?` inside a method
      expression it is the accepted syntax error (4.1 step 1). Among the arguments of a method the BFS runs 2
      to 4 times (above; the table below has the row).
    - Known with it: `apply_templates 700` reads the name `700`, with no error (a number is a fact name in
      Isar, and Isabelle binds `local.700.leD`); `apply_templates limit` reads the name `limit`; `in` as a
      name is written in quotes.
  - `[owner]` The command for a theory and a local theory is named `template_instantiation`. 2026-12-26
    09:07:08:「赞同 template_instantiation（theory / local theory)」.
    - `[owner]` It makes only the first layer of the fact handed over and what `template_chain!` brings in at
      distance 0. 2026-12-26 09:33:24:「4. 只做第一层加 template_chain! 并进来的」.
      `[waits]` This default form in detail, from the verdict of `theory_first_layer_fable.md`, whose depth
      it is (runs t1–t3 on a stand-in, stock tree):
      - The first layer is the step of the fact handed over in full: every rule at the fact, at its parts,
        and at what the way of fitting gives at it. With it comes what `template_chain!` puts at
        distance 0, under the guard; no other template node is opened. The rule of a walk of one layer: a
        template node is opened only where no template step lies on its way from the fact handed over,
        distance 0 not counted; a node of concept is taken wherever it stands (below, "One layer only").
      - A chain rule without `!`: its instance is made, named and bound and the attributes of its list are
        applied; the instance is not handed over: it is recorded as handed on and not opened; no stop is
        said. It is opened where it is handed over itself, where its fact is handed over in a proof, by
        the saturated form (below), or where a rule with `!` also reaches it at distance 0 (ruling R6, above).
        The same for a `!` rule met a second time on a chain.
      - The limit does nothing for the template steps of this form (none refused, no stop warning), and
        neither does the loop detection (no rule withheld, no loop said; above, "Where the loop detection
        is asked"), the entries that another package handed on included (`standin_findings_fable.md` B 3;
        `impl_decide_2b_fable.md` A 1; by his word of
        2026-12-26 12:44:06 each such entry is handed over itself and gets its first layer); the
        widths are still counted, since a walk in a proof starts from them. The bound of 100,000, the dest
        limit and R1–R5 are unchanged. A step of concept at an instance has a count of its own there (above,
        "Concept's node at a full count"): the count of the fact handed over, against which no template step
        of this form is held, does not reach it. It can say `left` where its own count is at the limit (a
        rule of concept that does not end; an instance whose fact has its width at the limit), so this form
        too can have a stop to say and to record (below, "One layer only").
      - The run (t1; `to_monoid: ring_hom R S f ⟹ monoid_hom R S f` the chain rule, two laws at `ring_hom`,
        two at `monoid_hom`, the fact `zh: ring_hom ZZ Z5 red` on the theory; the four orders: all rules
        first, or one of `hom_one`, `to_monoid`, `hom_closed` declared after the fact). Instances in the
        theory: the walk at the limit 3 gives 3, 5, 3, 3; the walk at 100 gives 5 in each; one layer gives 3
        in each at both limits; with `!` on `to_monoid` 5 in each. First layer for the completion only, the
        walk otherwise, at the limit 100: 5 with the rules first, 3 with `to_monoid` declared late (t3).
      - Lost: a chain rule without `!` brings nothing behind its instance, so one fact has fewer instances
        by this form than as a `have` (3 against 5); the remedies are `!` on the rule, the instance handed
        over itself, and the saturated form. For this form the library's three chain rules need `!`.
    - `[owner]` In a block with fixed variables or assumptions its instances go to the theory in the exported
      form, with the block's assumptions as premises and their declarations with them. 2026-12-26 09:33:24:
      「6. 接受」.
      `[waits]` At an assumption of the block itself (ruling R14; the runs of
      `D/review_1/defense_user-semantics-3`) the exported instance is no new law. For an assumption of the
      trigger premise's shape it is the template rule itself at that assumption, `P ?n ⟹ Q ?n` for the rule
      `P ?x ⟹ Q ?x` and the assumption `h: P n`, and what its list declares is declared for it in the theory.
      Any `lemma [simp]` proved from the assumption in the block is exported in the same way. For an
      assumption, the way that stays inside the block is the header: `assumes h [apply_templates]`, or, for a
      law declared in the body of the block, the nested header
      `context notes h [apply_templates] = h begin … end` (3.1). The command is for facts proved in the block.
      His 「6. 接受」 was given on "a conditional simp rule"; what the rule is waits to be told him (section 12
      item 36).
      Where an exported instance has its conclusion among its premises (an instance that states an
      assumption of the block again) and its list has `[simp]`: with the feature `generic_mksimps` as
      the session "mksimps" has committed it, a simpset leaves its rewrite rule out; on an Isabelle
      without that change the theory gets it as a simp rule. What the other attributes of the list
      declare for it is not affected (section 9, "The session "mksimps"").
    - `[waits]` How the command runs in a local theory (ruling R1; runs j1 and j2 of `D/review_1/judge` on the
      stock tree, through `Local_Theory.notes` and through `Specification.theorems` with the same results in a
      theory, in `context begin … end`, in a block with an assumption, in a named locale and at an
      interpretation; the record's declaration in the runs d1 of `D/review_1/defense_isabelle-facts-1` and of
      `D/review_1/defense_implementability-1`). The command's context is a local theory, at theory level too,
      and Isabelle keeps nothing of the working context of a local theory after a command
      (`local_theory.ML` 167). So what 4.1 steps 9 and 10 say of a proof and of a theory does not carry the
      instances, their declarations and the record there. The command does it in four steps, each with
      Isabelle's own means:
      1. The facts. The command evaluates its fact references. It reads `K` from each theorem that a
         reference names, before the attributes written in its brackets are applied (section 7). Isabelle
         applies the attributes of a reference theorem by theorem (`proof_context.ML` 1140–1141,
         `attrib.ML` 220–224, read), so a reference has as many theorems with its brackets as without,
         and the package has no error for another number (`impl_decide_2a_fable.md` D 4). Each theorem
         is freed of flex-flex pairs, as an instance is (4.3; `code_review/ruling.md` C10).
      2. The walk. The walk of this section runs once, in the command's context made not visible; that
         context is not kept. It reads the lasting record of the command's context, the names given under a
         fact included, and not what walks of the attribute, of the hooks or of concept's hand-over wrote in
         that context (4.1 step 10; `review_2/ruling.md` S1; command-1). At making, the
         list of an instance is evaluated once by `Attrib.partial_evaluation`: its rule attributes are applied
         and give the theorem; the declarations that it leaves over are applied in the walk's context, so
         that later steps see them. That theorem is the one that is named and that a chain rule hands on (his
         decision of 2026-12-26 09:47:06, 3.2). All facts of the command are handed over together and are
         the level 0 of one walk, in the order written, each with its own count (`standin_findings_fable.md`
         B 8; run w2 D6, D7 of `D/joined_standin/decide`).
      3. The record. One `Local_Theory.declaration` writes what the walk of each fact of the command
         saw, where that walk changed something: of the rules, the hand-ons and the names those of this
         walk; beside it the nodes that the walk changed, and always the counts of the shortened names
         ("What it writes", below; `review_2/ruling.md` S1; command-1; `code_review/ruling.md` C24 with
         `review_points_fable.md` 1). In the body of a bundle it is declared for the contexts of the body
         alone ("What the declaration gives", below). In each context to which
         Isabelle applies it (in a proof context when the record is next read there, "What the record of a
         locale costs where the locale is opened", below), it joins what it
         writes into the context's record and into its lasting record (4.1 step 10), as a merge of two
         theories joins two records: rules met, what was handed on, names, propositions and sets of facts
         both; the width, the limit of a stop and N the larger. So it can be applied to one context more
         than once. At each
         application Isabelle gives the declaration a morphism and a context. An entry, that is an argument
         with what this walk recorded with it, is kept in that context where its argument arrives unchanged: the
         theorem carried by the morphism (`Morphism.thm`) has the proposition it had. The test is on the
         theorem, not on the proposition as a term: under the export from a block with an assumption the
         term stays and the theorem gains the assumption as a premise (run e1 C2 of `D/joined_standin`).
         What the entry holds is carried by the same morphism. A rule in it (met, skipped by R3, withheld,
         with `!` at a hand-on, or the rule that gave a name) is carried by its key: the proposition mapped
         by the morphism (`Morphism.term`), the values in the key's list mapped by the same morphism
         (section 8; `review_2/ruling.md` S15; key-2), and the rest as it is: where an entry is kept no
         premise is added in front, so the
         trigger premise keeps its number (inferred). The part at which a rule is met, skipped or
         withheld is mapped by the morphism too: a part that a locale's dest rule gives with the
         locale's parameter arrives as the interpreted one (`code_review/ruling.md` C16; body dp1 of
         the package).
         What a step or a list handed on goes through the morphism as the instance does that the note
         gives: every hand-on of a node or of an instance that is kept is carried, by the theorem that
         it is in that context (`code_review/ruling.md` C6; body ho1 of the package). An argument of
         the template package is recorded as the data of its hand-on, read from the node (the theorem,
         the fact under which names are given with the qualifiers, the argument whose instances at one
         rule are one fact, its place; the interface, above; `impl_decide_2d_fable.md` C), and is
         carried as that, each of them mapped; a node of another package keeps its two functions and
         gets the carried fact. Not taken: only the hand-ons whose theorems arrive unchanged; a law
         declared later at the instance of a chain rule of an interpreted locale was then not applied.
         Of the propositions that the rules gave, those whose instance arrives unchanged, each as the
         morphism makes it: the list of a rule can drop what an interpretation changes, so that the
         proposition before the list changes where the instance does not (`standin_findings_fable.md`
         B 9, B 10; `standin_2_findings_fable.md` C 14; run e1 C2, C3, D; `rereview_opus.md` F7; body lp1
         of the package: with `[template [THEN xz]]` the instance was made a second time where the
         locale is interpreted). The names are kept relative to the
         fact, each with the rule that gave it, carried by its key as the rules met are
         (`review_2/ruling.md` S9; names-1), and with the proposition of the theorem that it was given
         to, as the morphism makes it. The fact under which the names are given goes with them: its
         proposition by the same morphism (`review_2/ruling.md` S11; names-3), and `K` as the shortest
         name under which the context reads the fact, from the name as it is to the whole name through
         `Morphism.binding`; where there is none, `K` stays as it is, and a qualifier that can be left
         out is left out (section 7, at `K`; `standin_3_findings_fable.md` A; `rereview_opus.md` F2;
         body nk1 of the package). `K` of an instance follows the fact under which the instance is
         itself named (section 7, "An instance as a fact under which names are given").
         A name given under the fact goes with the
         record where its instance, or the argument at which that instance was made, arrives unchanged
         (`code_review/ruling.md` C7; `impl_review_opus.md` D1; `rereview_opus.md` F3, F4;
         `rereview_decide_fable.md` 1). Elsewhere
         the instance is made again when its fact is handed over, and takes its name then, by the
         questions of section 7 ("Binding an instance"). So below `sublocale D < s: L`, where the
         fact is `s.h`, the names of the instances at the fact itself go on where the fact's
         proposition arrives unchanged (`review_decide_names_fable.md`, run a2 SQ, where parent and
         child use one variable name; `review_2/ruling.md` S10; names-2). Where the `sublocale`
         renames or instantiates a parameter, the command there makes the instances again, and those
         questions, asked of the locale too, find the names that the locale already has.
         - `[waits]` What a user gets where an instance is made again (bodies zq1, zt4 and ho1 of the
           package: the locale's command saturated at a fact `pe` of the theory, a chain rule of the
           locale whose instance has the parameter, a law at that instance):
           - In a proof that interprets the locale `pe.law` reads the law, beside the
             interpretation's `j.pe.law`; after a second `interpret` the next is `pe.law'`. It is so
             too where the locale has no command or one of the default form: the name that a user
             writes does not depend on the form of the locale's command.
           - By the command in a block whose `interpretation` ends with the block, and in a named
             locale opened with an `interpretation` in it, the command prints `pe.law`, and the name
             is there after `end`.
           - Where the context reads the fact under the interpretation's name (a fact `lf` of the
             locale without the parameter), the name is the interpretation's own, `j.lf.law`. In a
             proof it holds these very theorems and nothing is bound; by the command in a block it
             is bound on the theory. The same below a `sublocale` without a prefix.
           - Not taken (the condition of `code_review/ruling.md` C7): the name carried also where
             the proposition of its fact arrives unchanged and no premise is added. The instance made
             again then has its name as given and binds none. In a proof `pe.law` is "Undefined fact"
             after the saturated command and after no other; by the command in a block the instance
             is printed without a name and `pe.law` is "Undefined fact" after `end`: the defect of
             s10 RA, where the fact does not change.
           - Not taken: one condition that leaves `pe.law` undefined in a proof and binds it by the
             command in a block. An `interpret` and an `interpretation` in a block apply the
             declaration alike, by `Locale.add_registration` on a proof context (`interpretation.ML`
             142–145, `generic_target.ML` 240–246, read). Only the choice of the name could tell them
             apart, and it would need, with every name carried, where it came from.
           - Not taken: the name asked of the argument's group, which for an entry is the other
             package's fact; after the locale's saturated command a later instance then took the name
             `….pl` for `….pl'` (`rereview_opus.md` F3; body na1 of the package).
         - `[waits]` What it writes (`code_review/ruling.md` C24 and what `review_points_fable.md` 1
           decided of it, with `impl_points_opus.md`; the bodies rx1, rx2, rx3, b3 and kx1 of the
           package; `impl_decide_left_fable.md` C, D and G 2 to G 4):
           - What the walk of a fact handed over saw is written, so that it stands by itself in a
             context that lacks what the command's context had before the walk (the case (b')
             below). With each argument that the walk opened, passed or reached: its theorem, its name
             and the fact whose sequence of names it continues; and in its set of facts the facts of
             this command whose walk saw it and changed something, and those that are new in the set.
           - Of what adds up from walk to walk, only what this walk changed: the rules that it met,
             that R3 skipped or that were withheld (a rule is withheld in a command's own walk by the
             saturated form alone, section 6, "Where the loop detection is asked"); what a step handed
             on; the names given; a width and the limit of a stop. Those of before belong to
             instances that may end with the block (`review_2/ruling.md` S1).
           - A fact handed over again whose walk changed nothing is not written, also not as a fact
             handed over, and neither is what its walk alone saw. A walk changed something where the
             record lacked a node that it opened; or where at a node that it saw a rule was met,
             skipped by R3 or withheld (a template node hands on more only then), or a width, a stop
             or the form of a fact changed; or where the fact is new in the set of facts of an
             argument. A node that the limit refuses is seen and not opened, and does not count again
             at the next command. So a command written again costs by what is new ("What a command
             written again costs", below), and a command that changes nothing writes nothing. In the
             case (b) known below, a block-only `interpretation` that already brings the fact's
             instances, the theory does not get the fact: a rule declared later completes nothing at
             it, and the command after `end` makes its instances (b3 S, rx2 S8, rx3 K2, N6 and O1 to
             O3).
           - Beside what these walks saw, a node at which the walk changed something is written: one
             that the walk passed for what it handed on and whose width changed, and what a walk
             begun at the end of the command's walk changed ("Known, of a hand-over that the design
             does not have", below).
           - A node of another package that the record had before is passed by the walk of a command
             and is not written: its step has not run where that record is lacking. An argument that
             is named after that node's fact is written only where this walk settled a rule at it;
             else it stays in the sets of facts alone, and is opened anew under the instance that the
             theory makes (`impl_decide_left_2_fable.md` 1; rx3 N3 to N6). With a rule new at the
             entry in a block, a rule declared later on the theory makes the same 2 instances whether
             or not a rule of the locale had opened the entry before (N4, N5). Where the walk in the
             block changed nothing, the command on the theory makes the instance and the law at its
             entry under the theory's own names (`h.tg`, `h.tg.mgp`; N6).
           - The chain of an argument and of a hand-on is carried as it is, not through the morphism: it
             is how the argument was reached where the command stood, and `forward_loop_detection.ML` has
             no way to map a chain (`impl_decide_2b_fable.md` B 6). A later walk under the limit goes on
             from it, in the locale and behind an interpretation where the argument arrives unchanged
             (runs dz2 W1 and W3 of `D/impl_decide_2b/work/d5`: after the command, a proof makes the law
             at what was handed on and stops the round there; command and proof together make what a
             proof alone makes).
             - Known, inferred: where a rule on the chain has another key in the receiving context (its
               proposition or a value of its list changes under the morphism while the argument does
               not), it is not found on the chain there, and a round through it is stopped one round
               later.
             - Not taken: the chain begun again at what a command carries. Command and proof would then
               make one round more than a proof alone (inferred).
           - With a fact that is written as handed over: its own argument (its theorem, its name) and
             itself in the set of facts of that argument; the names that this walk gave, with `K` and
             the proposition of the fact; its width and the limit of its stop, where this walk changed
             them; and how this command handed it over: by hand, and saturated with the N of the
             command, or not. The form is written whole, not as a difference to the start: where the
             record of the command's context had the fact as saturated and the command is of the
             default form, "not saturated" is written, and the join in each context keeps the larger N.
             - What a user gets (rx2 S2, S3, S7 to S9): `(saturated 9) f` in a locale, a block-only
               `interpretation` and `(saturated 9) f` again in the block, with a rule new there, leave `f`
               on the theory as saturated with 9; with `(saturated 10)` in the block, with 10. With
               `(saturated 10)` and no new rule the theory has `f` as handed over saturated with 10,
               and `A a` and `B a` with nothing met; a rule declared later that fits `B a` then makes
               `f.ca`, `f.cb` and its own instance. With `(saturated 9)` and no new rule it has
               nothing of `f` (the case (b) below). On a theory alone, the default form and then
               `(saturated 5)` at which nothing new is made leave `f` saturated with 5.
             - Not taken (the package of 2026-12-27 07:23 UTC): the N written only where it differs from
               that of the start. In the first case `f` is then not saturated on the theory with 9, and
               saturated with 10.
             - `[waits]` A fact that the record had as an argument and not as handed over
               (`impl_decide_left_2_fable.md` 2; runs kx1 and rx3 X4 of `D/impl_decide_left/work`, on
               the package, on the copy `d9l` and on the copy `d10`). The walk of another fact opened
               its argument; this command hands it over, its walk passes it and settles nothing. It
               is written as handed over: the hand-over is what is new, and a completion hands each
               fact of a set of facts over again in its own form (4.1 step 10).
               - On a theory: `template_instantiation (saturated 2) f` reaches `B a` and `C a`, and
                 `template_instantiation fb` with `fb: B a` makes nothing. A rule declared later that
                 fits `B a` is made by the first layer of `fb` (`f.r2: R2 a`, kx1 K3). Not taken (the
                 copy `d9l`): `fb` not written; the completion of `f` is then cut at its limit, its
                 warning is all that is said, and nothing is made.
               - After a block: `(saturated 9) f` in a locale, a block-only `interpretation` and
                 `template_instantiation fb` in the block leave `fb` on the theory as handed over in
                 the default form with nothing met. A rule declared later that fits `B a` makes its
                 first layer (rx3 X4: 2 made). The instances are `f.cb` and `f.r2`: the argument has
                 the name of the hand-on through which it was first opened, and `fb.r2` is no name
                 (section 7).
             - `[waits]` `K` and the proposition of a fact are written with every fact that is written
               as handed over, also where this walk gave no name; and with the fact whose sequence of
               names a written argument continues, also where that fact is not written as handed over
               (`impl_decide_left_2_fable.md` 2; run kx1 K1 and K2). A later walk reads the `K` of
               the fact there: a generated name, and the `K` of the fact of another package's node
               (section 7). The names themselves stand by `K` and the proposition and need no entry
               of the fact (4.1 step 10). After
               `(saturated 9) f` in a locale, a block-only `interpretation` and `(saturated 10) f` in
               the block, a rule declared later makes `f.ca`, `f.cb` and its own instance; a second
               chain rule in the next theory gives `f.cb'`, and `f.cb` stays. Without `K` (the copy
               `d9l`) the next theory binds `f.cb` again, and `f.cb'` is undefined. The same holds for
               `f` after the command at `fb` above, where `f` is not handed over on the theory (K2).
             - `[waits]` A fact that only an earlier command handed over is not written as handed
               over, also where this walk settles a rule at it: it is written as an argument is, with
               its name by the point before (`impl_decide_left_2_fable.md` 2; runs rx3 X5 and kx2).
               With `fb` and `(saturated 9) f` handed over in a locale, a block-only `interpretation`,
               a rule new at `B a` and `(saturated 9) f` in the block, the theory has `f` as handed
               over and `B a` with the rule, reached from `f`. A rule declared later that fits `B a`
               makes `f.ca`, `fb.cb` and its own instance, with `fb` written as handed over (the
               copy `d9l`) and without. The hand-over of `fb` is the locale's, and nothing enters a
               theory's record through an interpretation ("What the declaration gives", below).
           - With each rule, the propositions it gave in this walk, each with what that instance's list
             handed on.
           - The counts of the shortened names (section 7), as the walk left them, in every context in
             which the declaration keeps anything, joined by the larger; also where the fact that got the
             name is not kept there (`impl_decide_2d_fable.md` A 4; runs gn1 H4 on the package, dd2 G4
             and dd3 of `D/impl_decide_2d/work`). The counts follow the names: the note binds an instance
             `E_2.t` on the theory and at every level, and the next proposition with the shortened name
             `E` in any of them gets `E_3`. After a block with the assumptions p1 and p2 without names,
             handed over there (`E.t`, `E_2.t`), a second block with p3 gives `E_3.t`.
             - Known: an assumption without a name that is stated again in a second block and handed
               over there is a new fact there. Where its name is shortened it gets the next number, and
               the theory a second fact with the proposition of the first (`E.t` and `E_2.t`, both
               `p1 ⟹ …`). Where its name is whole (`mono_ff.t`) or written, the second block binds no
               second name (4.1 step 9).
             - On a theory nothing of them is kept where the command stood in a named locale, in a block
               of a concept or in an instance context ("One exception", below); for the two blocks they
               go under the block's name. An interpretation on a theory brings no count: after the
               command at two facts without names in a locale and `interpretation i: L`, the theory has
               `i.E.t` and `i.E_2.t`, and its own first proposition with the shortened name `E` is `E`.
               A proof that interprets the locale has the locale's counts with its record: its own next
               such proposition is `E_3`, and `E_2` is no name of the proof.
             - Not taken (inferred): the count carried only where a fact that has the name is kept. The
               theory would have the names `E.t`, `E_2.t` and no count; the second block's p3 would be
               `E.t'` on the theory.
           - Not the N of a `(limit N)`: the attribute alone writes and removes it, in the context's
             record, and the command reads the lasting record.
           - `[waits]` Why what the walk of a fact saw is written whole, and of a fact whose walk
             changed nothing, nothing (`code_review/ruling.md` C24; `review_points_fable.md` 1;
             `impl_decide_left_fable.md` C and D; the bodies rx1, rx2 and rx3 of the package). The
             declaration is applied to contexts that lack what the command's context had before the
             walk: the theory, where a block-only `interpretation` brought a locale's record into the
             block (the cases (b) and (b') below). What the walk changed alone leaves there an argument
             without the fact that reaches it, a fact that the record does not have as handed over, or
             a saturated fact without the arguments below it, at which a rule declared later finds
             nothing. So what the walk of a fact saw stands by itself wherever it is kept. Of the
             rules, the hand-ons and the names only those of this walk are written: those of before
             belong to instances that may end with the block (`review_2/ruling.md` S1).
             - What the walk did not see is not written, also where the record of the command's
               context has more of the fact. With `f: A a`, the chain rules `ca: A ?x ⟹ B ?x` and
               `cb: B ?x ⟹ C ?x`, `template_instantiation (saturated 9) f` in a locale, a block-only
               `interpretation`, a rule `A ?x ⟹ R1 ?x` and `template_instantiation f` in the block: after
               `end` the theory has `A a` with that rule, reached from `f`, and `f` by hand in the
               default form. `B a` and `C a`, which the locale's walk reached, are not in the theory's
               record. A rule declared later that fits `B a` alone makes nothing, and the command at `f`
               on the theory makes `f.ca` (rx1; rx2 S1).
             - Not taken (the package of 2026-12-27 07:23 UTC): of a fact at which the command settled
               something, all that earlier walks reached written too. The rule that fits `B a` alone
               then makes `f.ca` at its declaration and not its own instance; the theory's record says
               that the default form has reached below its first layer; and the declaration goes through
               the whole table of the arguments reached at every command that settles something at a
               fact recorded before.
             - Not taken (the package that `D/code_review` read): of a fact whose walk settled a rule,
               only the entries that the walk settled, by cases, some fifteen conditions. With
               `(saturated 9) f` in the locale and again in the block, a rule at `A a` new in the block,
               and a rule at `B a` declared after `end`, the theory has `f` as saturated and lacks the
               instance at `B a` until the command is written again.
             - Not taken (`code_review/ruling.md` C24 as ruled; `standin_3_findings_fable.md` B 3):
               what the walk saw written also of a fact whose walk changed nothing. In the case (b)
               the theory then has the fact as handed over with nothing made, and the declaration of a
               later rule makes its whole first layer as a side effect (section 11). Every command
               written again then writes all that its walk saw, and a locale applies that at each
               opening in which its record is read ("What a command written again costs", below).
             - Not taken: an entry not carried where the receiving record has it; it still costs
               look-ups for each entry at each application, so the opening of a locale still grows
               with facts times commands. Not taken: all or nothing for the whole command; a locale
               with one new rule at one of 300 facts would still write 300.
           - Known, of a hand-over that the design does not have (`impl_left_opus.md` section 4,
             point 5; `impl_decide_left_2_fable.md` 3; run px1 B of `D/impl_decide_left/work`): a
             fact that another package hands over from an action at the end of the command's walk
             (`at_end`) begins a walk of its own in the command's context, under the limit as in a
             proof. It is no fact of this command. Where the record did not have it as handed over,
             the declaration writes that it was, with its argument, its width and itself in its set
             of facts; a rule declared later then completes it by the default form (P1: 1 made).
             Where the record had it, nothing of it is written, and a rule declared later completes
             nothing at it (P2; run again on the package by `impl_points_opus.md`: the command in the
             block passes the node from whose step the action comes, so that hand-over does not
             happen again). The limit of a stop that such a
             walk says is not written, so the stop can be said once more where the fact is next
             handed over. An action at the end is for what a package writes when the walk has ended
             and for the binding of the names (the interface, above); a package hands a fact over
             from its step.
             The run is of the package without the point "At theory level" of "One layer only"
             (below). By the test of that point, a walk that such a hand-over begins where the
             command stands at theory level is of one layer and says nothing (inferred; the two are
             not run together).
             Not taken: such a fact written as a fact of this command is, with its form and the
             limit of its stop; a rule for a use that no package of the design has.
           - Known: a width is written where this walk changed it, as the walk left it. Where the walk
             began with a width from instances that end with the block (the case (b') known below), the
             theory's width of the fact counts them (run b3 W: 3 for one instance). Where the walk
             made nothing and the fact is written for its form alone, no width is written (rx2 S7).
             - `[waits]` Known with it, at the fact of another package's node that the walk passed
               (`rereview_opus.md` F6; `rereview_decide_fable.md` 2; runs zt7, zq2 and zq3 of
               `D/code_review/rereview/decide`; the second package a stand-in whose rule does not end,
               the limit 6). The theory gets the width of that fact, as the walk left it, and not the
               node: the step has not run there. When the fact is next handed to that package on the
               theory, the step begins at that width. Where the locale's command had stopped at the
               limit, it begins at a full count (11 of 6) and puts nothing: a rule declared later
               makes no instance at the entries, 0 against 5 without the locale's command, and the
               stop is said for the fact handed over. With the limit raised (30) the next rule
               declared makes its instances and those of the rule before (18 of each). The command
               written again does not, since the walk of a command does not call the step again
               ("With the command's note", below). Below the limit nothing is lost (rx3 N4, N5,
               above).
             - Not taken: no width written for a node that the walk passed, one line; zt7 then gives
               the 5 instances. On one theory the default form, a chain rule at the entry and then
               the saturated form leave the fact of the node at 2 where 4 were counted (zq2 W): the
               count of a later command is lost where the node stays. Not taken: the width written
               only where the context has the node; the declaration would ask the record of every
               context, for a case at the limit whose stop is said.
         - It is declared before the note (`standin_findings_fable.md` A 7): a declaration that the note
           carries can register a rule on the theory (a `template` in a list), and the completion that this
           registration makes must find the facts of this command recorded, with the rules they have met.
           With the note first, `template_instantiation hg hf` lacks the instance that
           `template_instantiation hf hg` has (run d1 of `D/joined_standin`), and an instance can be made a
           second time (run p4 of `D/joined_standin/decide`). Not checked: a named locale and a proof; the
           saturated form.
         - `[waits]` What the lasting record gives, and what is known with it (`review_2/ruling.md` S1;
           command-1 with its cases (a), (b), (c); runs c1, rp1, rc1, rp2, rp2x of
           `D/review_2/defense_command-1`; the flag is not in the stand-in, the form `apply_templates?` in
           the header stands for it; nothing ran on concept's tree or with the saturated form):
           - `context fixes n assumes h: "P n" begin`, `template_instantiation h`, `end` gives the theory
             `h.ra: P ?n ⟹ Q ?n` with and without a hand-over of `h` in the header, by the attribute or by
             the flag `auto_apply_templates_at_context`. After `end` the command written again makes
             nothing, and later rules complete the fact.
           - Known: in the block the first layer of a fact handed over in the header is made a second time
             by the command, and its list is applied again. A name that the header's hand-over gave can
             go to another instance then, since the command reads the names of the lasting record alone
             and a later statement replaces a name (section 7; `check_faults_opus.md` C;
             `review_stage3_fable.md` C; body nb1 C of the package). With `rq: P ?x ⟹ Q ?x` and the
             chain rule `r2p: R2 ?x ?y ⟹ P ?x`, after
             `context fixes b assumes h [apply_templates?]: "∀z. P z ∧ R2 (f z) b" begin` the name `h.rq`
             reads `Q (f ?x)`: the form with `?` leaves `rq` out at `P ?z`, whose variable stays open.
             `template_instantiation h` makes `Q ?x` and binds it as `h.rq`, in the block and on the
             theory; `Q (f ?x)` has no name until the block ends, and is `h.rq'` after the saturated
             command. With `[apply_templates]` in the header the two forms agree and nothing changes;
             in a proof, `note h [apply_templates]` after the form with `?` keeps `h.rq` and gives
             `h.rq'`.
           - Known, the case (b): where a block-only `interpretation` already brings a fact's instances
             (`template_instantiation (in L) k2`, then `context begin`, `interpretation i: L e`,
             `template_instantiation k2`), the command at that fact makes nothing in the block, as in a
             proof that interprets the locale and below a `sublocale` ("What a user gets of the exception",
             below). After `end` it makes them on the theory.
             The case (b') (`standin_3_findings_fable.md` A; the bodies s01 b', b3 S' and rx2 of the
             package): where the walk of the command changes something there, as for a rule that the
             locale has not met, the instance is named under the fact (`k2.rd`) and the theory gets
             what that walk saw: the fact as handed over, and each argument that the walk opened,
             passed or reached, with the rules that this walk met alone. The rest comes when the fact
             is next handed over on the theory: by the command after `end`, or by the completion at a
             later rule that fits one of these arguments. Where the rule of the block fits an argument
             below the fact (`C a` above, by the saturated form), the theory has the fact as handed
             over, the arguments on the way without a rule met, and `C a` with the rule, all reached
             from the fact; a rule declared later that fits `B a` then makes `f.ca`, `f.cb` and its
             own instance (rx2 S4, S10).
           - Known, in a block of a concept: after the command at the block's axiom, later openings do not
             make `ax.R` again, since the stored `C.ax.R: mon ?S ⟹ …` serves (emulated; that concept's simp
             solves its premise `mon S` is inferred).
           - Both halves are needed: with the declaration carrying only what its own walk settled, the
             command after the header's hand-over still makes nothing in the block; with the command
             reading the lasting record alone, a block-only `interpretation` still leaves rules met on the
             theory whose instances ended with the block (the defender's runs a1 to a3).
           - Not taken: that a chain rule count as met only if what it handed on arrives unchanged.
             The rule counts as met where its instance arrives, and the walk goes on from what the
             instance handed on, in the form that this has there (step 3; `code_review/ruling.md` C6).
         - `[waits]` One exception (`plan_review_entry_fable.md` §4; from run p1 of
           `D/review_1/decide_applying`, and `Locale.add_facts`, `Locale.add_declaration`,
           `Generic_Target.theory_declaration` and `locale_declaration`, read: in the stock worktree
           `locale.ML` 667–691 and `generic_target.ML` 428–429, 465–468): where the command stood in a named locale
           (`Named_Target.bottom_locale_of`), in a block of a concept or in an instance context (the first of
           concept's two functions gives a block, "a block of a concept" below), the declaration keeps
           nothing in an application on a theory (`standin_2_findings_fable.md` A 6). For the two blocks the entries
           go under the block's name. Without the exception a fact of the theory handed over in an instance
           context without an assumption arrives unchanged, enters the theory's own record, and its instance
           is bound as the theory's (`T1.pe.Lib.law2`, run b1 I of `D/joined_standin_2`, control), against
           "The theory's own record does not know it" (below).
           For a named locale such an application comes only from an interpretation of the locale at theory
           level: one that the theory has already (`Locale.add_declaration` passes a new declaration to
           them) or a later one. There a theorem of the theory arrives unchanged (p1 D4), so that without
           the exception a fact of the theory handed over inside a named locale would enter the theory's
           record at each interpretation.
         - What the declaration gives, by where the command stands:
           - at theory level and in `context begin … end`: a fact of the theory is recorded on the theory
             and at the levels of the block, and is completed later (p1 A, B; d1);
           - in an unnamed block with fixed variables or assumptions: an argument is recorded in the block
             only, a fact of the theory too where the block has an assumption, since the export puts the
             assumption on it (p1 C1, C2); nothing is completed. In a block that only fixes variables a
             fact of the theory arrives unchanged and is recorded on the theory (inferred, not run);
           - in a block of a concept and in an instance context: the entries are kept in the theory's
             record under the name of the block, as the block has them, and are completed (below, "a block
             of a concept");
           - in a named locale: recorded with the locale. The record is there again where the locale is
             opened (`context L begin`, `(in L)`; p1 D3, d1), in a locale that extends it (run a1 A3 of
             `D/review_1/decide_names`), and, for the arguments that arrive unchanged, in a proof that
             interprets it and in a locale below a `sublocale` of it (run e1 X3, X4 of `D/joined_standin`);
             never in a theory. So nothing handed over in a named locale is
             completed, a fact of the theory included, and nothing enters a theory's record through an
             interpretation (section 5);
           - `[waits]` in the body of a bundle (`bundle b begin … end`): recorded in the contexts of the
             body only (`code_review/ruling.md` C8; body bu1 of the package). The bundle gets what the
             lists of the instances declare, without the names, as Isabelle keeps no name there for
             `lemmas` (isar-ref, `bundle`), and so it gets no record: it does not hold that the
             instances were made. Where the bundle is used the lists act, and the command or the
             attribute at the fact makes the instances with their names; their lists are applied again
             (after `unbundle b` the command makes its 2 instances). The command written again in the
             body makes nothing. The declaration is `Generic_Target.standard_declaration` there, what
             the bundle target does for the contexts of its body; a bundle is told as the one target
             that refuses definitions. Not taken: the command refused in a bundle; the manual admits
             `lemmas` there. Not taken: the record declared into the bundle; its next use took the
             instances for made, without their names.
         - What a user gets of the exception (`standin_findings_fable.md` A 8). In a theory that interprets
           `L`, the instances that
           `template_instantiation (in L) pe` made at a fact `pe` of the theory are the interpretation's
           facts (`i.pe.R`), and the theory's record does not know `pe`. The command at `pe` on the theory
           makes its instances there: a second fact with one proposition under another full name (section
           7), which later rules complete. `pe` handed over in a proof that does not interpret `L` makes
           them in the proof. The exception is for a theory alone, where the completion reads the record.
           In a proof that interprets `L` (`interpret j: L …`) and in a locale `M` below
           `sublocale M < s: L …` the entry is there, since `pe` arrives unchanged: `pe` handed over there
           makes nothing, its instances are the interpretation's (`j.pe.R`, `s.pe.R`), active as the locale
           declared them, and `pe.R` is no name there, as for every fact whose proposition was reached
           before (section 7; run e1 X, X3, X4: `j.k2.rq` reads `Q d`, `k2.rq` is "Undefined fact"). A
           rule declared later in such a proof gives its instance under `pe`, the name under which the
           proof reads the fact (section 7): `pe.rd` beside `j.pe.R` (`standin_3_findings_fable.md` A; runs
           s01 b'' and e1 X3 of `D/joined_standin_3/decide`).
           An instance that the locale's command made at an argument with a parameter of the locale,
           as behind a chain rule of the locale, is the interpretation's too (`j.pe.law`). Its
           argument does not arrive, so `pe` handed over there makes it again, as `pe.law` (step 3,
           "What a user gets where an instance is made again").
           Without the exception `pe.R` would be "Undefined fact" after the command on the theory,
           since the rules would count as met there; and whether later rules complete `pe` on the theory
           would depend on whether the theory interprets `L`.
      4. The note. When the walk has ended, all instances are noted by one note through
         `Specification.theorems` (the function behind `lemmas`), in the order of binding (4.1 step 9), in a
         context that
         is not visible. The attributes of each fact are, in this order: one mixed attribute that puts
         back the `Rule_Cases` tags of the theorem as it came out of the list, with `consumes` raised by
         the premises that the export puts in front where the theorem has that tag, and sets the
         package's tag in its first state (4.1 step 3; `code_review/ruling.md` C5; bodies tg1 and tg2 of
         the package); the declarations left over; the package's tag in its final state, last, as a mixed
         attribute (`Thm.mixed_attribute`; a rule attribute behind a declaration makes the note
         fail with "Mixed dynamic attribute followed by static rule"). Isabelle carries the facts and their
         declarations to the theory, to every level of the block, to the locale and to its interpretations.
         Not taken: `consumes` alone put by the note, counted from behind as `inductive` writes it; the
         case names and the names of their hypotheses were lost in a block and in a locale, and that
         form reads 0 where every premise is consumed.
         - `[waits]` The command prints what it noted, as every command of Isabelle that notes theorems
           does (`theorem foo.grl: R4 1`): all that is noted, as `inductive_cases` prints its theorems,
           the instances without a name included, which a user sees nowhere else; in a locale in the
           form `h.pq: Q n`. A command that makes nothing prints nothing, and `show_results` turns it
           off as for `lemmas`. A completion prints nothing (`code_review/ruling.md` C23 (1)).
           - `[waits]` An instance is printed whole whatever its size, as every command of Isabelle prints
             what it notes and as the warning of the bound prints its fact (above;
             `doubling_time_opus.md`; `review_stage3_fable.md`, "Printing"). The one case found in which
             that costs: `template_instantiation (saturated)` with a chain rule that doubles its
             argument under an application, `additive f ⟹ additive (λx. f (f x))`, which the loop
             detection does not see and the size bound ends. It makes 16 instances, the largest of
             65,540 symbols, in 0.5 s, and then prints for 227 s. With
             `declare [[show_results = false]]` the command takes 0.4 s, and `(saturated 1000)` is the
             error of the limit at once (body pt1 of `D/code_review/stage3/decide2`). The time is
             Isabelle's: one phase of `Syntax.pretty_term`, `Adhoc_Overloading.uncheck`, is quadratic
             in the depth of a term, and this term is as deep as it is large; a term as large and 15
             deep prints in 1.5–1.8 s, and Isabelle prints the deep one as slowly where no template
             rule is involved. The libraries surveyed have no such rule (above, "Such rules in the
             libraries"). The README says both ways round.
           - Not taken: a large instance printed by its name and size alone (about ten lines, a number
             for "large", a new text). Every instance above the number would lose its printing for one
             constructed rule, and no command of Isabelle prints so. Not taken: a lower size bound
             (above). The guard that `check` has and `uncheck` lacks is a change of Isabelle, and the
             about 30 million characters that the command prints for the chain rule alone stay.
         - `[waits]` The tag has two states (`review_2/ruling.md` S2; command-2; run v1 of
           `D/review_2/defense_command-2` and the judge's copy `D/review_2/judge/emul_t.ML`, with the
           stand-in's second package in place of concept; nothing run with concept). A mixed attribute in
           front of the declarations left over puts the tag as "its list is running"; the last mixed
           attribute puts the final tag. The same holds for the facts noted without a name in front of the
           instance (the last point of this step). `is_instance` answers yes in both states: the theorem
           is an instance in both, and the state only says whether its list is still running
           (`standin_3_findings_fable.md` B 4).
           - A walk that is no completion and whose root is a fact in the first state is a walk of one
             layer whose root counts as behind a template step: concept's node is taken, and what it hands
             on is recorded as handed on and not opened.
           - So the declarations that the note carries count as what they are, the list of an instance,
             behind the first layer. An attribute of concept in a list (`concept_intro`,
             `extract_concepts`) is applied in the walk and again by the note, on the theory and at every
             level, where no walk runs; there concept's hand-over begins a walk with the entry as root,
             and without the first state the entry would get a first layer by the command that it does
             not get by the completion ("A template instance whose rule's list hands it to concept",
             points 3 and 5, below).
           - The state is on the theorem: no context data, and no change of `hand_on`. It needs concept to
             pass the theorem as it received it, which is asked of zone B for the name hint already
             (section 5).
           - A completion does not read the state; one can begin while a list runs, where the list holds
             `template` (3.2).
           - On the stand-in: the six orders of a law, the rule `dom` with the second package's attribute
             in its list and the command all give `T.zh.Base.dom` alone; a rule that feeds itself gives 1
             instance in both orders (without the first state 202 with the rule first and 1 with the
             command first); `declare` of the second package's attribute on the instance itself still
             gives the law; the fact handed over in a proof after the command still opens the entry;
             opening the locale again makes nothing.
         - The binding of an instance is that of section 7.
         - No name is bound that already holds these very theorems: such an instance is noted without a
           name, so that only its declarations act (j2). Binding a name a second time on a theory is
           "Duplicate fact declaration" (j1).
         - In a block with fixed variables or assumptions, where N is a fact of another statement on the
           theory (the theory takes the next name), or a name of the sequence already holds the exported
           theorem (the theory binds no name), N is also bound in the block's own context, without
           attributes (ruling R5; `standin_2_findings_fable.md` A 2; section 7, with
           `review_2/ruling.md` S11).
         - Where a declaration stands before a rule attribute in a list (`[simp, simplified]`),
           `Attrib.partial_evaluation` gives each theorem before a rule attribute as a fact of its own with
           the declarations before that attribute; the command notes these without a name, in their order,
           in front of the instance, each with the tag in its two states around its declarations as the
           instance has it (above; `review_2/ruling.md` S2), and applies their declarations in the walk's
           context in that order, as `lemmas`
           does. So the list gives by the command what it gives in a proof (`standin_findings_fable.md` B 7;
           `standin_2_findings_fable.md` C 13;
           run n3 L of `D/joined_standin`: `k.ra` reads `True` both ways, and `lemma "Q c" by simp` passes).
      - What a user gets (j1, j2): each rule attribute of a list runs once for an instance (2 runs for 2
        instances); the named theorem is the one handed on, also in a block with a simp rule of its own;
        `consumes` is 1 in the block and 2 after `end`, where it counts the block's premise; the tag is there
        in the block, after `end`, in the locale and at an interpretation, and so are the case names (tg1:
        `h0.ra` has the cases `yes no`); `[simp]` acts in all of them. The
        command written again makes what the lasting record of its context lacks and nothing else (d1 of
        `D/review_1/defense_implementability-1`: in a named locale, written again, it makes nothing; after
        a rule declared later it makes the 1 new instance, which Isabelle carries to the interpretation that
        exists).
      - Known with it: the theory's copy of a locale's instance (`L.h.R: L ?n ⟹ …`) has neither the tag nor
        `consumes`, since Isabelle drops all attributes there (`locale_target_notes`, read). An attribute
        that fails only on the exported form makes the command an error, as it does for `lemma` (inferred).
      - Cost (run d2 of `D/review_1/defense_implementability-1`: 400 instances with `[simp]` and the tag,
        least of 5, at a load of about 31, so that only the ratios count): 60 µs an instance noted in a proof
        context (the baseline); 382 µs through a local theory with one note for all, 412 µs in
        `context begin`; 754 µs with one note for each. The timings of the saturated form below were taken
        on the theory alone and are too low for the command by that ratio.
      - `[waits]` What a command costs by the size of the record (`impl_decide_2d_fable.md` F 1; runs dt1
        and dt3 of `D/impl_decide_2d/work`; on the package, `impl_fix_2d_opus.md`). The declaration writes
        what the walks of its facts saw, where they changed something (step 3). It finds that from the walk, once for a command: the nodes it
        has seen, the facts handed over and the instances made. In each context to which Isabelle applies
        it, it carries each theorem through the morphism once; a theorem with the tag and the same
        theorem without it are two there, so the instance of a chain rule goes through as an instance
        and as the argument handed on. One application of the morphism makes a proof context from the
        theory (`Local_Theory.standard_morphism`, `local_theory.ML` 201–206). Not taken (the package as
        `impl_stage2d_opus.md` has it): the declaration going through the whole record in each context
        to which Isabelle applies it, asking of every recorded argument first whether its theorem
        arrives unchanged. One command at one fact (CPU, ms a command, mean of 20 commands at a load of
        8–9; the baseline is a local theory with a declaration that does nothing, 0.06–0.1 ms; the first
        column is the package as `impl_stage2d_opus.md` has it, the second the copy `d7` of
        `D/impl_decide_2d/work`, the third the package):

        | Facts recorded before | Through the whole record, ms | What the walk wrote asked first, ms | Through what the walk has seen, ms |
        |---|---|---|---|
        | 100 | 59 | 4.0 | 0.4–0.7 |
        | 300 | 189–195 | 10–10.1 | 0.6 |
        | 1,000 | 478–748 | 41–42 | 0.4–0.6 |

        Whole runs (CPU, ms, single runs at a load of 8–10; the baseline is the package as
        `impl_stage2d_opus.md` has it):

        | Case | Baseline, ms | The package, ms |
        |---|---|---|
        | 1,000 commands of one fact each in one theory | 316,209 | 546 |
        | One command at 100 facts | 86 | 23 |
        | One command at 300 facts | 458 | 79 |
        | One command at 1,000 facts | 1,757 | 333 |
        | One command at 3,000 facts | 5,568 | 1,203 |
        | One command at 10,000 facts | 47,711 | 6,603 |
      - `[waits]` What a command written again costs (`review_points_fable.md` 1; `impl_points_opus.md`).
        The declaration writes nothing of a fact whose walk changed nothing (step 3, "What it writes"),
        so the command written again costs its walk, and the record of a locale grows by what a
        command changed. On the package (CPU ms, the least of 8 rounds with the median in brackets, at
        a load of 9 to 13, the two packages in turn in one console): the command again at 100 facts
        5.4 (6.6), at 1,000 facts 75.5 (109); a locale of 30 facts opened and the command at one
        recorded fact, after 10 times "a rule more that fits one fact, and the command again at all",
        5.2 (11.6), and 6.1 (8.2) with no command written again.
        - Not taken (`code_review/ruling.md` C24 as ruled): what the walk saw written of every fact.
          Each fact seen again then goes through the morphism in every context to which the
          declaration is applied: 0.1 to 0.3 ms for a fact, and for an argument below a saturated
          fact, at each command, and in a locale again at each opening in which the record is read.
          In the run above: 18.2 (35.9) and 254 (371) for the command again, 20.9 (54.8) for the
          locale. On the copies that `D/review_points` compared, a locale of 30 facts after 30
          commands written again takes 82 ms against 11, one of 300 facts after 10 commands 264
          against 62; the package that `D/code_review` read, which wrote what a walk settled, 8.7
          and 43.
        - Known: where one saturated fact has a very large tree and a rule is new somewhere in it, its
          whole walk is written again (inferred, not measured).
      - `[waits]` What the record of a locale costs where the locale is opened (`impl_decide_left_fable.md`
        B; runs lt1 and lt2 of `D/impl_decide_left/work`, on the package and on the copies `d9` and `d9l`).
        - The cause. Isabelle keeps a declaration of a locale among the locale's notes and applies it at
          every activation: where the locale is opened, in a locale that extends it, at an `interpret`
          (`Locale.add_declaration` and `activate_notes`, `locale.ML` 686–691 and 517–529, read; run lt2:
          300 commands in a locale and 20 openings give 6,000 applications of the command's declaration).
          A fact with attributes it notes at every activation too, a fact without attributes lazily
          (`make_notes`, `locale.ML` 465–469).
        - What one application has to do: each theorem of what the declaration writes through the
          morphism once, and the join (step 3). The morphism is the one that Isabelle keeps with every
          declaration of a local theory (`Local_Theory.standard_morphism`, `generic_target.ML` 453–456).
          One application to one theorem takes 24 µs, since it makes a proof context from the theory; a
          fact with one instance has two theorems.
        - `[waits]` The join is made when the record is read. In a proof context the declaration keeps
          what it would carry. It is carried through the morphism and joined into the record and the
          lasting record when the record of that context is next read: before a walk, by the command, by
          a completion that opens a block. It is joined once for all that is kept, and the contexts made
          from that context share the result. While anything is kept so, nothing writes the record of
          the context: every walk and the command read first. On a theory the declaration joins at once,
          since the theory's index is written there. So an opening in which nothing is handed over costs
          what the locale's own facts cost. It is Isabelle's way with the facts of a locale.
        - Opening a locale and leaving it with nothing done (CPU ms, mean of 20 openings, single runs at
          a load of 8–10; an empty locale takes 0.05 ms; the first three lines are the baseline, stock
          Isabelle with nothing of the package in the locale):

          | What the locale holds | n = 100 | n = 300 | n = 1,000 |
          |---|---|---|---|
          | n declarations that do nothing | 0.5 | 1.4–2.3 | 4.8–5.0 |
          | n lemmas without an attribute | 0.9 | 2.8–2.9 | 8.3–9.0 |
          | n lemmas with `[simp]`, each its own command | 3.5–4.1 | 10.5–10.6 | 27.5 |
          | n commands of one fact with one instance each, joined at every application | 16.3–17.5 | 37–87 | 163–175 |
          | the same, joined when read | 2.7–3.4 | 6.1–10.2 | 36–44 |
          | one command at n such facts, joined at every application | 13.3–13.7 | 39–43 | 160–188 |
          | the same, joined when read | 2.3–2.4 | 6.8–7.1 | 26–27 |

        - Known: the first hand-over or command in an opened locale pays for all that the locale's
          commands recorded: 171–179 ms at 1,000 facts, what every opening pays where the join is made at
          every application. So n commands of one fact each, each with its own opening of the locale
          (`template_instantiation (in L) …`), cost by n²: 75–88 s for 1,000, against 15 s for 1,000
          lemmas with `[simp]` written the same way, which Isabelle activates again in the same manner.
          Written in one `context L begin … end` they take 1.8 s, and one command at the 1,000 facts
          0.5–0.8 s.
        - Not taken: the join at every application (the package of 2026-12-27 07:23 UTC). Every
          `lemma (in L)` pays it: 171–187 ms for one lemma with `[simp]` in a locale with 1,000 recorded
          facts, against 25–34 ms.
        - Not taken (`code_review/ruling.md` C26): lazy values in the data of the records themselves,
          one for each application of a declaration, in place of one lazy value for all that is kept.
          The rule that the record is read first would go. But each forced cell is a future: one
          command more in a locale with 100 commands takes 39 ms against 35, in one with 1,000
          commands 399 ms against 270, and 100 commands each with its own opening 1,618 ms against
          1,312 (median CPU of 15 rounds, the variants in turn in one process).
        - Not taken: the record of a locale kept in the theory under the locale's name, as that of a
          block of a concept is, and read at the opening without a morphism. What a locale that extends
          it, a locale below a `sublocale` and an `interpret` have of it would then have to be found by
          the package; the declaration gives it by Isabelle's own means.
        - Not taken: a test in place of the morphism (a theorem without hypotheses and without the
          locale's variables taken as arriving unchanged). An `interpretation` with `rewrites` can change
          any theorem, and the export from a block with an assumption puts the assumption on every
          theorem (step 3).
  - `[owner]` The command has a second form, `template_instantiation (saturated) K`, which applies the
    forward rules recursively without the limit of the BFS, and not only the first layer. 2026-12-26
    09:33:24:「建议引入 `template_instantiation saturated` 来无限制地递归作用前向规则，而不只是第一层」.
    Its design is a Fable agent's. 2026-12-26 09:40:35:
    「引入 `template_instantiation (saturated)` 同意交给 a new Fable agent」. Taken: the design of
    `saturated_fable.md` (stand-in `saturated/emul_s.ML`, runs s1–s6 on the stock tree, no build), with his
    decisions on its six points. A point below without `[owner]` is the report's and `[waits]`.
    - What it is: the command hands `K` over by hand and applies the template rules at `K` and at everything the
      chain rules hand on, level by level, until nothing new is made. It is the walk of this section with four
      differences: `forward_app_limit` is not read for a template step, and no template step is left for it; a
      template step that may not begin against the limit of the form (the next point) makes the application an
      error; the fact is recorded as handed over saturated, with its N, and it enters the set of facts of every
      argument that the application opens or passes (4.1 step 10); outside a proof it goes beyond distance 0.
      The loop detection is asked as in a walk under the limit: a round is cut after one round and said (below,
      "A loop of template rules in a saturated application"). A step of concept in it is under the limit, as in
      every walk; a `left` that it says is the error at the command, and the warning at a completion, only where
      N is used up (below, "Concept's step inside a saturated application").
    - `[owner]` The limit of the form can be given by the user, written `(saturated N)`, and is 100,000 by
      default. 2026-12-26 10:32:26:「3. 建议 `template_instantiation (saturated 100000) K` 允许用户自己指定 the
      limit」; 10:35:06:「确认第 2、3 点按我的提议定下」; the default, 11:17:42:「此外建议默认上限为 100,000」. It
      takes the place of the report's constant of 10,000.
      As the report reads its number: against it stands the walk's count of the fact handed over, with the
      curve, so that a growing chain reaches it early; the fact handed over itself is always opened.
    - `[owner]` An application that does not end is an error at the command, and nothing of it is kept.
      2026-12-26 10:32:26:「1. 赞同报错」. `[waits]` A round that the loop detection sees is cut and makes no
      such application (the next point, under his leave of 2026-12-27 09:09:58). The error is of the
      application in which a template step may not begin against the limit, or in which N is used up inside a
      step of concept. So at the command a saturated application is an error, or it ends; where it ends it is
      whole but for what its warnings say: a round that is cut (the next point), an instance above the bound
      on one instance, a stop or a round of concept at its own limit (below, "Concept's step inside a
      saturated application"). Why no stop with a warning where N is used up: a stop would be a larger limit,
      and a theory's facts would again depend on a number.
    - `[waits]` A loop of template rules in a saturated application is cut after one round with the walk's
      warning of a loop, and the application goes on and ends, as at concept's rules (below, "Concept's step
      inside a saturated application"). Decided by B3 under his leave of 2026-12-27 09:09:58:「13. 交给你自决」
      (`impl_decide_sat_fable.md` D, its second way). What follows from it: `impl_decide_sat2_fable.md`, runs
      sat6 and sat1 S6, S7 of `D/impl_decide_sat/work/d8`.
      - The error of the point above stands for an application that uses N up without such a loop, and for one
        that uses N up beside a round that is cut; there the loop is not said, since nothing is kept (run sat6
        6a, 6c). The approved texts of the error and of the completion that is cut stand word for word (6a, 6b,
        6d, 6e).
      - Its cost is that of the loop detection under the limit, which he accepted (2026-12-25 13:20:43): a rule
        that goes round and would end by its list is cut too. `P x ⟹ P (ff x)` with `simplified` and `ff (ff (ff
        x)) = ff x` gives 3 instances of 6 (run sat2). A rule that the detection does not see runs to the bound
        on one instance or to N (run rs3 D).
      - The record. The rule withheld is kept with the argument at which the round is cut, in the template
        step's data (4.1 step 10). The command's declaration and a completion write it into the lasting record
        as they write the rules met, in a named locale and in a block too, and a merge joins it. Nothing else is
        kept: the round is not, since a loop is said once, in the walk that cuts it ("How it is asked and what
        is said", above); the walk's own part of the record has no mark of it.
      - Afterwards (run sat6; `up [template_chain]: G x ⟹ G (Suc x)`, a law, `g0: G 0`: 3 instances, `up`
        withheld at `G (Suc 0)`). The command written again, at the same N, at a larger and at a smaller one,
        makes nothing and says nothing. A law declared later is made at every argument of the round, and nothing
        is said. In a proof the fact handed over, by hand or automatically, makes nothing and says nothing; a
        law declared in the proof is made at the arguments of the round. The way to the next round is that of
        every walk, the argument of the cut handed over itself: `template_instantiation (saturated) g0.up`, or
        in a proof `note g0.up [apply_templates]`, gives 2 instances, and the round after it is cut and said.
      - A completion gives what the rules declared first and the command written after give (his sentence of
        2026-12-26 12:00:17, section 5): where the rule that goes round is declared after the command (2
        instances, the loop said at the declaration); where a round of two rules and the command stand in any of
        their 6 orders (the same instances, the same cut, the loop said once in each); at a merge of two
        theories that each have half of the round, in both import orders.
      - What a completion says. The round that a template step cuts at a saturated fact is said whatever the
        visibility, once, at the declaration or the merge whose completion cuts it (section 5, "What it says").
        Without the cut its rule would run until N there and give the warning of a completion that is cut; the
        loop says what that says, that a fact declared whole is not whole. So it is said at the beginning of a
        theory that merges two halves of a round, and where an `interpretation` declares the rule that goes
        round (run sat6 3d, 3f); a theory that imports the merge has nothing due and says nothing. A round that
        a step of concept cuts is said as in every walk, where the theory is visible. Not taken: the loop under
        the rule of the other warnings of a walk; an `interpretation` or a merge would then cut a saturated fact
        without a word (section 11).
      - Known, where two ways lead to one argument of the round. The chain of an argument is that of its first
        opening, and the rule withheld is kept with the argument; so the way that came first decides whether the
        round is cut there or one place later.
        - Two facts: with `b0: B 0` and `bg [template_chain]: B x ⟹ G (Suc x)`, `g0` first gives `G (Suc 0)`
          alone, and `b0` first gives `G (Suc (Suc 0))` too; inside one command likewise, by the order written
          (run sat6 2b). In a proof, `b0` handed over after the theory's command at `g0` gets a round less than
          without that command, and nothing is said (run sat6 5'').
        - Two rules that give one argument from one node: by the order of their declarations; the place of the
          command does not matter (run sat6 3e).
        - Beside his sentence of 2026-12-26 12:00:17, as the rules with `!` in a cycle are (section 5; section
          12 item 45): a rule that goes round and is declared after the command, where an argument of its round
          was first opened by a longer way than the rule's own. With `gb: G 0 ⟹ B 0`, `bg`, the command at `g0`
          and then `up`, the theory has a round more than with `up` declared before the command (run sat6 3g).
        - A rule with `!` that goes round: the default form and then the saturated one give a round more than
          the saturated one alone ("Where the loop detection is asked", above; run sat6 2c).
        - Nothing is built for these. A completion cannot take back what an earlier walk made, and it is the
          shape "which of two chains reaches a proposition first" that he accepted under the limit. The way to a
          round that is missing is the argument of the cut handed over itself.
      - A round through both packages: each step asks for its own rule, and the rule that the detection chooses
        is withheld by its own step, a template rule in the record above, a rule of concept in concept's own
        record. One round is made and said once, for the fact handed over, and the command written again makes
        nothing (run sat1 S6, S7).
    - `[owner]` At a rule declared later and at a merge of theories, the completion at an argument recorded
      as saturated goes on until the limit is passed and then gives a warning; it is no error. 2026-12-26
      10:32:26:「2. 此时建议警告。补足直到超过 the limit 而后警告」; 10:35:06:「确认第 2、3 点按我的提议定下」.
      It takes the place of the report's error there (its §3 and §8 item 2: the declaration refused, the
      theory not begun).
      A round that the loop detection sees is cut in a completion as at the command, with the warning of a
      loop (above, "A loop of template rules in a saturated application"). 2026-12-27 11:42:02:「16. 可以」.
      Command and completion must agree there for his sentence of 2026-12-26 12:00:17 (section 5), or the
      rule declared first and the rule declared later would differ by up to N instances. The warning of
      this point is of a completion that uses N up without such a loop.
    - `[owner]` A completion below a saturated fact is held against the count of that fact, not against the
      own width of the argument handed over again. So once a fact has passed its limit, a later rule reaches
      the fact itself (its first layer, always) and nothing below it, until the command raises the limit.
      2026-12-26 11:17:10:「赞同按 fact 的总计数算」.
    - `[waits]` After such a warning (`saturated_fable.md`, second part; runs s8, s8b–s8d, s9):
      - What the completion made is kept and the rule is declared. The fact stays recorded as saturated and
        is not whole; nothing is tried again by itself.
      - The command written again takes it up: with the same limit it is the error; with a larger one it
        goes on, and where the application ends the theory has what "rules first" gives (s8 D).
      - The limit is kept with the fact handed over saturated, not with an argument (`review_2/ruling.md`
        S4; walk-1: `rh` handed over with `(saturated 2)` and `kh` saturated without a number, both
        reaching one argument, each keep their own limit at a late law); of two numbers of one fact the
        larger holds, also at a merge. A merge that
        raises the limit over a parent's stop makes nothing; the command takes it up (s8d).
      - The warning is given once for each fact at each declaration or merge whose completion is cut
        there, also where an earlier completion was cut at the same limit: it is the completion's form of
        the command's error, given wherever a step may not begin at a saturated fact in a completion (the
        interface, `late`). So after a cut each later rule that fits an argument in the fact's reach gives
        the warning with its own name, until the command raises the limit. A rule that fits the fact
        itself gives it too, with its instance made, since its completion walks the fact and is refused
        the steps left before. A theory further down that merges theories which both have the stop has
        nothing due (section 5) and says nothing (s8 E; `standin_3_findings_fable.md` C 1; run c1 of
        `D/joined_standin_3/decide`: after `(saturated 2) rh`, two late rules, the other parent's rule
        and the merge each give it, a theory further down gives none, and in a proof
        `note rh [apply_templates (limit 1)]` says no stop).
      - `N` is any natural number (s7).
    - `[owner]` The bound on one instance (100,000) stays a warning in a saturated application. 2026-12-26
      10:32:26:「4. 赞同警告」. An instance above it is dropped with the approved warning, the rule is met, and
      the application goes on; "whole" has the same exception as "the first layer is always whole" has.
    - `[owner]` In a named locale and in a block with assumptions a saturated application is whole at the
      command and is not completed; the command written again brings later rules in. 2026-12-26 10:32:26:
      「5. 接受」.
      `[owner]` A block of a concept and an instance context are not among them: what the command hands
      over there is completed. 2026-12-26 16:25:53:「2. 补全」 (below, "a block of a concept").
    - `[owner]` The texts, approved as drafted; the number is the limit in force. 2026-12-26 10:35:06:
      「赞同 命令处的报错 / 赞同 之后声明规则时的警告 / 赞同 theory 开头合并时的警告」.
      The error at the command:

          Failed to saturate the template application to the following fact
            "ring_hom R S f"
          because it exceeds the limit 30000; nothing is instantiated. Use (saturated N) to raise the limit

      The warning at a rule's declaration:

          Failed to complete the saturated template application to the following fact
            "ring_hom R S f"
          with template rule "grow", because it exceeds the limit 30000

      The warning at the beginning of a theory:

          Failed to complete the saturated template application to the following fact
            "ring_hom R S f"
          when merging the imported theories, because it exceeds the limit 30000

      `[owner]` Both warnings go on after the number, in the same sentence, with one clause more.
      2026-12-26 11:17:10:「赞同这半句文案」.

          ; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit

      `[owner]` The warning where the declaration of a template dest rule cuts a completion (section 5): the
      same sentence with `template dest rule` and the dest rule's name. Approved word for word with the
      clause in it, 2026-12-26 11:58:28:「赞同这条文案」; its last line goes on with the clause above, as the
      other two do.

          Failed to complete the saturated template application to the following fact
            "ring_hom R S f"
          with template dest rule "IntD1", because it exceeds the limit 30000

      `[owner]` A rule without a name: where a rule has a name the texts above stand; where it has none, its
      proposition stands on a line of its own, in quotes, as the fact does. Approved word for word,
      2026-12-26 12:03:38:「赞同这两条文案」 (the other of the two texts is that of the bound on one instance,
      above in this section).

          Failed to complete the saturated template application to the following fact
            "ring_hom R S f"
          with the template rule
            "G ?x ⟹ G (Suc ?x)"
          because it exceeds the limit 30000; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit

      `[waits]` So the warning names the declaration that caused the completion (`open_ends_fable.md` §2,
      nothing run): a template rule or a chain rule, or a template dest rule. At the beginning of a theory
      the text names no rule, whichever kind of rule a parent lacks.
    - Against the default form: what a chain rule without `!` hands on is recorded there as handed on and
      not opened; the saturated form opens it, to the end. On the fixture of `theory_first_layer` t1 (run s1)
      the default form gives 3 instances in each of the four orders of declaration, at the limits 3 and 100,
      and the saturated form 5 in each order at both limits. The default form and then the saturated one at
      the same fact give the same 5 as the saturated one alone; either written again makes nothing (s1 F).
    - `template_chain!` changes nothing in what a saturated application makes (s1); it still decides the
      level and so the order inside the walk. `!` is a property of the rule and holds in every application,
      the automatic ones in proofs too; `(saturated)` is a property of one application.
    - Unchanged in it (inferred from this plan): the form by hand at every node (R3 tested nowhere), dest
      rules and the dest limit, R1, R2, R5, the hooks, names and lists, "not made a second time", the tag.
      The count and the widths are recorded as in every walk.
    - In a proof afterwards, the saturated fact handed over automatically makes nothing (s1 P). That a fact
      was handed over saturated is read only by saturated applications and by the completion at theory
      level; a walk in a proof reads the widths as always (inferred).
      `[waits]` What follows for a rule declared later in a proof or a block (ruling R8; it follows from his
      points of 2026-12-25 15:06:23, 2026-12-26 07:44:42 and 10:42:17): there the count of a saturated fact,
      as of a header's fact, is held against the limit of that proof. So the rule acts at the fact itself and
      through `template_chain!`, but not below a chain rule without `!` once the fact's count has passed that
      limit, and the stop warning says so. The ways to the instance: `apply_templates (limit N)` in the proof;
      `template_instantiation (saturated) h` written after the rule; the option `forward_app_limit` set in
      the block; or the rule declared before the fact is handed over.
    - `[waits]` After the default form at the same fact, and after a walk in a proof or in the header of the
      block, the saturated command does what it does when it is written first: the default form withholds no
      rule, and a walk under the limit writes no lasting record (4.1 step 10; `impl_decide_2b_fable.md` A 3).
      The one case that differs is a rule with `!` that goes round, whose second round the default form has
      made ("Where the loop detection is asked", above).
    - What ends (run s2, at the report's 10,000): a chain that comes back (`R x y ⟹ R y x`) ends by itself
      with 2 instances; a chain that doubles its argument ends at the bound on one instance (15 made, 1
      above the bound, 80 ms); a chain that grows one symbol a level, with a law, passes the limit after
      1,538 instances at level 769, and afterwards the theory has 0 instances and 0 arguments recorded as
      saturated; two growing chain rules at one predicate pass it at 10,000 instances, level 12, in 1.8 s.
      These runs are of a stand-in without the loop detection. A chain that grows is cut after one round
      where the detection sees it (above, "A loop of template rules in a saturated application"), and
      passes the limit only where it does not.
    - Real sizes: the largest locale activation in `Complex_Main` has 2,606 named theorems
      (`locale_semantics_fable.md`, k3); a stand-in fact with 2,885 instances saturates in 0.17–0.21 s (s3).
    - The record (4.1 step 10, "The set of facts"; `review_2/ruling.md` S4; walk-1): with each fact handed
      over, whether it was handed over saturated, and its N; with each argument its set of facts, written
      for every argument that a walk at theory level opened, passed or reached, since the completion finds
      what is due from the arguments (`completion_fable.md` §2.2 B). An argument is saturated where one of
      its facts is; at a merge the sets are joined, so an argument is saturated if either parent has it so.
    - The completion at theory level (section 5). At a rule declared later, what the new instance hands on
      at an argument recorded as saturated is opened in turn (the orders with a rule declared late give 5;
      with "saturated" not read by the completion a chain rule declared late gives 3; s1, s1 K). At a merge:
      the completion from the rules that a parent lacks goes on at saturated arguments (s1 M1); and a fact
      handed over saturated is due again where an argument of its set of facts has handed on an argument
      whose set lacks the fact, so that what another parent recorded there as handed on and not opened is
      opened (with it 4 instances in both import orders, as one theory has; without it 3; s1 M2). What a
      node of another package handed on counts as handed on by the argument that handed that node on
      (`standin_3_findings_fable.md` B 6; run b6 N of `D/joined_standin_3/decide`: a rule whose list has
      the second package's attribute; with it the law is there in both import orders, as one theory has
      it, without it in neither). It is found, as all that is due at a merge, from the rules that a parent
      lacks (section 5): at an argument that such a rule fits and has met, from what the rule's instance
      there handed on. So a theory further down, whose parents have every rule, has nothing due. What is
      due at a saturated
      argument is made by handing over again each fact of its set of facts, once, in its own form and under
      its own N (section 5; ruling R25; `review_2/ruling.md` S4): with one fact of the default form and one
      saturated fact that meet at an argument, both import orders and a late rule give what the rules
      declared first give (C1, C2 of `D/review_2/defense_walk-1`). Where no completion passes
      the limit, a theory's instances at a saturated fact are the same in every order of declarations and
      of imports and at every value of `forward_app_limit` (s1: four orders, two limits, two import orders;
      in general inferred); what a step of concept makes there, and what lies below it, are as under the
      limit and depend on that option; and where a round is cut and two ways lead to an argument of it, the
      order decides (above, "A loop of template rules in a saturated application";
      `impl_decide_sat2_fable.md`).
    - In each place (run s4, on stand-in commands that note through `Local_Theory.notes`; the command notes
      through `Specification.theorems`, above, with the same results in the runs j1 and j2):
      - a theory: facts of the theory, completed later;
      - `context begin … end`: in the block and in the theory, completed later as the theory's fact;
      - an unnamed block with fixed variables or assumptions, at a fact of the block: in the block, and the
        theory gets the exported form (`P ?n ⟹ Q ?n`); not completed;
      - a named locale: facts of the locale (`L.hh.r1: L ?n ⟹ Q ?n`); not completed. An `interpretation`, a
        `sublocale` and a second interpretation get the instances as they get lemmas, without the command's
        function or `RS` being called; a rule declared later does not reach them; the command written again
        for the locale makes the one new instance, and Isabelle carries it to the existing interpretation,
        to the sublocale and to later interpretations. So the locale is the one source there, and an
        interpreted instance is not recorded as saturated in the theory (the record's declaration keeps
        nothing on a theory, "How the command runs in a local theory" step 3). `[waits]` The instances are
        bound as section 7 has it, as lemmas of the locale are. "The one source" holds where nobody hands
        the interpreted fact `i.h` over on the theory; where somebody does, the instance is made there
        again.
        - For a rule of the theory its name is the one that the interpreted instance has, so that nothing
          is bound where that name holds these very theorems (runs n1 Bi, Bs of
          `D/joined_standin_2/decide`: made again, no name bound, also where the rule's list changes the
          theorem).
        - For a rule declared in the locale itself, the command at `i.h` on the theory binds a second full
          name (`i.h.base.lw` beside `i.h.i.lw`), and the short form `i.h.lw` reads the one bound last
          (`review_2/ruling.md` S9; names-1; run d1 D of `D/review_2/defense_names-1`).
        - The theory's fact is completed and the locale's is not: a rule declared later binds `i.h.R` on
          the theory, and the command written again in the locale then fails with "Duplicate fact
          declaration" (`review_2/ruling.md` S12; names-5; section 7).
        - The way in all three: `lemmas ih = i.h` stated first, and the command at `ih`;
      - `[waits]` a block of a concept (`context C begin`, `(in C)`): the command is the same command
        (`review_decide_applying_fable.md` R15; runs n1 and p1 of `D/review_1/decide_applying` on the stock
        tree; `concept_package.ML` read; nothing run on concept's tree), and what it hands over is completed
        (point 4). What differs is concept's own way with facts (design A 7.3, 7.5):
        1. A fact of the block by its name is its stored global form, with the block's premise in front
           (`mon ?S ⟹ hom ?S ?S id`). It is an argument with a premise, and R1 refuses it with the error of
           the form by hand, in the block exactly as `template_instantiation monoid.idh` on the theory.
        2. The local form is handed over as everywhere in such a block:
           `template_instantiation idh[of_concept _]`. The argument has no premise, and the block's premise
           is its one hypothesis.
        3. The note through `Specification.theorems` is the plain note on stock. In concept's tree it sets
           the mark for facts that exist already (`Local_Theory.redeclare_result`), under which concept's
           `notes` stores an instance whose one hypothesis is the block's premise with that premise in
           front, once, `consumes` raised by one (`monoid.idh.R: mon ?S ⟹ …`), and stores an instance
           without a hypothesis (of a fact of the theory handed over inside the block) as it is, without
           the block's premise. A plain `Local_Theory.notes` would put the block's premise on such an
           instance. The name is bound in the theory alone, and the declarations left over are applied to
           the stored form at the theory and at every level of the block. In the block the name reads the
           stored form, as every fact of the block does.
        4. `[owner]` What the command hands over in a block of a concept or in an instance context is
           completed, as on a theory: it meets the rules declared later. 2026-12-26 16:25:53:「2. 补全」
           (2: this).
           `[waits]` How (`concept_block_completion_fable.md`; runs q1–q4 of
           `D/review_1/decide_concept_block` on stock stand-ins, the block emulated by
           `context fixes S assumes ax: "mon S" begin`; nothing ran on concept's tree): the theory keeps
           the block's part of the record, and the completion makes the instances in the block.
           - Kept in the theory. The entries that the command's walk wrote are kept in the theory's
             record under the name of the block, as the block has them: the block's variables fixed, the
             block's assumption a hypothesis. This holds for every entry whose argument arrives unchanged
             at the block's own level, by the test of "How the command runs in a local theory", step 3
             (the theorem, not the term; `standin_2_findings_fable.md` B 6). So what the command hands
             over in an unnamed context with an assumption inside the block is recorded in that context
             only and is gone at its `end`, the block's own facts and facts of the theory included, since
             the export puts the assumption on every theorem. In an unnamed context that only fixes
             variables, an argument without those variables arrives unchanged and is kept (run b1 U of
             `D/joined_standin_2`). The command for a fact of the block is written at the block's own
             level.
             Nothing is written or done at an opening. A locale's declaration keeps theorems with the
             locale's hypothesis in the same way and uses them at a later opening (p1 D2, D3).
           - Read (`standin_2_findings_fable.md` A 1, D 1). The block's part is context data, as the
             record is (4.1 step 10). A context made from the theory has it as the theory had it then, so
             a context of the block has the part as it was when the block was opened, and a walk in such
             a context reads it with the context's own record. Nothing is read from the theory behind an
             open block, and nothing is done at an opening: Isabelle copies a theory's data into every
             context made from it (`context.ML` 585–605, 849, read).
             - `[waits]` The part belongs to the lasting record of a context of the block (4.1 step 10;
               `review_2/ruling.md` S1; command-1). The command, and the completion that opens the block
               ("Completed", below), read the lasting record: the part and what the declarations of
               commands wrote. Concept's hand-over of the axiom at an opening, like a walk of the
               attribute or of a hook, writes the context's record only, so what it met there is never
               written under the block's name. A walk in a proof of the block reads the context's record.
               Known: after the command at the block's axiom, later openings do not make `ax.R` again,
               since the stored `C.ax.R` serves (step 3 of the command, above; emulated).
             - The command written again at a later opening or with `(in C)` passes what is recorded and
               makes only what is new; its names continue the fact's sequence. In the opening in which it
               was written its entries are in the two records of the block's own contexts, where its
               declaration put them (concept's target applies a declaration to the theory and to every
               level of the block and does not replay it at a later opening, `concept_package.ML`
               2265–2285, read). A hand-over of the fact in a proof of the block finds the fact and its
               first layer made. A walk outside the block does not read the part. By its plain name the
               fact is still its stored form, and R1 refuses it, in the block and on the theory (point
               1).
             - A block that is open while a completion runs has its part as it has its record and its
               simpset: without what the completion made (ruling R2, section 5). The ways of section 5
               hold there as on a theory. The fact handed over in a proof of the block makes the instance
               in the proof. The command written again makes it in the block: it is noted without a
               name, its list acts in the block and after `end`, and the command written once more makes
               nothing (runs b1 O, D and q2 PO of `D/joined_standin_2/decide`). Read from the theory as
               it is now, the part says "met" for what the block's simpset lacks, and both ways make
               nothing until `end` (b1 O of `D/joined_standin_2`).
             - For the names the command reads, beside the lasting record of its context, the names that
               the theory's part for the block has under the fact as it is now. The names of a block are
               bound in the theory alone (point 3), and what the theory's N holds is the stored form,
               which concept's `notes` makes and the package does not. So in a block of a concept "N
               holds these very theorems" is told by the name given under the fact, with the instances'
               propositions as the block has them (b1 O under the controls `NOHOLDS`, `NAMESNOW` of
               `D/joined_standin_2/decide`). Not run on concept's tree.
           - Completed. The entries kept under a block's name are due exactly as the theory's own: at the
             declaration of a rule in the application on a theory, at a change of the table of dest
             rules, at the beginning of a theory that merges theories (section 5). For the entries of one
             block that are due, the completion opens the block on the theory once, as `(in C)` opens it,
             hands the facts over again there, each in the form in which it was handed over, by steps 2 to 4 of the
             command, and closes the block (`Local_Theory.exit_global`, as a command with `(in C)` ends).
             Whether a block has something due is asked of the theory, with the theory's table of dest
             rules, before the block is opened. With concept the two tables are the same: a dest rule
             declared in a block is applied in its stored form to the theory and to every level (3.3;
             `impl_decide_2a_fable.md` B, GAP 3 of the stage of the dest rules; run b B3 of
             `D/impl_decide_2a/work`: in the emulation, where a block can have a dest rule of its own by
             `notes` in its header, a later rule that fits only the part makes nothing and opens nothing).
             The theory is taken under `Sign.local_path` for this and its
             naming restored afterwards, as section 7 has it for a binding on a theory: a rule declared
             inside a block hands the theory over under that block's naming (run q4: a block opened on
             it binds `T1.M.idh.law1`, with the declaring block's segment `M`; under `Sign.local_path`
             with `Sign.restore_naming` after it, `T2.idh.law1`).
             Where the theory's own entries and entries under blocks' names are due together, the
             theory's own are completed first, then the blocks in the order of their names
             (`standin_2_findings_fable.md` C 15). A context of a block has the theory's record too, so
             with the theory's first a fact handed over on the theory and in a block gets what the rule
             declared first gives (`T1.pe.Lib.law2` alone). With the completion in the block reading the
             lasting record (`review_2/ruling.md` S1) the blocks first give the same (b1 P' on the
             judge's joined copy); reading the context's record they would also give `T1.C.pe.Lib.law2`
             (b1 P' of `D/joined_standin_2`). Between blocks the order shows in no name.
           - What it gives: what the rule declared first and the command written after give. The same
             theorem (`monoid.idh.R: mon ?S ⟹ …`, the block's premise in front once, `consumes` counted
             with it), stored by concept's `notes` under the mark, the list evaluated in the block. The
             depth is that of his decision of 2026-12-26 12:00:17 (section 5: the default form its first
             layer and `template_chain!`; the saturated form to the end, with its limit and warning). The
             instance is a fact of the theory in which the completion runs, bound as the command written
             in that block in that theory binds it. In a block that is open meanwhile it reads by name
             at once, and its declarations act after `end` (ruling R2, section 5).
           - A fact of the theory handed over in the block (no hypothesis) is kept under the block like
             any fact handed over there and is completed there. Its instances are stored without the
             block's premise (concept's mark) under the block's names. The theory's own record does not
             know it; handed over on the theory as well, it has the theory's instances too, under other
             names, as with a named locale.
           - An instance context: the same, under the instance's name, whether or not it has an assumption
             or fixed variables (run b1 I of `D/joined_standin_2`, emulated; with the record's exception
             of "How the command runs in a local theory", step 3).
           - Not completed: an unnamed block with fixed variables or assumptions, also one inside a block
             of a concept, since it cannot be opened again; a named locale (his 「5. 接受」 of 2026-12-26
             10:32:26, above).
           - What a completion says: as section 5 has it. A fact is printed as the block has it
             (`"hom 𝒮 𝒮 id"`), and the approved warnings of a saturated completion that is cut do not name
             the block. No new text.
           - `[owner]` How the package learns which block a context lies in, and how it opens a block by
             name: not by a hook or a registry of the package, but by the dynamic dispatcher's standard
             way. 2026-12-26 16:25:53:「但我建议你走 dynamic dispatchers 的标准做法，别做 hooks」.
             `[waits]` In detail (`dispatcher_shapes_fable.md` §7; the names as section 12 item 43 has
             them): the two functions are the fields
             `block_of: Proof.context -> (string * string) option` and
             `open_block: string * string -> theory -> local_theory` of the record
             `Concept.template_rules` (section 8). `block_of` gives the kind and the name of the block
             that a context lies in, both concept's own, the same at every opening and in every theory;
             none outside. The package only compares the pair and keeps the block's entries under it.
             `open_block` opens that block on a theory as `context C begin` gives it, from the internal
             name by `Named_Target.init_other`, as the command `concept` opens its block
             (`concept_package.ML` 2555): no name is resolved and nothing is reported. Where the record
             is absent there are no such blocks, and the package knows stock locales only. What concept
             has (read): `Concept_Package.place_of`, `concept_block`, `target`; `instance_block`
             (`concept_instance.ML` 1961), which is not in its signature.
             - Why a pair: a written target name is tried as a concept first and then as an instance
               (`Named_Target.Other_Target` at the priorities 0 and 1), so that the two kinds may share
               a name (not excluded); with a single string concept would have to encode the kind.
             - Not `Named_Target.init_cmd`: it resolves the name through concept's hook `Other_Target`
               and reports positions.
             - The block's own level is the target of the local theory (`Local_Theory.target_of`;
               `standin_2_findings_fable.md` C 17): a block of a concept and an instance context are
               named targets of concept (`Isar/named_target.ML` of concept's tree, `Other`, read), and
               `place_of` reads context data that the target sets (`concept_package.ML` 2362–2372,
               read). From it come the entries that are unchanged at the block's own level and the test
               for a block with fixed variables or assumptions inside the block (section 7). No level
               is searched for and no third function is asked of concept.
           - The runs. q1: with the command first and four rules after it, each declaration opens the
             block once ("openings of the block made by the completion: 4"), and all eight names (a fact
             of the block and a fact of the theory handed over in it) are as with the rules first; at a
             later opening `template_instantiation idh[OF ax]` gives "rules met before 4, due 0,
             instances made 0", and a rule declared in that opening completes from inside the storing of
             the lemma. q3, a merge (TA hands over, TB declares, TC imports both, one function in
             `Theory.at_begin`): one opening at the beginning of TC, `TC.idh.law1`; the same in the other
             import order; a theory that imports both merging theories opens nothing and has both facts
             with one proposition, as for a theory's own facts (section 5).
           - Cost. At an opening: nothing. At a rule that fits no recorded fact of a block: nothing
             beyond the index look-up of section 5. At a rule that may fit facts handed over in m blocks:
             m openings, and each new instance at what the command in a block costs. At the beginning of
             a merging theory: one opening per block with something due, once. The times (zone B's M1,
             as reported; run q2 on the stock stand-in, CPU, least of 7 rounds, two runs, load 13–16, so
             that only the order of magnitude counts):

             | What | Time |
             |---|---|
             | Opening of a block of a concept today, median of 561 (M1) | 0.29 ms (0.146 ms with concept's function off the hook) |
             | Opening of an instance context, median of 497 (M1) | 0.34 ms (0.195 ms) |
             | Four instance contexts of the tests, cause not traced by zone B (M1) | 0.17–0.33 s each |
             | Stock: the stand-in block opened and closed from ML, nothing done (q2) | 0.26 / 0.38 ms |
             | Stock: the same with one instance with `[simp]` noted in it (q2) | 0.61 / 0.85 ms |
             | Stock: the same with 10 instances in one note (q2, one run) | 4.5 ms |
             | Stock: a locale of the same content opened and closed (q2) | 0.13 / 0.14 ms |
             | Baseline: one instance with `[simp]` noted on the theory, no opening (q2) | 0.03 / 0.04 ms |
             | Baseline: 10 instances noted on the theory (q2) | 0.29 / 0.52 ms |

             So an instance completed in a block costs about 0.3 ms for the opening, once per block and
             declaration, and about 0.35–0.47 ms for the instance (inferred from the rows), against 83–275
             µs for an instance due on a theory (section 5). A theory that declares 30 rules, each fitting
             facts in 15 blocks, pays 450 openings, about 0.13 s plus the instances (inferred). Where
             template rules act at a block's axiom at every opening, each opening also costs the 100–280
             µs per instance at the axiom (section 5), as every `lemma (in C)` then does; not measured.
        5. The block's axiom needs no command: concept hands it over at each opening (section 5).
        6. The name is read from the fact as written before its brackets (section 7):
           `idh[of_concept _]` gives `idh.R` in the block and `monoid.idh.R` after it.
        His sentence of 2026-12-26 08:25:53 (below) holds with it for rules declared later too. The name of
        point 6 is his decision of 2026-12-26 15:30:49 (section 7). What is zone A's and zone C's of it,
        and what is not run, is in section 13.
    - How it is written: `template_instantiation (saturated) K₁ … Kₙ`; the option holds for every fact of
      the command; a target comes first, `template_instantiation (in L) (saturated) K`. It is parsed as
      `function (sequential)` is (`function_common.ML` 357–363), with no new keyword (run s6): `(saturated) k
      saturated` reads the option and two facts, one of them named `saturated`; the word without parentheses
      reads as a fact of that name; `(saturated) (in L)` and `()` are Isabelle's own syntax errors. With
      the number (run s7): `(in L) (saturated 100000) h k` reads the limit and two facts; a number written
      after the parenthesis is a fact name. The attribute `apply_templates` has no such form: it is the
      temporary use, under a limit.
    - Cost (run s3 on the stand-in, load 4–9 on 14 cores, orders of magnitude): a fixture of 8 instances in
      the default form 0.33–0.55 ms; its 97 instances saturated 5.0–8.5 ms (51–87 µs an instance), the same
      work as the walk under the limit 100; 2,885 instances at 111 arguments 167–207 ms; saturated a second
      time 0.00–0.01 ms; a law declared later that fits one saturated argument 0.52–1.22 ms, against
      0.36–0.92 ms where nothing is recorded; a theory beginning on two parents with 120 or 2,120 saturated
      arguments 76–87 ms, with the completion at its beginning and without. Up to the report's 10,000: a growing chain
      3.0–7.5 s, and 0.33–0.38 s with widths kept for the fact handed over only (widths added to every
      argument on the way are quadratic in the depth; runs s2, s5); with the widths written when the walk
      ends, as taken above, it costs what the fact only costs (0.73–0.78 s against 0.86–0.88 s in run e4 of
      `D/open_ends`); two growing rules 1.8 s. About 1.6 KiB an instance in a theory.
    - `[waits]` What a completion that is cut costs (ruling R10; figures reported by
      `D/review_1/defense_walk-limits-5`, on the stand-in): the cost is per saturated fact. A chain rule that
      does not end, declared after m saturated facts that it fits or first met with them at a merge, runs to
      the limit of each of them, so it takes m times the time of one fact. At the default 100,000, with a
      growing chain and three laws: 7,025 instances and about 27 s for one fact, 136 s for five. The number
      given at the command, `(saturated N)`, bounds these later completions too: a smaller N makes them cheap.
      With the record's theorems stored through `Thm.trim_context` one such fact keeps 19 MiB, not 428 MiB
      (4.1 step 10). With the cut of a loop (above, "A loop of template rules in a saturated application")
      this is the cost of a rule that does not end and that the loop detection does not see; a rule that it
      sees is cut after one round at each fact, also where its list would end the round (run sat2 B to D of
      `D/impl_decide_sat/work/d8`).
    - `[owner]` Concept's step inside a saturated application, by his words of 2026-12-27 in concept B2's
      session (zone B's design 38.1): it is as it is in every walk, with nothing special for the form.
      - At each fact that the walk hands to concept, concept may add to the count at most the smaller of
        what is left of N and the limit that a walk without `(saturated)` would read there.
        06:25:45:「concept 这部分用 min(剩余 N, concept 前向激活时原本的上限) 会好吗？」; 06:28:06:「用 min 这个做法」.
      - A loop of concept's rules is cut after one round, with concept's warning.
        06:24:47:「为何不一圈后切断呢？」; 06:26:44:「建议改成 一圈后切断并给 warning」.
      - Where concept stops at that limit: concept's usual warning, its stopped work kept, and the command
        goes on and ends; it is not the command's error. Where N itself is used up it is the command's
        error (2026-12-26 10:32:26). 06:28:21:「子：照平常」 (of the two ways that concept B2 put to him for
        a stop of concept at that limit, the ordinary one; the other was the command's error).
    - `[waits]` How the walk gives it (`impl_decide_sat_fable.md`, `impl_decide_sat2_fable.md`,
      `impl_decide_sat3_fable.md` 3; runs sat1, sat3 to sat5 and sat7
      of `D/impl_decide_sat/work/d8`, a copy of the package with the changes marked `DECIDE8`; the
      second package is a stand-in whose step is one traversal that keeps what its limit stops; nothing ran with
      concept). No entry of the interface is new, and the step does what it does in every walk: it reads `count`
      and `limit`, counts by `add`, says `left` in its two cases and asks `loop_at`. It does not know that the
      application is saturated.
      - The count and the limit. In a saturated application the step of a node of another package has a count
        and a limit of its own: those that its fact would have were it handed over itself without `(saturated)`,
        cut where N is used up first. `count` begins at the width of the node's fact. `limit` is the limit that
        the walk of the fact handed over would read without `(saturated)` (the N recorded with that fact by
        `(limit N)`, else the option's), or, where less is left of N, the step's count as it begins plus what is
        left of N. What is left of N is N less the count of the fact handed over saturated, read when the step
        begins. What the step adds goes to its own count, to the count of the fact handed over saturated, and to
        the widths as in every walk; `curve` is against the node's fact.
      - So at a fact that the walk hands to concept for the first time concept may add the smaller of what is
        left of N and that limit, whatever the count of the fact handed over. Called again at that fact, in a
        completion on a theory or where the fact is handed to concept itself, the step goes on from the width of the fact,
        as an argument handed over again does (his 2026-12-25 12:42:55): at the same limit it has nothing
        left, under a higher one it goes on. The walk of a command does not call it again, nor does the
        completion in a block of a concept (below, "With the command's note"). With a new allowance at
        each call each late rule would take concept's rules
        further, and a theory would depend on the order of its declarations (run sat1, mode `alpha`).
      - `left`. Where what was left of N was the smaller when the step began, a `left` of the step is N used up:
        the error at the command, and at a completion the warning of a completion that is cut, with the approved
        texts, which name the fact handed over. Elsewhere it is the stop of a step under the limit: the
        application goes on and ends, and the fact is recorded as handed over saturated. The stop is said and
        recorded for the fact handed over as the stop of every walk is (above, "The walk through the record"),
        with the limit that the step had, as in the default form (above, "This default form in detail"); it is
        said once for that limit. Where a second instance hands the same fact to that package, the walk that
        the note begins for it says the stop of that fact too (below, "With the command's note").
      - A step begun is completed, so the count of the fact handed over can pass N inside a step of concept that
        says no `left`; the next template step that may not begin is then the error.
      - `loop_at` answers a step of another package as in a walk under the limit, in every form: a round of
        concept's rules is cut after one round and said for the fact handed over with the walk's warning of a
        loop. The warnings of his words above are the walk's there: inside a walk concept's stop and its loops
        go through `left` and `loop_at` ("The step of another package", above).
      - What a user gets (run sat1, `forward_app_limit` 20; `tg: H x ⟹ gr x` declared `[template [extract8]]`,
        30 laws at `H`): where the second package's rules end, its step begins at its count 0 with the limit 20
        while the count of `H a` is 31, and nothing is said; where they do not end, 51 instances, the stop said
        once, no error; the command written again makes nothing and says nothing; a law declared later is made
        at the fact and at the 20 entries, and the step puts nothing new; with the option at 100 the command
        written again makes nothing, and the instance handed to the second package itself goes on from its
        width to 100; where they go round, one round and the loop said once; `(saturated 35)` leaves the step
        4 and is the error, nothing kept; a completion that N cuts inside the step gives the approved
        warning; the command written again with a larger N opens what the step handed on and does not call
        the step.
      - With the command's note. On a theory an attribute of concept in a list is applied in the walk, whose
        context is not kept, and again by the note ("How the command runs in a local theory", step 4); the
        application by the note is the one whose results stay. The walk that the note begins for it is the
        same application of the list a second time, and no second hand-over of the fact, where the walk of
        the command has run the step of that node, the context did not have the node before the command's
        declaration, and the note has not applied a list there yet (`impl_decide_sat5_fable.md` 1;
        `rereview_decide_fable.md` 3). The command's declaration tells the nodes of other packages whose
        step its walk ran: those of them whose fact arrives unchanged and which the record of the context
        does not have yet. The walk that the note begins at one of them (its root in the tag's first
        state, the walk no completion) takes the node off them. So it counts
        from 0, not from the width that the command's walk left at the instance; its root has the chain that the
        instance has in the record, and does not begin a chain; and it says nothing, since its stop and its
        loops are those that the command's walk has said. And the command's declaration writes the width of the
        fact of a kept node of another package, so that the count of its step begins there where the step is
        next called at that fact (a completion; the instance handed to concept itself).
        This walk of the note writes no widths and no stop: what it counts, the walk of the command counted,
        and the declaration has written it. A note follows only an instance that the command makes; so the walk of a
        command passes a node of another package that the record has, as it passes an argument at which nothing
        is due: the step is not run, and the walk goes on from what the node handed on. What that step added in
        the walk would not stay.
        The completion in a block of a concept is such a walk too (`impl_decide_sat5_fable.md` 3; body bk1
        of the package): it runs by steps 2 to 4 of the command ("Completed", above), in a context that is
        not kept, and it passes a node of another package that the block's record has. At a node that is
        new in it, as at the instance of a rule declared later whose list hands it to concept, the step
        runs in the walk and again by the note, as at the command. The completion on a theory runs in the
        theory itself: there the step is called at a node that the record has, and what it adds stays.
        - Cost, known: after a stop of concept's step in a block, a limit raised and a rule declared later do
          not take concept further in that block, where on a theory they do. What does it there is what does it
          after the command written again ("Known", below): the instance handed to concept itself in the
          block, or the option set before the command.
        - Not taken: the completion in the block calling the step at a node of the block's record. With the
          command in the block stopped by the second package's step at the limit 20, the limit then at 50
          on the theory and a rule declared that is due at the block's fact, the step began at 20 of 50
          and put 30 entries in the context that is not kept; that package's table stayed at 20, and the
          block's record took the width 50 and the stop at 50, so that nothing was left for a later
          hand-over. In the saturated form 9 instances were made and kept at entries that the table has
          not got. With the node passed: the instance of the rule alone, nothing said, the record as it
          was (bk1). On a theory the same completion leaves 50 entries in the table, all kept.
        Where the record does not have the instance, as where a stored list is applied at an
        instance that an interpretation has changed, the walk is that of any hand-over.
        So is the walk that the note begins at a node whose step the walk of the command did not run, at
        one that the context had before the command's declaration, and at one at which the note has
        applied a list before (the bodies on1, on2 and okn of the package):
        - Two instances of one command with one fact, whose lists hand it to one node (`tg: H x ⟹ gr x` and
          `tk: K x ⟹ gr x`, both with concept's attribute in the list; `template_instantiation h0 k0`). The
          walk runs the step once, at the fact handed over from which it first reaches the node, the first
          in the order of the command, and its stop is said and recorded for that fact; for the other fact
          the node is passed. The note applies the list of the first instance as the same application
          again. The walk that it begins for the second instance counts from the width that the
          declaration wrote: at the same limit nothing is left for it, and it says the stop of the fact
          handed to that package (`gr a`), which no walk has said before (a stop is recorded only where it
          is said, "The walk through the record", above).
        - The instance of a later command at a fact that the record has as such a node
          (`template_instantiation h0`, then `template_instantiation k0`). The walk of the second command
          passes the node; its note hands the fact over as any hand-over does: the step goes on from the
          width, so at the same limit it has nothing left and says the stop of that fact; under a higher
          limit it goes on and says its own stop, as where the instance is handed to concept itself.
        - A context that has the node already. The locale interpreted a second time in one proof, where the
          fact has no parameter and arrives unchanged both times (`interpret i: L b`, then `interpret j: L
          d`); a locale that imports it twice (`locale N = i: L b + j: L d`); the fact handed to concept in
          the proof before the `interpret`. The step has run in that context, so the note hands the fact
          over as any hand-over does: from the width, and at the same limit nothing is left for it. On a
          theory it was so before: the second interpretation finds the width that the first left.
        - What a user gets (on1 and okn; the second package a stand-in with a rule that does not end, the
          limit 20). One command at both facts leaves 20 entries in the second package's table, in both
          forms, and says the stop of `H a` and of `gr a`, each once; the command written again makes
          nothing and says nothing. `h0` and then `k0` leave 20, and the second command says the stop of
          `gr a`. With the limit raised to 50 between the two commands the table has 50, with the stop
          said for `gr a` at 50, as `declare h0.tg [extract5]` gives there. In a named locale 20 where the
          locale is opened; 20 after two interpretations of it in one proof and in a locale that imports
          it twice.
        - Not taken: the walk of the note told by the record alone ("the record has the instance as a
          node"). It cannot tell "the walk of this command ran the step" from "the record had the node
          before": one command at both facts left 40 entries at the limit 20, the command written again in
          the saturated form made 20 instances more, and with the limit raised between two commands 70
          stood in the table with nothing said. Not taken: every node of the declaration told, also one
          that the context has: 40 entries after two interpretations in one proof, 20 on a theory.
        - Not taken: no width written by the declaration for such a node, the note's walk counting from the
          record; in the saturated form the instance's fact is an argument too, and the note's walk then
          begins beyond the limit (run sat4 N4, below). Not taken: the mark kept in the record; it would be
          joined at a merge and kept under a block's name, where no note takes it off.
        - The runs. sat4 N4: with the count begun at the width that the command's walk left, the step at the
          note begins at 26 against the limit 20, the second package's table lacks the entry at which 22
          instances stand, and a stop is said where its rules end. Two runs where the walk of the command
          does not pass such a node: sat5 W, without the width written the command written again in a named
          locale makes 20 more; sat1 S7, with a chain begun anew at the note a round through both packages
          whose rule to withhold is the second package's goes one round further at each command written
          again, and with the chain of the record it makes nothing. sat1 S2, S3: with both
          walks speaking, the stop and the loop are said twice, for the fact handed over and for the instance.
          sat7 B, E, without the last two (the note's walk writes no widths; the walk of a command passes
          such a node): after the stop at 20 the width of the instance is 40 (default form) and 61
          (saturated), the walk's and the note's; with the option at 100 the command written again puts 60
          and 39 entries in the walk, the record takes the width and the stop at 100, and the second
          package's table keeps its 20; afterwards the instance handed to that package itself begins at 100
          of 100 and at 139 of 100 and adds nothing. With them the width is 20 and 40, the command written
          again makes nothing, and the instance handed over itself goes on to 100. (The figures 61, 39 and
          139 are of the package that counted an argument with two nodes on one way twice, 4.1 step 10;
          counted once they would be 60, 40 and 140, inferred and not run again.)
        - Not taken: both walks speaking. Not taken: the note's walk speaking alone; in a named locale and in a
          block its contexts do not speak (run sat5 W: only the command's walk is heard).
      - Known:
        - After a stop of concept at an instance, or a completion that N cut inside its step, the command
          written again does not take concept's step further, also under a raised limit or a larger N. What
          does: the option or the N set before the command, as in a document that runs again; a later
          completion; the instance handed to concept itself. Not taken: the note applied again at an instance
          that the record has. It needs the lists of the recorded instances and, for the walk that the note
          begins, the count at which the step began: a mechanism for one command written twice.
        - A saturated application does not make concept's part whole, and what it has at and below a step of
          concept depends on the option `forward_app_limit`.
        - The width of a fact counts what was made below it, so a fact at which the templates made instances
          before has that much less room (run sat3 U2); the way is that of every argument at its limit, the fact
          handed to concept itself.
        - Where the note's run has more room than the step in the walk had (the fact had a width before the
          command), what it hands on more is recorded as handed on and not opened, and a round that only it
          reaches is cut and not said (inferred).
      - Needed of zone B's step: it reads `limit` and `count` from the walk when it begins, at each node; it
        takes its chain from the walk (`chain`), at the note too; a rule of its own that it withheld at an entry
        it keeps withheld there, in its own record, unless that entry is the fact handed over; it says `left`
        also where it still holds work refused before ("The step of another package", above); a repeated call
        adds nothing where it makes nothing new; it gives at the note what it gave in the walk. Not designed:
        what `hand_on` records where no walk runs (section 5), so that `template_instantiation (saturated) K`
        written again reaches the entries that concept adds below the fact outside a walk.
      - Not taken: the count of the fact handed over against the smaller of N and the limit (nothing of concept
        begins once that count is above the limit); a new allowance at each call; a new entry for the allowance;
        a count of concept's node of its own in the record; the stop recorded for the node's fact; the command
        written again as the error at a fact with concept's stopped work.
  - `[owner]` The division: the attribute `apply_templates` is for the temporary use (in a proof; in the header
    of a block, on `assumes` or on the element `notes`), the command `template_instantiation` is for the
    lasting use. 2026-12-26 09:30:41:「1. 确认」.
    - `[owner]` In the header of a block the BFS of the attribute runs under a limit, and a block gets a larger
      limit than a proof. 2026-12-26 09:33:24:
      「5. 按上限走 BFS，给块一个更大的上限。为此我们需要区分是作用在块上还是 proof context 里，或者 lemma assumes
      子句上，你能想到好办法吗？可以 run a Fable agent」
      - `[owner]` The larger limit is the option `forward_app_limit_at_context`, default 500. As concept B2
        reports his words, 2026-12-26 16:08:46:「高上限的默认值改为 500」; the name, 10:42:17:
        「赞同这三个名字」.
      - `[owner]` It holds for every BFS begun in the header of a block, also for the attribute written
        there by hand without `(limit N)`. An assumption of a goal (`lemma … assumes`) and a proof have the
        ordinary limit `forward_app_limit`. A `locale` declaration is no block. 2026-12-26 10:42:17:
        「你理解正确」.
      - `[owner]` A command with `(in C)` reads the larger limit too (as concept B2 reports his words,
        2026-12-26 16:08:46; section 5, at the flag `auto_apply_templates_at_context`).
      - `[owner]` The header of a block is told from a proof and from the `assumes` of a goal by a change of
        Pure of about three lines for the stock command `context … begin`. 2026-12-26 10:34:19:
        「接受为原版 context … begin 在 Pure 里加那约 3 行」. The change (`block_limit_fable.md` §1): the command
        sets a flag of the context while it elaborates its header and restores it, about three lines in
        `Isar/target_context.ML` of the feature's patch (section 8).
        `[waits]` (`dispatcher_shapes_fable.md` §6) The flag itself, with its reader, setter and restorer,
        is defined in `Isar/proof_context.ML` of the patch, beside statement mode, and
        `Isar/target_context.ML` only calls the setter and the restorer; one export line is for the reader
        (section 8). The package asks for the reader as it does for the hook (section 5). The change is
        written in the feature's tree and run there (section 8; body hd1 of the package).
      - `[waits]` The report's details (`block_limit_fable.md`; runs m1–m3 of `D/block_limit` on the stock
        tree, no build, with the change emulated in ML; on the package and the feature's tree the bodies
        hd1, af3 and af_stock, section 5):
        - Stock Isabelle cannot tell the header of a block from the `assumes` of a goal: sixteen values read
          at each application are the same for both, at theory level, inside a block and inside a named
          locale (m1); both are elaborated by the same `Element.activate` under `Proof_Context.set_stmt
          true` (`Isar/expression.ML` 480–488, 510–519), and they differ only in the command that called.
          `Variable.is_body` tells a proof body from the two, not the two from each other.
        - The flag is set around the whole header (`includes` and the elements) in
          `Target_Context.context_begin_nested_cmd` (`Isar/target_context.ML` 49–56) and restored before
          `Local_Theory.begin_nested`; `class` and `context L begin` do not set it. The pattern is
          Isabelle's own (`set_stmt` and `restore_stmt`, `proof_context.ML` 1104–1107; `set_body` and
          `restore_body`, `variable.ML` 342–345).
        - The limit of a fact handed over is read once, when its walk begins (`standin_2_findings_fable.md`
          C 2): the N recorded with the fact, in both forms of the attribute (`review_2/ruling.md` S5); else
          `forward_app_limit_at_context` where the flag is set and `forward_app_limit` elsewhere. `(limit N)`
          writes N before the hand-over, and `apply_templates` by hand without it removes the recorded N
          (for the recorded N: his decision of 2026-12-26 15:30:49, above at `(limit N)`). "The limit of
          now" of the walk (above, "The walk through the record") is that limit.
        - What follows for a rule declared in the block after the header (ruling R8): in a proof of the
          block the count of a header's fact is held against the proof's own limit. A fact counted to 300 in
          the header gets, from a rule declared later, its instance at the fact itself and through
          `template_chain!`, and none below a chain rule without `!`; the stop warning says so. The ways to
          the instance are those given at the saturated form above. The larger of the two limits is not
          taken for such a fact (section 11).
        - Emulated (m3): a fact of the header and a fact of its `notes` read "header" and the larger limit,
          also in a nested block, in a block inside `context L` and for a bundle included in the header; the
          statement of a lemma, a proof and a `have` in the block read the ordinary limit; a header that
          fails leaves the flag off; the five applications at a `locale` declaration all read "no header".
        - Without the feature's patch the reader is absent, and the attribute by hand in a header runs under
          the ordinary limit; where that cuts, the stop warning says so.
        - The option set in the user's own text also gives a header its limit: in the header's attribute
          list, by a `notes [[…]]` element or by an included bundle. It then holds for every proof of the
          block unless it is set back (m2 U1–U3).
        - Concept's patch inserts a line in the same function (`|> Proof_Context.merge_marks`), so the two
          patches meet there; the two changes touch different data (inferred). The merge stops at a
          conflict there; section 8 has how it is resolved.
        - Cost, by the figures of section 5 (100–280 µs for an instance with its list): one fact of a header
          at most 40–110 ms at a limit of 400 and 0.1–0.28 s at 1,000. These figures are for template
          instances. A concept fact whose rules do not end and that the loop detection does not see costs,
          with the curve on concept's steps, about 1 s at 700 (0.13 s at 100), and 0.3 s where its facts
          hardly grow; rules that end cost what they make (ruling R11; reported by
          `D/review_1/defense_walk-limits-6`).
    - `[waits]` The attribute acts where Isabelle applies it once: in a proof where the fact is given before
      the method, and in the header of a block (statement mode), on an assumption or on a fact of the element
      `notes` (`context notes K [apply_templates] = K begin`). In the header the instances live in the block
      and never reach the theory (run n4 of `D/command_name`: applied once, "stmt yes, level 1, visible,
      really visible"; held by the block's context to its `end`). Among the arguments of a method it acts
      2 to 4 times (above; the table has the row).
    - `[waits]` What the attribute does at each kind of command (`open_ends_fable.md` §8, run e8 of
      `D/open_ends`; `visible_theory_opus.md`, run v1 of `D/visible_theory`). Both runs are on a stand-in of
      the attribute in the console of the stock worktree, which counts a BFS in every proof context. In e8
      the stand-in raised the approved error on every theory; in v1 it follows his rule of 2026-12-26
      11:58:28, and the rows for a theory that is not visible are v1's. The rows for the arguments of a
      method are of run m1 of `D/review_1/decide_applying`, on a counting attribute. "The partial
      evaluation" is that of 4.1 step 1; `[att]` stands for the attribute.

      | Command | Result | Applications |
      |---|---|---|
      | `declare`, `lemmas` at theory level and in `context begin … end` | the error | 2 partial evaluations (2 BFS), then the theory |
      | the same in the body of a block with fixed variables or assumptions | the error | the same |
      | `lemma`, `axiomatization`, `definition` in those places | the error | 1 partial evaluation (1 BFS), then the theory |
      | the definition commands of HOL (`primrec`, `fun`, `function`, `inductive`, …) | the error | end on the theory (visible) |
      | `setup`, `local_setup`, `declaration`; `rewrites` and `defines` of an interpretation | the error | end on the theory (visible) |
      | the header of a block (`assumes`, `notes`), also of a block opened inside a named locale | acts | 1 |
      | a goal's `assumes`; `note`, `have`, `using`, `from`, `obtain` | acts | 1 each |
      | among a method's arguments: `by (simp add: K[att])` | acts | 4, all but the last in contexts that are visible, not really visible, and dropped |
      | `by (rule K[att])`, `by (use K[att] in simp)`, `by (insert K[att], simp)` | acts | 3, likewise |
      | `apply (simp add: K[att])`, `qed (simp_all add: K[att])` | acts | 3, likewise |
      | `apply (rule K[att])`, `apply (use K[att] in simp)`, `proof (rule K[att])` | acts | 2, likewise |
      | `locale L = … assumes h [att]` | not refused | 5 BFS |
      | `lemma (in L) K [att]`; `declare` or `lemma` in `context L begin` | not refused while the theory has no interpretation of `L` | 4, 8 and 9 BFS |
      | every later `context L begin` / every later `lemma (in L)` | not refused | 2 / 1 BFS per stored fact, in contexts that are not visible |
      | `interpret` in a proof | acts | 1 per stored fact |
      | `sublocale` whose target the theory does not interpret; `interpretation` inside `context begin … end` | not refused | 2 per stored fact |
      | `interpretation`, `global_interpretation` at theory level | passes; the facts exist | 3 per stored fact: the theory, not visible (nothing), 2 BFS |
      | `sublocale` whose target the theory interprets; the interpretation of a class | passes; the facts exist | the same |
      | `context begin global_interpretation … end` | passes; the fact exists after `end` | 4: the theory, not visible (nothing), 3 BFS |
      | `lemma (in L) K [att]` where the theory has an interpretation of `L` | the error | partial evaluation, a proof context, then the theory (visible) |
      | a `class` declaration with the attribute on an assumption | passes; the fact exists | 9: 8 BFS, and once the theory, not visible (nothing) |
      | a class: `lemma (in c)` | the error | 2 or 3 BFS, then the theory (visible) |
      | `bundle b = K [att]` | not refused | 1 BFS in the partial evaluation |
      | `unbundle b` in a theory, also inside a block | the error | 1 BFS, then the theory (visible) |
      | `open_bundle b = K [att]` | the error | 2 BFS, then the theory (visible) |
      | `open_bundle b begin declare K [att] end` | not refused, nothing said | 3 BFS, then the theory, not visible (nothing) |
      | `context L begin unbundle b end` | the error if the theory interprets `L`, else acts | on the theory (visible); else in proof contexts only |
      | `include b` in a proof; `includes b` in a header or at a goal | acts, without speaking | 1, in a context that is not visible |

      - The theory is visible at the user's own `declare`, `lemma`, `lemmas`, `axiomatization` and
        `definition`, also inside a block, at `lemma (in L)` of an interpreted locale, at `lemma (in c)` of
        a class and at `unbundle`. It is not visible at an `interpretation`, at a `global_interpretation`,
        at the assumption of a class and at the `end` of `open_bundle b begin … end` (e8, v1).
  - `[owner]` In `context begin … end` both must be possible: instances that are in the block and in the theory,
    and instances that are in the block only and do not enter the theory. 2026-12-26 09:05:18, 09:07:08:
    「我两个都想要」. An unnamed block in which the command always keeps them in the block is refused.
    2026-12-26 09:07:36:「我觉得太黑」.
  - `[owner]` A requirement on where a template application made outside a proof lives: made in a concept
    context, its effect is that of one made directly on the theory; made in a locale context, its effect is
    that of `interpretation` / `sublocale`. 2026-12-26 08:25:53:
    「在 concept context 上的作用应该跟直接在 theory 上的作用是一样的 / 在 locale context 上的作用应该跟
    interpretation/sublocale 的效果一样」
  - `[owner]` One layer only outside a proof, for an entry that concept adds to an intro table of a theory,
    where neither the command `template_instantiation` nor the attribute `apply_templates` hands the fact
    over. The template application goes there as the default form of `template_instantiation` does: the
    first layer of the fact, and what `template_chain!` brings in at distance 0. The completion at such a
    fact goes likewise, by the default form. Every entry that concept's own forward extraction adds to the
    table is handed over itself and gets its first layer. `template_instantiation (saturated) K` written
    after it takes the fact to the end. This is of the template application only: concept's own forward
    activation of concept facts is not touched and stays as decided (above: concept's node, concept's step,
    zone B's points). 2026-12-26 12:44:06:
    「你是特指 template 是吗？若是，我赞同你的建议。但 concept facts 本身的前向激活我觉得还是按我们之前讨论下来的来，最好别动？」.
    - It is the verdict of `theory_first_layer_fable.md` (runs t1–t3 on a stand-in, stock tree): on a theory
      a template application goes one layer only, and a chain is followed only where its distance is 0,
      with "on a theory" read as "outside a proof".
    - `[waits]` At theory level (`impl_decide_sat4_fable.md` 2; runs nz2 and nz3 of
      `D/impl_decide_sat/work/p2`). Isabelle applies a `declare` or a `lemma` of a theory to the theory and to
      proof contexts of the local theory whose target the theory is: the partial evaluations of the attributes
      (visible, not really visible), the target context (not visible) and the local theory (really visible).
      These contexts end with the command. A walk that a hand-over without a depth begins in one of them
      (another package's hand-over, or `hand_on` where no walk runs) does what the walk on the theory does
      and says nothing: it is of one layer, and the application on the theory speaks, where the theory is
      visible. The test is `Named_Target.is_theory` in a context without a scope of its own
      (`Proof_Context.get_scope`), outside a proof body (`Variable.is_body`) and outside a
      statement (`Proof_Context.is_stmt`).
      - The scope (`impl_decide_sat5_fable.md` 5; body cb1 of the package). `context … begin` takes the
        local theory of the theory, with the block's fixed variables and assumptions and a scope of its
        own, as the context of the block (`Local_Theory.begin_nested`, by `Proof_Context.new_scope`).
        `Named_Target.is_theory` holds for that context, and it does not end with a command: after each
        command of the block Isabelle makes the local theory from it again (`Local_Theory.reset`), until
        the block's end. So every application in the block is under the limit, the one that stays too:
        with the second package's step giving three entries at the limit 6, the block has two entries
        opened and the third left at the limit, and the stop said is its own; the theory has its one
        layer by its own application. Not taken, the test without the scope: the application that stays
        in the block was of one layer and silent, with all three entries opened, while the application
        in the command's own context, which ends with the command, was under the limit and said the stop.
      - Without it such a walk is under the limit and speaks. With a chain rule that goes round at an entry,
        `declare gk [extract5]` then says the loop while the theory has its one layer and no round; a stop of
        the second package's step is said twice, by the local theory and by the theory (run nz3 Y1, Y6).
      - The attribute `apply_templates` is not under this: it gives its walk the depth "under the limit"
        wherever it acts (on a visible theory it is the error, above).
      - The application in the target context is left under the limit: it is not visible, and no function that
        Isabelle exports tells it from the context in which a locale is opened.
      - Unchanged, as "the table of a context" (section 5): in `context … begin`, with or without fixed
        variables and assumptions, in a named locale, in a header, at the `assumes` of a goal and in a proof,
        such a walk is under the limit and speaks where its context is really visible. The application of the
        same declaration on the theory is of one layer and speaks for itself; so there a warning can be of the
        block's context alone (run nz3 Y2 to Y5).
    - Decided beside it (above and section 5): the default form of the command has that depth, and the
      saturated form goes to the end; the completion gives at a fact what the form of the command that
      handed it over gives (2026-12-26 12:00:17); the attribute is an error on a visible theory and runs its
      BFS under a limit at the `assumes` of a goal and in the header of a block. The test that the report
      reads for "outside a proof", `Variable.is_body` (yes in all 9 applications inside a proof body, no
      outside, run t2; `Proof_Context.is_stmt` is wrong both ways), says "outside" at those two places, so
      it is not the test for the attribute.
    - `[waits]` A template instance whose rule's list hands it to concept (`concept_intro` or
      `extract_concepts` in the list), where the template application goes one layer. Decided by an agent
      for him (zone B's Fable agent, on his order of 2026-12-26 for zone B;
      `Z/owner_items_2026-12-26/B3X/REPORT_fable_2026-12-26.md`, which read run c1 of
      `D/review_1/defense_other-zones-3` and ran nothing; no walk exists):
      1. Outside a proof the list of an instance is executed as everywhere. No rule exists for an attribute
         of concept in a list.
      2. Concept takes such an instance as it takes any concept fact handed to it while a walk runs (his
         decisions of 2026-12-26 06:21:31 and 06:26:49, above): it is registered, its activation list is done, and its
         own rules at it begin while its count allows; in a walk of one layer the count is its own (his
         2026-12-27 11:40:32, above, "Concept's node at a full count").
      3. "One layer" counts template steps only. What concept puts into the table for such an instance is
         behind the first layer: it is recorded as handed on and not opened, like the instance of a chain
         rule without `!`. So on a theory a walk can go from a template step into concept's step and never
         back, and no loop through both packages can run there (inferred).
      4. Concept's own forward activation is not touched (his 「最好别动」, above).
      5. Beside his passage above: "every entry … is handed over itself and gets its first layer" holds for
         a fact handed to concept itself. For an entry that concept puts for an instance that a list handed
         to it, the templates do nothing there (section 12 item 23).
      - `[waits]` Points 3 and 5 hold in the completion, where the list runs inside the walk, and for the
        command too, whose note applies the list's declarations again outside the walk: there the tag in
        its first state makes concept's hand-over a walk of one layer whose root counts as behind a
        template step ("How the command runs in a local theory", step 4; `review_2/ruling.md` S2;
        command-2). So the theory has the same instances whichever of the rule and the command came first;
        an explicit `declare zh.dom_grp [concept_intro]` still gives the entry its first layer, and a
        hand-over in a proof still opens it (run on the stand-in's second package, not with concept).
      - The rule for a walk of one layer: a template node is opened only where no template step lies on its
        way from the fact handed over, distance 0 not counted; a node of concept is taken wherever it stands.
      - A step of concept in such a walk can say `left`, where its own count is at the limit (a rule of concept
        that does not end; an instance whose fact has its width at the limit). So the default form can have a
        stop to say and to record: for the fact handed over, with the limit that the step had.
      - The record keeps, under the node of concept of such an instance, the entries that it handed on, so
        that the saturated form and a hand-over in a proof open them (section 5).
      - What it gives (c1). `dom_grp: hom R S f ⟹ grp R` is declared `[template [concept_intro]]`,
        `zh: hom Za Zb red` is a fact, and `quo_cg: grp G ⟹ cg (quo G)` is a rule of concept's own.
        `template_instantiation zh` on a theory gives `zh.dom_grp: grp Za`; `concept_fact` then proves
        `grp Za`, `mon (grp.mon Za)` and `cg (quo Za)`, whichever of `quo_cg` and the command came first.
      - What the templates do not give there: a template law at `cg ?C`, or a closure law at a `subgroup`
        fact, is not instantiated at an entry that entered through a list. The ways to it, as for a chain
        rule without `!`: `template_instantiation` at a theorem that states the entry;
        `template_instantiation (saturated) zh`; `template_chain!` on the rule, for the instance itself; in
        a proof it is made under the limit.
      - What `zh`'s first layer has counted does not reach concept's step at `grp Za` (his 2026-12-27 11:40:32,
        above, "Concept's node at a full count"): `quo_cg` begins there, and `cg (quo Za)` is known where
        `dom_grp` is declared before the command, after it, and where a merge brings it (run sat7 A on the
        stand-in).
      - Known, where the order of declarations shows (accepted by that agent, his to overturn):
        - O1: `lemma ga [concept_intro]: "grp Za"` written after the command adds no entry, so `grp Za`
          gets no first layer; written before the command, it gets it. To check with concept whether O1
          still arises (`review_2/ruling.md` S2): on the stand-in, `declare` of the second package's
          attribute on the instance itself opens the entry, since the walk goes through the record
          (section 13).
        - O2: the same where a later fact's extraction reaches that entry.
        - O3: `quo_cg` declared after the command: concept's pass for a rule declared late adds
          `cg (quo Za)` outside any template application, so it is handed over itself and gets its first
          layer; declared before, it does not (inferred).
        - The cause of O1–O3: an entry can be in a theory's table and not opened by the templates, and
          concept hands over only entries that are new. The way round in each: `template_instantiation` at
          a theorem that states the entry.
      - A repair of O1–O3, not ordered: (i) on a theory the step of concept's node hands on every entry
        that its extraction reaches, those that the theory has already too, and the record passes those
        already opened; (ii) concept's pass for a rule declared late hands on each walked entry's entries
        with that entry as origin, and the walk records them as not opened where the origin is so recorded.
        Its cost: one look-up in the record, 3.0–6.6 µs, for each entry at every fact declared to concept on
        a theory, also where no rule has such a list.
      - Cost of the decision: one extraction of concept for each such instance, what
        `declare zh.dom_grp [concept_intro]` costs today (in the tests of concept's package a whole
        extraction takes 0.25 ms at the median and 1.24 ms at 90 %, at a load of 9–31). Nothing where no
        rule has such a list; the planned library has none.
    - Apart from it, by his decisions (section 5): concept's own application at the opening of a block of a
      concept or of an instance context is a BFS under the ordinary limit `forward_app_limit`; with the
      flag `auto_apply_templates_at_context` on it is under the high limit, and the assumptions that are no
      concept facts, and those of an unnamed context, are handed over too.

## 7. Exposure of instances to premise selection

- `[owner]` The aim: what the instantiation makes must be findable by premise selection. 2026-12-24 15:45:48 (in E2's
  session) and 16:17:28:
  「可以跟 B3 那边聊一下 template 实例化后给 sledgehammer premise selection 暴露的问题
  （也许通过我们的 premise selection 缓存机制，也许通过给 name binding）」
  「包括在内，最终目的肯定是要实例化后的产物能被 premise selection 发现」.
- By step 9 alone an instance is in the simpset, but premise selection cannot pick it and a returned proof cannot cite it.
- `[waits]` How an instance is kept (`concept_integration_fable.md` §2 and its addendum §4, run p2 on the stock
  tree; `impl_decide_left_fable.md` F 1, run nn1 of `D/impl_decide_left/work` on the package's code; of
  `exposure_fable.md` the tag and what is reached by a name only, below):
  - An instance made in a proof context (a proof, a statement, an unnamed context, the opening of a block) is
    bound under its name (the point on names below) by one note without attributes outside statement mode
    (`Proof_Context.set_stmt false` around `Proof_Context.note_thms`), as `interpret` notes a locale's facts in a
    proof (`Isar/interpretation.ML` 141–146, `locale.ML` 556–564). The note carries no attributes: the list is
    applied at making (4.1 step 9). The context does not index the instance by its proposition. An instance of a
    rule without a name is not noted; it exists by its declarations.
    - `[owner]` In a proof an instance of a rule without a name is not found by premise selection; one of a
      rule with a name is, under its name. 2026-12-27 10:11:35, to that question:「可以接受」. So this note
      stands, and the indexed note is not taken (the last point here; `impl_decide_left_fable.md` F 1).
    - No hook on indexed facts runs at an instance. So the binding is the same with and without the feature's
      hook, concept's `Taken_Out` is not touched, and nothing is needed of concept's function on indexed
      facts.
    - Found by its name: Sledgehammer's collection has `hf.monoD [Local]`, and MePo has it at place 1 of 64
      on the goal `f 1 ≤ f 2` (p2 Q2, Q3).
    - For zone B to know: a plain instance does not reach concept's lookup table by the hook; it reaches
      concept where its rule's list has `extract_concepts`.
    - Given up: the literal fact does not find an instance ("Failed to retrieve literal fact", Q4); an
      instance of a rule without a name is not found by premise selection in a proof (Q3).
    - What a user gets (run nn1): in a proof with a rule without a name whose list has `[simp]` and a rule
      `leE`, `have hf [apply_templates]: "mono ff"` makes two instances; the proof has `hf.leE`, nothing for
      the other instance, and neither as a literal fact; `have "ff 0 ≤ ff (Suc 0)" by simp` passes by the
      declaration of the instance without a name.
    - 9.4–12.6 µs per bound instance (200 instances, load 17–21).
    - With it items 8 and 10 of section 12 fall away for this package.
    - Not taken: the indexed note of `exposure_fable.md`, the instance noted in statement mode, so that the
      context indexes it by its proposition as a hand-written `note` does, and an instance of a rule without a
      name noted without one. Sledgehammer's pool then has such an instance too (MePo and MaSh), on stock
      Isabelle, and a returned proof cites it by its proposition (run). But in statement mode the notes of a
      walk begun by an attribute, or of a declaration that completes, fall inside the user's command and run
      the hook before the user's fact is indexed (p2 Q5, `note K [att]` of two theorems: the index goes
      0 → 1 → 2 and then 4; outside statement mode 0 → 0 → 0 and then 2); the hook on indexed facts runs at
      every instance, and concept's function on it would have to pass instances over (the end of this
      section). It costs 10.7–14.0 µs per bound instance in the same run.
  - The command in a local theory notes its instances by one note of the local theory, with their
    declarations (ruling R1; section 6, "How the command runs in a local theory").
  - An instance that is only declared `[simp]` is not in Sledgehammer's pool (run).
  - Not exposed: an instance of a rule without a name, in a proof (above) and on a theory (a theory has no
    index by proposition).
    Reached by a name only (ruling R33; `exposure_fable.md` §1): auto_sledgehammer's fast MePo and AoA's ranking
    of retrieved names, which read named facts only; semantic retrieval, by no way but global names
    (`semantic_store.ML` 1061–1090, read). An instance under a name on a theory is an entry of its own in the
    semantic database, interpreted like any lemma, as the facts of a locale interpretation are.
  - Each instance carries a tag; the package exports `is_instance: thm -> bool`; every automatic application passes a tagged
    theorem over (else, with the flag on, every instance would become an argument). The tag is put after the list, by
    the package (4.1 step 9), so what a chain rule hands on is not affected. An instance without a name carries no
    name hint; a named one carries its own name.
  - `[owner]` Nothing is designed so that premise selection finds an instance that nobody has made; the package
    registers no fact trigger and has no attribute `template_instance` (`potential_instances_fable.md`).
    2026-12-25 06:41:47, on these three as the Fable agent's decision:「若是，我支持」.
    The decision counts the computing cost (below, the cost of the trigger that is not taken), as he
    required of it, 2026-12-25 05:42:15:「让那个 agent 在思考时也要考虑计算代价」.
    The documentation of `apply_templates` and of the flag says it in one sentence: premise selection finds an
    instance where the templates were applied; where they were not, it has the rule and the fact.
    A fact to which nobody applied the templates has no instance: with the flags off, a fact given only by `using`, a
    global fact. A premise of the goal is no fact at all (`lemma "hom G K f ⟹ a ∈ G ⟹ f a ∈ K"`: `hom G K f`).
    - An instance is found where it is made, and the design has the ways to make it: Minilang and AoA, concept's own
      application, the flag, and by hand: `[apply_templates]` at the fact in a proof, the command
      `template_instantiation` for a global lemma (a named global instance), or for one step
      `using K[apply_templates]` (run p3: `by simp` then proves the step, and fails without it).
    - Without the instance a prover has the rule and the fact. In five cases on rules of Main, E or Vampire proved every
      goal from them (run by hand on Sledgehammer's problem files, 10 s). MePo has the rule at places 3–20 where the
      instance would stand at 1–7; in one case of five rule and fact are outside the first 64.
      Lost: that place, and the direct proof by `simp`, `auto` or `fastforce` inside Sledgehammer.
    - Cost of the trigger that is not taken (emulation, per call of MePo): 2.1 ms for 80 instances and 48.8 ms for 800
      at `max_facts` 32, 21.5 and 191 ms at 1024, against 1.7–13.8 ms for making them once. Where they are made
      already it makes them again and returns nothing. auto_sledgehammer calls MePo up to five times per proof step.
    - `[owner]` The export line in `sledgehammer_fact_trigger` is not made: this package has no client for it.
      2026-12-25 06:41:47:「好」.
    - A finding on made instances (its section 8; runs p5, p6, both trees): Sledgehammer's tactic provers (`metis`,
      `simp`, `auto`, `fastforce` run as provers) give up on every slice that holds a local fact without a name and
      with a schematic variable. They cite it by the printed theorem (`i (i ?a) = ?a`), and reading that fails with
      "Unbound schematic variable". An instance under a name is not affected, nor one without variables, nor the
      external provers. It is fixed in release 6 of the feature `sledgehammer_fact_trigger` (B5: isabelle-patched
      dde6d90, feature repository 2c5dcc9; `xref_of_fact` in `sledgehammer_prover_tactic.ML` gives every name to
      `Sledgehammer_Util.xref_of_name`); on stock it is an upstream defect, not reported. With generated names it
      concerns only instances of rules without a name, and these are not noted (above), so no instance of
      this package is such a local fact. One limit stays, read and not run: an instance whose
      schematic variable has the name of a constant in it gets a name that reads back as another proposition.
    - `[owner]` No matter for the design: an instance whose name another fact took later. Known: auto_sledgehammer's
      fast MePo reads named facts only. 2026-12-25 05:21:50:「名字后来被别的 fact 占了：可接受」.
    - Discovery of a made instance is by its name: an instance under a name is in the pool, one without a name
      is not (above).
  - Names of instances.
    `[owner]` The name of an instance carries the qualifier of its rule, as in `hf.group.hom_mult`; between rules
    that end alike primes are not taken, because a rule added before would shift them and a name written earlier
    would read another theorem. 2026-12-25 09:21:30 and 09:26:39:
    「这会导致不稳定是吗？那么这是一个严重的问题。我感觉可能会因此而放弃 `'` 方案」
    「好吧，我接受 hf.group.hom_mult 这个名字了」.
    `[owner]` The name is made the standard way of Isabelle's name space, and the package manages no clash: an
    instance is bound once, as `K.R`, `K` the name of the fact (mandatory), `R` the rule's name with its qualifiers optional
    (`hf.monoid_hom.hom_mult`; for a rule in no block the theory's name, `hf.Group.leD`), and the name space does
    the rest. No alias, and no qualifier made mandatory at a clash. 2026-12-25 09:58:29, 10:12:51, 10:21:02 and
    10:23:04:
    「你为啥要用 alias，name space 里不是本身就有 compulsory qualifiers 之类的概念吗？不能重用吗？」
    「不需要。」「alias 负担太重，反对。」
    「你为啥要管这个？如果你正确地用了标准做法的话 Isabelle 自己的处理是怎样的？」
    「就用标准做法」.
    - What the name space does (`name_space.ML` 150–151, 286–297; run e1 P10 of `name_conflicts2_fable.md`): of the
      entries that share a short form the one bound last stands first, and the short form reads the first. So
      `hf.hom_mult` always exists and reads the instance bound last; each instance is read by its qualified name,
      `hf.monoid_hom.hom_mult` and `hf.semigroup_hom.hom_mult`; printing avoids a short form that is not unique.
      The names of locale facts, constants and types behave so.
    - `[waits]` Known with it: the full name never changes its theorem. A short form written in a text reads
      another instance, without an error, once a rule that ends alike is bound later at the same facts, or
      an instance of a fact with the same base name is bound later. Two facts of one base name from two
      theories whose instances are bound in a third theory get their names in the order of binding, so
      `fa.R` may read the instance of the fact that `fa` does not read (below, at the binding).
    - `[owner]` The same where the short form is a fact that is no instance: after `interpret hf:` with a locale fact
      `leD`, an instance bound later takes `hf.leD`, as the name space does with any later binding. No check is
      made for it (`name_conflicts2_fable.md` 2.4, which bound the rule's qualifier mandatory there, is not taken).
      2026-12-25 10:26:30:「完全照标准」.
      Known with it, and kept so by him on 2026-12-25 10:40:12 (「维持完全照标准」; `naming_methods_fable.md`, run s1 S7
      on the stock tree): in that order the locale's fact can then be read by no name (`hf.leD` and `local.hf.leD`
      both read the instance), and Sledgehammer lists it as `local.hf.leD`, which reads the instance. In the other
      order nothing is lost (S7′). Not taken: one lookup at the binding that would keep `hf.leD` the locale's (S7g).
      How often it can bite: a name is both an `interpret` prefix and a fact name in 96 of 1602 theory files of
      HOL and 269 of 10545 of the AFP (a grep of `name_conflicts_fable.md`).
    What the standard leaves to settle (`naming_methods_fable.md`, stand-in `naming_methods/emul_s.ML`, which calls
    `Binding.qualify` only, runs s1, s2; `naming_methods2_fable.md`; both on the stock tree):
    - At theory level the name is bound under the theory's name, in the root naming (s2 T2; below).
    - `[owner]` The binding of an instance is

          K.q₁.….qₙ.[thy].t

      his `h.chain1.chain2.thy.template`: `K`, the chain qualifiers `q`, the rule's optional qualifier `thy`
      and its name `t`, as this section has them. Nothing stands before `K` but what the naming of the
      context puts there: no optional segment is added for the theory of the command, for a named locale or
      for the theory of the fact. 2026-12-26 16:06:54:「好的，否决 9」 (9: up to three such segments before
      `K`). The sequence `t`, `t'`, `t'1`, … goes by the name relative to the fact, what follows `K` (below).
      `[waits]` Known with it (B3's run l2 of `D/lemma_in_locale`, on stock with no stand-in of the
      templates; runs a1, a2 and c1 of `D/review_1/decide_names` and the bodies n1, n2 of
      `D/joined_standin/decide`, on the binding without such segments):
      - In a named locale an instance is a fact of the locale and is named as a lemma of the locale is: a
        user writes `h.R` in the locale, `L.h.R` outside it, `i.h.R` after `interpretation i:`.
      - Where the command was given for one fact in two related locales (two siblings that a third locale
        joins, or a child and then its parent), or two sibling theories each added a further instance of
        one name at one locale's fact, a later theory-level `interpretation` of the join fails with
        Isabelle's "Duplicate fact declaration", as it does for two lemmas of one name. The command is
        written in the locale where the fact lives.
        - Run l2, with lemmas alone: `lemma (in B1) foo` and `lemma (in B2) foo`, `locale C = B1 + B2`,
          and `interpretation c: C 0` fails at `by` with `Duplicate fact declaration "Probe.c.foo"`, while
          activating the facts of the locale instance `c : B2`; the same for a child and then its parent
          (`d.bar`); `interpret` in a proof is accepted; with different names the join is accepted.
        - Run a1, with the command: with siblings `B1`, `B2` of one theory, `C = B1 + B2` and
          `interpretation c: C e`, the interpretation fails with
          `Duplicate fact declaration "T1.c.h.Lib.r1"`. The same for a child and then its parent, for one
          locale given the command in two theories that a third imports, and for a diamond of classes. The
          names relative to the fact still end in that error where two sibling theories extend one locale
          (a2).
      - `[waits]` (`standin_2_findings_fable.md` A 7; known, Isabelle's own error with its own text;
        nothing is built) The command itself fails in the same way where the theory already has an
        interpretation under which the new instance gets a name that is a fact there. After
        `interpretation i: base e` and `template_instantiation i.h` on the theory,
        `template_instantiation (in base) h` fails with `Duplicate fact declaration "T1.i.h.Lib.r1"`; after
        the command in a child locale and an interpretation of the child, the command in the parent fails
        likewise (runs n1 B, A2i and q1 of `D/joined_standin_2/decide`). It is Isabelle's own for two lemmas
        of one name: a new fact of a locale is passed to the interpretations that the theory has
        (`lemma (in B1) foo`, `interpretation b: B1 e`, then `lemma (in base) foo`:
        `Duplicate fact declaration "T1.b.foo"`, q1 Bl). Nothing of the failed command stays.
        - In the other order (`review_2/ruling.md` S12; names-5; runs E1–E7 and F2–F7 of
          `D/review_2/defense_names-5`): after the locale's command, the interpreted fact handed over on
          the theory binds no name (section 6). But the theory's fact is completed and the locale's is
          not: a rule declared later binds `i.h.R` on the theory, and the command written again in the
          locale then fails likewise (E1: `Duplicate fact declaration "T1.i.h.Lib.r2"`).
        - The way that always holds: the fact is handed over in one of the two places under a name of its
          own, stated before it is handed over, by his word of 2026-12-26 15:30:49 (on the theory
          `lemmas ih = i.h` and the command at `ih`; or `lemmas (in base) hb = h` and the command at `hb`,
          which gives `i.hb.R`). Stated afterwards it does not help: a fact whose proposition was reached
          before gets no names of its own (ruling R31). Followed through two rules declared later, with
          the locale's command written again after each, every command passes (E6).
        - After the error: the command in the next theory passes, since the theory's name stands in the
          full name (E4: `T2.i.h.Lib.r2` beside `T1.i.h.Lib.r2`); or `lemmas (in base) hr = R[OF h]`
          gives the locale the law (E2).
        - Not taken: a check by the package before the note, with a text of its own (a look-up in every
          interpretation of the locale for a case with plain ways round, and a new text of his); the
          documentation reduced to one rule about interpreted facts, which drops the clause for a child
          and its parent.
        - The sentence of the documentation, as drafted (documentation is B3's to decide, section 8):
          "Write `template_instantiation` in the locale where the fact lives; to hand an interpreted fact
          over on the theory, state it under a name of its own first (`lemmas ih = i.h`)."
      - Two facts of one base name from two theories whose instances are bound in a third theory get their
        names in the order of binding. With `fa: R0 a0` in TA, `fa: R0 a1` in TB and the law `Lib.lw`, in a
        theory that imports both `fa.lw` is `W a0` while `fa` reads `R0 a1`, and the other instance is
        `fa.lw'` (c1). So `fa.R` may read the instance of the fact that `fa` does not read.
      - Where the context reads the fact only as `TA.fa`, `K` is `TA.fa`, by the rule for `K` further below:
        `TA.fa.R` reads its instance and `fa.R` does not.
    - `[waits]` The command in a block with fixed variables or assumptions binds in both places, each by its
      own rule (ruling R5; `naming_methods2_fable.md` T3 with his 「1. 按 agent 取的」 below; runs of
      `D/review_1/defense_isabelle-facts-5`). In the block the instance has the name N, which replaces what N
      read there where another fact's instance had it (`review_2/ruling.md` S11; names-3; a second argument
      made of the same fact gets the next name, below). On the theory it has N, or, where N is a fact there
      already, the next name of the sequence.
      So in a second block with an assumption `h`, `h.pq` is that block's instance; after `end`, `h.pq` is
      the first block's and `h.pq'` the second's. The two `h` are different facts, so the names relative to
      each keep them apart (a2 R5n of `D/review_1/decide_names`). The record of the block has both names as
      given under the fact, each with its proposition (`standin_findings_fable.md` B 6; run n3 NB2, NB3 of
      `D/joined_standin`).
      `[waits]` The name of the block's own context is in the record of that block alone, entered where
      it is bound; the theory, an outer block and a locale have in their record the name that is bound
      there (`check_faults_opus.md` A; `review_stage3_fable.md` A; body nb1 A of the package). The
      questions of this section are answered from the record, so the record of a context says what is
      bound in it. It shows where a block that only fixes variables has the command at a fact of the
      theory whose plain name another statement holds there: with `rq: P ?x ⟹ Q ?x`, `fa: P a`, the
      command at `fa` in a block that assumes `A n` (the theory gets `fa.rq: A ?n ⟹ Q a`) and again in
      a block that fixes `m` (`fa.rq'` on the theory, `fa.rq` in the block), a later instance of `rq`
      under `fa`, `Q (f a)`, is `fa.rq` in a third block that fixes, with `fa.rq'1` on the theory, and
      `fa.rq` in a proof. Not taken: the block's own name carried by the command's declaration
      wherever the instance or its argument arrives unchanged. The theory's record then has `rq` as
      given to `Q a`, which the name does not read there, and the later instance is `fa.rq'1` alone.
      In the command: its one note binds the name
      that is free on the theory, or no name where a name of the sequence already holds the exported theorem
      (a second block with the same assumption: the theory's `h.pq` is `P ?n ⟹ Q ?n` from the first).
      Where N is a fact of another statement on the theory, or a name of the sequence already holds the
      exported theorem, N is also bound in the block's own context, without attributes
      (`Local_Theory.map_contexts` and `Proof_Context.note_thms`; it survives later commands and nested
      blocks and ends with the block). So in every such block `h.pq` reads that block's instance
      (`standin_2_findings_fable.md` A 2; runs n1 R5n, R5s, R5p, q1 R5u and q2 NB2 of
      `D/joined_standin_2/decide`). In `context begin … end` the theory's theorem is the block's, and nothing
      more is bound. In a block of a concept itself nothing is bound in the block: the name is bound in the
      theory alone and reads the stored form, as every fact of the block does (section 6, "a block of a
      concept", point 3); an unnamed context with fixed variables or assumptions inside it is a block of
      this point. For an assumption of a block the usual tool
      is the attribute in the header (`assumes h [apply_templates]: …`), which leaves nothing on the theory.
    - `[owner]` Where two instances made within one statement (as within the one `have hf [apply_templates]: …`)
      would get the same full name, so that the later would replace the earlier, they are told apart by primes
      (`'`), and the instability of a name with primes is accepted there. A name bound by an earlier statement is
      replaced directly, as the standard has it (after `interpret hf:`, the instance of a later `have hf …`).
      2026-12-25 10:40:51 and 10:41:50:
      「full name 完全相同时候要用 `'` deconflict 且接受此时的不稳定」
      「你这里要区分一下 … 这种的就直接覆盖」「但 have hf [apply_templates]: "mono …" 一个语句内部发生前后覆盖的话就要 deconflict」.
      `[owner]` Its details, as `naming_methods2_fable.md` settles them (stand-in `emul_p.ML`; runs p1, p2, p4 on
      the stock tree), with the sequence of names changed by him. 2026-12-25 11:03:03, on the report's four points:
      「1. 按 agent 取的 2. 按 agent 取的 3. 维持 `'` 4. 好」
      「此外当 leD' 也被绑定时，用 `leD'1` 然后 `leD'2` `leD'3` ... 别搞一堆 `leD''''''` 出来」.
      - "One statement" is for the package one fact handed over (the attribute applied to one theorem, or one batch
        that a caller hands over at once) with all that its walk makes, and, by his word of 2026-12-25 12:41:50
        below, its later walks.
      - `[owner]` What the record keeps, and how an instance is bound: the next point, in which the names
        are relative to the fact; no point is worded by full names (`standin_2_findings_fable.md` B 7).
        2026-12-27 06:58:41, to the two points worded by full names being taken out:「可以」.
      - `[owner]` The name under which an instance is bound is the name that the package makes, relative to the
        fact, `h.chain1.chain2.thy.template`, in whichever theory or proof it is bound: the names given
        under a fact are kept relative to the fact, and the sequence `t`, `t'`, `t'1`, … goes by them.
        2026-12-26 16:06:54:「10. 确认」 (10: this; `review_decide_names_fable.md` R26, run b1 of
        `D/review_1/decide_names`). 4.1 steps 9 and 10 and the command (section 6) are written by it.
        `[waits]` In detail (`standin_findings_fable.md` A 4; the bodies n2 and k1 of
        `D/joined_standin/decide`):
        - The record keeps, with each fact under which names are given, the names given under it relative
          to the fact, each
          with the propositions of the theorems it was given to, as they came out of their lists
          (`standin_2_findings_fable.md` A 3): what follows `K`, `q₁.….qₙ.thy.t`; not
          `K`, and not what the naming of the context puts in front (the theory's name, `local`). With each
          name it keeps the rule that gave it, by its key. The fact is known by `K` and its proposition
          together (the next two points); the names stand in a table by that pair, and each argument
          and each hand-on carries the pair (4.1 step 10; `code_review/ruling.md` C7, C15).
        - The fact under which names are given (`review_2/ruling.md` S11; names-3; runs w1–w3 of
          `D/review_2/defense_names-3`, and body e1 on the judge's joined copy). By the command it is the
          fact that its reference names, before the attributes in its brackets act: the same `K` and the
          same proposition. `foo[OF h]` and `foo[OF h2]` are under one fact, in one command or in two, in a
          block and in a later theory; `foo` and an alias `g` (`lemmas g = foo`) are not. The record
          has that proposition with `K`, and a command's declaration carries both by its morphism. For an argument
          without brackets, and for the attribute and the hooks, it is the argument itself.
          - It is the fact that his word of 2026-12-26 15:30:49 counts by (below, at `K`: a second
            argument made of the same fact gets the next name).
          - The runs: two commands in one block give `foo.r1` = `Q (Suc n)` and `foo.r1'` = `Q (Suc m)`,
            as one command for both does; `foo[OF pe]` in TA and `foo[OF pe2]` in TB give `foo.r1` and
            `foo.r1'`; a block's own assumption `h` inside a locale or a block that has an `h` keeps
            `h.r1` for the inner instance; after `lemmas g = foo` and the command at `foo[…]`,
            `g[OF k2]` gives `g.ra`.
          - Known: in a second block of a theory the second argument can be `foo.r1'1`, since `foo.r1'`
            is the first argument's name on the theory.
          - Not taken: `K` alone (an inner block's `h.r1` then reads the outer instance); the
            proposition alone (`g[OF k2]` then gives no `g.ra`).
        - "n was given under the same fact" (`review_2/ruling.md` S9; names-1; run d1 of
          `D/review_2/defense_names-1`; the cases of names-1 and of key-2 on the judge's joined copy). It
          holds where the same name relative to the fact was given, or where a name with the same chain
          qualifiers `q` and the same last segment was given by the same rule, the rule known by its key
          (section 8) and carried through a morphism as the rules met are. The binding does not change:
          `K.q₁.….qₙ.[thy].t`, with `thy` as the context has it.
          - Why: `thy` is read from the rule's name hint, and Isabelle names a fact without a name hint
            anew in each context. A law of a locale is `T1.mb.lw` in the locale and `lw`, `s.lw`,
            `T1.i.lw` in a child, below a `sublocale` and after an interpretation. With the whole
            relative name compared, a law and the command in a locale, then `note hm [apply_templates]`
            in a proof of a child locale, move `hm.lw` from `W n` to `W (mu n)` and leave `hm.lw'`
            undefined, while the same proof in the locale itself is right. With the rule compared, a law
            declared in a named locale keeps its names in child locales, below a `sublocale` and in
            proofs there, as a law declared on the theory does. It is what his word of 2026-12-25
            12:41:50 and his 「10. 确认」 are for.
          - By the key, not by the rule's theorem without its list: at two interpretations of one locale
            whose list values differ (section 8), the theorem alone binds the second law as
            `k0.b.lwL'` and leaves `k0.b.lwL` undefined (the judge's run).
          - Not taken: asking what the context reads under `K.q.t`; a different rule that ends alike
            would lose its name.
        - Binding an instance; n its name relative to the fact, N its full name in the context. The names
          are fixed when the walk ends, before the binding, once for the instances that are one fact, and
          the questions are asked of all of them together; "these very theorems" means that each of them
          is among N's theorems up to the names of schematic variables (`Thm.equiv_thm`; `[waits]`, the
          point "A theorem with other names for its schematic variables" below), or among the
          propositions entered with n (4.1 step 9;
          `review_2/ruling.md` S3; command-3, names-4). In this
          order. n was given under the same fact handed over to these very theorems (by their
          propositions), in whichever theory or proof: nothing is bound. n was given under that fact to
          other theorems: take the next name of the sequence below and look again. A name that the running
          walk has given under another fact handed over with this one, and has not yet bound, counts as a
          fact of this statement, in a proof too: the later instance takes the next name and nothing is
          replaced (his 2026-12-25 10:40:51; one statement is one batch; `standin_2_findings_fable.md` C 6;
          run q1 C6 of `D/joined_standin_2/decide`: two facts under the name `h` handed over together give
          `h.r1` and `h.r1'`; one after the other, the later replaces). N is no fact: bind N. N
          holds these very theorems: nothing. Else (another statement bound N): bind N in a proof context,
          which replaces; at theory level, where a name cannot be bound again ("Duplicate fact
          declaration"), take the next name of the sequence and look again, from the first question
          (`two_glob_2.leD'`, p2 T2). So the next name can be one that was given under the fact to these
          very theorems, and then nothing is bound (`standin_2_findings_fable.md` A 5; run n2 L3 of
          `D/joined_standin_2`: with the names given under the fact passed over, a second list on one
          theorem binds `fa.lw'1` to the theorem that `fa.lw'` holds).
        - For a command in a named locale (`Named_Target.bottom_locale_of`), also in a block inside it,
          "N is a fact" and "N holds these very theorems" are asked of the locale as well as of the theory
          (`review_2/ruling.md` S10; names-2; runs a4, b1 and c1 of `D/review_2/defense_names-2` in the
          forms `ASKLOC` and `TWOSTAGE`). First `local.K.n` is looked up in the command's context; only
          where it is there, the locale's own context is asked, opened by `Locale.init`, at most once for
          a command, with the naming of the command (`code_review/ruling.md` C29: opened anew for each
          instance, a command took 17,063 ms where it takes 225, and 2,346 where it takes 347). A name that comes
          only from an `interpretation` in the block does not count. Nothing changes elsewhere.
          - What it is for: a locale has names from the locales it extends, imports or stands below, which
            Isabelle cannot bind again at an interpretation. In a child locale `foo[OF h2]` then gets
            `foo.r1'`, and `foo.r1` keeps its theorem there (his 2026-12-26 15:30:49, below at `K`), and
            the child can be interpreted at theory level; so can a child in which a block's assumption is
            named like the parent's fact (case UB).
          - Why in two steps: `Locale.init` takes about 0.2 s for `Fields.field` and 0.1 to 1 ms for small
            classes, and the first look-up nearly always finds nothing (loaded machine).
          - Not taken: asking the command's own context, which has the facts of a block-only
            `interpretation` too; `i.h.r1` is then "Undefined fact" after `end` (runs RA, RB).
          - Known as before (above, at the binding): the command given for one fact in two related
            locales, away from the locale where the fact lives.
        - So one theorem has one name under one fact, however many lists it has and in whichever theory a
          list is added;
          `t'` is for another theorem. Where two theories have one proposition under two `K` (`h1` in
          one, `h2` in the other), each `K` keeps its own sequence in a theory that imports both, and a
          second list on a law there binds it under each `K` (`h1.law` for the theorem that `h2.law`
          holds), where under the names kept with the fact handed over nothing was bound
          (`code_review/ruling.md` C7, C15). A list that changes the theorem gives another theorem:
          `lt: R0 x ⟹ W x ∧ True` declared with `[simplified]` and with an empty list gives `fa.lt` and
          `fa.lt'`, in the order of the declarations, by one command, in a proof, by the completion, and
          where the second list is added in a later theory (`standin_2_findings_fable.md` A 3; runs n2 L4,
          L4' and q2 L5–L7 of `D/joined_standin_2/decide`). With "n was given" asked first and without the
          proposition, a second
          list on one theorem binds `fa.lw'` to the theorem that `fa.lw` holds (run n2 L2 of
          `D/joined_standin`), and a list added in a later theory or met at a merge binds a second name
          `h0.closed'` for one theorem (k1 NL, C4).
        - `[waits]` A theorem with other names for its schematic variables is the same theorem there
          (`check_faults_opus.md` B; `review_stage3_fable.md` B; bodies nb1 B and zq1 G of the package).
          Isabelle's export names a variable after what a block or a `for` fixed, and a resolution
          after the rule; neither name is the user's choice for the instance. After
          `context fixes n begin lemma fb: "P n" … template_instantiation fb end` the theory has
          `fb.rq: Q ?n`, and its record has nothing of the block, since the fact left it changed
          (section 6, step 3). The command at `fb` on the theory makes `Q ?x`, applies its list and
          notes it without a name. The same after `interpretation i: L w for w` and the command at
          `i.p`. Section 6, step 3, relies on this question to find the names that exist where an
          instance is made again.
          - Not taken: the theorems compared as they stand (`Thm.eq_thm_prop`). The command then binds
            `fb.rq': Q ?x` beside `fb.rq: Q ?n`, and whether it does depends on whether the block's
            variable has the name of the rule's. It is his ruling for concept of 2026-12-25, as the
            report cites it from the project's memory: "the same" is not asked by `aconv` where a
            term has names that a package gave.
          - The record's own entries are compared as they are: under one fact a rule gives a
            proposition with the same names each time. Isabelle's nets of declared rules compare by
            `Thm.eq_thm_prop`, on theorems as the user stored them; for facts by name it compares
            nothing.
          - Known: it does not reach a later theory. There the command at the fact binds the instance
            under that theory's name: in zq1 G the theory `G2` gets `G2.pe.law: Z ?x e` beside
            `G.pe.law: Z ?n e` of the theory `G` that has the block, and `pe.law` reads the later one.
        - A name replaced later in a proof by another statement, where the earlier "given" stays in the
          record, does no harm (run n2 RP of `D/joined_standin_2`; the name was taken by a later statement,
          which he accepted on 2026-12-25 05:21:50, above).
        - With the fact, a command's declaration carries the fact's proposition through its morphism,
          and `K` so that it is, in every context that gets it, a name under which that
          context reads the fact (`standin_3_findings_fable.md` A). `K` is carried as the shortest name
          under which the context reads the fact, from the name as it is to the whole name through
          `Morphism.binding`; a qualifier that can be left out is left out (`rereview_opus.md` F2; body
          nk1 of the package). Below `sublocale D < s: L` a fact of
          the locale is `s.h`, and a name of its sequence goes on (`s.zg.hom_closed'`) where its
          instance, or the argument at which that instance was made, arrives unchanged (section 6,
          "How the command runs in a local theory", step 3; `review_2/ruling.md` S10; names-2). Where
          the context does
          not read the fact under any of these names, `K` stays as it is: a fact of the theory that was
          handed over inside the locale (`pe`) is `pe` in every context, and `i.pe` names no fact. The test
          is the one by which `K` is found (below): the context reads under that name a fact with this
          proposition. `K` is kept as the fact's name with the index of its theorem, and the name is asked:
          the `K_i` of the i-th theorem of a fact (`g_2`) is not a fact's name (its D 3).
          Where the `sublocale` renames or instantiates a parameter the argument does not arrive; the command
          there makes the instances again, and the questions asked of the locale (above) find the names
          that it has.
          - What it is for (runs s01 b', b'', b3, b4 and e1 X3 of `D/joined_standin_3/decide`): after
            `template_instantiation (in L) pe` and a rule declared later, `pe` handed over in a proof or a
            block that interprets `L` under a prefix gives the rule's instance as `pe.rd`; the instances
            that came with the interpretation stay `j.pe.R`. With `K` through the morphism always it is
            `j.pe.rd`; and by the command in a block whose `interpretation` ends with the block, the
            theory keeps `i.pe.rd` and the fact under `i.pe`, so that the command at `pe` after `end`
            binds `i.pe.ra` and `pe.ra` is "Undefined fact".
          - A fact of a locale is read under the carried name: below `sublocale M < s: L n` it is `s.h`,
            and a rule declared later gives `s.h.rd`; for the second theorem of a locale's fact,
            `s.g_2.rd` (runs s01 b3, b4).
          - `[waits]` An instance as a fact under which names are given: the entries that another
            package puts behind an instance are named under the instance's name (`rereview_opus.md`
            F2; `rereview_decide_fable.md` 4; `rereview_decide_2_fable.md`; body nk1 of the package).
            `K` of an instance follows the fact under which the instance is itself named: that fact's
            `K` as this point carries it, then the instance's name relative to it. Where the
            declaration finds that fact (below), the context is not asked. The declaration stands
            before the note, so the context cannot read an instance of the same command yet; and
            every command of the locale is to carry one name for one instance. Behind a fact `k` of
            the locale the name is the one that the interpretation binds (`i.k.Base.tg`, and the
            sequence goes on as `i.k.Base.tg.mgp'`). Behind a fact `ha` of the theory it has no
            prefix, as `pe` has none: the entry is under `ha.Base.tg`, and a later instance there is
            `ha.Base.tg.mgp'` beside the interpretation's `i.ha.Base.tg.mgp`.
            - The declaration reads the fact under which an instance is named from the names that the
              record has under the facts after which the arguments seen by its walk are named; so it
              finds it also for an instance that an earlier command named. The time of that table:
              30 ms for the 4,000 instances of 1,000 facts, 0.006 ms for one fact (CPU, at a load of
              9 to 12).
            - `K` of the fact of another package's node is carried where that fact arrives unchanged,
              as its width is, also where the fact is no argument (section 6, "What it writes", the
              point on `K`). So what that package first puts behind the instance where the locale is
              interpreted is named as where the locale has no command: with its rule declared behind
              the locale's command, `ha` handed over in a proof that interprets the locale gives
              `ha.Base.tg.mgp` (nk1 F1, F2). And the instance handed over itself by a later command of
              the locale has the `K` that it has on a theory and in a proof, `ha.Base.tg`, and the
              rule's instance is `ha.Base.tg.dg` (nk1 G1 to G3). Without it the first is
              `i.ha.Base.tg.mgp`, and the second `ha.tg.dg`, since the command then reads `K` from
              its reference.
            - `[waits]` Known (`rereview_decide_2_fable.md`; probes I1, I4 and I5 of
              `rr_probe5_body.ML` and `rr_probe6_body.ML` in `contrib/template_rules/tests/out`). The
              declaration finds the fact under which an instance is named only where its walk has
              seen an argument named after that fact. Where a later command of the locale reaches
              the instance or its entries from a fact handed over itself, and not through the fact
              `ha` of the theory, the context is asked, and gives the name with the prefix.
              - The later command at a fact with the proposition of the entry (`e0: grp a`): in a
                proof that interprets the locale the sequence begins anew behind a new chain rule
                (`ha.Base.tg.mgp` for the second theorem, beside `i.ha.Base.tg.mgp`).
              - The later command at the instance itself, with a rule new at it: in such a proof the
                names under the instance have the prefix (`i.ha.Base.tg.dg'`, `i.ha.Base.tg.grsc`),
                one sequence with the interpretation's `i.ha.Base.tg.dg`; after a block-only
                `interpretation` and the command in the block the theory keeps `i.ha.Base.tg.dg2`.
              - Behind a fact of the locale nothing departs, since there the name that the context
                gives is the name that follows the fact (run zr2 of
                `D/code_review/rereview/decide/p3`). The way round: the fact stated in the locale
                (`lemma (in L) k: "H a" by (rule ha)`) and the command at `k`.
              - Not taken (`mend_further_up.patch` in `contrib/template_rules/tests/out`): the fact
                searched from `K` upwards through all names of the record. The search runs at every
                command, over the whole record (0.1 ms for one fact, 114 ms for all facts of a record
                of 1,000), against step 3 of section 6, by which a command costs by what its walk
                has seen.
            - Not taken (the package up to 2026-12-28 01:35 UTC): only the instances that the
              declaring command's own walk named. For an instance of an earlier command the context
              was asked, and it reads the instance under the interpretation's name. With two commands
              of the locale at a fact of the theory the entry then stood under `ha.Base.tg` and the
              names of the second command under `i.ha.Base.tg`: the sequence began anew
              (`ha.Base.tg.mgp` for the second theorem, nk1 E4), and a rule new in the proof gave
              `i.ha.Base.tg.mgp` where one command or none gives `ha.Base.tg.mgp` (E7). With the entry
              opened by the second command the theory kept `i.ha.Base.tg.mgp2` after a block-only
              `interpretation` (E5), the case that this point excludes for `pe`.
            - Not taken: `K` of an instance always the name that the note binds there; behind a fact
              of the theory that is the name with the prefix, and E5 in every history. Not taken: the
              fact under which an instance is named kept in the record beside its `K`, a field more
              for every join and every declaration, where the names of the record give it.
          - `[waits]` A generated name stays as it is in every context (`impl_decide_left_fable.md` E; run
            ge1 of `D/impl_decide_left/work`). No context reads a fact under a generated name, since no
            fact `K` is bound (section 12 item 2). So the test by which `K` goes through the morphism has
            nothing to ask, and the name is carried as that of a theory's fact handed over inside the
            locale is (`pe`, above). Isabelle carries the instances that the locale's command made under
            the prefix of the interpretation. A rule declared later in a proof that interprets the locale,
            or in a locale below a `sublocale`, gives its instance under the generated name without the
            prefix: `mono_ff.leE` beside `j.mono_ff.leD`, and `mono_ff.leE'` beside `s.mono_ff.leD`, as
            `pe.rd` stands beside `j.pe.R`. `j.mono_ff.leE` is no name. The sequence of names goes on,
            since it goes by the names relative to the fact.
            - It arises only for a fact without a name handed over by the command in a named locale, which
              is a hand-over from ML: a fact reference of the command names a fact, and a literal fact is
              not retrieved in a locale.
            - Not taken: the generated name through `Morphism.binding` always. A fact of the theory
              without a name, handed over inside the locale, would be `j.E` in one proof and `k.E` in
              another, and with two interpretations in one proof the first would decide.
            - Not taken: a test of its own for a generated name (whether the context reads the fact's
              instances under the carried name). That is a look-up per entry at each application of the
              declaration, for a name that only a hand-over from ML gets.
        - What it is for (b1). A full name begins with the theory's name, or with `local` in a proof, so a
          name given under the fact in TA is not found taken in TB or in a proof. TA has `to_add` with `!`,
          the law and `template_instantiation zh`, and `zh.hom_closed` is the additive law; TB declares
          `to_mult [template_chain!]`. By full names `zh.hom_closed` reads the multiplicative law in TB and
          `zh.hom_closed'` is undefined; relative to the fact, `zh.hom_closed` stays and `zh.hom_closed'` is
          the new one, bound in TB. The same after `note zh [apply_templates]` in a
          proof. It is what his word of 2026-12-25 12:41:50 below needs: the sequence of a fact goes on over
          its later walks.
        - Known with it: two theories that do not import each other and each give a fact a further instance
          of one rule give the same name (`zh.hom_closed'` in TB and in TC). A theory that imports both
          begins without an error; the short form reads the later import's,
          `TB.zh.hom_closed'` and `TC.zh.hom_closed'` each its own. At a fact of a named locale the two are
          one name in the locale, and a later theory-level `interpretation` in a theory that imports both
          fails with Isabelle's "Duplicate fact declaration" (above, at the binding).
        - His point 1 of 2026-12-25 11:03:03 (at theory level a name bound by an earlier statement gets the next name)
          stays. It acts for two blocks with an assumption of the same name (above), and for two facts of
          one base name from two theories whose instances are bound in a third theory (above, at the
          binding).
      - The sequence of names: `leD`, `leD'`, `leD'1`, `leD'2`, `leD'3`, …; no second prime. (`leD'1` is an identifier:
        `Symbol.is_letdig`, `symbol.ML` 413.)
      - The prime stands on the last segment (`sh.leD'`). The instance made first keeps the plain name (below). An
        instance that arrives again is known by the record of step 10 and binds nothing.
      - An example in ordinary Isar text, the parts of one theorem through a chain:
        `have sh [apply_templates]: "strict_mono p ∧ strict_mono q"` gives `sh.leD` for p and `sh.leD'` for q
        (p1 P2, P2″). Parts at a rule itself share one fact, `h.leD(1)`, `h.leD(2)` (P1).
      - Cost: one look whether the full name is a fact, 0.1–0.8 µs per instance.
      - `[owner]` The names of chain rules are not recorded. With or without a chain, an instance is named after
        the fact and the template rule that made it directly, `h.T.concept.t`, short `h.t`; names that are the
        same are deconflicted (the names `t`, `t'`, `t'1`, …). 2026-12-25 12:20:25:
        「首先 chain 的 names 不要记录。无论有没有 chain，有几个 parameters，作用出来的始终叫 h.T.concept.t 简写 h.t 如果有重名就
        deconflict」「这里的 template 始终是最后直接生成此 fact 的最终 template」.
        So every argument carries one fact's name: a fact of the user its own, an instance the one in its own
        name. An instance through the chain rule `to_mono` is `sf.leD`, and two chains that reach one rule from
        one fact give the same name, told apart as `t`, `t'`, `t'1`, …, unless a qualifier is given (below).
        These names under the walk (`bfs_activation2_fable.md`; stand-in `bfs_activation/emul_c.ML`, run c1 on
        the stock tree):
        - `[owner]` The plain name goes to the instance made first, which under the walk is the one nearest the
          fact; the sequence of names follows the order of making (levels in order; within a level the order of
          the walk, section 6; at one argument the rules in the order of declaration). 2026-12-25 12:41:50:「确认」; for the
          order within a level, 2026-12-25 16:02:49:「2. 接受」.
        - `[owner]` The sequence of names of a fact goes on over its later walks: the record keeps, with each fact
          handed over, the names given under it. 2026-12-25 12:41:50:「确认」. Without it, when the limit is raised and `h`
          handed over again, `h.leD` is replaced by an instance five levels down (c1 T2′).
        - `[owner]` The order of binding: the instances at the fact itself are bound last, so that among rules whose
          names end alike the short form `hf.foo` reads the instance at `hf` itself whenever there is one
          (`naming_methods_fable.md` §5, run s1 S5). 2026-12-25 10:40:12:「维持完全照标准，存的先后和链的限定段按它定的」
          (of this message the order of binding stands; for the chain segments his word of 12:20:25 above stands).
          `[waits]` The way under the walk: names are bound when the walk ends, those farther from the fact
          handed over first: the deeper levels first; within a level those reached through more hand-ons at
          distance 0 first (counted from the node through which the way entered that level); among these in
          the order of making (c1 S1; `standin_findings_fable.md` A 5, A 6; `standin_2_findings_fable.md`
          C 4).
          So the instances at the fact itself are bound last also where a rule with `!` brings instances
          into its level, and what a rule with `!` hands on is opened after the node's own rules, so that
          the plain name goes to the instance nearest the fact (section 6, `hand_over_chain`).
        - A name of the sequence reads the same instance at every limit that reaches it (c1 T1); what moves it is a
          rule declared earlier, the order of two declarations, or a declaration that changes which of two
          arguments of one level has the smaller estimate (section 6; accepted 2026-12-25 16:02:49).
          `[waits]` Also the order of two imports, where the parents reached one argument from different
          facts: the name is that of the first import that opened it (ruling R27, 4.1 step 10).
        - How often a later name of the sequence is needed: by all but the first instance of each rule under one
          fact. At the limit 64 (the default is 100): 0 of 3 and 0 of 7 through chain rules in a row; 42 of 66 in a
          hierarchy of 5 levels with two chain rules per level; 62 of 64 in a recursion back to a rule (run
          c1, a stand-in without the loop detection; with it a rule that fits its own instance and makes it
          larger gives one round, `impl_decide_2b_fable.md` A 2).
        - To be seen by him (section 12 item 18): a fact that a walk had opened and that is stated later under its own name
          `k` gives no `k.leD`: its law exists as `h.leD'` (c1 T4).
          `[waits]` With it (ruling R31; the runs of `D/review_1/defense_names-exposure-4`): a chain rule
          declared later, for example in an import, can make an earlier fact reach `k`'s proposition first.
          Then `k.R`, which read the law before, is "Undefined fact", and the law stands under the earlier
          fact's name. `interpret k:` does the same after a new `sublocale`. Binding the first layer again
          under `k` would not cover the laws that come through a chain rule, and he refused a name bound
          later (2026-12-25 11:35:11, below). The instance is active for `simp` whichever name it has, and `R[OF k]` is
          the form that does not depend on what was declared or stated before. The documentation says it in
          one sentence: an instance is named after the first fact through which it was made, and a fact
          whose proposition was reached before gets no names of its own.
      - `[owner]` Chain rules and their qualifiers (`chain_names_fable.md`; stand-in `chain_names/emul_d.ML`, runs
        d1–d3, e1, l1). 2026-12-25 12:59:51, 13:07:59, 13:11:15 and 13:29:38:
        - The name is `h.q₁.….qₙ.thy.t` (his `h.chain1.chain2.thy.template`). A chain rule on the way from the
          fact gives a segment only where its author gave it a qualifier; its lemma name is never taken by itself.
          「于是命名变回 h.chain1.chain2.thy.template」「应该只在给了 qualifier 的时候再取，不给的话不应该自动用 the chain lemma 的名字」.
        - The qualifier is given by the name argument of `template_chain` (`to_add [template_chain add …]`).
          2026-12-26 09:02:38:「赞同 qualifier 写在 template_chain」. The name argument has one meaning at
          `template_chain` and at `apply_templates` (below): the segment under which the theorem enters as an
          argument (at a fact of the user it takes the place of the fact's name).
          The chain rule's own instance does not carry its qualifier (`rf.to_add`); what comes through it does.
        - A qualifier that was given is a mandatory segment (2026-12-25 13:29:38):「确认第 2 点按"不能省"定」.
          `thy` is optional (2026-12-25 13:00:19:「chain1 chain2 thy 这些都是 optional」, which stands for `thy`).
          With the qualifier optional `rf.hom_mult` reads the additive law where `to_mult` is declared first,
          and `rf.add.hom_mult` is undefined, since an optional segment can be left out only together with all
          optional segments to its left (e1 E2o; `name_space.ML` 160–183). A mandatory qualifier is what a
          locale's is, and costs less at depth (d3).
        - The author of a chain rule gives a qualifier only where chains must be told apart: with one chain the
          name is `h.t`. A ring homomorphism gives two monoid homomorphisms; with one word at one of the two
          chain rules their laws are `rf.hom_mult` and `rf.add.hom_mult`, in either order of declaration (E1,
          E1′); Isabelle's `sublocale … < add: …` gives the same names (l1 L2).
        - Names `t'`, `t'1`, … still arise where chain rules into one predicate have one qualifier or none, and
          where a chain rule meets its own instance.
      - The hook on indexed facts hands over the theorems of one fact at a call, not those of one command
        (`proof_context.ML` 1541–1556).
      - How often parts through a chain occur (`long_name_clashes_opus.md`; a
        script over HOL-Algebra, HOL/New_Algebra, the rest of `src/HOL` and the AFP, with every lemma of a structure
        predicate taken as a template rule and every entailment between such predicates as a chain; upper bounds):
        of 12,522 stated facts at which an application would happen, 11 have two or more parts of one structure
        predicate with a chain behind it (HOL-Algebra 1 of 1,164: `Ideal_Product.thy` 456); 2 statements bind one
        name twice at such facts.
      - One Isar statement that binds a name twice (`have hf …: "mono f" and hf …: "mono g"`) is two applications,
        so the second replaces, and `hf.leD` is the instance at the fact that `hf` reads (p4 P13).
      - Known with it: a name of the sequence can be a rule's own (rules `leD` and `leD'`, p1 P11); after `sh` is
        bound again to a fact with fewer parts, `sh.leD'` reads the earlier statement's instance (p1 P7′).
    - Cost per instance (stand-in, stock tree, load 8–9): `RS` and an unnamed note 5.9–9.3 µs; this rule 27–42 µs at
      a fact (6–14 µs per optional segment).
    - Where a short form written in a text comes to read another theorem under the standard: a rule that ends
      alike and fits the same facts declared later, in the theory or a later import (the order of two imports
      decides); the locale's fact above; `[waits]` a fact with the same base name in another theory whose
      instance is bound later (`fa.R` then reads the instance bound last, which need not be that of the fact
      that `fa` reads; above, at the binding). The full names do not, and Sledgehammer prints the qualified
      names for every instance in a clash.
    `[owner]` Where Minilang hands a fact over without a name, it gives the fact one, by the algorithm further below
    (approved 2026-12-25 11:35:11); the change is made by a Fable agent and goes through code review. 2026-12-25 10:51:38, on
    the two kinds that `names_handed_over_opus.md` found (facts at INIT that the text left unnamed; the `if`
    assumptions of HAVE):「没名字的话要启名，交给 a Fable agent 做，起名算法需要我批准。做完后走代码评审」.
    What the second check found (`names_handed_over2_opus.md`, runs p1, p2 in `names_handed_over2/`): for the `if`
    assumptions of HAVE a name always exists (`that(i)`, the binding written beside it, AoA's `premise<i>`) and
    never reaches the attribute, because `hand_over` is given the context's raw assumptions (`proof.ML` 3636); an
    unnamed `assumes` or `if` of the statement is bound as `assms(i)` or `that(i)`, listed by INIT, and arrives
    without a name, because INIT reads the index by proposition, which holds the copy without a hint; a fact that
    the enclosing proof left unnamed, and an unnamed assumption of a `context`, have no name anywhere.
    Names for arguments without one (`generated_names_fable.md`; stand-in `emul_g.ML`, runs g1–g3 in
    `generated_names/` on the stock tree):
    - `[owner]` An argument always has a name: where it has none, one is generated, and a name that arrives later
      is not bound. 2026-12-25 11:35:11:
      「我的建议是 argument 始终就是有名字的，没有名字的话就生成一个。就不用补绑了」.
      The name of an argument is a name the caller gives (the name argument below, or a binding through ML), else
      the name read from the theorem's name hint (`K` below), else the generated name.
      `[owner]` A generated name made from a digest of the proposition (`unnamed_8ee84d6f`) is not taken, as
      unreadable. The direction he names for the algorithm: the name put together from the expression (`mono_f`),
      with an index where the expression is too long (`mono_f_1`, `mono_f_2`). 2026-12-25 15:52:22:
      「我认为需要更睿智的方法，unnamed_8ee84d6f.leD 实在是不可读。也许我们根据表达式去拼：
      mono_f 就很好，如果表达公太长就 mono_f_1, mono_f_2 之类的表达式跟 index 结合起来你觉得如何？顺着这个方向 run a Fable agent 想一想？」.
      `[owner]` The direction of the algorithm is agreed: the name is the proposition itself, symbol by symbol,
      joined by `_`. A name is to get its number much earlier than the report has it: at about 20 characters at
      most. 2026-12-26 02:10:49:「方向同意」
      「但会不会还是太长了？`group_hom_hd_tl_fst_Pair_Cons_G2_Cons_1` 这都快 40 个字符了，我希望最多20个字符左右就要加序号了」.
      His idea for what makes the name when not all fits, 2026-12-26 02:10:49:
      「取名时也许可以跳过一些 constants 至少取到一些 fixed variables 是否可以更有效？」.
      `[owner]` The number stands only from the second proposition that gets a shortened name: the first has
      none. The figure of the bound and which constants are left out are B3's to decide. 2026-12-26 03:26:40, on
      the first three points of `short_names_fable.md` §5 (the figure; the form of a
      shortened name; the number):「1. 交给你自决」「2. 交给你自决」「3. 第二条起才带」.
      `[waits]` Decided by the report, his to overrule (its §5): characters are counted as
      printed; a symbol is never cut; the first symbol always stands whole.
      B3 takes 24 characters (at 24 against 20: 25 names that are the first symbol alone against 69, 39 sharing
      facts against 47, `subgroup_J_add_monoid_R` whole) and "as many constants left out as needed" (against
      every constant left out, at 20 characters: 47 sharing against 51, and a fact about constants keeps them).
      The bound and the shortening (`short_names_fable.md`; stand-in `short_names/emul_r.ML` with
      `expr_name.ML`, runs s1, t4, r4 on the stock tree; collections a3, n3, the same facts as a1, n1 below, with
      the names written by ML and compared with the scripts' on all 49,020; the report took 20 characters and a
      number at every shortened name, so its examples and figures below are at 20 and with `_1`):
      - At most 24 characters, counted as Isabelle prints them (`Symbol.length`: a Greek letter is one): the whole
        name stands.
      - More: the name is shortened. Constants are left out, the last one first and the first symbol of the name
        never, until what is left is at most 24 characters; if it is longer even with all of them out, the
        leading symbols that fit are taken. A symbol is never cut and the first symbol always stands whole, so
        `normal_subgroup H G (⋅) 𝟭` gives `normal_subgroup_H_G`. The order of the term is kept.
      - The first proposition of the context that gets a shortened name has it without a number; each further
        proposition with the same shortened name gets `_2`, `_3`, …, in the order in which each first made an
        instance. The record keeps the name with the fact and, per shortened name, how many are given.
      - Known with the number from the second: a shortened name can have the text of a whole name of its proof,
        and then the later replaces the earlier by the decided rules (at 20 characters 2 of the 670 structure
        facts, 21 of all 12,255).
      - Examples as the report has them: `subgroup J (add_monoid R)` gives `subgroup_J_R_1`;
        `group_hom (G⦇carrier := I⦈) H h` gives `group_hom_I_G_H_h_1`; `x + y + n = n + (y + x)` gives
        `eq_plus_x_y_n_n_y_x_1`; his example
        (`Exact_Sequence.thy` 110) gives `group_hom_G2_G1_f_G2_1`; `group_epimorphism (galois_restriction K E F) …`
        gives `group_epimorphism_K_1`; `Partial_Order source.ideals (⊆)` gives `Partial_Order_1`.
      - How often, of the 670 unnamed structure facts of the two libraries: 151 keep their whole name (HOL-Algebra
        138 of 349, New_Algebra 13 of 321); 519 get a number (77.5 %), 495 of them `_1`; 47 share their shortened
        name with another proposition of their proof (7.0 %: HOL-Algebra 6, New_Algebra 41), against 77 with the
        leading symbols alone; 69 are the first symbol alone (19 of them a first symbol of more than 20
        characters; the longest name 28). Over all 12,255 unnamed propositions, upper bounds: 78.2 % numbered,
        11.3 % sharing.
      - At other bounds (structure facts numbered / sharing / first symbol alone): 16: 584 / 65 / 181; 24: 479 /
        39 / 25; 28: 408 / 35 / 7; 40: 286 / 29 / 0; 64: 132 / 0 / 0.
      - New_Algebra shares most because its long symbols are the variables themselves (the locale parameters
        `composition`, `unit`, `addition`): 27 of the 47 are `Module R (+) (⋅) 𝟬 𝟭 …` and `Vector_Space R …` over
        one ring, `Module_R_addition_1`, `_2`, `_3`.
      - Weighed and not taken (sharing structure facts at 20): the leading symbols that fit (77); by depth (104);
        variables first (91); every constant after the first symbol left out (51; 96 names are the first symbol
        alone, and a fact about constants loses them: `ring (RDirProd_list [])` gives `ring_1`); each variable
        once (63); symbols chosen by what tells the propositions of a proof apart (the name of one fact would
        change when another is added).
      - Stability: a whole name as below. A shortened name moves when a fact with the same shortened name is
        inserted before it, and then reads another theorem with no error at the name (s1 N7, N7′, run with a
        number at every shortened name; with the number from the second the first shortened name, which has no
        number, moves the same way, `short_names_fable.md` §3.3); it does not change with a constant that was
        left out.
      - Cost: the walk 2.2–4.0 µs per name; the folding of abbreviations stays the whole cost (below).
      - At 24 characters and with the number from the second (the report's `examples.txt`): `subgroup_J_add_monoid_R`
        and `ring_carrier_update_K_R` whole; his example `group_hom_G2_G1_f_G2_G1`; `group_epimorphism_K_E_F`;
        `finite_subfield_tower_F`; `Subgroup_R_R_addition`. Of the 670 structure facts 20 then carry a number.
      `[waits]` The rest of the algorithm (`readable_names_fable.md`; stand-in `readable_names/emul_r.ML`
      with `expr_name.ML`, runs r1–r3, t1–t3 on the stock tree; collections a1, n1 of every fact that became `this`
      in HOL-Algebra and HOL/New_Algebra, loaded from source; its figures 16 and 8 are replaced by the above):
      - A name is generated only where an instance of a rule that has a name is about to be bound and its argument
        has none, by the package, in one place, for every caller.
      - It is the proposition of the argument as it was handed over, symbol by symbol, the head of an application
        before its arguments, joined by `_`: `mono f` gives `mono_f`, `subgroup N G` gives `subgroup_N_G`,
        `x ∈ carrier G` gives `member_x_carrier_G`, `x + y = y + x` gives `eq_plus_x_y_plus_y_x`.
      - Abbreviations are folded first, as the context prints (`Proof_Context.contract_abbrevs`): `mono` is an
        abbreviation, and without folding `mono f` gives `monotone_on_top_less_eq_less_eq_f` (run t1). Folding
        changes 47 % of the names of unnamed stated facts in HOL-Algebra and 67 % in New_Algebra.
      - A symbol is written by its name, not its notation: a constant by the last segment of its name (`member`,
        `eq`; `Trueprop` left out); a constant of the context (`local.…`, as `interpret p:` or a locale's
        `sublocale additive:` gives) with its prefix (`p_tw`, `additive_inverse`); a free variable as the context
        prints it; a schematic variable without its index; a bound variable by the name of its abstraction; types,
        sorts and the abstraction itself nothing; what is no identifier through `Name.desymbolize`.
        Through the printed notation `x + y = y + x` would be `x_y_y_x` (the operators drop out).
      - The name takes the place of `K`, one mandatory segment, and binds no fact `K`.
      - Two propositions of one proof with equal whole names: 104 of 12,255, none among the structure facts; the
        later replaces, by the decided rules.
      - Stability of a whole name: it changes only with the fact's own text, a renamed constant, or an
        abbreviation added or removed, and the citing place then gets "Undefined fact"; text inserted elsewhere,
        the order of imports and another process change nothing. `show_abbrevs = false` stops the folding and so
        changes names (read, not run).
      - Cost per name: the folding about 100 µs on stock (82–137 in the later run) and 15–18 µs on a tree with the
        feature `fast_abbrev_printing`; paid once per unnamed argument that makes an instance (all structure
        theorems of HOL-Algebra: 42 ms).
      - It follows Sledgehammer's own nickname for a fact without a name (`crude_printed_term`,
        `sledgehammer_mash.ML` 771–800, which cuts after a number of symbols).
      - For him in it: Greek letters and subscripts kept as Isabelle symbols (`mono_\<phi>`) or in ASCII; numerals
        (a numeral is `numeral_Bit0_One` in the term and needs a clause that knows HOL: at 20 characters with a
        number at every shortened name `x ≤ 2` gives `less_eq_x_numeral_1`, which reads like the numeral 1; at
        24, `less_eq_x_numeral_Bit0_1`, `short_names/t4.out`); that the fact itself gets no name
        `mono_f`. The package has, in these three places (`impl_decide_2d_fable.md` E 3; the body gn1,
        N): Greek letters and subscripts kept as Isabelle symbols (`mono_\<phi>`, `mono_f\<^sub>1`); a
        numeral by its constants (`less_eq_x_numeral_Bit0` for `x ≤ 2`); no fact `K` bound.
      Known of generated names (`generated_names2_fable.md`, `generated_names_fable.md`; runs g2, g3, h1):
      - An instance is bound once, under the name its argument has then. A fact named after it first arrived
        never names its instance (`have "mono f"`, `note hf = this`: `hf.leD` is undefined, run h1 G2; an unnamed
        `assumes` under the hook, G3); a name written at a later application is ignored (G4).
      - A name made from the order (a counter) moves with every unnamed fact stated before it, with no error at the
        name (run g2 C2); a fixed word (`this.leD`) loses the earlier instance at each later one (run g2 H1).
      - In HOL-Algebra, of the facts stated 1228 have a name and 3038 have none (a grep of line starts); a named
        note costs three to five times an unnamed one (run g3).
    - `[owner]` The name argument: `apply_templates K`, `apply_templates? K`. 2026-12-25 11:35:11:
      「赞同 apply_templates K」. `K` takes the place of the name read from the
      theorem and binds no fact `K` (run g1 N1–N4: `have [apply_templates K]: "mono f"` gives `K.leD`). A space is
      needed after `?`: `?K` is read as a schematic variable (run g1b N2′). It is for one theorem.
      `[waits]` It is read as a binding, with its position (`Parse.binding`; `code_review/ruling.md` C22).
      `[waits]` With `(limit N)` the name comes last: `apply_templates? (limit 700) K` (section 6).
    - `[waits]` For an entry of concept's table, which has no name hint, the package reads the name from the
      fact the entry came from, which concept gives with it through `hand_on` (section 5;
      `concept_integration_fable.md` §4, in place of "concept passes the name of the fact").
    - `[owner]` Minilang's naming algorithm, and the facts it names appear in the list shown to the agent, each
      once. 2026-12-25 11:35:11:「赞同 Minilang 的起名算法」「要出现在给 agent 看的列表里，且不会重复对吗？」.
      What the run shows of the list (`generated_names2_fable.md` section 1, run a1 on `Concept_Base`):
      - At the start AoA's automatic Intro (Minilang's INTRO, `Subgoal.focus_prems`, `proof.ML` 1715) names the
        premises of the goal `premise<i>`; the facts of the algorithm are others, those already in the context
        at INIT, which AoA sends once in the list `premises:`.
      - With the algorithm: an unnamed `assumes` stays listed once as `assms(2)`; a fact that had no name is listed
        once under its new name (`premise0: P m`, `premise1: P 6`, `premise2: P 5`); by-products that are no
        statements (`d ≡ a + 1` of `define`, the rule of `obtain`) get no name and are not listed.
      - The made-up names take their numbers first and from the same counter as Intro, which then goes on
        (`premise3`); else Intro makes `premise0` again and the listed name reads another fact (a1 case 6).
      - One repetition exists today and stays: a premise of the goal that repeats a fact of the context gets its
        own `premise<i>` at the Intro step while the fact stays in the list (today `h: P 1` and `premise0: P 1`,
        a1 case 3; with the algorithm `premise2: P 5` and `premise3: P 5`, case 4). The look-up of
        `Agent/agent.ML` 742–752 is among the names the agent gave, not among the facts of the context.
        `[owner]` Nothing is wrong there, so nothing is changed. 2026-12-25 12:16:03:「Minilang 这边没有任何问题」.
      - The order of the made-up names is that of INIT's index, the order of the propositions as terms, not of the
        text (`facts.ML` 257–259).
      - `[open]` for him: plain Minilang prints an unnamed `if` of HAVE nowhere today (`proof.ML` 3680); to appear,
        the block prints it as `that(i)`.
      The algorithm (`generated_names_fable.md` section 4). INIT, for each theorem it hands over: (1) it
      carries a name hint and the context still reads that name as this theorem: as today; (2) else a named fact
      that INIT already lists holds its proposition as its i-th theorem: that fact's theorem is handed over in its
      place (`assms(2)`, `that(2)`, the earlier name of a fact stated again); (3) else no name exists: the fact is
      noted under a made-up name, the driver's own (Minilang's `fact<j>`, AoA's `premise<i>`), and then handed over
      (`[owner]` 2026-12-25 15:06:23:「6. 确认」).
      The `if` assumptions of HAVE are handed over as the facts Isar bound in the block: under the binding written,
      else as `that(i)`.
    - `[owner]` Parts that concept hands over under the name of one fact: one fact `K.R(1)`, `K.R(2)`, as the parts
      the dest rules give, not a batch with primes. 2026-12-25 12:04:26:「赞同第一种」.
      `[waits]` How, with each entry of concept a node of the walk (`reconcile_fable.md` §6 item 3, not run): for
      the name, the entries that one step of concept puts for one fact count as the parts of one argument; their
      instances at one rule are bound as one fact, in the order handed on, which the binding at the end of the
      walk makes possible. How concept hands them over is `hand_on` (section 5, `concept_integration_fable.md`
      §4): once per entry inside `with_origin`, each call giving the fact they came from; the instances that
      theorems handed on under one fact give at one rule, within one walk, are one fact, in the order handed
      on (ruling R32). `hand_on` notes with each argument its place in the order handed on, and the binding at
      the end of the walk sorts the instances of one name by that place. So `K.R(1)` belongs to the entry that
      concept gives first; it does not change with unrelated rules, and is the same whether `R` was declared
      before or after the fact. As with the parts that dest rules give, the number counts only the entries at
      which `R` gives an instance. The order of making stays the rule for the sequence `t`, `t'`, `t'1`, ….
      `[waits]` Entries handed on with different qualifiers (section 5, `hand_on`) have different names, so
      they are not the parts of one fact: `K.add.R` beside `K.R`, each with its own numbers
      (`equal_propositions_fable.md`).
    What stands of the earlier naming reports (`name_conflicts3_fable.md`, `name_conflicts2_fable.md`,
    `instance_names_fable.md`):
    - `[owner]` The i-th theorem of a fact handed over gives `K_i` (`Thm_Name.short`: `two(2)` gives `two_2.leD`).
      2026-12-25 08:35:54:「赞同」; 2026-12-25 05:05:33:「此时可以处理呀，例如绑定为 K1.xxx K2.xxx 不行吗？」.
      Likewise a rule `rules(2)` gives the last segment `rules_2`.
    - `K` is the name under which the context reads the fact handed over; it is a mandatory segment, so the rule's
      name alone still denotes the rule. From the name hint `(N, i)` of the theorem: the shortest end of `N`
      under which the context reads a fact that has this theorem (by its proposition). `N` is taken at its
      dots and its ends are tried from the base name to `N` itself (`h`, `base.h`, `Lib.base.h`). `K` is then
      the shortest name of the fact that the end found, E, denotes:
      `Name_Space.extern_shortest ctxt space (Facts.intern facts E)`. Where no
      end reads it, `K` is `N` without the context's prefix: the prefix of the naming in which the
      command whose walk runs binds an instance, where `N` begins with it (in a named locale and in a
      block of a concept the theory's name with the segment of the locale or of the block), else a first
      segment `local` or the name of the context's theory ("The prefix of the command's naming", below).
      `[waits]` (`standin_findings_fable.md` A 1, B 13; run p1 of
      `D/joined_standin/decide`; for the last step from E to `K`, `review_2/ruling.md` S13; names-6; runs
      v1–v3 of `D/review_2/defense_names-6`.) An ML caller may
      pass a binding in its place, and a registering ML caller a binding in place of the rule's last segment;
      an empty binding there means no name (`[waits]`, section 8).
      - A user gets `h.R` in the locale, `base.h.R` outside it, `i.h.R` after `interpretation i:`. A fact
        behind a later one of its name gets the longer name (`TA.fa.R`). Where a shorter end reads another
        fact with the same proposition, `K` is that fact's name.
      - `[waits]` The prefix of the command's naming (`impl_decide_sat5_fable.md` 4; body ne1 of the
        package). An instance that the running walk has made is not bound while its list runs, and its
        hint is the full name that the questions give at that moment (4.1 step 9). With that prefix taken
        off, it is read under the name by which the context will read it, and an entry that concept puts
        for it in that walk stands under that name in every context.
        - What a user gets, with `tg: H x ⟹ gr x` handed to the second package by its list, that
          package's rule `gr x ⟹ grp x`, a rule `mgp` at `grp` and the command saturated at `h: H a`. The
          instance at the entry is `N.h.Base.tg.Base.mgp` on a theory `N`, `N.L.h.Base.tg.Base.mgp` in a
          named locale `L`, `N.i.h.Base.tg.Base.mgp` under an interpretation `i` of it, and
          `N.C.kk.Base.tg.Base.mgp` in a block of a concept `C` (emulated).
        - Not taken: the theory's name alone taken off. The segment of the locale or of the block then
          stood twice (`N.L.L.h.Base.tg.Base.mgp`, `N.i.L.h.Base.tg.Base.mgp`,
          `N.C.C.kk.Base.tg.Base.mgp`), and a rule declared later on the theory was bound as
          `N4.L.h.Base.tg.N4.mgp3` beside the theory's instance `N4.h.Base.tg`
          (`impl_decide_left_2_fable.md`, "Noticed, not decided").
        - Known: an instance that `interpret` in a proof gives and that the morphism has changed keeps
          the locale's hint, since Isabelle keeps the hint in a local note (`Proof_Context.note_thms`,
          read, not run); an entry below it stands under the locale's name of the fact.
      - Why the last step: every instance is bound as `K.[thy].t`, with an optional segment in the middle,
        and an end of a name drops segments from the left only. With the end itself as `K`, an instance
        handed over by its own name (`template_instantiation pe.r1`, the way one layer deeper of section 6)
        gets `K` = `pe.Lib.r1`: its instance is `pe.Lib.r1.qv`, and `pe.r1.qv` is undefined. With the
        last step `pe.r1.qv`, in a proof `hf.r1.qv`, in a locale `h.r1.qv`, outside it `base.h.r1.qv`,
        after an interpretation `i.h.r1.qv`; below `sublocale M < s?: base k` and `interpretation j: M e`,
        `j.h` gives `j.h.r1`. An optional prefix that stands first was read by the ends already.
      - Known with it: `K` is the shortest name that reads the fact, not the text written. After
        `template_instantiation pe.Lib.r1` the instance is `pe.r1.qv`, and `pe.Lib.r1.qv` is undefined;
        likewise `j.s.h` gives `j.h.r1`. Where `pe.r1` reads another rule's instance, `K` keeps the
        segment (`pe.Lib.r1`).
      - `Name_Space.extern_shortest` is wrong for `N` and right for the entry that the context reads. It
        prints the entry that it is given, and for a fact of a
        locale the entry that `N` names is the exported theorem, while inside the locale the fact is another
        entry (`local.h`). Applied to `N` it gives `b2.g` in the locale's own theory and, through the
        fallback, `Lib.base.h` in a
        later one; the instances are then `…b2.g.R` and `…Lib.base.h.R`, and `h.R`, `L.h.R`, `i.h.R` are
        undefined (p1: `i.h.r1 reads Undefined fact`, `g.r1 reads Undefined fact`; with the shortest end,
        `i.h.r1 reads Q e` and in `base` `h.r1 reads Q n`). So the ends find the entry, and Isabelle
        prints its name.
      - `[waits]` `K` is read for a fact that the record does not have (`standin_3_findings_fable.md` A).
        Where the record has the fact handed over as an argument, the name recorded with it holds: not the
        name under which the context reads the fact now, and not a name that a caller gives at this
        hand-over (a name that arrives later is not bound, his 2026-12-25 11:35:11; run h1 G4). So a fact
        whose proposition was reached before gets no names of its own (ruling R31).
      - `[waits]` A fact first handed over without a name gets no other name later
        (`impl_decide_2d_fable.md` A 2; run gn1 P3 on the package). The record has the fact from its
        first hand-over, without a name; its generated name is made when the first instance of a rule
        with a name is about to be bound under it. A name under which the fact comes again (a `note`,
        the name argument, a binding from ML) is not taken, whether an instance was made before or not.
        It is his sentence of 2026-12-25 11:35:11 (above, "An argument always has a name"): an argument
        always has a name, the generated one where it has none, and a name that arrives later is not
        bound; the generated name is only made late, since it costs. So the name does not say whether
        the rule or the first hand-over came first: `have [apply_templates?]: "SM f"`, `note hs = this`,
        a rule `to_mono` declared then and `note hs [apply_templates]` give `SM_f.to_mono`, and
        `hs.to_mono` is undefined, as with the rule declared before the `have`.
        Not taken: the later name where no instance was made before it came. One text would give
        `hs.to_mono` or `SM_f.to_mono` by the place of one declaration.
      - The fact reference as written is not taken: only the command has one; the attribute and the hooks
        see a theorem.
      - Not checked: the cost (at most one look-up per segment of `N`); generated names; a block of a
        concept.
      `[owner]` The command `template_instantiation K[…]` names its instances after `K`, the name read before
      the attributes in its brackets act: `idh[of_concept _]` gives `idh.R` (`monoid.idh.R` after the
      block), `foo[OF h]` gives `foo.R`, `two(2)[of x]` gives `two_2.R`. A second argument made of the same
      fact (`foo[OF h2]`) gets the next name of the sequence, `foo.R'`; who wants another name states the
      fact first (`lemmas foo_h = foo[OF h]`). 2026-12-26 15:30:49:「3. 确认」 (3: this).
      `[waits]` In detail (`review_decide_applying_fable.md` R15; run n1 of
      `D/review_1/decide_applying`, on a stand-in command that notes through `Specification.theorems`): the
      command reads `K` from each theorem that the fact reference names, and from there by the rule above
      (the hint `(N, i)`, `K_i`).
      - `lemmas laws = pa pb` and then `template_instantiation laws` give `laws_1.R`, `laws_2.R`.
      - A note puts its own name on a theorem, so this is the name under which the fact was bound: after
        `lemmas g = foo`, `g[OF h]` gives `g.R`.
      - The attribute cannot do this: it sees the theorem after the brackets, and a derived theorem carries no
        name hint (below). Its name argument stands for that (`apply_templates K`).
      - A literal fact at theory level is "Failed to retrieve literal fact", so the command's facts are
        named references in practice.
    - The instance is bound in the root naming of the context: in a proof context by `Proof_Context.note_thms`, in a
      theory under `Sign.local_path` followed by `Sign.restore_naming` (as `axclass.ML` 233–243 does).
      So a locale's fact gives `ax.leD`, and a lemma of a concept's block `mono_blk.leD` inside the block and
      `monoid.mono_blk.leD` after it; the concept's segment does not come twice (run e4 Q3; the owner, 2026-12-25
      05:07:07:「我觉得出错就是出错在这里。concept 那段出现两次是一个 bug 我相信你能找到正确的优雅的方式去解决」).
      `[waits]` By the command the lemma of the block is handed over as `mono_blk[of_concept _]` (section 6,
      the command in a block of a concept); by its plain name it is the stored form with the block's premise,
      which R1 refuses.
    - `[owner]` The instances that the parts of one argument give at one rule are one fact, in the order of the parts
      (`h.leD(1)`, `h.leD(2)`); the names `h.leD`, `h.leD'`, `h.leD'1`, … are for the instances that one rule
      gives at different arguments under one fact. Whether the parts share one fact was left to B3, 2026-12-25
      08:38:37:「12. 交给你自决」; B3 took one fact.
      `[waits]` What the way of fitting gives at a part is among the parts (section 8).
    - `[owner]` The cases of `name_conflicts2_fable.md` section 6 that a user might not expect are accepted.
      2026-12-25 08:38:37:「13. 好」. Of its eight cases two do not arise under his later decisions (the rule's full
      name at a clash, 10:23:04; chains, 12:20:25; both 2026-12-25). Those that arise under the name bound once as `K.R`:
      `note K [apply_templates] = f` gives `f.foo` only; `K` bound again to a fact that fits no rule leaves `K.foo`
      reading the old instance; an optional interpretation prefix at theory level; `h.leD(2)` counts among the parts
      that fit; a rule whose last segment is on Sledgehammer's list of refused suffixes gives instances that
      Sledgehammer does not offer; a full name that coincides with a fact bound through an interpretation prefix.
    - `[owner]` A conflict that follows from names the user chose alike himself, and that he can foresee, is
      acceptable; what a user would find unexpected is to be designed away. 2026-12-25 05:04:49:
      「如果是 interpretation 或者别的用户自己命名，用户自己能知道会命名冲突的话，可接受。关键看有没有别的，用户可能觉得 unexpected 的」.
      So of `assumes hf` then `interpret hf:`, where the locale's `hf.leD` hides the instance, 2026-12-25 05:51:10:「可接受」.
    - How an attribute knows a name: Isabelle puts the name on the theorem before the attributes of a fact run
      (`Proof_Context.note_thms`, `proof_context.ML` 1573–1582; `Global_Theory.apply_facts`, `global_theory.ML` 318–333),
      and it is read with `Thm.get_name_hint`, as the simplifier does for its trace. It is put only where the theorem has
      none (`global_theory.ML` 265), so `note K [apply_templates] = f_hom` shows `f_hom`. Run: `lemma foo [template …]`
      shows `T.foo` to `template` (`trigger_fable.md` E0; `name_conflicts_fable.md` c2). A derived theorem (`[OF]`,
      `[of]`, `[where]`, `[symmetric]`, `[THEN]`) carries no name hint (run).
    - `[owner]` Where the rule has no name the instance may go without one, and no warning is given.
      2026-12-25 05:21:50:「如果模板没有名字的话，可以不给 instance 绑名」; 11:07:31:「同意」.
    - What the names give (`instance_names_fable.md`, run on the shared tree): a found proof cites `hf.hom_mult` (a
      literal fact does not read back where two instances print alike at different types); `find_theorems` and a
      lookup by name get the instance with no change on their side, and so does auto_sledgehammer's fast MePo (read,
      not run). MePo ranks it as it ranks the unnamed note. The names show in listings of local facts: Minilang's
      INIT and AoA's context listing would list them unless they pass instances over by `is_instance`.
    - For zones C and E, not decided: at the opening of a block the same rule gives `sub_axiom.closed` if concept passes
      the axiom's name; the other choices are the copy's short name `closed`, or no name.
    - With zone E (section 9). The naming reports asked two things of zone E for the form with primes:
      that a rule which zone E registers gets the binding of its copy, and that `use_concept K:` binds
      its copies before the fact `K` is handed over to the templates (run f4 Q1 of
      `name_conflicts3_fable.md`).
      `[waits]` Both are settled on E2's side by its 9.10 (as E2 reports; the owner to E2, 2026-12-26
      16:31:09:「按 Fable 的决策来」): zone E passes as binding the name by which design E 7.4 binds the
      copy below the prefix of a place, for `use_concept K:` below `K`. So instance and copy have one
      full name and one proposition whichever of the two is bound second (run c4 of
      `name_conflicts_fable.md`; E2's probe `Fab3_Shapes`), and no order is needed between
      `use_concept K:` and the hand-over of `K`.
      The cost that E2 names: for a fact of several theorems, `K.foo_i` (the instance) and `K.foo(i)`
      (the copy) are two names of one proposition.
  - Exposure by notes: an instance with a name is noted, where 4.2.4 and section 14 of
    `CONCEPT_ATTRIBUTE_PLAN.md` have "nothing is noted, so no hook runs on a product". The note is outside
    statement mode (above), so no hook on indexed facts runs on an instance, and nothing is needed of
    concept's function on indexed facts (`concept_integration_fable.md` §2).
  - Of the indexed note that is not taken (above): in the concept tree it runs
    `Proof_Context.Indexed_Facts`, and concept's `take_indexed` would pass instances over (zone B's change),
    which would keep plain instances out of concept's lookup table (zone B's check;
    `concept_integration_fable.md` §2). And it departs from Isabelle's stated policy that the index holds
    the visible proof text (pristine `NEWS` 14272–14276): instances would show under `<unnamed>` in
    `print_facts`, and `fact` and literal facts would find them.
  - Of `exposure_fable.md` nothing ran on a stock release; what else it did not check is in its §7. Of the names report,
    n1 and n2 ran on the stock worktree too, with the same output.

## 8. The package and what is registered with it

- `[owner]` A separate repository and conda package on stock Isabelle; concept depends on it.
  13:26:07「如此一来的话我觉得我们可以单独做一个 repository / 由于不 hack Isabelle 已有代码，我们只需要单独做一个 conda package 然后让 concept 来依赖我们就行了，对吗？」.
  - `[waits]` Everything concept-specific stays in concept: what the package needs of it, it asks for by
    name the dynamic dispatcher's way, and concept calls the package directly (below, "What the package
    asks of concept"; under his word of 2026-12-26 16:25:53; `dispatcher_shapes_fable.md` §11; decided
    by B3, to whom he left it, 2026-12-27 05:12:35:「交给你自决」; section 12 item 43).
  - `[waits]` `Template_Rules` stands first among the parents of `Concept.thy`. Behind
    `Performant_Isabelle_ML`, whose theories are on Pure, that package's simpset leads and simp lacks HOL's
    setup (as E2 reports; seen in `ai-artifacts/concept_B5_templates_2026-12-27/REPORT.md` §6).
- `[owner]` Names, 13:42:29「批准」: repository `isabelle-template-rules`; directory `contrib/template_rules`; session and theory
  `Template_Rules`; conda package `isabelle-template-rules`.
- `[owner]` The templates are a feature of their own, on which the concept feature depends; its name is fixed now
  and its repository is public on GitHub. 2026-12-26 03:35:45, on the error of the flag:
  「我们提前把 feature 定下来」「template 我提议单独作为一个 feature，作为 concept feature 的依赖」
  「现在就定 feature 名，用 gh 开 public GitHub 仓库」.
  - `[owner]` The feature's name is `template_rules` (the line `Isabelle2026/template_rules`, the conda package
    `isabelle-template-rules`); the hook on indexed facts moves from the concept patch into this feature;
    `hooks.ML` leaves the concept patch too, for the feature `hooks` (below); the feature is opened.
    2026-12-26 04:09:25:
    「feature 名 template_rules 和上面这句报错文案 可以」「钩子和 hooks.ML 从 concept 的补丁搬进 template feature」
    「现在开 feature」.
  - The feature as it stands: the repository `xqyww123/isabelle-template-rules` (public), registered in MLML as the
    submodule `contrib/template_rules`; its private tree `worktrees/Isabelle2026-template_rules` on the branch
    `Isabelle2026/template_rules`, and its stock tree; `init.sh` and `.gitattributes` in the repository. Its bases
    are `Isabelle2026/dynamic_dispatcher`, which the export lines need, and `Isabelle2026/hooks` (below;
    merged at 78a18a9, registered at bf1cd8f). The package's files, its README, its
    licence (BSD-3-Clause) and its tests are committed and on origin (63338fd).
    `[owner]` The commit and the push of these 193 files. 2026-12-28 10:59:04:「可以提交，也可以推送」.
    `[owner]` The same for the pattern at a rule whose variables have an index (3.1) and its test (9a5a051).
    2026-12-29 05:24:04:「可以」.
    `[owner]` Builds and tests are B3's to run; the registration in MLML; `init.sh` and `.gitattributes`
    committed. 2026-12-26 06:13:14:「授权你进行任意的构建与测试」
    「在 MLML 里用 git submodule add 登记 contrib/template_rules」「在 feature 仓库里提交 init.sh 和 .gitattributes」.
    `[owner]` The merge of the base `hooks`, the commit of the patch, the registration of both bases, and
    the push of the two repositories. 2026-12-28 11:16:34:「可以，按这四步提交补丁并推送」.
    On his order still: the other files of the first release
    (`tools/*.txt`), and the release (section 12 item 15).
  - `[owner]` The package of 13:26:07 (a component for stock Isabelle) and the feature (a patch of Pure) are one
    repository and one conda package. 2026-12-26 09:47:06:「包和 feature 同一个仓库、同一个 conda 包」.
    The names he approved are the same for both, and a feature package can ship a component with its patch
    (light_locale does). The approved error of the flag sends the user of the package without the patch to
    `conda install isabelle-template-rules`.
  - The feature's patch, built and run in the private tree (below) and committed on its branch (cfae52c)
    (`hook_port_opus.md`):
    - the whole of concept patch 66b51ce: in `Isar/proof_context.ML` the structure `Indexed_Facts`, its signature
      entry and `add_facts`, its one invocation; in `Isar/proof.ML` the two lines of `global_goal` that restore
      statement mode; byte-equal to the concept branch at 456c1cc;
    - `src/Pure/hooks.ML`, the same file as concept's, loaded in `ROOT.ML` between `context.ML` and `config.ML` as
      there (the other users of `Hooks` in the concept branch are loaded from `Syntax/syntax.ML` on); it comes
      from the base `hooks` (below) and is no part of this patch;
    - a new file `src/Pure/template_rules_export.ML` with the export line, named as `search_visibility_export.ML`
      and `concept_export.ML` are. It is loaded directly after the line `section "Bootstrap phase 3: …"`. Right
      after `ML/dynamic_dispatcher.ML`, where `search_visibility`'s export line also stands, the patch tool
      refuses the two together; at this place the two changes of `ROOT.ML` apply in both orders with the same
      result (checked with `patch`);
    - not part of it, of concept patch caaaad7: `concept.ML`, the named target of an external package, the hook
      `Read_Var_Typ`;
    - the change by which `context … begin` sets a flag of the context while it elaborates its header
      (`[owner]`, section 6), and a second export line in `template_rules_export.ML` for the reader of
      that flag; both are written in that tree and run there (`impl_stage3a_opus.md` 1 and 2; body hd1
      of the package). In `context_begin_nested_cmd` of `Isar/target_context.ML` two lines call the
      setter and the restorer, one line wraps them so that there is a context to restore to, and
      three lines are only indented further, where his word has about three lines.
      `[waits]` (`dispatcher_shapes_fable.md` §6) The flag, with its reader, setter and restorer, is defined
      in `Isar/proof_context.ML` beside statement mode (`inner_stmt`, `is_stmt`, `set_stmt`, `restore_stmt`,
      1106–1109 of the feature's tree), a file the patch changes already. `Isar/target_context.ML` only calls
      the setter and the restorer, in `context_begin_nested_cmd` (49–56). So the reader exists where
      `template_rules_export.ML` is loaded (`ROOT.ML` line 260; `proof_context.ML` is line 237,
      `target_context.ML` line 286; `provide_feature` takes the value when its line runs,
      `dynamic_dispatcher.ML` 142–148), and its export line stands beside the first with no further change
      of `ROOT.ML`. Concept's commands call the setter and the restorer from Pure's signature (below, "What
      the package offers concept's zones A and C"); it fits concept's opening, which sets and restores
      statement mode at the same place (`concept_package.ML` 2429–2435, read).
      - The names (decided by B3, to whom he left them, 2026-12-27 05:12:35; section 12 item 43):
        `Proof_Context.is_header`, `set_header`, `restore_header`. With them the export line is
        `val _ = Theory.setup @{provide_feature Proof_Context.is_header};`, and the package asks by
        `@{optional_feature Proof_Context.is_header :: ‹Proof.context -> bool›}`. The flag is the
        boolean option `inner_header`, declared as `inner_stmt` is; that name is the implementation's
        (`impl_stage3a_opus.md` 6; section 14, the names that this plan does not give).
      - Not taken: the reader in `Target_Context` and the export line moved behind line 286, which is a
        second place in `ROOT.ML`, or moves the place that was checked against the other features' patches
        (above).
  - `[owner]` `hooks.ML` becomes a feature of its own in the existing repository `contrib/isabelle-base-features`;
    `localized_record` and `template_rules` take that feature as a base. 2026-12-26 09:47:06:
    「赞同 赞成放进 isabelle-base-features」.
    `[owner]` The feature is named `hooks`, and B3 opens it. 2026-12-26 09:47:28:
    「赞同叫 hooks / 第 1 件由你来开」.
    - The feature as it stands: its base is `Isabelle2026/pristine`; `src/Pure/hooks.ML` and its line in
      `ROOT.ML` are committed on its branch `Isabelle2026/hooks` (342b89c), which is on origin; it is
      registered in `contrib/isabelle-base-features` (7f399ed, on origin). `[owner]` The commit of the two
      changes, the push of the branch, the registration's commit and the push of that repository's main:
      2026-12-27 05:06:52:「可以」. Pure was built in the private tree with the patch on 2026-12-26 16:17
      (exit 0). Not there yet: the package directory `hooks/` (a README, `tools/*.txt`), each new file his
      to approve, and a release, on his order.
      `[owner]` MLML's pointers are moved to this registration and to the package with its patch, and this
      plan is in MLML. 2026-12-28 12:07:56:「可以，三项一起提交并推送」.
    - The feature `localized_record`, a base of concept, ships the same file and its `ROOT.ML` line since
      2026-12-23 (its commit 8253993), and the patch tool refuses two unrelated features that make the same
      change (the port's pairwise check against 14 feature branches: refused with `localized_record`, and
      passing with all 14 once `hooks.ML` is left out). `Hooks` has 17 other users in the concept branch, 2
      of them `localized_record`'s. Not taken: `template_rules` based on `localized_record`;
      `localized_record` based on `template_rules`.
  - `[owner]` Who makes the concept feature take this one as a base (the skill `isabelle-patch-feature`, 3.7) is
    B3's to decide. 2026-12-28 16:06:03, on the question put to him:「你自决」. Decided:
    - First `localized_record` takes the feature `hooks` as a base: `new-tree --merge` refuses as long as this
      feature and `localized_record` both ship `hooks.ML`. `[owner]` Done by B3 (67c2c11, on origin; no source
      of it changes). 2026-12-28 16:19:14:「可以，提交并推送」.
    - B3 merges this feature into the concept feature's branch. `[owner]` Done (ae865c4; registered at
      `contrib/concept` d0749ec; both on origin). 2026-12-29 03:19:25:「可以，提交并推送」. The merge changes nothing
      for concept as long as the session `Concept` does not import `Template_Rules`: run on the merged tree with
      `contrib/concept` 11c2f25, Concept and its 14 test sessions pass, and the 32 patched bodies of the package
      too. With the import alone added (at 3090c18) the 14 sessions pass as well.
    - Concept B2 does that step in `contrib/concept`, all of it in one commit: the import of `Template_Rules`, the
      record `Concept.template_rules`, and the deletion of concept's own function on the hook. With only a part of it,
      concept's work at an indexed fact is done twice or not at all.
      Before that commit the line's `daily` must have the merge, its heaps rebuilt, and `Template_Rules` must be
      registered for the shared tree, which loads `contrib/concept`. The move is on the owner's order.
    - B3 then runs the package's tests with concept's own code.
    The commits and the pushes are on the owner's order.
  - At that merge three files stop at one conflict each (cfae52c into f4e21f3): in `proof.ML` (`global_goal`) and in
    the signature in `proof_context.ML` concept's side is kept; in `context_begin_nested_cmd` of
    `target_context.ML` concept's `merge_marks` stands right behind `(#4 o fst)`, inside the lines that the
    header's flag wraps. `ROOT.ML` merges by itself. What is then new for concept: the header's flag with its
    three functions, its use in `context_begin_nested_cmd`, and `template_rules_export.ML`.
  - Built and run on the private tree with the patch in the working tree (`hook_build/build1.log`, `h1.out`,
    2026-12-26): Pure and HOL build (37 s; 7 min 18 s at 8 threads). The export is provided at the type asked
    for (`@{dynamic_feature Proof_Context.Indexed_Facts.add :: …}`, h1 H1). A function added through it sees a
    note in statement mode and `put_thms` with `index = true`; it sees nothing at a note outside statement
    mode, at `put_thms` with `index = false`, at a note of the theory, or in a context of the theory before it
    was added (H2). In Isar text (H3): nothing at a lemma of the theory; `assumes h` and `using h` each give
    `[A ∧ B]`; in a notepad `assume`, `using`, `have`, `note`, a `have` inside a block, and the result that the
    block exports (`?x2 = ?x2`) each give their theorems. The `after_qed` of a global goal gets the statement
    mode of the context the goal was stated from (H4). `restore_stmt` takes effect in the `after_qed` of every
    global goal also with no function on the hook; beyond HOL it is in `Isabelle2026/daily` since 456c1cc,
    whose heaps were built (B5). With the header's flag in the patch the package's sessions build on
    that tree (section 14), and the body hd1 of the package runs the flag alone (section 5, "By which
    means the package acts in the header").
- The package holds the attributes `template`, `template_chain`, `apply_templates`, `template_argument_dest`, the
  commands `template_instantiation` and `print_template_rules`, the flags `auto_apply_templates` and
  `auto_apply_templates_at_context`, the
  store of template rules, the table of template dest rules, the template step, and
  the walk: its queue, its count, the options `forward_app_limit` and `forward_app_limit_at_context`, the curve,
  the record, `forward_loop_detection.ML`, and the ML interface by which a package supplies a step (section 6).
  `[waits]` The package refers to no ML structure of concept; it holds one name of concept's, that of the
  record `Concept.template_rules` (below; `dispatcher_shapes_fable.md` §11; decided by B3, to whom he left
  it, 2026-12-27 05:12:35; section 12 item 43).
  - `[waits]` The code that goes with `forward_loop_detection.ML` (`impl_decide_2b_fable.md` C). The file
    stays byte for byte concept's (`cmp` against `contrib/concept/forward_loop_detection.ML`: identical).
    What the detection needs beside it lives once, in the package's file of the walk (`forward_walk.ML`),
    beside the type of a label on which both pieces rest: `is_choice`, which says which rule of a round is
    withheld, and `round_lines`, the lines of a round's block in the warning.
    - Both are exported with the walk's loop entries (section 6), in the package's public signature
      (`impl_loop_text_opus.md`): `is_choice: theory -> label Forward_Loop_Detection.loop -> bool` and
      `round_lines: Proof.context -> (term -> string) -> label Forward_Loop_Detection.loop -> string list`,
      whose second argument is how a proposition of the round is printed. Concept, which depends on the
      package, can then call them for its traversals outside a walk too.
    - The block takes over concept's cut and its type lines (section 12 item 13), with how a proposition
      of the round is printed as its parameter: concept shows a statement without the premise it put in
      front.
    - Concept's own copies (`concept_reasoner.ML` 5195–5208, and the block in 4878–4927) can go when zone
      B takes the walk; that is zone B's to decide (section 9).
    - Not taken: the two functions inside the file, as `loop_detection_fable.md` §4 has it for a package
      without a walk. The file would then not be concept's as it is, for two functions that need the
      label's two fields as parameters.
  - `[waits]` The command `print_template_rules` prints the template rules and the template dest
    rules of the context (`code_review/ruling.md` C23 (2); `review_points_fable.md` 2; body pr1 of the
    package). It is a diagnostic command as Isabelle has one for each such table (`print_trans_rules`,
    `print_induct_rules`, `print_simpset`), made the same way (`Calculation.print_rules`,
    `calculation.ML` 45–49): `Pretty.big_list` under the two titles `template rules:` and
    `template dest rules:`, the rules in the order of their declaration. In a proof it prints the
    rules of the proof context.
    - A template rule is printed as the attribute that declares it, with its trigger premise as
      the pattern, so that the line shows all that makes the rule: its name, where it has one; in
      brackets `template`, `template_chain` or `template_chain!`, the qualifier, `on` with the
      trigger premise in quotes, and the list, its terms over the rule's variables (3.2); then its
      theorem. A dest rule is printed as a theorem. The qualifier and the names of the attributes
      stand in quotes, as Isabelle prints a binding and the source of an attribute (`Binding.pretty`,
      `Token.pretty_src`); in the console:

          template rules:
            pq [template_chain on "P ?x"]: P ?x ⟹ Q ?x
            qs [template_chain! "k.l" on "Q ?x" ["HOL.intro"]]: Q ?x ⟹ S ?x ?y
            tw [template on "S ?x ?y" ["simp"]]: ⟦P ?x; S ?x ?y⟧ ⟹ R (f ?y)
            [template on "P ?x"]: P ?x ⟹ S ?x ?x
          template dest rules:
            ?P ∧ ?Q ⟹ ?P
            ?P ∧ ?Q ⟹ ?Q

    - What it is for: the trigger premise is chosen for the user where no pattern is written, and
      in a block with an assumption it is the assumption (3.1): after
      `context fixes n assumes h: "P n" begin` and `lemma a [template [simp]]: "S n y ⟹ Q y"` the
      command prints `a [template on "P n" ["simp"]]: ⟦S n ?y; P n⟧ ⟹ Q ?y`, and after `end`
      `a [template on "P ?n" ["simp"]]: ⟦P ?n; S ?n ?y⟧ ⟹ Q ?y`. A theorem with two lists is two
      rules and two lines. What is printed can be written: the printed premise selects the trigger
      premise, one with a parameter and an assumption too (`on "⋀x. P x ⟹ S x ?y"`; pr1).
    - Not taken: a dynamic fact with the theorems of the rules, which shows neither the trigger
      premise nor the list nor the chain; a line for each field of a rule under its theorem, which
      needs words for the fields that the attribute already has; a second command for the dest
      rules (`print_trans_rules` prints the symmetry rules too).
    - The name is B3's, taken under his leave of 2026-12-27 07:15:53 (section 12 item 13), after
      `print_trans_rules` and `print_induct_rules`: his term "template rule" in Isabelle's form for a
      table of rules. Not taken: `print_templates`, after `apply_templates`; "templates" alone is no
      term of this plan.
- `[owner]` The implementation is made the way Isabelle's own code does such things, with what Isabelle has; nothing that
  exists is built again. 2026-12-25 03:20:52:
  「此外你的计划里记一点，实现的时候一定要用 native Isabelle folks 的做法去做，不要自己造轮子」.
- `[owner]` The design is that of the final version; putting a case off to a later version is no answer to it.
  2026-12-25 05:04:49:「我们要做的是最终版！」. Points that a report put off are decided anew (section 13).
- `[owner]` Documentation and comments that change neither design nor behaviour are B3's to decide; they are concise,
  and a Fable agent proofreads them once written. 2026-12-25 06:41:47:
  「与文档、注释相关的，不改变设计和行为的前提下，你自决，写完后 run another Fable agent to proofread」「要简洁」.
- `[waits]` What the package asks of concept, the dynamic dispatcher's standard way (the skill
  `isabelle-patch-feature`, section 4; `dispatcher_shapes_fable.md` §1; the audits behind it are
  `hooks_audit_plan_opus.md`, `hooks_audit_pure_opus.md` and `hooks_audit_concept_opus.md` in `D/`). The
  ground is his words of 2026-12-26 on hooks:
  16:25:53「但我建议你走 dynamic dispatchers 的标准做法，别做 hooks」;
  16:27:13「可以 run Opus agents 审查 concept 机制是否有别处用了 hooks 或者类似做法，尽量改成 dynamic dispatchers 的标准做法」;
  16:37:34「只改包之间的，包内前向引用不用动」.
  Session Concept provides one record under the name `Concept.template_rules`, in the last ML block of the
  theory `Concept`, as it provides `Concept.minilang` (`Concept.thy` 108–125):
  `{indexed_facts: thm list -> Proof.context -> Proof.context,
  post_processing: Proof.context -> thm -> morphism, fitting: Proof.context -> thm -> thm list,
  block_of: Proof.context -> (string * string) option, open_block: string * string -> theory -> local_theory}`.
  - The package asks for it once, in a `val` of its ML:
    `@{optional_feature Concept.template_rules :: ‹that type›}`, which gives `theory -> … option`. It looks
    it up at use, in the theory of the context, since Concept is loaded after the package: at each indexed
    fact (`indexed_facts`, section 5); at each instance (`post_processing`, 4.1 steps 6 and 8); wherever
    an argument is taken apart (`fitting`: in a walk, where the argument enters the index on a theory,
    and in a completion); where the command writes or reads the record in a local theory (`block_of`);
    in a completion (`open_block`; section 6, "a block of a concept"). `[waits]` Nothing of it is kept
    for a walk (`review_stage3_opus.md` 7; `review_stage3_fable.md` 7): a look-up costs 0.03–0.07 µs
    (`impl_stage3b_opus.md` 4 and the review's measure), and the walk needs no field, no accessor and
    no parameter for it.
  - None (stock Isabelle, where every lookup gives none; a patched Isabelle without concept; a theory that
    does not import Concept): no function of concept is called at an indexed fact, an instance is not
    post-processed, a part fits only as it stands and through the dest rules, and the package knows
    stock locales only.
  - Nothing is registered with the package; it has no table for these functions and no priority. The
    field `post_processing` is decided by B3, to whom he left it (2026-12-27 05:12:35:「交给你自决」;
    4.1 step 6; section 12 item 43). Concept's step of the walk is not in the record: concept hands it in
    with each node, in a direct call, with what the step counts and the estimate of the node (section 6;
    ruling R25).
  - Known with it: only concept answers. Another package that wants its own post-processing or way of
    fitting needs a second request in this package, and none is possible on stock Isabelle. The tests
    of the package, which run without concept, provide a stand-in record under this name on the
    feature's tree, which has the dispatcher (the structure `Concept` of `tests/common.ML`; section
    14).
  - Why one record, under concept's name: all six existing exports are named by the provider and asked for
    by that name (`concept_hooks.ML`, `Auto_Sledgehammer.thy` 46–53, `search_visibility_hooks.ML`,
    `concept_export.ML`, read); the functions exist together or not at all, which is the skill's condition
    for one record (its 4.1); and the record needs one point of assembly after all of concept's files, which
    exists and from which `instance_block` is reached, a function of a later file than `place_of`.
  - Not taken (section 11): a name of the package's own for each function, provided by concept; one name
    for each function.
  - The name of the record and the names of its fields stand as the report has them (decided by B3, to
    whom he left them, 2026-12-27 05:12:35; section 12 item 43).
  - Compiled against the dispatcher and run on the feature's tree with the tests' record
    (`impl_stage3b_opus.md`; the bodies of the package named `…_patched`, section 14; body cr_stock for
    an Isabelle without the dispatcher, where nothing of the record is found). Not run: concept's own
    record (section 13).
  - `[waits]` What each field is called with, when, and what it must hold to, for concept's zones
    (`impl_stage3b_opus.md` 6, read in the package and run with the tests' record, with
    `impl_decide_way_fable.md` 3 and 4 for the two last sentences on `fitting`; the zones as section 14
    has them). The record is provided in the last ML block of the theory `Concept`.
    - `indexed_facts` (zone B) is called with the theorems of one indexing and the proof context, at
      every indexed fact, assumptions and headers included, whatever the flags, and not at the facts
      of a theory. It returns the context in which the templates then run. It must not be added to
      the hook as well.
    - `post_processing` (zone B) is called with the context and the finished instance, once for each
      instance. It gives a morphism, which is applied to the instance and to the values of its
      attribute list, and keeps the `Rule_Cases` tags in step. An error in it becomes a warning (4.1
      step 6).
    - `fitting` (zone B) is called with the context and one part as it stands, premises and schematic
      variables included: once for each part each time an argument is taken apart in a walk, again
      when the argument enters the index on a theory, and again in a completion.
      - It gets the parts of every argument, so for a fact that is not about a concept it must cost
        one look-up.
      - It returns rules whose first premise the part fits, the whole chain at once, since it is not
        asked again for what they give. A rule that does not resolve is passed over silently.
      - Its context may be made from a theory only, and is not one that a user sees.
      - The rules should be the same at each call, since the index relies on what they gave. An
        entailment registered later is not completed; it counts at the next hand-over (section 5).
      - It raises no error; one that it raises is not caught and ends the user's command (below).
      - It returns its rules in the same order at each call, since the order of the theorems of one
        fact follows it (below, "For the names").
    - `block_of` (zones A and C) is called with a proof context, when the record of a context is read
      or written, for names, and at a declaration. It gives the kind and the name of the block, the
      same at every opening and in every theory, and `NONE` outside a block; its source is
      `place_of`.
    - `open_block` (zones A and C) is called with that pair and a theory, in a completion, once for
      each block with something due. It opens the block as `context C begin` does: no name resolved,
      nothing reported. For an instance context `instance_block` must be reachable, which is not in
      its file's signature.
- `[waits]` The way of fitting (`registries_fable.md` §1; stand-in `registries/reg.ML`, runs w1, t1 on the
  stock tree; in the package `impl_stage3b_opus.md`, with the bodies wf1 to wf4 on the feature's tree, whose
  way is the tests'): a function `Proof.context -> thm -> thm list` that concept exports as the field
  `fitting` of `Concept.template_rules` (above); the package looks it up wherever an argument is taken
  apart (above; `dispatcher_shapes_fable.md` §4). By it a concept fact fits a trigger premise through
  definitions, ancestors and registered
  entailments. It is a new function that gives rules, not `Concept_Package.fill_concept_premise`, which
  gives instances (below).
  - It is asked in the taking apart (4.1 step 1), after the dest rules, once for each part, with the part as it
    stands. It returns rules whose first premise the part fits (for a concept fact: the rules to the concept
    facts on its major chain and to the predicate of all concepts).
  - The package resolves the part with each rule as the taking apart resolves a fact with a dest rule, only where
    the net has a template rule for the rule's conclusion. The part stays an argument; what a rule gives is an
    argument beside it, of the same fact handed over, with the same name and node. A way is not asked again for
    what its rules give. The resolution is that of a dest step, the variables of the part fixed
    (`dest_results` in `template_store.ML`). For the index of the opened arguments the part is
    resolved with all the rules of the way (4.1 step 10, "What the index has for an argument").
  - `[waits]` For the names what a rule of the way gives is a part of the argument, one dest step more
    (`impl_decide_way_fable.md` 4; bodies wf2 N, wf3 and wf4 Q4 of the package). The instances that a
    part and what the way gives at it give at one template rule are one fact: the part's first, then
    in the order in which the way gave its rules.
    - `hG: grp G0` at `cpt ?X ⟹ QA ?X` gives the one fact `hG.tA` with `QA G0`, `QA (gm G0)` and
      `QA (ms (gm G0))` (wf3); a theorem of such a fact is cited by its number, `hG.wm(2)` (wf4 Q4e). A
      rule declared later gives the same fact by the completion (wf4 Q4f).
    - It is his choice for the parts that the dest rules give and for the entries that concept hands on
      under one fact (section 7: `K.R(1)`, `K.R(2)`, "not a batch with primes").
    - Known: what the way gives only at a later hand-over, by an entailment registered since, takes the
      next name of the sequence (`hG.wm'`), since `hG.wm` then holds another theorem (wf4 Q4c).
    - Not taken: a name for each (`hG.tA`, `hG.tA'`, `hG.tA'1`): the batch with primes, and one more
      thing in what makes instances one fact, the rule of the way.
  - From step 2 on nothing is special: R2, the instantiation by standard `RS`, the step of 4.3, R1, R3, the hooks. So the
    question "one-way or not" falls away: the way neither makes an instance nor gives a variable a value, and the instantiation gives values to
    both sides as at any argument.
  - In the chain a rule of a way is one step more. With it a loop through the way is stopped after one round
    (9 instances at the limits 64 and 100); with the chain begun anew at what the way gives, 65 and 100 (w1 W7).
    On the package: stopped after one round at both limits, with 5 instances each by the rules of the
    body wf1 E.
  - Against concept's function as it is (`fill_concept_premise`, returning the instance of the rule): that is a second
    means of instantiation beside `RS`; it gives nothing for a family (`?i ∈ I0 ⟹ grp (Gf ?i)`, w1 W2) and for a fact with a variable
    (W3); the loop detection gets no rule for the step; it is asked per rule of the store.
  - With it (`registries_fable.md` §1): the estimate of a node also counts the rules that the ways give; no dest
    rule is applied to what a way gives; the runs W1–W7 were of plain `RS`, without fixed variables. On
    the package: wf1 G for the estimate, F3 for the dest rules.
  - Cost per argument with 1000 rules in the net, an ancestor chain of 6: 0.6–0.8 µs where nothing is to resolve,
    1.9–2.6 µs with one rule resolved (one instantiation 1.1 µs in the same runs).
    On the package, on the feature's tree with the tests' way (`impl_stage3b_opus.md` 4; CPU, the least
    of five runs at a load of 8.5 to 11.4, whose ranges reach to twice these values): a fact that no
    rule fits handed over, 7.4 µs without a record and 7.5 µs with a way that gives nothing; six rules
    of the way resolved with a fact 8.1 µs; the net asked for six conclusions 3.8 µs. One fact with 198
    instances handed over in a proof from ML: 11.4 ms without a record, 11.7 ms with a way that gives
    nothing, 11.6 ms with six rules of the way that no template rule asks for, and 13.1 ms where the
    instances stand at the six conclusions of a chain of ancestors, 33 laws at each (11.5 ms with six
    facts handed over, 33 laws at each). By the command on a theory: 66.2, 66.1, 66.1 and 83.1 ms.
  - `[waits]` An error that the function raises is not caught (`impl_decide_way_fable.md` 3; body wf4 Q3
    of the package). It ends the command with concept's own text: the attribute in both forms, the
    command, a plain `note` under `auto_apply_templates`, and the declaration of a template rule or of
    a dest rule whose completion asks the way for a fact handed over before.
    - The function is under its contract (ML users are trusted, 4.1 step 6): for a part at which it has
      nothing it returns no rule. A rule that does not resolve is passed over silently.
    - It is how the package calls the rest of the record but the hook: `indexed_facts`, which is
      called at every indexed fact whatever the flags, `block_of`, `open_block`, and concept's step of
      the walk have no handler (read). His ruling for an error in a hook (4.1 step 6) is about one
      instance, which the warning names.
    - What a failure of its own should cost a user, concept decides inside the function, as its
      extraction passes over a fact that it cannot take apart (`concept_reasoner.ML` 9065–9078, read).
    - Not taken: a warning, with the part alone tried. It needs a handler where the way is asked, a rule
      for the index and for the completion, where no walk speaks, a text of his, and one more entry in
      his list of the warnings that both forms give (4.1 step 1); and the warning would come at each
      hand-over of the fact, for a fault that is not in the user's text.
  - Needed of concept's zones: one function that gives those rules; it is new (below). It stays on the major
    chain (his word in E2's session, section 9).
  - `[waits]` What concept's function gives, so that wherever `fill_concept_premise` gives an instance the
    templates give the same instance (`concept_integration_fable.md` §1, after zone B's check; run p1, `fill_concept_premise`
    emulated as read, its branch through entailments not). For a part whose conclusion is a concept fact `C t`,
    whatever its premises:
    - for every concept `A` and term `u` that `steps_in_search thy (C, t) u` reaches, the rule `C ?x ⟹ A (V ?x)`:
      the definitions and the registered entailments alike (`concept_package.ML` 952–957, 1256, 1316–1324, read);
    - for every view level of the term below the views at the head of `t`, the rule `C (V ?x) ⟹ concept (W ?x)`,
      which is `base_step`'s rule (`concept_reasoner.ML` 5644–5666, read); for a fact `concept t` the same to the
      other levels;
    - nothing off the major chain, and nothing for a part that is no concept fact, at the cost of one look-up
      of the head constant, since it is asked for every part of every argument.
    The signature `Proof.context -> thm -> thm list` stays. `by_steps` (`concept_package.ML` 1178–1185) gives
    a fact carried along steps, not rules, and `base_step` (`concept_reasoner.ML` 5644–5666) is local to the
    traversal, so the function is new, of zone B; the rules depend only
    on `C` and the types, so they can be made once and kept (cost not measured).
  - `[waits]` Where the templates then make more instances than `fill_concept_premise`:
    - a fact with a schematic variable that the trigger premise gives a value (`fill_concept_premise` matches and never
      instantiates the fact): from "standard `RS`";
    - a fact with premises that the trigger premise's assumptions close (`fill_concept_premise` gives none for a fact with
      premises): from his decision of 2026-12-25 06:29:47;
    - at a trigger premise that is no pattern, several unifiers are skipped where matching gives one or none
      (inferred);
    - at a trigger premise `concept ?S` whose `?S` has no type of a concept, one instance per view level where
      `fill_concept_premise` gives one, at the term below the views: `grp G0` at `cpt ?X ⟹ QA ?X` gives `QA G0`, `QA (gm G0)`,
      `QA (ms (gm G0))` against `QA G0` (p1 P1). Where `?S` has the type of a concept, or the premise is
      `concept (V ?S)` or `concept (inst …)`, both give the same instance. `[owner]` Accepted,
      2026-12-29 03:12:51:「可以，接受每层一个实例」. Concept itself warns that a rule whose only concept
      premise is `concept ?G` "performs poorly" (design B 29).
    In all 15 rows of p1 the result of `fill_concept_premise` is among the instances made by the way
    (on the package, with the tests' way: body wf3). A lemma that is both a
    forward-use rule of concept and a template rule is instantiated differently in these places; `fill_concept_premise`
    stays for `xOF`, `of_concept` and concept's forward-use rules.
- `[waits]` The ML interface for rules (`registries_fable.md` §2, run i1; ruling R25;
  `review_decide_declaring_fable.md` R28, with run b1 of `D/review_1/decide_declaring` on a stand-in that takes
  a real list and run k1 of `D/review_1/defense_implementability-6`, read):
  `add_rule: {binding, trigger: int, chain: {bang: bool, qualifier: binding} option, list: Token.src list} ->
  thm -> Context.generic -> Context.generic`, and `del_rule` of the same type.
  The attribute `template` is `add_rule` after its pattern is turned into the number of the first premise it
  fits, with no chain; `template_chain` passes a chain, with `bang` for `!`, as `hand_over_chain` has it
  (section 6; after `Context_Rules.intro_bang`; `decide_texts_fable.md` C); zone E passes none. `add_rule`
  reads nothing of the rule for the bound of section 6.
  - `del_rule` takes the same record as `add_rule` and removes the one rule with that key; binding and
    qualifier are no part of the key and are not compared (`review_2/ruling.md` S17; key-4; run a of
    `D/review_2/defense_key-4`). A caller withdraws a rule with the very record it registered. Nothing
    new is stored; key, record, completion and merge stay as they are. The attribute `template del`
    applies it to every rule of the theorem (below).
    - What it is for: with a deletion of every rule of the theorem as the one ML counterpart of
      `add_rule`, a caller that deletes and then adds, as zone E does when its set changes (section 9),
      silently drops a user's own `[template [intro]]` on the same theorem, and the interface has no
      reader of the rules by which the caller could keep it.
    - Known: a user's list that is the same as the caller's is one rule with it by the key, and goes
      with the caller's deletion.
  - The key of a rule is its proposition (`Thm.eq_thm_prop`), the number of its trigger premise, whether it is
    a chain rule and whether with `!`, and its attribute list as written, with the values it carries (the
    next point). The same theorem with another
    trigger premise, with another list, or declared once with `template` and once with `template_chain`, is a
    further rule. All are applied, in the order of their declarations.
  - Two lists are the same if, attribute by attribute, the checked name and the contents of the argument
    tokens are equal, and the values that the checked tokens carry are equal where they can be compared:
    facts by their propositions, terms, types (`review_2/ruling.md` S15; key-2; runs v, u, u2 of
    `D/review_2/defense_key-2`). Positions are not compared. For any other value the text decides, so the
    contract on ML attributes (below) stays. The text part is concept's `same_source`
    (`concept_import.ML` 2579–2582), which moves into this package; the values are compared beside it. So
    `[simp]`, `[ simp ]`, `[Pure.simp]` and the same text written again elsewhere with the same facts are
    one list, and `[simp]` and `[simp add]` are two.
    - The values are held in the key as terms, which serves the equality, the record's table and the
      carrying: where a key is carried into another context, its values are mapped by the same morphism
      as its proposition (section 6, "How the command runs in a local theory", step 3).
    - What it is for: `lemmas app [template [OF eq]] = sc` in a locale whose statement of `sc` does not
      mention the locale's parameters, interpreted at `(c1, d1)` and at `(c2, d2)`. By the text alone
      there is one rule, and by the rule for an equal key (the next point) the second interpretation
      puts its binding on the first one's list: `k0.b.app` reads `f0 c1 = f0 d1` and `k0.a.app` is
      undefined; at a merge the import order decides which law a user gets. With the values compared
      each interpretation gives its own law under its own name, and a merge gives both parents' lists in
      either import order. It is his "values carried by a morphism" (3.2).
    - Known: the same text naming a dynamic fact that differs in two theories (a fact `defs` in each) is
      two rules after their merge. Where both give the same theorem, one more instance is made and
      counted, and no second name is bound.
  - No list is ever replaced. Registering an equal key again replaces only the binding and, at a chain rule,
    the qualifier; an empty binding leaves the binding as it is. So an application of the attribute at which
    the theorem carries no name hint, which passes the empty binding, takes no name away. The empty binding
    means no name for a rule that is new and no change for a key that is registered; to take a name away the
    rule is deleted first (`template del`; from ML `del_rule` with the record registered, then `add_rule`,
    `review_2/ruling.md` S17). The signature above stays, with no option for it
    (`standin_findings_fable.md` A 9; `standin_2_findings_fable.md` C 10; `standin_3_findings_fable.md`
    B 8; run p5 of `D/joined_standin_3/decide`: after `add_rule` with the empty binding at the registered
    key `k8.nn` reads `D c2`; after `del_rule` and `add_rule` with the empty binding `k9.nn` is "Undefined
    fact").
  - A further list is a rule that no recorded fact has met. The completion hands the recorded facts over
    again for it as for any rule declared after the fact: on a theory at the declaration, below theory level
    when the fact is next handed over. Its instance is made again, counted, and the list applied; nothing is
    bound where the name already holds this very theorem. What the facts got from the other lists stays.
  - `template del`, also written `template_chain del`, removes every rule of the theorem from the store of
    the context: every trigger premise, every list, chain rules included (`review_2/ruling.md` S16; key-3;
    runs of `D/review_2/defense_key-3`). The attribute has no deletion of one list; from ML `del_rule`
    removes one rule (above).
    Nothing made is taken back, and the record is left alone: a key registered again after `del` makes
    nothing again, while another list after `del` reaches the recorded facts. To replace a list:
    `declare foo [template del, template [simp]]`.
    - `del` is parsed once for both attributes, in front of the qualifier, so the word is reserved there
      as `on` is: a qualifier of that name is written in quotes, and `[template_chain! del]` is
      Isabelle's syntax error (3.2). To the parser of the qualifier `del` is an ordinary name: read as a
      qualifier, `[template_chain del]` would register a chain rule with the qualifier "del" and say
      nothing.
    - Known: on a theorem declared with both attributes, `template_chain del` removes the plain rule
      too. It is the one deletion for a theorem in every role, as Isabelle's `sym del` also removes the
      theorem's other roles.
    - Not taken: `[template_chain del]` as a syntax error, as `[intro del]` is; a deletion of the chain
      rules alone.
    - The attribute deletes the rules of the theorem as it stands and, in a proof context, of the theorem
      with each one assumption of the context put back as its last premise, by the function that 3.1
      keeps it with (over `Assumption.all_assms_of`; `code_review/ruling.md` C17), since 3.1 may have
      kept it so (`review_2/ruling.md` S14; key-1; run d
      of `D/review_2/defense_key-1`). The ML function `del_rule` stays exact. So in an unnamed block
      whose assumption is the rule's trigger premise, `declare l [template del]` removes the rule in the
      block, in nested blocks and in a proof there, as `simp del` does, and
      `declare l [template del, template [simp]]` leaves the new list alone active at once, not only
      after `end`. A rule of the theory deleted inside a block with an assumption is back after `end`,
      as before.
  - At a merge the stores are joined with this equality. Where each theory has the rule with another list, the
    merged theory has both, and the completion at its beginning gives each parent's recorded facts the list
    that they lack, in either order of the imports (b1: TA `[simp]`, TB `[intro]`, both orders give the two
    rules). For an equal key the first theory's entry stays, which matters for binding and qualifier only. A
    rule deleted in one parent is back if the other has it.
  - Known with it: a theorem declared with n lists makes and counts n instances at each fact, under one name
    where the lists only declare, and under the next name of the sequence where a list makes another theorem
    (section 7). A list added in a later theory, or met first at a merge, makes the instance
    again there and applies the list; no name is bound, since the name given under the fact holds this very
    theorem (`standin_findings_fable.md` A 4; runs k1 NL and C4 of `D/joined_standin/decide`: only
    `N1.h0.S.closed`; `TB.h1.S.closed` alone in both import orders, with `intro` and `simp` at both facts).
    ML attributes made by `Attrib.internal` all have the same name
    and contents, so by the contract of `add_rule` a caller with several ML attributes for one theorem and
    trigger premise registers them in one list.
  - Why the list is in the key: it is the project's own rule ("The same proposition with the same list, as
    written, is one rule. Two lists on one theorem are two rules, both applied", `CONCEPT_ATTRIBUTE_PLAN.md`
    2.1) and what a locale does (`lemma (in L) foo [intro]` and a later `declare (in L) foo [simp]` are two
    notes, both applied at every interpretation, those that exist included). It adds no datum, and the
    completion, "met", the names and the merge work as they stand. One deletion for a theorem in every role
    is Isabelle's `rule del` beside `intro`, `elim`, `dest` (`context_rules.ML` 180, 206–212).
  - That a further list is a further rule and does not replace waits for him (section 12 item 32).
  - `[waits]` With the completion of section 5 (`completion_fable.md`; `open_ends_fable.md` §9 (b)): `add_rule`
    completes where it is applied on a theory, so a copy that zone E registers late reaches the facts
    recorded in the theory; and the package's setup has one function in `Theory.at_begin`, which makes the
    completion at the beginning of a theory, once for the theory.
  - A registration carries a binding, the rule's name below the fact's name, with its own qualifiers mandatory
    or optional as given. `[waits]` An empty binding means what it means everywhere in Isabelle, no name: the
    instances of that rule are bound under no name (`open_ends_fable.md` §7 (a); run e9 B of `D/open_ends`).
    - The default from the theorem's name hint is not the meaning of the empty binding. The attribute
      `template` reads the hint itself and passes the binding, by a function of the package's signature
      that an ML caller can use for the same default.
    - `[waits]` Known (`standin_findings_fable.md` A 9; runs x2 of `D/joined_standin` and p5 of
      `D/joined_standin/decide`): the name of a rule is read from the hint at each application, and the
      applications of a `declare` to the contexts that are kept carry none inside a block or a named locale
      (section 5; `Generic_Target.notes` rebuilds the theorem of a `declare` without a name,
      `generic_target.ML` 361–378). A rule first declared there by `declare r [template]` has no name in the
      block or the locale, and its instances are made without names; after the `end` of
      `context begin … end` the theory has the name. `lemma r [template]: …`, `lemmas r' [template] = r`,
      `declare` at theory level and `note r [template]` in a proof give the name. A rule that has a name
      keeps it when it is declared again there (p5: `name "T.rl"`, `k.rl reads D c`). Nothing is built for
      it; a name argument at `template` is not taken. Not checked: a block of a concept, where concept
      applies the attribute itself.
      The sentence of the documentation, as drafted (documentation is B3's to decide, above): "Write
      `template` on the lemma, or with `lemmas`. `declare r [template]` inside a block or a locale gives a
      rule without a name, and its instances get none."
    - The registered theorem is never changed, so it keeps its hint; the package reads that hint only to
      name the rule in its messages. `[waits]` There a rule, template rule or dest rule, is printed by the
      name under which the context of the message reads its theorem, found as `K` is found for a fact
      handed over (section 7), with the index of a theorem of a fact of several: `"IntD1"`; `"i.dl"` for
      the dest rule `dl` of a locale at `interpretation i:`; `"lt.law0"`; `"pair(2)"`. A theorem without a
      hint: the rule's binding where an ML caller gave one; else the rule has no name for the message and
      its proposition stands on a line of its own (section 6; in the warning of a loop, inside the line
      of its block, section 12 item 13). Not the base name of the binding: the rules of two
      interpretations would both print `"dl"`, and `foo.simps(1)` would print `"simps_1"`. Not the
      binding's long name: it prints `Set.IntD1` against his approved `"IntD1"`. Known: where one key was
      declared from two theorems of one proposition, the message has the first theorem's name and the
      instances the later binding's (`impl_decide_2a_fable.md` A 4; run a34 of `D/impl_decide_2a/work`).
    - An instance without a name carries no name hint (section 7): `RS` gives none (e9 B), and the package
      puts none. So the simp trace shows such an instance without a source. An attribute of the list could
      put one (e9 B); that is zone E's choice.
    - Zone E passes the empty binding for a copy that design E 3.2 gives no name.
  - An attribute made in ML enters the list as `Attrib.internal`; a post-processing hook's morphism reaches its
    value (i1 I6). The instantiation of an instance reaches it too (3.2; `list_ml_fable.md` 1). Such an
    attribute is a function of the morphism, so an instance of a list that has one takes the
    instantiation whatever else the list has: a term or type that the attribute maps by its morphism
    gets the values, a fact that it maps stays as it is (body iv5 A5, and A6 for a declaration by
    `Attrib.internal_declaration`). It costs what a term of the list costs (3.2), also where the
    function does not use the morphism, which the package cannot see. Not taken: such a token passed
    over by the instantiation; `Token.transform` maps every value, so what the attribute got would
    depend on the rest of the list.
    R5 and the atomic check are made by the attribute on the user's text; `add_rule` makes none.
    Contract of `add_rule`: a list given from ML holds neither `apply_templates` nor `template_chain!` (3.2),
    and it names no fact with a hypothesis that a context of the registration lacks (4.1 step 9;
    `standin_3_findings_fable.md` C 2). A schematic variable in a term or type that the list carries is a
    variable of the theorem, under the name that `Drule.zero_var_indexes` gives it; those of the trigger
    premise get their values at an instance (3.2; iv5 A1 to A4: a theorem over `?x3` with `?x` in the
    list works).
  - A trigger premise can be any premise of the rule: the instantiation is `RSN (k, rule)`, the tags kept with
    `Rule_Cases.save` and `consumes` lowered where k is within it (i1 I7).
- Import (zone E) registers withheld copies through the package's ML interface (section 9).
- `[waits]` What the package offers concept's zones A and C for the opening of their blocks under the flag
  `auto_apply_templates_at_context` (`open_ends_fable.md` §6; section 5):
  - The setter and the restorer of the header's flag (the flag of the context that `context … begin` sets
    while it elaborates its header, section 6) in Pure's signature beside its reader, so that a command of
    concept can put its own header under that flag (in `Isar/proof_context.ML`:
    `Proof_Context.set_header` and `restore_header`, above). Concept runs only on a tree that has the
    feature.
  - No limit is given with a hand-over (`hand_on` has no such argument): the header's flag says which limit a
    fact handed over in a header has, by the one rule that the limit of a fact handed over is read when its
    walk begins, the N recorded with it, else the option's (rulings R23 and R25; section 6;
    `review_2/ruling.md` S5). The ML values of the attribute keep their limit, the ML form of `(limit N)`,
    which they write in the record before the hand-over. Concept
    sets the header's flag at every opening, by its own path, exactly where
    `auto_apply_templates_at_context` is on, a command with `(in C)` included (section 5; his words to
    concept B2 of 2026-12-26 16:08:46).
  - The flag `auto_apply_templates_at_context` and both options as `Config.T` values of the package's
    signature.
  - `together`, as it stands (section 6).
  - The package's function on indexed facts acts wherever the header's flag is set, whoever set it.
- `[waits]` What the package offers Minilang, whose session does not import it (ruling R35): one record,
  provided under the name `Template_Rules.minilang` in the last ML block of the theory `Template_Rules`, as
  concept provides `Concept.minilang`:
  `{together: (Context.generic -> Context.generic) -> Context.generic -> Context.generic,
  apply_templates_query: attribute, is_instance: thm -> bool}`.
  - It is offered by `provide_feature`. The providing line runs only where the structure `Dynamic_Dispatcher`
    exists, tested as `optional_feature.ML` tests it, because the package also loads on stock Isabelle, where
    `provide_feature` is undefined.
  - In the package (`impl_stage3a_opus.md`): the record is the value `minilang` of the public signature,
    since `provide_feature` takes the value by that path. On the feature's tree it is looked up at the
    type asked for and used for the facts of one command handed over together (body ml1); on the stock
    tree nothing is provided (body af_stock). Not run: Minilang itself.
  - Minilang looks the record up at use, with `@{optional_feature …}` in the theory where it hands facts over,
    and does nothing where it is absent. So without the patch Minilang and AoA apply no templates by
    themselves; `[apply_templates]` by hand works there.
  - Whether Minilang takes this way or imports the session is its zone's decision (`callers_fable.md` §1).
    The import would make every user of Minilang install the package, whose conda package also patches Pure.
  - The field `is_instance` falls away if the listings are to show the instances (section 12 item 17).
- Read: concept's own forward step matches and does not unify (design B 23); the design gives no reason,
  and `hhf_fable.md` §6 found no harm in it.

## 9. Other plans and sessions

- **`CONCEPT_ATTRIBUTE_PLAN.md` (concept B2).**
  - `[owner]` What it designed for several concept premises is given up with the generalization:
    13:12:54「今天的 concept_attribute 是针对多个 concept premises 出现的情况精心设计过的；但如果我们要通用化扩展的话，我感觉就要丢弃这些设计」.
  - Would fall away: 2.2, 13.3 (meeting premises); section 5, 13.10 (kept matches); sections 3, 4.1, 6.3–6.5, 13.7–13.9
    (walks, levels, late rules, merges).
  - Would be reused: 2.3 (values carried by a morphism; `contrib/concept` e55deb3), 4.2.3–4.2.4 (of 4.2.4 "no hook
    runs on a product" holds, and an instance with a name is noted, outside statement mode, section 7), L6, L9,
    the approved warning text, and `list_of` (3.2).
    - Of 2.3 the list of a template rule has the reading on the rule's own premise, the rule's variables
      put back and written to the tokens, and the names from zero; at an instance it gives the terms and
      types their values and leaves the facts (3.2), where concept's reader instantiates the theorems
      of a list too (4.2.3; `list_values_fable.md` 4).
- **Zone E (E2): the copies withheld by import's direction check.**
  - `[owner]` They become template rules with the withheld declarations as their attributes:
    13:12:54「也许被这一道新的闸门拦住的就自动转为你这边的 auto rule」 (the gate is E2's direction check; he adopted it at 13:21 in E2's session, as E2 reports).
    The registration is zone E's and is to be done; in E2's session, 16:09:04:「都可以，但最后 B3 E2 都要做的，你自决好了」.
    `[waits]` Their trigger premise (as E2 reports on 2026-12-26; decided by E2 and its Fable agent under his
    leave to E2, 2026-12-26 13:58:11:「全部交给你或者 Fable agents 自决了」, as `CONCEPT_E_DIRECTION_PLAN.md`
    records it): the copy's first concept premise whose fact leaves an instance that is no longer too
    general; where there is none, no template rule is registered. In 337 of 358 lines it is the first
    premise. Nothing of it changes this package's interface (`add_rule` with `trigger: int`,
    section 8).
    - In full, with its second clause (its 9.1, as E2 reports on 2026-12-26; decided by E2 on his leave,
      not approved by him): the first concept premise of the copy such that, with its variables left out,
      the two tests do not withhold the declaration, and a match binds every other schematic variable,
      terms and types, of the copy's concept premises. At
      `⟦concept (s.group ?G ?H); concept (group.at_sub (s.group ?G ?H) ?Ha)⟧ ⟹ one ?G ∈ ?H` it is the
      second premise. For a pattern without a variable named `?var_…` or `?bare_var_…`: the first concept
      premise that holds every schematic term variable of the concept premises. Where there is none, no
      template rule is registered. A rule has one trigger number and no chain.
  - What import registers is stated in `CONCEPT_E_DIRECTION_PLAN.md` section 9: the site registers each withheld copy
    through this package's ML interface, one rule per withheld copy at the site that withholds it, nothing for the host.
    The final check withholds only copies whose concept premise has a variable, so each can be a template rule with that
    premise as trigger premise.
    In `context group.subgroup` the withheld copies are then instances on the fixed `H` (the opening, section 5).
    No registered list has a theorem as an argument: the handlers take flags and numbers, `[cong "R"]` a term
    (concept E, 2026-12-29). So "a fact of the list is as stored" (3.2) has no case there.
  - `[waits]` Between E2 and B3 (its 9.7): how a registered rule's list is changed or the rule withdrawn through the ML
    interface, so that `declare closed [simp del]` in a theory stops later facts from getting the `simp` rule while
    `intro` stays. By the interface of section 8 (`registries_fable.md` §2; `review_decide_declaring_fable.md`
    R28): the key of a rule is the copy with its trigger premise and its list as written, so a changed list is
    a further rule, and no list is replaced; nothing already declared is taken back.
    `CONCEPT_E_DIRECTION_PLAN.md` 9.6, 9.8, 9.11 and 9.13 state this package's interface, its 9.6 and 9.13
    with `del_rule` by record, as E2 reports (2026-12-26).
    E2's way (its plan, section 9; design E 7.3) is valid with it: the site keeps each withheld declaration
    under a key of its own and, whenever that set changes, registers the copy afresh with all of them as one
    list. `[waits]` How (`review_2/ruling.md` S17; key-4; section 8, `del_rule`; zone E's way as E2
    reports it, 2026-12-26): the site keeps the lists it has registered. When its set of withheld
    declarations for a proposition and trigger premise changes, it applies `del_rule` to the rule of each
    list it had registered, each with the record it registered, and then `add_rule` with the new list, if
    one is left; at a first registration it deletes nothing. It is each list and not one former list: at
    a merge two parents with different lists leave two rules, and the site's record of registered lists
    is merged by union. Several `del_rule` calls in one step remove one rule by its key each. So a user's
    own `declare copy [template [intro]]` on the same copy stays through every change that zone E makes
    to its registration. Known: a user's list equal to zone E's is one rule with it and goes with its
    deletion.
    It reaches the facts recorded before, since a
    changed list is a rule that no recorded fact has met, and it keeps the contract on ML attributes (section
    8). Its cost: every change, a deletion included, makes each instance again at the recorded facts. One rule
    per note would make a deletion free there, but is safe only for lists that a user wrote.
  - `[owner]` The homomorphisms are ordinary definitions, no concepts. 2026-12-26 07:03:44:
    「我们已经把 ring_hom 讨论定为一个普通 definition 了」. So their laws are template rules written by hand at the
    plain predicates, and the predicates are joined by chain rules (section 1, first users; section 6,
    chains; concept migration's `library_rules.md`: three definitions, six marked rules, three chain rules).
    There is no instance `rhom` and no import at a homomorphism.
    As concept migration reports (2026-12-26): his word to it, 07:05:27「可以，同态按普通谓词 monoid_hom G K f 来写」
    (recorded in `tasks/FLT/ai-artifacts/FLT_ALGEBRA_PLAN.md` 2.2). The predicates are `monoid_hom`, `ring_hom`
    (two `monoid_hom`), `module_hom`, by `definition`; no `group_hom` (a group homomorphism is `monoid_hom G K f`
    beside `group G`, `group K`). Of the six rules of `library_rules.md` five are marked
    (`module.R N = module.R M` not as `simp`); three chain rules; more to come with isomorphisms, actions and
    kernels. The library in this form exists so far as `flt_plan_research/hom_layers/P_plain.thy`,
    `P_marks.thy`, `P_ring.thy`; the theories from `hom.thy` on are the earlier form and are to be rewritten.
    Import sites that remain: the four substructure instances, the component `ring.add`, the bridge `ring_tc`,
    the ring and module quotients as far as they take their additive part from the group quotient.
  - `[waits]` Which withheld declarations are registered (as E2 reports; the owner to E2, 2026-12-26
    16:11:47:「按 Fable 的决策来」): everything that a declared pattern withholds; of what only the direction
    check withholds, only where the copy also shows its structure. That is 19 rules at the four
    substructure sites (its 9.12).
    `[waits]` One template rule per lineage (section 6, "The same rule"; its 9.4, as E2 reports): only the
    first import site on a note's way that withholds a declaration registers it. The owner to E2,
    2026-12-26 16:27:39:「按 Fable 的决策来」.
    `[waits]` Proposed to zone E, and not taken by it for now (section 6, "The same rule";
    `equal_propositions_fable.md`; its decision `fable_withhold/register_once.md` of
    `ai-artifacts/concept_E_import/direction_20261224`): one rule per lineage does not reach the copies
    of one law at two sites of which one hands on the other's fact (`group.subgroup`, and `ring.subring`
    through `ring.add`). There a law would be registered at one site, a site's conditions would be chain
    rules with `!`, and a site would test by proposition once, at its registration, what it need not
    register. Which copies a site registers is its 9.4 and 9.12, which he approved; a change of them is
    E2's to put to him.
    `[waits]` The binding that zone E passes (its 9.10, as E2 reports): the name by which `use_concept K:`
    binds the copy below `K`. The owner to E2, 2026-12-26 16:31:09:「按 Fable 的决策来」. With it no order
    is needed between `use_concept K:` and the hand-over of `K` to the templates; its cost for a fact of
    several theorems is in section 7 ("With zone E"). An empty binding
    at a registered key leaves the binding (section 8). The counts
    E2 gave for it at "the five homomorphism sites" (`mk_hom`, `mhom`, `ghom`, `rhom`, `modhom`: 130
    declarations, 120–125 rules, at one fact 1, 4, 9, 64, 47) are taken from a listing of the library in its
    earlier form, in which the homomorphisms were concepts with the instances `mhom`, `ghom`, `rhom`, `modhom`
    (`ring_module/ring_hom.thy`); they do not describe the library as he has decided it.
  - What one fact instantiates directly in the library as decided (counts of rules, nothing run):
    - at the four substructure sites, the withheld copies, each with `intro` and `simp`, none about a
      homomorphism (B1's listing `v34_withheld.txt`, recounted by B3 as lemmas): `group.subgroup` 3 (product,
      inverse, unit in `?H`), `monoid.submonoid` 2, `ring.subring` 5, `module.submodule` 4. E2's 4, 3, 7, 5
      count a copy and the form `P == True` of its simp rule as two;
    - at the plain predicates, by concept migration's list of rules (`library_rules.md`, with its answer of
      2026-12-26): a `monoid_hom` fact 4 (the three laws, and the inverse law with `group G`, `group K` as
      further premises); a `ring_hom` fact 10 (its two chain rules and the 4 behind each); a `module_hom` fact
      6 (the scalar law, its chain rule and the 4 behind it). The list is to grow (isomorphisms, actions,
      kernels as ideals and submodules).
  - `[waits]` For a withheld copy where no single concept premise holds all the variables, zone E registers no
    template rule; its declaration is only withheld (`registries_fable.md` §3; 0 of the 168 withheld judgements on
    the library). Registered
    with `template` in its list it would work only for facts that arrive in the registered order, and the second
    trigger premise is a number in the instance after the hooks, which is wrong where a hook removed a premise in
    front (run q1 Qd).
  - `[waits]` Of E2's three questions (`registries_fable.md` §4): a trigger premise can be any premise of the rule
    (section 8); the writing of a host that has selectors of its own is concept's hook, not this package (E2's own
    run answers it yes); two rules of one lineage are two rules, and each makes its instance and applies its list
    (run q1 Qc), "once" being per rule.
  - `[waits]` Of E2's two later questions (`open_ends_fable.md` §7): a registration whose instances get no
    name passes the empty binding (section 8); two different rules that give one proposition under one
    fact handed over each make their instance, named by the rule of section 7 as it stands (section 6).
  - Costs to decide with the registration: a fact given only by `using` is not applied with both flags off (section 5);
    a substructure that holds only by search is never applied (run: `x * y ∈ kernel G K f`, proved today in 0.007 s).
  - E2 has no objection to the instance being made outside import's copy function; one sentence beside E 1 when the owner
    gives leave. E2's registration carries the copy's binding (its 9.10, above).
  - `[open]` A case the design does not reach: a nested concept instance without parameters, such as the unit group (`bg`, a
    group) of a monoid (`bm`), `concept_instance (in bm) units: bg`. Its withheld copies have the trigger premise
    `concept (bm.units ?S)`. At the host's fact `bm M`, and at the opening of the block of `bm`, they are not instantiated:
    `bm M` does not fit that premise (section 8), and concept does not enter `bg (bm.units M)` into the context's table
    (E2's run, `ai-artifacts/concept_E_import/direction_20261224/work/Unit_Probe.thy`). They are instantiated where a fact
    on `bm.units M` itself arrives. The owner holds it right that the template is not triggered where only the block of
    the host is opened (in E2's session, 2026-12-25 03:35:44). What becomes of a declaration withheld on account of this
    case is open between E2 and the owner (`CONCEPT_E_DIRECTION_PLAN.md` 6.6); what that design asks of this one, one
    template rule per lineage and the binding that zone E passes, is decided on E2's side (above).
- **The session "mksimps": `A ⟹ A` as a simp rule.**
  - `[owner]` It is handled where rewrite rules are made of a theorem (mksimps), not in this package: there a rule one of whose
    conditions is its own left side gives no rule.
    13:58:38「mksimp 赞同去做，赞同放在我们的 simplifier 补丁里」.
  - The patch is the feature `generic_mksimps` (`contrib/generic_mksimps`); a change there reaches concept's tree through the
    merges of `extended_cong`, `search_visibility` and `concept`. The change is with the session "mksimps".
  - The hazard (M3 9.2): at the identity homomorphism the instance `?x ∈ carrier G ⟹ ?x ∈ carrier G` as a simp rule makes goals
    about `G` 13 to 35 times slower; the same with a hand-written `note …[OF f, simp]`. Without the change the simplifier
    accepts such a rule. A warning printed where such a theorem is refused would not show: this package applies attributes
    in a context that is not visible.
  - As that session reports (2026-12-28; it is that session's word, not the owner's to B3): the change is
    committed in the feature `generic_mksimps` (its private tree 9f8a26f, the feature's repository
    eb24c11; its README, section "Rules that a simpset leaves out"), approved by the owner in that
    session on 2026-12-28, and not yet in `extended_cong`, `search_visibility`, concept or the shared
    tree. A simpset leaves out:
    - a rule that one of its own conditions gives already: for each condition `A` of a finished rule,
      the rules of the theorem `A ⟹ A` contain it, up to the names of schematic variables and further
      conditions. So not only `A ⟹ A` but also `A ⟶ A`, `∀x. A x ⟶ A x`, `∀x∈S. A x ⟶ A x`,
      `A ∧ B ⟹ A`, and `(⋀x. P x ⟹ Q x) ⟹ P ?x ⟹ Q ?x`;
    - a rule with equal sides, `t ≡ t` (`?x = ?x` still gives `(?x = ?x) ≡ True`).

    Still taken: `(∀x. A x) ⟹ A a`, `x ∈ S ∩ T ⟹ x ∈ S`, `?x ∈ {0} ⟹ 0 = ?x`. `Simplifier.mksimps` and
    `mksimps_context` still return all rules.
  - For this package: an instance whose premise is its own conclusion needs no special case for
    `[simp]`, also where it is an exported instance of the command at an assumption of the block
    itself (section 6, at ruling R14). What the other attributes of a list declare for such an instance
    is not affected. On a tree that does not have the change yet, the instance is a simp rule.
- **Others.** Zone B: `take_indexed` is exported as the field `indexed_facts` of concept's record and not added
  to the hook (sections 5 and 8), and needs no change for instances, which no context indexes (section 7); what
  else is zone B's
  is in sections 5, 6 and 8 (`concept_integration_fable.md`; of the two reports of 2026-12-26 cited in section 6:
  the step that says `left` for work refused before, the repeated call that adds nothing to a fact's count, and
  what `hand_on` records outside a walk; of its step in a saturated application, section 6, "Needed of zone B's
  step"). Zone B's too, of the loop detection: its copies of `is_choice` and of
  the lines of a round's block (`concept_reasoner.ML` 5195–5208 and 4878–4927) can go when it takes the walk,
  since the package exports both; that is its to decide (section 8; `impl_decide_2b_fable.md` C). For concept
  B2 to confirm: that concept's step needs no visible context, since the walk runs not visible and a step
  speaks through `cond_warning` (section 6). Zone A: the command in a block of a concept (section 6; its points
  in section 13), and whether the assumption of a concept's header is declared where it is really visible
  (3.1). E2: the key of a rule and the two ways to register (above). Zone C rewords design C 11.1 ("nothing
  is made at opening"), and the cost per opening is measured (design B 21). Minilang: the change of
  `hand_over` (section 5), and the record `Template_Rules.minilang` (section 8). The algebra library
  (concept migration): `A/library_rules.md` lists the rules it would declare as template rules.

## 10. Measurements and facts

The mechanism itself runs in the package's tests alone (section 14), without concept; nobody has run it with
AoA, TAT, or rings and modules with instances as sides. All figures of this section are models or trial runs.

- Cost per instance, models only: 0.10–0.11 ms (`A/fable/ASSESSMENT.md`), 0.28 ms at a concept trigger (zone B's judgment),
  0.15–0.23 ms per note in `use_concept` (design E 15 item 9).
- M3: one fact with all layers 0.37 ms (monoid), 0.72 (group), 1.6 (ring), 1.5 (module); `use_concept` 0.084 s, 0.230 s, 6.63 s.
  256 instances left in the simpset do not slow later simp calls.
  Duplicates applied in a visible context: 0.08 → 4.2 ms per application; not visible 0.13 ms.
- Zone B's model of the closure rules (`ai-artifacts/concept_B1_mepo_2026-12-20/activation_judgment/`): a failing closure goal
  0.218 s today, 0.0014 s with the wide copies instantiated at a fact. With the withheld copies as template rules a subgroup fact
  costs about 1.9 ms (7 instances).
- Zone E: on the library's chain 41 of 150 declared copies are withheld by the direction check alone (under E2's
  design of 2026-12-26, pattern test and direction check, 44 of the 150; its 168 are withheld judgements,
  declared today or not, 58 by the pattern test and 110 by the direction check, `CONCEPT_E_DIRECTION_PLAN.md`
  307, 484–487), 19 of the 41 at the four substructure sites
  (B1's run, 14:01–14:06).
- `kernel_normal`, `image_subgroup` stay `[concept_intro]`: run in `D/probe/p4.out`.
- How concept exports a block rule: `C ?S` is put in front; `elim`/`dest` take the first premise that is no concept premise as major
  premise; `consumes n` counts own premises and is stored with the concept premises in front added
  (design A, block lemmas; design E 3.5, 3.7; patched `rule_cases.ML`).
- One instantiation by `RSN` (run E10, `D/arguments/probe3.out`; least of 7 rounds of 2000, load 1.8–2.4): 4.4 µs for an argument
  without variables and premises, 5.5 µs for a family. Finding a second unifier: 1.7–6.4 µs in ordinary cases
  (`unifiers_opus.md` §4).
- Exposure (`D/exposure/probe1.out`, `probe3.out`; HOL heap without hook subscribers): an unnamed indexed note 6.3–11.4 µs
  against 5.6–9.3 µs for the attribute alone; Sledgehammer's fact collection unchanged up to 100 instances, 284.5 against
  268.8 ms at 1000; crowding on a synthetic goal: of MePo's first 32 places instances take 4, 7, 12 at 10, 100, 1000 instances.
- Trees: the probes of `hhf_fable.md`, `premise_position_fable.md`, `assumption_and_solvers_fable.md` and `unifiers_opus.md`
  (of the last: u1, u2, u4) ran on the shared tree and on the stock worktree, with the same results; those of
  `argument_premises_fable.md`, `exposure_fable.md` and `D/probe/`, and the timings above, on the shared tree only.
  `dest_limit_fable.md`: d0, d1, d3, d4 gave the same results on both trees; the timings of d2 differ.
  `r3_fable.md`: r1, r4 the same on both trees; r2, r3 agree in outcome.
  `instance_names_fable.md`: n1, n2 on both, the rest on the shared tree. `priority_run_opus.md`: the shared tree.
  `major_premise_fable.md`: concept's tree; s1 on the stock worktree.
  `key_premises_fable.md`, `forward_format_auto_fable.md`: concept's tree. `concept_goal_last_fable.md`: concept's tree; s1
  on the stock worktree. `trigger_fable.md`: the shared tree; d5 and h1 also on the stock worktree.
  `name_conflicts_fable.md`: c1, c2, c2b, c5, c6 on both trees; c3 on the shared tree; c4 on concept's.
  `unnamed_argument_fable.md`: u1, u3 on both trees; u2, u4 on the shared tree.
  The reports of 2026-12-25 from 09:00 on name their tree where they are cited; their stand-ins of the walk ran on
  the stock worktree, and `shared_walk/`, `level_walk/` c1–c3 on concept's tree with concept's real code.

## 11. Considered and not taken

- Positions (a list of indexes) as the parameter of `template`: a position differs inside and outside a block (the axiom in
  front), so concept would have to renumber, while the block export of concept already carries term arguments (`cong "eq"`).
  Owner 13:35:35「但索引本身就是变动的，块内和块外的索引是不同的」.
- The instantiation with the argument's variables fixed and the trigger premise matched one way ("the argument is never instantiated";
  `argument_premises_fable.md` 1.2): the owner approved standard `RS`. The `match` flag of `Thm.bicompose` (pristine
  `thm.ML:2550`; `match_tac` uses it) would not give that instantiation: it forbids assignments in the theorem whose premise is resolved.
- The steps of `variable_import_opus.md` around the solvers, and hypotheses handed to a solver apart from its subgoal:
  rejected by the owner (step 6).
- No attribute for an instance one of whose premises is its own conclusion (B3): the package would judge what an instance
  means (step 9); it is handled where rewrite rules are made (section 9).
- Moving a concept trigger premise behind the rule's other premises when the rule is declared a template rule, for every
  rule (`major_premise_fable.md`; by `Concept.move_prems_last`, through a registry of the package for functions applied to
  a rule at its declaration). The package would keep `mon.memD` as `⟦?x ∈ car ?S; mon ?S⟧ ⟹ …`, and `fam` would give
  `⟦?x ∈ car (G ?i); ?i ∈ I⟧ ⟹ op (G ?i) ?x ?x ∈ car (G ?i)` with the right major premise (run m9); `elim`, `dest`,
  `consumes n`, `case_names`, `cases` and `OF` in a list then read the rule's own premises (runs m9, m3, m4).
  The owner does not want that move for every rule and sees the matter as concept's export (step 3).
- An error where the dest limit is reached at an application (`dest_limit_fable.md`, its first decision): under Minilang it
  stops a proof at its opening where an initial assumption is nested deeper than the limit. The owner suggested the
  warning, 2026-12-25 03:21:47:「3. 那建议别报错而是报告 warning，然后 the argument 丢弃。」.
- R3 as approved on the earlier way of instantiation, 2026-12-24 15:39:30 (4.2): an instantiation that gives a variable of the trigger premise a
  schematic variable of the argument is skipped. It replaced his candidate (a), "a fixed variable somewhere", which lets
  `?g ∈ S ⟹ monoid_hom G K ?g` and `?A ∈ 𝒞 ⟹ subgroup⇘G⇙ ?A` through and skips the harmless `0 < ?n ⟹ group (Zmod ?n)`.
  Under standard `RS` that wording says nothing, since unification between two variables has no direction:
  2026-12-25 02:52:34「RS 根本分不清是谁实例化到了谁！」. His own formulation for `RS`, 2026-12-25 02:49:06:
  「R3 如果你要做的话，就是在 RS 之前，先自己把 the argument's conclusion and the trigger's conclusion 取出来，后者的 indexes 加上前者最大的 index，
  这样两者 index 空间完全分开；然后自己调用 unifier 得到结果，然后看结果中是否有把 argument 空间的 schematic variable 直接实例化为 trigger 空间的，或者反之」
  「我还不是很确定 R3 到底好不好，可以 run a Fable agent 专项想一下，但我感觉没那么坏；我并不反对 R3」.
  The approved R3 keeps what this formulation skips and reads it off the instance (4.2).
- In the step of 4.3, two rules of `assumption_and_solvers_fable.md`:
  the protection of `PAj` that Isar's `show` uses (for a `PAj` such as `⋀x. x ∈ ?A ⟹ x ∈ G0`): dropped, `PAj` is taken as
  atomic;
  each `PT` closes at most one new premise, new premises and `PT` both taken from the last: replaced by the owner's
  priority. 2026-12-25 03:14:18, on that rule:「这个非常奇怪。哪里不对，非常不对。」
  That rule leaves row N10 as `(⋀i. i ∈ I ⟹ ?i1 i ∈ I) ⟹ hom (DS I (λi. G2 (?i1 i) i)) K (ds I (λi. f2 (?i1 i) i))`.
  Where the method `fact` proves the trigger premise from the argument, the report's step gives the instance of `fact`
  (16 of its 37 rows). Its cost (run a3): 5.7 µs at m = k = 1 against 2.2 µs for `RSN` alone; 17.9 µs at m = k = 2.
- In the step of 4.3, the priority run from the first: it differs from the approved direction in rows 9b, N5, 7c, N2c.
  N5 then gives `(⋀i. i ∈ J ⟹ ?i1 i ∈ I) ⟹ hom (DS J (λi. G (?i1 i))) K (ds J (λi. f (?i1 i)))`.
- For trigger premises with parameters or assumptions, `hhf_fable.md` 4.1 (its §7 item 6): some variables of the argument
  stand for the parameters, one each, and the argument's last premises are the trigger premise's assumptions, in order.
  It is not `RS`, and gives no instance in rows where `RS` is decided to give one (4a, 4b, 4d, 2, 3, 9c, 7c, 10c).
- Refusing trigger premises with parameters or assumptions (`hhf_fable.md` §7 item 5): rejected by the owner (4.3).
- A rule with such a trigger premise instantiated as the method `fact` closes a goal (`argument_premises_fable.md` 1.4, under the word "strict").
  Owner 16:17:28:「整条命题的合一不就是毫无从严吗？合一的话 `monoid_hom G0 K f0` 也能够合一到 `monoid_hom (?G i) ?K (?f i)` 啊」.
  Run: where the trigger premise has no assumption and the argument no premise, `fact` gives what `RS` gives
  (`D/probe/p5.out`; h1 rows 10a, 10b). 16:18:23:「你要高阶合一的话直接调用 RS/bicompose 都可以，不需要自己手动 lift 的啊」.
- Moving the concept premise of an exported rule (4.1 step 3). It was taken up while an argument's premises stayed on
  the instance and displaced the premise that `dest`, `elim`, `consumes`, `case_names` or `OF` mean, which he would
  not have as a limit, 2026-12-25 02:37:30:
  「不能接受。run a Fable agent 想一想办法，例如在导出时对这些 rule （也许我们可以识别其形状，识别到是 elim/case split rule 等时就把 concept premise 放在第二位之类的。
  这可能涉及到我们队 elim, case split rule 等的统一处理，但我认为值得去修改）」.
  Withdrawn on 2026-12-25 08:56:50, with step 1 of 4.1 in force (the times of this entry are of 2026-12-25):
  - The attribute `forward_format`, which put every concept premise of a stored rule behind its own premises; approved
    04:39:04:「批准 forward_format，采用不带数字的形式」. With it: its design (`key_premises_fable.md`: a mixed attribute,
    first in a list, in session Concept, `consumes` counted again); the two checks for a forgotten attribute and its
    automatic application to rules with cases (`forward_format_auto_fable.md`); that `dest`, `sym`, `trans` rules are
    then stored in two ways (accepted 05:51:10); that with the concept premises last no new word is needed for major
    premises (04:40:10; he finds the term "major premises" poor, 03:51:17).
  - For rules with cases: the block's premise behind the premises the rule consumes, counted in `consumes` (his
    proposal of 04:54:31; `cases_form_fable.md`, with zone E's copies leaving brought premises in place, `_` at any
    consumed premise, and instances keeping the rule's tags with the number n − 1 + m); the block's premise behind the
    cases (against it his objections of 05:13:41 and 05:16:50); where the subgoal of a concept premise stands
    (`concept_goal_last_fable.md`).
  - The changes asked of concept's zones for them: the export (zone A), a negative `consumes` counted over own
    premises from the end (zone B), copies that leave a fact's premises in place and notes found by their first
    concept premise (zone E).
  The runs of those reports (m1–m25, g1–g6, s1) are on today's stored rules of concept's tree.
- Arguments whose premises stay on the instance (the owner, 2026-12-24 15:00:04; `argument_premises_fable.md`), with what
  followed from them: the place of such premises, as `RS` puts them (`premise_position_fable.md`; 2026-12-25 02:37:30
  「赞同位置同 RS」; in front of the instance they were only in the order that `Proof_Context.export` gave,
  `argument_premises_fable.md` 1.3, `hhf_fable.md` 2.3); R1 as the refusal of `A ⟹ A`, read on the argument as `RS` instantiates it (`hhf_fable.md` §7 item 2);
  the new premises offered to the solvers; the number n − 1 + m of `consumes` after a template application.
  Replaced by step 1 of 4.1.
- The list of solvers (4.1 step 6), the owner's ruling of 2026-12-24 13:12:54, withdrawn by him on 2026-12-25
  (2026-12-25 08:41:51, 09:18:33) for post-processing hooks:
  「concept solver 的调用我想依旧可以支持，但是以一种通用的 solver 的方式（某种可配置的注册表之类，例如 a list of solver，
  在每次实例化消除一个 premise 后对剩余的逐个调用 the list 中的逐个 solver，每个可选择消除，或者选择放弃并交给下一个）」.
  With it: the type of a solver (a tactic `Proof.context -> int -> tactic` on the instance as a proof state, its
  first result counting only if it closes the subgoal; B3 under his delegation of 13:26:07); the one entry, the
  concept solver (「好」), and the `simplifier` condition solver kept out of the list (「赞同」); which premises are offered
  and when (`assumption_and_solvers_fable.md`: every premise but the waiting trigger premises, as subgoals of the
  instance, at every instantiation, all again at a later instantiation of a waiting instance); the rewriting into the writing of the
  place as a step of the package (step 8).
  What spoke against it (`post_processing_fable.md` 1.1): a premise that no solver closes stays as a condition, so
  nothing depends on the solving; and the package would decide which premises are offered, in which form and when.
- The owner's candidate (b) in a general form inside the package ("no premise of the argument fits a trigger premise"):
  `monoid_hom G K ?g ⟹ monoid_hom G K (c ∘ ?g)` gives a sound rule with a constant at its head (`argument_premises_fable.md` 3.3).
- The stop for chains (`recursion_fable.md`; approved 14:39:46): a rule was not applied again to a fact that came out
  of its own application. Replaced on 2026-12-25 by the walk with a limit and the loop detection (section 6). Not
  taken with either: a numeric depth bound (it cannot tell a deep hierarchy from a rule going round); forbidding
  chain rules (each law stated again at each predicate).
- For the walk (section 6): the limit also as a bound on size, as concept has it; a curve that stops at 5 or whose
  thresholds widen; the size of the instance itself in the count; the estimate as a bound; the order of arrival
  within a level; concept's extraction a part per level (it can be added later); against what one step makes, a
  bound on the argument, a bound read after `RS` alone and a time limit (`step_bound_fable.md` §3).
- Several trigger premises, with waiting instances (section 1, by his decisions of 2026-12-25 15:06:23 and
  2026-12-26 15:42:37:「好吧，我想是因为会有爆炸的原因」; `one_trigger_premise_fable.md`, stand-in
  `one_trigger_premise/emul_o.ML`, runs o1–o3, surveys in `one_trigger_premise/survey/`):
  - What went with waiting instances: their store and index; R3's two points on them; the record keyed by a tuple of
    arguments; the dependence of names and widths on the order in which facts arrive; a step for them in the loop
    detection. Closure over 24 facts with several trigger premises: 276 instances, 600 waiting instances, 64.5 ms,
    against 24 instances and 15.5 ms with one (run o3).
  - What is lost: the instance of two facts made by itself (composition, the closure of a transitive relation,
    restriction along a tower). The instance that keeps the other premise (`hom H ?K ?g ⟹ hom G ?K (?g ∘ f)`)
    proves the same goals once the other fact is cited (`using hf hg by simp`, run o2). Such rules are not to
    be template rules (`[owner]`, 3.2).
  - How common: the six marked rules and three chain rules of the planned library, and zone E's 168 withheld judgements,
    each have one trigger premise. Of 2,643 lemmas of HOL-Algebra 604 have two or more structure premises and 20 of
    those carry `simp`/`intro`/`elim`/`dest`/`trans`; 18 of the 20 are the lemma's own structure with one
    substructure of it (not touched: concept's hook removes the concept premise), 2 are two structures.
- A fact trigger for instances that nobody made, with an attribute `template_instance` (`trigger_fable.md`,
  `potential_instances_fable.md`): section 7, 2026-12-25 06:41:47.
- The owner's two candidates of 2026-12-24 15:00:04, which his words of 15:39:30 (4.2) name: (a) under Minilang the
  fact has at least one fixed variable or no schematic variable (replaced by R3); (b) at concept's table the fact
  has no concept premise (R4, now under R1).
- For names (section 7): primes for rules that end alike (`name_conflicts3_fable.md`); an alias for the short form
  (`name_conflicts4_fable.md`; 2026-12-25 10:12:51「alias 负担太重，反对。」); the chain rules' own names as segments
  (10:40:12, withdrawn 12:20:25); a name that arrives later bound too (11:35:11「就不用补绑了」); generated names made
  from a digest of the proposition (`generated_names2_fable.md`; 15:52:22), from a counter or from a fixed word.
  The times of this entry are of 2026-12-25.
- Serving the library's plain Isar steps at simp's moment (simp's handler returning the instances' simp rules) or by a second
  hook at `using`: the first serves `simp` only, recognises attributes by kind and reverses two decisions of the owner
  (2026-12-20 14:03:03: nothing is registered during simp; 2026-12-22 12:36:55: nothing is looked at by attribute name
  or kind). The owner turns the flags on instead (section 5).
- The indexed note for an instance made in a proof context (`exposure_fable.md`; section 7): the hook on indexed
  facts would run at every instance, inside the user's command and before the user's own fact is indexed;
  concept's function on it would have to pass instances over; and `fact` and literal facts would find
  instances. The note outside statement mode stands, and what it gives up is accepted by him (2026-12-27
  10:11:35, section 7).
- Changing the hook on indexed facts, now the template feature's own, so that the indexed note could stand (an
  argument that tells the package's note from the text's, or a hook at the end of a fact's attributes): the
  binding would have two forms, with and without the feature, for what the name already gives
  (`concept_integration_fable.md`, addendum §4; `[waits]` with the note of section 7).
- For the bound on one instantiation (`nested_bound_fable.md`): the β-steps left uncounted in the probe; the number as an
  option; a rule "not met" where its instantiation was not made; a warning per instantiation. `[waits]` with section 6.
  For its warning: three or more rules listed on one line (`"a", "b" and "c"`, the report's draft); he has
  them one per line, at most five (section 6).
- For the larger limit of a block (`block_limit_fable.md` §2): `Variable.is_body` as the test (every `assumes`
  of a goal would get the larger limit, and the flag is meant for the treatment of free variables); the
  calling command read from the thread position; the header's walk continued later; a pair of hooks in the
  command that raises `forward_app_limit` for the header. `[waits]` with section 6.
- For `template_instantiation (saturated)` (`saturated_fable.md`): the report's error at a rule declared later
  and at a merge (the declaration refused, the theory not begun) and its limit as a constant of 10,000;
  replaced by his decisions of 2026-12-26 10:35:06 (section 6). The bound on one instance as an error: not
  taken by his decision of 2026-12-26 10:32:26 on its point 4. Of its §7, `[waits]` with section 6: a loop found
  as an error; the limit by levels (120, as locales have it) or by the plain number of instances; no
  completion of saturated arguments at a merge; the mark on the fact handed over only; the command under a
  larger limit that stops with a warning; the mark read by every walk.
- From `open_ends_fable.md`, `[waits]` with the points of sections 5, 6 and 8 that it decides:
  - For the completion at the beginning of a theory (its §1): a mark with each argument that this completion
    took it up at this merge, as `Plugin` keeps what is finished (`Tools/plugin.ML` 147–165; it
    needs a new datum per argument, written exactly where nothing is entered in the record); an argument at
    its limit not due (it does not cover the dest limit or a hook failure); the function giving the theory
    back only where an instance was made (it then runs twice at every theory and gives its warnings twice);
    a bound on the rounds.
  - For the warning of a completion that is cut (§2): naming the template rule at which the limit was
    passed (it is not the cause, one of many, and changes with the order); a general "after a
    declaration"; no warning for a dest rule.
  - For what a completion says (§3): messages kept in the record and said by the really visible
    application of the same command (it does not exist for `add_rule` from ML); all warnings at the
    beginning of a theory; the saturated warning only where the theory is visible (an `interpretation`
    that declares a locale's chain rule could then cut a saturated fact silently); and likewise the warning
    of a loop that a template step cuts at a saturated fact under the rule of the other warnings of a walk
    (`impl_decide_sat2_fable.md`; run sat6 3d, 3f: a merge and an `interpretation` would then cut a
    saturated fact without a word).
  - For the widths (§4): widths for the fact handed over only (it gives up his word of 2026-12-25
    12:42:55); an argument's width computed on demand from the record below it (a walk over a graph that
    may come back to itself, at every hand-over); every argument on the way raised at each instance.
  - For the arguments of `apply_templates` (§5): either order accepted, or `K` before `(limit N)` (no
    Isabelle attribute takes its parenthesized option after a positional argument).
  - For the flag `auto_apply_templates_at_context` (§6): the header's flag alone, with the package reading
    the context's assumptions after the header (no place to act without a further change of Pure, and the
    raw assumptions carry no name hint, so the instances would get generated names in place of `h.R`); a
    new hook in `context_begin_nested_cmd`; the hook alone (a header and a goal's `assumes` cannot be told
    apart, run m1 of `D/block_limit`); everything the header indexes handed over.
  - For `add_rule` (§7): `binding: binding option` (an option type where Isabelle has a value for "no
    name"); zone E stripping the hint (the rule's name is lost in the package's warnings); a test by
    proposition across rules.
- For the attribute on a theory: the error also on a theory that is not visible, so that a stock named
  locale whose facts carry the attribute cannot be interpreted at theory level (T as approved on
  2026-12-26 09:28:29; narrowed by his decision of 11:58:28, section 6).
- For the completion below a fact handed over: "while the limit has room, as in every walk", and the
  completion of an argument handed over again as itself, counted from its own width (`completion_fable.md`
  §2.5); replaced by his decision of 2026-12-26 12:00:17 (section 5).
- For an entry that concept adds to a theory's table outside a proof: the template application as in a walk
  under the limit; he has one layer, as the default form of the command (2026-12-26 12:44:06, section 6).
- From the review of 2026-12-26 and the reports that decide it, `[waits]` with the points that they decide,
  except where a later word of his is named:
  - For the bound on one instantiation (`review_decide_mechanisms_fable.md` R21): the probe only at the rules
    of a class W, and at every other rule the size of what `RS` gave compared with the bound
    (`nested_bound_fable.md`, `nested_bound_after_fable.md`). W is the class of the rules that apply a
    variable of their trigger premise to an argument that has such a variable in it, applied or not, or that
    is an abstraction; it contains the class N of the rules that apply such a variable nested. Of the
    theorems with a premise headed by a constant and having a variable, W has 2,461 and N 1,393 of 10,479 in
    Main, 147 and 20 of 5,423 in HOL-Algebra, 309 and 83 of 5,475 in New_Algebra; chain rules and concept's
    withheld copies are in neither class, the homomorphism laws are in W. That way saves 4.6 to 22 µs per
    instantiation at the rules outside W, 0 to 8 % of a walk on the stand-in (section 6). For it, it keeps a
    class with its definition, a test at each declaration and a flag with each rule; two places where a
    result is refused, which must agree in record and warning; two meanings of "term size > 100000"; and a
    result above the bound that is built before it is dropped.
  - For the walk through the record (`review_decide_mechanisms_fable.md` R22): a mark of the declarations in
    the record, the "stamp" of `walk_record_fable.md` and `reconcile_fable.md`: new at each declaration that
    changes what a template step gives and at a merge, and kept with each fact handed over and each
    argument, so that a fact whose last walk ended with the mark of now, in a form that "covers" the form
    of now (by hand covers both forms, automatic covers automatic), is not walked. It needs an entry
    `new_stamp` in the walk's interface, to be called at declarations by other packages too; an entry
    `unfinished`, by which a step asks to be called again whatever the record says; and a mark of the limit
    on a node whose step said `left`. With the rules of section 6 it changes nothing that a user sees (0 of
    668 lines, run c1). It saves the walk through the record for a fact handed over again (2.4–3.6 µs against
    21–2,709 µs at 7 to 341 arguments, run c2), and only until the next declaration.
  - For the attribute among the arguments of a method (`review_decide_applying_fable.md` R17): the context
    given back unchanged where it is visible and not really visible. It saves those walks, but Isabelle
    resolves the names of a method's text in exactly those evaluations, so
    `by (use K[apply_templates] in ‹simp only: K.r0›)` then fails with "Undefined fact: K.r0"; and it narrows
    T. An error at that place: `by (simp add: K[apply_templates])`, which works, would fail, and refusing
    every context that is visible and not really visible would refuse a bundle and a stock named locale that
    carry the attribute, against his decision of 2026-12-26 11:58:28. The walk's result kept between the
    evaluations: it would have to live outside the context. He accepts the repetition (2026-12-26 15:28:07,
    section 6).
  - For concept's ancestors (ruling R20; run e1 of `D/review_1/defense_elegance-reuse-2`): nameless
    `template_chain!` rules in place of the way of fitting, the closest pair of mechanisms in
    this plan. A chain rule makes an instance, a way only a further argument. So with chain rules a family
    `?i ∈ I ⟹ grp (G ?i)` reaches no law at `mon` (R1); every concept fact gets one instance per ancestor,
    counted and recorded, also where no template rule fits (690 µs against 70 µs, reported); "No template
    rule applies …" is never said at a concept fact with an ancestor; a law at `mon (gm ?G)` is missed where
    the hook rewrites `gm G1`; and concept's store of entailments is kept a second time. With them a rule
    reached only through an entailment registered later would be completed; that is given up (section 5).
  - For where an error of a declaration is raised (`review_decide_declaring_fable.md` R3): also on a visible
    theory (`reconcile_fable.md` §5), with the failure stated: a correct lemma of `ordering` then cannot be
    declared in any theory on Main, and its author cannot mend it. A warning on a visible theory: the same
    lemma warns in every theory that imports GCD, with nothing to act on. The project's
    `Cong_Entailment.written_by_user` (a visible proof context, never a theory): it also speaks in the
    copies that Isabelle evaluates and drops, where a template rule does not have its stored form. Raising
    at every application, as the classical reasoner does: an interpretation fails over a rule that its
    author did not write there. No second check on the exported theorem: the case of an unnamed context
    becomes silently no rule on the theory.
  - For a rule declared again with another list (`review_decide_declaring_fable.md` R28): a registration
    number, the later registration replacing the earlier. Facts recorded before keep the old list's
    declarations and never get the new ones, two sibling theories with different lists still lose one, and
    whole lists applied again at every recorded fact undo a `simp del` on one instance. Only the new entries
    of a list applied to the instances already made: lists thread the theorem and cannot be compared entry
    by entry. Positions in the comparison of lists: the same text written in two theories would be two rules.
  - For `template_chain!` in a list (`review_decide_declaring_fable.md` R9): read as a plain chain rule; it
    ends in every run, but silently ignores a mark that the user wrote. The guard by the rule that the user
    declared: it needs the origin of every rule made by a list, and did not end on a theory with the
    completion (run d2 of `D/review_1/defense_walk-limits-4`). What `!` brings in counted against the limit,
    or a bound on the number of rules with `!`: against his points of 2026-12-26 06:29:30 and 09:33:24. All
    three attributes refused in a list: it gives up the ordered way to the instance of two facts; he allows
    `template` and `template_chain` there (2026-12-26 15:42:37, 3.2). The error raised when the inner
    attribute is applied while a list runs: a warning per instance, far from the declaration.
  - For the names (`review_decide_names_fable.md`). Up to three optional segments before `K` (its R12 and
    R30: the theory of the command and the base name of the locale where an instance becomes a fact of a
    named locale, the theory of the fact where an instance is bound outside it), in every order and
    number of them: refused by him, 2026-12-26 16:06:54:「好的，否决 9」. The error that they avoid is
    Isabelle's own for two lemmas of one name, 2026-12-26 15:59:31:
    「这个问题真的跟 template 的命名有关吗？此时你换成 B1 B2 里的同名的两个 lemma 不也会有这个错误吗？」; and of a
    name in which they come twice, 2026-12-26 16:06:54:
    「"T1.base.T1.base.h.Lib.r1" 为何会重复 T1.base？这太丑了」 (section 7).
    The sequence chosen by full names: `zh.hom_closed` changes its theorem in a later theory and in a proof;
    he has the name relative to the fact (2026-12-26 16:06:54, section 7).
    The names kept from `K` on, `K` included: below a sublocale with a prefix `K` is another name
    (inferred). A count per rule and fact: a prime for `rf.add.hom_mult` beside `rf.hom_mult`, against
    2026-12-25 13:29:38 (inferred). `K` never carrying the theory, and `K` read anew in the theory of the
    binding.
  - For `(limit N)` (`review_decide_applying_fable.md` R16): under a flag `(limit N)` can only raise the
    limit. The user then has no way to hold one fact below the option where a flag is on, which is where the
    library and TAT run, and the stop warning that the attribute has just given is out of date at once. No N
    recorded, and an automatic hand-over never taking up a walk that a hand-over by hand stopped: it loses
    the user's N where the walk at N did not stop and a rule is declared later (run l2 G2). The recorded N
    binding also a later `apply_templates` written without `(limit N)`: the plain attribute would mean two
    things. The hook passing over every fact handed over by hand: a rule declared later would not reach such
    a fact automatically. He has N staying with the fact (2026-12-26 15:30:49, section 6).
  - For the command in a block of a concept (`review_decide_applying_fable.md` R15): the command taking the
    block's premise off itself (a function that a target registers, or `of_concept` applied silently): the
    block would accept a fact that the theory refuses, against 2026-12-26 08:25:53, and it is a second means beside
    `of_concept _`. Concept keeping the facts handed over in a block and handing them over again at each
    opening and at each rule declared: every opening, so every `lemma (in C)`, then walks every fact ever
    handed over in that block, for instances that the theory already has, and concept would hold a second
    record beside the package's. The name from the theorem after the brackets: a derived theorem
    has no name hint, so every fact of a block would give generated names. The name from the reference as a
    string: a second way to compute `K` beside the hint. He has the name read before the brackets act
    (2026-12-26 15:30:49, section 7).
  - For the completion in a block of a concept (`concept_block_completion_fable.md` §4; run q1 of
    `D/review_1/decide_concept_block`). Not completed (point 4 of `review_decide_applying_fable.md` R15): a
    rule declared in a later
    theory, or met at a merge, silently has no instance at the facts of blocks, the theory's instances
    depend on the order, and the command written again at a later opening makes every earlier instance a
    second time (q1 F); he has them completed (2026-12-26 16:25:53, section 6). Not completed, with the
    theory keeping the block's entries: it cures only the repetition. The instance made on the theory from
    the stored form with the number of the block's premises, with no opening: it gives other theorems than
    the command (q1 C, at four rules: one the same; one with the block's premise twice; one extra instance,
    since `?S` is no longer fixed; one with the list applied to the wrong premises), and in a context made
    by hand the rule that itself carries the block's premise still differs, since concept removes that
    premise only where the opening made the axiom known to it. Making what is due at the next opening: the
    theory's instances would depend on whether somebody opened the block since, and every opening would
    check. The block of a context learned through hooks of the package that concept adds to: he has the
    dynamic dispatcher's standard way (2026-12-26 16:25:53, section 6).
  - From the joined stand-in's points (`standin_findings_fable.md`):
    - For `K` (A 1): `Name_Space.extern_shortest` applied to the name hint `N`, which fails for every fact
      of a locale handed over in the locale. Applied to the entry that the context reads it is the last
      step of the rule for `K` (section 7; `review_2/ruling.md` S13).
    - For an error while a list is read (A 2): under the one rule for the errors of a declaration, wrong
      lists are registered; with the sources reset after a failure the message is
      `Undefined attribute: "OF"`, and a clean form needs the package's own copy of the sources, a second
      reading beside Isabelle's (3.2).
    - For the distance 0 (A 3): the distance recorded with the hand-on and the chain of the first opening.
      The order of two commands then decides the theory (63 of 120 orders), against the sense of his
      decision of 2026-12-26 12:00:17.
    - For two lists on one theorem (A 4): "n was given" asked first (`fa.lw'` for the same theorem); a
      second binding in the later theory (two facts with one proposition, printed by long names); the
      short name read to test "holds" (it can read another fact's instance).
    - For a nested `template` in one command (A 7): the note before the record, with "for facts in the
      order written". The theory after one command is then not what the same command written again
      leaves, and it depends on the order of two fact names.
    - For the record's exception for a named locale (A 8): no exception (a fact of the theory handed over
      in a locale would be completed on every interpreting theory, against his "is not completed" of
      2026-12-26 10:32:26); the exception widened to interpretations in proofs and below sublocales (no
      test tells an interpretation from the locale's own opening); an error for a fact that does not
      depend on the locale (it would turn on whether a proof happened to use the assumption).
    - For a rule without a name (A 9): a name argument at `template`, new syntax for a case with two plain
      ways round.
    - For a list that fails at one instance by the command (B 15): a test at the declaration, by watching
      each attribute's kind as partial evaluation does; a mechanism for a rare order that also loses the
      tag.
  - From the points of the second joined stand-in (`standin_2_findings_fable.md`):
    - For the ways in an open block of a concept (A 1): the block's part read from the theory as it is
      now, with "in a block of a concept only citing works". A hand-over by hand in a proof then silently
      makes nothing while `simp` lacks the instance, and it needs a read path of its own, where context
      data gives "as of the opening" with no mechanism. The completion declaring at the levels of the open
      block: it runs on the theory and cannot reach them, and replaying lists is what ruling R2 refused.
    - For N in a second block with the same assumption (A 2): the next name on the theory (`h.r1'`) for the
      same exported theorem, two names for one theorem; stated as known, the block's command then leaves
      no name that reads its instance.
    - For a list that changes the theorem (A 3): the proposition before the list. One theorem then gets
      two names (`i.h.rs` and `i.h.rs'` both `U e`), or a second theorem gets none (`W a0 ∧ True`).
    - For two rules with `!` that hand one argument on (A 4): the first only counted as used (the order of
      the declarations decides, and a rule with two lists acts at distance 0 twice on a chain); none of
      them (two such rules then meet their own instances without end at distance 0, inferred); a way kept
      for each rule (the walk takes an argument once).
    - For the command's own "Duplicate fact declaration" (A 7): a check by the package before the note,
      with a text of its own (section 7).
    - For the entries of an unnamed context with an assumption inside a block of a concept (B 6): kept by
      dependency until that context ends. An instance noted in the inner context is exported with the
      inner assumption, so "met" would be false at the block's own level (inferred).
    - For `add_rule` (C 10): `binding option`, a second way to say "no name" beside the one Isabelle has.
    - For a nested `template` in the walk of the command in a block of a concept (C 16): the stored form
      registered in the walk, which would need concept's export inside the package.
    - For the block's own level (C 17): a search for the lowest level that lies in the block, which
      stands in for it on stock where the block is a nested context, or a third function of concept.
  - For the package's interfaces with other packages (`dispatcher_shapes_fable.md`):
    - For the hook on indexed facts: two functions on the hook, concept's and the package's, ordered by
      priorities agreed between two packages; the one hook between two packages then stays. Pure asking
      both packages by name: it needs a slot in `proof_context.ML` (`ROOT.ML` line 237, before the
      dispatcher at 256) that a later file sets, the first `dynamic_feature` request inside Pure, which
      nobody has run, and the library as a provider that also loads on stock, where `provide_feature`
      does not exist; it makes the base feature's Pure name its dependent, needs another export for the
      flags' test, and changes three `[owner]` points.
    - For the record: a name of the package's own for each function, provided by concept
      (`Template_Rules.fitting = …`), with which the package would hold no name of concept's. The dispatcher
      has one provider per name (`dynamic_dispatcher.ML` 98–101), so a second package that provides it makes
      every theory importing both fail with "Duplicate provider": a closed slot that looks open. One name
      per function: a name to approve and a request for each; its one gain is that a function added later
      needs no change of the record's type, and concept pins the package's version anyway, since it
      calls `hand_on` and the rest directly.
    - For the way of fitting: a table by priority, for one registrant.
    - For the post-processing hooks: a table of the package's own by priority, in the form of the
      project's `Hooks` (stock Isabelle has none), with `Template_Rules.add_post_processing`; his 「追认」
      of 2026-12-26 07:42:26 was given for it, and the point is B3's by his leave of 2026-12-27 05:12:35
      (4.1 step 6). With the table a package other than concept that wants to remove a premise of every
      instance by its own prover needs one line of its own, also on stock; the dispatcher's way, a
      second request line in the template package, and nothing on stock. No such package exists, and
      concept is the only one in this plan that has a hook.
    - For the step of another package: the step as a field of concept's record, looked up by the walk for
      nodes of concept's kind. Concept would hand a fact in and the package would call back into concept
      by name on the way of that same call; the walk would hold a map from kinds to names and know two
      kinds only; it saves only function values in the record. Closures in the record that hold the fact:
      they undo the trimming of 4.1 step 10 (428 MiB against 19 MiB, section 6).
    - For the reader of the header's flag: the reader in `Target_Context` and the export line moved
      behind line 286 of `ROOT.ML` (section 8).
    - For what one instance counts: the dispatcher's shape. It would make it one value for the whole
      import graph, two theories that each set it could not be merged, and it would not exist on stock,
      against his words of 14:47:53 (section 6).
    - For the opening of a block: `Named_Target.init_cmd`, which resolves the name through concept's hook
      `Other_Target` and reports positions (section 6).
  - For an instance whose rule's list hands it to concept, outside a proof
    (`Z/owner_items_2026-12-26/B3X/REPORT_fable_2026-12-26.md`): not handed to concept; it leaves a named
    theorem that states a concept fact which the intro table lacks, the state he refused at 2026-12-26 06:26:49, and
    makes `[simp, concept_intro]` act by half on a theory. Registered with nothing behind it: it holds
    concept's rules back at a count that is not full, and its result depends on the order (run c1 D1, D2). A
    new spelling for distance 0: `template_chain!` on the rule already opens the instance itself.
  - For the command in a local theory (ruling R1): the raw list given to the command's note. Every rule
    attribute then runs once more for each level, and in a block with a simp rule of its own the block and
    the theory get different theorems (`K.A.foo: Q c` in the block, `Q (f c)` after `end`; run d2 of
    `D/review_1/defense_isabelle-facts-1`), against his point of 2026-12-26 09:47:06 on what a chain rule
    hands on.
  - For the record's declaration (section 6, "How the command runs in a local theory", step 3): an entry
    kept wherever the argument arrives unchanged, on a theory at an interpretation too. A fact of the theory
    handed over inside a named locale would then enter the theory's record at each interpretation: the
    command at that fact on the theory would make nothing, and whether later rules complete it would depend
    on whether the theory interprets the locale.
  - Smaller ones; the number in parentheses is the ruling of the review, not a refusal of 4.2. The lists of
    the instances that a completion makes applied at the
    levels of an open block (R2): a log of completed instances for a gap that closes at `end`, and completion
    below theory level again. For a fact walked under a larger limit, the larger of that limit and the
    limit of now (R8): it moves the header's cost into every proof (43 ms against 0.16 ms, reported). One
    count for the whole completion of a declaration (R10): against his point of 2026-12-26 11:17:10. A limit of
    its own for concept's steps (R11): it breaks the one count. This is of a walk under the limit; in a
    saturated application concept's step has one by his words of 2026-12-27 (section 6). The command refused
    at an assumption of the
    block (R14): he accepted the case. Nothing stored where the trigger premise is an assumption of the
    context (R19): it loses the decided behaviour. No completion at a dest rule declared late (R24): it
    loses instances and leaves the index out of date for later template rules. One stored bit per argument
    for the messages of a second hand-over by hand (R18): the error is per part of a fact and depends on
    the rules of now.
- From the re-review (`D/review_2/ruling.md`), `[waits]` with the points that it decides:
  - For two ways to one argument at distance 0 where the rules with `!` make a cycle (S6; walk-3; runs g1
    and g2 of `D/review_2/defense_walk-3`), two remedies:
    - An argument taken on every way that reaches it. With k diamonds one behind the other the visits grow
      as 2^k, also where there is no cycle: at k = 10, 31 arguments and 4,093 visits for the same 41
      instances. It is paid again at every repeated hand-over, and distance 0 is not under the limit. In
      Main's class graph `field` has 2,675 ways to 56 classes.
    - Another way looked at only where the guard refused a rule, comparing the refused rules. It gives one
      result in all orders of the four surveys run (E, H, G, S) and no further visit where there is no
      cycle. It is a second look in the walk, about 20 lines, which the estimate and the test whether a
      fact has anything to do would have to follow, for a rare case. It is the one to take if he wants
      a theory's instances independent of the order there too.
  - For the second check of a declaration (S21; declaring-3): a look-up in the target's store, whether it
    has the exported rule with that trigger premise, with an error where it is missing. It refuses right
    declarations, since Isabelle applies the attributes before `template` again to the exported theorem:
    `lemma l [simplified, template on "A _"]` in `context fixes n assumes "1 ≤ n"`, whose rule on the
    theory has `Suc 0 ≤ ?n` in front, and `lemma l [rule_format, template on "A _"]` in
    `context assumes "∀x. A x ⟶ B x"`, whose rule has `⋀x. A x ⟹ B x` in front (runs P1, P2 of
    `D/review_2/defense_declaring-3`: "the target does not have the rule"). A rare silent case for a
    frequent wrong error.
- From the points of the third joined stand-in (`standin_3_findings_fable.md`; the controls are switches
  of `D/joined_standin_3/decide`), `[waits]` with the points that it decides:
  - For the recorded `K` (A), three ways:
    - `K` carried through the morphism always. The theory then keeps instances under `i.k2`, a prefix
      that ends with the block, and no fact stated later with that proposition gets other names (ruling
      R31): after `end` the command binds `i.k2.ra`, and `k2.ra` is "Undefined fact" (control `A_K=0`).
    - The name under which the context reads the fact now, always. It breaks ruling R31 and the sequence
      of names across theories where a fact is read as `TA.fa`.
    - The locale's entry not kept under an interpretation with a prefix, so that the command makes
      everything again. It reverses the case (b) of section 6 and makes instances twice.
  - For what the command's declaration writes (B 2): what this walk counted, added. It is exact for the
    theory, but counts twice in a block where the header's attribute and then the command made the same
    layer, and it is not safe where Isabelle applies one declaration twice to one context, as with two
    interpretations of one locale (inferred).
  - For a fact handed over again at which the walk settled nothing (B 3): the fact always written as
    handed over. After `end` the theory then has the fact with nothing made, and the declaration of a
    later rule makes the whole first layer as a side effect (control `B3_ALWAYS=1`: 3 instances made at
    `declare rd [template]`).
  - For `is_instance` in the tag's first state (B 4): no. An automatic application would then take an
    instance as an argument while its list runs (inferred; the control changes none of 502 expectations).
  - For `add_rule` (B 8): the binding as an option, as at C 10 of the second joined stand-in (above).
  - For the warning of a saturated completion that is cut (C 1): once for a limit, under the rule for the
    stop of a walk. The author of a second late rule is then not told that the fact lacks its instances.
    Also the warning only where the fact is still due for the declared rule: it misses a cut behind an
    instance that a late chain rule made at the fact itself (inferred from the stand-in's code).
  - For a fact named in a list (C 2), three ways:
    - The test at each instance alone (`Thm.undeclared_hyps` on the instance, which then counts as a
      list that failed; `review_2/ruling.md`, "Met in passing"). The theory keeps a rule that warns at
      every fitting fact for good (control X1), and in a block that only fixes variables the test sees
      nothing and the command at a fitting fact fails as a whole (run c2 X3). It is the one to take if
      he wants no new error, with that failure stated as known.
    - The theory's copy silently no rule. A fact with a variable that the block fixes cannot be told on
      the theory, so there would be two behaviours.
    - The package carrying the values itself. The theory's application has no morphism, and the package
      adds no carrying of its own (3.1).

## 12. Waiting for the owner

To know first: where the loop detection is asked, with the cut of a loop of template rules at a saturated
fact and the case of a rule with `!` that makes its own instance larger (items 47 and 50); what the stage of
the probe decides, with five things to know (item 48); what the stage of the index of the opened arguments
and of the generated names decides, with five things to know (item 49); what the points left by the
implementation, the two reports on the saturated form and the reports after them decide (item 50); what
the review of the code, its re-review and the reports beside them decide, with eight things to know first
(item 51); what the third stage of the implementation, its review and the reports that followed them
decide, with six things to know first and one question that is not needed for the package (item 52). The
package's texts, the names that this plan does not give and the two words are B3's and decided (item 13).

Decided by a report or proposed by B3, waiting for his word:
1. The bound on what one step makes (section 6), as `nested_bound_fable.md` decides it and, for the rules at
   which the size is probed, `review_decide_mechanisms_fable.md` R21; each point his to overturn: the size
   probed before `RS` at every rule, with no class of rules and no size compared after `RS` (the report
   suggests accepting; the cost is in section 6); each β-step counts as a symbol in the probe; the number is
   a constant; a rule is met where its instantiation was not made; one warning for each fact handed over
   (`impl_decide_2c_fable.md` A 4); where the probe finds several unifiers the instantiation is skipped
   without `RS`. To know with the first: an instance of
   at most 100,000 symbols is refused where its symbols and β-steps together pass 100,000, a band of a few
   symbols below the bound.
2. The algorithm of generated names (section 7). For him, of `readable_names_fable.md` §6: Greek letters and
   subscripts; numerals; no name for the fact itself. The package has: Greek letters and subscripts kept as
   Isabelle symbols (`mono_\<phi>`, `mono_f\<^sub>1`); a numeral by its constants (`less_eq_x_numeral_Bit0`
   for `x ≤ 2`); no fact `K` bound (`impl_decide_2d_fable.md` E 3).
3. Of `template` and `template_chain` in a rule's list (3.2; `review_decide_declaring_fable.md` R9), what
   goes beyond his allowance of 2026-12-26 15:42:37, each point his to overturn: the checks of the rule that
   a list makes are made at each instance, and an instance that fails them is silently no rule; the error
   for `template_chain!` in a list is raised at any depth of lists, by the parser of the outer attribute;
   the contract of `add_rule`.
4. How an instance is kept in the context (section 7). Three cases (`walk_record_fable.md` §8 item 1):
   the package notes and indexes it (`exposure_fable.md` §6 item 1); it binds the name without indexing
   (`concept_integration_fable.md` §2); it notes nothing. That the package binds the names is what his decisions
   on names from 2026-12-25 11:35:11 on presuppose (an inference, not his words). The second
   stands (item 22).
5. How the order of binding goes under the walk: names bound when the walk ends, those farther from the fact
   handed over first (the deeper levels first; within a level those reached through more hand-ons at
   distance 0 first; section 7; `bfs_activation_fable.md`, `standin_findings_fable.md` A 5).
6. How the package learns the name for an entry that concept hands on (sections 5 and 7): concept gives the
   theorem it received, through `hand_on`, and the package reads the name from it (`concept_integration_fable.md`
   §4). With concept's function first at an indexed fact, the instances at a stated concept fact are made
   in concept's walk, so it is needed for their names.
7. Whether plain Minilang prints an unnamed `if` as `that(i)` (section 7).
8. What is said for stock Isabelle about the tactic provers and instances of rules without a name (section 7;
   `potential_instances_fable.md` §8). Who fixes it is the question of the zone of `sledgehammer_fact_trigger` (the
   session B5, by the owner's word of 2026-12-25 09:14:53 as concept B1 reports it). As B5 reports, its fix (the
   tactic provers can use an unnamed local fact with schematic variables) is in `Isabelle2026/daily` since
   2026-12-26 04:37 UTC (456c1cc), so in the shared tree and in concept's tree, and on conda in
   `isabelle-sledgehammer-fact-trigger` 2026.0.6; stock Isabelle stays without it. For this package the
   item falls away with the note outside statement mode (item 22; section 7): an instance of a rule
   without a name is not noted.
9. `exposure_fable.md` §6 item 3, the rest: the name at the opening of a block is zone C's and E's question.
10. `exposure_fable.md` §6 item 5: auto_sledgehammer adds the indexed facts to the pool of its fast MePo; wanted for
    unnamed instances only. It is that zone's to ask him. For this package the item falls away with the
    note outside statement mode (item 22; section 7).
11. Of 3.1, as `pattern_reading_fable.md` decides it: the pattern read by names; no pattern, the first premise of the
    stored rule; a pattern for the conclusion or for the whole premise; a second pattern is an error; no
    warning for a pattern that fits several premises (its §6). In an unnamed context (rulings R19 and R13):
    the trigger premise is selected in the exported form, but the rule kept in the context is the lemma as it
    stands, and only a trigger premise that is an assumption of the context is put back, by
    `Thm.implies_intr`; in a statement the rule is the theorem as it stands.
    For him in it: `?K` in a pattern means the rule's `?K` where the rule has a variable of that name, which is
    narrower than "a schematic one" of his words of 2026-12-24 14:01:02.
12. In concept B2's session (design B 38.1), of zone B's points on the walk (section 6): not decided there,
    that a node of concept without an estimate is taken last in its level.
17. Whether Minilang's INIT and AoA's context listing show the instances or pass them over by `is_instance`
    (section 7; `instance_names_fable.md`).
18. To be seen by him: a fact that a walk had opened and that is stated later under its own name `k` gives no
    `k.leD`; its law exists under the first fact's name (section 7). With it (ruling R31): a chain rule
    declared later, for example in an import, can make an earlier fact reach `k`'s proposition first, and
    then a `k.R` that read the law is "Undefined fact"; the sentence of the documentation on it (section 7).
19. Section 5, as `callers_fable.md` decides it: Minilang's order, the whole batch first; the flag as a
    configuration option, with an attribute of its name where the hook is missing; at an indexed fact
    concept's function before the flag's (by which means: item 43).
20. As the reports of 2026-12-26 decide them, each his to overturn:
    - `dest_table_index_fable.md`: the table of dest rules is `Thm.item_net_elim`, in place of a table from a
      connective to its theorems; one dest step applies each dest rule that fits (it rewords the sentence of the
      guard he approved); R5 also refuses a trigger premise with one of its own parameters at the head of its
      conclusion; a theorem without a premise registered as dest rule is an error of the package's own; the atomic
      check reads the conclusion, one-way; `template_argument_dest del`; the index; the step of 4.3 without a clean-up.
    - `walk_record_fable.md`: the record and its key; the order of the names that of making, the list, the
      tag, the names fixed and bound when the walk ends (4.1 step 9; item 45, S3); the list applied where
      nothing is visible; the form is that of the fact handed over
      (item 44); a fact restated with
      another variable name is an argument of its own; at a merge the width is the larger and nothing is made;
      its §8 item 6 and §0 item 4, which are in section 6.
    - `review_decide_mechanisms_fable.md` R22: nothing in the record says that a fact or an argument is
      settled for the declarations of now; a fact handed over is walked through the record every time, at the
      cost per repeated hand-over given in 4.1 step 10; the interface of the walk without entries called at
      declarations. The report suggests accepting.
    - `registries_fable.md`: the way of fitting gives rules; `add_rule` and `del_rule`; no template rule
      for a copy whose variables stand in several concept premises; two rules of one lineage are two rules.
    - `reconcile_fable.md`, on the points where five reports of 2026-12-26 disagreed: facts handed over
      together are one walk, each with its own count; widths are raised on the way from the fact handed over
      only; the walk's signature; the entries that concept puts for one fact are named as the parts of one
      argument; "the same rule" in the record is the rule's key (section 8), not a serial of its declaration;
      where a hook fails, the rule is entered nowhere at that argument and the instantiation is tried again
      (4.1 step 6).
    - `short_names_fable.md` §5: characters counted as printed; a symbol never cut; the first symbol always
      whole. To be seen by him in it: at the bound he asked for, a number is the normal case and New_Algebra's
      facts share names (its item 4).
21. The completion (section 5; `completion_fable.md`, `open_ends_fable.md`). Waiting, of the reports:
    - The completion at the beginning of a theory is made once for the theory, and what it leaves is taken
      up when it is next handed over; what a completion says and where (item 26).
    - A change of the table of dest rules (declared late, removed with `del`, merged; ruling R24): the opened
      arguments are taken apart again and, where their parts change, handed over again. The one exception:
      an instance that a rule gave at the whole fact before the dest rule was declared stays, so that the two
      orders differ by surplus instances.
    - To accept with it: two theories that each complete a pair leave two facts with one proposition in a
      theory that imports both; an instance completed later can differ from the one the other order makes where
      the list has `simplified` or a hook removes what it then knows (inferred); not completed
      either, a rule that an argument reaches only through an entailment registered later; in a block that is
      open when a completion runs, what the instance's list declares acts only after `end` (ruling R2: the
      ways are to cite the instance, to hand the fact over in the proof, or to write the command again).
22. After zone B's check of the reports against concept's code (by concept B2, 33 claims,
    `Z/shared_walk_check/REPORT_interface_2026-12-26.md`; no run of the
    reports is contradicted), as `concept_integration_fable.md` decides:
    - The note that binds an instance is not an indexed one (section 7), in place of the indexed note of
      `exposure_fable.md`. Given up: `fact` and literal facts do not find an instance; an instance of a rule
      without a name is not noted and not found by premise selection in a proof. Kept: an instance with a name
      is found by its name. `[owner]` Accepted, 2026-12-27 10:11:35:「可以接受」.
    - The way of fitting at a trigger premise `concept ?S` whose `?S` has no type of a concept: one
      instance per view level, where `fill_concept_premise` gives one (section 8). `[owner]` Accepted,
      2026-12-29 03:12:51:「可以，接受每层一个实例」. The
      other way is a registered function that is given the trigger premise and returns the fact that fits it, which
      is asked per rule of the store (24–34 µs at 1,000 rules against 0.6–0.8 µs), gives the loop detection no
      rule and gives nothing for a family.
    - To know: a fact that an extraction has put, stated later as `k`, gives no `k.R` (item 18, now more
      common: a global concept fact restated in a proof is the theory's argument, and its instances are under
      the global fact's name).
    - Decided by it, each his to overturn: `hand_on` and the place of concept's hand-over; every registration
      handed on; the step of concept's node called in every walk that reaches it (as
      `review_decide_mechanisms_fable.md` R22 has it, section 6), but in the walk of a command where the
      record has the node (item 25).
23. One layer only outside a proof (section 6), the verdict of `theory_first_layer_fable.md`: on a theory one
    layer only, a chain only at distance 0, read as "outside a proof". For him, of what his decisions on
    the command, the completion, the attribute and concept's entries leave of it (section 6):
    - where the depth is one layer, an instance whose rule's list hands it to concept (`concept_intro`,
      `extract_concepts`): decided by an agent for him (zone B's Fable agent, section 6). The list acts as
      everywhere; concept takes the instance as any concept fact handed to it while a walk runs; what
      concept puts for it is behind the first layer and is not opened by the templates. Beside his passage
      of 2026-12-26 12:44:06 stands the clause that "every entry … gets its first layer" holds for a fact handed to
      concept itself. Accepted with it by that agent, his to overturn: three rare cases where the order of
      declarations shows in the template instances (O1–O3), with a repair that is not ordered. It is
      concept B2's to carry to him. With the two states of the tag the same holds by the command as by the
      completion (item 45, S2). Beside O1–O3, one more place where the order can show, in the rules with
      `!` alone: item 45, S6;
    - in the default form of the command, at a chain rule without `!`: nothing said (the report's
      suggestion), or a line of information, whose text would be his;
    - to know: for the default form the library's three chain rules need `!`.
24. Of the attribute and the command (section 6), the points tagged `[waits]` there:
    - what the attribute does at each kind of command (the table, from `open_ends_fable.md` §8 and, for a
      theory that is not visible, from `visible_theory_opus.md`), and the two points known with his rule of
      2026-12-26 11:58:28: `open_bundle b begin … end` around a declaration with the attribute is not
      refused; in a stock named locale the order of the lemma and the `interpretation` decides;
    - how the command runs in a local theory (ruling R1: one walk, the list evaluated once, one note through
      `Specification.theorems`, the record written by one declaration), with the exception for a named
      locale, a block of a concept and an instance context in what that declaration keeps, and the details
      of the default form;
    - the order `apply_templates` [`?`] [`(limit N)`] [`K`], and of `(limit N)` what goes beyond his decision
      of 2026-12-26 15:30:49 (section 6: N is in the record of the context; per fact handed over; the ML
      values record N alike);
    - of `block_limit_fable.md`, what goes beyond his decisions on the header of a block (2026-12-26
      10:34:19, 10:42:17): the flag is set around the whole header, and `class` and `context L begin` do not
      set it; the limit of a fact handed over is read once, when its walk begins; without the feature's
      patch the attribute by hand in a header runs under the ordinary limit.
25. `template_instantiation (saturated)` (section 6, `saturated_fable.md`):
    - Waiting: what holds after a warning of the completion, as the report's second part has it; the
      warning given at each declaration or merge whose completion is cut is in item 46, C 1.
    - Waiting, of the report: the limit read as the walk's count, with the
      curve; at a merge, a fact handed over saturated due again where an argument of its set of facts has
      handed on an argument whose set lacks the fact (item 46, B 6); how the form is written and parsed;
      a locale as the one source of its instances.
    - Waiting (`impl_decide_2b_fable.md` A 1; item 47): the loop detection not asked for a template step
      below a fact handed over with its first layer only. To know with it: a rule with `!` that fits its
      own instance again gives by the default form its instance twice, the second not opened, and no
      warning; in a proof, and by the saturated form, it gives one round and the warning.
    - Waiting, of the re-review (item 45, S4): what the record keeps for the form. With each argument the
      set of facts handed over whose walk reached it, and with a fact handed over saturated its N; an
      argument is saturated where one of its facts is, and has no mark and no number of its own. A
      completion hands each of those facts over again in its own form and under its own N.
    - Waiting, of `open_ends_fable.md` §2: the warning names the declaration that caused the completion,
      and at the beginning of a theory it names no rule.
    - Concept's step inside a saturated application (section 6): decided by him on 2026-12-27. Waiting
      (`impl_decide_sat_fable.md`, `impl_decide_sat2_fable.md`): how the walk gives it; the walk that the
      command's note begins for the list of an instance (its count, its chain, that it says nothing); the cut of
      a loop of template rules in the saturated form at the command (B3, under his leave of 2026-12-27
      09:09:58; in a completion the cut is decided by him, 2026-12-27 11:42:02, section 5), what the
      record has of it, where it is said in a completion, and what is known with it. For him to know: item
      50, with the second case beside his sentence of 2026-12-26 12:00:17 (section 5).
      The step of concept in the default form of the command: decided by him, 2026-12-27 11:40:32. Waiting:
      its reach, every walk of one layer (the completion at a fact of the default form; an entry that
      concept hands over on a theory), decided by B3 under his leave of 2026-12-27 12:33:21 (section 6,
      "Concept's node at a full count"); and (`impl_decide_sat3_fable.md`) that the walk of a command passes
      a node of another package that the record has, and what is known with it; that the walk that the note
      begins writes no widths.
26. As `open_ends_fable.md` decides them (2026-12-26), each his to overturn:
    - the completion: at the beginning of a theory it is made once for the theory, and what it leaves;
      what a completion says and where, as an automatic application, on the theory (section 5);
    - the widths written when the walk ends (section 6);
    - the order of the arguments of `apply_templates` and its parsing (section 6);
    - the flag `auto_apply_templates_at_context`: its mechanism where the feature's patch is missing; that
      the package acts through the hook on indexed facts and knows a header by the header's flag; the test
      by `Assumption.all_prems_of`; what the package offers concept's zones A and C (sections 5 and 8);
    - `add_rule`: an empty binding means no name, with a function of the signature for the default from
      the name hint, and at a key that is registered it leaves the name as it is (items 44 and 46); two different
      rules that give one proposition under one fact each make their instance (sections 6 and 8);
    - a node of concept always begins, and the interface as it stands meets zone B's request to refuse a
      step of its own by size (section 6).

From the review of 2026-12-26: what its four reports hand to him, each with the report's proposal. The
numbers 27 to 31 and 33 to 35 are not in use.
32. To be seen (section 8; `review_decide_declaring_fable.md` R28): another list is a further rule.
    `declare foo [template [simp]]` after `lemma foo [template [intro]]` adds a rule and does not replace. To
    replace: `[template del, template [simp]]`. A theorem declared with n lists makes and counts n instances
    at each fact. Suggestion: accept.
    With it (`review_2/ruling.md` S15): two lists are the same where their text is equal and the values
    that their tokens carry are equal where they can be compared (facts by their propositions, terms,
    types). So the same text with other facts is a further rule too: a rule with `[template [OF eq]]` in
    a locale interpreted twice gives each interpretation its own law under its own name. Known: the same
    text naming a dynamic fact that differs in two theories is two rules after their merge.
36. To be told in one line (section 6; ruling R14): his 「6. 接受」 was given on "a conditional simp rule". At
    an assumption of the block itself the exported instance is the template rule itself at that assumption,
    with its list declared for it in the theory; the way that stays inside the block is the header. For an
    exported instance whose conclusion is among its premises, what the session "mksimps" has committed
    is in item 42.
37. As the review settles them with B3, the author of this plan (`D/review_1/ruling.md`; each `[waits]` in
    its place, his to overturn; the numbers in parentheses are rulings of the review, not the refusals of
    4.2):
    - 3.1 and 3.2: the form of a rule inside a context and in a statement (R13, R19, in item 11); how a
      list is read, with a list that fits only some instances refused at the declaration (R4); the
      values of a list at an instance, and a term that the list carries, checked as a fact named in the
      list is (`list_values_fable.md`; item 51);
    - 4.1: the messages of a hand-over by hand decided from the fact and the rules of now (R18); the record's
      theorems stored through `Thm.trim_context` (R10); the merge of the record (R27);
    - sections 5 and 6: the walk asks what is to be done before the count, and a fact counted under a
      larger limit gets nothing below a chain rule without `!` in a proof (R8); in a batch each fact goes
      through the arguments itself (R7); the distance kept with the hand-on (R6; how it is asked, item
      40); a chain rule not applied to a family (R20); the interface of the walk and of `add_rule` (R25);
      no limit given with `hand_on` (R23); one rule for every change of the table of dest rules (R24);
      concept's count with the curve when it joins the walk's count (R11); the cost of a saturated completion
      that is cut (R10); the command in a local theory (R1, item 24) and in a block that is open at a
      completion (R2, item 21);
    - section 7: the command in two blocks with an assumption of one name (R5); a `k.R` that is missing or
      taken away (R31, item 18); the order of `K.R(1)`, `K.R(2)` (R32); the semantic database reached by
      global names (R33);
    - sections 8 and 14: the record `Template_Rules.minilang` (R35); the order of work and the tests (R29).
38. B3's own points, each his to overturn:
    - of `template_chain!` (section 6): the chain rule's own instance is made and named as that of a chain
      rule without `!`, and the distance is from the node that made the instance, so that at a deeper node
      what a `!` rule hands on is part of that node's step;
    - at a change of the table of dest rules (section 5): "each opened argument" is a fact handed over and,
      below a saturated fact, every argument; an argument that the default form recorded as handed on and
      not opened stays so;
    - beside his point that a rule such as composition is not to be a template rule (3.2): such a rule is a
      backward rule, and each of the three kinds lost with one trigger premise is of that kind;
    - the question of the loop detection is asked after the post-processing hooks and after the look-up of
      the propositions given (4.1 step 6, section 6; `impl_decide_2b_fable.md` B 5; item 47);
    - where the outer attribute of a list with `template_chain!` is `template_chain`, the approved error
      prints that name in both places where its text has `template` (3.2). A proposal for his text with it
      (`standin_2_findings_fable.md` C 11): at a deeper nesting the attribute printed is the one in whose
      list `template_chain!` stands, not the outermost, so that
      `[template [template_chain [template_chain!]]]` prints `template_chain`;
    - where `apply_templates` stands in the list of a `template_chain`, the error names
      `template_chain` and ends "a chain rule does not need it" in place of his advice to use
      `template_chain` (3.2);
    - known with his refusal of the optional segments (section 7; run l2 of `D/lemma_in_locale`): where the
      command was given for one fact in two related locales, or two sibling theories each added a further
      instance of one name at one locale's fact, a later theory-level `interpretation` fails with
      Isabelle's "Duplicate fact declaration", as for two lemmas of one name; two facts of one base name
      from two theories whose instances are bound in a third theory get their names in the order of
      binding, so that `fa.R` may read the instance of the fact that `fa` does not read. The command
      itself fails in the same way where the theory already has an interpretation under which the new
      instance gets a name that is a fact there (`standin_2_findings_fable.md` A 7; item 44): after
      `interpretation i: base e` and `template_instantiation i.h`, `template_instantiation (in base) h`;
      the parent's command after the child's command and an interpretation of the child. In the other
      order, the locale's command first, nothing fails until a rule is declared later: the completion
      then binds `i.h.R` on the theory, and the locale's command written again fails likewise. The way
      that always holds: the fact is handed over in one of the two places under a name of its own, stated
      before it is handed over (on the theory `lemmas ih = i.h`, or `lemmas (in base) hb = h`); stated
      afterwards it does not help. After the error: the command in the next theory, or
      `lemmas (in base) hr = R[OF h]` (`review_2/ruling.md` S12; section 7).
39. `[waits]` Decided by B3, to whom he left it (2026-12-27 07:04:27:「交给你自决」; 3.2;
    `standin_findings_fable.md` A 2): an error while an attribute list is read is
    taken as an error of the attribute's text, raised where Isabelle reads the list, and not as one of the
    checks that his rule of 2026-12-26 16:02:54 places (3.1). It still comes only at the user's own command.
    It shows in two places: `bundle bb = ab [template [OF nofact]]` is an error at the bundle, not silence;
    a `lemma` in a block whose list names a fact of the block is "Undefined fact" at the lemma, not a rule
    silently missing after `end`. Not taken: the package's own copy of the
    attribute sources: with Isabelle's, a list that failed silently is registered by the next application.
    At `lemmas` and `declare` in such a block the list reads; a fact in it that rests on the block is
    there an error of the checks that his rule places (3.1; item 46, C 2).
40. As `standin_findings_fable.md` decides the points of the joined stand-in (its A 1–9, B 1–16 and C 1–5;
    each `[waits]` in its place, his to overturn). To know of them:
    - A 3 (section 6): his guard "once on a chain" is read on the way of each walk.
      `template_instantiation g0` then `b0` and the other order then give the same 7 instances in all 120
      orders; with the distance recorded at the hand-on 63 of 120 give 5.
    - A 4 (section 7): one theorem gets one name, however many lists and in whichever theory a list is
      added. It is his order of 2026-12-25 ("holds this very theorem: nothing" first) with the name
      relative to the fact. The theorem is the theorem as it comes out of its list (item 44, A 3).
    - A 9 (section 8): `declare r [template]` inside a block or a locale gives a rule without a name, so its
      instances have none; `lemma r [template]` and `lemmas r' [template] = r` name it. The other way is a
      name argument at `template`, which would be his to approve; not suggested.
    - C 2 and C 3 (3.2), of the nested `template` he allowed: its instances take the short name `K.t`, and
      can leave the outer rule's instance at `K` unreadable by name; in a block with assumptions the inner
      `template` needs a pattern.
    - A 8 (section 6): a fact of the theory handed over inside a named locale: on the theory the command
      makes `pe.R`; in a proof that interprets the locale, and below a `sublocale`, the instances are the
      interpretation's (`j.pe.R`) and `pe.R` is no name; a rule declared later there names its instance
      under `pe` (item 46, A).
    - The others: `K` is found by the shortest end of the name hint under which the context reads this
      theorem, and is the shortest name of the fact that this end denotes (A 1, section 7; item 45, S13);
      the order of binding within a level and when what a rule with `!` hands on is opened: after the
      node's own rules, and at level 0 after the own rules of all the facts handed over together, so that
      of two facts of one command the law is named after the fact itself in both orders
      (A 5, A 6; 4.1 step 9, section 6; item 45, S7); the command writes the record before the note (A 7,
      section 6);
      the limit per fact in a batch, the name of an argument opened in another fact's walk, the orders of
      rules and of recorded facts at a merge, what the record's declaration keeps and carries, a list by
      the command (B 1–16; sections 4 to 6); a theorem of the theory declared without a pattern in a block
      with an assumption (C 4, 3.1).
41. The completion in a block of a concept and in an instance context (section 6; "completed" is his,
    2026-12-26 16:25:53). As `concept_block_completion_fable.md` decides the rest, each his to overturn:
    - the mechanism: the theory keeps the block's part of the record under the block's name; the completion
      opens the block on the theory, under `Sign.local_path`, hands the facts over again there and closes
      it; its costs (section 6). The block's part is context data, so an open block has it as of its
      opening (`standin_2_findings_fable.md` A 1; item 44);
    - not completed stays for an unnamed `context fixes … assumes … begin` written inside a block of a
      concept, as for every such block (it cannot be opened again), and for a named locale;
    - to know: a fact of the theory handed over inside a block is the block's. Its instances carry the
      block's names and are completed there, and the theory's record does not know it. Who wants the
      theory's instances writes the command on the theory;
    - to know: the approved warnings of a saturated completion that is cut print such a fact as the block
      has it (`"hom 𝒮 𝒮 id"`) and do not name the block. A text that names the block would be his;
    - of the dynamic dispatcher's way for the block of a context (his, 2026-12-26 16:25:53): the two
      functions are the fields `block_of` and `open_block` of the record that concept provides; their
      types and the names are in item 43.
42. From other zones, as they report, each `[waits]` in its place: concept sets the header's flag at every
    opening, by its own path, exactly where `auto_apply_templates_at_context` is on, the flag and the
    options read in the theory at the opening (concept B2; section 5); the trigger premise of a withheld
    copy, with its second clause (E2 and its Fable agent; section 9); one template rule per lineage, and
    the binding that zone E passes, each approved by him in E2's session as E2 reports (2026-12-26
    16:27:39 and 16:31:09; section 9). With that binding no order is needed between `use_concept K:` and
    the hand-over of `K` to the templates; known with it: for a fact of several theorems, `K.foo_i` (the
    instance) and `K.foo(i)` (the copy) are two names of one proposition (section 7, "With zone E").
    Of the session "mksimps", as it reports (2026-12-28; section 9): its change is committed in the
    feature `generic_mksimps`, approved by him in that session, and not yet in concept's tree or the
    shared tree. A simpset leaves out a rule that one of its own conditions gives already (`A ⟹ A`,
    `A ⟶ A`, `∀x. A x ⟶ A x`, `∀x∈S. A x ⟶ A x` and `A ∧ B ⟹ A` among them) and a rule with equal
    sides; `Simplifier.mksimps` and `mksimps_context` still return all rules. So an instance of this
    package whose premise is its own conclusion needs no special case for `[simp]`.
43. The dynamic dispatcher's way between the package and other packages (sections 5, 6 and 8;
    `dispatcher_shapes_fable.md`, under his words of 2026-12-26 16:25:53, 16:27:13 and 16:37:34, which
    section 8 quotes; the audits behind it: `hooks_audit_plan_opus.md`, `hooks_audit_pure_opus.md`,
    `hooks_audit_concept_opus.md`).
    - Decided by the report, each `[waits]` in its place and his to overturn. To know of them:
      - concept provides one record the dynamic dispatcher's way, with the fields `indexed_facts`,
        `post_processing` (point 1 below), `fitting`, `block_of` and `open_block`; the package asks for it
        once and looks it up at use; where it is absent there is no concept for the package (section 8);
      - the hook on indexed facts stays in the feature, as he ordered it, with one function on it, the
        package's, which calls concept's first; concept adds none, and no priority is agreed between two
        packages. None of his points changes with it (2026-12-24 13:31:15 and 15:34:00; 2026-12-26
        04:09:25 and 09:47:06). Unchanged too: the export line for the hook's `add` and its lookup, the flags as an
        option or an error attribute by whether `add` is found, the feature `hooks` as a base (section 5);
      - the header's flag has its reader, setter and restorer in `Isar/proof_context.ML`, beside statement
        mode; `Isar/target_context.ML` only calls the setter and the restorer. The definitions of the flag
        come beside the about three lines that he accepted for `context … begin` (sections 6 and 8);
      - the way of fitting is the field `fitting`; nothing is registered for it (section 8);
      - the step of another package stays a direct call that hands its two functions in; `one` and `taken`
        take the fact, and the walk's record keeps a node of another package with its two functions
        (section 6);
      - what one instance counts stays a setter of the package's own context data (section 6);
      - `block_of` gives the kind and the name of a block; `open_block` opens it by
        `Named_Target.init_other` (section 6).
    - `[waits]` The points 1 to 4 below are decided by B3, to whom he left them (2026-12-27 05:12:35:
      「交给你自决」), each as the report suggests (`dispatcher_shapes_fable.md` §3 and §11), each in its
      place and his to overturn:
      1. The post-processing hooks (4.1 step 6; section 8): concept's hook is the field
         `post_processing: Proof.context -> thm -> morphism` of the record. The package has no table, no
         `Template_Rules.add_post_processing` and no priority, for which his 「追认」 of 2026-12-26
         07:42:26 was given. To know: a package other than concept that wants to remove a premise of every
         instance by its own prover needs a second request line in the template package, and nothing on
         stock; with the table, one line of its own, also on stock. No such package exists, and concept
         is the only one in this plan that has a hook. His six points of 2026-12-25 09:18:33 and step 8
         are unchanged.
      2. The term "post-processing hook" stays, for concept's exported function (section 2); the project
         already calls dispatcher clients hooks (`Minilang_Concept_Hooks`, `Search_Visibility_Hooks`).
      3. The two sentences of section 8 read, under his word of 16:25:53: "Everything concept-specific
         stays in concept: what the package needs of it, it asks for by name the dynamic dispatcher's
         way, and concept calls the package directly. The package refers to no ML structure of concept;
         it holds one name of concept's, that of the record."
      4. The names stand: the record `Concept.template_rules`; its fields `indexed_facts`,
         `post_processing`, `fitting`, `block_of`, `open_block`; in Pure `Proof_Context.is_header`,
         `set_header`, `restore_header`; the word "way of fitting" without "registered" (a `[waits]` word
         of section 2).
      5. `[waits]` Decided by B3, to whom he left it (2026-12-27 04:58:33:「交给你自决」): the 19 `Hooks`
         structures of concept's Pure patch to which only the package concept subscribes do not count as
         "between packages" (`hooks_audit_pure_opus.md`); they stay as they are, and the hook on indexed
         facts stays as section 5 has it. A Pure patch of concept and the package concept load together;
         11 of the 19 are asked in files that `ROOT.ML` loads before the dispatcher, so they cannot hold a
         lookup; and by his decision of 2026-11-16 hooks in Pure use the generic `Hooks` functor
         (`CONCEPT_PLAN_INDEX.md` 484). Not taken: if they counted, the hook on indexed facts would be
         one of them and take the shape they get
         (`dispatcher_shapes_fable.md` §2.4): `proof_context.ML` holds one slot in place of the `Hooks`
         instance, set once by `template_rules_export.ML`, which asks for the package's function by
         `dynamic_feature` and calls it in the theory of the context; the library provides it where the
         dispatcher exists, and its function still calls concept's first; the flags test for the patch by
         the reader's export; `template_rules` does not take `hooks` as a base. That would change his
         points of 2026-12-26 04:09:25 (no hook moves) and 09:47:06 (the base) and of 2026-12-24 15:34:00
         (the export line).
44. As `standin_2_findings_fable.md` decides the points of the second joined stand-in
    (`joined_standin_2_opus.md`; its A 1–7, B 1–8, C 1–17 and D; each `[waits]` in its place, his to
    overturn).
    - `[owner]` Confirmed by him, 2026-12-27 06:58:41:「可以」 (B 7, section 7): section 7 has no point
      worded by full names; what the record keeps and how an instance is bound are as the point with his
      「10. 确认」 of 2026-12-26 16:06:54 has them. A wording by full names cannot stand beside the names
      relative to the fact: in a later theory N is no fact while n was given.
    - One proposal for his text (C 11, 3.2): the attribute printed in the approved error for
      `template_chain!` in a list at a deeper nesting (item 38).
    - To know of them:
      - A 7 (section 7), beside his refusal of the segments: the command can itself fail with Isabelle's
        "Duplicate fact declaration". After `interpretation i: base e` and `template_instantiation i.h`,
        `template_instantiation (in base) h` fails; likewise the parent's command after the child's
        command and the child's interpretation. Nothing stays of it. With the locale's command first
        nothing fails until a rule is declared later, which binds `i.h.R` on the theory; the locale's
        command written again then fails likewise. The way that always holds: the fact is handed over in
        one of the two places under a name of its own, stated before it is handed over
        (`lemmas ih = i.h`, or `lemmas (in base) hb = h`). After the error: the command in the next
        theory, or `lemmas (in base) hr = R[OF h]` (`review_2/ruling.md` S12). Suggestion: it
        stays as known, with a sentence of the documentation (section 7).
      - A 1 (section 6): in a block of a concept that is open while a rule is declared, the instance is
        there by name at once and its `[simp]` acts after `end`. In the rest of the block the three ways
        work as on a theory: cite it, `using K[apply_templates]`, or the command again.
      - A 3 (section 7): a list that changes the theorem gives another theorem, which takes the next
        name: `lt [template [simplified]]` and `lt [template]` give `fa.lt` and `fa.lt'`.
      - A 2 (section 7): in a second block with the same assumption `h.r1` reads that block's instance;
        after `end` there is one `h.r1`.
      - A 4 (section 6), of his guard: where two rules with `!` hand one argument on, both count as used
        behind it; so a chain rule declared with `!` under two lists that only declare acts at distance 0
        once on a chain. A list that changes the theorem hands on another argument and is a rule of its
        own there (item 32): each acts once, as two theorems would (`review_2/ruling.md` S18). The order
        of the declarations does not show for two rules at one node; where the rules with `!` make a
        cycle and two ways reach one argument it can show (item 45, S6).
      - Of the names relative to the fact (section 7; `review_2/ruling.md` S9): the record keeps with each
        name given the rule that gave it, and "n was given under the same fact" also holds where the same
        rule gave a name with the same chain qualifiers and the same last segment. So a law declared in a
        named locale keeps its names in a child locale, below a `sublocale` and in proofs there.
    - The others: at the next name all the questions are asked again (A 5, section 7); the record's
      exception holds for a block of a concept and an instance context too (A 6, section 6; item 24); what
      is kept of an unnamed context inside a block of a concept (B 6, section 6); the limit and the form
      per fact handed over, a walk of one layer, the counting of hand-ons at distance 0 within the level,
      the order at a merge of several imports, a name given in the same walk under another fact, the
      empty binding at a registered key, a context that is no local theory, a list that evaluates to
      several facts, what the morphism of the record's declaration carries, the order of the completions
      (the theory's own first, then the blocks by name), a nested `template` in the walk of the command in
      a block of a concept, the block's own level (C 2–10, C 12–17; sections 3 to 8); in a block of a
      concept the names are asked of the theory as it is now (D 1, section 6).
45. As the re-review settles them with B3, the author of this plan (`D/review_2/ruling.md`, S1 to S21; each
    `[waits]` in its place, his to overturn). No point of his changes with them. The point that its
    judge met in passing is not taken (the last point of this item).
    - To know first:
      - S6 (sections 5 and 6): his sentence of 2026-12-26 12:00:17, that a theory's instances do not
        depend on which of the rule and the command came first, has an exception. Where the rules with
        `!` make a cycle (one leads, through rules with `!`, to an argument that it fits again) and two
        ways reach one argument at distance 0, the argument is taken on the way that arrives first, and a
        theory can have an instance in one order of declarations, imports and commands that it lacks in
        another (of 120 orders of five such rules 60 give 7 instances and 60 give 9). What `!` was made
        for, `group_hom ⟹ monoid_hom`, has no cycle, and there every order gives the same. The way
        round: hand over that argument itself. Not taken, and the one to take if he wants the instances
        independent of the order there too: a second look at another way where the guard refused a rule
        (section 11).
      - S16 (3.2, section 8): `template_chain del` is another way of writing `template del`. It removes
        every rule of the theorem, on a theorem declared with both attributes the plain rule too. `del`
        as a qualifier is written in quotes, and `[template_chain! del]` is a syntax error. The other
        way: `[template_chain del]` a syntax error too, as `[intro del]` is.
      - S19 (3.1, 3.3): a new error, with the text he approved on 2026-12-27 06:56:21 (3.1): a dest rule whose
        exported form has
        premises in front that the export added is an error at its command, since the theory would get a
        dest rule that opens the block's assumption. The ways: state it at theory level or in a locale,
        or `notes [template_argument_dest] = …` in the header. Known: in a block of a concept nothing is
        checked, and a lemma of the block registered as a dest rule opens the block's axiom.
      - S17 (sections 8 and 9): the ML interface changes. `del_rule` takes the record of `add_rule` and
        removes that one rule; `template del` stays for the user as it is. Zone E deletes the rule of
        each list it had registered and adds the new one, so that a user's own `template` on a withheld
        copy stays. Known: a user's list equal to zone E's is one rule with it and goes with its deletion.
      - S15 (section 8; item 32): equal list text with other values is two rules. Known: the same text
        naming a dynamic fact that differs in two theories is two rules after their merge.
    - The two words of the judge for two data of the record, the "lasting record" of a context (S1) and
      the "set of facts" of an argument (S4), stay (section 2; item 13).
    - To know of the others:
      - S1 (4.1 step 10, section 6): a context keeps a lasting record beside its record; the command
        reads it, and its declaration carries only what its own walk settled. So the command gives its
        lasting instances whatever the header's attribute, the flag or concept's opening made in the
        block before it. Known: in the block the first layer of a fact handed over in the header is made
        a second time and its list applied again; where a block-only `interpretation` already brings a
        fact's instances, the command at that fact makes nothing in the block and makes them after `end`;
        after the command at a concept block's axiom, later openings do not make `ax.R` again (emulated).
      - S2 (section 6; item 23): the package's tag has two states, so that an attribute of concept in a
        list, applied again by the command's note, gives the entry no first layer. Run with a stand-in
        package, not with concept.
      - S3 (4.1 step 9, section 7): the names are fixed when the walk ends, once for the instances that
        are one fact, so that a fact of several parts has one name wherever a fact of one part has one.
      - S4 and S5 (4.1 step 10, sections 5 and 6; item 25): the record has with each argument the set of
        facts handed over whose walk reached it, and with a fact handed over saturated its N; how far a
        walk goes below a fact, and its limit, are said per fact handed over.
      - S7 (section 6; item 40): at level 0 the facts handed over together come before what `!` hands on.
      - S8 (section 6): the order of declaration decides what a limit gives between arguments of one
        level with equal estimates; in the case run at the limit 10, not at 100.
      - S9, S10, S11 (section 7; item 44): with each name the record keeps the rule that gave it; in a
        named locale the questions of the binding are asked of the locale too; by the command the fact
        under which names are given is the one that its reference names before its brackets act, so
        that `foo[OF h]` and `foo[OF h2]` are under one fact in two commands and in two theories too.
        Known: in a second block of a theory the second argument can be `foo.r1'1`.
      - S12 (section 7; items 38 and 44): the ways round the command's "Duplicate fact declaration".
      - S13 (section 7): `K` is the shortest name that reads the fact, not the text written. After
        `template_instantiation pe.Lib.r1` the instance is `pe.r1.qv`; where `pe.r1` reads another
        rule's instance, `K` keeps the segment.
      - S14 (section 8): `template del` also deletes a rule kept with an assumption of the block put
        back (as its last premise, 3.1; item 51).
      - S18 (section 6; item 44): for the guard a list that changes the theorem is a rule of its own.
      - S20 and S21 (3.1): the assumption put back is found in HHF normal form. Known limits of a
        pattern: a name introduced by `defines` is not written (its right-hand side, or `_`); the
        predicate of the same `inductive` command cannot be named (`declare` afterwards); for a `lemma`
        in `context fixes inv …`, a pattern that names `inv` leaves the rule in the block and silently
        none after `end`, since `inv` is a constant of the theory (`_`, or `lemmas`).
      - Met in passing (4.1 step 9), and not taken: a test at each instance, by which an instance that
        leaves its list with a hypothesis that its context does not have counts as a list that failed. A
        check of the declaration stands in its place (3.1; item 46, C 2).
46. As `standin_3_findings_fable.md` decides the points of the third joined stand-in
    (`joined_standin_3_opus.md`; its A, B 1–9, C 1–2 and D 1–6; each `[waits]` in its place, his to
    overturn). No point of his changes with them. Its two error texts are approved (3.1): that of C 2 on
    2026-12-27 06:54:28, that of a dest rule declared in a context with assumptions on 06:56:21.
    - `[owner]` Accepted by him, with its text, 2026-12-27 06:54:28 (3.1):
      - C 2 (3.1, 3.2, 4.1 step 9): a new error. `lemmas` or `declare` in the body of an unnamed block,
        with a list that names a fact resting on the block's assumptions or fixed variables, is an error
        at the command. The theory's copy of such a rule gets the list as read in the block and can never
        work, and in a block that only fixes variables it makes later commands fail as a whole. `lemmas`
        and `declare` are elsewhere the way round Isabelle's second reading of the attribute text of a
        `lemma` (3.1); for such a list they are no way. The ways: `notes` in a header, or a locale. It is
        his rule of 2026-12-26 16:02:54 applied to the list. It stands in place of the test at each
        instance that the re-review's judge met in passing (item 45). The other way, if he prefers no new
        error: that test, with the failure in a block that only fixes variables stated as known (section
        11).
    - To know of the others:
      - C 1 (sections 5 and 6): after a saturated completion is cut, each later rule that cannot be
        completed gives the warning again with its own name, and so does a rule that fits only the fact
        itself. A theory further down that merges theories with the same stop is silent.
      - A (sections 6 and 7): a fact of the theory handed over inside a locale keeps its name everywhere:
        a later instance at it is `pe.rd`, not `i.pe.rd`. The case (b) of the re-review stays as its
        judge stated it: where a block-only `interpretation` already brings a fact's instances, the
        command in the block makes only what is new, and after `end` the command makes the rest.
      - B 8 (section 8): the empty binding at a registered key changes nothing (items 26 and 44); a name
        is taken away by `del_rule` and then `add_rule`.
      - B 2 and B 3 (section 6): the command's declaration is joined into a record as a merge joins two
        records, and a command that changes nothing writes nothing (what counts as a change: item 51).
    - The others: `is_instance` answers yes in both states of the tag (B 4, section 6); one fact has one
      value in a walk (B 5, section 6); when a fact handed over saturated is due at a merge, also through
      a node of another package (B 6, section 6; item 25); the limit of a stop merges as the larger (D 2,
      4.1 step 10); `K` is kept as the fact's name with the index of its theorem (D 3, section 7).
47. As `impl_decide_2a_fable.md` and `impl_decide_2b_fable.md` decide the points that the implementation
    met at the dest rules and at the loop detection (each `[waits]` in its place, his to overturn). No
    point of his changes with them; the first point below is his own decision (3.3). Their texts are
    decided in item 13.
    - `[owner]` Decided by him, 2026-12-27 03:06:47 (3.3; `impl_decide_2a_fable.md` A 1): the test at the
      registration of a dest rule ends, with the approved error, as soon as the rule under registration
      opens a part of its own result. It is in the package (`impl_check_q1_opus.md`). To know with it,
      each `[waits]` in 3.3:
      - a rule that opens its own result only deeper than the limit gets the limit's error, not the
        approved one: `A ?x ⟹ B ?x ∧ (∀y. R ?x y ⟶ A y ∧ B y)` at the limit 1. It is an error and
        registers nothing either way;
      - a rule in a block that fixes a variable is refused with its exported proposition, which the user
        did not write (`"mem ?x ?G ⟹ mem ?x (prd ?G ?G) ∧ grp ?G"` for `mem x G ⟹ mem x (prd G G) ∧ grp G`
        in `context fixes G`); in a locale it is accepted;
      - not covered stays, as he accepted on 2026-12-25 04:28:11: a rule that goes round and doubles on
        an instance alone (`R3 x x y ⟹ R3 c0 x (pr2 y y)`), which is registered, and at a fact that it
        fits the application does not return at the default limit and runs the prover out of memory
        (inferred from the doubling: 4.0 GiB of heap at the depth 23); and, inferred, a third rule that
        leads to two rules which a merge brought together and which double together;
      - not checked: a higher-order rule that `RS` refuses on an instance and not on the general fact.
    - To know first:
      - A 2 of the first report (3.3, section 5): an argument dropped at the dest limit at its first
        hand-over comes back only by a new hand-over, by the command or in a proof. No declaration
        reaches it, not the `del` of the dest rule at fault and not a raised limit, since by his
        sentence of 2026-12-25 11:07:31 nothing is recorded of it. An argument that was opened before
        and is dropped later is handed over again at a change of the table of dest rules.
      - A 4 of the first report (section 8): in a message a rule is named as the context of the message
        reads its theorem: `"i.dl"` for the dest rule `dl` of a locale at `interpretation i:`,
        `"pair(2)"` for the second theorem of a fact; not the base name `"dl"`.
      - D 3 of the first report (3.3): `template_argument_dest` may be written in the list of a rule, as
        `template` and `template_chain` may by his word of 2026-12-26 15:42:37; nothing is built for it.
      - A 1 of the second report (section 6, "Where the loop detection is asked"): the loop detection is
        asked in a walk under the limit and in a saturated application (item 50). It is not asked for a
        template step below a fact handed over with its first layer only (the default form of the
        command, concept's entries on a theory, their completion); a step of concept asks in every walk.
        So the default form of the command and the completion at a fact of that form withhold no
        template rule and say no loop of template rules. The case:
        `up [template_chain!]: G x ⟹ G (Suc x)` with a law at `G`, and the fact `G 0`.
        By the default form: `G (Suc 0)`, then `G (Suc (Suc 0))`, made and not opened, the law at `G 0`
        and at `G (Suc 0)`, nothing said. In a proof, and by the saturated form: `G (Suc 0)`, the law at
        both, and the warning. The other way, the question asked below such a fact too, gives 3 instances
        and a warning by the default form, and costs what the point "Not taken" lists there.
    - To know of the others, of the first report:
      - A 3 (3.1): the warning for template rules that a dest rule disables names a template rule by its
        name where it has one, else by its proposition.
      - The points that the stage of the dest rules met (its B): what a node now dropped handed on in
        earlier walks is taken up (section 6); at a change of the table of dest rules an argument is
        changed where its taking apart uses the dest rule declared or removed, at a merge one that a
        parent lacks (section 5; item 51);
        whether a block of a concept has something due is asked of the theory (section 6).
      - The points that the stage of the stand-in met (its B): the walk runs in a context that is not
        visible, the steps of every package included, and a step speaks through `cond_warning`; a template node
        carries the data of its hand-on; the completion closes a block as a command with `(in C)` ends
        (section 6).
      - D 1, D 4, D 5: the marks `‹…›` of the approved hook warning are printed as they stand (4.1 step
        6); the command has no error for a reference whose attributes change the number of its theorems,
        which cannot arise (section 6); a declaration that leaves the table of dest rules as it was
        completes nothing (section 5).
    - To know of the others, of the second report:
      - A 2 to A 4 (sections 6 and 14): the fixture for the sequence of names over later walks takes a
        chain rule that fits its own instance and ends by itself; after the default form the saturated
        command does what it does when written first; a loop is said once, in the walk that
        stops the round.
      - B 1 to B 8 (sections 4 and 6): the chain of an argument is that of its first opening and is not
        read on the way; the walk's loop entries, where a fact handed over with a premise or with
        another proposition begins its chain again; the detection knows a rule by its key; its bound;
        the look-up of the propositions given comes before its question; a command carries a chain as it
        is, not through the morphism; one warning for each fact handed over; a rule without a name in
        the block of the warning (item 13).
      - C and D (sections 6 and 8): where the code that goes with `forward_loop_detection.ML` lives; the
        walk keeps no mark of a withheld rule.
48. As `impl_decide_2c_fable.md` decides the points that the stage of the probe met (A 1–5, B, C, D; each
    `[waits]` in its place, his to overturn), and `impl_decide_2c_d_fable.md` a further point of its C. No
    point of his changes with them. The texts of the first are decided in item 13. To know:
    - `RS` is given the context of the walk (4.1 step 3);
    - the command written before the rules gives "No template rule applies …" (4.1 step 1);
    - each theorem of a fact is a fact handed over of its own (4.1 step 1; `impl_decide_2c_d_fable.md`):
      with `assumes g: "U n" "P n"` and a rule at `P` only, `template_instantiation g` makes the instances
      at `P n` and says "No template rule applies to the template argument "U n"";
      `template_instantiation g(2)` says nothing, and so does `U n ∧ P n` as one theorem;
    - a rule can take a fact with a premise through a variable as an assumption of its trigger premise
      (4.3);
    - the unifier case builds its values in the `TERM` premise, not held (section 6).
49. As `impl_decide_2d_fable.md` decides the points that the stage of the index of the opened arguments
    and of the generated names met (`impl_stage2d_opus.md`; its A 1–4, B 1–2, C, D, E and F; each
    `[waits]` in its place, his to overturn). No point of his changes with them, and none needs his
    decision.
    - Two texts, both decided in item 13: P3, the cut warning for a dest rule without a name, is his two
      approved texts put together; P6, the warning where a walk stops at its limit, has its text in two
      forms, by where the limit is raised.
    - To know:
      - B 1 (section 5): the guard's warning comes at each change of the table of dest rules while a
        recorded fact cannot be taken apart. The case: `declare d3 [template_argument_dest]` at the limit
        1 warns at once, and after the limit is raised the command written again makes `f.rr`. The other
        way: nothing is said, and after the limit is raised the command written again makes nothing.
      - A 2 (section 7): `have [apply_templates?]: "SM f"`, `note hs = this`, a rule declared then,
        `note hs [apply_templates]`: the instance is `SM_f.to_mono`, and `hs.to_mono` is undefined. The
        other way: `hs.to_mono`, and the name would depend on where the rule is declared.
      - A 4 (section 6, step 3 of the command): the same assumption without a name in two blocks: with a
        shortened name the theory gets `E.t` and `E_2.t` with one proposition; with a whole name one
        fact.
      - C (4.1 step 10; section 6, the interface): after `template_instantiation k`, then `k'`, then
        `(saturated 5) k'`, the law at `mono ff` is `k.leD`, not `k'.leD`: the argument is the instance
        `k.to_mono`.
      - D and F 1 (4.1 step 9; section 6, what a command costs): a command at one fact costs 0.4–0.7 ms
        whatever the size of the record (on the package, `impl_fix_2d_opus.md`). One fact with thousands
        of instances of one rule: item 50, A and G 1.
    - The others: what the index has for an argument that cannot be taken apart, a term that every rule
      finds (A 1, 4.1 step 10); two counts of a shortened name at a merge, the larger (A 3, 4.1 step 10);
      each recorded argument taken apart once at a change of the table of dest rules, with the table
      of now (B 2, section 5; item 51); the field `data` of a node (C, section 6); what the package
      has in the three places of item 2 (E 3).
50. As `impl_decide_left_fable.md` decides the points that the implementation left (its A to G), with
    `impl_decide_left_2_fable.md` for three points left by their port into the package; as
    `impl_decide_sat_fable.md` and `impl_decide_sat2_fable.md` decide how the walk gives concept's step
    its count and its limit in a saturated application and what follows from the cut of a loop of template
    rules there; as `impl_decide_sat3_fable.md` decides concept's step in a walk of one layer and the walk
    of the command written again; and as `impl_decide_sat4_fable.md` decides the entries of a fact handed
    to concept itself and a declaration at theory level (each `[waits]` in its place, his to overturn).
    Of his points: what is given up with the note in a proof (F 1 of the first report) is accepted by him
    (item 22). The cut at the command is B3's under his leave of 2026-12-27 09:09:58 (section 6), and with
    it the elaboration of his point "An application that does not end is an error" (section 6) has a
    `[waits]` sentence more, his words standing; the cut in a completion is decided by him, 2026-12-27
    11:42:02 (section 5, "At an argument recorded as saturated"; section 6, "At a rule declared later and
    at a merge of theories"). A count of its own for concept's step in the default form of the command is
    decided by him, 2026-12-27 11:40:32; that it holds in every walk of one layer is B3's under his leave
    of 2026-12-27 12:33:21 (section 6, "Concept's node at a full count").
    - To know, of `impl_decide_left_fable.md`:
      - A and G 1 (4.1 steps 9 and 10): the names are those of section 7, unchanged. One fact with
        thousands of instances of one rule costs by their number: a saturated application that does not
        end and that the loop detection does not cut reaches its error after 23 s at the default limit
        100,000. The other way, the sequence tried from its first name and the widths raised at each
        instance: about six minutes (inferred; run: 15 s at 10,000 and 72 s at 30,000).
      - B (section 6, "What the record of a locale costs where the locale is opened"): a locale opened
        with nothing handed over costs what its lemmas cost. The first hand-over or command in it pays
        for the locale's whole record, about 0.17 ms a recorded fact. 1,000 commands, each with
        `(in L)`, take 75–88 s; in one `context L begin … end`, 1.8 s. The other way: the join at every
        opening, where every `lemma (in L)` pays it.
      - C (section 6, step 3 of the command): with `(saturated 9) f` in a locale, a block-only
        `interpretation`, a rule new in the block and the command at `f` there, the theory has after `end`
        what the command's walk saw and not what the locale's walk reached below it. A rule declared
        later that fits `B a` alone makes nothing, and the command at `f` on the theory makes `f.ca`.
        The other way: that rule makes `f.ca` at its declaration.
      - D (the same step): `(saturated 9) f` in a locale and again in a block leaves `f` saturated on
        the theory. The other way: only where the block has another number.
      - E (section 7): a fact without a name handed over from ML in a locale keeps its generated name
        in every context: `mono_ff.leE` beside `j.mono_ff.leD`.
      - F 2 (item 13): in the error for a pattern that fits no premise the pattern is printed as the
        term that the package matches.
    - The others, of that report (G 2 to G 5; section 6, step 3 of the command; section 14): a fact
      whose walk settled a rule at an argument below it is written as handed over; the form is
      written with the fact, whole (item 51); the declaration does not go through the
      whole table of the arguments reached; the tests read the record of a proof context through
      `Template_Rules.record_of`.
    - Of `impl_decide_left_2_fable.md` (section 6, step 3 of the command; 4.1 step 10, "The set of
      facts"): a fact that the record had as an argument and not as handed over is written as handed
      over where the command hands it over, also where its walk settles nothing; `K` and the proposition
      of a fact are written with every fact written as handed over, and with the fact whose sequence of
      names a written argument continues; a fact that only an earlier command handed over is not written
      as handed over; an entry of another package below a fact of the command is written as any argument
      is. Known with them: a fact that another package hands over at the end of the command's walk, a
      hand-over that the design does not have.
    - To know, of the two reports on the saturated form (section 6, "A loop of template rules in a
      saturated application" and "Concept's step inside a saturated application"):
      - A saturated fact's instances at and below a step of concept depend on `forward_app_limit`.
        Concept's stop there is said with the walk's stop warning, which names the fact handed over and
        the limit that the step had.
      - A round that a completion cuts at a saturated fact is said whatever the visibility, also at the
        beginning of a theory and at an `interpretation`, in the loop warning's text as it stands. No
        text is new. The other way, the loop said as the other warnings of a walk are: silence at a
        merge and at an `interpretation`.
      - Beside his sentence of 2026-12-26 12:00:17 there is a second case, of one round: a rule that goes
        round, declared after the command, where an argument of its round was first opened by a longer
        way (run sat6 3g). The order of two rules, or of two facts, that reach one argument of a round
        also decides by one round.
      - After a cut nothing brings the next round but the argument of the cut handed over itself:
        `template_instantiation (saturated) g0.up`. The command written again, a larger N and a later
        rule do not.
      - The examples in his approved texts of the saturated form name a rule that goes round (`grow`,
        `G ?x ⟹ G (Suc ?x)`). Such a rule gives the loop warning unless N is used up before its second
        round; the texts stand, and are given where N is used up.
      - The walk that the command's note begins for the list of an instance says nothing: the stop and
        the loop of concept are said by the command's walk, for the fact handed over, on a theory
        as in a named locale; once for an instance, and again where a second instance hands the same
        fact over (item 51).
      - A round through both packages is cut after one round whichever rule the detection chooses, and
        is said once.
    - To know, of `impl_decide_sat3_fable.md` (section 6, "Concept's node at a full count" and "With the
      command's note"):
      - After a stop of concept at an instance, the command written again does not take concept's part
        further, also under a raised limit. The limit set before the command does, and so does the
        instance handed to concept itself.
    - To know, of `impl_decide_sat4_fable.md` (section 5, "How the record has such a fact"; section 6, "One
      layer only", "At theory level"):
      - At theory level the warnings of concept's part of a declaration come once, from the application
        on the theory; inside `context begin … end` they are still of the block's own, deeper walk.
      - An entry that concept's step hands on in the walk of a fact handed to concept itself is a fact
        handed over to the templates: a rule declared later, and a merge, complete it, as his point of
        2026-12-26 12:44:06 has it.
51. As the reports on the package after its second stage decide (each `[waits]` in its place, his to
    overturn): `impl_decide_sat5_fable.md` for five points left at the saturated form;
    `equal_propositions_fable.md`; the review of the code (`code_review/ruling.md`, C1 to C34) with
    `review_points_fable.md` for three of its points; `list_values_fable.md` and `list_ml_fable.md`
    for the values of an attribute list; the short re-review (`rereview_opus.md`, F1 to F7) with
    `rereview_decide_fable.md` and `rereview_decide_2_fable.md`. No point of his changes with them.
    The one question that they had for him he answered on 2026-12-28 02:24:24 (3.2: nothing is checked
    for Pure's `of` and `where` in a list). Their texts are decided in item 13.
    - To know first:
      - Beside his point of 2026-12-25 12:04:26 (section 7, "Parts that concept hands over under the
        name of one fact"): `hand_on` takes a qualifier, as a chain rule has one, and entries handed
        on with different qualifiers are not the parts of one fact: `K.add.R` stands beside `K.R`,
        each with its own numbers. Entries with one qualifier stay one fact with numbers. It is the
        name that zone E's binding gives, which he approved in E2's session (2026-12-26 16:31:09).
      - Names that a user sees, taken by B3 under his leave of 2026-12-27 07:15:53 (item 13; section 7,
        "The prefix of the command's naming"): in a named locale and in a block of a concept the instance at an entry below an instance of
        the same walk has no doubled segment: `N.L.h.tg.R`, `N.i.h.tg.R` under an interpretation,
        `N.C.kk.tg.R`. They follow his `K.R`.
      - Where an instance is made again (section 6, step 3 of the command): after
        `template_instantiation (in L) pe` at a fact `pe` of the theory, an instance whose argument
        has a parameter of the locale is the interpretation's (`j.pe.law`), and `pe` handed over in a
        proof that interprets `L` makes it again as `pe.law`, whatever the form of the locale's
        command. The other way: `pe.law` "Undefined fact" there after the saturated command alone.
      - The command prints what it noted, as Isabelle's commands that note theorems do (section 6,
        step 4); a completion prints nothing. `print_template_rules` prints the rules of the context,
        each as the attribute that declares it (section 8); its name is B3's (item 13).
      - A rule kept in a block with an assumption of the block as its trigger premise has that
        assumption as its last premise, and `consumes` is as on the lemma (3.1). The other way, in
        front with `consumes` raised: `proof cases` with an instance of `[cases pred: …]` fails.
      - In `context … begin` every application of a walk without a depth is under the limit, the one
        that stays in the block too, and says its own stop; the theory has its one layer by its own
        application (section 6, "At theory level", the scope). It corrects a point of B3's that waits
        for him: the application that stays in the block was of one layer and silent.
      - After a stop of concept's step in a block of a concept, a limit raised and a rule declared
        later do not take concept further in that block; on a theory they do (section 6, "With the
        command's note").
      - A stop is recorded only where it is said (section 6, "The walk through the record"): two
        instances of one command that hand one fact to concept say the stop of that fact too, once.
    - To know of the others, of the review of the code:
      - C24 (section 6, "What it writes"): the command's declaration writes what the walk of a fact
        saw, where that walk changed something, and nothing of a fact whose walk changed nothing. So
        a saturated fact arrives with the arguments below it, and the command written again costs
        its walk alone ("What a command written again costs"). The case (b) is as item 46 has it.
      - C16 and C9 (4.1 step 10, section 5): a rule is met, skipped or withheld at a part of an
        argument, and one that has no unifier with a part is entered nowhere. So what is settled at
        a part outlives a change of the table of dest rules, in a proof and in a locale too; and
        after an `instantiation` the fact handed over again makes the instances that had no unifier.
      - C2 (4.1 step 10): by hand, saturated and N belong to the fact handed over, not to an
        argument, which the walks of other facts open and pass.
      - C7 and C15 (4.1 step 10, section 7): names stand by the fact under which they are given, `K`
        with its proposition. Two theories with one proposition under two `K` keep two sequences in
        a theory that imports both.
      - C6 (section 6, step 3 of the command): every hand-on goes through the declaration's morphism
        as the instance does; a law declared later at the instance of a chain rule of an interpreted
        locale is applied.
      - C8 (section 6, "What the declaration gives"): in the body of a bundle the record stays in the
        contexts of the body; where the bundle is used the command makes the instances with names.
      - C5 (4.1 step 3; section 6, step 4): an instance keeps the case names and all `Rule_Cases`
        tags of its theorem, in a block, after `end`, in a locale and at an interpretation.
      - C18 and C21 (3.2): the list is read on the rule's instance at its own trigger premise, made
        as an application makes it; every exception of an attribute there is the error of the list,
        and its text names that instance (item 13, P4).
      - C33 (3.2; item 38): the error for `apply_templates` in the list of a `template_chain`.
      - C22 (3.2): a qualifier is a name made of identifiers.
      - C10 (4.3): an instance, the theorem that comes out of a list and the facts of the command are
        freed of flex-flex pairs.
      - C20 (3.1): in a block of a concept the package does not export the stored theorem again.
      - C1, C3, C12, C13, C14, C25, C29 and C31 (4.1 step 10, sections 4 and 6): an argument with two
        nodes on one way counted once; the order of the rules kept as a number; a merge that shares
        what two theories have from one ancestor; what the name hint is for; a locale opened once
        for a command; a node dropped; the two places where an argument at distance 0 is not opened.
      - Not taken: lazy values in the data of the records (C26, section 6).
    - To know of the others, of the values of a list (3.2; sections 8 and 9):
      - A term or type that an attribute of the list carries as a value is read over the rule's own
        variables and gets the values of each instance; a fact of the list stays as it is. The
        pattern of an inner `template` is such a term.
      - A term or type of the list that depends on the block is the error of item 46, C 2, with
        "term" for "fact" (3.1).
      - An attribute given from ML takes the instantiation through its morphism (section 8).
      - Known: a fact written in the list by its proposition with a variable of the rule (`OF ‹Q x›`
        in a proof) keeps the variable that the reading fixed, and nothing is said.
    - To know of the others, of the re-review:
      - `K` of an instance follows the fact under which the instance is named, so that what another
        package puts behind it is named in a locale as on a theory (`ha.Base.tg.mgp`; section 7, "An
        instance as a fact under which names are given"). Known: where a later command of the locale
        reaches the instance from another fact handed over, the names have the interpretation's
        prefix.
      - The width of the fact of another package's node that the walk passed is written without the
        node (section 6, "What it writes"). Known: where the locale's command had stopped at the
        limit and the command in a block with a block-only `interpretation` passed the node, a rule
        declared later on the theory makes nothing at the entries until the limit is raised.
      - A context that has the node already (section 6, "With the command's note"): at a second
        interpretation in one proof the note hands the fact over from the width.
      - F1, F5 and F7 (sections 5 and 6): an entry that a command's declaration carried is completed
        once its fact is handed to that package itself; one stop in a walk of one layer; the
        proposition before the list is carried as the morphism makes it.
52. As the reports on the third stage of the implementation decide (each `[waits]` in its place, his to
    overturn): `impl_stage3a_opus.md` and `impl_stage3b_opus.md` for what the stage met;
    `impl_decide_way_fable.md` for four choices at the way of fitting; the review of the stage
    (`review_stage3_opus.md`, seven findings) with `review_stage3_fable.md`, `given_key_fable.md` and
    `after_diff_fable.md`; `check_faults_opus.md` for the faults that the checks of the tests reported.
    No point of his changes with them. The one question that they had for him he left to a Fable
    agent on 2026-12-28 08:29:19 (section 6: what "already given" is where a list has values).
    - To know first:
      - Beside his sentence of 2026-12-25 12:41:50, that an instance whose proposition the same rule
        has already given is not made a second time (section 6): where the attribute list of a rule
        has a term or type, an instance is known by its proposition together with the values that
        the list has there. `r [template [put_y "g x z"]]: Q2 ?x ?z ⟹ S ?x ?y` at `a1: Q2 d 1` and at
        `a2: Q2 d 2` gives `a1.r: S d (g d 1)` and `a2.r: S d (g d 2)`. A list without a term, as
        `[simp]`, is as his sentence has it. The other way, the proposition alone: `a2` gets nothing,
        and nothing is said.
      - An error that concept's way of fitting raises is not caught and ends the user's command
        (section 8), where an error in a post-processing hook is a warning by his ruling (4.1 step
        6). The other way: a warning, whose text would be his.
      - A name in the text of an attribute list or of a pattern that the context does not fix and
        that a variable of the rule has is that variable (3.1, 3.2): `[shows_arg "g x y"]` on
        `P ?x ⟹ S ?x ?y` gets `g d ?y` at `P d`. It replaces a `[waits]` point by which the name
        stayed free. Known: a variable whose type has a type variable that the trigger premise lacks
        stays free.
      - "N holds these very theorems" is asked up to the names of schematic variables (section 7,
        "Binding an instance"): after `context fixes n begin lemma fb: "P n" … template_instantiation
        fb end`, the command at `fb` on the theory binds no `fb.rq'` beside `fb.rq`.
      - Known, and not mended (3.2): after the command at a fact of an unnamed block that fixes a
        variable, a declaration of the list with a term has the block's variable in the theory's copy
        of the instance, and an inner `template` registers there a rule with the block's variable in
        its list. The ways: the attribute in the header, a locale, the command after `end`. The other
        way: 25 lines around each declaration of the command's note.
      - The command prints a very large instance whole (section 6, step 4 of the command). With a
        chain rule that doubles its argument under an application, the saturated command prints for
        minutes; `show_results = false` and `(saturated N)` are the ways.
    - To know of the others:
      - The way of fitting (4.1 step 1; sections 6, 7 and 8): for the messages by hand a part and what
        the way gives at it are one; a rule that the list of an instance declares in the same level
        reaches what the way gives as it reaches a part; what the way gives at a part is among the
        parts of one fact, `hG.wm(1)`, `hG.wm(2)`.
      - Concept's record is looked up at each use and not kept for a walk (section 8).
      - The index of the opened arguments (4.1 step 10; section 5): an entry is an argument with its
        terms. With concept an argument is entered again at each hand-over on a theory, so that the
        fact, the entailment, the fact again and the rule give what the entailment, the fact and the
        rule give; at a merge the entries of every parent stay.
      - The terms of a list are named from zero, each by itself, at each registration (3.2), so that
        a rule stated in a block inside a locale gets its values. Known: Isabelle exports each term by
        itself, and a variable of a block or of a `for` with the name of a variable that the theorem
        has and the term lacks is taken for that one.
      - The name of a block's own context is in the record of that block alone (section 7).
      - Known (section 6, "What the lasting record gives"): after a hand-over in the header by the
        form with `?`, the command can give a name of the header's instance to an instance of its
        own.
      - Of the stage (sections 5 and 8): at a fact of `notes` the instance is `k.ra` by hand and
        `K'.ra` by the flag; an assumption `⋀x. R x n` rarely gets an instance under the flags; both
        flags off cost about 0.24 µs at an indexed note; in `Isar/target_context.ML` the change is
        six lines, three of them only indented further.
    - For him to decide, not needed for the package: whether to report to Isabelle's developers that
      `Adhoc_Overloading.uncheck` (`src/Pure/Tools/adhoc_overloading.ML` 203–205) lacks the guard
      `no_variants` that `check` has, which makes the printing of a deep term quadratic
      (`review_stage3_fable.md`, "For the owner" 2).

Open:
- Of the two rules of the walk for a node of concept (section 6), the second: a node without an estimate is
  taken last in its level. In concept B2's session (item 12).

The package's texts, names and words:
13. `[owner]` The texts below, the names in the package that this plan does not give (section 14)
    and the two words "lasting record" and "set of facts" (item 45) are B3's to decide; only a text that
    an AI agent reads is put to him for his approval word for word. 2026-12-27 07:15:53, to that
    question:「交给你了」. What B3 decides of them is `[waits]`.
    The errors at a declaration that an AoA agent would read only by writing an attribute of the package in
    a fact reference are no such texts; AoA does not write one. 2026-12-27 09:09:58:「12. 可以」; 09:10:09:
    「AoA 不会写 [template]」. So they are B3's too.
    `[waits]` Decided under that leave (`decide_texts_fable.md`; its run `pa` in `D/decide_texts/pkg/tests`).
    No text of the package is read by an AI agent in an operation that its tools give it: neither AoA nor
    TAT reads a warning; Minilang and AoA hand over in the form `apply_templates?`, which raises no error;
    TAT's agent can write no attribute and no command of the package. So every text below is B3's, `[waits]`.
    A text becomes one for him the day a tool or an instruction of AoA or TAT names one of the package's
    attributes or its command; the errors of that attribute go to him then.
    Each approved text stands whole in its place (3.1, 3.2, 3.3, 4.1 steps 1 and 6, section 5 at the two
    flags, section 6 at the bound, at the attribute and at the saturated form). Where a line of a text is
    longer than a line of this plan, it is broken at a space and goes on in the next line after the mark
    `↪`; the mark is not part of the text, and the text has one space there. P1 to P7 are the numbers of
    `impl_decide_2a_fable.md` for its own proposals.
    The rules of the texts below, taken from the texts he approved on 2026-12-26 and 2026-12-27: none ends
    with a period (a
    period between two sentences of one line stays); an advising sentence has no "Please"; a proposition
    stands on a line of its own, in quotes, indented by two; a rule is printed by its name where it has
    one, else by its proposition on a line of its own (his rule of 2026-12-26 12:03:38; section 8), and the
    rule being declared is printed by its proposition; the thing under declaration is called what it is
    declared as, "the template rule" or "the template dest rule"; a reason follows a colon, and advice is a
    sentence of its own; something to write as an attribute stands in square brackets.
    The texts are in the package (`impl_texts_opus.md`, `impl_loop_text_opus.md`, `impl_sat_opus.md`); the
    sentences of the documentation are in the README (the last point here).
    - T1 (3.3; `dest_table_index_fable.md` §7; `decide_texts_fable.md` B 1), the error for a trigger premise
      that is not atomic. Six forms: one dest rule with a name; one without; several, one per line, a rule
      without a name with its proposition on its line. Each ends "it" for a trigger premise without
      parameters and assumptions, "its conclusion" otherwise. All the dest rules are listed, with no cap:
      those that open one conclusion are those of one connective.

          The trigger premise
            "?x ∈ ?A ∩ ?B"
          is not atomic: the template dest rule "IntD1" opens it

          The trigger premise
            "?x ∈ ?A ∩ ?B"
          is not atomic: the template dest rule
            "?c ∈ ?A ∩ ?B ⟹ ?c ∈ ?A"
          opens it

          The trigger premise
            "An ?x ∧ Qn ?x"
          is not atomic: the template dest rules
            "conjunct1"
            "conjunct2"
          open it

          The trigger premise
            "⋀i. i ∈ ?II ⟹ ∀x∈?T i. An x"
          is not atomic: the template dest rule "bspec" opens its conclusion

          The trigger premise
            "⋀i. i ∈ ?II ⟹ ∀x∈?T i. An x"
          is not atomic: the template dest rule
            "⟦∀x∈?A. ?P x; ?x ∈ ?A⟧ ⟹ ?P ?x"
          opens its conclusion

          The trigger premise
            "⋀i. i ∈ ?II ⟹ An (?ff i) ∧ Qn (?ff i)"
          is not atomic: the template dest rules
            "conjunct1"
            "conjunct2"
          open its conclusion

    - T3 (the same reports; B 2), the error for R5. Three forms.

          The trigger premise
            "?p ?x"
          has a schematic variable at its head

          The trigger premise
            "⋀x. x ∈ ?A ⟹ ?p x"
          has a schematic variable at the head of its conclusion

          The trigger premise
            "⋀p. p ?x ⟹ p ?y"
          has one of its parameters at the head of its conclusion

    - T4 (the same reports; B 3), the error for a dest rule without a premise. One form.

          The template dest rule
            "?t = ?t"
          has no premise

    - P2 (B 4), the warning at the registration of a dest rule for template rules declared before (3.1,
      3.3). Four forms: one rule with a name; one without; several, one per line; more than five, the first
      five and then `and N more`, as he ruled for the text of the bound (section 6).

          The template dest rule
            "?c ∈ ?A ∩ ?B ⟹ ?c ∈ ?A"
          opens the trigger premise of the template rule "int1" and disables it in every context that has the dest rule

          The template dest rule
            "?c ∈ ?A ∩ ?B ⟹ ?c ∈ ?A"
          opens the trigger premise of the template rule
            "⟦?x ∈ ?X ∩ ?Y; sub ?X S0⟧ ⟹ ?x ∈ S0"
          and disables it in every context that has the dest rule

          The template dest rule
            "?c ∈ ?A ∩ ?B ⟹ ?c ∈ ?B"
          opens the trigger premises of the template rules
            "int1"
            "i.law"
            "pair(2)"
            "⟦?x ∈ ?X ∩ ?Y; sub ?X S0⟧ ⟹ ?x ∈ S0"
          and disables them in every context that has the dest rule

          The template dest rule
            "?c ∈ ?A ∩ ?B ⟹ ?c ∈ ?B"
          opens the trigger premises of the template rules
            "int1"
            "int2"
            "int3"
            "i.law"
            "pair(2)"
            and 4 more
          and disables them in every context that has the dest rule

    - The guard's warning at an application (3.3; `dest_limit_warning_fable.md` §6; B 5). Two forms, by the
      limit. The argument itself is printed, so that after an automatic hand-over a reader can tell which
      fact was dropped; the first line has the shape of his `Failed to … the following …`; the last
      sentence says what to do in his bracket form.

          Failed to take the following template argument apart
            "a = b"
          after 100 dest steps in a row (template_argument_dest_limit = 100); no template rule is applied to it. It stopped at
            "b = a"
          Raise template_argument_dest_limit if the fact is nested that deep; otherwise taking it apart does not end:
          ↪ remove a template dest rule with [template_argument_dest del]

          Failed to take the following template argument apart
            "a = b"
          after 1 dest step (template_argument_dest_limit = 1); no template rule is applied to it. It stopped at
            "b = a"
          Raise template_argument_dest_limit if the fact is nested that deep; otherwise taking it apart does not end:
          ↪ remove a template dest rule with [template_argument_dest del]

    - The guard's error at registration (3.3; `dest_limit_fable.md` §4, text 2; B 6). Two forms, by the
      limit. It is the limit's error: for a rule that leads to a loop among rules already in the
      table, here `B ?x ⟹ Q ?x` where a merge brought `Q ?x ⟹ C1 ?x` and `C1 ?x ⟹ Q ?x` together, and
      for a rule that opens its own result only deeper than the limit (3.3; the body a1, O6 and O7). A
      rule that opens its own result within the limit has the approved text of 3.3.

          The template dest rule
            "B ?x ⟹ Q ?x"
          is not registered: taking its own result apart has not ended after 100 dest steps in a row (template_argument_dest_limit = 100)

          The template dest rule
            "B ?x ⟹ Q ?x"
          is not registered: taking its own result apart has not ended after 1 dest step (template_argument_dest_limit = 1)

    - P1, a text for the limit's error at registration on the exported form alone (3.3): none (B 7). No
      case gives it; where the limit should end the test on the exported form, the limit's error above
      stands with the exported proposition, as his text of 3.3 does. Why no case (inferred from
      `take_apart`, `check_dest_rule` and `check_exported_dest_rule` in the package; not run): the exported
      form is taken apart only after the form as written has passed; with the fact's variables fixed, the
      rules of the table match the exported form's results where they match those of the form as written,
      or fewer of them; the one rule that can match more is the exported rule itself, and that is "opens
      its own result", asked before the limit.
    - P3 (B 8), the approved warning of a saturated completion that is cut (section 6), for a dest rule
      without a name: his two texts of 2026-12-26 11:58:28 and 12:03:38 joined by his own rule for a rule
      without a name.

          Failed to complete the saturated template application to the following fact
            "ring_hom R S f"
          with the template dest rule
            "?c ∈ Sa ∩ ?B ⟹ ?c ∈ Sa"
          because it exceeds the limit 30000; the instances up to the limit are kept. Use template_instantiation (saturated N) to raise the limit

    - The two errors for the pattern of a template rule (3.1; `pattern_reading_fable.md` §7 item 1; B 9);
      each has one form. A pattern that fits no premise:

          The pattern
            "hom G K ff"
          fits no premise of the template rule
            "⟦hom ?G ?K ?f; mem ?x ?G⟧ ⟹ mem (?f ?x) ?K"

      The pattern is printed as the term that the package matches, a dummy as `_`, not as its text was
      written (`impl_decide_left_fable.md` F 2; read, not run). The check is made a second time on the
      theorem as Isabelle exports it (3.1), where the pattern is the term carried by the morphism, which no
      text of the user denotes. And the term shows how the text was read (a name as a variable of the rule,
      as a fixed variable or as a constant), which is what tells why it fits no premise.
      No pattern, and the theorem has no premise:

          The template rule
            "grp ?G"
          has no premise that could be its trigger premise

      A second pattern is Isabelle's own syntax error for surplus arguments; no text of the package.
    - The warning for several unifiers (4.1 step 1; `impl_decide_2c_fable.md` C; B 10). Two forms: a rule
      with a name, and a rule without. It has the form of his text for the bound, with his form for a rule
      without a name, and "multiple unifiers" as Isabelle's own errors say (`OF: multiple unifiers`). It
      says "template argument" because the part is printed, not the fact handed over; with a way of
      fitting it is what the way gives at the part, the proposition that has the unifiers (4.1 step
      1).

          Failed to apply template rule "sev" to the following template argument
            "M p"
          because the argument and the trigger premise of the rule have multiple unifiers

          Failed to apply the template rule
            "M (λx. ?u (?v x)) ⟹ W3 ?u ?v c0"
          to the following template argument
            "M p"
          because the argument and the trigger premise of the rule have multiple unifiers

      Not taken: the text of `two_forms_fable.md` (`The template argument`, the argument,
      `and the trigger premise of "sev" have several unifiers, so "sev" is not applied to it`), which
      repeats the rule twice in one line and has no form for a rule without a name.
    - The two forms of the warning of the bound that his texts do not give (section 6;
      `impl_decide_2c_fable.md` C; B 11). Both follow from his rule of 2026-12-26 12:03:38 ("in a list of
      several rules (one per line) a rule without a name has its proposition on its line"). The
      body of the fact is left out here, at `…`. Two rules of which one has no name, listed one per line,
      as three are:

          Failed to apply 2 template rules
            "b1"
            "M ?f ⟹ Q2 c0 (?f (?f (?f (?f (?f (?f c0))))))"
          to the following fact
            "M (λx. …)"
          because the results are too large (term size > 100000)

      A rule without a name whose instantiation is not made several times, his two texts joined:

          Failed to apply the template rule
            "M ?f ⟹ Q2 c0 (?f (?f (?f (?f (?f (?f c0))))))"
          2 times to the following fact
            "M (λx. …)"
          because the results are too large (term size > 100000)

    - P4 (B 12), an error while an attribute list is read (3.2; item 39), followed by the error on the next
      line. One form. It names the rule, not the attribute: every text of his names its object, and one
      command can declare several rules. It names the instance of the rule on which the list ran too,
      since what an attribute says is about that instance (3.2; `code_review/ruling.md` C21). The marks
      `‹` and `›` are printed as they stand, as in his text for
      a hook (4.1 step 6). Where a list fails inside a list, the lines nest, each with its rule.

          Error in the attribute list of the template rule ‹⟦hm ?f; ?x = ?y; ?u = ?v⟧ ⟹ ?f ?x = ?f ?y›,
          ↪ applied to its instance ‹⟦?x = ?y; ?u = ?v⟧ ⟹ f ?x = f ?y›:

      Not taken: `Error in the attribute list of "template":`, which names the attribute. Not taken: the
      rule alone (the text up to 2026-12-27); `[where x = 0]` then says "No such variable in theorem"
      of a rule that has the variable.
    - The error for a term or type of the list that depends on the context (3.1; `list_values_fable.md`
      3): his text of 2026-12-27 06:54:28 for a fact, with "term" for "fact", in the singular and in
      the plural. It stands whole in 3.1.
    - The error for `apply_templates` in the list of a `template_chain` (3.2; `code_review/ruling.md`
      C33; `review_points_fable.md` 3; item 38). It stands whole in 3.2.
    - P5 (B 13), the warning for an error of an attribute of the list at an instance (4.1 step 9), followed
      by the error. One form everywhere: the command, which evaluates the whole list, cannot name the single
      attribute, and two texts for one event by the place of the hand-over would be two forms.

          Error in applying the attribute list to the template instance ‹C1 c0›:

      Not taken: `Error in applying the attribute ‹A› to ‹product›:`, approved for `[concept_attribute]` on
      2026-12-22 12:52:51, with "instance" in its place (`walk_record_fable.md` §8 item 2).
    - P6 (B 14), the warning where a walk stops at its limit (section 6). Two forms, by where the limit is
      raised. "The facts made", not "the instances": the walk says it for both packages, and in concept an
      instance is another thing; "forward application" is his (「template 的 forward application」; the
      option's name). The first line is the same for every fact of the walk, also where the fact was handed
      to concept. It is also the warning of a saturated application in which a step of concept stops at its
      own limit (section 6, "Concept's step inside a saturated application"); the number is then that limit.
      In a proof and in the header of a block:

          Failed to complete the forward application to the following fact
            "mono p"
          because it exceeds the limit 100; the facts made up to the limit are kept. Use apply_templates (limit N) to raise the limit

      On a theory, where the attribute cannot be written; and wherever the command `template_instantiation`
      gives it, in either form, and a completion in a block of a concept: the command runs in a proof
      context, and `(limit N)` has no effect on it (B3, under the same leave; `impl_sat_opus.md`):

          Failed to complete the forward application to the following fact
            "mono p"
          because it exceeds the limit 100; the facts made up to the limit are kept. Use declare [[forward_app_limit = N]] to raise the limit

      Not taken: the text of `bfs_activation_fable.md` §2 point 7, which names an option
      `template_application_limit` and is for one package; a third form for the command.

    - `[waits]` The warning of a loop (section 6; `impl_decide_2b_fable.md` C), in the singular and in the
      plural: the text below, with the points under it, decided by B3, to whom he left it (2026-12-27
      07:06:28:「交给你自决」).
      Every phrase is from a text he approved: the first line and the quoted fact are those of the
      saturated error (section 6); the sentence and the block are concept's
      (`CONCEPT_DESTRUCTION_ENDING_PLAN.md` §7, approved 2026-11-30 13:20:52). One round:

          The template application to the following fact
            "isoP G H h"
          stopped a loop of rules after one round: repeated, the round below would make larger and larger facts without end
            the round:
              isoP G H h
              by iso_sym: isoP H G (invf G h)
            in general: "isoP ?G ?H ?h" becomes "isoP ?H ?G (invf ?G ?h)"

      Several rounds, here five:

          The template application to the following fact
            "P 0"
          stopped loops of rules after one round, at 5 places: repeated, each round below would make larger and larger facts without end
            the round:
              S1 0
              by l1: S1 (ff 0)
            in general: "S1 ?x" becomes "S1 (ff ?x)"
            the round:
              S2 0
              by l2: S2 (ff 0)
            in general: "S2 ?x" becomes "S2 (ff ?x)"
            the round:
              S3 0
              by l3: S3 (ff 0)
            in general: "S3 ?x" becomes "S3 (ff ?x)"
            and 2 more places

      - With two or three places every block is shown and there is no last line; with four the last line
        is `  and 1 more place`.
      - A rule without a name stands inside the block as concept prints it:
        `    by "G ?x ⟹ G (Suc ?x)": G (Suc 0)`. A line of its own, as in his two texts of section 6 for a
        rule without a name, would break the block.
      - Concept's two further behaviours come with the block: a proposition cut after 100 symbols with the
        number of all, and after `in general` a line `    the type "…" becomes "…"` for a round that
        changes types only, one for each type variable that the round changes. The quoted fact of the
        second line is printed whole, as in the saturated error (`impl_loop_text_opus.md`).
      - Not taken: the text of `loop_detection_fable.md` §6. It says
        "The application of templates to the template argument", "a loop of template rules" and
        "instances". His term is "template application"; a round can pass through a step of concept, so
        that "rules" and "facts", concept's approved words, fit both packages.
      - The first line is the same for every fact of the walk, also where the fact was handed to concept.
        The same holds for the warning where a walk stops, decided likewise (P6, above).
    - P7 (B 15), the descriptions of the attributes and of the commands, in the form of Isabelle's
      (`declaration of Simplifier rewrite rule`, `named instantiation of theorem` for attributes;
      `declare theorems` for commands): for `template`, `declaration of template rule`; for
      `template_chain`, `declaration of chain rule`; for `template_argument_dest`,
      `declaration of template dest rule`; for `apply_templates`, `template application to fact`; for
      `template_instantiation`, `apply template rules to facts`; for `print_template_rules`,
      `print template rules and template dest rules` (as `print induction and cases rules`). For the
      name of a flag on an Isabelle without the feature, where it is an attribute that refuses to turn
      the flag on (section 5): `configuration option (not available)` (`impl_stage3a_opus.md` 6).
    - The sentences of the documentation (B 16; documentation is B3's, his word of 2026-12-25 06:41:47,
      section 8). They are in the package's `README.md`, proofread by a Fable
      agent (`readme_opus.md`, `readme_fable.md`):
      what an instance counts under `forward_app_limit`, with the bound on one
      instance; `template_argument_dest_limit`; the name argument and the qualifier; and the four
      sentences drafted in sections 6, 7 and 8 (`Write apply_templates on a fact given before the
      method …`; `(limit N) sets the limit …`; `Write template_instantiation in the locale …`;
      `Write template on the lemma …`), each in the README's wording. Its examples ran as one theory
      on the stock tree and on the feature's tree. Not run: the lines of its section "Installation".
14. If the package gets a trace option: the line for a rule withheld at a loop, and the line for R3.

Others:
15. The features `template_rules` and `hooks` (section 8). On his order: the move of `dev_patches` and `daily`
    to concept's branch with this feature in it (section 8), when concept B2's step is ready to be
    committed; for `template_rules`, whose patch is committed and on
    origin (cfae52c), the other files of the first release (`tools/*.txt`), and
    the release; for `hooks`, which is committed,
    on origin and registered in `contrib/isabelle-base-features` (his 「可以」 of 2026-12-27 05:06:52,
    section 8), the files of its package directory `hooks/`, each new file his to approve, and its
    release.
16. With E2 (section 9): leave for E2's sentence beside E 1.

## 13. Still to design, to check and to measure (B3)

- The package's errors and warnings are given only where the context is really visible (4.1 step 1); to check for the
  warnings given under `apply_templates?`: whether the context in which Minilang, AoA, concept's table and the hook
  apply the attribute is really visible (`two_forms_fable.md` §7).
- Not checked, of `concept_integration_fable.md`: its stand-in's `hand_on` has no chains, and the completion is not
  in its `walk2.ML` (run p5 T2 hands the recorded arguments over again by hand); nothing ran with concept, the
  hook, Minilang or AoA; the way with concept's real rules and what making and keeping them costs; whether the
  record of a block's opening is still in the level's context after a lemma is stored, on which the instance
  at the block's axiom rests (3.1); what a repeated call of concept's step on a theory costs; whether
  `template` stays in a block lemma's list after `Attrib.partial_evaluation`; its stand-in binds at theory
  level without the theory's name, which fails at a diamond (`completion/c2.out` M2).
- To measure: the flag on in the ported library; the cost per opening of a block; concept's own application before
  it is fixed; the completion's
  timings on a machine that is not loaded; how many arguments a real library records at theory level.
- Not checked, of the completion (`completion_fable.md` §7): a change of the table of dest rules at a saturated
  argument (the rest of it is run d1 of `D/review_1/defense_elegance-reuse-6`); the form of a
  rule inside its block at the declaration (run c1 E has the theory's form in a proof context); that the
  reverse look-up gives every pair of the forward one for trigger premises with parameters or assumptions; more
  than two parents; a rule deleted in one parent; a width at a merge; `Context.join_thys`, which runs no
  `Theory.at_begin` function.
- Not checked, from the reports: polymorphic rules and arguments; concept's way of fitting on an argument that
  `RS` instantiates; whether Minilang's HAVE exports `⋀i` as `?i`; concept's
  writing of the place as a morphism on a value whose head changes (`post_processing_fable.md` §5); the guard's
  warning at each caller, and where an Isabelle warning raised during an AoA operation ends up; no library was
  surveyed for the depth of its facts; the `TERM` premise of R3 with concept's way of fitting, with proof
  terms switched on, and with morphisms (`r3_fable.md` §8).
- Not run by the reports of 2026-12-26: anything with concept, Minilang, AoA or the hook on indexed facts; the
  record with real R1, R2, R3, hooks, loop detection and dest rules other than `∧`; the zero-indexed key with type
  variables; the way of fitting with concept's real rules (the function of section 8, which zone B is to
  write).
- Not checked, of the header's flag and of the two flags (`block_limit_fable.md` §5;
  `impl_stage3a_opus.md` 9, whose bodies ran on the feature's tree): concept's own commands for its
  blocks, and the merge with concept's line in the same function of `Isar/target_context.ML`, where a
  conflict is expected (section 6); the default 500 where it cuts (a header made all 120 instances
  under it, and the cuts ran at options set to 20 to 80); whether the order of the facts of one command
  changes an instance under the flags (run is only that two facts of one `assume` are two walks);
  `print_attributes`, PIDE and forked proofs; sessions above HOL with the change of Pure; a tree that
  has the hook's export and not the reader's.
  Not designed with it: the opening of a block of a concept and of an instance context under the flag
  `auto_apply_templates_at_context`, which is for concept's zones A and C (sections 5 and 8).
- Not checked, of `saturated_fable.md` (its §11): the stand-in has no loop detection, hooks, R1–R5 proper,
  dest rules but `∧`, generated names or messages; nothing ran with concept, Minilang, AoA or the hook; the
  command itself (the stand-ins `tinst` and `tinst2` are not the walk); a dest rule declared late at a
  saturated argument; more than two parents; a rule deleted in one parent; a rule declared inside a proof
  at a saturated fact; the limit against a real library; a batch
  build. Run on the stand-in only (s7, s9): the number of `(saturated N)`, and 30,000 and 100,000 (an
  application that ends at 99,840 instances: 39 s, 296 MiB kept; two growing rules to the error at 100,000:
  45 s, 1.1 GiB resident over the base). Inferred there: the result is not independent of the order where a
  list has `simplified` or a hook reads the context.
- Not checked, of `open_ends_fable.md` (none of its runs is on the package: every run is on a stand-in or on
  stock Isabelle, in the console of the stock worktree, without a build, at a load of 10–12.6 on 14 cores):
  - the completion at the beginning of a theory: the dest limit and a hook failure at a merge (the stand-in
    has neither); `Context.join_thys`; concept's own function in `Theory.at_begin`;
  - the warning where a dest rule cuts a completion: nothing run; that a late dest rule goes on at a
    saturated argument is reasoned and run by no report;
  - what a completion says: no stand-in has a message but the three saturated texts; where a warning given
    at `theory … begin` shows in PIDE;
  - the widths written when the walk ends: facts handed over together (several facts handed over in one
    walk); the real record; a machine that is not loaded;
  - the arguments of `apply_templates`: the source carried by a morphism (a bundle, a locale);
  - the flag `auto_apply_templates_at_context`: nothing of concept (the hook under the header's flag
    is run on the package, section 5);
  - `add_rule`: only the name hint of an instance was run (e9 B).
- Not checked, of the table of the attribute (section 6; `open_ends_fable.md` §8, `visible_theory_opus.md`):
  the real package; forked proofs; PIDE and a batch build; commands of theories outside Main; that the
  proof contexts in which an activation at theory level runs the BFS are dropped when the command ends
  (inferred).
- For concept's zones B and E, with the qualifier that `hand_on` takes (section 5): the segment of an
  entry that comes through an instance's condition (`add` for `subgroup⇘add⇙ S` below `subring S`), so
  that it is the segment of zone E's binding (its 9.10) and the qualifier of the site's chain rule. To be
  settled by a run when concept's step stands on the walk.
- To design, from the review of 2026-12-26 and its reports:
  - what `hand_on` records where no walk runs, for the entries that concept adds below a fact outside a
    walk (section 5; zone B's report on the saturated form, point 6);
  - for zone B's step (section 6): that it says `left` where it still holds work refused before, and that
    a repeated call on a theory adds nothing to the fact's count where it makes nothing new; in a saturated
    application and at the command's note, what "Needed of zone B's step" lists there (it reads `limit`
    and `count` when it begins, at each node; it takes its chain from the walk, at the note too; it keeps
    a rule that it withheld at an entry withheld there; it gives at the note what it gave in the walk);
  - for zone A, of the command in a block of a concept (`review_decide_applying_fable.md` R15;
    `concept_block_completion_fable.md` §7), and for zone C the same for an instance context, which uses
    the same target code:
    - one run on concept's tree of the note through `Specification.theorems` in a block, for an instance
      whose hypothesis is the block's premise and for one without a hypothesis, with the tag put by a mixed
      attribute of that note and with `consumes`;
    - for a context in a block of a concept or in an instance context: the kind and the name of its block,
      the same at every opening and in every theory, given to the package by the field `block_of` of the
      record that concept provides the dynamic dispatcher's way, made from `place_of` (sections 6 and 8);
    - on a theory: the block of that kind and name opened, as `context C begin` gives it, by the field
      `open_block` of the same record, through `Named_Target.init_other`; `instance_block` must be
      reachable for it (zone C). It must give the block's own names also when the theory comes from inside
      the storing of another block's fact (run q4). Whether the package wraps it in `Sign.local_path` or
      the opening does it is theirs and B3's;
    - who assembles the record in the last ML block of `Concept.thy`, which has no one keeper; the setter
      and the restorer of the header's flag for `as_statement` (section 8);
    - that a block's fixed variables and assumption are the same terms at every opening; for zone C to
      confirm for an instance context;
    - runs on concept's tree: the block of C opened while a block of C, or of another concept, stores a
      rule; opened in `Theory.at_begin`;
    - theirs to weigh, not needed: an opening made only for a completion pays concept's own work at the
      axiom (0.139 ms at the median today, more with template rules);
    - to know: `Concept_Package.Noted` is invoked with the command's instances as facts of the block; they
      carry the tag (`is_instance`).
- Not checked, of the review of 2026-12-26 and its reports. None of their runs is on the package: every run
  is on a stand-in or on stock Isabelle, in the console of the stock worktree, without a build, at loads of
  5 to 31 on 14 cores, so that times hold in their order of magnitude.
  - The command in a local theory (ruling R1): the record's declaration is not part of the runs j1 and j2,
    and the part of j3 that prints a name relative to its fact did not compile; the stand-ins of
    `D/review_1/defense_isabelle-facts-1` and `D/review_1/defense_implementability-1` have no hooks, no
    class, no block of a concept and no error of the saturated form; that one note for
    all instances keeps their order is read. Of what the record's declaration keeps, only run p1: a block
    that only fixes variables and a `sublocale` into an interpreted locale are inferred; a proof that
    interprets the locale and a locale below a `sublocale` ran on the joined stand-in (e1 X3, X4).
  - `review_decide_declaring_fable.md`: for the errors of a declaration, that the last application in a
    block of a concept is really visible and on the stored form (a stock emulation and reading), and its run
    a3 puts every assumption back, not the trigger premise alone; for the key of a rule, real sources and a
    real walk in one stand-in, the chain marks in the key, binding and qualifier replaced at an equal key,
    the cost of comparing lists at a merge, zone E's real registration; for a list with `template` or
    `template_chain`, a completion begun by a list inside a walk (run d2 nests it, so its counts are not the
    package's), the names of the instances of a rule made by a list, an inner pattern carried to the
    instance.
  - `review_decide_applying_fable.md`: for `(limit N)`, the real hook, concept's real function on it and
    Minilang (a
    batch with different N ran on the joined stand-in, p6 of `D/joined_standin/decide`); for the arguments
    of a method, Eisbach method definitions and timings; for a block of a
    concept, everything on concept's tree (the note under the mark, the same opening, `of_concept _` itself
    and that `K` comes out as `idh` there, an instance context, a later opening, `(in C)` as target).
  - `review_decide_mechanisms_fable.md`: for the probe at every rule, whole walks with R1–R3, hooks and the
    step of 4.3, pairs from the algebra libraries or the AFP, the unifier case beyond 18 pairs, memory; for
    the walk through the record, dest rules other than conjunction, the cost of concept's real step and of
    its real way of fitting called in each walk, the saturated form and the completion's index (the
    stand-ins have neither).
  - `review_decide_names_fable.md`: generated names and names that a caller gives; anything with concept
    (a block of a concept, zone E's bindings), Minilang, AoA; the cost; how Sledgehammer and `find_theorems`
    print (printed names were read through `Facts.extern` only); PIDE, a batch build, more than two parents,
    `Context.join_thys`; two locales with one base name.
  - The rulings that the review leaves to B3: the distance kept with the hand-on (R6) in the real package; in a
    batch (R7), the widths written by fact and node, and a stop put off to the end of the level where
    another fact opens the node right after; the merge of the record (R27) beyond three fixtures; a change
    of the table of dest rules (R24) at a saturated argument; the record `Template_Rules.minilang` (R35)
    with Minilang itself (the package's side is run, section 8).
  - Zone B's two reports of 2026-12-26: nothing of either is run on a walk. Of the one on an instance whose
    list hands it to concept nothing is run at all: the cases O1–O3, the stop in the default form and the
    saturated form after it are inferred, and the run c1 that it read (`D/review_1/defense_other-zones-3`)
    is on a heap that was not checked against today's sources; the command in a local theory with an
    attribute of concept in a list is run on the stand-in's second package, not with concept
    (`review_2/ruling.md` S2; section 6, step 4 of the command), and whether O1 still arises is to check
    with concept; not read through, `template_chain!` with such an attribute in one
    list. Of the one on the saturated form:
    concept's tests beyond `Reasoner` and the first 61 theories of `Item_Rules`.
- Not checked, of `standin_findings_fable.md` and of the joined stand-in (`D/joined_standin/emul_j.ML`, with
  the decisions as switches in its copy in `D/joined_standin/decide`). None of their runs is on the package:
  every run is on the stand-in, in the console of the stock worktree, without a build, at loads of 10 to 22.
  - Not in the stand-in: the loop detection, the step of 4.3, the saturated form, generated names, the
    messages by hand, concept, Minilang, AoA, the hook. Nothing is timed; no batch build, no PIDE.
  - `K` (A 1): the cost, at most one look-up per segment of `N`; generated names; a block of a concept.
  - An error while a list is read (A 2): `specification`; the assumption of a concept's header; PIDE.
  - The distance 0 (A 3): beyond the three constructed surveys.
  - A nested `template` in one command (A 7): a named locale and a proof; the saturated form.
  - A rule without a name (A 9): a block of a concept, where concept applies the attribute itself.
  - The orders at a merge (B 4, B 5): beyond the fixtures of l1 and k1. A registration made by a list
    while a walk runs (B 11): beyond run d1 of `D/joined_standin_2`, the nested `template` with the rule
    declared last.
- Not checked, of `standin_2_findings_fable.md` and of the second joined stand-in
  (`D/joined_standin_2/emul_j.ML`; its report `joined_standin_2_opus.md`; the report's decisions as
  switches `DECIDE` in its copy in `D/joined_standin_2/decide`, on which the 20 bodies give 971
  expectations and none differs). None of their runs is on the package: every run is on the stand-in, in
  the console of the stock worktree, without a build, at loads of 8.5 to 15.
  - Not in the stand-in: the loop detection, the probe and the step of 4.3, the saturated form, dest rules
    other than conjunction and the completion at a change of their table, a way of fitting, the messages
    of the form by hand (where R1 refuses, only "0 made" was checked), generated names, concept itself,
    the dynamic dispatcher, Minilang, AoA. Nothing is timed; no batch build, no PIDE.
  - Nothing ran on concept's tree. Read there: `named_target.ML`, and `place_of`, `notes` and
    `declaration` of `concept_package.ML`. That the block's part of the record is context data (A 1), the
    names asked of the theory as it is now (D 1) and the block's own level (C 17) rest on those readings
    and on the emulation, in which a block of a concept is a nested context.
  - The names in a block of a concept (D 1): in an unnamed context with an assumption inside the block.
  - A list that changes the theorem (A 3): the name hint while the list runs, in a real simp trace; a
    post-processing hook that changes the instance. The hint of a later name of a sequence while its
    list runs is run (4.1 step 9, "What the hint is for"; body nh1 of the package).
  - Two rules with `!` that hand one argument on (A 4): beyond TW, TL and the three surveys.
  - The command's own "Duplicate fact declaration" (A 7): at a class; a merge of a theory that has the
    theory-level instance with one that has the locale's.
  - What the morphism carries (C 14): that the trigger premise keeps its number where an entry is kept is
    inferred.
  - The hand-ons at distance 0 counted within the level (C 4): no case in which the two countings differ
    was run.
- Not checked, of `dispatcher_shapes_fable.md` and of the three audits of hooks behind it
  (`hooks_audit_plan_opus.md`, `hooks_audit_pure_opus.md`, `hooks_audit_concept_opus.md`). The audits read
  and ran nothing; every line that they give in place of a hook is untested. The report ran one thing, p1
  of `D/dispatcher_shapes`, which emulates the dispatcher's lookup on stock at a load of 17–20.
  - With the dispatcher: concept's own provision of the record. The package's request, the lookup
    inside the function on the hook and the cost with the real dispatcher are run with the record of
    the tests (sections 5 and 8).
  - The step of another package: whether concept's step needs anything of one hand-over beyond fact and
    form; for concept B2 to confirm that `one` and `taken` with the fact are enough for its step.
  - The block of a concept: whether a concept and an instance can have the same name; `open_block` from
    ML inside `Theory.at_begin`, while another block stores a fact, and for an instance context; for zone
    C to confirm that a block's fixed variables and assumption are the same terms at every opening.
  - Zone B's measurement "with concept's function off the hook" (section 6) needs another switch.
  - Read by search only, for the interfaces with other packages: this plan's sections 3, 4.2, 4.3, 7 and
    9 to 13; the designs A to E; Minilang's and TAT's code beyond `concept_hooks.ML`.
- Not checked, of `concept_block_completion_fable.md` (the block of a concept is emulated on stock by
  `context fixes S :: nat assumes ax: "mon S" begin`, with stand-ins of the command, the attribute, the
  hook and the table in the theory):
  - Nothing ran on concept's tree: the opening by name from ML; an opening while a block is storing a
    lemma; an opening in `Theory.at_begin`; the note under the mark; `of_concept _`; an instance context.
  - That the fixed variables and the assumption of a block are the same terms at every opening: read for
    a block of a concept (`elements`, `concept_block`, the stored scheme), not looked at for an instance
    context.
  - The real package: the walk, R3, limits, the saturated form in a block, chain rules and what is handed
    on below a block's fact, dest rules, the messages.
  - An instance whose list declares it a rule (a completion inside a completion); the same question
    exists on a theory.
  - A fact handed over in `context C opening b begin`: the completion opens the block without `b`.
  - A theory with a path of its own (`Sign.mandatory_path "alg"`): under `Sign.local_path` the completed
    instance has no `alg` segment while the block's own facts have one (inferred); section 7 has the same
    on a theory.
  - The cost on concept's tree with template rules at the axiom; the four slow instance contexts. The
    times are from a loaded machine.
- Not checked, of the re-review (`D/review_2/`; `ruling.md` S1 to S21). None of its runs is on the package:
  every run is on a stand-in in the console of the stock worktree, without a build. The judge's joined copy
  (`D/review_2/judge/emul_j.ML`) has the repairs of S1 to S3, S7, S9 to S11, S13 to S16 and the HHF part
  of S20, that of S2 as a flag in the context; `emul_s.ML` adds a small saturated form (S5), `emul_u.ML`
  the set of facts per argument (S4), `emul_t.ML` the state of the list on the theorem (S2). In none of
  them: `del_rule` with the record of `add_rule` (S17), the error and the warning for a dest rule (S19),
  the loop detection; the third joined stand-in has the first two (the next point). Nothing ran on
  concept's tree.
  - What only the implementation can show:
    - the lasting record and the state of an instance's list, that is the two states of the tag, on
      concept's tree;
    - dest rules in a block of a concept.
  - The lasting record (S1): the flag `auto_apply_templates_at_context` itself (the form
    `apply_templates?` in the header stood for it); the saturated form; concept's real opening; that
    concept's simp solves the premise of the stored `C.ax.R` (inferred).
  - The two states of the tag (S2): anything with concept; whether O1 still arises.
  - The set of facts, and depth and limit per fact (S4, S5): the saturated form of the judge's copies has
    no loop detection, no approved texts and no step of concept; a block of a concept and a merge with
    the value given per fact; the cost of the set, one entry per pair of an argument and a fact.
  - Distance 0 where the rules with `!` make a cycle (S6): that without a cycle the guard refuses nothing,
    and that handing over the argument itself makes the missing instance, are inferred.
  - The names (S9 to S13): a `sublocale` that changes a parameter which stands in the rule and not in the
    argument; a merge of theories with the questions asked of the locale; the cost of opening the locale
    by `Locale.init` beyond the three figures given, and of the last step of `K` (one intern and a few
    look-ups per fact handed over, not timed); a rule declared inside a block with two arguments of one
    fact, which gave no instances in the defender's run C2 and was not looked into.
  - The key (S14 to S18): the cost of one `Thm.implies_intr` per assumption of the context at a `del`,
    and that this deletion can remove another theorem's rule whose proposition is literally `A ⟹ lemma`;
    the cost of comparing the values of very long facts; zone E's real registration with `del_rule`.
  - Declarations (S19 to S21): the error and the warning for a dest rule ran on a stand-in attribute;
    dest rules in a block of a concept are read, not run; whether a stock command other than `inductive`
    and `inductive_set` lets a pattern name a constant that the same command defines.
- Not checked, of `standin_3_findings_fable.md` and of the third joined stand-in
  (`D/joined_standin_3/emul_j.ML`, one stand-in with every repair of the re-review in this plan's form; its
  report `joined_standin_3_opus.md`; the decisions of `standin_3_findings_fable.md` as switches `DECIDE3`
  in its copy in `D/joined_standin_3/decide`, on which the 48 bodies give 1,614 expectations and none
  differs). None of their runs is on the package: every run is on the stand-in, in the console of the stock
  worktree, without a build.
  - Not in the stand-in: the loop detection, the probe and the step of 4.3, the guard of the dest rules
    with its test at registration, the completion at a change of the table of dest rules, a way of
    fitting, generated names, the messages of the form by hand, the approved texts of the warnings of a
    cut completion (log lines stand for them), the header's flag (the form `apply_templates?` in the
    header stands for it). A block of a concept and the second package are emulated. Nothing ran on
    concept's tree. Nothing is timed; no batch build, no PIDE.
  - The recorded `K` (A): a merge of theories; generated names; a block of a concept; the cost of the
    look-up, one per entry at each application of a locale's declaration under a prefix.
  - `is_instance` in the tag's first state (B 4): what "no" would do is inferred; the control changes
    none of the expectations.
  - When a fact handed over saturated is due at a merge (B 6): that looking from the rules that a parent
    lacks finds every such hand-on is inferred, as it is for the pairs (section 5).
  - The warning of a saturated completion that is cut (C 1): in a block of a concept; at a change of the
    table of dest rules; with the approved texts.
  - The check of a fact named in a list (C 2; 3.1): run on the stand-in; a block of a concept, where
    concept's export carries the values, is not checked. Nor are bundles, `specification`, and type
    variables that a block fixes (the stand-in asks for term variables only).
  - Of the re-review's cases on this stand-in: the way round of S6 (the argument itself handed over); the
    chain rule of S1 in a block that fixes variables; the cost of the set of facts; of S6 at a merge,
    more than that the import order and the place decide.
- Not checked, of the implementation (the reports of section 14) and of the reports that decide its
  points (`impl_decide_2a_fable.md`, `impl_decide_2b_fable.md`, `impl_decide_2c_fable.md`,
  `impl_decide_2c_d_fable.md`, `impl_decide_2d_fable.md`, `impl_decide_left_fable.md`,
  `impl_decide_left_2_fable.md`, `impl_decide_sat_fable.md`, `impl_decide_sat2_fable.md`,
  `impl_decide_sat3_fable.md`, `impl_decide_sat4_fable.md`, `decide_texts_fable.md`). Every run is in the
  console of the stock worktree, on the package or on a copy of it; the first two of them ran at loads
  of 1.8 to 7.2 on 14 cores, the third at 1 to 6, the fifth at 5 to 10, `impl_decide_left_fable.md` and
  the two after it on the saturated form at 8 to 20, `impl_decide_left_2_fable.md` at 11 to 34.
  - Nothing ran on concept's tree or with concept's real code: a block of a concept and the second
    package are emulated. Nothing ran in PIDE: the markup and the positions of the messages are not seen.
    The session builds, and so does the session of its tests (section 14).
  - `impl_decide_2a_fable.md`: on its copy, the bodies other than g1, g2, g3, s19, w1 and its own; the
    test at registration that ends at the rule's own result (3.3), on higher-order rules; the memory
    that a doubling dest rule takes, on an idle machine; the name of a rule in a message for a rule in a
    block of a concept and for a rule with a generated name;
    `template_argument_dest` in a list by the command in a block or in a locale; a raised
    `template_argument_dest_limit` on a theory (read); whether concept's step is content to run in a
    context that is not visible, which is for concept B2 to confirm.
  - `impl_decide_2b_fable.md`: the cost of the loop detection in the package (the timing runs l2 and l3
    of `D/loop_detection` are not repeated on it); that every walk of one layer ends by itself, which is
    inferred from the guard and the form (the bodies whose rules with `!` make a cycle, p7, s06, s18 and
    w2, end); a rule on a carried chain whose key changes under the morphism, and the chain begun again
    at a hand-on at distance 0, both inferred (section 6); all bodies together on its copy `d5` after its
    last changes (ld3, dz1, p7 and dz2 ran after them).
  - Accepted without a case (`impl_decide_2b_fable.md` D 6): two parents of a merge that hold different
    chains for one argument; the first import's stays (4.1 step 10). The chain kept at a merge shows
    where a later walk that asks the loop detection, under the limit or at a saturated fact, applies at
    that argument a rule that is on one parent's chain and not met there. At a saturated fact it is the
    case of two ways to one argument of a round, where the way that came first decides by one round
    (section 6, "A loop of template rules in a saturated application"; inferred for a merge: run sat6 3d
    has two theories with half of a round each, with one result in both import orders).
  - `impl_decide_2c_fable.md`, whose decisions stand each in its place (4.1 steps 1 and 3, 4.2, 4.3,
    section 6): rules whose proposition is not β-normal;
    under Isabelle's default options, a case in which the unifier's search passes its bound after one
    unifier is found; the unifier case beyond 20 pairs, where the memory is inferred from the doubling;
    a whole walk of the package timed against the stand-ins' figures of section 6; the bodies p7, s05,
    s06 and w2 command by command, for where "No template rule applies …" is given in them; an
    exception of `Thm.biresolution` other than "no unifiers" and "multiple unifiers", which the package
    lets through (`impl_fix_2c_opus.md`: no way to reach one is known, inferred).
  - The uses of `RS` and `RSN` that read the theory (no case; at their patterns the unifier does not
    search, inferred): the `RS` of a dest step (`dest_results` in `template_store.ML`), which reads the
    theory as `mk_atomize`'s does (`impl_decide_2c_fable.md` D 2); `th RS rule` with `conjunct1`,
    `conjunct2` and `spec` in `open_moves` of `forward_loop_detection.ML`, concept's file; and
    `Drule.compose` in `own_instance` of `template_declaration.ML`, at a declaration
    (`impl_fix_2c_opus.md`, "For you to know" 1; `code_review/ruling.md` C18).
  - `impl_decide_2c_d_fable.md`: a fact reference with attributes in its brackets (`g[OF …]`), and a fact
    of several theorems in the header of a block or at the `assumes` of a goal (inferred the same, since
    each is applied theorem by theorem).
  - `impl_stage2d_opus.md`: a tree with the feature `fast_abbrev_printing`; `show_abbrevs = false`; the
    cost of one generated name; the memory of the index.
  - `impl_check_q1_opus.md`: a higher-order rule that `RS` refuses on an instance and not on the general
    fact; the limit 0; the silent application at an interpretation with a doubling rule (the body a1,
    O3, has a bundle only); memory; a third rule that leads to two rules already in the table that
    double together (3.3, inferred).
  - `impl_decide_2d_fable.md`: a hand-on by a node of another package behind
    a template step that the command leaves unopened (C) is read only; the memory of the tables and of
    the field `data`; the cost of A 1 at more than 300 facts that cannot be taken apart; a merge with
    10,000 recorded arguments of a parent that lacks a dest rule (B 2 is measured at a declaration), and
    the change at a saturated argument; all its timings are single runs, and the 10,000 facts of D have
    no baseline.
  - `impl_fix_2d_opus.md`: the runs dt4 and dt5 on the package; the memory of the tables of the names and
    of `data`; a merge of records larger than the one of `code_review/ruling.md` C14 (two parents with
    1,000 facts in common: the theory begins in 116 to 294 ms by the chain rules of a fact, and its
    record holds 664 to 2,337 words beyond its parents'); the time of a command on a theory at a fact
    recorded before.
    That `run_walk` keeps for the command the arguments that a walk passed without looking at them but
    at which it counted is from reading the code; no run shows a case that needs it.
  - `impl_loop_text_opus.md` and `impl_texts_opus.md`: concept's real code calling `is_choice` and
    `round_lines`; the stand-ins `Cpt3` and `Cpt4` with a loop; the time the warning of a loop takes; in
    PIDE, that the propositions of the block are plain text, without markup (read); users of
    `cond_warning` and of the field `bang` outside the package, beyond a search of `contrib/concept`,
    `Isa-Mini`, `Theory-Agent-over-Trees`, `Semantic_Embedding` and `auto_sledgehammer`, which found
    none; the sentences of the documentation (section 12 item 13), which were no part of that work.
  - `impl_sat_opus.md`: a completion in which N cuts one step and another stops at its own limit; a step
    that takes the count past N without saying `left`; two saturated facts of one command that reach
    the same node of another package.
  - `decide_texts_fable.md`: that P1 has no case is inferred, not run; `PlainAgent/` of Isa-Mini, an
    experimental agent that writes Minilang text and reads the exception's message, is neither AoA nor
    TAT and was not followed.
  - `impl_decide_left_fable.md` and `impl_left_opus.md`. A: that the search for a name is exact is
    argued, and tested by the suite and by the body sn1 (section 14). B: the memory of what a proof
    context keeps until its record is read (each kept record holds the context of its application); an
    `interpret` in a proof and a locale below a `sublocale`, timed (the body lz1 has their results); a
    block of a concept beyond the suite, where the theory's part is joined at once. E: two
    interpretations in one proof; a merge. F 2: read only, not run for itself. G 1: what still grows
    faster than the levels; on the package, the times at 4,000 levels and a saturated application that
    does not end; the baseline at `(saturated 100000)`; the widths compared with those of the package
    of 2026-12-27 10:20 UTC in locales and blocks (section 14 has the comparison on a theory and in
    proofs). Their timings are CPU, single or double runs; the figures of run at3 vary by up to a
    factor of two between runs.
  - `impl_decide_left_2_fable.md`. Its point 1: a merge of theories with an entry of another package
    below a fact of a command, and a block of a concept; that nothing reads the list of the facts handed
    over for such an entry there is read, not run. Its point 2: the `K` of a fact handed to another
    package, which is no recorded argument and comes again when that package's step hands on (read); a
    fact handed over from ML on a theory and recorded where the walk passes it, in a proof context and in
    a block of a concept beyond the suite; the order of the record's list where passed and opened facts
    are mixed in one walk (read: the facts that are passed enter the list behind those that are opened,
    and a completion takes the facts in that order). Its point 3: a stop said by a walk begun at the end
    of the command's walk (read, not run); a hand-over there through `Forward_Walk.hand_over` in place of
    `hand_on`; the same with the point "At theory level" of section 6 ("One layer only").
  - `impl_decide_sat_fable.md`, `impl_decide_sat2_fable.md` and `impl_decide_sat3_fable.md`: anything
    with concept's code (the second package is the stand-in `Cpt8` of their bodies); a merge of theories
    with concept's stopped work
    inside a saturated fact; a block of a concept, an instance context, `sublocale`, more than two
    parents; the count from 0 at the note where the fact had a width before the command, and a round
    that only the note's run reaches; a round of the second package's rules cut in a completion on a
    theory that is not visible (read only: the stand-in's rules are not theory data, so no merge brings
    one); the cost of the loop detection in the saturated form on large terms (its bound there is the
    size of the fact plus 64 times N; the times are of small terms: 0.008 s at N = 1,000 and at
    100,000, run sat2); of the count of its own in a walk of one layer (section 6, "Concept's node at a
    full count"), the default form in a named locale and in a block, and an instance whose fact had a
    width before the command; the note applied again at an instance that the record has, the way not
    taken (section 6, "With the command's note"), is not built or run. All their times are single runs,
    and so are the counts of run sat7, in which no times were taken.
  - `impl_decide_sat4_fable.md`: anything with concept's code; a block of a concept (that concept's
    hand-over at an opening and in a header stays under the limit there is inferred: such a block is a
    nested context or a named target, where `Named_Target.is_theory` does not hold), an instance
    context, a class, `instantiation`; the cost of an entry recorded as a fact handed over, in memory
    and in time on a large record; `bundle`, `unbundle` and `open_bundle` with an attribute of another
    package; `hand_on` where no walk runs, at theory level (read only); nothing ran together with the
    count of its own in a walk of one layer.
- Not checked, of the reports on the package after its second stage (`impl_decide_sat5_fable.md`,
  `equal_propositions_fable.md`, `code_review/ruling.md`, `review_points_fable.md`,
  `list_values_fable.md`, `list_ml_fable.md`, `rereview_opus.md`, `rereview_decide_fable.md`,
  `rereview_decide_2_fable.md`, and the reports of section 14 on what was made of them). Every run
  is in the console of the stock worktree, on the package or on a copy of it, on a loaded machine;
  the two sessions were built once (section 14).
  - Nothing ran with concept's code, and nothing on concept's tree but the run of
    `code_review/ruling.md` C20 (3.1): the second package is the stand-in `Cpt5`, a block of a concept
    the tests' emulation. Nothing ran in PIDE, the output of `print_template_rules` and of the
    command's printed results included.
  - `impl_decide_sat5_fable.md`: three instances of one command with one fact; two instances of
    which an interpretation changes one; a merge of theories that have the two commands; a merge at
    which a block has something due; a walk that an action at the end begins in the command's
    context; for the prefix of the command's naming, a list with `apply_templates` in a locale,
    `interpret` in a proof (read) and a block of a concept inside which an unnamed block stands; for
    "At theory level", `instantiation`, `overloading`, `experiment` and `context includes`.
  - `equal_propositions_fable.md`: concept's hook, its extraction and the library; whether concept's
    hook gives the same proposition at a condition as at the site's copy (read from E2's counts);
    times on a quiet machine, and on a theory; the test at registration in zone E's code (sites taken
    in another order, lists that differ between sites, a site registered afresh after `simp del`);
    the qualifier below a nested hand-on of concept (read in `hand_on`).
  - The values of a list (3.2): with concept's post-processing hook; in a block of a concept, whose
    `zero` step names the variables of each value from zero by itself, where two variables of the
    rule share a name; `global_interpretation`; a rule with two type variables of one name and
    different sorts; the time of a command with many instances that have variables of their own.
  - What a command's declaration writes (section 6, "What it writes"): a fact that another package
    hands over at the end of the command's walk and that is new only in the set of facts of an
    argument that the record had is not written (read; on a theory the result is the same either
    way, and it is not run in a block); the cost where one saturated fact has a very large tree and
    a rule is new in it.
  - The re-review: where ML hands over a template fact and a fact of another package together, the
    entries come before the template fact in the order of the facts handed over (inferred); where a
    name goes (section 6, step 3 of the command) in a block of a concept, whose record stands under
    the block's name; for the known limit of `K` of an instance (section 7), two prefixes and a
    locale below; the time of the record read at a node of another package where the note asks
    whether the context has it; whether it is the case (b) of section 6 that, with a rule of the
    second package declared behind the locale's command, a block-only `interpretation` and the
    command in the block print and bind nothing (`impl_rereview_2_opus.md` 4, inferred so).
- Not checked, of the third stage and of its review (`impl_stage3b_opus.md`, `impl_decide_way_fable.md`,
  `review_stage3_fable.md`, `given_key_fable.md`, `after_diff_fable.md`; for the header's flag and the
  two flags, above). Every run is in a console, of the stock worktree or of the feature's tree, on the
  package or on a copy of it, on a loaded machine.
  - Nothing ran with concept's own functions or on concept's tree: the record is that of the tests,
    and its way of fitting gives the entailments that a body registers. Nothing ran in PIDE or with
    forked proofs; no theory has more than two parents.
  - The way of fitting: a way whose rules differ from call to call; polymorphic rules of a way; the
    cost of a completion with a way, and of the index with many arguments and a way, also with
    concept's own; a rule that a list declares inside a walk at theory level, and its completion (the
    case of section 6 is run in a proof); an error of the way at a merge of theories, which would end
    the beginning of the importing theory (inferred); that concept's function raises no error on real
    facts (read: `path_entailment` and `by_steps`).
  - The index: an argument once entered with the term that every rule finds keeps that entry beside
    its later terms until the table of dest rules changes, so that every later rule still asks it
    (inferred).
  - What "already given" is where a list has values (section 6): an inner `template` whose list names
    such a variable (inferred); a type of the list among the terms, and
    `Attrib.internal_declaration` (read); two arguments under one fact (`foo[OF h1]`, `foo[OF h2]`) with one
    result and different values; a block of a concept; `sublocale`; the selection `a12.r(2)`; the time
    of a whole hand-over.
  - The warning of a loop at a very large fact (`Forward_Walk.one_line`): read only
    (`doubling_time_opus.md`).
- Noticed, not decided (`after_diff_fable.md`, "Seen, not among the three"; runs sr2 P2 and P5 of the
  package's `tests/out/review3`):
  - After a saturated command and an entailment registered at an argument below the fact, the command
    in its default form does not go through that argument, so the argument is not entered again, and
    a rule declared later finds nothing there. It is 4.1 step 10 as it stands ("goes through it").
  - After the command on the theory and an entailment, the command at the same fact in a named locale
    enters nothing in the theory's index, so a rule declared later on the theory finds nothing through
    the entailment.
- A fact of a concept's block in the list of a template rule has the block's structure as a variable
  that the rule has too. An instance gives the terms and types of the list their values and leaves
  the facts (3.2), so this fact keeps the variable. Which step gives it the value, concept's hook or
  the package for the variables that concept's export made, is open; it is concept's question first
  (`list_values_fable.md` 7).

## 14. Order of work and tests

`[waits]` (ruling R29; the order and the tests as `D/review_1/defense_implementability-7` has them.)

`[waits]` The state of the review (`D/review_1/ruling.md`, and its re-review `D/review_2/ruling.md`): the
judge of the re-review asks no further re-review. Every ruling of the re-review settles with the author
by the correction of single passages; no point of the owner's changes. In place of a further re-review
the judge sets three conditions under which the implementation may begin. The three hold:
1. the corrections of the rulings S1 to S21 are entered in this plan. Each is cited at its passage as
   `review_2/ruling.md` S<n>, and section 12 item 45 lists them;
2. the joined stand-in is brought to the corrected text: `D/joined_standin_3`, one `emul_j.ML` made from
   the judge's copies in `D/review_2/judge` (its report `joined_standin_3_opus.md`), with the decisions
   of `standin_3_findings_fable.md` as switches `DECIDE3` in its copy in `D/joined_standin_3/decide`
   (what it has and lacks: section 13);
3. the new cases named in the rulings (the fixtures "From the re-review" below) and the cases of those
   decisions (the fixtures "From the third joined stand-in") are bodies with expectations taken from
   this text, and all bodies have run once: 48 bodies, 1,614 expectations, none differs.

A difference in those runs that cannot be traced to a slip of the stand-in is a design question for this
plan. The design questions that the runs showed are decided by `standin_3_findings_fable.md`, each
decision entered at its passage (section 12 item 46); none is open.

`[waits]` The state of the implementation, as its reports have it (in `D/`: `impl_stage1_opus.md`,
`impl_stage2a_opus.md`, `impl_stage2b_opus.md`, `impl_fix_2a_opus.md`, `impl_stage2c_opus.md`,
`impl_fix_2b_opus.md`, `impl_fix_2c_opus.md`, `impl_stage2d_opus.md`, `impl_check_q1_opus.md`,
`impl_fix_2d_opus.md`, `impl_followups_opus.md`, `impl_loop_text_opus.md`, `impl_texts_opus.md`,
`impl_sat_opus.md`, `impl_left_opus.md`, `impl_cut_opus.md`; of what the reports after the second stage
decided and of the two reviews of the code, `impl_five_opus.md`, `impl_review_opus.md`,
`impl_points_opus.md`, `impl_values_opus.md`, `impl_values_2_opus.md`, `impl_rereview_opus.md`,
`impl_rereview_2_opus.md`, `impl_rereview_3_opus.md`; of the third stage and of what its review and
the reports after it decided, `impl_stage3a_opus.md`, `impl_stage3b_opus.md`,
`impl_review3_opus.md` and `impl_three_points_opus.md`, the last of 2026-12-28 10:39 UTC) and as
B3's build of 2026-12-28 10:54 UTC has it.
All eight steps of the order of work below are in the package as far as they are the package's own:
with the steps 1 to 6 and the session of the tests with its three checks, the header's flag and the two
flags, with the patch of Pure in the feature's tree (step 7); and of step 8 the request for concept's
record with its five fields, the way of fitting among them, and `hand_on`. The record
`Template_Rules.minilang` is in it too. What is concept's of step 8 (its step on the walk, the record
that it provides, its calls of `hand_on`), Minilang's change and zone E's registration are those
zones' work (below). The code is reviewed (`code_review/ruling.md`, 44 agents, C1 to C34) and reviewed
again in short (`rereview_opus.md`, F1 to F7); the third stage, with the values of a list, is reviewed
too (`review_stage3_opus.md`, seven findings). What the reviews and the reports beside them decided is
in the package (section 12 items 51 and 52).
The package is in `contrib/template_rules`, the working tree of the feature's repository: `ROOT` (the
sessions `Template_Rules`, parent `HOL`, which names the session `Performant_Isabelle_ML`, and
`Template_Rules-Test`), `Template_Rules.thy`, which imports `Main` and
`Performant_Isabelle_ML.Performant_Isabelle_ML`, loads the ML files and declares the default dest
rules, `README.md`, `LICENSE` and `tests/`. It is committed and on origin (9a5a051).
- In the package and tested:
  - What the third joined stand-in has (`D/joined_standin_3/decide/emul_j.ML`), made into the package's
    files, of the steps 1 to 6 of the order of work below: the walk with its record and the record's
    merge, the two options of the limit and the saturated form; the store of rules and the table of dest
    rules; the record of the template step, the lasting record and the part kept under a block of a
    concept; the names; the hooks, one application and the binding when the walk ends; the command; the
    completion at a declaration and at the beginning of a theory; the declarations with their checks; the
    attributes, the command and the function in `Theory.at_begin`.
  - The dest rules (3.3; section 5): the option `template_argument_dest_limit` and the guard at an
    application; the test at registration, which ends with the approved error as soon as the rule under
    registration opens a part of its own result, and with the limit's error where the limit ends it
    (`impl_check_q1_opus.md`: one recursion, `take_apart own` in `template_store.ML`, with
    `own_parts_of` and `OPENS_OWN`, and `check_dest_rule` in `template_declaration.ML`); the checks,
    the errors and the warning of a dest rule's declaration, on the form in the block and on the
    exported form, the error for a dest rule declared in a context with assumptions among them, in its
    approved text (3.1; `impl_followups_opus.md`: `stated_assumption` in `template_declaration.ML`); the
    completion at a change of the table, at `del` too and at the beginning of a
    theory whose parents' tables differ; the name of a rule in a message (section 8); `cond_warning` for
    a step (section 6).
  - The loop detection (section 6): `forward_loop_detection.ML`, byte for byte concept's, loaded before
    the file of the walk; the walk's loop entries `chain`, `extend`, `loop_at`, `with_origin`; the question
    asked for a template step in a walk under the limit and in a saturated one, and for a step of another
    package in every walk, after the hooks and after the look-up of the propositions given; the rules withheld at an
    argument, in the record, and no mark of a withheld rule in the walk; the warning in its decided text
    (section 12 item 13), in all its forms, with concept's cut and type lines in its block (`loop_warning`,
    `one_line` and `round_lines` in `forward_walk.ML`; `impl_loop_text_opus.md`), and `is_choice` and
    `round_lines` in the public signature for concept (section 8).
  - One rule at one argument (section 4; section 6, the bound): the probe before `RS` with the bound of
    100,000; `RS` given the context of the walk; the step of 4.3; R1 and R3 in full; the error and the
    two warnings of the form by hand, with every rule that the index gives tried for them at each
    hand-over by hand; the warnings of the bound, one for each fact handed over, in the approved texts.
  - The index of the opened arguments (4.1 step 10; section 5; `impl_stage2d_opus.md`): the field
    `index` of the record of the template step, an `Item_Net` that has each argument with the
    conclusions with which the store of rules is asked. An argument that a walk on a theory opens
    enters it when the walk ends, and so does what the command carries to a theory or keeps there for a
    block. A completion asks the arguments whose parts changed, those that the index finds for the rule
    and, where the rule's instances handed something on, those below a saturated fact; the arguments
    of another record, the theory's for a block and a block's for the theory, only where that record
    has a fact of this one (`has_fact_of_record` in `asked_arguments`; `code_review/ruling.md` C19);
    each is checked
    again by the test that a completion without the index makes, so the index only narrows the search.
    On a copy that also goes through all arguments the bodies give 18,152 checks, the same in both, and
    no argument is missing from the index.
  - Generated names (section 7; the same report): the name is generated in `make_instance`, and only
    where the rule has a name; the record of the template step has the count per shortened name (the
    field `shortened`).
  - The approved texts of the warnings of a completion that is cut (section 6; the same report), for a
    template rule or a chain rule with a name, for one without a name, and for a merge. The causes come
    from `template_completion.ML`; `forward_walk.ML` chooses the warning.
  - What the stage of the index of the opened arguments and of the generated names decided
    (`impl_decide_2d_fable.md`; `impl_fix_2d_opus.md`). At a change of the table of dest rules, one set of
    changed arguments, for which the index is renewed and which are handed over again, what is settled
    at a part staying so (section 5; `code_review/ruling.md` C16; `changed_arguments` and `complete_in`
    in `template_completion.ML`, `opened_parts` in `template_store.ML`). The field
    `data` of a node, and on a template node the data of its hand-on (4.1 step 10; section 6). The tables
    for the names in place of the searches (4.1 step 9; `template_names.ML`, `template_application.ML`,
    `template_record.ML`); in the walk, the facts handed over and the dropped facts told apart by tables
    and the levels kept as a queue (`run_walk` and `walk_levels` in `forward_walk.ML`). The command's
    declaration through what the walk has seen, each theorem through the morphism once (section 6, "What
    a command costs by the size of the record"; `Seen`, `keep_seen` and `seen` in `forward_walk.ML`;
    `walked_of`, once for a command, and `carried_record`, in each context, in
    `template_instantiation.ML`). The four places that `impl_stage2d_opus.md` marks as GAP in the code,
    as statements (`index_terms`, `name_source`, `join_step_record`, `carried_record`).
  - The texts (section 12 item 13; `impl_followups_opus.md`, `impl_texts_opus.md`, `impl_sat_opus.md`):
    the approved ones word for word, and those that B3 decided, each in all its forms; the code has no
    mark "text not approved". One function prints a rule by its name, else by its proposition, and
    several rules one per line (`print_rule` and `print_rules` in `template_names.ML`); the warning of
    the bound has its own. The warning where a walk stops ends with `declare [[forward_app_limit = N]]` on
    a theory and wherever the command's `run` gave it (the command in both forms, and a completion in a
    block of a concept), and with `apply_templates (limit N)` elsewhere (`stop_warning` with `is_command`
    in `forward_walk.ML`).
  - Concept's step with a count and a limit of its own in a saturated application, and the two changes
    at the command's note (section 6, "Concept's step inside a saturated application";
    `impl_decide_sat_fable.md` B and C; `impl_sat_opus.md`). For a `Saturated` root and a node that is not
    the templates', `step_root`, called once for a step in `run_step`, gives the step a root of its own:
    `ordinary` is the limit without `(saturated N)`, `left_ordinary` says that in a saturated
    application such a step left work at that limit, and `outer` is the count of the fact handed
    over, to which `add` goes too. The step's
    root shares with the fact handed over what is said for it (the loops, the nodes seen, the
    instantiations not made). `taken` and `one` of such a node are given the count and the limit of the
    fact handed over; only the step has its own. `loop_at` asks where the node is not the templates' or
    the walk is under the limit. The walk that the note begins counts from 0 where its root is in the
    tag's first state, the walk is no completion and the command's declaration has told the node
    (`is_again` with `Opened`, `put_opened` and `forget_opened` in `forward_walk.ML`; `opened_in` and
    `carry_record` in `template_instantiation.ML`); the command's declaration writes the width of the
    fact of a kept node of another package (`others` and `is_kept_fact` in `template_instantiation.ML`).
    Where no other package has a step, the walks cost what they cost without it (medians of 40 rounds,
    the package without and with the change in one console at a load of about 13: 25.4 and 25.8 ms for a
    proof with 220
    instances, 162.7 and 167.1 ms for the saturated command with 220; the rounds of one case spread by
    more than 1.5 times).
  - The points left by the implementation (`impl_decide_left_fable.md` A to G; `impl_left_opus.md`).
    - A (4.1 step 9): the search for a name begun behind the names found given (`Sequences` and
      `put_sequence`, `walk_instances`, `add_instance` and `choose_name` in `template_names.ML`;
      `settle_names` and `make_instance` in `template_application.ML`). `choose_name` gives the choice
      and the context; the key of a sequence has the full relative name. The names are those of the
      search from the first name (the body sn1).
    - B (section 6, "What the record of a locale costs where the locale is opened"): the join made when
      the record is read (`Carried`, `add_record_later` and `read_record` in `template_record.ML`;
      `carry_record` in `template_instantiation.ML`). Outside a walk the record is had through
      `Template_Rules.record_of`, `Template_Record.enter_walk` or `Template_Record.lasting` alone, and
      each reads first. On a copy in which every reading and writing of the record's two tables prints
      a line where something is still kept and not joined, the 86 bodies print none.
    - C, D and G 2 to G 4 (section 6, step 3 of the command): what the command's declaration writes
      (`walked_of` in `template_instantiation.ML`, with `is_changed`, `has_changed` and `is_passed`;
      `Seen`, `keep_seen`, `seen`, `handed_over` and
      `run_walk` in `forward_walk.ML`), by the words of that step: what the walk of a fact saw, where
      that walk changed something; of what adds up from walk to walk, what this walk changed; the form
      of the fact whole; no going through the whole table of the arguments reached. `handed_over`
      gives, by the
      fact handed over, how far its walk went and the nodes that it saw and did not drop, of the first
      of the command's walks.
    - E (section 7): nothing changes in the package.
    - F: the two places that the code marked as GAP are statements, the note of `bind_instances`
      (section 7) and the pattern printed by `select_premise` (section 12 item 13).
    - G 1 (4.1 step 10): the widths summed when the walk ends (`counted` and `up` of a node; `add`,
      `child`, `root_item`, `origin_of`, `make_walk` and `walk_levels` in `forward_walk.ML`). `add`
      raises the count of the fact handed over, the node's `counted` and, for a step with a count of its
      own, `outer`; the widths come from `counted` alone, so such a step still counts at every argument
      above it. On 620 random scenarios of 6,920 steps (hand-overs from ML on a theory and in proofs,
      the command on a theory) the package gives after each step the facts, widths, nodes, sets of
      facts, names and bindings that the package of 2026-12-27 10:20 UTC gives.
    - The times on the package are of the order of those of the copy `d9l` in 4.1 steps 9 and 10 and
      in section 6 (`impl_left_opus.md` §7; CPU, single runs at loads of 10 to 19). The chain of step 9
      with the law named: 440–579 ms at 500 levels, 628–976 at 1,000, 1,337–3,103 at 2,000; with the law
      without a name 234–397, 394–696 and 1,538–1,685. A locale with 1,000 commands of one fact, opened
      and left: 23–44 ms; opened and its record read: 134–200 ms. 1,000 commands that each open the
      locale: 100–115 s, against 111 s on the package of 2026-12-27 10:20 UTC.
  - What the reports after the second stage and the two reviews of the code decided (section 12 item
    51), each at its passage with the body that has its case ("From the reports after the second stage
    and from the reviews of the code", below).
  - The header's flag and the two flags (sections 5, 6 and 8; `impl_stage3a_opus.md`). In the feature's
    tree: `Proof_Context.is_header`, `set_header` and `restore_header` over the option `inner_header`
    in `Isar/proof_context.ML`, the call of the two in `context_begin_nested_cmd` of
    `Isar/target_context.ML`, and the export line of the reader in `template_rules_export.ML`. In
    the package: `is_header` in `forward_walk.ML`, the reader asked for once when the file is loaded
    (`NONE` where the Isabelle does not provide it), with `in_header`, by which `option_limit` gives
    `forward_app_limit_at_context` in a header; in `template_rules.ML` `add_indexed_facts`, the
    look-up of the hook's `add`, `setup_flag`, the one function that makes both flags,
    `auto_apply_templates` and `auto_apply_templates_at_context` as `bool Config.T` of the public
    signature, and `take_indexed`, the one function on the hook, which calls concept's
    `indexed_facts` first.
  - The record for Minilang (section 8): `minilang` of the public signature, provided in the last ML
    block of `Template_Rules.thy` where the structure `Dynamic_Dispatcher` exists.
  - Concept's record and the way of fitting (section 8; `impl_stage3b_opus.md`,
    `impl_decide_way_fable.md`). `concept_functions.ML`, loaded first, has the record's type
    `functions` and the one look-up, `Concept_Functions.lookup`; nothing keeps what it gives. In
    `template_application.ML`: `post_process` calls the field `post_processing`; `take_apart` asks
    the way, there alone and once for each part; `with_fitted` and `fitted_parts` put what the rules
    of the way give beside the part, as one dest step more, so that the chain, the estimate, the
    names and the record have no code of their own for it; `parts_of`, which the completion takes
    its parts from; `try_part` in `speak_by_hand` for the messages by hand. In `template_store.ML`
    `dest_results`, the resolution of a fact with dest rules, by which the rules of the way are
    resolved too. In `template_record.ML` `block_of` and `open_block` read the record. The package
    has no table of hooks, no `add_post_processing` and no `put_block_functions`.
  - What the review of the third stage and the reports after it decided (section 12 item 52;
    `impl_review3_opus.md`), each at its passage with the body that has its case ("From the third
    stage and its review", below). In `template_store.ML` `zero_var_indexes`, by which `make_rule`
    names the variables of each term of a list from zero. In `template_declaration.ML`
    `close_names`, used on the pattern's token (`close_pattern` in `declare_rule`; the parser hands
    the token over, `parse_pattern` in `template_rules.ML`) and in `read_list`, and `constrain` in
    `own_instance` for the types of the rule's other variables. In `template_application.ML`
    `instance_key`, with the field `given` of an instance (`template_names.ML`) and `enter_given`
    and `lookup_given` of the record; `enter_index`, which with concept enters an argument again.
    In `template_record.ML` `empty_index`, whose entries are equal with their terms, `enter_entry`
    for `enter_index` and `renew_index`, `is_indexed` by `retrieve_arguments`, and `add_name`. In
    `template_instantiation.ML` the field `seen` of `walked`, the arguments that the walk went
    through (`Forward_Walk.seen`), and `note_own_names`, which enters the name of a block's own
    context where it binds it. In `template_names.ML` the field `own` of a `choice`, the binding
    with its name, and `fact_holds`, which compares by `Thm.equiv_thm`.
  - The two sessions build on the feature's private tree
    (`contrib/template_rules/worktrees/Isabelle2026-template_rules`; `D/impl_build/build26.log`, exit 0
    on 2026-12-28 10:54:07 UTC, of the package as this list has it): `Template_Rules` in 16 s, and
    `Template_Rules-Test`, which runs the 156 bodies that fit that tree, all but af_stock and
    cr_stock, and the three checks, in 13:42 min. The heap
    loads in a console (on the first build: in the theory's context the attributes check, the
    five default dest rules are in the table, `template_instantiation` is a command, the limits are 100
    and 500).
- The tests are bodies of expectations in `tests/`, each run against the package in a console, where a
  loader runs `Template_Rules.thy` command by command (`tests/all.sh`; `load.ML` loads
  `Performant_Isabelle_ML` from its file, by the variable `PERFORMANT_ISABELLE_ML`). The name of a body
  says its tree (`run.sh`, which writes the tree as the first line of the output): `<n>_patched` runs
  on the feature's tree, which has the patch of Pure and the dynamic dispatcher; `<n>_stock` on the
  stock worktree; any other on both, in the console on the stock worktree unless `ISABELLE_TREE` names
  another. A body that this plan names without the suffix is the file `<n>_body.ML`, or
  `<n>_patched_body.ML` for the 32 that run on the feature's tree: af1 to af4, b, b1, bd1, bh1, bk1,
  cr1, cw1, du1, eq2, g3, hd1, iv1, iv10, ix1, ix2, ld3, li1, ml1, ne1, q2, re1, s01, t1, w1 and wf1 to
  wf4; af_stock and cr_stock run on the stock worktree alone. A block of
  a concept and the second package are emulated. Of the 48 bodies of the stand-in the package has 47: 130
  expectations are left out, controls of ways not taken, whose switches the package does not have, the
  whole body smp among them. The current figure (2026-12-29 04:35 UTC, `JOBS=5 tests/all.sh`):
  159 bodies, 6,641 expectations, none differs; the checks 57,594
  steps, no fault. Of the saturated form the package has sa5 (the cut; sat6 of
  the copy `d8`), sa6
  and sa7 (the counts of their own; sat7), sa8 (the entries of another package; nz1 of the copy `p2`), sa9
  (a declaration at theory level; nz3) and kx1. Of the points left by the implementation, rx1 has the
  expectations of C and one more ("after the command"); dd2, dd3 and gn1 read the record of a proof
  context through `Template_Rules.record_of`; with them are rx2, rx3, ge1, nn1, sn1 and lz1, with the
  helper `rx_pre.ML` (the fixtures "From the points
  left by the implementation", below).
  The session of the tests (`impl_test_session_opus.md`) is `Template_Rules-Test`, in `tests/`: its
  theory `Template_Rules_Test.thy` names every body, a `*_body.ML` of the directory that it does not
  name being an error, and runs them at the end, each in a theory of its own and several at once
  (`Test_Body` in `bodies.ML`; a body without its summary counts as failed); of the bodies whose name
  says a tree, those run that fit the Isabelle at hand, told by whether it provides the reader of the
  header's flag. The three checks below
  are in `checks.ML`: (a) is `unbound`, `unbound_in_blocks`, `unbound_in_locales`, `unapplied` and
  `unrecorded`, (b) is `lost`, (c) is `differing`, and `received` is the test attribute. Every body
  asks (a) and (b) at each command that it runs and at each hand-over from ML (`common.ML`), and
  says them in its summary; the bodies ca (the test attribute in each kind of context), co (the
  check (c)) and nc (entries "not checked" of section 13 that stock Isabelle can show) are for them.
  The tests' log of what a walk says (`Walk_Log` in
  `tests/common.ML`) takes the warnings of a walk, those of the bound among them, and not the messages of
  the form by hand: an expectation "nothing said" does not count these, and the bodies rs4 and z5 expect
  them (`impl_decide_2c_fable.md`, "Changes for the tests").
- The cut, the counts of their own and the entries of another package, in the package and tested
  (`impl_cut_opus.md`; all in `forward_walk.ML` where no file is named):
  - The cut of a loop of template rules, at the command and in a completion (section 6, "A loop of
    template rules in a saturated application"; section 5, "What it says"): `loop_at` for a template step
    at every root but one of one layer; each loop kept with the kind of the node whose step was stopped,
    and `say_loops` in `run_walk` choosing by it what is said.
  - The walk that the command's note begins (section 6, "With the command's note"): `is_again`, asked once
    in `make_root`; its chain by `origin_of` in `walk_levels`; no word said and no widths written, in
    `run_walk`.
  - A count of its own for concept's step in every walk of one layer (section 6, "Concept's node at a full
    count"): one `step_root` for that walk and for the saturated one.
  - The walk of a command passing a node of another package that the record has (section 6, "With the
    command's note"): `is_command`, which `keep_seen` tells for every context of the command and of the
    completion in a block of a concept, and `go` in `walk_levels`. The walk has no option for it.
  - What the command's declaration writes (section 6, step 3 of the command): `walked_of`
    (`template_instantiation.ML`); a fact handed over recorded so also where the walk passes it (4.1
    step 10, "The set of facts"): `template_node` in `template_application.ML`.
  - The entries of a fact handed to concept itself (section 5, "How the record has such a fact"): the field
    `entry` of `item`, set in `child`; `seen` of the root, which has with each node the fact that reaches
    it, the fact handed over or the entry; `at_entry`, asked in `template_node` too.
  - A declaration at theory level (section 6, "One layer only", "At theory level"): `at_theory_level`,
    `default_depth`, `make_root` and `run_walk`; `apply_attribute` in `template_rules.ML`.
- Nothing of the order of work below is left for the
  package's own files. Not done, and not the package's own: concept's side of step 8 with the work
  of the zones (below); the other files of the first
  release and the release, on the owner's order (section 12 item 15).
- What stands in for concept in the tests. The block's own level is `Local_Theory.target_of`, and
  the completion closes a block by `Local_Theory.exit_global` (section 6): the block of a concept that
  the tests emulate is a target of its own (`begin_block` in `tests/common.ML`;
  `code_review/ruling.md` C20). Concept's record is that of the structure `Concept` of
  `tests/common.ML`, provided under the name `Concept.template_rules` where the dynamic dispatcher
  exists; its fields read what the bodies put into data of the tests (`add_indexed_facts`,
  `add_post_processing` and `add_fitting`, each with a priority, and `put_block_functions`). The
  way of fitting of the bodies wf1 to wf4 and ix2 gives the entailments that a body registers by
  the attribute `entails` (`wf_pre.ML`). On the stock worktree what a body puts there has no effect,
  which is why the bodies that use it run on the feature's tree.
- Names in the package that this plan does not give, decided by B3 under his leave of 2026-12-27 07:15:53
  (section 12 item 13; `decide_texts_fable.md` C; `impl_stage1_opus.md` §3, and the lists of the later
  reports). They follow Isabelle's own names or this plan's words: file `foo_bar.ML`, structure `Foo_Bar`,
  signature `FOO_BAR`; `registration` after `Locale.registration`; `bang` after
  `Context_Rules.intro_bang`; `cond_warning` after the simplifier's; `set_instance_count` after
  `Raw_Simplifier.set_term_ord`; `chain` and `Step` after `Forward_Loop_Detection`; the readers `…_of`.
  - every file name and every structure name but `Template_Rules`, and with each structure the name of
    its signature (`TEMPLATE_RESOLUTION`, `FORWARD_WALK`, `TEMPLATE_STORE`, `TEMPLATE_NAMES` and the
    others);
  - in the public signature: the type `registration` and its fields (`binding`, `trigger`, `chain` with
    `bang` and `qualifier`, `list`), `rule_binding`, `set_instance_count`, `cond_warning`; the types
    `label`, `chain` and `origin`, with `Chain` and `Step`; `is_choice` and `round_lines` (section 8); for
    tests and tools the five readers `observe_instances`,
    `rules_of`, `dest_rules_of`, `record_of`, `block_records_of`; the value `minilang` (section 8);
  - the value `running` of the tag `template_instance` while the attribute list runs (the constant
    `runningN`);
  - every internal name. Among them, of the dest rules: `DEST_LIMIT`, `print_dest_limit`,
    `has_dest_rule`, `opens_trigger`, `rules_opening`, the options `{late, cause}`
    of `begin_walk`, `forget_fact`, `record_in`, `complete_dest`, `print_thm_name`,
    `print_rule` with `print_rules` and the locals `print_dest_rule` and `printed`, `stated_assumption`.
    Of the loop detection:
    `prop`, `is_result`, `is_choice`, `round_lines`, `one_line`, `curve_width`, `Origin`,
    `loop_warning`, the fields `origin` and `loops`, `loop_rule` with `deepens`, `rule_label`,
    `dest_rule_label`, `dest_rule_key`, `opened_parts`, `handed_over`, `part_chain`, `step_origin`,
    `is_withheld`, `Withheld`, the function `label`, and `kind`, the kind of the node
    whose step runs, which the walk carries. Of one rule at one argument: `answer` with
    `No_Unifier`, `Several_Unifiers`, `Too_Large` and `Unifier`, `probe`, `resolve` with its local
    `rsn`, `leaves_open`, `values_thm`, `key_of_rule`, `rule_name`, `size_bound`, `too_large`,
    `speaks_by_hand`, `speak_by_hand`, `several_unifiers_message`, `apply_rule` with `finish` and
    `apply_part`, `bind_instances`; for the rules that R3 skipped at an argument `skipped` and `Skipped`;
    for the instantiations not made and the warning of the bound `not_made`, `say_not_made` and
    `bound_warning`. Of the walk and its record:
    `node_entry`, `walk_at` with `make_walk`, `join_node`, `run_step`, `carried_record`; of the step of
    another package in a saturated application (`impl_sat_opus.md`) `step_root`, the fields `ordinary` and
    `left_ordinary` of a root and `outer` of a walk, `others` and `is_kept_fact`; of the warning where a walk
    stops `stop_warning` with `is_command`, `say_stop_at`, `say_stop` and `say_stop_ordinary`. Of the
    index of the opened
    arguments and of the generated names (`impl_stage2d_opus.md` §3): the fields `index` and `shortened`
    of the record of the template step, `is_indexed`, `retrieve_arguments`, `enter_index`,
    `renew_index`, `index_terms`, `generated_name`, `name_source`, `name_fact`, `count_shortened`,
    `join_step_record`. Of the test at the registration of a dest rule (`impl_check_q1_opus.md`):
    `take_apart` with its argument `own` and its local `is_own`, `own_parts_of`, `OPENS_OWN`. Of the
    command's declaration and of the names of one walk (`impl_fix_2d_opus.md` §4): the exception
    `Hand_On` and `node_source`; `add_instance`, `shared_choice`, `Fact_Groups` and `fact_group`;
    `keep_seen`, `seen` and `Seen`;
    `Tagged_Thms`; `walk_instances` with `groups`, `pending`, `given` and `results`; the fields of the type
    `walked`, `walk_facts` among them. Of the points left by the implementation (`impl_left_opus.md` §2
    and §8): in `forward_walk.ML` `handed_over` (in the signature), `counted`, `up`, `gone`, `seen_by`
    and `facts_seen`; in `template_names.ML` `Sequences` with `put_sequence` and the fields `sequences`
    and `results`, `pass`, `found`, `given_to` and `has_name`; in `template_record.ML` `Carried` with
    `carried` and `joined`, and `add_record_later` and `read_record` (both in the signature); in
    `template_instantiation.ML` `carry_record`, and in its `walked_of` `is_settled`, `is_top` and
    `new_names`. In the
    tests: `Walk_Log` with `texts`; `is_several_unifiers`; the bodies a1 (its cases O1 to O7), cw1, gn1
    and ix1 with its helper `ix_scen.ML`; the case B3' of the body s19; the bodies dd1, dd2, dd3 and rx1;
    ld4, with `loop_text`, `limit_text`, `limit_text'` and `stop_text` in `ld_pre.ML`; t2; sa1 to sa4 with
    `sa_pre.ML`, and the stand-in `Cpt5` of `common.ML` with its attribute `extract5`; the bodies rx2 and
    rx3 with `rx_pre.ML`, ge1, nn1, sn1 and lz1. Of the cut and the counts of their own
    (`impl_cut_opus.md`): `ends_with_command`, `again`, `is_again`, `entry`, `is_entry`,
    `at_entry` (in the signature), `at_theory_level`, `default_depth`; in the tests
    `known_on_theory` and `number_registered`, and the bodies sa5 to sa9 and kx1. Of the reports after
    the second stage and of the two reviews (`impl_five_opus.md`, `impl_review_opus.md`,
    `impl_points_opus.md`, `impl_values_2_opus.md`, `impl_rereview_3_opus.md`): in `forward_walk.ML`
    `is_command`, `Opened` with `put_opened` and `forget_opened`, `record_walk`, `is_always_said`,
    `at_zero`, `estimate`, `look_again`, `is_free` and `is_shut`; in `template_record.ML` the type
    `named` with the table `Named`, `Part_Rules`, `names_under`, `dest_names`, `enter_top` and
    `block_of`; in `template_names.ML` `fact_name_under`, `fact_name_in`, `command_of`,
    `put_command`, `command_site`, `site_of` and the field `argument` of an instance; in
    `template_store.ML` `list_values`, `list_terms`, `key_values`, `add_values`, `make_rule`,
    `update_rule` and `has_rule`; in `template_resolution.ML` `has_unifier`; in
    `template_declaration.ML` `is_users`, `is_exported`, `export_morphism`, `put_back`,
    `own_instance`, `read_list`, `list_facts` and `check_list` with `check_block` and `refuse_terms`;
    in `template_application.ML` `drop_case`, `save_cases`, `gets_values`, `instantiate_list`,
    `due_rules`, `hand_fact` and `binding_order`; in `template_completion.ML` `complete_in`,
    `complete_all`, `asked_arguments` and `due_roots`; in `template_instantiation.ML` the fields
    `instance_names` and `reached` of `walked`, `is_changed`, `has_changed`, `is_passed`, `map_name`,
    `is_kept`, `is_kept_fact`, `is_named`, `opened_in`, `keep_cases`, `put_tag`,
    `note_thm`, `make_notes`, `note_instances` and `note_own_names`; in `template_rules.ML`
    `parse_qualifier` and `print_rules`. In the tests: `Test_Body` and `Checks` with the functions
    of the three checks; `has_entries` in `sa_pre.ML`; `iv_pre.ML` and `eq_pre.ML`; the bodies ca, co
    and nc, and those of the fixtures "From the reports after the second stage and from the reviews
    of the code", below. Of the third stage and of its review (`impl_stage3a_opus.md` 6,
    `impl_stage3b_opus.md` 8, `impl_review3_opus.md`): the file `concept_functions.ML` with the
    structure `Concept_Functions`, its type `functions` and `lookup`; in `forward_walk.ML`
    `is_header` (in the signature) and `in_header`; in `template_rules.ML` `add_indexed_facts`,
    `setup_flag` and `take_indexed`; in `template_store.ML` `dest_results` (in the signature) and
    `zero_var_indexes`; in `template_application.ML` `parts_of` (in the signature), `take_apart`,
    `with_fitted`, `fitted_parts`, `instance_key` and `try_part`; in `template_declaration.ML`
    `close_names`, `close_pattern` and `constrain`; in `template_record.ML` `add_name`,
    `empty_index` and `enter_entry`; in `template_names.ML` the field `given` of an instance; in
    `template_instantiation.ML` the field `seen` of `walked`. In the tests: the suffixes `_patched`
    and `_stock` of a body's name and the variable `PERFORMANT_ISABELLE_ML`; the structure `Concept`
    of `common.ML` with `add_indexed_facts`, `add_post_processing`, `add_fitting` and
    `put_block_functions`; `wf_pre.ML` with the attribute `entails`; `form_of` in `checks.ML`; and
    the bodies of the fixtures "From the third stage and its review", below. In the feature's patch
    of Pure, beside the three names of section 8: the option `inner_header`.
  The entries of the walk of section 6 are in the package under the names given there.

Owed beside the implementation: the list for concept B2 of what of its plan is merged or void.

The order of work:
1. The walk, with its record and the record's merge, and `forward_loop_detection.ML` (section 6; 4.1 step 10).
2. The store of rules and the table of dest rules, with their attributes and `add_rule`, `del_rule` (section
   3; section 8).
3. One application, the template step: taking apart, the probe and `RS`, the refusals, the hooks, the list,
   the names (section 4; section 7).
4. The attribute `apply_templates` and the default form of the command (sections 5 and 6).
5. The completion, at a declaration and at the beginning of a theory (section 5), also of what the command
   handed over in a block of a concept or in an instance context (section 6).
6. The saturated form (section 6).
7. The two flags. They need the patch of Pure, with the header's flag in `Isar/proof_context.ML` and the
   change of `Isar/target_context.ML`, which are written in the feature's tree (section 8).
8. Concept: its step, the record that it provides the dynamic dispatcher's way (its function on indexed
   facts, its post-processing hook, its way of fitting, the two functions for its blocks), `hand_on`
   (sections 5, 6 and 8). The package's side is in it: it asks for the record, and it has no table of
   hooks and no `Template_Rules.add_post_processing` (4.1 step 6).

Concept's zones can start against the signature of the walk once step 1 compiles, and provide their way of
fitting after step 3; both are in the package now, and what each field of concept's record is called
with, when, and what it must hold to is in section 8. What is needed of each zone, from sections 5, 6,
8 and 13:
- Zone B: an output of the traversal in a proof for the entries it put, each handed on once with its chain
  through `hand_on`, and the entries that `write_theory` puts; its step in the walk, which takes the limit
  and the count from the walk when it begins, at each node, says `left` for work refused now or before,
  asks `loop_at`, takes its chain from the walk, at the command's note too, keeps a rule that it withheld
  at an entry withheld there, gives at the note what it gave in the walk, and adds nothing
  at a repeated call that makes nothing (section 6, "Needed of zone B's step"); the curve on its count in
  the same change; the function that gives
  the rules of its way of fitting, as the field `fitting` of concept's record; `take_indexed` as the field
  `indexed_facts` of that record, and not added to the hook; concept's post-processing hook as the field
  `post_processing` of that record, registered nowhere (4.1 steps 6 and 8); the two functions of its step
  given the fact and the same at every node (section 6); the theorem given to `hand_on` as concept received it, with its
  name hint and its tags, also where a declaration of a note hands it to concept (section 6, step 4 of the
  command; `review_2/ruling.md` S2). Of the loop detection (section 8; `impl_decide_2b_fable.md` C): the
  package exports `is_choice` and `round_lines`, the lines of a round's block, with the walk's loop
  entries, also for
  concept's traversals outside a walk; concept's own copies (`concept_reasoner.ML` 5195–5208, and the
  block in 4878–4927) can go when zone B takes the walk, which is zone B's to decide. Its step speaks
  through `cond_warning`, since the walk runs in a context that is not visible; for concept B2 to confirm that the
  step needs no visible context (section 6).
- Zones A and C: the hand-over of a block's axiom at each opening and after a lemma is stored; the tag of
  `consumes` on a rule of a block before the declarations of its list; the command in a block of a concept
  and in an instance context, with the fields `block_of` and `open_block` of concept's record (the kind
  and the name of the block of a context; that block opened on a theory by `Named_Target.init_other`, with
  `instance_block` reachable for it), and the record assembled in the last ML block of `Concept.thy`
  (sections 6 and 8); the opening under `auto_apply_templates_at_context`, with the header's flag set at
  every opening where that flag is on, by the setter and the restorer of Pure's signature (section 5).
- Zone E: the registration of the withheld copies through `add_rule`, with the key of section 8; where
  its set changes, `del_rule` for the rule of each list it had registered, each with the record it
  registered, and then `add_rule`, and no deletion at a first registration (section 9;
  `review_2/ruling.md` S17; its 9.6 and 9.13).
- Minilang: the template half of `hand_over` inside `together`, through the record `Template_Rules.minilang`.

Tests: one session in the package's repository, with three separate checks (in the package: the session
`Template_Rules-Test`, above).
- (a) In every state: each instance in the record is bound under its recorded name with that proposition,
  up to the names of schematic variables: section 7, "Binding an instance"; `check_faults_opus.md` B
  (in a block with its exported form too, where section 7, "The record of the block has both names", or
  section 6, "a block of a concept", point 3, has the name so), and its list was applied; a test attribute
  in the list collects what it receives. This finds a lost declaration, a wrong binding and a missing
  entry of the record. An instance made in a context that Isabelle drops, as at the partial evaluation of
  attributes, is asked for nowhere.
- (b) Across a later declaration, merge or hand-over: a name that read an instance before still reads it,
  but for the cases that section 7 states and for a name that only a hand-over in the header of a block
  had given, which the command gives anew (section 6, "What the lasting record gives";
  `check_faults_opus.md` C).
- (c) The same set of instances, only between the orders for which this plan says so: the rule before or
  after the command at theory level; for the saturated form also the import orders and every value of
  `forward_app_limit`. Lists with `simplified` and applications cut at a limit are left out; so are, at
  a saturated fact, what lies at and below a step of concept, which depends on that option, and a round
  that is cut where two ways lead to one of its arguments (section 6). An order
  dependence that this plan accepts is written as the expected result, not as a failure.

Fixtures, each with the result that this plan gives it (N3, N4, D, M and F are those of
`D/review_1/implementability`, runs a1 and a2):
- N3: TA has `to_add` with `!`, the law and the command at `zh`; TB declares `to_mult` with `!`. In TB
  `zh.hom_closed` stays the additive law and `zh.hom_closed'` is the multiplicative one (section 7).
- N4: the same theory TA, then `note zh [apply_templates]` in a proof: `zh.hom_closed` stays.
- D: `template_instantiation zh` and `gh` in both orders: `gh.hom_closed` exists in both (section 6).
- M: an argument opened automatically in a common ancestor and by hand in one of two parents; a rule
  declared after the merge gives its instance in both import orders (4.1 step 10).
- F: an argument reached from `u1` in one parent and from `u2` in the other; a law declared after the merge
  is named after the fact of the first import (4.1 step 10).
- The batch big, small in both orders (section 6); two blocks with an assumption `h` and the command at `h`
  in each (section 7); the diamond of locales, where a theory-level `interpretation` of the join is
  Isabelle's "Duplicate fact declaration" and `interpret` in a proof passes, and the fact `fa` of two
  theories, whose instances bound in a third theory are named in the order of binding (section 7); a rule
  declared again with another list, with `del` and a merge (section 8).
- From the joined stand-in (`standin_findings_fable.md`): `template_instantiation g0` then `b0` and `b0` then
  `g0`, with the same instances in every order of the declarations and the commands (section 6); a nested
  `template` with `template_instantiation hf hg` and `hg hf` on a theory (3.2); two lists on one theorem,
  and a list added in a later theory, with one name for one theorem (section 7); the command in a block of
  a concept first and a rule declared later, in a later theory and at a merge (section 6).
- From the second joined stand-in (`standin_2_findings_fable.md`): two rules with `!` that hand one
  argument on from one node (TW), and a chain rule with `!` declared under two lists (TL), with the same
  instances in every order of the declarations (section 6); two blocks with the same assumption and the
  command at it in each, `h.r1` that block's instance in each and one `h.r1` after `end` (section 7); a
  list that changes the theorem, with `fa.lt` and `fa.lt'` (L4), and in a locale with an interpretation
  (Bs) (section 7); the three ways in a block of a concept that is open while a rule is declared (section
  6); the command in a locale after the theory has an interpretation with the command at the interpreted
  fact, Isabelle's "Duplicate fact declaration", and the ways round as section 7 has them.
- From the re-review (`D/review_2/ruling.md`; the cases are in `concerns.md`, in `defenses.md` and in the
  directories `D/review_2/defense_…` named at each passage), each with the result that the corrected text
  gives it:
  - S1 (section 6, step 3 of the command): a header with and without the hand-over of its assumption
    `h`, the command at `h` in the block, `end`: the theory has the same facts both ways. The reviewer's
    case (a): `context notes k [apply_templates] = k begin`, the command at `k`, `end`: `k.ra` and `k.rb`
    are there, and the command again makes nothing. Its case (b): `template_instantiation (in L) k2`, a
    block-only `interpretation i: L e`, the command at `k2` in the block (nothing made), `end`, the
    command at `k2` (its instances, under `k2.ra`, `k2.rb`). Its case (b'), the same with a rule declared
    after the locale's command (`standin_3_findings_fable.md` A): the block's command makes `k2.rd`;
    after `end` the theory has `k2.rd` alone, and the command gives `k2.ra`, `k2.rb`.
  - S3 (4.1 step 9): X3, `locale two = fixes n m assumes h: "P n ∧ P m"`, the command in the locale,
    `interpretation i: two e e2`, the command at `i.h`: `i.h.r1` reads `Q e, Q e2` and there is no
    `i.h.r1'`. X3b, two blocks with the same assumption `h: "P n ∧ P m"`: one `h.r1` after `end`. The
    command written again in an open block at `kk: P c ∧ P d`, after a rule declared in the block: one
    `kk.rx`.
  - S4 (4.1 step 10): the defender's C1 (`gh` by the default form, `rh` saturated, a rule declared late:
    the 7 propositions of the rules declared first), C2 (the merge in both import orders: 5; with a
    further law declared late 6 in both) and C3 (`rh` with `(saturated 2)`, `kh` saturated, a law
    declared late: each completed under its own limit).
  - S5 (section 6, the interface): `template_instantiation (saturated 2000) h1`, `(saturated) h2`, `h3`
    and one late chain rule that fits all three: one walk, the theorems and names of the rules declared
    first. Two saturated limits, 20 and 40, that both cut in one completion, each at its own fact.
  - S7 (section 6, `hand_over_chain`): `template_instantiation fg fm` and `fm fg` with
    `g2m [template_chain!]`: `fm.closed` reads the law in both.
  - S9 (section 7): a law and the command in a locale, then a walk in a proof of a child locale and below
    a `sublocale`: `hm.lw` keeps `W n` and `hm.lw'` is `W (mu n)`. One law at two interpretations.
  - S10 (section 7): Q' and SQ with different variable names in parent and child; the cases I, F and UB
    of `D/review_2/defense_names-2`; a block-only `interpretation` with the command at its fact, `i.h.r1`
    there after `end`.
  - S11 (section 7): two commands in one block, `foo[OF h]` and `foo[OF h2]`: `foo.r1` and `foo.r1'`.
    `foo[OF pe]` in TA and `foo[OF pe2]` in TB: the same. The alias `g`: after `lemmas g = foo` and the
    command at `foo[…]`, `g[OF k2]` gives `g.ra`.
  - S12 (section 7): the defender's E1 (the error after a rule declared later), E4 (the command in the
    next theory passes) and E6 (the documentation sentence followed through two rules declared later:
    every command passes).
  - S13 (section 7): `pe.r1` handed over on a theory, in a proof and in a locale (`pe.r1.qv`,
    `hf.r1.qv`, `h.r1.qv`); `j.h` below `s?:` (`j.h.r1`).
  - S14 (section 8), added to the fixture "a rule declared again with another list": the defender's A
    (`del` in the block), B (`[template del, template [simp]]` in the block), E (two assumptions, `del`
    in a nested block) and F (`note l [template del]` in a proof in the block).
  - S15 (section 8): a closed rule with `[template [OF eq]]` in a locale interpreted twice, each
    interpretation with its own law under its own name; two sibling theories with a fact `defs` each, in
    both import orders; equal text with equal facts stays one rule.
  - S16 (section 8), added to the tests of the key: `[template_chain del]` leaves no rule of the theorem,
    declared with `!` or without, and none on a theorem declared with both attributes;
    `[template_chain "del"]` registers the qualifier; `[template_chain! del]` is the syntax error.
  - S18 (section 6), beside TL: one theorem declared a chain rule with `!` under the lists `[]` and
    `[THEN s]`, and the same theorem with the separately proved lemma: 15 instances and the same five
    laws, one result in all 24 orders.
  - S19 (3.1): the defender's B1 to B7 (a block with an assumption, `declare` of an existing theorem in
    it, a block that only fixes, a locale, an unnamed context with an assumption inside a locale, the
    assumption itself as the premise meant, the header's `notes`). Of them the case B3 takes the
    defender's rule, `mem x G ⟹ mem x (prd G G) ∧ grp G` in a block that fixes `G`, at the default
    limit: it opens its own result as exported and is the approved error of 3.3 with the exported
    proposition; nothing enters the block's table, no warning is given, and the theory's table is empty.
    The case B3' is the same with a rule that ends (`mem x G ⟹ Q x ∧ grp G`): it is accepted, the
    warning names `mlaw`, and the theory's table has `mem ?x ?G ⟹ Q ?x ∧ grp ?G`; it is the case of the
    warning computed on the exported form (3.1). The body g2, E8, has the defender's rule too (3.3;
    `impl_check_q1_opus.md`).
- From the third joined stand-in (`standin_3_findings_fable.md`; the bodies are those of
  `D/joined_standin_3/decide`), each with the result that this plan gives it:
  - A (sections 6 and 7), in the bodies `s01` and `e1`: the case (b') of S1 above. b'', in a proof with
    `interpret j: L e` a rule declared later gives `k2.rd` beside `j.k2.ra`. b3, below
    `sublocale M < s: L n` a fact of the locale is `s.h`, and a rule declared later gives `s.h.rd`. b4,
    the second theorem of a locale's fact: `s.g_2.rd`.
  - B 2 and B 3 (section 6, step 3 of the command), the body `b3`. S, the case (b) and then a rule
    declared on the theory: the theory does not have `k2` as a fact handed over, the rule makes nothing
    at it, and the command then makes the 3 instances. S', the case (b'): the theory has `k2` as a fact
    handed over, with the width 3 that the walk left, and a further rule declared later makes its first
    layer whole, 3 instances. W, `context notes k [apply_templates] = k begin`, the command at `k`,
    `end`: the width of `k` on the theory is 2, and 2 after the command again.
  - B 6 (section 6, the saturated form), the body `b6`. N: TA has the laws and
    `template_instantiation (saturated) zh`; TB has the laws, a rule whose list has the second package's
    attribute, and `template_instantiation zh`; their merge has `LG a, grp a`, what one theory has, in
    both import orders, the law made at the merge.
  - B 8 (section 8), added to the body `p5`: `add_rule` with the empty binding at a registered key
    leaves the name (`k8.nn` reads `D c2`); after `del_rule` and `add_rule` with the empty binding
    `k9.nn` is "Undefined fact".
  - C 1 (section 6, "After such a warning"), the body `c1`: `template_instantiation (saturated 2) rh`; a
    late rule `l2` gives the warning, a second late rule `l3` gives it again, the other parent's `l4`
    gives it, the merge gives it, a second merging theory gives it, and a theory further down says
    nothing. `(saturated 2)` again is the error; `(saturated 100)` makes 3 and says nothing. After the
    cut, `note rh [apply_templates (limit 1)]` in a proof says no stop.
  - C 2 (3.1), the body `c2`. E1, `lemmas` and `declare` with a list that names the block's assumption:
    the error, and no rule in the block or on the theory. E2, the same rule by `notes` in the header: it
    is accepted, `k0.sc` reads `f0 x = f0 y`, and after `end` the theory has no rule. E2', a nested
    header in the body: `lemma "f0 x = f0 y" using k0 [apply_templates] by simp` passes. E3, in a block
    that only fixes `c`, a list that names its lemma `foo: "c = c"`: the error, and no rule on the
    theory. E4, `[OF refl]` in a block with an assumption: accepted, and the rule works on the theory.
    E5, in a locale: after `interpretation i: LL 0 0`, `k1.app` reads `f1 0 = f1 0`. E6, an unnamed block
    with an assumption inside a locale: accepted. In the body `p2`, `lemmas … [OF pos]` in a block with
    `pos` its assumption: the error, and no rule in the block.
- From the implementation's stage of the dest rules (`impl_decide_2a_fable.md`; the bodies are those of
  the package's `tests/`), each with the result that this plan gives it:
  - A 1 (3.3; `impl_check_q1_opus.md`), the test at registration that ends at the rule's own result. In
    the body g2: E2 and E2', `sym` is the approved error at the default limit and at the limit 1; E8,
    the defender's rule of S19 above, `mem x G ⟹ mem x (prd G G) ∧ grp G` in `context fixes G`, is the
    approved error with its exported proposition at the default limit, and is accepted in a locale. In
    the body a1, the cases O1 to O7 with the results that 3.3 gives them: the rules refused and the
    rules registered, each at the default limit and at the limit 1; the exported form, a locale and the
    header's `notes` (O2); a bundle (O3); the `R3` rule at an application (O5); a loop among rules
    already in the table, which is the limit's error in the plural and in the singular (O6); a rule
    that opens its own result four dest steps deep, the approved error at the limit 100 and the limit's
    at the limit 1 (O7).
  - A 2 (3.3, section 5), in the body g3: 10, a dest rule declared late that goes round on one of two
    recorded facts (the warning at once, the other fact completed, a later rule silent at the dropped
    fact, `del` reaches it); 10a, a fact dropped at its first hand-over (`del` and a later rule make
    nothing, the command written again makes its instances); 10b, the same below a saturated fact.
  - A 3 and A 4 (3.1, section 8), in the body a34: the names of rules in the two warnings (`"i.law"`,
    `"lt.law0"`, `"pair(1)"`, `"pair(2)"`); one key declared from two theorems; a rule from ML with a
    binding and one without. In g3, 9''': the warning of a cut completion at `interpretation i:` names
    `"i.dl"`.
  - The points of its B and D 3, in the body b: B1 and B1', what a dropped node handed on in earlier
    walks is taken up (section 6); B3, whether a block has something due is asked of the theory (section
    6); D1 and D1', `template_argument_dest` in the list of a rule, on a theory and in a proof (3.3).
  - The texts of a declaration in all their forms, the approved hook warning and `cond_warning`: the
    body t1, which compares whole errors with their lines. The other texts of section 12 item 13, each in
    its forms, the body t2: the warning for template rules that a dest rule disables (one rule, one
    without a name, several, five and nine); the guard's warning at the limits 100 and 1; the cut
    warning for a dest rule without a name; the warning for an error of the list at an instance, in a
    proof and at the command; the warning where a walk stops, in a proof, in the header of a block, on a
    theory and at the command in both forms; the descriptions.
- From the implementation's stage of the loop detection (`impl_decide_2b_fable.md`): the sequence of
  names over later walks (section 7) with one law and a chain rule that fits its own instance and ends by
  itself (`dn: D (Suc x) ⟹ D x`, the law `lawd: D x ⟹ x < Suc x`, the fact
  `h: D (Suc (Suc (Suc (Suc 0))))`): the command, a proof at the limit 3, the limit raised to 5:
  `h.lawd'` and `h.dn'`, then `h.lawd'1` and `h.dn'1` (the case R of the body n2). A rule that makes its
  fact larger is no fixture for it. The loop detection where it is asked and where not: the bodies ld2,
  ld3, dz1, dz2. The text of its warning in all its forms (section 12 item 13; `impl_loop_text_opus.md`),
  the body ld4, each message compared whole with its lines: one round; two, three, four, five and seven
  rounds; a rule without a name; propositions of 100, 101, 104 and 105 symbols, and a fact wider than a
  line; a round that changes types only; a round of three steps; a fact handed to another package's
  step; `round_lines` and `is_choice` called outside a walk.
- From the implementation's stage of the probe (`impl_stage2c_opus.md`, `impl_decide_2c_fable.md`,
  `impl_decide_2c_d_fable.md`; the bodies are those of the package's `tests/`), each with the result
  that this plan gives it:
  - One rule at one argument (sections 4 and 6), the bodies rs1 to rs4: the step of 4.3 on the 43 rows
    of run t4, with a trigger premise in second and in last place; R3 on the rows of `r3_fable.md` that
    R1 lets through, skipped automatically and made by hand; the probe on the 28 size rows of run n3,
    the results at the bound (100,000 symbols without a β-step is made; 100,000 with one β-step, and
    100,001, are not), and every text of the warning of the bound in four ways of handing over; the
    error of the form by hand in its three forms, both "No template rule applies" texts, several
    unifiers, the messages at a fact opened before, and the places where nothing is said.
  - A 1 (4.1 step 3), the body z1: `unify_search_bound` 0 on the theory and 60 in the proof,
    `Q (?f c0) ⟹ QQ (?f d0)` at `Q (gg d0)`: `QQ (gg d0)` is made and nothing is said; at the bound 1
    everywhere, `Q (?f (?g c0)) ⟹ W2 ?f` at `Q (gg c0)`: nothing is said.
  - C (4.1 step 1), the body z5: the command before the rule (the warning; the rule's declaration then
    makes the instance and says nothing); in a locale (the warning; the rule declared later makes
    nothing; the command again makes the instance); the header of a block, the `assumes` of a goal and
    a proof (the warning); the automatic form (nothing said).
  - A 5 (4.3), the bodies z6 and rs1 (M3): a variable as an assumption of the trigger premise, with the
    results of 4.3; the bodies rs1 and rs2 (A4): `c0 ∈ S0` gives `magma S0 (λx y. c0)` in both forms.
  - The further point of C (4.1 step 1), the body z7: `lemmas g = gu gp` with a rule at `P` only, by
    the command, by `template_instantiation gu gp`, by `g(2)` and by the attribute in both forms; the
    conjunction as one theorem; no rule at either theorem (two warnings); two theorems with a premise
    (the error names the first, and nothing of the command is left).
- From the implementation's stage of the index of the opened arguments and of the generated names
  (`impl_stage2d_opus.md`, `impl_decide_2d_fable.md`, `impl_fix_2d_opus.md`; the bodies are those of the
  package's `tests/`), each with the result that this plan gives it:
  - The warnings of a completion that is cut (section 6), the body cw1: the approved texts word for word
    with their lines, for a rule with a name, a chain rule, `two(2)`, `i.law` at an interpretation, a
    binding from ML, a rule without a name, a merge in both import orders, a parent without a dest rule,
    a fact of a block, and two facts each at its own limit.
  - Generated names (section 7), the body gn1: the example names of section 7; the bound at 24 and at
    25 characters; the number from the second proposition; a name that comes later (P3); chains and
    parts; blocks of a proof; a theory; the command (H4); merges (H5); an argument that a chain rule
    handed on and that a later walk from another fact first opens (H6).
  - The index (4.1 step 10; section 5), the body ix1 with its helper `ix_scen.ML`: single cases, and
    1,430 random operations, 134 of them declarations at which something is due, each run with the
    index and with one in which every rule finds every argument, with the same instances, names,
    messages and counts.
  - B (section 5), the body dd1: with `f: P a`, the dest rule `P x ⟹ Q x b ∧ Z x`, the rule
    `rr: Q x x ⟹ W x` and the dest rule `d3: Z x ⟹ Q x x`, `d3` declared at the limit 1 gives the
    guard's warning; after the limit is raised the command written again makes `f.rr`, and a rule
    declared then makes its instance by itself; three changes of the table give three warnings.
  - A 3, A 4 and C (4.1 step 10; section 6), the bodies dd2 and dd3: the count of a shortened name at a
    merge (`E_2` twice and `E_3` for a new proposition) and in the command (the same assumption without
    a name in a second block; a locale, its interpretation on a theory and a proof that interprets it);
    the law at an argument that a chain rule handed on, `k.leD` and `kk.qa.leD`, by the saturated form
    alone, after the default form, and from ML.
- From the points left by the implementation (`impl_decide_left_fable.md`, `impl_left_opus.md`,
  `impl_decide_left_2_fable.md`; the bodies are those of the package's `tests/`), each with the result
  that this plan gives it:
  - C, D, G 2 and G 3 (section 6, step 3 of the command), the bodies rx1 and rx2. With `f: A a`,
    `ca: A ?x ⟹ B ?x`, `cb: B ?x ⟹ C ?x`, `(saturated 9) f` in a locale, a block-only `interpretation`,
    a rule `A ?x ⟹ R1 ?x` and the command at `f` in the block: after `end` the theory has `A a` alone as
    reached from `f`, by hand; a rule declared later that fits `B a` makes nothing; the command at `f`
    on the theory makes `f.ca` (rx1; rx2 S1). The form of the fact on the theory: saturated with 9 after
    `(saturated 9)` again in the block with a new rule, and with 10 after `(saturated 10)`, in both
    with `A a` and `B a` as the walk saw them, so that a rule declared later that fits `B a` makes 3;
    with `(saturated 10)` and no new rule the same with nothing met; with `(saturated 9)` and no new
    rule, nothing of `f`: a later rule makes nothing and the command makes 3; on a theory alone, the
    default form and then `(saturated 5)` leave it saturated with 5 (rx2 S2, S3, S7 to S9). A rule of
    the block that fits `C a`: the theory has the fact as handed over, `A a` and `B a` without a rule
    met and `C a` with the rule, and the instance is named under the fact (rx2 S4, S10).
  - E (section 7), the body ge1: a fact without a name handed over from ML in a locale; in a proof that
    interprets the locale a rule declared later gives `mono_ff.leE` beside `j.mono_ff.leD`, and
    `j.mono_ff.leE` is "Undefined fact"; the same below `sublocale M < s: L d`.
  - F 1 (section 7), the body nn1: in a proof with a rule without a name whose list has `[simp]` and a
    rule `leE`, `have hf [apply_templates]: "mono ff"` gives `hf.leE`, no name and no literal fact for
    the other instance, and `have "ff 0 ≤ ff (Suc 0)" by simp` passes.
  - A (4.1 step 9), the body sn1: a sequence of names continued from the record of an earlier walk,
    with a theorem that has a name already at a late place, on a theory, in a proof and in a locale:
    the names of the search from the first name.
  - C and D (section 6, step 3 of the command), the body rx3. X1 to X3, two facts whose reaches cross:
    both are in the argument's set of facts, and a rule declared later at `B a` completes both (4
    made); in X3, by the default form, the walk of `f` changes nothing and `f` is not written. K1 to
    K5, a stop said in a block: said once; where the locale said it and nothing is new nothing is
    written, and the theory's own first stop is said later; a stop that the locale's command said is
    not the theory's; a stop given up at a raised limit is written. N1 to N6, a node of another
    package below the fact: in a block the node and its hand-ons are the theory's; in a named locale
    nothing is on the theory; a node that the record had is not written, and what the walk saw behind
    it is in the sets of facts; in N4 and N5 a rule declared later that fits the entry `grp a` makes
    2; in N6, with nothing new in the block, the command on the theory makes `h.tg` and `h.tg.mgp`.
    L1: `(saturated 2) f`, where 2 is what `f` needs, makes 2 on the theory after the block. O1 to O3:
    a rule declared before the block gives its instance by the command in the block; declared after
    it, it gives none, and the command on the theory makes it (section 6, "What it writes";
    `impl_decide_left_2_fable.md` 1). X4: `fb` handed over in the block alone, at an
    argument below the locale's fact, is on the theory as handed over, and a rule declared later makes
    `f.cb` and `f.r2`. X5: a fact that only an earlier command handed over is not written as handed
    over. In both, after `end` the names of the facts are `A a as f, B a as fb`
    (`impl_decide_left_2_fable.md` 2).
  - B (section 6, "What the record of a locale costs where the locale is opened"), the body lz1. P and
    S, `interpret` in a proof and a locale below a `sublocale`: nothing is made twice, the names are the
    interpretation's, and a rule declared later gives its instance under the fact. R, the record read
    in two contexts made from one opening: one join, shared by both; each context then goes on by
    itself. F, forked proofs: 24 hand-overs in parallel agree, and two `by` proofs that run as forked
    tasks end and agree.
  - `impl_decide_left_2_fable.md` 2, the body kx1. K1: after `(saturated 9) f` in a
    locale, a block-only `interpretation` and `(saturated 10) f` in the block, a second chain rule in the
    next theory gives `f.cb'`, and `f.cb` stays. K2: the same for `f` after the command at `fb`, where
    `f` is not handed over on the theory. K3: on a theory, after `template_instantiation (saturated 2) f`
    and `template_instantiation fb`, a rule declared later that fits `B a` gives `f.r2`. K4: the same
    with `fb` handed over from ML: 1 made, nothing said.
- From the saturated form (`impl_decide_sat_fable.md`, `impl_sat_opus.md`, `impl_decide_sat2_fable.md`,
  `impl_decide_sat3_fable.md`, `impl_decide_sat4_fable.md`), each with the result that this plan gives
  it:
  - Concept's step with its own count and limit (section 6, "Concept's step inside a saturated
    application"), the bodies sa1 to sa4 of the package's `tests/`, with the stand-in `Cpt5`. S1 to S6:
    the count and the limit of the step where the second package's rules end, do not end and go round;
    the command written again; a law declared later; a proof afterwards; the option raised;
    `(saturated 35)`, `(saturated 60)` and `(saturated 100)`; a completion that N cuts inside the step;
    a round through both packages. U1 to U3: a fact with a width before the command. N1 to N5: the
    note's walk from the count 0. V and W: the width that the declaration writes, on a theory and in a
    named locale.
  - The cut of a loop of template rules (section 6, "A loop of template rules in a saturated
    application"), the body sat6 of `D/impl_decide_sat/work/d8/tests`, in the package sa5: the record
    after a cut; the
    command again at the same, a larger and a smaller N; another fact that reaches the round, in both
    orders and in one command; the default form and the saturated one in both orders, with `!` and
    without; a law, and the rule that goes round, declared after the command; a round of two rules in
    all 6 orders; a merge of two halves of a round in both import orders; an `interpretation` that
    declares the rule; two rules that give one argument, and a longer way opened first, with the
    results that section 6 has as known; a proof afterwards; the approved texts where N is used up.
    With it, of that copy: sat1 S6 and S7 (a round through both packages, cut after one round whichever
    rule the detection chooses; the command written again three times makes nothing) and sat4 N6 (the
    case of the default form, section 6, "Concept's node at a full count": 26 made, nothing said).
  - The count of its own in a walk of one layer, and the walk of the command written again (section 6,
    "Concept's node at a full count" and "With the command's note"), the body sat7 of
    `D/impl_decide_sat/work/d8/tests`, with the stand-in `Cpt8`; `h0: H a`, 25 laws at `H`, the limit 20,
    `tg: H x ⟹ gr x` declared `[template [extract8]]`. A, the second package's rule `gr x ⟹ grp x`: its
    table has `gr a, grp a` and nothing is said, with `tg` declared before the command, after it, and
    where a merge brings the two together; `h0` handed over in a proof begins the step at 26 of 20 and
    says the stop. B, rules of that package that do not end: the table has 20 entries and the stop at
    20 is said, at the command and at the declaration, not at the merge; the command written again
    makes nothing, also with the option at 100; `declare h0.tg [extract8]` then goes on from 20 to 100;
    a law of `H` declared later makes 1 and says nothing. C, rules that go round: one round, and the
    loop said. D, `gk: gr a` declared `[extract8]`, 22 laws at the entry `grp a` and `tq: grp x ⟹ q x`
    with that package's attribute: the step at `q a` begins at 0 of 20, and that package's rule at `q`
    is applied. E, the saturated form: after the stop the width of the instance is 40 (41 on the
    package that counted an argument with two nodes on one way twice, 4.1 step 10); with the option
    at 100 the command written again makes nothing, and `declare h0.tg [extract8]` goes on from that
    width. In the package the cases A to D are the body sa6, with the default form in a named locale
    and in a block beside them, and E is S2 of sa1; the stand-in there is `Cpt5` with `extract5`.
  - The entries of a fact handed to concept itself (section 5, "How the record has such a fact"), the
    body nz1 of `D/impl_decide_sat/work/p2/tests`, in the package sa8, with the stand-in `Cpt5`;
    `gk: gr a`, the second
    package's rule `gr x ⟹ grp x`. A law at `grp` gives its instance at `grp a` where it is declared
    before `declare gk [extract5]` (X1), after it (X2), with a law at `gr` declared first (X2'), and at
    a merge of the fact and the law (X5); a law at `gr` declared after the fact gives its instance (X3);
    with `gc [template_chain!]: grp x ⟹ q x`, a law at `q` declared after the fact gives its instance
    (X4). X6: an entry of an instance in the default form of the command is not opened, and a law
    declared later makes nothing at it.
  - A declaration at theory level (section 6, "One layer only", "At theory level"), the body nz3 there,
    in the package sa9;
    `up [template_chain]: grp x ⟹ grp (ff x)` and a law at `grp`. Y1, `declare gk [extract5]` at theory
    level: 11 made, nothing said, and the theory has `LP 0 a` and `grp (ff a)`. Y6, 22 laws at
    the entry and `tq [template [extract5]]`: the stop said once. Y2 to Y5, in `context begin … end`, in
    a header, in a proof and in a named locale: 1 said. Y7, `declare gk [apply_templates]` at theory
    level: the error. The body nz2 shows the contexts to which Isabelle applies such a declaration.
- From the reports after the second stage and from the reviews of the code (section 12 item 51; the
  bodies are those of the package's `tests/`), each with the result that this plan gives it at the
  passage named:
  - `impl_decide_sat5_fable.md`: on1, two instances with one fact whose lists hand it to one node,
    of one command and of two (section 6, "With the command's note"); re1, an entry that a walk
    under the limit refuses at the limit is not recorded as handed over (section 5, "How the record
    has such a fact"); bk1, a completion in a block of a concept at a node that the block's record
    has (section 6, "With the command's note"); ne1, the name of an instance at an entry below an
    instance of the same walk, on a theory, in a named locale and in a block of a concept (section
    7, "The prefix of the command's naming"); cb1, a fact handed to the second package in
    `context … begin` (section 6, "At theory level").
  - `equal_propositions_fable.md`: eq2, with `eq_pre.ML`: two rules that give one proposition under
    one fact, in every order of the declarations, of the command and of the imports (section 6, "The
    same rule"); the qualifier of `hand_on` (N, Q; section 5); the limit at the nested facts (E).
  - The review of the code (`code_review/ruling.md`): wd1 (C1, 4.1 step 10: the width of an
    argument with two nodes on one way); bh1 (C2: the form by hand of a fact); st1 (C3, section 6: a
    stop is recorded where it is said); tg2 (C4) and tg1 (C5): the case names and the tags of an
    instance, in a proof and by the command in every kind of context; tg3 (C17, 3.1); ho1 (C6,
    section 6, step 3 of the command: what a rule handed on goes with the record); nm1 and n4 (C7,
    C15, section 7: the names under a fact whose proposition a morphism changes; two parents with a
    fact under two names); bu1 (C8: the command in the body of a bundle); nu1 (C9: a rule that has a
    unifier only after an `instantiation`); ff1 (C10, 4.3); od1 (C12, section 4: the order of
    declaration at an argument of several parts); dz3 (C13, section 6: what is at distance 0 from a
    node left at the limit); jn1 (C14, 4.1 step 10: the join at a merge); dp1 (C16, section 5: a rule
    at the parts that a later change of the table of dest rules gives); li1 (C18, 3.2: the instance
    on which a list is read); du1 (C19: what a block of a concept or a merge has due through the
    record of another part; a saturated fact completed where the argument that is lacking lies
    behind one that it has reached); bd1 (C20, 3.1: a declaration in a block of a concept); nq1
    (C22, 3.2: the qualifier and the name argument); nh1 (C25, 4.1 step 9: the name hint of a later
    name of a sequence); pp1 (C28: the parameters of a trigger premise against names fixed in the
    context); pr1 (C23 (2), section 8: `print_template_rules`); in d1, its cases c1 9a to 9d,
    `apply_templates` in the list of a `template_chain` (C33, 3.2); in t1, the text of an error
    while a list is read (C21).
  - The values of a list (3.2; `list_values_fable.md`, `list_ml_fable.md`), with `iv_pre.ML`: iv1
    (the terms and types of a list at every instance; a fact taken as it is), iv2 (a locale, a
    block and a bundle; what the theory's copy of a rule of a block cannot keep, 3.1), iv3
    (Eisbach's `of` and `where`), iv4 (a fact of the list beside a term), iv5 (a merge of theories;
    a list given from ML), iv6 (a type variable that the text of a list has of its own; a rule
    whose trigger premise is an assumption of an unnamed block), iv11 (a pattern at a rule whose
    variables have an index, 3.1).
  - The re-review (`rereview_opus.md`, `rereview_decide_fable.md`, `rereview_decide_2_fable.md`):
    eh1 (F1, section 5); nk1 (F2 and an instance as a fact under which names are given, section 7,
    with its cases E, F1, F2 and G1 to G3); na1 (F3) with zq1 and zt4 (section 6, step 3 of the
    command: where a name goes, and an instance made again); sl1 (F5, section 6); lp1 (F7); okn
    and on2 (section 6, "With the command's note": a context that has the node already; a locale
    with two commands, opened or interpreted).
- From the third stage and its review (section 12 item 52; the bodies are those of the package's
  `tests/`), each with the result that this plan gives it at the passage named:
  - The header's flag and the two flags (sections 5 and 6; `impl_stage3a_opus.md` 3): hd1 (the change
    of Pure alone); af1 (`auto_apply_templates`: the facts that a context indexes, a header, the flag
    turned off, by hand with the flag); af2 (`auto_apply_templates_at_context`: what a header hands
    over, C2 to C6); af3 (the limits, L1 to L8); af4 (the two flags as options); af_stock (an
    Isabelle without the patch); ml1 (the record for Minilang, section 8).
  - Concept's record and the way of fitting (sections 5 and 8; `impl_stage3b_opus.md` 3;
    `impl_decide_way_fable.md`), with `wf_pre.ML`: wf1 (one argument in a proof: ancestors,
    families, a part under a premise, a fact with a variable, the record, a loop, a dest rule beside
    the way, the estimate, the bound on one instance, the messages by hand); wf2 (the default and
    the saturated form, rules declared later, merges, a dest rule declared later, names, a block, a
    locale and its interpretation, a block of a concept, `print_template_rules`); wf3 (the 15 cases
    of run p1 of section 8, and two rules of the way that give the same); wf4 (the four choices: Q1
    the messages by hand, Q2 a rule declared in the same level, Q3 an error of the way, Q4 the
    names); cr1 (the order at an indexed fact, O1 to O4; R, a record that comes with a later
    theory); cr_stock (no record without the dispatcher); in ix1, the random scenarios with a way.
  - The review (`review_stage3_opus.md`, `review_stage3_fable.md`, `given_key_fable.md`,
    `after_diff_fable.md`), with `iv_pre.ML`: iv7 (3.2: a rule stated in a block inside a locale; G,
    the known case of two variables of one name); iv8 (3.1 and 3.2: a name of the rule in a term of
    the list, A to E, in the pattern of an inner `template`, F to I, and in the pattern of a rule of
    a locale, J; K, a name whose type the text leaves open); iv9 and iv10 (section 6: what "already
    given" is where a list has values); ix2 (4.1 step 10 and section 5: the index after an
    entailment registered later, A to E; a merge, F; a change of the table of dest rules, G; an
    argument below a saturated fact, H); nb1 (sections 6 and 7; `check_faults_opus.md` A, B and C);
    in iv1, D1.
  - Not in the suite: the review's own bodies and its two random series, rv1 and rv2
    (`D/code_review/stage3/work`), in which a test attribute checks that its term has the values of
    the instance, over blocks, locales, interpretations, proofs, the way and the header's flag. With
    the decisions in the package the checks report no fault in the two (3,739 and 3,231 steps), and
    332 verdicts of each series' own differ: its test declaration at a copy of an instance outside
    its block, the known case of 3.2, or at the reading of a declaration that is refused
    (`review_stage3_fable.md` 5; `impl_review3_opus.md` 2).
- The package without concept: a stand-in record under the name of concept's record, on a tree that has
  the dynamic dispatcher (section 8). It is the structure `Concept` of `tests/common.ML` (above); the
  body cr_stock has the package where no record is found.
- The entries "not checked" of section 13: each becomes a test, or a line that says it is accepted.
