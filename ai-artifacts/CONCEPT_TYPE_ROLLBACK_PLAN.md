# concept 的类型回滚与接入 type_parameter_shadowing（实施计划）

由会话 concept D 写并维护。作者 2026-12-23 06:30:13 UTC 在 notation table 会话答「1. 交给 concept D」（问的是"concept 的类型回滚和接入 type_parameter_shadowing，交给 concept D，还是确实要本会话来做？"）。
状态：第 2 版（2026-12-23 07:45 UTC 前后）。第 1 版过了一轮方案评审（3 个评审员、15 条意见、每条一个辩护、裁判）：裁判判第 1 版照它的 A1–A11 改后通过、不必复审；本版已照改。
第 9 节两件作者已答。
第 2 步已完成：Isabelle2026/concept c3f8f59、concept eb5d867。
第 3 步已完成：concept 33dac25（登记 base）、Isabelle2026/concept c33cafb（合并 localized_record 8253993）、concept dd52d77（5b），回归全过。
第 4 步已完成：default_fact_qualifiers 的类型名（Isabelle2026/default_fact_qualifiers ecdee17，feature 仓库 961156c，随 /3 发布）；concept E 沿链合到 search_visibility cf5f4e0；
Isabelle2026/concept d1dda4b（合并，无冲突）、concept 1ce7914（5c），全量回归过；设计 D 第 13 节已改。回滚到此做完。
依据：清单 `concept_D_open_items_2026-12-15/type_rollback/inventory.md`；Fable `concept_D_open_items_2026-12-15/fable/type_name_lookup_location.md`；
评审 `type_rollback/review1_judge.md`（明细 `review1_details.json`，不进仓库）；type_parameter_shadowing（下称 TPS）的计划 `TYPE_PARAMETER_SHADOWING_PLAN.md`（第 1 节语义、3.3 接口、第 5 节、6.1 J 组）。
路径：`C` = `contrib/concept`，`T` = `C/worktrees/Isabelle2026-concept`，`Q` = `contrib/default_fact_qualifiers/worktrees/Isabelle2026-default_fact_qualifiers`。

## 0. 已定

作者 2026-12-20 在 TAT record 会话定的（时刻与原话由 TAT record 从它的转录抄来）：
1. 回滚 concept 的局部类型缩写：块里声明的类型不再隐式带上块的类型参数；取消类型这一侧的 notation table。06:31:56「好的，1. 我建议回滚 2. 取消类型这一侧的 notation table」
2. local_type_abbrev 留作独立的可选 feature，不作 concept 的 base，concept 也不考虑它。06:32:23、06:37:35「赞同」
3. 类型短名用现有的名字查找机制解决（优先复用 resolve_default_qualifiers）：在声明它的块、重开的块和子 concept 的块里可用短名；块外即使有 implicit structure 也不给短名，写长名（如 `'a group.tree`）；不再延迟解析类型名。06:41:25「是的，此处我赞同用名字查找机制去解决」
4. 类型声明里显式的类型参数遮蔽外层同名的固定类型变量，与外层 sort 无关，作为通用的 Isabelle 扩展另做一个包（TPS）。06:51:42「2. 赞同 / 3. 赞同」

作者 2026-12-23 06:3x UTC（本会话）：「下令把 type_parameter_shadowing 加为 concept 的 base」。
随后作者改了方向（TAT record 会话，转录核实）：09:14:49 UTC「我建议让 concept feature 依赖 localized_record」，09:17:56 UTC「1. 赞同 (a) ⏎ 2. 下令 ⏎ ⏎ 确认往这个方向做」：
localized_record 以 global_form 与 TPS 为 base、删旧分支同名重建（由 TAT record 做），concept 把 localized_record 加为 base（"2. 下令"，由本会话执行）；TPS 经 localized_record 到 concept，不再单独作 concept 的 base。
localized_record 的新分支逐字照搬 concept 0d4a2b7 的两个钩子（`Local_Theory.Local_Const_Names`、`Proof_Context.Short_Name_Consts`/`short_name_consts`），钩子的应答仍在 concept。

Fable 2026-12-23 定（受作者"交 Fable，必须作者介入的再报"的委托）：类型名的查找连同打印放进 default_fact_qualifiers，不放在 concept（理由见 Fable 文件；12-12 bundle、attribute、method 的扩展是同一先例，作者当时指出应放在该 feature 里）。

TAT record 2026-12-23 答：localized_record 改完（去掉块的隐含参数、短名只用 `Local_Theory.type_alias`、调 `Typedecl.shadow_type_parameters`）后不用 `Typedecl.Local_Type_Names`、`fixed_names`、`local_alias` 中的任何一个，它的分支也不自带。

## 1. 改完之后用户看到什么

- 块里 `type_synonym q = "'a list"`（`'a` 是块的类型参数）照原版报 `Extra variables on rhs`；要写 `type_synonym 'a q = "'a list"`，用时写 `'a q`、`nat q`。
- TPS 管 `type_synonym`、`datatype`、`codatatype` 与 localized_record 的 `record`：这几条里写出的类型参数与块的同名类型变量无关、不带它的 sort（`datatype 'a box = Box 'a` 可写）。
  `typedecl`、`typedef` 不在其内：参数与块的类型变量同名时照原版报 `Locally fixed type arguments`，换个名字写。
  换了名的参数在印类型时（生成的类型、常量、定理，以及 TPS 计划第 5 节列的诊断里）以内部名出现（如 `'b_`），`term` 里不出现（TPS 已接受）。
- 块里声明的类型照原版进 theory，全名带块的限定名（`monoid.q`）；mixfix 照原版进 theory 的文法。
- 短名 `q` 在声明它的块、重开的块、子 concept 的块里读成 `monoid.q`：靠块放在上下文上的 lookup chain（`lookup_chain`：自己的限定名，再是父链的）。
- 实例上下文（作者 11:05 准许，第 9 节）：短名照与 fact 同一条 lookup chain 查（设计 C 11.5）：先是实例自己的限定名；
  global 的实例接着是同一个头的 family 成员的限定名，再是它的 concept 的链；concept 里的实例接着只有宿主 concept 的链，它所声明的 concept 不在宿主的链上时，那个 concept 的类型要写长名。
- lookup chain 上几处都有同一个短名时，排在前面的赢，不报错也不 warning，与 fact 相同；要别的就写长名。
- 块外（包括 `lemma structure "G" :: "nat monoid" shows …`、带 mark 的语句、concept 的 header）写长名 `nat monoid.q`；mark 与 implicit structure 不再给类型短名。
- 实例上下文里声明类型与在 `context fixes "x :: 'a"` 里完全相同（concept 不另加拒绝）：`Extra variables on rhs`（type_synonym）、`Extra type variables on right-hand side`（datatype）、
  `Extra type variables in representing set`（typedef）、`Locally fixed type arguments`（typedecl、typedef 的参数与固定的类型变量同名）；`type_synonym`、`datatype` 写出的同名参数经 TPS 接受；
  不依赖固定变量的声明照原版进 theory、带原版的别名。
- 印：块里的类型名在读得回的地方印短名（`q`），读不回的印长名；块外照原版；`show_concepts` 不再影响类型名，`names_long` 照旧印长名。
- 不再有类型一侧的 12.8 报错（"no structure here provides it" 的类型版、"binds it in both …"、"结构的类型还不知道"、块里 `type_alias` 的报错与 warning 等）：
  不认识的类型名是 Isabelle 自己的 `Undefined type name`；原来报 "binds it in both" 的两个同名短名，现在照上一条读排在前面的那个。

## 2. 拆掉什么

### 2.1 `C` 里

- 删 `concept_type_notation.ML`、`concept_type_notation_table.ML`，`Concept.thy` 里两行 `ML_file`。
- 其中仍被项一侧或 TAT 用的，搬进 `concept_notation.ML`；外面看得见的名字不变：
  - `Superseding` 连同它的签名原样搬，作 `Concept_Notation` 之前的顶层 structure；
  - `structure_of`、`block_structures` 名字不变，`block_structures` 进签名（TAT `TAT_Concept_Context.ML:50` 由 `Concept_Type_Notation.block_structures` 改为 `Concept_Notation.block_structures`）；`bound_in_theories` 原样搬；
  - 别名检查只剩常量一种：把 `constant_alias_kind` 的值折进 `alias_error_text`、`alias_warning_text`、`alias_check`，删 `type alias_kind` 与 `constant_alias_kind`，`alias_here` 作局部函数；
    导出的 `alias_error_text`、`alias_warning_text` 签名不变（`Instance_Test`、`Marks_Test` 不改）；`Local_Alias` 钩子直接调 `alias_check`；
  - 删 `type part`；类型表的 `type source` 不以这个名字搬（`Concept_Notation` 已有自己的 `source`），它的记录直接写在 `parts` 的 `sources` 字段里，不造新名字；
    `part_with` 返回 `{above, sources}`，`part_of` 可留作一行的包装；
  - 讲 type world、"两张表"或 10.4 的注释改写：`concept_notation.ML:1237-1242`、`:1250-1253`、`:6330`，以及从 `concept_type_notation.ML:146`、`:437` 搬来的注释。
- `concept_notation.ML` 里只为类型的删掉：`mark_provider`、`source_providers`、`read_with`、`context_type_providers`、`providers_at`、`read_at`、`read_types`、`one_type_per_structure`、`keep_structure`、
  `mark_on_bound`、`written_structure_of`、`written_in_structure`、`written_on_binder`、`across_clauses`、`dependent`/`mark_dependent`、`type_providers`、`read_type_names` 及其两处调用、
  `read_marks` 里类型的部分（`names`、`context`、`run_of`、`limited_by`、`without_run`、`concept_as_written`、`later_providers`、`read_early`、`read_types_by`、`binder`/`late_binder`，
  `inside` 的 `types` 与 `dependent` 字段）、`Local_Alias` 钩子里类型的一项、`Read_Stand_Ins`、`Printable_Type`、`Short_Type_Name` 三处登记、`Marked` 记录的 `type_space` 字段。
- `walk_places` 只留 `mark` 回调：删 `binder`、`atom` 两个回调和抽象上 `_type_constraint_` 的那一支（照应用那样走），删 `stateless`、`on_both`；`on_abstraction` 留（:3435 在用）。
- `used_constraint` 只留 `linked` 一支：删它的 `in_use`、`thy` 参数与 `parameters_in`，两处调用都成 `used_constraint source`。
- 留下：5.5 的推断参数一套（`with_parameters`、`fix_parameters`、`structure_types`、`share_parameters`、`link`/`linked`、`constrain_used`、`type_at`）、
  `read_marks` 的项一侧（书写顺序、范围、R3、括号读一次）、`statement_sources`/`parsed_sources`（D 2.4 的 record 语法经 `Short_Name_Consts` → `taken_readings` → `sources` → `parsed_sources` 读裸写的字段名）。
  5.5 的回归由 `Marks_Test` 现有的几节承担（:1712-1855、ra12–ra15 :1045-1089、:280），不搬类型表测试里的推断参数用例。
- 注释：讲读类型的随代码删；引 10.x 而内容在 5.5 仍成立的改引 5.5；讲已删行为的删（`constrain_used` 的 "inside a constraint to the type of its concept"、`parsed_sources` 的 "the type names where that took effect"）；
  `parsed_sources`、`Statement_Sources` 的注释改引 D 2.4；:3328 与 :3580 两个小节标题并成一个 5.5 推断参数的标题，`type_at` 放在它下面；`read_marks` :4335-4339 讲 10.5、R1/R2 的部分删。
- `view_step.ML`：A0 里跳过带 stand-in 的 binder 类型的条件、`copy_binder_type` 的导出（只有已删的那一支用）删掉。
- 测试：删 session `Concept_Type_Notation_Test` 与 `tests/Type_Notation/` 的七个 theory；仍成立的情形照第 5 节重写，不搬旧文件。
  `tests/Declaration/Command_Test.thy:888-894`（块里 `primrec sz :: "tr ⇒ nat"`）照原版的别名照样读，不改；`tests/Notation/Instance_Test.thy` 只测常量别名，不改。

### 2.2 `T` 里（Pure）

- `typedecl.ML`、`term_position.ML`：与 pristine 的差别只有类型表的几块（清单 B），整份回到 base 的文字。随之删去 `Typedecl.Local_Type_Names`、`Typedecl.fixed_names`、`Typedecl.local_alias`、stand-in 的五个函数。
- `syntax_phases.ML`：删 `Stand_In_Name`、`Read_Stand_Ins`、`check_stand_ins`、`read_stand_ins`（含 9572d05 的签名一行）、`parsetree_to_ast` 的 `{raw}` 参数与 `_type_name` 的 stand-in 一支、
  `typ_result` 与 `parse_typ` 的改动；`_type_name` 一支回到直接调 `Proof_Context.check_type_name`。zone D 的别的改动与 abbrevs_element 的消歧代换不动。
- `syntax_phases.ML` 里 0caf667 让 `check_terms_marks` 在 `check_ctxt` 里印 typing report 的一处：只为 10.7 加的，回到 base 的写法。
- `proof_context.ML`：删 b3f9aa7 的 `Printable_Type`/`printable_type` 与 `extern_type` 的 `extern_if`、0caf667 的 `Short_Type_Name`、`extern_type_syntax`、`extern_entity` 的 `case_type`；
  这一段回到 base 的文字，第 3 节的合并才不冲突。
- `proof_context.ML` 的 `mark` 记录的 `type_space` 字段（9d7ef58）：唯一的读者是已删的 `source_providers`，一起删（与 `concept_notation.ML` 的模式同一提交）。
- 留下，各有用处：
  - mark 槽里"正在读的语句"一格、`add_statement_marks`、`proposition` 标记、cfc7197 在 `prep_elem` 里把 `fixes` 切开：D 2.4 的 record 语法读裸写的字段名要它们（26f6863）；测试 `Marks_Test.thy:693-708`，其中第二个 lemma 要 `proposition`；
  - 6d05d19 的括号逐个读 mark：括号里 mark 的类型看得见写在前面的 mark，与语句头一样；
  - `Local_Theory.Local_Alias`（常量一侧）、`Local_Const_Names`。

### 2.3 下游

- localized_record（重建后在 concept 下面，第 0 节）：第 0 节 TAT record 的答复，三个接口都删、谁也不留，它与回滚互不等待。另告诉它：它的 `tests/Concept/Concept_Test.thy:377-382` 等的是随表删掉的拒绝（"It is not supported yet to declare the type …"）；
  这组块里的测试（parent 是 Concept）在 concept 的树上手动跑，重开的块、子块里的短名与其打印到第 4 步才回来。
- local_datatype 的计划（未实现，树在 pristine）依赖 `Typedecl.local_alias` 与 `fixed_names`：它实现时在自己的分支里加。告诉维护它的会话（若有）。
- TAT：`TAT_Concept_Context.ML:50` 与 `docs/node_classes/CONCEPT_CONTEXT.md:245` 改名（2.1）。

## 3. 类型短名：default_fact_qualifiers 也查类型名

照 Fable 文件"What the implementer must know"，全在 `Q` 的 `src/Pure/Isar/proof_context.ML`：
- 读：只改 `check_type_name` 里不是类型变量的那一支：名字先过 `resolve_default_qualifiers`（`find` 照 `check_entity`：在 `#types (Type.rep_tsig (tsig_of ctxt))` 上 intern 再 `Name_Space.defined`），再照原样调 `Type.check_decl`，位置不变。
  所有读类型名的地方都经它（inner syntax 的类型、`read_type_name`、`\<^type_name>`、`\<^Type>`、`@{type}`、`type_notation`、`type_alias` 命令、`datatype_compat`、`lift_bnf`），不另加钩子。
- 印：把 `extern_fact` 里不依赖名字种类的部分提成一个对任意名字空间与"读得回"判断的函数，放到"name spaces"一段之前；`extern_type` 由它定义，`markup_type`、`pretty_type` 改用它。
  不加钩子、不加签名项。经 `Name_Space.extern` 直接印类型名的（`proof_display.ML:88`）照旧，README 写明，与 fact 的说法一样。
- 上下文自己的名字先算：`Typedecl.basic_decl` 在声明它的块里加的别名先于限定名（BNF 的递归出现靠它）。
- theory 上下文没有限定名：theory 层的命令（`instantiation`、`hide_type`、代码生成的设定）照旧要长名、印长名；README 写明"读得回"按上下文成立。
- 测试放 `contrib/default_fact_qualifiers/tests`，照 `Bundle_Attribute_Method_Test.thy` 用 ML 造带强制限定名的类型：命中、先后、被盖住的全局类型、长名、不认识的名字与原版同错、印出再读回。
- 代码评审之前量打印的时间（每个印出的类型构造子多 n × 限定名长度次查找，是 Fable 的估计）：用 `fable/stock_type_short_print.md` 的 M1–M7。
- 做法照 12-12 那次：feature 里一份小计划（`contrib/default_fact_qualifiers/ai-artifacts/`）、方案评审、实现、代码评审；README 补类型名一段。
- 合并路线：default_fact_qualifiers → global_form → generic_mksimps → extended_cong → search_visibility → concept，各在自己的私有树里照 SKILL 3.3 合并 base；四棵中间的树的 `proof_context.ML` 与 feature 的相同，预计不冲突。
  concept 那一步是 `isabelle-patch-control new-tree --home contrib/concept --merge Isabelle2026/search_visibility Isabelle2026/concept`。
  这些树不是本会话的私有树，由本会话做（作者 11:05，第 9 节）。

## 4. 接入 TPS：把 localized_record 加为 concept 的 base

按 SKILL isabelle-patch-feature 3.7（作者已下令，第 0 节；3.7 第 1 步的检查对只加一个 base、原有三个不动的情形自然成立）。等 TAT record 推送重建的 `Isabelle2026/localized_record` 并发来提交号；在那之前不合并它。
1. `C/.gitmodules` 的 `base =` 加上 `Isabelle2026/localized_record`（现有三个不动）；在 `C` 提交并推送。先做这一步：`new-tree --merge` 不认没有登记的 base。
2. 从空的 `git -C T status`：`isabelle-patch-control new-tree --home contrib/concept --merge Isabelle2026/localized_record Isabelle2026/concept`，
   再 `git -C T merge --no-commit <它印出的提交>`（不用直接的 `git merge`：有几个 base 时 base commit 要由 new-tree 造，否则 init.sh 与 make-patches 拒绝）。
   带进来的有 TPS（`typedecl.ML`、`syntax_phases.ML`、`bnf_fp_def_sugar.ML`）、localized_record 自己的 `record.ML`、`typedef.ML`、`ctr_sugar.ML`，以及与 concept 树逐字相同的两个钩子（0d4a2b7）
   和它们依赖的 `src/Pure/hooks.ML`（caaaad7）连同 `ROOT.ML` 里 `ML_file "context.ML"` 之后的 `ML_file "hooks.ML"` 一行；重复的留一份。
   第 2 节之后 `typedecl.ML` 已是 base 的文字，不冲突；`syntax_phases.ML` 预计在 `(* parsetree_to_ast *)` 之后冲突：concept 的 `Head_Position` 钩子与 TPS 的 `Type_Parameter_Renaming` Proof_Data 在同一处，两块都留
   （不把 concept 的旧补丁整段反打）；两个钩子若因位置不同出现两份，留一份。
3. 构建、回归与 5b 的 J 组（连同 localized_record 的 `Localized_Record_Concept_Test`，在 concept 的树上跑）、提交、推送；`bash C/init.sh`（stock 树移到新的 base commit）。

## 5. concept 的新测试

在第 2 步建一个新 session 替代 `Concept_Type_Notation_Test`（名字另定），每步加自己的 theory；每个新文件在加它的提交之前请作者批准。各组在它那一步推送之前跑过。
各条都有原版或手写长名的对照。

5a（第 2 步，回滚）：
- 块里的声明：`type_synonym 'a q = "'a list"`、`datatype tr = Lf | Nd tr tr`（递归）、`typedef`（不带参数，或参数名与块的不同）；`type_synonym q = "'a list"` 报 `Extra variables on rhs`；
  `typedef` 的参数与块的 `'a` 同名时报原版的拒绝。
- 声明它的块里短名经原版的别名读出、印短名。
- 块外：短名是原版的结果（没有同名类型报 `Undefined type name`，有则是那个类型）；长名可读。
- concept 的 header、带 mark 的语句、`structure "G" :: "nat monoid"` 里写短名：原版的结果（写长名可读）。
- 实例上下文里的声明：第 1 节那几种，每种与同一条声明在 `context fixes "x :: 'a"` 里的对照比较；与对照不同就是 bug。`Type_Notation_Instance_Test.thy:283-292` 的 case_tr 情形（设计 D 第 73 条）搬到这里。

5b（第 3 步，TPS，J 组）：块里 `type_synonym 'a relation = "('a × 'a) set"`、`datatype 'a box = Box 'a`，块的 `'a` 带 sort 时它们的参数不带；实例上下文里同样；块内外要求的类型实参个数相同。

5c（第 4 步，default_fact_qualifiers 合并进来之后）：
- 重开的块、子 concept 的块里短名读成长名并印短名；子块里声明与祖先同名的类型（含递归 datatype）读成自己的；被盖住的全局类型；这些上下文里的 `@{type}` 与 `\<^type_name>`。
- 实例上下文（照第 1 节）：(i) global 实例的上下文；(ii) concept 里的实例，它所声明的 concept 不在宿主的链上：短名是原版的结果、长名可读；
  (iii) 在一个 family 成员的上下文里声明的类型，在同 family 别的成员的上下文里读。
- 可选：在现有的 `Short_Names_B/C` 里加一个类型，测跨 theory 的读法（不加新文件）。

## 6. 设计文档

- 设计 D（本会话维护）：
  - 第 10 节整节改写成短的一节"类型的短名"，只写第 1 节那几条（实例上下文那条等作者答复）与第 0 节的来历；10.3:1326-1328 讲 case_tr 的说明搬进 3.5 或新的第 10 节。
  - 12.8 里类型一侧的报错删去；第 70 条删去。
  - 第 14 节里只因类型表而有的条目（清单 D.1 所列）删去，兼说项的条目只删类型那半句；例外：第 67 条留并改写为"块里类型的 mixfix 仍经 concept target 的声明进 theory 的文法，短名只在第 10 节说的地方有"；
    第 73 条留，改引 2.4 与 3.5；第 9 条的例子 `x (r :: p)` 换掉或删去。
  - 5.1、5.5、5.10、8.6（删去类型那一句）、9.1、9.3、第 13 节里引 10.x 的地方改写；5.5 的推断参数一套原来借 10.6 定义，改在 5.5 自己写出；
    9.1:1207 与 10.8 里槽与切开 `fixes` 的条目移到 2.4 下；8.2 在括号旁加"这条语句已读的部分的 mark"；§2.4:120 删"同 10.6 的 record 类型语法"；§2.10:241 删；
    待定一节的开头与"已知未签"里 10.x 的提法改写；待定第 10 条讲类型短名打印时间的一段删去（照第 3 节归 default_fact_qualifiers）。
  - 第 0、1、2 节对"type world 的 notation table"的定义删去。
- 冻结的 `CONCEPT_TYPE_WORLD_NOTATION_PLAN.md` 不改（`CONCEPT_PLAN_INDEX.md` 的文件表那一行注明"已由作者 2026-12-20 撤销"，由那行的维护者改）。
- 别的区的文件不由我改，告诉各区：A（`CONCEPT_DESIGN_A_DECLARATION.md` :62、:152、:1426、:1014）、B（`CONCEPT_DESIGN_B_REASONING.md` §30）、两个索引文件的维护者。

## 7. 通知

- TAT record：第 2.3 节；第 2 步之前先告诉它；第 2、3 步推送后发分支与提交号。
- local_datatype 的维护者（若有）：第 2.3 节。
- D2：动 `T` 之前对一下（它在 `T` 里有未提交的合并，推送后才开工）。
- TAT 维护 `TAT_Concept_Context.ML` 的会话：`block_structures` 改名。
- A、B 与索引文件的维护者：第 6 节。

## 8. 顺序

构建、提交、推送照本会话的授权与规矩逐步做。
1. 等 D2 的合并提交推送。
2. 第 2 节（拆）在 `T` 与 `C` 里做；5a；在构建副本上全量回归（删掉的 session 除外）、代码评审、提交、推送。
   此时短名只在声明它的块里有（原版的别名）；设计 D 同时提交，第 13 节加一行"重开的块、子块与实例上下文里的短名等 default_fact_qualifiers 的合并"。
3. 第 4 节（把 localized_record 加为 base，TPS 随之进来；等 TAT record 推送重建的分支）：5b、构建、回归、提交、推送、init.sh。与第 2 步先后不限。
4. 第 3 节（default_fact_qualifiers）按作者定的人做，与 2、3 并行；合并路线走到 concept 后：5c、全量回归、代码评审、提交、推送；设计 D 补齐，第 13 节那一行删去。
5. 每步推送后照第 7 节通知。

## 9. 要作者定的

作者 2026-12-23 11:05 UTC 前后答：「1. 由你来做 2. 准许」。所以第 3 节（default_fact_qualifiers 与四棵中间树，含构建与提交）由本会话做；
第 1 节实例上下文那条已准，可写进设计 D，5c 的实例上下文各例照它写。下面是当时的问题，留作来历。

1. 第 3 节要改 default_fact_qualifiers 的私有树，再在 global_form、generic_mksimps、extended_cong、search_visibility 四棵树里依次合并 base；这些都不是本会话的私有树。由本会话做（含这些树上的构建与提交），还是交给别的会话？
2. 实例上下文里也有类型短名（第 1 节那条）：短名照与 fact 同一条 lookup chain 查。global 实例的上下文读它的 concept 的短名；concept 里的实例读宿主 concept 的，所声明的 concept 不在宿主链上时它的类型要写长名；
   一个实例上下文里声明的类型，在重开的同一实例与同 family 别的成员的上下文里也读短名。这不在作者列的三处之内。建议准许：这是 Fable 的裁定（所有名字一条链，不为类型另开一张）。
