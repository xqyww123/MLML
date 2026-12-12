# concept 设计计划，D 区：notation【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_D_NOTATION.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

由会话 concept D 维护。本文件记 D 区 notation 的机制：符号与名字怎样进文法，表里存什么，一处符号或名字怎样在候选之间定下，怎样打印，D 区的用户可见文案，以及没有定的问题。

- 它由冻结的主计划 `CONCEPT_UNARY_PLAN.md` 拆出（2026-11-19，作者下令拆分），**节号沿用主计划的**，所以在一个文件里不连续。
  各处写的"见 5.3""7.1"指的仍是同一个节号；它现在在哪个文件，查 `CONCEPT_PLAN_INDEX.md` 开头的表。
- D 区另有一份计划 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`，下文叫**标记计划**。
  它记：notation 的来源（用户写出来的标记）与标记的写法、先后、范围；"同一个类型上一个符号或短名只有一个意思"；标记的实现；自动插入 major parent 视图的那一步。
  两份文件合起来是 D 区的设计。同一件事只在一处写，另一处指过去。
- 本文件照三项决定写：
  - **只有写出来的标记给 notation**，读符号不看任何 concept fact，不做任何 destruction
    【作者 2026-11-27「我建议完全取代」「the assumption destruction 从此与 notation, syntax 毫无关系」；2026-11-29「批准带下标的写法不再看 concept fact」；标记计划第 1 节】。
    例外是 Isabelle 的默认结构：已有库里被顶替的 indexed 常量作用在它上面作候选，排在 concept 的来源之后（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 第 1 节、3.4）。
  - **同一个类型上，一个符号或短名只有一个意思**【作者 2026-11-27「确认采纳"同一个 record 类型上，符号与短名必须一致"」；标记计划第 6 节】。
  - **没有 record extension**（设计 `CONCEPT_NO_EXTENSION_PLAN.md`，下文叫**类型设计**；2026-12-02 经方案评审通过）：
    每个拥有类型的 concept 有自己的 type constructor，没有 `_scheme`、没有 more 槽、没有截断；
    major parent 是一个视图，常量用 parent 的名字（`group.monoid :: 'a group ⇒ 'a monoid`）；refinement 与它的 major parent 共用类型（6.2"用词"）。
- 2026-12-03 全文改写。改写之前的全文留在 `concept_D_notation_plan_before_rewrite_2026-12-03.md`（不提交），讨论的经过、被否的做法、评审的过程都在那里与各小组的报告里，本文件不记。
  改写时节号与规则的编号（R1、E2、P1.1、H1.2、(9) 等）不变，因为别的文件引着它们；作废的节与规则留一行指路，编号不复用。
- 每一条后面的方括号说明它的来历：
  - 【作者 日期「原话」】：作者定的。"作者"指项目所有者。
  - 【自决，小组 编号】：由 concept D 定的，出自哪个讨论小组。
    依据是作者 2026-11-22 08:41 UTC 的话：「我的时间不多了，剩余的问题请你对每个都 run Opus agent 自行讨论，自主决定，只有真的必须我介入时才跟我讨论」。
    做法是几个提示词相同的 Opus agent 各自作答，再由一个裁判裁定，concept D 据此决定。
    这项授权之下仍然要作者下令的：构建、提交、开工写代码、改别的会话的代码（如 dot_syntax）；推翻他定过的、用户看得见的行为；小组给不出明确结论的。
  - 【待定】：等作者，集中列在 11.2。【待核】：concept D 的想法，还没有经过小组或探针。
  - 【已知，暂未签收】：作者看过或知道、既没接受也没否的代价。作者 2026-12-12 09:24 UTC 在会话 B3「我现在不是很想继续签收代价了，请把所有的代价都列为已知，暂不签收 / 然后我们的工作先继续进行」；他再提起之前不请他签。
- 时刻都是 UTC。例外：6.1 到 6.5 里只写日期、标 2026-11-14 或 2026-11-15 的作者决定，日期是本机时间（UTC+8）的会话日
  （标 11-14 的多数定于本机 11-14 11:00 到 11-15 15:00 之间，标 11-15 的定于本机 11-15 16:20 到 11-16 上午之间）；与别的文件对日期时要留意。
- 形如 A[3539]、B[7016] 的记号是早期会话转录里的消息编号，考古报告在 `concept_unary_notation_constant_archaeology.md`、`concept_unary_notation_table_archaeology.md`。
- 词义以 `CONCEPT_PLAN_INDEX.md` 第 0 节的术语表为准；各会话共用的规则在 `CONCEPT_AGENT_README.md`。文中的"分册"指 `CONCEPT_INSTANCE_CONTEXT_PLAN.md`。
- **原型阶段不启用 dot syntax**【作者 2026-11-22 07:50 UTC「确认不启用，但让它跑完，通知 agent concept A B C」】。
  本文件里用点号写的例子（`G.sub H`、`ord.le`）说的是设计；原型与测试里写成普通常量（`group.sub G H`）。
- 本文件不再带 `<!-- 冻结主计划 … 第 N–M 行 -->` 的注释：全文改写之后，各节已不是从冻结主计划的那几行改出来的，对照工具 `concept_plan_split/audit.py` 对本文件不再适用。
  各节原来出自冻结主计划的哪几行，看改写前的旧文件里的这些注释。
- 原型在 dev session `Concept_D_Dev`，还没做的见 11.4；写着"实测"的地方都注明了探针或测试，其余是读源码或推出来的。

## 6. notation 与解析

### 6.1 notation 的触发

一句话：concept 的符号与名字在 parse 时不直接变成某个常量，而是变成一个固定的**触发形状**，由后面的检查（6.4）按标记与类型换成具体的运算。

**模板与 syntax constant**【作者 2026-11-14；名字的规则：自决，小组 `wf_d1050a93-971`，6.12 的 (3)】
- 每个模板 key 一个 syntax constant，名字由模板 key 确定性导出，不随 mixfix 的种类、优先级、排版变：
  `_infix_star`、`_infix_plus`、`_prefix_minus`、`_binder_Otimes`、`_mixfix_X_lbrack_X_coloneq_X_rbrack`。
  一个定界符怎样变成名字的一段【实现，2026-12-06，`contrib/concept/concept_notation.ML` 的 `delimiter_name`；编码是单射的】：
  - 单独一个 Isabelle 符号用它自己的名字（`\<otimes>` → `otimes`，`\<one>` → `one`）；
  - 常见的 ASCII 运算符查固定词表（`*` → `star`，`:=` → `coloneq`，`<=` → `lesseq`）；
  - ASCII 的词在后面加一个撇号（`mod` → `mod'`），这样它与同名的符号不同（`in'` 与 `\<in>` 的 `in`）；
  - 其余的写成十六进制、后面加两个撇号；名字恰是词表里某个词的符号也加两个撇号（`\<star>` → `star''`，因为 `star` 是 `*`）。
- 它只是文法产生式的目标。两个互不导入的 theory 各自声明同一模板时，产生式一字不差，theory 合并按结构去重（`syntax.ML:641-648`）。
- 它活不过 parse：`decode_term`（`syntax_phases.ML:295-303`）对没带 `\<^const>` 标记的常量走 `check_const`，未声明即报错。所以它必须在 `ast_to_term` 里被换掉（下一条）。
- infix 等是模板的缩写（`mixfix.ML:208-210`）。中缀模板另带一条 section 的产生式（6.12 的 (5)）。
- 模板在 theory 之间怎样处理（合并、撤掉的产生式回来、同一个 key 的不同模板）：6.12。

**触发形状**【作者 2026-11-14】
- 每个模板的 syntax constant 登记一个 parse translation：所有模板共用一个 stamp（`concept_stamp`，照 Isabelle 给 binder 共用的 `binder_stamp`，`mixfix.ML:169, 262-266`），
  与模板的产生式在同一个 syntax extension 里经 `Sign.map_syn (Syntax.update_syntax …)` 登记（6.12 的 (7)），用 `Syntax_Ext.stamp_trfun`；同 stamp 的登记在合并时相等（`syntax.ML:427`、`syntax_ext.ML:479`），再登记一次也无害（`syntax.ML:424`）。
  下标槽的位置由 key 名定（6.12 的 (3) 的编码是单射），所以各 theory 里同名的翻译行为相同。
  它收到的第一个参数是用户写的定界符的位置（本节末"Pure 侧的改动"第 2 条），它产出【自决，评审 `concept_D_overdesign_review_2026-12-05`】

  ```
  Const ("_constrain", dummyT) $ (Const ("Pure.concept_notation", dummyT) $ Abs (key 名, dummyT, 体)) $ 位置 $ 参数…
  ```

  `_constrain … 位置` 是 Isabelle 自己的位置约束，包在 `Pure.concept_notation $ Abs (…)` 外面，参数在它外面；Isabelle 给带位置的常量头的就是这个形状（`syntax_phases.ML:223-226`）。
  下文写触发形状时不写这一层；位置怎样读、怎样用，见 6.4"位置的约定"。
  binder 模板（`_binder_Otimes`）照 stock 的 `mk_binder_tr`（`syntax_trans.ML:139-145`）：翻译拆开 `_idts`，用导出的 `Syntax_Trans.abs_tr`（`syntax_trans.ML:21`）给每个变量各做一层，每层都是这个触发形状作用到一个 λ 上，带同一个 payload 与同一个位置约束。【评审 `concept_D_marks_positions_review_2026-12-06` S13】

- 头 `Pure.concept_notation` 叫 trigger head【名字是提案，11.3】，是声明过的逻辑常量。
  这满足作者的原意：活在项里的东西是真常量
  【作者 A[3539]（2026-11-07）以问句提出「其实我们的"占位常量"是一种这样的类似 term abbrevation 中引入的 constant 对吗？」；
  B[7016]（2026-11-14）「其实不是 Isabelle 的 syntactic constant 而是跟 abbreviation 一样的真的 logical constant 是要进 Consts 的」】。
  进 `Consts` 的只有这一个 trigger head，不是每个模板一个逻辑常量。
  逐模板声明逻辑常量是死路：每个 theory 的全名带前缀，两个库各自引入 `*` 后 `x * y` 有两棵语法树，
  `syntax_phases.ML:404-450` 对多棵树各做完整检查、都过就报 "Ambiguous input"，嵌套时树数指数增长。
- 第一个参数叫 trigger payload，是一个 `Abs`：
  - binder 名就是 key 名（符号 `_infix_star`，名字 `norm`），与模板登记表的 key 一字不差【作者 2026-11-14】；
  - 体是 `Bound 0`（不带下标的写法）、记号 `concept_original`（`k⇩∅`，下文"带下标的写法里的下标"），或用户写出的结构项（写了结构的写法；`x ⊗⇘R⇙ y` 的体是 `R`）【作者 2026-11-14 提议；记号：作者 2026-12-09 批 `k⇩∅`，实现是自决】；
  - stage −200 取体作结构时 `Term.incr_boundvars ~1`【作者 2026-11-14 批】：stock 的 `abstract_over`、`close_form` 穿过这个 `Abs` 时 index 会加一，补偿只此一处。
- 零元的 notation（`𝟭`）是 trigger head 加 trigger payload、无参数。
- 反引用类的 37 个 AFP 翻译会在触发形状外面多接参数，−200 要能处理参数多于模板槽位。
- 为什么是这个形状（四轮 HOL 加 AFP 源码扫描，报告 `concept_unary_parse_term_callers_AFP.md`、`concept_unary_var_handling_HOL_AFP.md`、`concept_unary_binder_renaming_HOL_AFP.md`、`concept_unary_check_phase_schematics.md`）：
  - parse 与检查之间没有任何工具 certify pre-term；
  - Shallow_Expressions 的 `Lift_Expr` 按项的头分派，`Var` 作头时不递归进参数（语义静默改变），所以头必须是声明过的常量；
  - trigger payload 用 `Var` 和 `Abs` 都能过全部 188 个 parse translation、15 个 term check；
    `Abs` 没有 schematic 变量的副作用（Transport 的 `maxidx`、`expand_abbrevs`、与 stock 已有的 `_dummy_`、`_hole_` 撞名）；
  - 265 处对 `Abs` 的处理没有一处改 binder 名，唯一拿 binder 名当变量名的 `rewrite.ML` 由第 9 节的补丁处理。
  - 作者 B[8063]：「一般工具不会，除非像 rewrite, unification 之类的可能会破坏。所以这里我赌的是不会有人在 parsing-checking 阶段动它」。

**带下标的写法里的下标**【作者 2026-11-14；block 属性：自决，评审 `wf_8799c70f-be1`】
- session `Concept` 的基础 theory 声明自己的非终结符，不用 Isabelle 的 `\<index>`：

  ```
  syntax "_concept_noindex"  :: concept_index                   ("")
  syntax "_concept_index"    :: "logic ⇒ concept_index"         ("(‹unbreakable notation=‹index››⇘_⇙)")
  syntax "_concept_original" :: concept_index                   ("(‹unbreakable notation=‹index››⇩∅)")
  ```

  `_concept_index` 的 block 照 stock 的 `_index` 带 `unbreakable` 与 `notation` 属性（`pure_thy.ML:175`，上面那一行照它写）；
  不写成 `(00⇘_⇙)`，因为 Isabelle2026 里 `(00` 只是缩进为 0 的 block，不是不可断。`_concept_original` 照它写，与 `_concept_index` 一样不放进 bundle。
- `concept` 命令注册模板的产生式时，在第一个定界符之后插入这个槽（6.12 的 (3)）：
  `syntax "_infix_otimes" :: "logic ⇒ concept_index ⇒ logic ⇒ logic" ("(_ ⊗_ _)" [71, 1000, 70] 70)`。
  所以每个模板都自动有三种写法，section 也有（`(+⇩∅)`）。
  `x ⊗ y` 的 AST 是 `_infix_otimes x _concept_noindex y`，`x ⊗⇘R⇙ y` 是 `_infix_otimes x (_concept_index R) y`，`x ⊗⇩∅ y` 是 `_infix_otimes x _concept_original y`；
  模板的 parse translation 从它的 key 名定下的那个参数位置取走下标的项（上文"触发形状"），分别产出体为 `Bound 0`、体为 `R`、体为记号 `concept_original` 的触发形状。
- **`k⇩∅` 读成 `k` 的"类型自带的那一条"**：不看任何来源，只看类型自带的那一条（符号的定义在下文"顶替与拒绝"，名字的在"名字类 trigger"后果第 3 条）。
  【作者 2026-12-09 06:42:11 UTC「赞同加空下标 ⇘⇙」（当时的写法），答的是他 06:33:39 UTC 的「我们是否需要一种专用的下标写法来表示 the global/original operator？提议一下语法？」；
  16:06:05 UTC「赞同用 ⇩∅ 加缩写」，16:26:06 UTC「定了」：`k⇩∅` 完全取代 `k⇘⇙`】
  - ∅ 写在结构的位置上，意思是"没有结构"，与 D 区对用户的说法 "without a structure" 一致。
  - 不写下标时，它排在所有来源之后（6.6 的 R4）；`k⇩∅` 把候选限成只有它。用处：来源的条目与原常量都对得上类型时，裸写读成来源的，自然数本身的加法写 `m +⇩∅ n`；打印也用它（6.4"打印"第 3 步）。
  - 选它而不选空下标 `k⇘⇙` 的理由：jEdit 只给 `⇩`、`⇧` 与粗体做样式，把 `⇩` 后面的那一个符号缩小、下移（`src/Tools/jEdit/src/syntax_style.scala:117-139`），`⇘`、`⇙` 照原样画成全尺寸的箭头；
    PDF 里空下标什么也不显示（`lib/texinputs/isabelle.sty:36-37`），`m +⇘⇙ n` 看起来就是 `m + n`，`⇩∅` 排成下标 ∅（`isabelle.sty:33-34`）。
    ∅ 不是字母（`General/symbol.ML:395-402`），不会并进前面的标识符：`inv⇩∅` 是 `inv` 加这个写法，`x⇩1` 照旧是标识符。考虑过、不取的写法留在 `CONCEPT_D_EMPTY_SUBSCRIPT_PLAN.md` 第 12 节（那份专题计划已并进本文件，不提交）。
  - **输入缩写** `=_{}`【作者 2026-12-09 16:26:06 UTC「可以」】：theory `Concept` 的开头写 `abbrevs "=_{}" = "\<^sub>\<emptyset>"`（先例 `HOL.thy:13`）。
    它与 `⇘`、`⇙` 的缩写 `=_(`、`=_)`（`etc/symbols:435-436`）同一系列；缩写只是 jEdit 里帮助输入的办法，不是语法。
  - 代价：用户多一种要知道的写法；结构写 `⇘R⇙`、类型自带的写 `⇩∅`，是两种样子，顺手写成 `⇘∅⇙` 会报错（∅ 在 Main 里不是项）；导入了 `Concept` 的 theory 的 inner 词表多一个 literal `⇩∅`，与少数库一起导入时的冲突见 6.4"`k⇩∅` 与已有记号的重叠"。
- 下标的位置接受任意项。写成 `C K`（concept 谓词作用到结构项）时意思是"按 `C` 读 `K`"（标记计划 3.4）。
- 用户的模板里不许写 `\<index>` 或 `(structure)`【作者 2026-11-11】（怎样拒绝：`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.5）。
- concept 的下标是 `concept_index`；Isabelle 自己的 `\<index>` 下标在导入了 `Concept` 的 theory 里照原版保留（下一条），两者并存。

**导入了 `Concept` 的 theory 里，Isabelle 的 indexed syntax 照原版保留**
【作者 2026-12-05「我主要是想对已有库的兼容性」，对小组方案「可以」；这推翻了 2026-11-27 的禁用与「赞同 (a)」、2026-12-05 的「赞同维持整个 theory 禁用」。规则全文在 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md`】
- 已有库带 `\<index>` 的记号与 Isabelle 的结构列表照原版保留；`(structure)` 按写出来的类型分：concept 类型是 concept 的标记，别的类型是 Isabelle 的结构（块外 "obsolete usage" warning，strict mode 下报错；块里报错），没写类型报错。
- 与 concept 模板撞的 indexed production 被顶替，常量留作候选，排在 concept 的来源之后、类型自带的那一条之前：不写下标时作用在 Isabelle 的默认结构上，写了 `k⇘X⇙` 时作用在 `X` 上。

**名字也有带下标的写法**【作者 2026-11-22 08:03、08:10 UTC 采纳，原话在 6.4"名字的带下标写法"】
`carrier⇘K⇙` 经一条普通的 `syntax` 声明和一个 parse translation 产出带下标的触发形状，key 是名字，体是结构项。文法、判定与位置的约定见 6.4"名字的带下标写法"。
名字的 `inv⇩∅` 是 `CONST inv` 的又一种写法，不产出触发形状（6.4"名字的带下标写法"）【作者 2026-12-09 10:35:07 UTC「同意照 CONST 读，保留 inv⇘⇙」（当时的写法），保留它是为了与符号一致】。

**名字类 trigger**【作者 2026-11-14】
- 字段名、体内 definition 名、视图的 qualifier、实例名这些名字类 key 的**裸短名**也产出触发形状。
- 钩子在 `decode_term` 的 Free 分支（`syntax_phases.ML:304-313`，那里手里有用户原文 `a`），在 stock 的查找与报告之前问（本节末"Pure 侧的改动"第 1 条）：
  - 先 `Variable.lookup_fixed`：是 fixed 变量就仍是变量（用户 `fix norm` 后照常可用）。
    不能用 `Proof_Context.lookup_free`：它对任何既没 fix、也不是常量的名字都返回"是"，照它做的话继承来的名字永远是自由变量。
  - 不是 fixed 变量，且 `a` 不含 `.`，且在名字 key 表里：产出 `Pure.concept_notation $ Abs (a, dummyT, Bound 0)`，**不去查常量**（退路到 −200 才问 Isabelle，见下面后果第 3 条）。
    stock 的查找与它的报告都不发生。`decode_term` 的 `_constrain` 分支把用户写的位置约束包在它外面（`syntax_phases.ML:281-284`）；参数是外面的应用，Free 分支看不到。
  - 否则走 stock 原来的代码（`lookup_free`、`decode_const`，连同它们的报告）。
  - λ 绑定的名字在此之前已是 `Bound`，碰不到。
- 后果：
  1. 不声明任何 trigger 常量，不碰常量名字空间；ML 的 `\<^const_name>‹inv›` 这类引用不经 `decode_term`，不受影响。
  2. 限定名（`Real_Vector_Spaces.norm x`、`monoid.carrier G`）和产生式、`CONST` 带出来的带标记常量照旧按常量解析。**限定名即字面意思**，这就是硬指一个常量的出口。
  3. **名字的"类型自带的那一条"是 Isabelle 在此处对这个短名的读法**，读的时候（−200）当场问：`Proof_Context.lookup_free ctxt a` 是 `NONE` 时，`Proof_Context.check_const {proper = true, strict = false} ctxt (a, [])` 给出的常量
     （与 stock `decode_term` 的那两次调用相同，`syntax_phases.ML:265-267, 304-313`）。它排在所有来源之后（标记计划 4.1 第 6 条）。
     名字的 `k⇩∅` 照 `CONST` 读，不先看变量，是对这条的放宽：两者只在同名变量遮住常量时不同（6.4"名字的带下标写法"）。裸写的名字照旧先看变量，与 stock 的 `decode_term` 相同。
     【作者 2026-12-05「为何不退回到当前上下文中的 Isabelle 常量解析？」「同意，但建议先 run an Opus agent 查一下看会不会有什么问题。若没有问题的话，你就可以改 D 区文件了」；
     检查 `concept_D_name_key_merge_team_2026-12-05/CHECK.md`，小组裁定同目录 `RULING.md`】
     - 由类型挑时用的 pattern 是此处 stock 类型推断给这个常量的类型 `Type_Infer_Context.const_type ctxt c`（`instantiation`、class 的 target 里放松了的约束照样起作用）；选中它时触发形状换成 `Const (c, dummyT)` 作用到参数上，与 stock 读出的一样。
     - 选中它时才报标记：把读出的位置交给同一个 `check_const`（`(a, 位置)`），发出它交回的报告，与 stock 在这里报的一字不差（`Isar/proof_context.ML:622-665`）。造候选时不带位置调，不报任何东西。
     - 没有任何来源提供这个名字（以类型对得上为准）的地方，读法与 stock 相同；stock 在此处读成自由变量的，报 10.1"没有写结构、没有任何候选"那一句。
     - 不存"声明 key 时的同短名常量"。例：`U imports Concept_Alg "HOL-Algebra.Group"` 里，theory 层的 `carrier G` 读成 HOL-Algebra 的 `partial_object.carrier G`。
     - **例外：在一个标记生效之后、在它管的范围里才有的常量，排在这个标记之前**
       【作者 2026-12-06 14:09:03 UTC 在会话"Pure 加局部类型缩写"里「赞同也改成读刚定义的那个」；concept D 在那个会话的转录里核过；标记计划 4.1 第 6 条】：
       ```
       context fixes G :: "'a group" (structure) begin
         definition inv :: "'a ⇒ 'a" where …
         lemma "… inv x …"          ← 两边类型都对得上时读刚定义的 inv
       end
       lemma fixes H :: "'a group" (structure) shows "… inv x …"   ← 这个 inv 在 H 的标记生效之前就有：H 的来源在前
       ```
       只在类型挑不开时起作用；只对名字。块的结构不受影响：块里的 definition 进这个 concept 的表，本来就是来源的条目。
       判定【自决】：每个标记记下它生效那一刻的常量名字空间（持久的值，不拷贝）；读的时候比"那时这个短名读成什么"与"现在读成什么"，不同就是之后才有的，这个读法排到那个标记之前。
       指向别的常量的别名、`hide_const`、重放带来的别名因此都算得对，也不跨 theory 比序号。类型一侧用同一个做法（`CONCEPT_TYPE_WORLD_NOTATION_PLAN.md` 12.3 第 7 条）。
       这要 Pure 存标记的槽（标记计划 7.1）的每个标记多带一样东西：那时的常量表（`Consts.T`）；量小，算在标记那批里【concept D 判断，告诉作者】。
     - **看不见的别名**：指向这个短名此处本来就读成的那个常量的别名（`alias inv = Hilbert_Choice.inv`）不改变读法，上面的判定看不出它，类型挑不开时裸写的 `inv` 仍读来源的。
       严格说它不在例外之内：别名不定义新常量。要看见它得导出 Pure `name_space.ML` 内部的别名表，不做（会话"Pure 加局部类型缩写"在类型一侧同样不做，2026-12-07）。用户写长名 `Hilbert_Choice.inv`。
       **在只有标记的 context 里写这样的别名时报 warning**【作者 2026-12-07 05:20 UTC「我们可以在 concept/concept instance/`(structure)` 的 context 下对 alias 报警吗？说此可能无法生效之类」；Pure 的钩子 05:22 UTC「批准」】：
       三条同时成立时报：写在槽里有标记、而不是 concept 的块或实例上下文的 context 里；concept 机制在这里接管这个短名（与 6.4"打印"第 4 步是同一个判断）；别名指向的正是 Isabelle 此处已经把它读成的常量。文案在 10.1"看不见的别名"。
       在那里，指向别的常量的别名改变了读法，照上面的例外排到标记之前，是起作用的，不报。
       Isabelle 此处的读法照上面的例外已经排在各来源前面时，concept 机制不接管这个短名，也不报：裸写已经读成别名的目标。
     - **concept 的块与实例上下文里，对 concept 机制在此处接管的短名写别名：报错**
       【作者 2026-12-07 09:33:40 UTC「所以你的建议是禁止对 concept/concept instance context 下的 overloading name 做 alias 吗？」，concept D 答建议照这个说法定、外加下面的兜底；09:42:00「报错文案让我看一眼」；09:43:28「可以 批准」，批的是 10.1"块里的别名"的三句】。
       上一条 warning 只在只有标记的 context 里报，块与实例上下文里是这一条报错。不论别名指向哪个常量都报。文案在 10.1"块里的别名"。
       理由（2026-12-07 实测，`concept_D_prototype/dev/Instance_Test.thy`）：块给里面起的名字加必带的前缀（`concept_package.ML:370`），块里的声明又写进 theory（`concept_package.ML:1324-1333`），
       而 `Name_Space.alias` 不查重名、后登记的排在前（`name_space.ML:545-554`）。所以：
       - `group` 的块里 `alias inv = Hilbert_Choice.inv` 登记的全名是 `<theory>.group.inv`，与 accessor 重名；此后 `group.inv` 连同全名都读成 `Hilbert_Choice.inv`，块里、实例上下文里、块结束后的 theory 里都如此。裸写的 `inv` 不受影响，照旧由来源与类型定。
       - 继承来的 `mult`：`alias mult = Groups.times_class.times` 在 theory 里留下 `group.mult`，指向自然数的乘法；accessor `monoid.mult` 不受影响。实例上下文 `group.sub` 里 `alias one = …` 留下 `group.sub.one`。
       - 原版的 locale 没有这件事（locale 里定义的 `L.foo`，`context L` 里 `alias foo = …` 之后 `L.foo` 不变）；只有标记的 context 里别名不带前缀，也没有。
       - 块里的 12-06 例外不适用（块的结构不受影响），所以指向别的常量的别名在类型都对得上时也排在来源之后。
       **兜底**：concept 机制不接管这个短名，但别名将登记的全名已经是一个现有常量的名字（块的前缀下不给短名的内部常量，如 `fun f` 生成的 `group.f_rel`）：同样报错，文案是 10.1 那一组的第 3 句。
       **不查的一种**：别名的目标就是它自己将登记的全名所指的那个常量（包给自己刚声明的东西起名，如 HOL 的 typedef 给 Rep、Abs 起的别名，`typedef.ML:226-231`）。
       这种别名不夺任何名字，两条都不查；否则块里的 typedef 会被兜底拒绝。类型一侧相同（`datatype` 给新类型起的别名）。
       【会话"Pure 加局部类型缩写"2026-12-07 提出；作者 2026-12-07 10:14:45 UTC「可以」，答的是"把这条'不查的一种'写进计划 6.1，可以吗"】
       两处都在 `Local_Alias` 的登记函数里报，在别名声明之前，不改 Pure。类型一侧照同一个决定做（会话"Pure 加局部类型缩写"，2026-12-07）。
       concept 机制不接管、也不撞名的别名（`alias foo = bar`）照原版，在 theory 里是 `group.foo`。
     - **`Local_Alias` 钩子**。Pure 的改动：`Isar/local_theory.ML` 管别名的 `syntax_alias` 里一个通用钩子 `Local_Alias`，加 12 行、删 3 行；没有人登记时照原版。
       它只看、不接管：每条别名声明之前，把所在的 local theory、种类（类型或常量）、别名的 binding 与目标交给登记的函数；登记的函数没有返回值，别名永远照原版声明（6.15 的 `Local_Notation` 则能接管命令）。
       【作者 2026-12-07 07:16:05 UTC「可以」，答的是"`Local_Alias` 做成'只看、不接管'、加 12 行删 3 行"】
       包自己声明的别名（`typedecl`、HOL 的 `typedef` 的 Rep 与 Abs）也经过它；登记的函数自己分辨。`type_alias` 走同一个函数，类型一侧用同一个钩子。
  4. 之后别人 `definition norm`、或另一支 import 带来同名的常量，不需要别的处理：裸写 `norm` 仍先走 concept 的来源（上一条的例外除外），没有来源时照 Isabelle 的遮蔽读到此处 Isabelle 读的那个；不做"关闭"检查。
     【作者 B[7971]（2026-11-14）「之后有人 definition norm 时也就不需要任何特殊处理的」】
  5. 前提（已告诉 A 区、C 区）：来源所代表的常量（accessor、视图、块里的 definition、体内实例、实例 context 里的定义）裸短名都够不着，都在必选的 qualifier 之下
     （`contrib/concept/concept_type.ML:2535, 2577-2589`；`concept_package.ML:318`；`concept_instance.ML:482-486`）。所以此处 stock 的读法从不是这些常量。
  6. 已知的角落：locale 表达式在逐个元素建起的 context 里 parse、在最后的 context 里检查（`expression.ML:415-421, 438-441`）。
     `locale L = assumes "norm x ≥ 0" fixes norm :: "real ⇒ real"` 里 parse 时 `norm` 还没 fix，−200 时已 fix，没有退路，报 "fix it first" 那一句。接受。【已知，暂未签收】
- 风险面见 `concept_unary_shadow_risk_Complex_Main.md`：`Complex_Main` 3715 个常量中 1797 个裸写可达，69 个撞代数词表（`set`、`norm`、`finite`、`inverse`、`card`、`inv`、`id`…）；
  `one`、`zero`、`eq` 已被 `Complex_Main` 自己 `hide_const`，无风险；HOL-Algebra 的 14 个 record 字段名零撞。
- **没有带点的名字类 key**【作者 2026-11-15「赞同做法2」】：static notation table 的 key 名只有符号和 short identifier，没有 long identifier。
  上面"`a` 不含 `.` 才查名字 key 表"的规则原样不变，"限定名即字面意思"不带例外。
  带点的标识符全归 dot_syntax 和常量解析：`ord.le`、`add.mul`、`opp.carrier` 都是两步，点前面那一段是 short identifier 的 key、解析成结构项，再由 dot_syntax 按它的类型取字段（6.5）；
  带参数的实例上写 `(sub H).carrier`（dot_syntax 的括号形式），因为 `sub` 是函数、不是结构。
  条目的项仍然可以是 λ【作者：「我们把有用的益处保留，而把坏处调整」】。
- **实例名是 key**：
  - `concept_instance sub` 定义时 `sub ↦ group.sub \<S>` 就进宿主 concept 的 static notation table，与是否 `import_concept sub` 无关。
    【作者 2026-11-15 以确认式的问句定的是"体内裸写 `sub H` 合法"：「没错，这没有任何问题对吗？无论是否 import sub，在体内 sub 都是一个函数对吗。但这里有个问题，sub 到底是一个 abbreviation of `group.sub \<S>` 还是走我们的 notation 机制？」；入表的时机是 concept D 当场的说明，他看过、没有反对】
  - 它走 notation 机制，不是 abbreviation【作者 2026-11-14「赞同名字一律走 notation 机制、不再用 abbreviation」；实例名在当时定的名字类 key 之列】。
  - 块外裸写 `sub H`，要这个位置的来源里有提供 `sub` 的（块自己的结构，或一个标记，标记计划第 3、4 节）；没有时写 `sub⇘G⇙ H` 或 `group.sub G H`。

**模板 key 与冲突**【作者 2026-11-14；一条声明的标注与已生效的模板不同时怎样：自决，作者 2026-11-22 14:28 UTC「这里你可以自主设计」，6.12 的 (2)】
- 模板 key 取展开后产生式的定界符与参数位置，不含优先级和排版。参数位置在 key 里，所以 arity 不同就是不同的 key（前缀的 `-` 与中缀的 `-`）。
- 一个 theory 里同一个模板 key 只有一个模板生效（6.12 的 (2)）。
  一条声明给某个符号写的标注与已生效的模板不同时，这个运算照样得到这个符号，以同一个 key 名进表，按生效的模板读和印；
  优先级或结合方向不同时打 warning，只是排版不同不打（文案在 6.12）。

**顶替与拒绝**【作者 2026-11-14；顶替本身作者 A[3523]（2026-11-07）提出；步骤：自决，小组 `wf_d1050a93-971`，6.12 的 (4)】
登记一个模板时先查模板登记表；表里没有这个 key 时，才去找文法里这个 key 的已有产生式，按目标分三种。
- 目标是**逻辑常量**（`+` → `Groups.plus`），且不在保留集合里：顶替。
  撤掉原来的产生式（6.12 的 (7) 的 `Syntax.remove_xprods`），加同样优先级的产生式指向我们的 syntax constant，
  原常量登记为这个符号"类型自带的那一条"，排在所有来源之后。只记常量名；由类型挑时用的 pattern 在读的地方取 `Type_Infer_Context.const_type ctxt c`，选中时换成 `Const (c, dummyT)`，与 stock 一样
  （所以 `instantiation t :: plus begin definition "x + y = …"` 照常读得出：那里放松了的约束起作用。【自决，检查 `concept_D_name_key_merge_team_2026-12-05/CHECK.md` 的 F1】）。
  找到几个原常量就都顶替，它们是一个集合（6.12 的 (4)）。
  用户不能自己声明"类型自带的那一条"【作者 A[7021]、A[7682]、A[7700]、A[7814]：这一级里不设先后，用户不能自己声明 global default】。
  原常量怎么印回符号见 6.4"打印"（要过检查，不是无条件折回）。
  没有原常量的模板（`⊗`）没有"类型自带的那一条"，没有任何来源的地方报"无候选"；写 `x ⊗⇩∅ y` 报 10.1 的 `"⊗⇩∅"` 那句。
- 目标是 **syntax constant**（`λ`、`case`、`{x. P}`、`let`、binder、Clean 的 `:=`）：**报错拒绝**（文案 10.1）。那些语法靠 parse translation 工作，顶替等于废掉整段语法。
- **保留集合**【作者 2026-11-15「第 6 条按你建议来」】：目标常量在保留集合里的也拒绝。
  保留集合是 Pure 自己的 notation 所指的逻辑常量（`_`、`⟹`、`⋀`、`≡` 等 `Pure.thy` 声明的 notation）。
  缘由：`_` 的产生式的目标其实是逻辑常量 `Pure.dummy_pattern`（`pure_thy.ML:206, 236`），照上一条会被顶替，与作者 B[8783]「我们应该拒绝符号 `_`」相反。
  HOL 的 `if … then … else`（目标 `HOL.If`，`HOL.thy:235`）**不进**保留集合，和 `+` 同等对待：界线划在 Pure 上，否则 `=`、`∧`、`¬` 也要逐个问。
- **不保留 `⇩∅`，不禁止用户在别的 notation 里用它**【作者 2026-12-09 16:26:24 UTC「可以」】：
  Isabelle 没有保留定界符的机制，要做就得在 Pure 每次扩展文法的地方加检查（作者定过：不为某个具体需要专门改 Pure）；
  Pure 自己的 `⇘_⇙` 也没有保留，AFP 里照样有库声明 `⊑⇘_⇙`，一直并存；冲突在输入一侧只会报错（6.4"`k⇩∅` 与已有记号的重叠"），打印一侧避开（6.4"打印"第 3 步的入口）。
- 目标是逻辑常量的 indexed production（`\<^indexed>\<^const>c`，HOL-Algebra 的 `⊗`）照第一种顶替，常量不是原常量：不写下标时作用到 Isabelle 的默认结构上作候选，写了 `k⇘X⇙` 时作用到 `X` 上（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.3、3.4）；
  `k⇩∅` 不看它，这个模板没有原常量时 `x ⊗⇩∅ y` 报 10.1 的 `"⊗⇩∅"` 那句。Isabelle 自己的 `\<index>` 下标是另一个非终结符 `index`，`⇩∅` 不碰它。
- 已知影响面（AFP 扫描）：顶替逻辑常量的 notation 后，按原常量名认参数的 AFP 翻译失配。【已知，暂未签收】
  `1`（Compressed_Oracles 的 `[n⇩m]`）、`=`（HOL Hoare 的 `VAR {z = t}`）、`#`、`{}`、`!`（Simpl）；`translations` 规则同理。
  只在该符号真被顶替、且同一 theory 用到那个工具时发生。
  名字同理：AFP Clean 的赋值要求被赋值的变量是常量（`Clean/src/Clean.thy:1005-1011`），Clean 的状态变量的短名恰是 concept 的名字类 key 时，它成了触发形状，赋值读成别的东西，预计以类型错误报出（补查 `concept_D_head_constraint_spotcheck_2026-12-06/REPORT.md` §6）。

**Pure 侧的改动**
【实现，自决；作者 2026-11-16 定 Pure 里的钩子要做成通用的，用 `Hooks`：「如果你要在 Pure 里做 Hook 你就要做得通用」，第 9 节。
第 3 条：作者 2026-12-06「这个需要跟我讨论吗？不需要的话我交给你自决」；第 2 条照同一标准自决，它的改动量（约 8 行的钩子、两处调用、补空位置的那一支）作者 2026-12-06 10:10 UTC「批」。小组 `concept_D_trigger_positions_team_2026-12-05/RULING.md`】
三处都在 `Syntax/syntax_phases.ML`，都是通用的：Pure 不认识 concept，没有登记任何钩子时行为与 stock 相同。
1. **`decode_term` 的 Free 分支的钩子**（名字类 trigger 要它：那里手里有用户原文）。
   - 一个 `Hooks` 实例，经 `Hooks.invoke_until_success` 调，退路是 stock 原来的那段代码（`:307-313`，连同它的报告）。`Name.reject_internal` 仍在最前。
   - concept 的钩子愿意接管就抛 `Success`，交出 `Pure.concept_notation $ Abs (a, dummyT, Bound 0)`；否则不动，走退路。concept 的包把查名字 key 表的函数登进去。
   - 先问钩子、后走 stock，不取"state 的初值是 stock 的结果"的做法：stock 那段代码当场报标记（自由变量的，或常量的 entity），而 PIDE 的标记只能加、不能撤。
     让 stock 先跑的话，group 的块里 `inv x` 的 `inv` 会一直带着 `Hilbert_Choice.inv` 的标记。
2. **语法常量的头带不带定界符的位置**（符号的位置要它）。一个 `Hooks` 实例（arg 是 `Proof.context * string`，state 是 `bool`，初值 `false` 即 stock 的行为），两处调用：
   - `parsetree_to_ast` 造头的地方（`:223-226`）：钩子说"带"的语法常量，头照 `\<^const>` 的头那样带上定界符的位置（`Ast.constrain`）。没有可报的定界符位置时也带（空的位置），所以它的翻译收到的参数个数是固定的。
   - `ast_to_term`（`:246-260`）多一个分支：这样的头，它的 parse translation 收到的第一个参数是那个位置，后面是原来的参数。
     不加这个分支的话，带位置的头的翻译收到的是空的参数表（`:253, 257-258`），模板拿不到下标。
     钩子说"带"的语法常量到 `ast_to_term` 时头上没有位置约束的（`Constant a` 单独出现，或 `Appl (Constant a :: …)`），同样补一个空的位置作第一个参数。
     这种情形有两条来路：AST 翻译用 `Ast.strip_positions` 去掉了位置（`ast.ML:104-110`；AFP Simpl 的 antiquote `´(x ⊗ y)`，`Simpl/Vcg.thy:285-292`），
     以及 `translations` 规则的右边（`parse_trrule` 去掉规则里的位置，`syntax_phases.ML:478-484`；用户在导入 concept 库之后写的、右边有模板符号的规则）。
     这样翻译收到的参数个数在每条来路上都固定，按构造成立，不靠约定；不补的话翻译把第一个操作数当成位置，那棵语法树读不通。
     这样的触发形状没有位置，照 6.4"位置的约定"：不报标记，`⌂` 不印。【自决，补查 `concept_D_head_constraint_spotcheck_2026-12-06/REPORT.md` §3、§5】
   - 为什么要它：stock 只给 `\<^const>`、`\<^fixed>` 的头带位置（`:223-226`），翻译只收到参数（`:248-251`）。模板的 syntax constant 两者都不是，所以用户写的 `⊗`、`*` 的位置进不了语法树，更到不了项里。
     没有它，每个模板的符号都没有 entity 标记、悬停看不到类型、报错的 `⌂` 不印；被顶替的 stock 符号（`+`）还会丢掉它今天有的这三样。
   - 语法树里这个形状与 stock 的 `\<^const>` 头相同。`translations` 规则的匹配（`ast.ML:170-172`）与 `Ast.head_name`（`ast.ML:211-217`）本来就处理它；`parse_trrule` 与 `Ast.strip_positions` 去掉它，由上一条补回位置参数。
   - concept 的包把"是不是模板的 syntax constant"登进去。
   - 补查过（`concept_D_head_constraint_spotcheck_2026-12-06/REPORT.md`，Opus agent 读源码，没有运行）：HOL 与 AFP 里拆开头上的位置约束、再要求里面是 `Const` 的，在模板够得着的地方只有已接受的那几类（6.1"名字类 trigger"末的已知影响面）与早已知道的 Sepref `infer_basename`（报错响亮，与今天的改动无关）；
     整个去掉位置的翻译（`Term_Position.strip_positions`，如 AFP `Shallow_Expressions/Lift_Expr.ML:131`）得到的是扫描时核过的形状，那里的符号只是没有位置。
     查出的新问题只有 AST 层去掉位置那一条，由上面补空位置的做法修好。
3. **term check 查位置**。
   - `check_terms`（`:987-1006`）把 `prepare_positions` 交回的那张表（位置，与换上去的推断参数）放进它交给 term check 的 context，并导出查它的函数：给一个推断参数，交回位置的列表（名字待定，11.3）。
   - 那张表是一个 `Proof_Data`。每次都放，空的也放：嵌套的 `check_terms` 的推断参数编号可能与外层那一批相同（都从 `param_maxidx_of + 1` 起，`type_infer_context.ML:161`），这样它读不到外层的。检查结束后 context 被丢掉（`:967`），表不留下。
   - 另在 signature 里导出已有的 `markup_const`（`:51-52`），D 区报 entity 标记时用它，与 stock 报的相同。
   - 为什么要它：`prepare_positions` 在所有 term check 之前把每个位置约束里的位置换成推断参数（`type_infer_context.ML:121-163`），表只在检查全部结束后用来报 typing（`:996-1001`）。没有它，stage −200 读不到任何位置；标记的 `⌂` 也一样（标记计划 7.4）。
   - 它不是钩子也不是一处调用，是"只加钩子或一处调用"之外的一处（`CONCEPT_PLAN_INDEX.md` 第 9 节）。
   - 不把位置写进名字里带到 −200（dot_syntax 的做法，`contrib/dot_syntax/ai-artifacts/DOT_SYNTAX_PLAN.md:1516-1519`）：那是文本处理；位置约束为了报 typing 本来就得留着，位置会存两份；对符号也没有用（它们的位置根本不在语法树里）。

### 6.2 两类 key

【作者 2026-11-14、11-15；照类型设计与标记计划第 6 节重述的部分：自决，小组 `wf_3307468d-b55`（2026-12-03，裁定 `concept_D_notation_rewrite_team_2026-12-03/RULING_T.md`）】

**贯穿第 6 节的例子**（类型设计 2.1、2.2）：

```
concept 'a monoid = carrier :: "'a set" + mult :: "'a ⇒ 'a ⇒ 'a" (infixl "*" 70) + one :: 'a ("𝟭") + assumes …
concept 'a comm_monoid = "'a monoid" + assumes …                      （不加字段；它的类型就是 'a monoid）
concept 'a group = "'a monoid" + inv :: "'a ⇒ 'a" + assumes …         （有自己的类型 'a group；视图 group.monoid :: 'a group ⇒ 'a monoid）
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid \<S>"    （不加字段；'a comm_group 是 'a group 的类型缩写）
concept 'a ordered_group = "'a group" + ord: "'a order" + assumes …   （有自己的类型；视图 ordered_group.group、ordered_group.ord）
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier + assumes …   （有自己的类型；视图 ring.monoid、ring.add）
  begin notation "mult⇘add⇙" (infixl "+" 65) end                      （ring 的体内给加法符号 +；条目 + ↦ monoid.mult (group.monoid (ring.add \<S>))）
concept_instance (in group) sub: group … for H :: "'a set"            （group.sub :: 'a group ⇒ 'a set ⇒ 'a group）
```

`mult` 的 `*` 顶替了 `Groups.times`，所以 `times` 是 `*` 的"类型自带的那一条"（6.1）；ring 的 `+` 同样顶替了 `Groups.plus`，`plus` 是 `+` 的"类型自带的那一条"。
体内的 `notation` 可以给一个复合的项符号【作者 2026-11-15，`CONCEPT_A_DECLARATION_PLAN.md` 里"`notation t`"一条】；点号的设计里那一行写 `notation add.mult (infixl "+" 65)`。
群的乘法是 `monoid.mult (group.monoid G)`；`monoid.mult G`（`G :: 'a group`）是类型错误，读入时由自动插入视图的那一步补上（标记计划 12.1）。

用词（都是各计划已有的说法，照类型设计重述；拥有类型与否照 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节）：
- **一个 concept 的类型**：它拥有类型时是它自己的 type constructor；否则是它的 major parent 的类型，它的类型名是那个类型的缩写。
- **拥有一个类型的 concept**：有那个 type constructor 的 concept，即存新叶子的、没有 major parent 的，以及有 major parent、不存新叶子而写了 `(no_type_reuse)` 的。
  **这个类型上的 concept**：它的拥有者，加上以它为类型的 refinement（`natm = "nat monoid" + assumes …` 在 `nat monoid` 上，那是 `'a monoid` 的实例）。
- **refinement**（设计 `CONCEPT_NO_EXTENSION_PLAN.md` 第 0 节的词）：不拥有类型、与它的 major parent 共用类型的 concept。不写 `(no_type_reuse)` 时，不存新叶子的 concept 就是 refinement。
  有三种：只加假设的（comm_group）；以代入了类型的 concept 作 major parent 而不加叶子的（`natm = "nat monoid" + assumes …`）；视图的叶子全由 `where` 给出的（6.3.9 的例子里的 div_monoid）。
- **上面的类型**：拥有者的 major 链上别的 concept 的类型（对群来说是 `'a monoid`）。
- 下文写 `V u` 表示 `u` 外面套着零层或几层 major parent 的视图（`group.monoid \<S>`）。
- **把一张表复合到 `u` 上**：把每个条目里的 `\<S>` 换成 `u`，type pattern 随之实例化。

**同一张表管符号的 notation 和名字**（字段、体内的 definition 与 abbreviation、视图的 qualifier、体内的实例名）。
key 名只有两种：符号（用它的模板的 syntax constant 的名字，如 `_infix_star`），和 short identifier；没有带点的 long identifier【作者 2026-11-15「赞同做法2」，6.1】。

**key 有两部分：key 名和 type pattern。** type pattern 是条目的项自己的类型，即算子的完整类型。Net 编码 `Const (key 名, dummyT) $ Net.encode_type τ`（`net.ML:67-70`，与 dot_syntax 的字段登记表同形）。
- 符号："同一个 key"指 key 名和 type pattern 都相同。同一个符号、pattern 不同的条目并存，由类型挑【作者 A[3593] 的例子：有人给 `_infix_star` 登记 `nat ⇒ 'a list ⇒ 'a list` 的常量】。乘法与记作 `*` 的标量作用是两个 key。
- 名字：按名字比，一张表每个名字只有一条【作者 2026-11-22 14:40 UTC「好的，赞同覆盖语义」，6.10 的 (1)】；例外是没有哪条命令写下的冲突，那时留着两条（6.3.3）。
  名字的 type pattern 留着，用来在几个结构之间、在它与类型自带的那一条之间挑，不参与覆盖。读入时名字与符号一样按类型挑，一张表留着两条时也是（6.6 的 R2.4 作废的那一行）。
- 名字类和符号类靠 key 名的首字符分开（syntax constant 以 `_` 开头，标识符不能）。

| key 名 | type pattern | monoid 的表里 | group 的表里 |
|---|---|---|---|
| `_infix_star` | `'a ⇒ 'a ⇒ 'a` | `monoid.mult \<S>` | `monoid.mult (group.monoid \<S>)` |
| `_const_one` | `'a` | `monoid.one \<S>` | `monoid.one (group.monoid \<S>)` |
| `carrier` | `'a set` | `monoid.carrier \<S>` | `monoid.carrier (group.monoid \<S>)` |
| `inv` | `'a ⇒ 'a` | 没有 | `group.inv \<S>` |
| `sub`（体内的实例；`concept_instance sub` 定义时入表，与是否 `import_concept sub` 无关，作者 2026-11-15） | `'a set ⇒ 'a group` | 没有 | `group.sub \<S>` |

- ordered_group 的表里另有 `ord : 'a order ↦ ordered_group.ord \<S>`（视图的 qualifier 是它自己的一条名字）。
- 类型自带的那一条不在任何表里：`_infix_plus` 的是 `Groups.plus : ?'a::plus ⇒ ?'a ⇒ ?'a`，查的时候排在最后（6.3.8）。
- **`ord.le` 不是 key**【作者 2026-11-14】。启用点号写法时，`ord` 读成视图项，`.le` 由 dot_syntax 取（6.5）；原型里（不启用点号）写 `le⇘ord⇘K⇙⇙`，在 ordered_group 的块里写 `le⇘ord⇙`。
- **写明结构**：符号写 `x *⇘K⇙ y`，名字写 `carrier⇘K⇙`（6.4）；点号写法 `K.carrier` 只是设计。
- 字段的 mixfix 只进表，不挂到 selector 上【作者 2026-11-11】。
  所以 concept 自己引入、没有原常量的符号（`⊗`），在没有来源提供它的地方没有含义：theory 顶层的 `x ⊗ y` 报"无候选"。
  要写 `x ⊗⇘int.monoid⇙ y`、长名 `monoid.mult int.monoid x y`，或带一个标记（`term (structure "int.monoid" :: "int monoid") "x ⊗ y"`，标记计划 3.3）。
  实例上本就该用实际的运算：`int.monoid` 的乘法就是 `*`，selector 等式把 `monoid.mult int.monoid` 化成 `times`，与 HOL-Algebra 的习惯相同。
- **没有 abbreviation**【作者 2026-11-14】：字段、视图的 qualifier、体内的 definition、实例上下文里的 definition 的短名一律靠名字类 key 经触发形状读出，不用 `Proof_Context.add_abbrev`。
  concept target 的 `define` 把 stock 里"给本地名加 abbreviation"那一步换成"往本 concept 的表登记条目"；2.2「abbreviation」一行和分册第 1 节「重开时作为语法声明回来」都按此理解。

### 6.3 表与来源

【表的设计：作者 2026-11-09 与 11-14，来源考古见 `concept_unary_notation_table_archaeology.md`；来源由标记给出：作者 2026-11-27，标记计划；
各条照现行设计重述：自决，小组 `wf_3307468d-b55`，裁定 `concept_D_notation_rewrite_team_2026-12-03/RULING_T.md`】

本节分十段。别的文件按旧的段名引本节，段名都留着：6.3.1 static notation table；6.3.2 构造；6.3.3 合并（与"被永久遮蔽的条目"）；6.3.4 视图的视图；6.3.5 实例的表；6.3.6 `import_concept` 与表；
6.3.7 一个位置上的来源（原"contextual notation table"）；6.3.8 查一个 key；6.3.9 按类型读；6.3.10 不再有 priority。占位旁表在 6.4。

#### 6.3.1 static notation table

- 每个 concept 一张。theory 数据里存的是每个 concept 的各个**部分**（6.10 的 (3)），表在用到时由这些部分与它们提到的表算出、缓存；读过的 theory 数据的值都还是 `pointer_eq` 时缓存有效。
- 条目 `key ↦ 项`。项是以 `\<S>` 为唯一自由变量的封闭项，`\<S>` 的类型是这个 concept 的类型（comm_group 的表里 `\<S> :: 'a group`）。
  项可以是 λ，如 `λx y. monoid.mult (group.monoid \<S>) y x`【作者 2026-11-15 确认保留】。
- **范式**：条目入表前规范化。复合（把 `\<S>` 换掉）之后，用刚复合上的那个视图的"被映射的叶子"的等式改写，再 `Envir.beta_eta_contract`。
  selector Simpset 里别的规则不用，所以条目里的实例项保持写出来的样子。对 major parent 与写在假设里的结构，这就只是 β-η。
  表里存的就是范式，之后比较、查表、打印都直接 `aconv`。不带优先级。
  【目的是作者 2026-11-14 批的：被映射的字段因此指向 major 的字段。只用这一组等式：自决，小组 `wf_3307468d-b55`；
  类型层能不能把这组等式单独拿出来用、复合 major parent 的视图会不会造出这种 redex，【待核】，实现时与 concept A1 对】
  例（只为说明这一步改写）：ring 的视图 `add` 映射了 `carrier`；一个条目的项里的 `monoid.carrier (group.monoid \<S>)` 复合上 `ring.add \<S>` 是 `monoid.carrier (group.monoid (ring.add \<S>))`，改写成 `monoid.carrier (ring.monoid \<S>)`。
  （视图不带名字，所以建表时遇到这个子项的是提到 `carrier` 的符号的条目，不是名字 `carrier` 自己的条目。）
- 每个条目记着它属于 6.3.2 的哪一类、由哪个 concept 声明。一个 concept 自己声明的条目另记：身份、build position、它取代的条目的集合（6.12 的 (6)；6.8）。

#### 6.3.2 构造：一个 concept 的表里有什么

concept C 的表由下面六类算出。第 1、2 类叫**说 `\<S>` 的来源**，符号与名字都带；第 3、4、5 类只带符号。
1. **major parent P。** C 有自己的类型时，是 P 的表复合上 `C.P \<S>`（group 的 `*` 是 `monoid.mult (group.monoid \<S>)`）；C 是 refinement 时，是 P 的表本身，取 header 写的类型参数（`natm = "nat monoid" + …` 取 monoid 的条目在 `'a := nat` 处）。
   P 的整张表都算这一类，不管各条在 P 里属于哪一类【作者 2026-11-20 16:24 在会话 concept B 确认"后代并 X 的表时整张都算 major parent 那一种来源"，`CONCEPT_DEFINING_CONTEXT_PLAN.md` 6.1；类型设计 2.10】。
2. **说 `\<S>` 的 header 假设**（它们之间、它们与第 1 类之间不排先后，6.3.3 第 2 条）：整条就是 `D (V \<S>)` 的假设（`D` 是 concept 谓词；视图是 A 区检查时由自动插入视图的那一步补上的），把 D 的表复合上 `V \<S>`。
   【作者 2026-11-21 05:37 UTC「赞同你的建议」（符号和名字都并）；2026-11-30「我感觉规则太复杂了，要不就 concept header 中的所有 assumes 都默认直接给吧，无论有无 `(structure)`」，标记计划 4.6、第 12 节】
   例：comm_group 的 `cm: "comm_monoid \<S>"` 读成 `comm_monoid (group.monoid \<S>)`，comm_monoid 的条目连名字一起、复合上 `group.monoid \<S>` 进来。
3. **视图**（类型是 concept 的字段），从左到右：视图的 concept 的表复合上 `C.q \<S>`，只并符号；qualifier `q` 自己是 C 的一条名字（`q ↦ C.q \<S>`）【作者 2026-11-14、11-15】。
4. **说别的结构的 header 假设**，按书写先后：整条就是 `D K`、`K` 不是 `V \<S>` 的假设，把 D 的表复合上检查过的 `K`（6.9 的 H1.2），只并符号【作者 2026-11-21 05:37 UTC；标记计划 4.6】。
5. **体内对不带参数的体内实例的 `import_concept x`**，按 build position：`x` 的 concept 的表复合上 `C.x \<S>`，只并符号【作者 2026-11-14，A[7021]】。
6. **自己的声明**：字段（字段名是一条名字；带 mixfix 的另给一条符号；只有拥有类型的 concept 才有字段）；qualifier；体内的 definition 与 abbreviation（带不带 mixfix 都算，含包生成的常量）；体内的 `notation`；体内的实例名。

- 别的都不进表：拆出来的 fact 不进；合取里面的不进（`c: "comm_monoid \<S> ∧ finite carrier"` 什么都不带）；假设里面的前提不进；关系 fact（`\<S>.normal N`）不进。
  【标记计划 4.6："不做 destruction，不去找"，"只认整条假设"。
  合取支不认：作者 2026-12-03 08:06 UTC「此时我觉得是不是可以报警/报错 例如在 strict 模式下报错？」「然后按 (a) 走？」，(a) 是"合取里面的不认"；它撤回他 2026-11-23 02:56 UTC 对"说 `\<S>` 满足某个 concept 的合取支也算"的「赞同 (a)」】
- header 的一条假设是合取、而某个合取支整个是"concept 谓词作用到一个结构项"时：flex mode 下报警（照旧不给 notation），strict mode 下报错，提示把它单独写成一条假设。细则在标记计划 4.6。
- 名字只经第 1、2、6 类进来。第 4 类若也带名字，`carrier` 会有 `'a set` 与 `'a set set` 两条，`x ∈ carrier` 定不下 `x` 的类型；它的名字写成 `carrier⇘quotient N⇙`【作者 2026-11-21 05:37 UTC】。

#### 6.3.3 合并：一个 key 得到哪个条目

1. **自己的声明按 key 顶替。** 拥有类型的 concept 自己的条目，顶替它本来会拿到的同一个 key 的条目（名字相同；符号还要 pattern 相同），只对它自己的类型生效。
   refinement 只能新增 key：把它拿到的 key 绑到别的项，或给一个符号声明一个等于、或是拿到的 pattern 的实例的 pattern 而项不同，这条声明被拒绝（6.16）。
   【作者 2026-11-20 16:24 在会话 concept B 确认"X 自己的字段、definition、notation 仍然按 key 覆盖全部"；标记计划 6.1】
   例：`concept 'a M = "'a group" + act :: "nat ⇒ 'a ⇒ 'a" (infixl "*" 70)`：M 的表里有群的 `*` 和 `act` 两个 key；`x * y`（`x :: 'a`）是群的运算，`n * y`（`n :: nat`，`y :: 'a`）是 `act`。
2. **说 `\<S>` 的来源之间不排先后。** 设 T0 是 major parent 的结构项的类型（C 是 refinement 时就是它自己的类型），O 是拥有 T0 的 concept。
   - O 建好的表里有 key 名 `k`（任何 pattern）时：C 只从 T0 上的第 1、2 类来源拿 `k`；从上面的类型来的 `k` 的条目都被挡住，不论 pattern。
   - 否则：每个有 `k` 的第 1、2 类来源都贡献。
   - 贡献之间不排先后：项相同的算一条；同一个 key 有不同的项时都留着，经这张表读到这个 key 的每一处都在那里报歧义（6.16）。
   【标记计划 6.3、6.5，作者 2026-11-29「两个 concept 带进同一个符号时：接受声明，用到时报歧义并提示写 ⊑⇘div_monoid M⇙。是这样」；小组 `wf_181986a4-d2d` 报告第 4 节】
   【major parent 与 header 里说 `\<S>` 的假设带来同名的不同常量：作者 2026-12-12 04:54 UTC 在会话 B3 答「可以，报歧义，请讲下一条」；它取代 2026-11-20 次序（第 3 条所引）里这两类之间的先后，视图与其余的假设仍排在它们之后】
   例（作者的）：`definition (in comm_monoid) finprod` 与 `definition (in group) finprod` 都有。comm_group 的 O 是 group，group 有 `finprod`，所以 comm_group 的 `finprod` 是 `group.finprod \<S>`，`cm` 带来的 `comm_monoid.finprod (group.monoid \<S>)` 被挡住；两条 definition 谁先谁后都一样。group 没有 `finprod` 时，comm_group 的表里是 `cm` 带来的那条。
   例（不排先后）：`concept 'a C = "'a group" + assumes a: "comm_monoid \<S>" and b: "R2 \<S>"`（R2 是 `'a group` 上的 refinement），comm_monoid 与 R2 把 `k` 绑到不同的项，group 没有 `k`：C 的表里两条都在，C 的块里裸写 `k` 报歧义。
3. **第 3、4、5 类只补还没有的 key，它们之间先并的赢。** 先后是第 3 类、第 4 类、第 5 类，各自按自己的次序（从左到右、书写先后、build position）。不打 warning。
   【作者 A[7021]；A[3827]「赞同来自 nonmajor parent 的只在 key 尚不存在时登记」；2026-11-20 16:11 在会话 concept B 定的次序「最优先的是 the major parent 然后是 assumptions 中直接描述 \<S> 的，然后是视图，然后是其余的 assumptions」】
   两类的分别【自决，小组 `wf_3307468d-b55`】：说 `\<S>` 的两个来源意见不同，是**同一个结构**的同一个 key 有两个意思，是冲突，用到时报；
   说不同结构的两条假设（两个商群）带来同一个 key，是在两个结构之间取哪个作不写下标时的读法，与两个标记之间一样，先写的胜（标记计划 4.1）。
   例：ring 的 major parent 给出 `*` ↦ `monoid.mult (ring.monoid \<S>)`；视图 `add` 在同一个 key 上会给 `monoid.mult (group.monoid (ring.add \<S>))`。这个 key 已经有了，所以 ring 的表里 `*` 是乘法；加法写 `x *⇘add⇙ y`，或在体内用 `notation` 另给符号。贯穿的例子里 ring 就这样给了加法 `+`（6.2）。
   例：`concept 'a X = "'a group" + N M :: "'a set" + assumes q1: "group (quotient N)" and q2: "group (quotient M)"`：`'a set` 上的 `A * B` 读成 q1 的陪集乘法。
4. **重复**（同一个 key、同一个项）只留一条。例：`cring2 = "'a ring" + cm: "'a comm_monoid" where monoid = \<S>`（类型层把它读成 `monoid = ring.monoid \<S>`，类型设计 2.6；`where` 左边的写法照 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 3 节）：`cm` 的 `*` 复合、规范化之后就是 major parent 的那条。
5. **任何合并都不打 warning**；取而代之，交互模式下在有标记生效的命令处打印生效的符号列表（6.4"打印符号列表"）。
   【作者 2026-11-21 05:49 UTC「我建议这里的 warning 全都不打；而是在交互模式下，把此 concept/instance context 下生效的 notations 及其类型都打印出来」，10:41「赞同这个范围」（模板冲突的 warning 不在此列，保留，6.12）】
6. **第 4 类带来的一个后果**【作者 2026-11-21 05:40 UTC 接受：「赞同 (a)」，(a) 是"接受这个后果，规则不变"】：
   `concept 'a X = "'a group" + N :: "'a set" + assumes q: "group (quotient N)"` 里，X 的表有 `'a ⇒ 'a ⇒ 'a` 上的 `*` 与 `'a set ⇒ 'a set ⇒ 'a set` 上的 `*`，是同一个来源的两个 key。
   所以 X 的块里，元素类型没被别处定下的 `x * y` 有三个候选（X 自己的、`q` 带来的、`times`）；写 `x ∈ carrier` 或标类型。类型定不下来时最后怎样，见 6.7 的 E2"最后检查"。
7. **被永久遮蔽的条目**（只是优化，不改变任何读法）【作者 B[6780]：「表内如果发现一个 entry 的优先级已经被永久遮蔽了（在任何 pattern 上），那么可以作为优化直接删除此 entry」】：
   被第 2 条挡住的、照第 3 条没补进来的条目不存；类型自带的那一条，在某个位置上若有来源的条目的 pattern 以它为实例，可以从查表的缓存里去掉。因为冲突而留着的条目不能去掉。

#### 6.3.4 视图的视图

【作者 2026-11-14 认可】每张表完整地含全部祖先的条目，所以取一个视图的 concept 的表，就一步拿到它整条祖先链的符号，嵌套几层复合几次。
例：`concept 'a ordered_ring = "'a ring" + oadd: "'a ordered_group" where …`，表里有 `⊑ ↦ order.le (ordered_group.ord (ordered_ring.oadd \<S>))`。
`ord` 不是 ordered_ring 的 key；原型里写 `le⇘ord⇘oadd⇙⇙`。没有新机制。

#### 6.3.5 实例的表

- 在自己上下文（分册第 1 节）里定义过东西（definition、abbreviation、`notation`）的实例有一张表，条目以实例的 `for` 变量和宿主为参数（`foo ↦ group.sub.foo ?S ?H`）。按需创建，绝大多数实例没有。
  【作者 2026-11-15「这条赞同，接受；而且接受是最自然的对吗？」】
- 它用在形状对得上的结构项上：头是这个实例的常量，各参数实例化 `?S`、`?H`。比的是来源或下标所用的、复合之后的结构项（6.3.8），所以把 `group.sub G H` 按 monoid 读的标记够不着它。不看任何 fact。【标记计划 4.4 第 4 条】
- **实例的表只添 key**：实例的上下文里不能把结构的类型上已有意思的 key 绑到别的项，否则那条命令被拒绝（6.16）。在它对得上的结构上，实例的表与这个结构的 concept 的表合起来算一个来源。【标记计划 6.1 第 3 条】
  只在实例声明时查；concept 后来声明同名 key 时不查，撞了在用到时报歧义（11.2 第 11 条，作者 2026-12-08「可以」）。
  实例的表按写出来的结构项的形状查，不要它的类型，所以实例项上的标记在读它自己那条语句时就查得到实例的表。
  只经 major parent 的视图才有类型的结构也一样：条目照写出来的结构项写，视图由插入视图的那一步补上（6.6 的 R6.5）。
  例：`fixes G :: "'a ordered_group"`，`foo` 定义在 `context group.sub` 里，`foo⇘group.sub G H⇙` 读成 `group.sub.foo G H`，那一步再给 `G` 套上视图。【自决，Fable `ITEM4b.md` 第 4 节；没有运行过】
  标记的结构里有类型要推断的部分时，实例的表里的名字与 Isabelle 自己对同一个名字的读法可能都对得上，而那部分的类型定不下来：报 R6.4 的歧义（例在 R6.4）。
  例：`context group.sub begin definition inv … end` 被拒绝；`definition index …` 可以；`notation foo (infixl "⊚" 70)` 在 `⊚` 于 `'a group` 上没有意思时可以。
- **挂在同一个常量上的几张实例的表**（family 里不定义常量的成员，如 `int.comm_monoid` 用 `int.monoid`）：按实例上下文的查找链的先后试，第一张有这个 key 的表胜出，不比较任何项。
  查找链就是 fact 的那一条（`default_fact_qualifiers`；`CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节）：`context int.comm_monoid` 是 `[int.comm_monoid, int.monoid, comm_monoid, monoid, …]`，
  实例自己的限定名与它接续的成员在前，再接所声明的 concept 的查找链【作者 2026-11-12 07:47:03 UTC「没错，全局实例也可打开」；concept C 实现，2026-12-12 告知】。
  实例的表只在前面那一段，先后照它：`int.comm_monoid` 的在 `int.monoid` 的之前。
  【作者 2026-12-06「可以」；他指出短名本来就该照名字空间的做法：「现在的短名是通过我们在 name space 上的一个 feature 做到的对吗？……能把越新的 space 放在前面，于是优先使用新的 space 吗？」。它取代"这几张表要一致、否则拒绝"】
  例：`context int.monoid` 与 `context int.comm_monoid` 各定义一个 `foo`，两条都接受；前一个上下文里 `foo` 是 `int.monoid.foo`，后一个里是 `int.comm_monoid.foo`。
  上下文之外没有查找链：`foo⇘int.monoid⇙` 两张表都对得上，用到时报歧义（10.1"带下标、按类型读出两个意思"那种），写全名；打印时短写法读不回唯一的项，印全名（6.4"打印"读回去验）。
- 实例上下文之外，`index` 写成全名 `group.sub.index G K`、带下标的 `index⇘group.sub G K⇙`，或在 `group.sub G K` 是 implicit structure 的地方裸写。没有 dot 写法（6.5）。

#### 6.3.6 `import_concept` 与表

【作者 2026-11-14；A[7021] 原句「在 a concept context 下的所有 import_concept 操作都以原本的 term Net 为左操作数，被 imported 的 concept 的 term Net 为 right operand 去合并」】
- 导入 = facts 加 notation table。视图在 `concept` 声明时并（第 3 类）。
- 体内对不带参数的实例 `import_concept opp`：加第 5 类条目（只并符号，只补还没有的 key）；它的名字写 `carrier⇘opp⇙`（点号的设计：`opp.carrier`）。
- 带参数的 `import_concept sub` **不往表里加任何条目，只导 fact**【作者 2026-11-15】：不写下标的 `x * y` 没地方写 `H`；写 `x *⇘sub H⇙ y`、`carrier⇘sub H⇙`。
- 全局的 `import_concept int.group` **不往表里加条目**【作者 2026-11-15「赞同不加」】：全局的东西从来不是来源。
- E 区证明里的 `use_concept K: "C t"` 自己不给任何 notation；它的语句里写了标记时，标记管到块结束（标记计划 3.4）。

#### 6.3.7 一个位置上的来源（原"contextual notation table"）

"contextual notation table"原指"由带语句的命令或块设置一次、之后不变的来源列表"。那套做法已被标记取代，这个词不再用；下面说"这个位置上的来源列表"。

- **本质**：不写下标的符号或名字指哪个结构的运算，只由用户写出来的标记与所在块的结构决定。不看任何 concept fact，不做任何 destruction。（标记计划第 1 节。）
  例外是块外的 Isabelle 默认结构：已有库里被顶替的 indexed 常量作用在它上面，排在第 5 级之后、第 6 级之前（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）。
- **一条来源**：结构项 `K`，一个或几个 concept，以及它出自哪里（标记连同位置，或所在的块）。
  写在同一个结构项上、concept 的类型有同一个拥有者的几个标记是一条来源，位置是其中最靠前的那个；块自己的结构，项与拥有者都相同时也并进去（6.6 的 R1）。
  每个 concept 是它的标记点名的那个：`"K" :: "T"` 里写出来的类型名，或 `C K` 的谓词。所以 `'a comm_group` 给的是 comm_group 的表，虽然它只是 `'a group` 的缩写（标记计划 3.1）。
- **物理上的表只有各 concept 的 static notation table 与实例的表。** context 里存的是标记（标记计划 7.1 的槽）；一个位置上逻辑的表是对列表的两级查找，不物理拼出【作者 2026-11-14；2026-11-22 03:48 UTC「那么是否我们只用静态表就够了？甚至连优先级结构都不需要了？」】。
- **列表，靠前的在先**【标记计划 4.1；作者 2026-11-27「(a) 跟我们以前讨论的机制一样，左边的胜出」「先左边生效，然后可影响右边的」，2026-11-29「很好，赞同同一层按书写先后」】：
  （下面的"书写先后"照标记计划 4.1：带 `if` 的写法里是 Isabelle 读的次序，不是文本的次序。）
  1. 被 binder 限住范围、范围盖住这个位置的标记：范围靠里的在前，范围相同的按书写先后；
  2. 当前证明块里已经写下的标记，按书写先后；
  3. 正在读的这条语句里管整条语句的标记，按书写先后（语句头上的与引号里的算同一层）；命令的括号在命令自己读的项里算在这一层、排在最前，在它开的证明里是第 4 级（标记计划 3.3、7.3）；
     括号的结构项里的变量被 `fun`、`inductive` 给 clause 加的封闭绑住时，括号是第 1 级、范围是那条 clause，排在同一范围的标记之前（标记计划 3.3"级别"）；
  4. 外层的语句与块的标记，靠里的在前；
  5. 所在块自己的结构：X 的块里是 `(\<S>, X)`；`context int.group` 里是 `(int.group, group)`；
     体内实例的块里先是实例项、再是宿主：`context group.sub` 里是 `(group.sub \<S> H, group)` 与 `(\<S>, group)`，`context ring.units` 里是 `(ring.units \<S>, group)` 与 `(\<S>, ring)`。
     宿主的 concept 取自实例声明里的 `(in C)`，不看 fact。
     块的结构，项与拥有者都与某个标记相同时，并进那条来源（6.6 的 R1）。
     实例声明里写的标记不进它的块：全局带参数实例的参数不因此成为来源（标记计划 3.5 表下 `concept_instance` 一组）。
     【宿主也算：作者 2026-12-03 08:04 UTC「按你建议来」，标记计划 4.1】
     例：`context ring.units begin lemma "x ∈ carrier ⟹ x + y = y + x"`：`carrier` 是单位群的；`+` 单位群没有，读成环的加法；环自己的 `carrier` 写 `carrier⇘\<S>⇙`。
  - （不编号）Isabelle 的默认结构：Isabelle 结构列表的头，来自用户写的非 concept 类型上的 `(structure)` 或打开库里的 locale；它的条目是被顶替的 indexed 常量作用到它上（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）。块里没有。
  6. 列表之后，类型自带的那一条（6.3.8 第 3 步）。
  先写的标记影响后写的标记自己的结构项的读法，反过来不影响；语句的其余部分用它全部的标记读（6.6 的 R3）。
  例：`lemma fixes G K :: "'a group" assumes "group G ⟦structure⟧" shows "group K ⟦structure⟧ ⟹ (x::'a) * y = z"`：两个标记都管整条语句；
  两条 `*` 实例化之后是同一个 key，留先写的 `G` 的；写出来的 `'a` 排除了 `times`（6.4 的例），所以 `x * y` 是 `G` 的。
- **不是来源的**：没有标记的假设（`assumes "group G"`）、项里面的前提、上下文里的 fact、theorem、全局实例的 fact、证明里的 fact、带 schematic 变量的 fact。
  【作者 2026-11-14 对 theorem 与全局实例：否则一条 `concept_instance int: group` 会让所有 theory 的 `*` 多一个读法；其余随标记计划第 1 节】
- **证明里**只有写出来的标记添来源（`fix M assume "group M" (structure)`，标准写法；`fix M :: "'a group" (structure)`；带标记的 `presume`、`obtain`、`define`、`have`、`show`、`use_concept`；标记计划 3.5 表下）；不带标记的 `assume`、`obtain`、`case`、`note` 与证完的结果不添。
  同一个证明块里先写的标记在前，所以后写的标记不会改掉块里已经读得出的符号。
  【作者 2026-11-22 03:48 UTC「确认 (a) 确认证明里引入的新结构不进表」，理由 03:35「我最大的担心是改了证明语句的顺序后可能导致符号的解析发生变化」；2026-11-29「赞同 fix M assume "group M ⟦structure⟧"」为写出来的标记开了口子；标记计划 3.4、4.1】
- **多个 clause 的命令**不另立规则【作者 2026-11-22 03:48 UTC「好的，赞同」】：`where` 之后的括号管每个 clause；
  写在某个 clause 里的标记：结构项说到 Isabelle 给这个 clause 加的封闭所绑住的变量时只管那个 clause（标记计划 3.4"范围"）；否则管整条命令（每个 clause，含写在它前面的），与 `axiomatization` 相同（标记计划 3.3）。只要管一个 clause，用注解 `t ⟦structure: C K⟧`。
  例：`inductive R for G :: "'a group" where "group G ⟦structure⟧ ⟹ R x" | "R ((x::'a) * y)"`：`G` 是固定的，不被封闭，第二个 clause 里的 `*` 是 `G` 的。
  例：`fun f :: "'a group ⇒ 'a list ⇒ 'a" where (structure "G" :: "'a group") "f G (x # xs) = x * f G xs" | "f G [] = 𝟭"`，两个 clause 里的 `*` 与 `𝟭` 都是 `G` 的。
- **语句与它的证明**读得一样：管整条语句的标记，在 `lemma` 一族与证明里的语句上也管它的证明体；结构项提到被绑定变量的标记只管最靠里的那个 binder 的体（标记计划 3.4）。

#### 6.3.8 查一个 key `k`

1. 取这个位置的来源列表（6.3.7）。
2. 按列表的先后，对每条来源的结构项 `K` 与它的每个 concept `C`：取 C 的表里 key 名是 `k` 的条目，把 `\<S>` 换成 `K'`，pattern 按 `K'` 的类型实例化；再加 `K'` 对得上的每张实例的表里 `k` 的条目（挂在同一个常量上的几张之间照 6.3.5 取）。
   `K'` 的定法：`K` 的类型（R6.1 对结构项单独的推断给出）严格在 C 的类型之下时，`K'` 是 `K` 套上从 `K` 的类型到 **C 的类型**的那串 major parent 视图；
   否则就是写出来的 `K`，包括 R6.1 给不出 concept 类型时；缺的视图由 D 区之后自动插入视图的那一步插上（R6.5）。
   【标记计划第 12 节："把从 group 到 monoid 的那串视图复合到 `G` 上"；复合到 C 的类型（它的拥有者）为止而不是到 C 本身：自决，小组 `wf_3307468d-b55`，否则 C 是上面某个类型的 refinement 时没有可复合的】
   一条来源有几个 concept 时，它在 `k` 上的条目照 6.6 的 R1 并起来：拥有者的挡住 refinement 的；refinement 之间不排先后；一个 key 仍有两个项时，用到处报歧义。
   不同来源的条目，key 名相同、实例化之后的 type pattern 也相同的，只留靠前的来源的那条；名字与符号一样，pattern 不同的都留着，由类型挑（6.6 的 R4）。
   例：`fixes G :: "'a group"`，`structure "G" :: "_ monoid"`：`K'` 是 `group.monoid G`，`pow x n` 读成 `monoid.pow (group.monoid G) x n`，即使 group 另声明了自己的 `pow`：标记说了算。`structure "G" :: "_ comm_monoid"`：`K'` 也是 `group.monoid G`（comm_monoid 的类型是 `'a monoid`）。
   例：`lemma structure "G" :: "'a group" and "H" :: "'a group" shows "x * y ∈ carrier"`：`G` 的与 `H` 的 `*` 实例化之后是同一个 key，留 `G` 的；候选是 `monoid.mult (group.monoid G)` 与 `times`。
   （不编号）有 Isabelle 的默认结构 `D` 时（块外），再加登记表里 key 为 `k` 的被顶替的 indexed 常量作用到 `D` 上，结构类型与 `D` 的类型对得上的（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）。
3. 列表之后，加类型自带的那一条：符号是这个模板的原常量的集合（6.12 的 (4)）；名字是 Isabelle 在此处对这个短名的读法，读的时候当场问（6.1"名字类 trigger"后果第 3 条）。
   两种的类型 pattern 都在此处取 `Type_Infer_Context.const_type ctxt c`。
4. 候选之间怎样由类型挑、几个候选时怎样留占位、类型挑不出时怎样：6.4、6.6 的 R4、6.7。缓存：6.8 的 P1.6。

#### 6.3.9 按类型读

用在带下标的写法 `k⇘r⇙` 上：`r` 不是写成 `C K`（那时不转来，6.4 第一步 (c) 第 1 条），
并且 `r` 不是这里来源的结构项，或那几条来源都没有 key 名 `k` 的条目时（6.4 第一步 (c) 第 3 条，标记计划 4.4 第 3 条）。
形状对得上的实例的表的条目添在按类型读出的条目上，不先查（6.4 第一步 (c)；标记计划 4.4 第 4 条）。
所以 implicit structure 的标记所说的 concept 没有 `k` 时也按类型读（报错见 10.1"带下标、`K` 是 implicit structure……"）。
`r` 的类型不是 concept 类型时（HOL-Algebra 的 `('a, 'b) monoid_scheme`），候选是登记表里 key 为 `k`、结构类型对得上的被顶替的 indexed 常量作用到 `r` 上（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）；没有时照 10.1 的 "no concept with the type" 报错。
`r` 的类型是 concept 类型时，设它的拥有者是 O：
- O 建好的表里有 key 名 `k`：候选就是这些条目（各个 pattern）作用到 `r` 上；
  这个类型上的 refinement 自己声明的 `k` 改绑了它拿到的 O 的那条时（6.16 第 1 条：项不同，对符号还要 pattern 等于或是拿到的 pattern 的实例，都在 refinement 自己的类型参数上比），它们也是候选；两个都对得上出现处的类型时报歧义（10.1"带下标、按类型读出两个意思"），只有一个对得上时读成它。
  这只在 theory 合并之后发生，声明处的检查挡住了别的情形；不查的话，合并之后 `center⇘G⇙` 会悄悄从 comm_group 的换成 O 的【作者 2026-12-05「赞同」；"两个都对得上时"是收窄，Fable 决定 `concept_D_design_review_2026-12-11/fable_decisions/R2_4.md`，作者 2026-12-11「这不是挺好的吗？」】。
- 否则：这个类型上每个 refinement（含建在它的实例上的，如 `natm`）的表里 `k` 的条目，不排先后，带类型的项相同的给出同一个读法（6.7 的 E2）。
- 只有 `r` 自己的类型上的 concept 是候选；上面的类型上的 concept 要写出来才够得着：`order_of⇘fin_monoid G⇙`。
- "有 `k`"说的是建好的表：从来源拿到的条目也算。所以 `'a group` 上一个经 `cm: "comm_monoid \<S>"` 拿到 `finprod` 的 refinement 算有 `finprod`；group 自己没有 `finprod` 时，普通的群上 `finprod⇘G⇙` 读到它的那条。
- 符号在这里按 key 名：O 有某个 pattern 的 `k` 时，refinement 在另一个 pattern 上新增的 `k` 按类型读不到（用标记或 `k⇘C r⇙`）。
  名字：声明处的检查按名字比，所以合并之后 refinement 自己那条不同的条目不论类型都是候选；候选之间名字与符号一样照 E2 按类型挑：类型对不上的退出，剩一个就读它，剩两个而项不同就是歧义。
- 这就是 6.3.3 第 2 条的那条先后，所以一个 concept 的表与按类型的读法不会给出两个不同的项；按类型读只可能在表读得出的地方报错。【标记计划 6.3】
- `r` 的类型在类型推断之前还不知道时，候选是每个 concept 类型上 `k` 的意思，由引擎来定（6.6 的 R2）。
- 例：`finprod⇘G⇙`，`G :: 'a group` 或 `'a comm_group`：没有标记，或 `G` 上的标记点名 monoid、group、comm_group 时，是 `group.finprod G`
  （6.3.3 第 2 条作者的例子：comm_monoid 与 group 各声明 `finprod`，monoid 没有。标记点名 monoid 时它的表里没有 `finprod`，转来按类型读；group 的标记直接给出它；comm_group 的表里 `finprod` 就是 group 的那条）；
  标记点名 comm_monoid 时是 `comm_monoid.finprod (group.monoid G)`（6.4 第一步 (c) 第 2 条）。
  `x ⊑⇘M⇙ y`，`M :: 'a monoid`，div_monoid 与 suffix_monoid 各经一个全由 `where` 给出的视图带来 `⊑`：报歧义，提示写 `⊑⇘div_monoid M⇙` 或 `⊑⇘suffix_monoid M⇙`【作者 2026-11-29】。
  `G_act` 是 `'a group` 上的 refinement，新增 `*` 于 `'b ⇒ 'a ⇒ 'a`：普通的群上 `x *⇘G⇙ y` 读成群的 `*`。
- 代价（接受）：想要 refinement 的条目的人拿到的是拥有者的，要写标记或 `k⇘C r⇙`；拥有者后来声明了 `k` 时，读法悄悄移到它那里（拥有者接手）；把 `r` 的类型写成 `'a comm_group` 不改变按类型的读法，点名 comm_group 的标记才改变。

#### 6.3.10 不再有 priority

先后只有一种：来源列表里的先后，类型自带的那一条排最后【作者 2026-11-22】。此前的五级 priority 与 dynamic notation table 都不再有。
列表里的位置在两种情形起作用：key 重合（名字相同、实例化之后 pattern 相同）时留靠前的那条；类型已定、而几条来源各有条目匹配它时，取最靠前的那条来源（6.6 的 R4）。
类型能分开的由类型分；类型定不下来时不按先后兜底，报错（6.7 的 E2"最后检查"）【作者 2026-11-09；A[8179]】。
读入与打印用同一张列表，所以打印判定的"读回来会选中的那个"与读入实际选的是同一个。

### 6.4 解析算法（读入与打印）

【三步的方案：作者 2026-11-09；带下标的写法不看 fact：作者 2026-11-29；各条照现行设计重述：自决，小组 `wf_3307468d-b55`，裁定 `concept_D_notation_rewrite_team_2026-12-03/RULING_R.md`（读入）与 `RULING_P.md`（打印）】

**本质**：不写结构的符号或名字，读成这个位置的来源提供的某个条目，没有就读成类型自带的那一条；写了 `k⇩∅` 的，只读成类型自带的那一条；写了结构的 `k⇘r⇙`，读成 `r` 被写明或被标记的那个 concept 的条目，没有就按 `r` 的类型读。
stage −200 之后还剩几个候选的地方，由类型在类型推断里挑；类型挑不出的，最后检查时报错。不看任何 concept fact，不做任何 destruction。

**用到的数据**
- 模板登记表与名字 key 表（6.1）。
- 各 concept 的 static notation table 与实例的表（6.3）。
- 这个位置的来源列表（6.3.7），之后是类型自带的那一条。
- 类型层的两个函数："一个类型的拥有者"与"两个 concept 之间的那串视图"。D 区的读入不用自动插入视图的那一步对这一批算出的任何东西。
  D 区在类型推断之前知道一个结构属于哪个 concept，只靠一个判断：R6.1 对结构项单独的推断（声明的变量、常量、项里写的类型，以及由它们组成的复合项）。
  没有声明类型的变量在 −200 没有 concept，不论这一批别处要它是什么：按类型读时由语句的引擎给它定类型（R2.3），它的视图由 D 区之后的那一步插上（R6.5）。
  理由：那一步给一个变量的是位置直接要的最具体的 concept；开着 coercion 时，这可能是引擎给它的类型的拥有者的严格祖先，而表不能由祖先来挑（6.3.9）。
  【Fable 决定 `concept_D_design_review_2026-12-11/fable_decisions/PASS_BEFORE_D.md`（作者令交 Fable 决定）；"在每种读法里都一样才在 −200 定"：小组 `concept_D_coercion_rebase_team_2026-12-10/RULING.md` Q3；代价见"代价"，两条都已签收】
- 占位旁表（下文），只活在一次检查里。

**parse 阶段**（6.1）：`x * y` 读成 `_infix_star x _concept_noindex y`，`x *⇘r⇙ y` 读成 `_infix_star x (_concept_index r) y`，`x *⇩∅ y` 读成 `_infix_star x _concept_original y`；
模板的 parse translation 把它们换成触发形状 `Pure.concept_notation $ Abs (key, dummyT, 体) $ 参数…`（体是 `Bound 0`、记号 `concept_original`，或写出来的 `r`）；
`decode_term` 的钩子对名字 key 表里的、不是 fixed 变量、不带点的裸名字做同样的事；`carrier⇘r⇙` 出自 `_concept_name_index`。点号写法只是设计。
`inv⇩∅` 是 `_context_const` 的产生式，与 `CONST inv` 一样在 parse 阶段读完，不产出触发形状（下文"名字的带下标写法"）。
三处产出的触发形状都带着用户写的位置：位置约束包在 `Pure.concept_notation $ Abs (…)` 外面，参数在它外面（下文"位置的约定"）。

**第一步，stage −200**（在 HOL coercion 的 −100 之前；作者批 −200）
D 区的读入是 D 区在 stage −200 的那一个 term check 里的一个动作。这个 check 用 `Syntax_Phases.marks_term_check` 登记：它包着 `term_check'`，能把改过的 context 一并交回（占位旁表靠它传到后面），每次检查只跑一次。
check 里的次序：先把整批项里的合成名展开成那一串视图（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.2，因为 D 区按写法比较结构项）；把 binder 上写的类型抄进类型槽；**D 区读标记、下标与记号**；在 D 区的输出上算各变量的 concept（占位旁表里的候选也算）；插入 major parent 的视图（写进占位旁表的候选也走，6.6 的 R6.5）。
不做规格 3.4 的 A1（D 区之前的那一遍），A2 的第一条也不做；A3 是唯一的一张表（"用到的数据"第 4 条）。
D 区的动作里先读标记，按书写先后：每个标记的结构项用来源列表里排在它前面的部分来读（写在它前面、范围盖住它的标记，外层的标记，块的结构），
然后按读出来的结构项定它的范围（6.6 的 R3；标记计划 3.4、7.1）。再从里往外读每个触发形状。
对一个触发形状 `Pure.concept_notation $ Abs (k, _, b) $ a1 … am`（它的位置怎样读、标记何时报，见下文"位置的约定"）：

(a) `b` 是 `Bound 0`：没有写结构；`b` 是记号 `concept_original`：写的是 `k⇩∅`；否则结构是 `r = Term.incr_boundvars ~1 b`。
   **写的是 `k⇩∅`**（只有符号到这里，名字的在 parse 阶段已读完）：候选只有类型自带的那一条，即这个模板 key 在模板登记表里的原常量，每个照 6.1 取 `Type_Infer_Context.const_type ctxt c` 作 pattern。
   不看任何来源、块的结构、Isabelle 的默认结构（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）与实例的表；它就是 (b) 里类型自带的那一条，两处用同一个函数算。之后照 (d)，不另立规则：
   一个原常量当场代入，对不上类型的是 Isabelle 自己的类型错误（与写 `plus x y` 时一样）；几个原常量成为占位，由类型定（6.7 的 E2），最后检查的报错是 10.1 那几句的 `k⇩∅` 变体。
   6.11 的 `Trueprop e` 规则照样作用；没有标记的或块的结构，6.6 的 R6 在这里没有对象。

(b) **没有写结构**：照 6.3.8 查 `k`。候选是各条来源在 `k` 上的条目（一个结构上的几个 concept 怎样并，6.6 的 R1），再加类型自带的那一条。
   例：group 的块里，`x * y` 的候选依次是 `monoid.mult (group.monoid \<S>)`（来自块）与 `times`。

(c) **写了结构 `k⇘r⇙`**：先读 `r` 里面的触发形状；−200 之后 `r` 里还有占位的，见 6.6 的 R5。然后【标记计划 4.4；作者 2026-11-29】：
   1. `r` 是 `C K`（concept 谓词作用到一个项）：`C` 在 `K` 上的条目（6.6 的 R1），加复合之后的结构项对得上的实例的表里的（R1 第 3 步）。`K` 被约束到 `C` 的类型。
      某张表里有个名字恰与 `C` 的谓词同名时，把 `r` 按那个名字读也是一个候选，由类型定。
      这些里面都没有 key 名 `k` 时报错，说 `C` 不提供 `k`；不转去按类型读【自决，小组 `wf_3307468d-b55`：`k⇘C K⇙` 是歧义的报错叫用户写来点名 concept 的写法，转去按类型读会读成他没有写的 concept；文案在 10.1"`k⇘C K⇙` 而 `C` 不提供 `k`"】。
      例：`x ⊙⇘comm_group G⇙ y` 读成 `comm_group.cmult G x y`，不管别处对 `G` 知道什么。
   2. `r` 与这个位置的某条或某几条来源写出来的结构项相同（比法见 R1）：候选就是不写结构时从这几条来源得到的那些，先后照旧，不含类型自带的那一条；加 `r` 对得上的实例的表里的。
      例：`structure "G" :: "_ comm_group"` 之下，`x ⊙⇘G⇙ y` 读成 `comm_group.cmult G x y`。
   3. `r` 不是这里来源的结构项，或那几条来源都没有 key 名 `k`：按 `r` 的类型读（6.3.9；6.6 的 R2），加 `r` 对得上的实例的表里的条目。
      例：`context group.sub begin definition idx … end` 之后，`idx⇘group.sub G H⇙` 读成 `group.sub.idx G H`（按类型读，group 的表里没有这个 key）。
   - 第 1 至 3 条里实例的表是同一条规则【Fable agent 定，作者交给它决定，2026-12-08；11.2 第 11 条】：实例的条目添到结构原有的条目上（第 1 条是 `C` 的，第 2 条是来源的，第 3 条是按类型的），不排在前面，也不漏掉；两个不同的项是歧义。
     "实例的表只添 key"成立时，实例的条目在那个结构上碰不到同一个 key 下的另一个项，不会因它出歧义。写成一个函数，读入与打印都调它（11.2 第 11 条）。
   - 类型分不开的两个意思，最后检查时报错，报错的候选行印成该写的 `k⇘C r⇙`（10.1"带下标、按类型读出两个意思"）。

(d) **结果**：没有候选，当场报错：不写结构的报 10.1"没有写结构、没有任何候选"，`k⇩∅` 报 10.1 的 `"⊗⇩∅"` 那句。
   只有一个候选（或几个候选的带类型的项都相同），并且它把这个出现处写的每一段恰好用一次：把触发形状换成候选作用到这些段上，β 化简；标记的与块的结构怎样放进去见 R6。否则换成占位（下文）。
   写的各段是各个操作数，写了结构时还有下标的结构 `r`（`k⇘C K⇙` 时是 `K`）。
   候选丢掉某一段、用它几次、或把 `r` 拆开（实例的表的条目）时，即使只有一个候选也写成占位：写下的每一段因此都在写下的地方推断一次，之后才丢掉或复制，与引擎定的出现处一样。
   【自决，Fable `concept_D_node_plan_review_2026-12-10/FABLE_DECISION.md` 3.1，`concept_D_node_interface_decision_2026-12-10/ITEM4b.md` 第 5 节、`DECISION.md` 第 3 节第 2 条】
   当场换掉的是位置约束里面的 `Pure.concept_notation $ Abs (…)`，位置约束留着（下文"位置的约定"）。

(e) **另外的要求**：参数可以多于模板的槽位（反引用类的翻译会在外面多接参数），照接。这个 check 对自己的输出原样返回（AOT 对同一个 pre-term 检查两次；stage 的循环在一个 check 改动了这一批之后会重跑它）：不留触发形状，占位不再处理，插入视图的那一步重复做结果不变。
   `Trueprop e` 里 `e` 的头是触发形状时照 6.11 读。

**占位**【思路"直接增加 index、取得全新的名字空间"是作者的（B[8063]），具体做法他交 concept D 自决（B[8097]）】
- 形状：`Var (("_concept_placeholder", i), T) $ a1 … am`；写了结构时下标的结构在前：`Var (…) $ r $ a1 … am`。位置约束包在 `Var (…)` 外面。
  参数就是这个出现处写的各段（census 之后，候选里提到的外层绑定变量也作参数，6.7 的 E1 (c) 第 7 条），由语句的引擎在写下的地方给它们定类型；标记的与块的结构不是这里写的，写在候选里（6.6 的 R6.2）。
- `i` 在**整批项**上取 `Term.maxidx_of_term` 的最大值加一，跨项逐个出现处递增（stage 0 的 `prepare` 对整批共用变量表，`type_infer_context.ML:299-301`，两个项各算一次会把两个占位当成同一个变量）。
- `T` 是这个出现处全部候选的类型的 anti-unifier（6.7 的 E2）【作者 A[7643]「在 type checking 的极早期，用 anti unification 确认每个出现的 notation constant 的最大公倍数类型」】，
  其中新的类型变量写成推断参数 `Type_Infer.param i (名, sort)`（`type_infer.ML:41`），所以每个出现处各有一套；stage 0 自己的参数从 `param_maxidx_of ts + 1` 起，不撞。
- 占位旁表按 indexname 记：候选连同记下的 type pattern 与先后（E2）；每个候选出自哪条来源；写了结构的，第一个参数是 `r`；R5 的占位还记着它在等 `r` 里的哪些占位，以及 kind 每次重算候选要用的 key 与这个位置的来源；它是不是某个 `Trueprop e` 的整个 `e`（6.11）；位置（−200 读出的；位置约束被别的翻译去掉了的出现处是空的）；
  用户写的 notation：三种写法里是哪一种（不带下标、`k⇩∅`、写了结构），写了结构的连同结构项。读入的每一支都填它；报错的首行与检查当中印出的占位（6.8 的 P1.7）都照它印，`k⇩∅` 印回 `k⇩∅`。
- node kind 的 `recognize` 只认旁表里记着的占位，按 indexname 认，不按名字、也不按类型里的参数（AutoCorres2 会自造 `("_p", 0)` 的 `Var`；coercion 的推断会给类型参数改名）。
- 对自动插入视图的那一步，占位是一个"类型写在文本里"的头：它的类型就是记下的类型，某个参数位置的类型有拥有者时，它在那个位置要那个 concept（规格 3.3）。

**第二步，在类型推断里**：每个占位是 deferred node 接口的一个 node，照 6.7 的 E2 定；不开 coercion 时由 stage 0 来跑，开着时由新引擎来跑（6.7 的 E1 (c)）。
deferred node 接口是 feature coercion 加进 Pure 的通用接口（`contrib/coercion/ai-artifacts/COERCION_PLAN.md` 第 11 节）：类型推断中途按类型问登记了的 node kind，kind 答"定下（一个项）""细化（一个类型）""等"。
新引擎、node、node kind、final round、last check、E7 照那份计划的第 0 节；written parameter 与 `inst` 照它的 11.2。
本文件说的"最后检查"是 final round 之后 kind 的 `report`，"最后核对"是 last check。

**第三步，最后检查**：仍未决定的占位一律**报错**，不按先后兜底【作者 2026-11-09】；每个占位各报一段，带位置，文案见 10.1 与 10.2。细则在 6.7 的 E2。
后果【作者接受】：借用 stock 符号（`+`、`*`）的 concept 的块里，元素类型没被别处定下的语句要标注，因为原常量永远是竞争候选；用自己符号（`⊗`）的不受影响。
要选原常量，除了标类型，也可以写 `x +⇩∅ y`；要选来源的，标类型，或写结构 `x +⇘\<S>⇙ y`。"类型未定"那句的末行不提 `⇩∅`，照旧叫用户标类型：标类型对每个候选都管用（10.1）。
类型定不下来时先后不起作用：两个标记 `G`、`K` 都提供 `⊗` 而 `x ⊗ y` 读成 `G` 的，只能是因为 key 重合（两者同类型，留靠前的）或类型排除了 `K` 的
【作者 A[8179]，对「"G 胜"不是一条规则，是合并或类型的结果」答「没错」】。类型已定而两条来源的条目都匹配时取靠前的来源，是 6.6 的 R4。

**例**
- 一个标记：`lemma fixes G :: "'a group" (structure) shows "(x::'a) * y = y * x"`。每个 `*` 的候选是 `monoid.mult (group.monoid G)`（pattern `'a ⇒ 'a ⇒ 'a`）与 `times`（`?'c::times ⇒ ?'c ⇒ ?'c`）。
  写出来的 `'a` 是默认 sort `type` 的类型变量，`times` 对不上；读成 `monoid.mult (group.monoid G) x y`。
- 没有标记、写了结构：`lemma fixes G :: "'a group" shows "x *⇘G⇙ y = y *⇘G⇙ x"`。`G` 不是来源，没有实例的表；按类型读，`'a group` 的拥有者是 group，它的表里有 `*`：一个候选，`monoid.mult (group.monoid G) x y`。
- 标记之下的名字：`structure "G" :: "_ group"`，文本 `carrier`：一个候选，`monoid.carrier (group.monoid G)`。
- 实例常量作结构：`x *⇘group.sub G H⇙ y`，`G :: 'a group`：`group.sub G H` 的类型是声明了的，读成 `monoid.mult (group.monoid (group.sub G H)) x y`。

**不再有的**：parent 规则不参与读入（关系谓词不是 concept fact，不贡献候选）；concept fact 也不参与。

**代价**：没有搜索，每个出现处决定一次不反悔，代价相加。多数出现处在第一步就决定：一个标记之下、一个块里，来源唯一；带下标而结构自己的类型在 −200 已知的（声明的、写出来的、常量的），只读一个拥有者的表。
没有声明类型、也没有标记的结构变量上的下标，每个出现处是一个 node，即使语句别处说了它是什么（E3 量这一族）；用户要省这个时间，就声明类型或写标记、括号。
【作者 2026-12-12 09:01 UTC「签收」；具体的数随 E3 再报他定门槛】
那里操作数类型不对时，报的是 10.1 的"没有候选对得上"，不是 Isabelle 的合一错误。【作者 2026-12-11 12:06 UTC「签收第 1 种」】
【以上两条：Fable 决定 `PASS_BEFORE_D.md`】
有占位的一批只推断一次（不开 coercion 时整批经 `Deferred_Node.infer_types`）；每次 `examine` 一次查表加几次小的类型合一，类型或标记变了才再问。
开着 coercion 时，一个 node 要等它的操作数的类型定下才被问，所以带着未解的子类型约束的结构参数会推迟它的 node。
没有触发形状的文本在 D 区的读入上不花任何东西（那一步的提前返回见标记计划 12.1）。concept 的开销没有量过，由 E3 量；作参照，dot_syntax 在这个接口上超出 1.2 倍的四种常见写法：按测试写法量得 1.13 到 1.53 倍，按真实点写法估算 1.39 到 1.74 倍（coercion 计划第 1 节第 15 条）。

**名字类 key**【作者 2026-11-14】：与符号同一机制，裸短名在 `decode_term` 里变成同一种触发形状（6.1），−200 一视同仁。"拦截未 fix 的 `Free`"的旧提案作废（用户一旦自己定义了同名常量，拦截就失效，作者 2026-11-14 否决）。

**名字的带下标写法 `carrier⇘K⇙`**
【采纳：作者 2026-11-22 08:03 UTC「如果我们对一般的短名引入 `carrier⇘G⇙` 这种记号呢？」，08:10 UTC「采纳，然后 run Opus agent team 讨论一下看看会不会有问题」；
细则：自决，评审 `wf_8799c70f-be1`，报告 `concept_D_name_subscript_review_2026-11-22.md`】

本质：名字和符号一样有写明结构的写法。`carrier` 是块自己的结构或某个 implicit structure 的，`carrier⇘K⇙` 是 `K` 的；有没有下标从写法上就分开了，不靠类型挑，裸写的名字的候选不变。

- **适用于全部名字类 key**：字段、体内 definition、视图的 qualifier、实例名，以及实例上下文里定义的名字。
  例（`K :: 'a group`）：`inv⇘K⇙ x` 读成 `group.inv K x`；`sub⇘K⇙ H` 读成 `group.sub K H`；`carrier⇘K⇙` 读成 `monoid.carrier (group.monoid K)`；可以嵌套，`carrier⇘sub⇘K⇙ H⇙`。
  `O :: 'a ordered_group` 时 `ord⇘O⇙` 读成 `ordered_group.ord O`。视图自己的字段名不并进表（6.3），所以写 `le⇘ord⇘O⇙⇙ x y`；`le⇘O⇙` 报错。
  实例上下文里定义的名字：`context group.sub begin definition foo … end` 之后，`foo⇘sub⇘G⇙ H⇙` 读成 `group.sub.foo G H`；块外的另一种写法是全名（分册第 1 节）。
- **文法**：session `Concept` 的基础 theory 里一条普通的 `syntax` 声明，放在一个 `open_bundle` 里：

  ```
  open_bundle concept_name_subscript_syntax
  begin
  syntax "_concept_name_index" :: "id_position ⇒ logic ⇒ logic"  ("_⇘_⇙" [1000, 0] 1000)
  syntax "_context_const" :: "id_position ⇒ logic"  ("(‹unbreakable notation=‹index››_⇩∅)" [1000] 1000)
  syntax "_context_const" :: "id_position ⇒ aprop"  ("(‹unbreakable notation=‹index››_⇩∅)" [1000] 1000)
  end
  ```

  - 不改 Pure，不改解析器。
  - 参数类别用 `id_position` 而不是 `id`：`id` 会把名字的位置丢掉，报错与 PIDE 的标记都做不出来（`syntax_phases.ML:177-180、208-209`；`_position :: id ⇒ id_position`，`pure_thy.ML:183`）。
  - 产生式的 block 照 stock 的 `_index` 带 `unbreakable` 与 `notation` 属性（`pure_thy.ML:175`）。
  - bundle 的名字照 stock 的 `let_syntax`、`update_syntax`（`HOL.thy:243`、`Fun.thy:845`）的叫法。
- **parse translation**（标准接口）：收到 `[_constrain $ Free (a, _) $ pos, r]`。
  也收 `[Free (a, _), r]`，当作没有位置：别的 AST 翻译用 `Ast.strip_positions` 去掉过位置时就是这样（如 Simpl 的 `´(carrier⇘K⇙ …)`）。
  这是 Isabelle 自己"位置约束可有可无"的做法（`constify_ast_tr`，`syntax_trans.ML:90-93`；`numeral_tr`，`HOL/Num.thy:311-315`）【自决，补查 `concept_D_head_constraint_spotcheck_2026-12-06/REPORT.md` §5】。
  - `a` 在名字 key 表里：返回 `_constrain $ (Pure.concept_notation $ Abs (a, dummyT, r)) $ pos`，即带下标的触发形状，key 是这个名字，体是结构项 `r`；后面跟的参数是普通的应用。
  - `a` 不在名字 key 表里：在 `pos` 报错（文案 10.1"下标前面的标识符不是名字类 key"，作者给的写法），**只报错、不返回别的项**。与别的库的文法重叠时，正是这个报错让读法保持唯一。
  - 判定只有"在不在名字 key 表里"这一条。`⇘` 前面的标识符总是读作名字类 key，同名的固定变量、绑定变量都不影响（`ast_to_term` 先翻译参数再翻译头，`syntax_phases.ML:240-251`）。
  - 下标前写限定名（`group.carrier⇘G⇙`）对不上 `id_position` 那条产生式，是 Isabelle 自己的语法错误。
- **`inv⇩∅` 照 `CONST` 读**【作者 2026-12-09 10:35:07 UTC「同意照 CONST 读，保留 inv⇘⇙」（当时的写法）；产生式：自决，评审 `concept_D_empty_subscript_review_2026-12-09/rereview/RULING.md` (b)-1】：
  - 它是 Pure 的语法常量 `_context_const` 的又两条产生式（上面 bundle 里的后两条）。`CONST` 本身就是这个常量的四条产生式（`pure_thy.ML:190-197`），Isabelle 按产生式的常量名找翻译（`syntax_phases.ML:219-231`），
    所以 `inv⇩∅` 与 `CONST inv` 由同一个 stock 函数 `const_ast_tr` 读（:870-885），读法一样由构造保证：读成此处这个短名所指的常量（`check_const {proper = true, strict = false}`），报同样的标记与错误，此处没有这个名字的常量时也报同样的错。D 区不写这一段的 ML。
  - 不查名字 key 表，不产出触发形状，−200 没有名字的 `k⇩∅` 那一支。同名的变量不影响，fixed 的、λ 绑定的都一样，与 `⇘` 前面的标识符的规则一致；这是 6.1"名字类 trigger"后果第 3 条的放宽。
  - 照 `CONST` 的 `id_position` 那一对（`pure_thy.ML:190-193`）：一条在普通项的位置，一条在 prop 的位置（没有后一条时 `PROP QQ⇩∅` 读不出）。不加 `longid_position` 那一对：限定名本来就不需要说"类型自带的"。
  - 先例：一个 bundle 给 Pure 的语法常量加产生式，`Pure.thy:1610-1617` 的 `constrain_space_syntax`。用户 `unbundle no concept_name_subscript_syntax` 之后，名字的两种带下标的写法一起没有，Pure 自己的 `CONST` 照常。
  - 打印不用它：`_context_const` 不出现在任何打印的翻译里；名字照旧印限定名（下文"打印"第 4 步）【concept D 自决，维持作者 2026-11-22 在限定名与 `CONST inv f` 之间选的限定名】。
- **位置的约定**（裸名字的钩子、这个 parse translation、模板的 parse translation 三处一致）：位置约束直接包在 `Pure.concept_notation $ Abs (k, _, b)` 外面，参数在它外面。
  【自决，小组 `concept_D_trigger_positions_team_2026-12-05/RULING.md`；Pure 一侧见 6.1"Pure 侧的改动"】
  - **读**：到 stage −200 时，位置约束是 `_type_constraint_`，类型 `U ⇒ U`，`U` 是推断参数（用户写不出推断参数，`type_infer.ML:30`）。
    位置用 6.1"Pure 侧的改动"第 3 条的函数由 `U` 查出，记进占位旁表的"位置"。用户自己写的类型约束（`(inv :: …)`）在位置约束外面，不受影响。
    别的翻译把位置约束去掉了的触发形状没有位置：不报标记，`⌂` 不印（stock 的标识符在那样的构造里同样丢掉位置）。
  - **留着**：−200 只换位置约束里面的东西（选中的条目连同放进去的结构项，或占位的 `Var (…)`），不剥位置约束。
    语句的引擎照常读位置约束（stock 的推断去掉它，`type_infer.ML:96`；新引擎把它的参数当等式读），并在那个位置报 typing（`syntax_phases.ML:996-1001`），所以悬停看到的是这个符号或名字的类型，模板的符号也一样。
    剥掉的话，那个推断参数不再连着任何东西，悬停看到的是一个未定的类型变量。
    引擎在定下之前就连同位置约束走过占位的头，所以引擎定的出现处悬停也照常；所选的项里不写位置约束。写了结构的占位，悬停看到的类型带着结构那一位（`'a group ⇒ 'a set`），当场定的看到 `'a set`。
  - **条目是 λ**：先 η 收缩；仍是对操作数的 λ 时（少见，6.1"没有带点的名字类 key"），当场 β 化简，位置约束包在化简出来的应用外面，悬停看到的是这个应用的类型。
    不把 redex 留给 stage 0：pattern 模式下 stage 0 不做 β 化简（`Isar/proof_context.ML:711-722`）。
    λ 没有把每个操作数恰好用一次时（丢掉某个，或用几次，如 `notation "λx. x * x" ("_⇧2")`），从不当场化简，照上文第一步 (d) 写成占位。
  - **标记**：一个出现处定下来时，在它的每个位置上报位置约束所包的那个项的头常量的 entity 标记（是 `Const` 才报；标记取自 `markup_const`）。
    标记与 Isabelle 的 typing 一起、在整个检查的各个 stage 都成功之后发出（`check_terms`，coercion 计划 11.6），D 区自己不发：
    −200 当场定的，经 `Syntax_Phases.add_term_check_reports` 交给 `check_terms`；引擎定下的，由 node kind 的 `decided` 交回（6.7 的 E1 (b)）。`examine` 不报（它没有副作用，又可能在尝试与副本上被调）。
    选中的是名字的"类型自带的那一条"时，报 `check_const` 带着位置交回的 stock 自己的报告（6.1"名字类 trigger"后果第 3 条）；被顶替的 stock 符号选中原常量时，报的与 stock 今天报的相同。
    报告由 `Term_Position.store_reports` 做出（各定界符保留 stock 的 `syntax` 标志，`term_position.ML:40-46`）；报告打开、context 可见时才发出。
  - **报错**：`⌂` 是记下的位置里（按文本先后）第一个的 `Position.here`，与 10.1 的约定一致；标记仍报在每个记下的位置上。最后检查按同一个位置给各段排序。【评审 `concept_D_marks_positions_review_2026-12-06` S14】−200 之后才报的错（最后检查）从旁表取位置，因为那时位置约束可能已经被 −100 去掉。
  - **测试**：报错里的位置在批构建里测；标记与悬停要 PIDE（`Context_Position.reports_enabled0` 要 `pide_reports`，`context_position.ML:66`），用 Isabelle-MCP 的 hover 实测，不从源码推断。
- **读法**：与符号的写了结构的写法相同，key 是名字，结构是 `r`（上文第一步 (c)；标记计划 4.4）。
- **代价与限制**：
  - 字段作函数值用时没有短的写法：`map (λK. carrier⇘K⇙) Ks`，或写 selector 的全名。HOL-Algebra 那种 `carrier K`（字段作用到 concept 的结构上）不支持；导入了 HOL-Algebra 时，没有来源的地方裸写的 `carrier K` 读成 HOL-Algebra 的 selector（6.1 后果第 3 条）。
    "把字段的 selector 也登记成字段名的最后一个候选，使 `carrier K` 能写"这个做法撤掉了
    【作者 2026-11-22 08:35 UTC「确认"selector 作字段名的候选"（让 carrier K 也能写）撤掉，由带下标的写法取代」】；
    它的评审报告 `concept_D_selector_candidate_review_2026-11-22.md` 留档，将来若重提，从它的第 6 节接着做。
  - 与已有记号重叠，见本节末。
- 探针实测到的（stock 的 HOL，`Name_Subscript_Probe.thy`；参数类别当时用的是 `id`，临时翻译成一个占位常量）：
  `carrier⇘G⇙`、`x ∈ carrier⇘G⇙`、`inv⇘K⇙ (inv⇘K⇙ x) = x`、`sub⇘G⇙ H`、`carrier⇘sub⇘G⇙ H⇙` 都只有一种读法，没有歧义警告；`x⇩1 + y⇩2` 不受影响；`(f x)⇘G⇙` 是语法错误。
  parse translation、读法与打印的测试在 dev session 里（`Explicit_Test` 等）。

**打印**【流程：作者 2026-11-15「好的，赞同你上面给出的流程」；带下标的不再要求有 concept fact：作者 2026-11-29；标"自决"的是他交给 concept D 的实现细节（「具体实现上的优化我交给你，相信你了」）；照现行设计重述：小组 `wf_3307468d-b55`，`RULING_P.md`】

本质：一个运算印成"读回来正好是它"的最短的 notation；没有这样的 notation 时按名字印，哪些 major parent 的视图露出来由隐藏视图的那一步定（标记计划 12.1"打印"）。
打印对"印出来的写法是什么意思"没有自己的规则：它做的每个判断都调读入的函数（6.8"原则"）。

**保证**
- G1【作者】：一切多态变量和常量的类型都正确标注时，D 区印出的一个 notation 读回来就是它所出自的那个运算，不会是另一个候选。
  在它之上是作者的准则：「打印出来的不一定可以被解析，但绝对不能被解析成另一个不同的 term」。
  他分两次收窄到上面这一句：因为 stock 的 Isabelle 自己就会丢掉多态常量的类型实例（`length ([] :: nat list) = 0` 印成 `length [] = 0`），「应该保证的是窄一点的一条：一个 notation 读回来不会被解析成另一个候选」；
  接受"只留看类型的那一条规则"时又加了条件：「好吧，赞同，但我们要缩小我们给的保障：一个 notation 读回来不会被解析成另一个候选仅当一切多态变量、常量的类型被正确 annotated」。
  例：标记 `structure "G" :: "'a group" and "K" :: "'a group"`；`monoid.mult (group.monoid K) x y` 印成 `x *⇘K⇙ y`，不印 `x * y`（那读回来是 `G` 的）。
- G2：打印没有露出来的 major parent 视图，读入时会被补回来，不需要类型标注，coercion 开或关都一样：隐藏的那一步藏掉的视图，与写了结构的写法省掉的视图（6.8 的 P1.1）。印出来的文本有几棵语法树时，读它可能是 Isabelle 的 "Ambiguous input"，不会是另一个项。
- G3：类型没标全时，实际发生的是读入报错、不是选到别的候选，靠的是第三步"未决定的占位一律报错"；但对外只承诺 G1。
- G4：不追求"写下的内容读入再打印出来与原文一致"【作者：「Isabelle 本就不保证 parsing 与 printing 是可逆的」】。检查过的项里标记从不印出来：Pure 在每次项检查的出口去掉标记的常量；`t ⟦structure: C K⟧` 第一版只读不印。
  （检查当中报错时印的项还带着管整条语句的标记、注解与括号的常量，6.8 的 P1.7：标记与注解经它们的产生式照写的印；括号的常量没有记号，照常量印，如 `implicit_structure_scope (x * y) G`。标记计划 7.1。）
  例：`lemma "∀M :: 'a group. group M ⟦structure⟧ ⟶ (x::'a) * y = y * x"` 印成 `∀M. group M ⟶ x *⇘M⇙ y = y *⇘M⇙ x`。

**数据与打印处的来源**
- printing table：6.8 的 P1.1。
- 打印处的来源，是标记计划 4.1 的列表里打印的 context 带着的那些，先后照旧：当前证明块的标记；命令的括号（标记计划 3.3、7.3；命令自己印时算第 3 级；在它开的证明里，括号的标记是外层标记的第一个）；
  外层语句与块的标记；所在块自己的结构（实例的块里先实例项、再宿主）；块外有 Isabelle 的默认结构时是它（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）；最后是类型自带的那一条。
  被 binder 限住的标记、正在读的那条语句里写的标记只在一次检查之内存在；检查当中印的项见 6.8 的 P1.7。
  命令的括号由通道的槽带过命令自己的函数，所以在那里是打印处的来源。它们照读入取：对存下的括号调读入读标记的那一遍（`read_marks`），读的时候它们自己还不是来源、也不报标记信息；读不通时它们不是来源（命令自己读时报这个错），打印不因此失败【Fable agent 定，2026-12-08，`concept_D_print_exception_decision_2026-12-08/DECISION.md` 1.4】；
  结构项里类型在读入时未知的部分，变量取被印的项或 context 给它们的类型（括号写的类型里的 `_` 与被印的运算的类型合一）。
  在命令开的证明里，括号的标记是外层那一部分里检查过的标记，与别的外层标记一样是打印处的来源；没有进证明的标记在那里不是来源（标记计划 3.3）。
  例：`term (structure "G" :: "nat group") "Groups.times (m::nat) n"` 不印成 `m * n`（那读回来是 `G` 的乘法），印成 `m *⇩∅ n`。
- **被印的项自己的前提与假设从来不是来源**，不管 context 里有什么。
  例：theory 顶层 `group G ⟹ monoid.mult (group.monoid G) x y = z` 印成 `group G ⟹ x *⇘G⇙ y = z`；在 `lemma "group G ⟦structure⟧ ⟹ (x::'a) * y = z"` 的证明里，同一个项印成 `group G ⟹ x * y = z`。
- `show_concepts`：6.8 的 P3。

**四步**：每个要打印的运算（一个常量作用到它的参数上），用第 2 到 4 步里第一个适用的。一个项里各个运算按什么次序定、与隐藏视图怎样配合，见 6.8 的 P1.5。

1. **匹配**：在 printing table 里取出所有匹配这个运算或它的一个前缀的行（6.8 的 P1.2、P1.3），每个给出一个 key `k`，行的结构 pattern 被完全实例化时还给出一个结构项 `s`。
2. **不带下标的写法**（符号是 `x * y`，名字是裸名字 `carrier`）：在这个位置、按这个运算的实际类型读 `k`，选中的候选的项正好是这个运算，就可以印。
   "选中"就是读入对类型已定的情形的规则（6.6 的 R4、6.7 的 E2）。只有这一条规则，不看 `show_types` 开没开【作者 2026-11-15「好吧，赞同」】。
   - 名字另加：这个裸标识符在这里会成为触发形状（不是 fixed 变量、不带点、在名字 key 表里、不是当前文法的关键字，`Syntax.is_keyword`，`syntax.ML:502`）；这个位置看得见的绑定变量里没有同名的（按打印器将要给它们的名字比）【作者 2026-11-15「算」】。
     例：group 的块里，`∀carrier. P carrier ⟶ x ∈ monoid.carrier (group.monoid \<S>)` 里面的那个运算不印裸名字（读回来是那个绑定变量），印成 `carrier⇘\<S>⇙`（第 3 步）；量词外面印 `carrier`。
   - 几个 key 都可以时：取候选出自最靠前的来源的；并列时符号先于名字【作者批】；再按那个来源的表里条目的先后（6.8 的 P2"一张表之内"）。
     例：group 的块里另有 `notation mult (infixl "⋅" 70)`；`monoid.mult (group.monoid \<S>) x y` 印成 `x ⋅ y`（自己的条目排在经 major parent 拿到的之前）。
   - `show_concepts` 打开时，带结构的行跳过这一步。
   - 例：group 的块里 `monoid.Units (group.monoid \<S>)` 印成 `Units`；`lemma structure "G" :: "'a group" shows …` 的证明里，`monoid.mult (group.monoid G) x y` 印成 `x * y`。
3. **带下标的写法**（`x *⇘K⇙ y`、`carrier⇘K⇙`、`x *⇘C K⇙ y`，以及 `x *⇩∅ y`）：不要求有 concept fact【作者 2026-11-29「批准打印不再要求有 concept fact」】。
   - **入口：避开粘连的定界符**【作者 2026-12-09 16:53:48 UTC「可以」；只在打印时查：16:54:56 UTC「好的，按你建议来」，答的是他问的「如果在注册 notation 时检查会更好吗？」】：
     有的库把一个符号与紧跟的下标粘成一个定界符（HOL-MicroJava、Jinja 的 `⊑⇘`、`⊑⇩`）；导入了它的 theory 里，印出的 `x ⊑⇩∅ y`、`x ⊑⇘R⇙ y` 敲回去会被那个定界符截走，而读回检查比的是候选、不把印出的文本重新切词，看不出这种截走。
     所以这一步先用 `Syntax.is_keyword`（`Syntax/syntax.ML:502`）问当前文法，只看 key 的第一个定界符（名字时是这个名字），不分是哪种行：
     有 `k⇘` 就不给任何 `k⇘r⇙`，各个 `r` 的候选也不算；有 `k⇩` 或 `k⇩∅` 就不给 `k⇩∅`。不给时退到下一种读得回去的印法，最后是第 4 步。
     只在第 2 步读不回去时查，每个匹配的行至多三次；不缓存：结果取决于此刻的文法，块里的 `notation`、`no_notation` 会改它，查一次 60 至 68 纳秒（2026-12-09 实测；stock 打印 `(a::nat) + b * c` 一次约 33 微秒）。
     注册 notation 时不另外查：注册时看不到 theory 合并之后才相遇的两边、之后用 stock `notation` 声明的定界符与 context 里局部的 notation；Isabelle 注册 notation 时也不查定界符之间的冲突。
   - **`k⇩∅`**【作者 2026-12-09 16:06:05 UTC「赞同用 ⇩∅ 加缩写」，答的是"读入与打印都用 `m +⇩∅ n`"】：键是符号的每一行都试：照第一步 (a) 在这个位置、按这个运算的实际类型读 `k⇩∅`，选中的正好是这个运算才印。
     不按"行的 concept 为空"挑行，实例的表的行也是空的。一行只在它匹配的运算是原常量的应用时才读得回 `k⇩∅`；这样的行（原常量的、不提 `\<S>` 的 concept 条目的、实例的表的）给出的都是同一个写法。名字的键不试（6.4"名字的带下标写法"里"`inv⇩∅` 照 `CONST` 读"一条的末项）。
     读不回去的只有两种：几个原常量里另有一个更具体、也对得上这个类型；几个都对得上、没有哪个更具体。那时照旧到第 4 步。
   - **试哪些结构项**：每个匹配给出的 `s`；`s` 是一个基底上套着一串 major parent 视图时，还试这串视图上 `s` 以下直到基底的每一个项。【自决，小组 `wf_3307468d-b55`】
   - **一个结构项 `K` 的写法**：`k⇘K⇙`；它读不回去、或 6.8 的 P1.1 不许它时，`k⇘C K⇙`（`C` 怎样取见 6.8 的 P1.1）。两种都只在读得回去时印：照标记计划 4.4 读，结果正好是这个运算。
   - **省掉 major parent 视图的写法**（运算里紧挨在 `K` 上面有 major parent 的视图，而这种写法不把它们印出来）只在 6.8 的 P1.1 的条件下才许印；`show_concepts` 打开时一律不许。
   - 名字另加：不是当前文法的关键字；`_concept_name_index` 的产生式在当前的文法里（用户 `unbundle no concept_name_subscript_syntax` 之后不印这种写法）。对同名变量没有条件：`⇘` 前面的标识符总是读作名字类 key。【自决，评审 `wf_8799c70f-be1`】
   - **几种印法都可以时的先后**【作者 2026-11-15「好的，按你建议来」】：
     (一) `K` 是这个位置的 implicit structure（与某个生效的标记写出来的结构项、或块的结构相同）的在前，其中来源靠前的在前；然后是别的；
     (二) 留下的结构项小的优先【出自作者的想法：「取打印中留下来的 concept instances 的 lambda combination 数目是最少的」】；同一个 `K`，`k⇘K⇙` 先于 `k⇘C K⇙`；
          例：`monoid.mult (group.monoid (ring.add int.ring)) a b` 取 `a +⇘int.ring⇙ b` 而不是 `a *⇘ring.add int.ring⇙ b`；
          `k⇩∅` 不留结构项，所以排在 (一) 的各种写法之后、这一步其余各种写法之前【作者 2026-12-10 02:58:14 UTC「可以」，答的是下面 `zi` 那个例子】。
          `k⇩∅` 与 `k⇘r⇙` 都读得回去，只在一行的结构 pattern 已完全实例化、项的头又是原常量时：实例的表的条目，或只在原常量的参数里提到 `\<S>` 的 concept 条目。都少见。
          例：concept `ad` 在块里把 `+` 给了自己的 `add`，concept `mo` 没有 `+`；全局实例 `concept_instance zi: mo where … op = "(+)"`，在 `context zi` 里写 `notation plus (infixl "+" 65)`。
          `fixes R :: "int ad" (structure)` 之下，`Groups.plus a b` 印 `a +⇩∅ b`（`zi` 不是这里的来源，`a +⇘zi⇙ b` 不属于 (一)）；`zi` 也被标记成这里的结构时，印 `a +⇘zi⇙ b`。
     (三) 结构项相同、只是 key 不同时，用第 2 步里 key 的取法；
     (四) 还分不出时按结构项头常量全名的字母序，只求结果确定。
   - 下标里面的运算照同样的四步印（ring 的块里 `G (plus n 1)`，`n :: nat`，印成 `G (n + 1)`）。
   - 全局实例没有专门的规则【作者 2026-11-22 07:07 UTC「按你建议来」，建议是删掉"全局实例永远不印不带下标的写法"】：theory 顶层 `monoid.mult (group.monoid int.group) a b` 印成 `a *⇘int.group⇙ b`；`context int.group` 里印成 `a * b`。
   - 例（theory 顶层，没有标记）：
     - `fixes G :: "'a group"`：`x ∈ monoid.Units (group.monoid G)` 印成 `x ∈ Units⇘G⇙`（按类型读，拥有者是 group；`G` 声明了类型，所以省掉 `group.monoid` 是许可的）。
     - `fixes G :: "'a group"`，monoid 与 group 各有自己的 `finprod`：`monoid.finprod (group.monoid G) A f` 印成 `finprod⇘monoid G⇙ A f`（`finprod⇘G⇙` 读回来是 `group.finprod G`）。
     - 导出的定理 `monoid.Units (group.monoid ?G) = {}`，没有前提：印成 `Units⇘group ?G⇙ = {}`（印出来的文本里别处没有东西说 `?G` 是哪个 concept，所以不印 `Units⇘?G⇙`；`?G` 的 concept 由下标里的 `group` 写明）；
       `group ?G ⟹ monoid.Units (group.monoid ?G) = {}` 印成 `group ?G ⟹ Units⇘?G⇙ = {}`。
     - `fixes M :: "'a monoid"`：div_monoid 的 `⊑` 在 `M` 上印成 `x ⊑⇘div_monoid M⇙ y`；这正是歧义的报错叫用户写的那种写法。
     - `fixes R :: "'a ring"`：ring 的加法 `monoid.mult (group.monoid (ring.add R)) a b` 照 (二) 印成 `a +⇘R⇙ b`。
       【作者 2026-12-03 08:23 UTC「可以」，答的是"取 `a +⇘R⇙ b`"。他 2026-11-15 说过「是的，magma.mul R.add a b 总是应该打印成 a *⇘ring.add R⇙ b」，那时 `R` 没有 concept fact 就印不出带 `R` 的下标；现在不要求 fact，照 (二) 印】
4. **其余情况印 stock 的形式**：常量按名字印，它的参数由同一个 uncheck 印；隐藏视图的那一步照常作用在上面。它读回来是自己。
   因为 Isabelle 的读法排在前面而印出的短名，读回来是这个常量；排在后面的候选类型不同、文本又没定下类型时，读回来是 "Ambiguous name" 的报错，要求标类型；不会读成别的项（G1、G3）。
   - **常量的短名字被 concept 机制接管时，不印这个短名字，印限定名**【作者 2026-11-22 06:55 UTC「赞同 (a) 印限定名」；没有选的 (b) 是 `CONST inv f`；
     条件：自决，2026-12-08 照评审 `concept_D_printable_const_review_2026-12-08/RULING.md` 第 2 条改，由 Fable agent 定（作者交给它决定），`concept_D_print_exception_decision_2026-12-08/DECISION.md`，不提交】：
     "concept 机制接管这个短名"是两句别名文案说的那件事：读入把这个名字当 trigger，而且某个来源给它的候选，没有被 Isabelle 此处对它的读法排在前面；先后是标记计划 4.1 的，第 6 级的例外在内。
     **打印时现算**【作者 2026-12-08 01:12:42 UTC「可以」，答的是"在 `printable_const` 里加这一个钩子，那两个已批的钩子暂不进 Pure"；他此前问「这 Pure 钩子的方案对吗？机智吗？还是有点笨」】：
     stock 回答"常量在这个 context 里能不能印成短名 `x`"的是 `Proof_Context.printable_const`（`proof_context.ML:425-427`，唯一的调用者 `extern_const` :446；`Name_Space.extern_if` 从最短的名字试起，每个都问它，不许就换更长的）。
     Pure 在它里面加一个通用钩子 `Proof_Context.Printable_Const`（`Hooks`，arg 是 context 与短名，state 是 bool），排在 stock 的两个条件之后，登记的包只能否决；没有登记时照 stock。
     D 区登记的回答：concept 机制接管 `x` 时否决。候选与它们的先后直接取读入的 `candidates`（及读入排先后的 `precedes`），打印不另排先后；第 6 级的例外只在 `candidates` 里算；
     所以实例的表也算在内，打印与读入不会两样；来源由 `sources ctxt` 当场从打印用的 context 算（槽、括号、块的结构、检查当中的 `Statement_Sources`），之后才长出的名字也在内。
     两条别名文案（6.1 后果第 3 条、10.1）的条件是同一个判断。
     不存任何结果，所以没有要追的时刻：没有在 `add_marks`、`read_bracket` 末尾或块的设置处登记，检查交出的 context 上也不登记。
     例：括号 `P :: ('b ⇒ 'b) grp` 下，没有这一步时 `Hilbert_Choice.inv f` 印成 `inv f`，类型标全读回来是 `inv⇘P⇙ f`（实测）。
     没有取的【三个提示词相同的 Opus agent 各自判断，`concept_D_long_names_team_2026-12-08/REPORT_{A,B,C}.md`，不提交；三个都否定在结构生效时登记，两个选 `printable_const`】：
     在结构生效时登记（存一份算得出来的结果，每多一种生效途径多一个钩子，还漏掉之后才长出的名字）；
     打印器的 `exclude_consts`（`syntax_phases.ML:838-849`）或 `unparse_term` 里按集合交回的钩子（每印一个项都把各张表算一遍，前者连类型与 sort 也算；漏掉直接调 `extern_const` 的地方）；
     让 uncheck 交回的 context 传给打印器（stock 丢掉它，`syntax_phases.ML:1094`；显示目标与几个工具自己分两步调）；uncheck 把常量换成带长名的 Free（没有常量的 markup）；
     把名字声明成变量或在名字空间里藏掉（改了 Isabelle 自己的读法）；问 `Decode_Free`（它接管每个名字类 key，不看来源）。
     开销：不是名字类 key 的短名只多一次查表；是的才算这里的来源，每次打印每个常量至多一次（`unparse_t` 的缓存，`syntax_phases.ML:870-875`）。
     concept 机制不接管这个名字的地方照 stock 印：stock 只在裸短名读回来就是这个常量时才印它，读入的退路是同一个查找。
     例：`fixes G :: "'a group" (structure)` 之下，`Hilbert_Choice.inv f` 印成 `Hilbert_Choice.inv f`；元素本身是函数的群 `fixes P :: "('b ⇒ 'b) group" (structure)` 之下也一样（那里 `inv f` 读回来是 `P` 的 `inv`）。
     排除按名字、不看类型（钩子只拿到名字），所以前一种情形群的 `inv` 虽然对不上 `f` 的类型，也印长名。【已知，暂未签收】
     例（第 6 级的例外）：`context fixes G :: "'a grp" (structure) begin definition gi …` 之后，块里钩子不挡 `gi`；之后的 `lemma fixes H :: "'a grp" (structure)` 里 H 排在 Isabelle 的读法前面，钩子挡 `gi`，印成 `Marks_Test.gi x`。
     那个块里实际印出的是 `local.gi x`：短名 `gi` 在常量的名字空间里不唯一，stock 的 `names_unique`（`name_space.ML:306-335`）因此不用它，与钩子无关（2026-12-08 实测，`Marks_Test` 第 6 步）。
     实测（stock 的 HOL）：`fixes inv` 之下 `Hilbert_Choice.inv f` 印成 `Hilbert_Choice.inv f`；`fixes plus` 之下 `Groups.plus m n`（已 `no_notation`）印成 `plus_class.plus m n`。
   - 符号在 `k⇩∅` 也读不回去时，退回印常量的短名字（`plus m n`）；那个名字自己也是名字类 key、而 concept 机制接管它时同样换成更长的。
   - 走到这一步的只有：没有哪种许可的写法读得回去。如：下标的产生式被 unbundle 了而名字又不能裸印；名字是别的库的关键字；实例的行的结构 pattern 没有被完全实例化（6.8 的 P4）；一张表之内的歧义。

`show_concepts` 打开时，带结构的行跳过第 2 步。被顶替的原常量不受 `show_concepts` 影响，总是走第 2 步，不通过就试第 3 步的 `k⇩∅`，再不通过才到第 4 步。
生成文档时照样印 `k⇩∅`：`⇩∅` 在 PDF 里是看得见的下标 ∅。

**为什么每一处都要验**
- 两个同类型的标记：`structure "G" :: "'a group" and "K" :: "'a group"`，`monoid.mult (group.monoid K) x y` 若印成 `x * y`，读回来是 `G` 的；它印成 `x *⇘K⇙ y`。
- 原常量：`fixes R :: "nat ring" (structure)`，`Groups.plus m n`（`m n :: nat`）若印成 `m + n`，读回来是 `R` 的加法；它印成 `m +⇩∅ n`。反过来，规则若不看类型，只要标记了一个用 `+` 的结构，所有自然数的加法都印不成 `m + n`；所以规则看类型。
- 拥有类型的后代重新绑的 key：`fixes G :: "'a group" (structure)`，`monoid.finprod (group.monoid G) A f` 若印成 `finprod A f` 或 `finprod⇘G⇙ A f`，读回来是 `group.finprod G A f`。所以比的是"项"而不是"key 加结构"，带下标的写法也要验；它印成 `finprod⇘monoid G⇙ A f`。
- ring 的加法：`fixes R :: "'a ring" (structure)`，`monoid.mult (group.monoid (ring.add R)) a b` 同时匹配 ring 的 `+`（结构 `R`）、group 的 `*`（结构 `ring.add R`）、monoid 的 `*`（结构 `group.monoid (ring.add R)`）。`+` 读回来正是它，印 `a + b`；`*` 读回来是 ring 的乘法。不需要在各行之间比优先级。

**实现**【自决】
- uncheck 把运算换回触发形状 `Pure.concept_notation $ Abs (k, T, b) $ 参数`：不带下标时 `b` 是 `Bound 0`；`k⇩∅` 时是记号 `concept_original`；`k⇘K⇙` 时是结构项 `K`；`k⇘C K⇙` 时是 `C` 作用到 `K`
  （从 `K` 的类型到 `C` 的类型的那串视图套在 `K` 外面，每个视图写成隐藏视图的那一步用的打印记号常量 `hidden_view`，标记计划 12.1"代码"、规格 3.5，使它类型正确而印成 `C K`）。
  结构项放进 payload 的 `Abs` 时 `Term.incr_boundvars 1`，与读入共用同一个约定（6.1）；不然 `∀M. … x *⇘M⇙ y` 里的 `M` 会被 payload 的 binder 截走。
  给 `Pure.concept_notation` 登记一个 print translation，它是 parse 钩子的逆；stock 的打印器按那条产生式印出。
  依据：`Syntax.pretty_term` 是 uncheck 接 unparse（`syntax.ML:334`）；项变 AST 时头是常量就先查登记在它名下的 print translation，syntax constant 原样放行（`syntax_phases.ML:630-712`）；打印器按 AST 的头常量找产生式（`:747-825`）。
- 记号 `concept_original :: 'a` 是 theory `Concept` 里与 `hidden_view` 一起声明的逻辑常量，只作 `k⇩∅` 的触发形状的体：−200 总把触发形状换掉，所以读入与打印从不把它留在检查过的项里。
  parse translation 产出它时照 trigger head 的做法用 `Lexicon.mark_const`，`decode_term` 不为它报 entity 标记（`syntax_phases.ML:299-300`）。
  用声明过的常量，理由同 trigger head（6.1：活在项里的东西是真常量）。打印时 print translation 拿到的体是 Isabelle 加过标记的名字（`mark_atoms`），解码要认它；`k⇩∅` 的体印成 `_concept_original`。
- 触发形状的体的三种（不带下标、`k⇩∅`、写了结构）在 ML 里是一个 datatype，读入、打印与占位旁表都按它分支，由一处从体解出、一处造回体，不各自比 `Bound 0`：加一种写法时，漏掉的地方是编译期的非穷尽 match。
- 第 3 步在第 2 步读不回去时才算（ML 是严格求值，先算好带下标的各种写法、再看裸写的话，裸写读得回去时那部分白算）；`k⇩∅` 的尝试与入口的检查都在第 3 步里面。
- 不提 `\<S>` 的条目在打印的行里没有结构 pattern（6.8 的 P4），所以它只给出 `k⇩∅`，不会给出带一个未实例化的结构变量的 `k⇘?R⇙`。
- 数据。theory 数据（声明时写入）：每个 concept 的各部分、实例的表、模板登记表连同被顶替的原常量、名字 key 表、类型层的拥有者与视图。context：存标记的槽与块的结构。每次打印现做：匹配、读回检查、隐藏视图的那一步的一次判断。
  上下文里的 concept fact、"每个全局实例最靠后代的 concept"、对被印的项的前提的扫描，都不再是数据。

**代价**：D 区折回 notation 这一步的性能门槛，等原型测出数据后由作者定（他 2026-12-03 批的是自动插入视图的那一步与它的隐藏）。
两处必须有的提前返回：项里没有任何一行的头常量时，折回原样返回（头常量的集合与各行一起缓存）；项里没有 major parent 视图常量时，隐藏原样返回（标记计划 12.1）。

**打印符号列表**【作者 2026-11-21 至 11-22；它取代并表撞 key 时的 warning（6.3.3 第 5 条）】
- **印什么**：这个 context 里生效的符号连同类型。【作者 2026-11-21 05:49 UTC「在交互模式下，把此 concept/instance context 下生效的 notations 及其类型都打印出来。只在交互模式下的，`concept` 和 `context` 命令处打印」】
- **什么时候印**【作者 2026-11-22 04:14 UTC「如果是在交互模式下，每次设置 notation table，就要把符号全部打印出」；"设置"现在就是标记生效，印的地方的清单：自决，小组 `wf_3307468d-b55`】：交互模式下，在每个有标记生效的命令处印一次：
  `concept` 命令（一次，在它的表存下之后；读 header 不算）；`context … begin`（concept 的块、实例的块、`context fixes … structure …`）；
  管整条语句的标记管到它的证明的语句；添标记的证明命令（`assume`、`presume`、`fix`、`obtain`、`define`、`use_concept`，以及标记管自己的证明的 `have`、`show`）；
  带标记计划 3.3 的括号、或自己有管整条语句的标记的命令（`term (structure "G" :: "'a group") "x * y"`、`fun … where (structure …)`、`definition`），列的是这条命令的来源。
  被 binder 限住的标记不引起打印。没有可列的时什么都不印。
- **交互模式怎样判定**【作者 2026-11-21 11:28 UTC「1. 赞同」】：`Interactive.enabled ()`（`src/Pure/PIDE/interactive.ML`，读系统选项 `interactive`）；stock 的 `have` 打印结果用的是同一个判定（`Isar/proof.ML:1241`）。
  各前端的值（读源码）：jEdit、VSCode、无头 PIDE 是 true；`isabelle build` 是 false；Isa-REPL 是 false；isabelle-mcp 没有核。批量构建时不打印也不计算。
- **印哪些**【作者 2026-11-21 11:28 UTC「2. 赞同」】：命令处只印符号；名字只在 `print_concept_notations!` 时印。
- **随时打印的命令 `print_concept_notations`**【作者 2026-11-21 05:49 UTC；名字 2026-11-22 04:38 UTC「赞同 print_concept_notations」】：打印当前 context 的这份列表，不受交互模式的限制；带 `!` 时连名字一起印（stock 的惯例）；
  可以带一个 concept 或实例的名字作参数，印的是 `context <名字> begin` 会印的【作者 2026-11-22 15:15 UTC】。
- **落点**【实现】：`concept` 的块与 `context C begin` 处，由 concept 的 target 的 `pretty` 操作给出（stock 经 `Toplevel.begin_main_target` 打印 `Local_Theory.pretty`，`Isar/toplevel.ML:529-547`）；别处在往存标记的槽里写的那一处（`Proof_Context.add_marks`，标记计划 7.1），与通道装上括号的地方（`read_bracket`，标记计划 7.3）；这两处要 Pure 的一个通知，11.2 第 9 条。
- **格式**：6.8 的 P2。类型自带的运算也印，排在它的 key 的最后【作者 2026-11-22 06:47 UTC「类型自带的运算也要印」】。
- **TAT 与 AoA 要给 agent 一个工具，打印一个 node 上的符号列表**【作者 2026-12-04「TAT, AoA 那边要给一个工具，在 concept 模块被启用时提供一个 tool 以打印一个 node 上的 notation table」】：
  D 区提供的就是打印符号列表的那个 ML 函数，在那个 node 的 context 里调；工具归 TAT、AoA 那边（`CONCEPT_TAT_NOTES.md`）。
- **AoA 也要打印符号列表**【作者 2026-11-22 04:14 UTC「记一笔：AoA 那里也要打印符号列表；AoA 每次每个 (sub)agent 启动时候，也要在 context 中打印符号列表」】：AoA 经 Isa-REPL 工作，那里不是交互模式，要由 AoA 一侧主动打印。归 AoA 那边实现。
- **TAT 的 Lemma node 读入后要回显**：6.8 的 P3。

**名字的带下标写法与已有记号的重叠**【已知，暂未签收】【已知限制，自决接受；评审 `wf_8799c70f-be1` 查出，Q0、Regular_Algebras、Cauchy 三处 concept D 核过原文】
- Isabelle2026/src 里 HOL 不受影响：新的产生式不增加语法树，也不改任何读法。HOL-Algebra 带 `\<index>` 的记号照原版留着（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md`），与名字的带下标写法是否另有重叠【待核，原型里查】。
- AFP 里有形状相同或重叠的记号：`Q0_Metatheory/Syntax.thy:136` 的 `_FVar`（`_⇘_⇙`）、`Regular_Algebras/Regular_Algebras.thy:697` 的 `Rep_boffa_mon`（`_⇘_⇙`）、`Cauchy/CauchySchwarz.thy:54` 的 `ith`（`((_)⇘_⇙)`）；
  经别的文法间接重叠的：`Earley_Parser/Earley.thy:15`、`HOL_in_HOL_Deep/Semantics.thy:27`、`Grothendieck_Schemes/Comm_Ring.thy:1458`。
  `Nominal_Myhill_Nerode.thy:142` 的 indexed 模板（`[_]⇩_\<index>`）：indexed syntax 照原版留着，所以它也在这张清单上。
- 同时导入 `Concept` 和这六处之一的 theory 里，`x⇘i⇙` 这样的文本有两棵语法树；我们的那棵因为 `x` 不是名字类 key 而报错，剩下的一棵照旧，读法不变。
  代价是 Isabelle 的歧义警告（"Ambiguous input … Fortunately, only one parse tree is well-formed"，默认打开）和 n 处出现时 2^n 棵语法树。出路：`unbundle no concept_name_subscript_syntax`。
- `⇙.` 被读成一个记号：HOL_in_HOL_Deep 与 Q0 有以 `\<^esub>.` 结尾的定界符，导入它们之一后 `∀x∈carrier⇘K⇙. P x` 是语法错误，在点前加空格就行。
- 名字是别的库的模板的字面记号时：读的时候它不是标识符，到不了我们的产生式；打印见"打印"第 3 步的条件。

**`k⇩∅` 与已有记号的重叠**【已知限制，接受：少见的情形用到时报错，作者定的原则；AFP 扫描是一个 Opus agent 2026-12-09 做的，concept D 抽查过三处】
- mixfix 把 `\<^sub>\<emptyset>` 扫成一个定界符（`Syntax/syntax_ext.ML:284-301`），inner 的词法取最长的 literal（`Syntax/lexicon.ML:330-335`），所以 `x +⇩∅ y` 里它是一个 token。
- 现有文本不受影响：`⇩∅` 在 AFP 2026-10-26 与 Isabelle2026 的 `src` 里只出现在 AOT 与 PLM 两个条目，都是更长的定界符的一部分（`a⇩∅`，`AOT/AOT_PLM.thy:8252`），最长匹配让它们照旧是一个 token。
- 当前文法里有定界符 `k⇩` 或 `k⇩∅` 时（`k` 是模板的第一个定界符，或名字），最长匹配把用户写的 `k⇩∅` 切成那个定界符，报读入错误（`∅` 在 Main 里不是项）。例（不是全部）：
  - 一个库把某个符号与 `⇩` 粘成一个定界符、后面接参数（`x ⊑⇩r y` 是 `x ⊑⇘r⇙ y` 的简写）：Jinja、JinjaThreads、HOL-MicroJava 的 `⊑⇩`、`⊏⇩`、`⊔⇩`（`src/HOL/MicroJava/DFA/Semilat.thy:39-47`）；
    IsaNet 的 `⊑⇩`；SIFPL 的 `→⇩`；Munta 的 `=⇩`；AutoFocus-Stream 的 `⋈⇩`；Stone_Relation_Algebras 的 `⨆⇩`；Aggregation_Algebras 的 `∑⇩`。
  - 名字：AOT 的 `a⇩∅` 属于 AOT 自己的非终结符；Formula_Derivatives 的两个例子 theory 只声明了定界符 `x⇩`、`X⇩`。两种组合都不现实。
- 打印一侧避开这些定界符（"打印"第 3 步的入口）。

**已知限制**（AFP 扫描，只记不改）【已知，暂未签收】
- Simpl 的 guard 生成（`hoare_syntax.ML:720-721`）和 Clean 的 cartouche（`Clean.thy:1030`）在 parse translation 里对片段嵌套 `Syntax.check_term`，
  我们的 −200 在那里提前只对片段跑一次，看不到写在片段之外的标记；Simpl 用那次结果造 guard，外层再读一次原形状，两次可能不同。
- Isabelle_DOF 把 `doc_class` 属性默认值的 pre-term 存进 theory 数据，在使用处重新检查，含义随使用处的 context 变。
- Sepref 的 `sepref_decl_op` 不写 basename 且操作项是裸的 notation（`(*)`）时，`infer_basename` 只认裸 `Const`/`Free`，报 "Could not infer basename"；AFP 现有 8 处不写 basename 的都是裸标识符，不受影响。
- 一段文本有几棵语法树时，Isabelle 在 parse 时对每棵树单独检查（`Syntax_Phases.parse_term`，`syntax_phases.ML:423-430`），那时看不到语句头上的标记与写在别的命题里的标记。
  某棵树用到只有它们提供的符号时，这棵树被丢掉；每棵树都这样时，这段文本读不出来。这条限制与它的绕法写在标记计划 7.5 第一条。
  会碰到它的是上面"重叠"里那六处 AFP 条目（`x⇘i⇙ ⊗ y`，`⊗` 只由语句头上的标记提供）。

### 6.5 与 dot_syntax 的接口

- **原型阶段不启用 dot syntax**【作者 2026-11-22 07:50 UTC，见文件开头；全文在公共文件"实施方式"之后的一段】。
  本节讲点号写法的各条（`t.name` 的登记、`ord.le` 的两步读法）推后到启用时再做。
- **按类型在几个候选之间定下一处 notation，与 dot_syntax 的字段访问用同一个接口**：coercion 加进 Pure 的 deferred node 接口（6.7 的 E1 (c)）。dot_syntax 也要在这个接口上重建（coercion 计划第 1 节第 1 条）。
  理由：字段与 notation 是同一类问题（按类型定一个待定常量）。
  单独在 stage 0 做多轮重推断与 dot_syntax"载体不跨轮"的决定冲突（`(G × H).carrier` 第一轮就会报对象类型未定），coercion 打开时也不正确。
  【作者 2026-11-09 定的是"在 dot_syntax 的两个推断引擎里做"；2026-12-10 改为 deferred node 接口，见 E1 (c)】
  - 补丁链：dot_syntax 现在不在 concept 之下（generic_mksimps 的 base 2026-11-23 起是 global_form，作者令，`contrib/generic_mksimps` 提交 `61c60fd`）。
    concept 的 base 改成 `generic_mksimps` 与 `coercion` 两个（技能 isabelle-patch-feature 3.7、3.3）；D 区开始写 node kind 时取 coercion 那时的分支头合并，不等它 release；之后 coercion 的提交只在它的里程碑处取，每次由作者下令。
    合并前私有树要干净、通知 concept 各会话；合并后重建、全部测试，核对没有读法变化。【作者 2026-12-10「可以」】
    6.12 的 (7) 里模板改存产生式要的两处 Pure 改动（`Syntax.update_syntax` 的导出、`Mixfix.pretty_mixfix_items`）与这次合并一起做，Pure 与上面的 session 只重建一次。
  - 原型里，占位仍由 session `Concept` 自己的 temporary placeholder check 定（6.7 的 E1 (a)）；什么时候删去见 E1 (c)。
- long identifier 优先于 dot-access（dot_syntax 的会话已确认）。
- **`t.name` 走 dot_syntax 的字段登记表**【作者 2026-11-10】。登记的有：
  - 带名字的字段和视图 `C.q`：由类型那一层在声明入口里登记（第 9 节）【登记的分工：自决，2026-11-16】；
  - 体内 `concept_instance` 的常量 `C.x`（`c.x` 表示 `C.x c`）：由 concept 命令登记；
  - 体内的 definition【作者 2026-11-15：「所以对体内的所有 constant definition 都会做 dot_field 登记」】：
    体内经 target 的 `define`、`abbrev` 定义的、没有 concealed 的常量一律登记块里的短名与 dot 访问，不带 `\<S>` 的登记成只读的 `λ_. 常量`（2026-11-17 起，第 9 节"`define`"一条）；
  - 不登记的：谓词 `concept`【作者 2026-11-17，4.1】；实例上下文里的 definition（实例上下文里的常量没有 dot 写法，作者 2026-11-14，分册第 1 节；6.3"实例的表"）。
- `t.ord`、`G.sub H`、`t.double` 由 dot_syntax 按 `t` 的类型选出。
  量级不是问题：dot_syntax 的登记表按字段名加对象类型索引，登记一条 0.56 µs，两张各 700 条的不同登记表合并一次 0.34 ms（其计划 6.4）；`record` 包今天已经自动登记每个 record 的每个字段。
- **按哪个类型登记、后代怎样够得着**【待核；启用点号写法时设计】。
  没有 record extension 之后，群的类型不再是幺半群的类型的实例。登记在 `'a monoid` 上的 `double`，在群 `G` 上不会因为类型对得上而适用；
  `G.double` 要读成 `monoid.double (group.monoid G)`，就得按 `G` 的类型沿 major 链去找（类型设计 2.10）。
  经视图的 `add.double`、带参数实例上的 `(sub H).double` 不受影响：点号前面那一段本身已经是 parent 类型的项。
  启用时要比的另一种摆法：dot_syntax 留一个查询钩子（"类型为 T 的对象上叫 x 的字段"），concept 用 D 区按类型读的函数现答（去掉符号与实例上下文里的常量），
  不往登记表里抄一份；继承与再声明都随表自动对。登记表的做法是作者批过的（2026-11-10、11-15、11-17），所以那时报作者。【评审 `concept_D_stored_vs_computed_audit_2026-12-08` 第 12 条】
- **同名的登记**：一个 concept 与共用它的类型的 refinement 不会把同一个名字登记成不同的常量（标记计划第 6 节，refinement 不改绑它拿到的 key）；
  同一个 concept 在后来的 theory 里再声明一次时，登记要跟着换成新的。其余的不同处与点号写法的整体提案在 6.10 的 (8)。
- **`ord.le`**【作者 2026-11-14】：不是表里的 key。`ord` 由名字类 trigger 读成视图项 `ordered_group.ord \<S>`，`.le` 由 dot_syntax 按视图的类型选出 `order.le`；视图的字段一律如此。没有 abbreviation 要解析（6.2）。

### 6.6 解析规则的细则

【自决，小组 `wf_10bfad0f-fd5` 的 R 包（报告 `concept_D_remaining_questions_reports_2026-11-22/package_R_judge.md`），评审 `wf_508e7a28-b15`；照现行设计重述：小组 `wf_3307468d-b55`（`RULING_R.md`）。原型里已实现（dev session `Concept_D_Dev`），还没做的见 11.4。
R7.1、R7.2、R7.3、R7.7 随"来源取自语句的假设"一起作废，编号不复用】

**R1 一个结构项在一个 concept 之下的条目；一个结构只占一个位置**
- **"结构项 `K` 按 concept `C` 读，在 key 名 `k` 上的条目"是一个函数。** 不写结构的查法、写了结构的查法、按类型读、打印都调它。
  1. 设 O 是 `C` 的类型的拥有者。R6.1 给 `K` 的类型的拥有者是 O 的某个严格 major 后代 D 时，代进 `\<S>` 的是 `K` 套上从 D 到 O 的那串视图；否则就是写出来的 `K`，缺的视图由 D 区之后的那一步插上（6.3.8 第 2 步，R6.5）。
  2. `C` 的表里 key 名是 `k` 的条目，`\<S>` 换成上一步的结构，放进项里的办法见 R6。
  3. 加上第 1 步代进 `\<S>` 的那个结构项（复合之后的）对得上形状的每张实例的表里 `k` 的条目。它们只添 key；把 `group.sub G H` 按 monoid 读时够不着 group.sub 的实例的表（6.3.5）。
     挂在同一个常量上的几张实例的表：实例上下文里按它的查找链的先后，第一张有 `k` 的胜出；上下文之外都加（6.3.5）。
  例：`fixes G :: "'a group"` 与标记 `structure "G" :: "_ monoid"`：`pow` 的条目是 `monoid.pow (group.monoid G)`。标记说了算，不是类型说了算。
- **一个结构只占一个位置。** 写在同一个结构项上的几个标记，它们的 concept 的类型有同一个拥有者时，是一条来源，位置是其中最靠前的那个（照标记计划 4.1 的先后）。块自己的结构，项与拥有者都相同时也并进去。
  比较结构项：没检查过的项用 `aconv_untyped`（先 `Type.strip_constraints`），检查过的用 `aconv`。
  这样一条来源的条目，是它的各个 concept 的条目照 6.3.9 的规则并起来：拥有者的表里有的 key 名，用拥有者的，挡住 refinement 的；refinement 之间不排先后；一个 key 仍有两个项时，读到它的地方报错，写出该写的 `k⇘C K⇙`。
- **写在同一个结构项上、concept 的类型的拥有者不同的标记，是不同的来源**，各自在套了自己那串视图的项上读，先后照标记计划 4.1。
  【自决，小组 `wf_3307468d-b55`：都并成一条、让最靠后代的拥有者挡住其余的话，块里或后代标记之下再写一个祖先的标记就什么都不起作用，与"标记排在块的结构前面"（作者 2026-11-27 对第 1 问答「(a)」）相抵】
- **带下标的 `k⇘r⇙`，`r` 是 implicit structure 时**，读法就是不写结构时只留下写在 `r` 上的那些来源（6.4 第一步 (c) 第 2 条）。
  这些来源都没有 `k` 时，按 `r` 的类型读（第 3 条）；形状对得上的实例的表的条目两种情形都添上。所以在一个 implicit structure 上，它的来源有 `k` 时，两种写法读的是同一批来源。
- **不算一个结构项的 concept 的**：上下文里的 fact、全局的 fact、语句里没有标记的假设、带 schematic 变量的 fact、头常量声明的结果 concept。`concept_entailment` 不参与。
- 例：
  - `fixes G :: "'a group" (structure)` 与 `structure "G" :: "'a comm_group"`：一条来源 `G`，concept 是 group 与 comm_group；`*` 读 group 的条目，`⊙`（comm_group 的块里定义的 `cmult` 的记号）读成 `comm_group.cmult G`。
  - `structure "M" :: "'a div_monoid" and "M" :: "'a suffix_monoid"`，两者都是 `'a monoid` 上的 refinement，各带一个项不同的 `⊑`（标记计划 6.5 的例子）：一条来源；裸写的 `x ⊑ y` 报错，写出 `⊑⇘div_monoid M⇙` 与 `⊑⇘suffix_monoid M⇙`。
  - group 的块里，`lemma structure "\<S>" :: "_ monoid" shows "pow x (n::nat) = 𝟭"`（monoid 与 group 各有自己的 `pow`，指数分别是 `nat` 与 `int`）：两条来源，标记的（`group.monoid \<S>`，monoid）在前，块的（`\<S>`，group）在后；读成 `monoid.pow (group.monoid \<S>) x n`。写 `n :: int` 时读成 `group.pow \<S>`。

**R2 按类型读 `k⇘r⇙`**（6.4 第一步 (c) 第 3 条；规则在 6.3.9）
- **R2.1 `r` 的类型的拥有者从哪里知道。** stage −200 时是 R6.1 给 `r` 的类型的拥有者（那个类型有 type constructor 时；6.4"用到的数据"）。
  到了引擎里（R5、R2.3），是 `r` 那时已推出的类型的 type constructor 的拥有者。
- **R2.2 拥有者 O 已知**：照 6.3.9。O 的表里有 `k`，候选就是 O 的条目作用到 `r` 上（一个符号可以有几个 pattern，表内照 R4 挑）；否则是这个类型上每个 refinement 的条目，不排先后，带类型的项相同的给出同一个读法（6.7 的 E2）；都没有、`r` 对得上的实例的表也没有时，报"这个类型上没有 concept 提供 `k`"。
  别的拥有者的表里的条目不是候选：两个拥有者的 type constructor 不同。不再有"结构类型更具体的在前"。
  只有一个候选、它把写的每一段（`r` 与各操作数）恰好用一次时当场定（6.4 第一步 (d)）；否则这个出现处是占位，`r` 是第一个参数（6.4"占位"）。
  `r` 的类型已知、不是 concept 类型时没有拥有者：候选照 6.3.9 是被顶替的 indexed 常量作用到 `r` 上（`𝟭⇘H⇙`，`H :: "('a, 'b) monoid_scheme"`，读成 `one H`；`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）。
  例：`fixes G :: "'a group"`：`x *⇘G⇙ y` 读成 `monoid.mult (group.monoid G) x y`。`fixes M :: "'a monoid"`：`pow⇘M⇙ x n` 读成 `monoid.pow M x n`。
  `fixes G :: "'a group"`，`x ⊙⇘G⇙ y`：group 没有 `⊙`，comm_group 有：一个候选，`comm_group.cmult G x y`。若 `nilpotent_group = "'a group" + …` 也把 `⊙` 绑到别的项（两者在互不导入的 theory 里声明、合并之后才会有，6.16）：两个不排先后的候选，最后检查报错，写出 `⊙⇘comm_group G⇙` 与 `⊙⇘nilpotent_group G⇙`。
  `fixes O :: "'a ordered_group"`，`x ⊑⇘O⇙ y`：ordered_group 的表经视图 `ord` 有 `⊑`，读成 `order.le (ordered_group.ord O) x y`。所以问的是"表里有 `k`"，不是"声明过 `k`"。
  `natm = "nat monoid" + …` 与 `intm = "int monoid" + …` 各声明 `half`，monoid 没有：`half⇘M⇙`，`M :: "nat monoid"` 读成 `natm.half M`；`M :: "'a monoid"`（`'a` 固定）没有候选对得上。
- **R2.3 拥有者在 −200 还不知道**（没有声明类型的变量，不论别的位置要它是什么；R6.1 的推断只给出一个类型变量的 `r`；推断失败的 `r`，即本身类型不对、或只经视图或 coercion 才有类型的）：候选来自每个拥有者（下文）。成了占位时（通常如此），`r` 是第一个参数，由语句的引擎给它定类型；只有一个候选、它把写的每一段恰好用一次时，照 6.4 第一步 (d) 当场定，条目的头再给 `r` 定类型。
  候选是：对每个在 `k` 上有意思的拥有者，照 R2.2 得到的那些条目，写成对一个那种类型的结构的封闭抽象；不同拥有者的候选之间不排先后。
  key 为 `k` 的被顶替的 indexed 常量也是候选；它们的结构不是 concept 类型，所以这时占位的结构那一位照下面 anti-unifier 的规则不带 sort `concept`，下标里自己有歧义的写法（`𝟭⇘quotient N⇙`）可能报"类型未定"（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4"代价"）。
  占位的类型是它们的 anti-unifier，各候选的结构都是 concept 类型时，结构那一位带 sort `concept`（E2；见上一条）。类型推断给 `r` 的类型定出 type constructor 之后，别的拥有者的候选照 E2 的排除退出。
  各个拥有者的候选在 −200 就全部列出，不等 type constructor 知道了再给：操作数的类型可以在任何东西给 `r` 定类型之前就排除掉别的拥有者的候选。
  没有兜底：两个拥有者的候选都还在、而 `r` 的类型始终定不出 type constructor 时，最后检查报"`r` 的类型未定"。
  【自决，小组 `wf_3307468d-b55`；对用户的后果见本节末"对用户的几条后果"】
  - 条目不提结构、提到几次、或把它拆开（实例的条目）时，选中的项不用 `r`、用它几次、或照 `r` 的各部分重写（6.7 的 E1 (c) 第 1 条）。
    `r` 仍在写下的地方推断一次；丢掉的 `r` 的类型照占位的类型算（会话 coercion 的决定，`coercion_feature_team_2026-11-30/stage3/abbrev_review/DECISION.md` 第 4 节）。
    条目的类型跟着结构的类型走时（`empty_part :: 'a set`），这层联系在占位的类型里：候选都出自一个拥有者时，−200 写下的类型就带着；否则 kind 在答"定下"之前先答"细化"（6.7 的 E1 (b) 第 2 条；E1 (c) 第 6 条进来之后改为直接定下，类型写在所选的项上）。
    不同拥有者的不提结构的候选，即使项相同（monoid、group、ring 的 `two` 都是 `monoid.two`），也不并成一个读法：作为 `r` 的函数它们的类型不同，要等 `r` 的类型定出 type constructor。
    例：monoid 与 order 各有一个不依赖结构的 `two`（`monoid.two :: nat`，`order.two :: int`）；group、ring 是 monoid 的后代，它们的表经视图也有 `two`（都是 `monoid.two`）。
    `fixes Gs :: "'a monoid set"`，`∀G∈Gs. two⇘G⇙ = 2`：类型推断给出 `G :: 'a monoid`，读成 `∀G∈Gs. monoid.two = 2`。
    没有东西给 `G` 定类型的 `two⇘G⇙ = (2::nat)` 报"`G` 的类型未定"（同下面 `hom` 的例子）：order 的候选退出之后，monoid、group、ring 三个拥有者的候选还在。
    【不在这里报别的错：作者 2026-12-10 否掉这里的报错，「不是，你觉得这报错合理吗？？」；读法：Fable `concept_D_node_interface_decision_2026-12-10/ITEM4b.md`、`concept_D_node_plan_review_2026-12-10/FABLE_DECISION.md` 2.1】
  - 例：`natm` 在 `nat monoid` 上把 `⊙` 绑到 `nat ⇒ bool ⇒ nat` 的运算，group 把 `⊙` 绑到 `'a ⇒ 'a ⇒ 'a` 的：`(m::nat) ⊙⇘G⇙ True`，`G` 没有 fix。group 的候选与它各个后代的都因 `nat` 与 `bool` 不同而退出，只剩 `natm` 的，定下；`G :: nat monoid`。
  - 例：`fixes G :: "'a group"`，`x ∈ carrier⇘K⇙ ∧ K = G`，`K` 没有声明：`=` 不要任何 concept，−200 不知道 `K` 的拥有者；类型推断给出 `K :: 'a group`；读成 `x ∈ monoid.carrier (group.monoid K) ∧ K = G`。
  - 例：`lemma "x ∈ carrier⇘G⇙ ⟹ group G ⟹ P"`，`G` 没有声明：−200 不知道 `G` 的拥有者，这一处是占位，`G` 是第一个参数；类型推断里 `group G` 给出 `G :: ?'a group`，别的拥有者的候选退出，读成 `monoid.carrier (group.monoid G)`。
  - 例：`definition "hom G H = {h. ∀x∈carrier⇘G⇙. h x ∈ carrier⇘H⇙}"`：没有东西给 `G` 定类型，最后检查报"`G` 的类型未定"。在 definition 的签名里写出类型，或写长名 `monoid.carrier G`。
- **R2.4（作废）**：按类型读的名字与符号一样，由它的类型照 E2 挑；"名字按名字比"管的是表怎样建（6.2、6.3.3 第 1 条、6.10 的 (1)）、声明处的检查（6.16）、拥有者挡住与 6.3.9 第一条的候选，不管类型在候选之间怎样挑。
  例（在 R2.2 之下）：group 的两个 refinement 各有 `pow`（指数是 `nat` 与 `int`；在互不导入的 theory 里声明、合并之后），group 没有：`pow⇘G⇙ x (n::nat)` 读成指数是 `nat` 的那个；`n` 没有类型时报"类型未定"，列出两行。
  【Fable 决定 `concept_D_design_review_2026-12-11/fable_decisions/R2_4.md`（作者令交 Fable 决定）；R2.4 原是 D 区自决，作者没有看过】

**R3 一个结构项先被读出，才作来源。** −200 按书写先后读标记（6.4 第一步）。一个标记的结构项里的触发形状，候选取自那个位置的来源列表里排在这个标记前面的部分：
写在它前面、范围盖住它的标记，外层的标记，块的结构。后写的标记不改变先写的标记的结构项的读法；语句的其余部分用它全部的标记读。
结构项里写了结构的写法照 6.4 第一步 (c)；`k⇩∅` 不需要来源，在哪里都一样读。结构项在 −200 之后还有占位的标记，仍用它点名的 concept，结构项照 R6 写进候选；它的范围照标记计划 3.4"范围"。
【作者 2026-11-27「先左边生效，然后可影响右边的」；标记计划 4.1、7.1】
- 例：`lemma "group G ⟦structure⟧ ⟹ group (sub H) ⟦structure⟧ ⟹ x * y ∈ carrier"`：第二个标记里的 `sub` 用 `G` 的标记读，是 `group.sub G H`。两个标记调过来：`sub` 在那里没有来源，报错（10.1"一个标记的结构项里用到只有写在它后面的标记才提供的 key"）。
- 例：`assumes "group (sub H)" and "group G ⟦structure⟧"`：第一条不是标记，属于"语句的其余部分"，用全部标记读：`group (group.sub G H)`。

**R4 类型怎样在候选之间挑**【与作者 2026-11-09 的"匹配到的里取优先级最高的"一致，优先级现在就是列表里的先后】
- 候选是这个位置的各条来源的条目，再加类型自带的那一条。不同来源的条目，名字相同、实例化之后的 type pattern 也相同的，是同一个 key，留靠前的那条。
- **来源之间按列表的先后**：对出现处的类型 τ，取最靠前的、有条目匹配 τ 的那个来源。
- **同一个来源的同一个 concept 里有几条匹配 τ 时**（它的表里的条目；它们的 pattern 不同、有重叠。实例的表的条目与别的表的条目之间没有先后，6.7 的 E2）：取"它的 pattern 是其余每个匹配条目的 pattern 的实例"的那一条，即最具体的；没有这样的一条就报错（10.1 的 A2），不按声明先后定。
  同一个来源的不同 concept 之间不比具体程度：各自照上一句得出读法，读法不同就是歧义，报错里写出该写的 `k⇘C K⇙`（R1；6.7 的 E2）。
  报错的两种情形：pattern 互不为实例；同一张表里的两个 pattern 实例化之后才变得相同（module 以自己为标量环时 `'r ⇒ 'a ⇒ 'a` 与 `'a ⇒ 'a ⇒ 'a`）。
- 类型自带的那一条排在所有来源之后，只在没有任何来源的条目匹配时才用；几条类型自带的之间用"最具体的"那条规则（只有符号会有几条：一个模板的几个原常量；名字的只有一条，即 Isabelle 在此处的读法）。
  写了 `k⇩∅` 时候选只有类型自带的，规则相同（6.4 第一步 (a)）。
- 声明先后只用于打印时在同一个运算的几个 key 之间取舍（6.8）。
- 例：同一张表里字段 `⊗ :: 'a ⇒ 'a ⇒ 'a` 与体内 `notation act (infixl "⊗" 70)`（`act :: 'b ⇒ 'a ⇒ 'a`）：`(x::'a) ⊗ y` 读成字段，`(c::nat) ⊗ y` 读成 `act`。
  体内 `notation foo (infixl "+" 65)`（`foo :: 'b ⇒ 'c ⇒ 'c`）：`(m::nat) + n` 读成 `foo`，不是 `plus`。
- "最具体的"只在符号的条目之间排：符号的 pattern 不同就是不同的 key。一张表里同一个名字的两条（同一个 concept 在互不导入的两个 theory 里各给了这个名字，或一个 refinement 从两条 header 假设拿到它）是没有哪条命令写下的冲突，不排先后，类型严格套着也一样：
  两条都对得上处报歧义（6.7 E2 的最后检查），只有一条对得上处读成它。所以合并不会不出声地改变这样的读法。
  【作者 2026-12-11「对对，就继续"两支都留着、用到时报歧义"」，取代 Fable 决定 `R2_4.md` 第 3 节第 2 条的"读成更具体的那条"】

**R5 带下标的写法，结构在 −200 之后仍含占位**（group 的块里 `quotient` 的候选是 `group.quotient \<S>` 与 `Equiv_Relations.quotient`；
要 R5 的是 6.4 第一步 (c) 第 1 至 3 条，它们要知道读出来的结构的头或 concept：`idx⇘quotient N⇙`（`idx` 定义在 `context group.quotient` 里，只在那张实例的表里有）、`finprod⇘monoid (quotient N)⇙ A f`（要那个结构的 concept 才套得上视图）。
`carrier⇘quotient N⇙` 不需要它：R2.3 加上结构那一位的 sort `concept` 就读得出。R5 也使"下标按读出来的结构读"处处成立，打印印出的 `idx⇘quotient N⇙` 因此读得回去【评审 `concept_D_overdesign_review_2026-12-05`】）
- 带下标的规则总是作用在读出来的结构上，不拿"只按类型查"顶替。
- −200 先对 `r` 里的占位照 E2 看一次，用的是下标这个位置要的类型（结构那一位带 sort `concept`）；这样定下来的，`r` 照常读（6.4 第一步 (c)）。
- 仍有没定的：−200 写 `Var (("_concept_placeholder", i), T) $ r $ a1 … am`，这时不给它候选，旁表里记它在等 `r` 里的哪些占位。
  `T` 是这个 key 名在所有有它的表（含实例的表）里的条目、看作结构的函数时的类型的 anti-unifier（结构那一位带 sort `concept`），所以类型信息照常流进 `r`。
- 参数里的 node 定下来时，引擎会再问包着它的那个没定的 node（coercion 计划 11.3、11.4，两个引擎都这样）。kind 没有状态：每次都从 node 的参数读出 `r`，`r` 里的占位都定了才照 6.4 第一步 (c) 的三条算出候选（按类型读时用 `r` 那时推出的类型的拥有者），自己把那串视图写进所选的项，然后照常决定（6.7 的 E1 (b)）。
  实例的表的条目把结构拆开（`group.quotient.idx \<S> N`），选中的项照 `r` 的各部分写，写的是正文、不带类型；从 node 读到的类型不写进所选的项（coercion 计划 11.2）。
  里面的占位始终定不下来时，只报里面那一个；`r` 被所选的项丢掉时，里面的占位也照样要定（会话 coercion 的决定）。
- 例：`idx⇘quotient N⇙`：下标的位置要一个结构；`Equiv_Relations.quotient N` 是函数，不属于 sort `concept`，所以 −200 就把里面定成 `group.quotient \<S> N`；
  然后照 (c) 第 3 条，在按类型读出的条目之外添上 `group.quotient` 的实例的表里的，找到 `idx`。这个条目把结构拆开，所以照 6.4 第一步 (d) 仍写成占位（只有一个候选），引擎定成 `group.quotient.idx \<S> N`。
  `r` 写成 `C K` 时，占位的第一个参数是 `K`，`C` 固定。
- 【−200 先看一次、引擎定了再读：自决，Fable `concept_D_node_interface_decision_2026-12-10/` 的 `DECISION.md` 4.4 与 `ITEM4b.md` 第 4 节，`concept_D_node_plan_review_2026-12-10/FABLE_DECISION.md` 2.5；没有实现，没有运行】

**R6 结构项怎样写进候选；D 区在 −200 对结构项单独做一次类型推断，只用来挑表**
【单独推断一次：作者 2026-11-09「好，那先这样」；推断定不出类型时不报错：作者 2026-11-22 14:36 UTC「这里允许你自主设计，合理就好」；
只用来挑表、结构项写进候选：自决（作者 2026-12-10「我不想确认，我想请你自决」），小组 `concept_D_coercion_rebase_team_2026-12-10/RULING.md`，Fable `concept_D_node_interface_decision_2026-12-10/`；
结构项写进候选的表示法：2026-12-03 与会话 coercion 商定（`coercion_feature_team_2026-11-30/concept_d_record.md`）；
写了下标的结构作占位的参数、不写进候选：自决，`concept_D_node_plan_review_2026-12-10/FABLE_DECISION.md` 3.1】
- **R6.1 −200 怎样给结构项定类型**：用 Isabelle 自己的类型推断（`Type_Infer_Context.infer_types`，不开 coercion；标记计划 12.1 用的也是它），只对这个结构项跑，不看语句的其余部分。
  这次推断只用来挑拥有者的表（R2.1）与记下候选的 type pattern，不往语句里写任何东西；实例的表按写出来的形状查（6.3.5），不论这次推断成不成。
  写进语句的结构项由语句自己的引擎在原处定类型（开 coercion 时就是新引擎），所以凡是可能要插 coercion 的定型，都由语句的引擎做。
  不用新引擎单独推结构项：那会在整条语句解出之前定下结构项上的 coercion，读法依赖先后；−200 还会依赖 coercion 的开关，并往语句里插 coercion（R6.5 不许）。
  声明过的变量取声明的类型，常量取它的类型的一个新实例，写在结构项里的类型照常约束；绑定变量的 binder 的类型槽里有类型时（binder 上写的，在 D 区读之前抄进槽里）取那个类型，与声明过的变量一样。
  没有声明的变量、类型槽空着的绑定变量、λ 等部分在这次推断里是新的变量。【绑定变量取槽里的类型：Fable 决定 `PASS_BEFORE_D.md` 1.6】
  标记自己写的类型（`"K" :: "T"`）先拿下来，照类型推断的读法检查（缩写展开，`_` 是 schematic 变量）。推断得出的结构的类型只是一个类型变量时，结构的类型取写出来的这个类型；没有写时取被读的那个 concept 的类型。
  例：`fixes G :: "'a group" (structure)`；块的 `\<S>`；没有参数的多态常量（`sq⇘pset⇙`）。
  `G` 声明过、`H` 没有时的 `group.sub G H`：结构的类型由 `group.sub` 的类型与 `G` 的声明定为 `'a group`，拥有者是 group；`group.sub` 的实例的表按形状查到（6.3.5），不靠这次推断。
  `fixes O :: "'a ordered_group"`，`structure "O" :: "_ group"`：`O` 取声明的类型；`(x::'a) * y` 读成 `monoid.mult (group.monoid (ordered_group.group O)) x y`（那串视图照 R1 套上）。
  要测：单独推出的 type constructor 与语句的引擎在原处给出的相同；不同时只许报错，不许读成另一张表的条目。
- **R6.2 结构项怎样写进候选**：写进候选的只有不是在这个出现处写的结构，即标记的结构与块的 `\<S>`，以及实例的表的条目里结构拆出来的各部分。
  写了下标的结构不写进候选，是占位的第一个参数（6.4"占位"）；当场定的出现处，它照写出来的放进条目，连同它自己的位置约束与那串视图，下标的位置上照常报 typing。
  - 条目提到结构的每一处，写结构项的正文，不写 R6.1 推出的带类型的项。
  - 自由变量与这一批共用（按名字），绑定变量写成层号（census 之后改作占位的参数，6.7 的 E1 (c) 第 7 条），用户写的类型约束去掉；写法以 coercion 计划第 11 节为准。接口把写进候选的正文当作这一批在 `prepare` 时就有的正文来读，所以它由语句的引擎定类型，coercion 也在内。
  - 一个标记的结构项写进几个候选时，各处与标记写出来的那一处是同一个结构：类型用一个 written parameter 连起来，kind 经 `inst` 读它（R6.4）。
    结构只是变量时，按名字本来就共用一个类型；带常量的复合结构项怎样使两处的类型相等，在会话 coercion 2026-12-08 的规则下还要核（6.7 的 E1 (c) 第 4 条）。
  - 实例的表的条目照 `r` 的各部分写时，那些部分在 `r` 写下的地方推断一次、在所选的项里又推断一次；`r` 被丢掉，只留所选的项，所以两次不必相等。要测。
  - 候选的正文也经插入视图的那一步（R6.5）。
- **R6.3 不变式**：候选里的结构项是用户写的正文，不是 R6.1 推出的带类型的项；R6.1 的结果不进语句。
  旁表记着每个候选出自哪条来源；写了结构的占位，第一个参数是 `r`。同 key 的合并：pattern 在 −200 已知的在 −200 做，其余的由 kind 用 R4 的同一条规则做。
- **R6.4 标记的结构里拷贝的类型可能定不下来，最后检查时报歧义**
  【规则：Fable agent 决定，作者 2026-12-09 02:25 UTC「这个交给一个 Fable agent 去决策」；`concept_D_copy_type_message_decision_2026-12-09/DECISION.md`。
  仍然报错、文案只说歧义：作者 2026-12-09 10:37:08 UTC「批准」，答的是 `OPTIONS.md` 的建议】：
  - 本条的"拷贝"指标记的结构项里没有声明的变量、绑定变量、λ 等部分，即 R6.1 那次推断里换成新变量的部分。
    结构项写进候选之后（R6.2），它们的类型由语句的引擎推，kind 经 `inst` 读。规则与已批的文案不变；候选行里 `if K :: T` 怎样算，实现时照此重做。
  - 定不下来的是什么：一个标记总写明 concept（`"K" :: "T"` 的类型名，或 `C K` 的谓词），结构的类型的 type constructor 因此已知；拷贝的类型里可能留着推断参数。
  - 什么时候定不下来：占位的类型是候选的 type pattern 的 anti-unifier（E2），只有每个剩下的候选都在同一处把拷贝的类型里的推断参数连到出现处的类型时，它才连上。
    有一个候选不用这个结构（另一个来源的候选，或类型自带的那一条），它就什么也不连；推断定不了这个参数，匹配时 τ 的参数又当作固定，结构上的候选不论操作数取什么类型都匹配不上。
  - 不挡匹配的：候选自己不与出现处的类型共用的参数（模的标量的类型），pattern 照原样收下。
  - 报错：E2"最后检查"里出现处的类型已经全定的那一种，文案在 10.1"标记的结构里拷贝的类型未定"。
    这时几个项都对得上出现处的类型，文本没说要哪个：报的是歧义，候选行写出各自要拷贝取什么类型，末行叫用户写出其中一个项。
    不叫用户去标拷贝的类型：拷贝的类型标定之后，哪个候选胜出由候选的先后定，报错里看不出（作者 12-09 的追问：「你不是说类型已经定了，甚至都一样吗？」）。
  - 不改成"不报错、取第一个"：那是作者 2026-11-09 排除的按先后兜底（`OPTIONS.md` 第 4 节：`smon S ⟦structure⟧ ⟹ (m::nat) * n = k` 会悄悄读成 `S` 的乘法；结果会取决于先看哪个出现处）。
  - 例（原型上实测）：`group (group.sub G K) ⟦structure⟧ ⟹ twice (x::'a) = y`，`G`、`K` 没有声明，`twice` 也是 Isabelle 的常量：报歧义；标 `G :: 'a group`、`K :: 'a set` 或 `(group.sub G K :: 'a group)` 都读成 `group.sub.twice G K x`。
    `grp G ⟦structure⟧ ⟹ grp H ⟦structure⟧ ⟹ (x::'a) ⊗ y = z`：报歧义；标 `G :: 'a grp` 读 `G` 的乘法，标 `G :: 'b grp` 读 `H` 的。
- **R6.5 D 区与自动插入视图的那一步，各定什么**
  - 那一步不定 D 区读入用的任何东西；它在 D 区之后插视图。结构项的拥有者、候选的 type pattern 都由 R6.1 的单独推断给出（6.4"用到的数据"）。
  - D 区定"一处 notation 读哪个条目"。按哪个 concept 读一个结构，总是写出来的（标记、`C K`、块），或 R6.1 的推断得出的类型的拥有者。
    D 区给结构项定类型（R6.1）只是为了读它的条目，不改动语句；它不插视图，除了把一串视图套到它自己放进去的结构项上。
    只经视图才有类型的结构项在 R6.1 推断失败：实例的表按写出来的形状查（6.3.5），按类型读时它是占位的参数（R2.3），视图仍由那一步插。
  - 那一步什么都看不出时：按写出来的 concept 读的结构原样放进去，条目的头随后把它的类型定在那个 concept 的拥有者的类型上；按类型读的结构留在占位里，直到推断给它的类型定出 type constructor（R2.3）。D 区不猜。
  - −200 之后（R5 与引擎的决定），D 区按那时结构已有的类型，自己把那串视图写进所选的项。
  - 那一步后面的两个动作把定下来的触发形状看成普通的应用，把占位看成按记下的类型定型的头；别的视图都由它插，D 区造出来的位置也在内，包括 D 区写进占位旁表的候选：
    那一步在每个占位处，用这一批的同一张表与这个出现处的 binder，走它的每个候选的整个项（条目的头作用在结构上，那里本身就可能要视图）；
    一个占位的候选只走一次（按 indexname），候选里又遇到的占位照同一条规则走。候选里的位置也算进各变量的 concept（标记计划 12.1）。
    【自决，评审 `concept_D_node_plan_review_2026-12-10/RULING.md` 1.3，`FABLE_DECISION.md` 2.4；原型的 `insertion_pass` 现在只走这一批，要把占位旁表的候选也交给它】
    标记的类型约束 `(K :: T)` 要 `T` 的拥有者，所以那里插的正是 R1 套进条目的那串视图，一个标记的结构项处处是同一个意思。
  - 那一步从不在 notation 的候选之间挑；类型参数与占位由推断来定。
  - 例：`lemma "x ∈ Units⇘G⇙ ∧ monoid.Units G = {} ∧ group G"`，`G` 没有声明：`Units⇘G⇙` 是占位；那一步看出 `G` 是群（monoid 与 group 里最靠后代的），把视图插进 `monoid.Units G`；推断把占位定成 `monoid.Units (group.monoid G)`。

**R7.4 被永久遮蔽的条目**：6.3.3 第 7 条。对作占位参数的下标的结构不做。

**R7.5** 经视图来的条目并入时把 `\<S>` 换成视图项，再规范化；major parent 的视图现在也一样（6.3.2）【作者 2026-11-20 16:24 随并表顺序确认，`CONCEPT_DEFINING_CONTEXT_PLAN.md` 6.1】。

**R7.6 实例名作 key**：6.1"实例名是 key"。裸写的 `sub H` 要这个位置有提供 `sub` 的来源；没有标记的 `group G`、证明里的 fact、全局的 fact 什么都不提供，那时写 `sub⇘G⇙ H` 或 `group.sub G H`。

**两种写法不保证读成同一个常量。** 裸写的读第一个有条目对得上它的类型的来源（R4）；写了结构的读它自己的那个结构。
在一个 implicit structure 上、它的来源有这个 key 时，两者读同一批来源（R1）。D 区给的保证只有打印那一条（6.4"打印"）。

**对用户的几条后果**（例子没有运行过）
- 没有标记的假设不给 notation：`lemma assumes "group G" shows "x * y = y * x"` 的 `*` 读成 `times`（不出声，由 TAT 提示）；写了 `(x::'a) * y` 时是 Isabelle 自己的类型错误；`𝟭`、`⊗` 这类没有原常量的报"无候选"。
- 带下标的写法不看 fact：`fixes M :: "'a group"`，`assumes "monoid M"`，monoid 与 group 各有自己的 `pow`：`pow⇘M⇙` 读成 `group.pow M`（按类型）；要 monoid 的写 `pow⇘monoid M⇙`。
- 带下标而结构没写类型：有位置要它时读得出（`group G ⟹ x ∈ carrier⇘G⇙`；`lemma assumes "monoid G" shows "pow⇘G⇙ x n = x"` 读成 `monoid.pow G x n`）；什么都不给它定类型时报"类型未定"（R2.3 的 `hom` 的例子）。
- 标记在没有声明的结构上、另有候选不用这个结构（第二个这样的标记，或 Isabelle 自己对这个名字的读法）时，除了操作数的类型，还要写出结构的类型，或直接写出要的那个项（R6.4）。
- 上面的类型上的 refinement 的 key 按类型读不到：comm_monoid 有 `finprod`、group 没有，`G :: 'a group`，`finprod⇘G⇙` 只在 `'a group` 上有某个 concept 经 header 假设拿到它时才读得出；否则写 `finprod⇘comm_monoid G⇙`。
与改写之前的设计的对照在 `concept_D_notation_rewrite_team_2026-12-03/READING_CHANGES.md`。

### 6.7 按类型挑候选的引擎

【自决，小组 `wf_10bfad0f-fd5` 的 E 包（报告 `concept_D_remaining_questions_reports_2026-11-22/package_E_judge.md`），评审 `wf_508e7a28-b15`、复审 `wf_7532cb38-f70`；照现行设计重述：小组 `wf_3307468d-b55`（`RULING_R.md`）。原型里由 temporary placeholder check 实现（E1 (a)），node kind 还没写；还没做的见 11.4。
占位由 deferred node 接口来定（E1 (c)）；本节的规则不依赖由哪个推断来跑】

**E1 (a) 原型阶段占位由谁来定：session `Concept` 自己的一个 term check，叫 temporary placeholder check**（E1 (c) 的条件满足之后删去）
- 用 `Syntax_Phases.term_check'` 登记在 stage −1：在 stock 的 coercion 检查（−100）之后、stage 0 之前。Isabelle2026 与 AFP 都没有登记在这两个 stage 之间的 term check。
  它不改 session `Concept` 之外的任何东西，不复制引擎的代码，只调用已导出的 `Type_Infer_Context.infer_types`。
- context 里没有占位旁表时它返回 `NONE`。否则一轮一轮地做：
  - 每一轮在这个 check 收到的那一批项上跑一次 `infer_types`，占位是带着当前类型约束的 `Var`：开始是 −200 的 anti-unifier；细化之后是剩下的候选的 anti-unifier 的一个新实例；定下之后是选中的 pattern 的一个新实例。
  - 写进去的每个类型参数的 index 都高于这一批里已有的任何 index（位置约束用的参数可以是 index 0，`type_infer_context.ML:118-161`）；测试里要有"故意写 index 0 就失败"的一例。
  - 从这一轮的结果读出每个占位的类型（只看，不写回去），照 E2 逐个看；某次查看添了类型信息、还有没定的占位时再跑一轮。
  - 逐个查看到了不动点、还有没定的占位时，照 E2 的"一起查看"；它定下了什么就再跑一轮。
- 最后一轮之后：还有没定的占位就做最后检查（E2）、报错；否则用它自己的输出函数把每个占位换掉，从 context 里去掉旁表。stage 0 随后对这一批带类型的项再推断一次。
- 删去之前：它的标记也经 `Syntax_Phases.add_term_check_reports` 交出（6.4"位置的约定"）；E1 (d) 的读入里，它仍把剩着候选的占位定成 dummy pattern（E1 (d) 末条）。
- "逐个看"与"最后检查"这两个函数只写一次：现在由这个 check 调，以后由 node kind 调（E1 (c)）；那时删掉这个 check。
- coercion 关闭时，结果就是把每个占位写成它选中的候选之后 stock 推断的结果。
- **已知的缺口（只在原型里）**：coercion 打开时，−100 的 stock coercion 推断把占位看成一个类型是 anti-unifier 的变量；−1 时的决定可能添类型信息，而 −100 没见过它，所以结果可能与"把占位写成候选之后的 stock coercion 推断"不同。
  major parent 的视图第一版就登记成 coercion、Complex_Main 打开了 `coercion_enabled`（标记计划 12.1），所以这个缺口也到得了结构的位置。原型的测试要数出这种情形。
- 每一轮都重跑 stock 的推断（node 接口只推一次），这与 6.5 里反对"在 stage 0 做多轮重推断"的话不符；反对的理由（字段载体不跨轮）在不启用点号写法时不出现。
- 测试：每个输入都与"把占位写成候选的那个文本"在同一个 context 里的 `Syntax.check_terms` 比（接受与否，项带类型 `aconv`；pattern 模式下 stage 0 不做 β 化简，两边都先 `Envir.beta_norm`）。coercion 关闭时必须没有差别；打开时列出差别。
- 没有取的做法：在 stock 的 `infer_types` 里加通用钩子；照 adhoc overloading 放在 stage 0；放在 −100 之前。

**E1 (b) D 区的 node kind**（接口的条文以 coercion 计划第 11 节为准；E1 (c) 所列的依赖之外，都由接口满足）
1. `active` 只查 context 里有没有占位旁表，一批里没有占位时不遍历项；`recognize` 只认旁表里记着的占位，按 indexname 认，不按名字、不按类型里的参数（6.4"占位"）。
2. `examine` 与 `examine_final` 用同一个函数，没有状态、没有副作用，照 E2 答；`examine_final` 先逐个答（与 `examine` 相同），一个都定不下时，答 E2"一起查看"定下的（同一个 head 只答一次，等着里层占位的 R5 占位不放进去），其余答等：
   - E2 说等：等。
   - E2 说细化（τ 还不是剩下的候选的 anti-unifier 的实例）：细化成那个 anti-unifier。
   - E2 定下 `g`，`g` 把每个参数都用上：定下 `g`。
   - E2 定下 `g`，`g` 丢掉某个参数：τ 已是 `P(g)` 的实例时定下 `g`；还不是时先细化成 `P(g)`，引擎因类型变了会再问，那时定下 `g`。
   E2 的"定下时把 τ 与 `P(g)` 的一个新实例合一"：`g` 把参数都用上时，由引擎读所选的项时做到；丢掉参数时，丢掉的参数的类型照占位的类型算，所以由这次细化做到。
   答里的类型只用 schematic 类型变量与 written parameter 写，不写从 node 读到的类型（coercion 计划 11.2）。
   final round 里细化算作等，所以先细化、再定下的做法在 final round 里定不下。开着 coercion 时可能有这样的文本
   （`G = pick⇘K⇙ ∧ g G`，`G` 没写类型，`K :: 'a fam`，`g :: 'b grp ⇒ bool` 多态，`pick` 按结果的 type constructor 定、丢掉 `K`；会话 coercion 的预测，没有运行过）：
   那一轮别的 node 都定不下时，会以"类型未定"结束。不开 coercion 时到不了这一步（stage 0 没有副本）。
   这样的报错不出自用户的文本，而出自机制的先后，照作者的准则不接受【准则：作者 2026-12-10 否掉 `ITEM4.md` 留下的报错，「不是，你觉得这报错合理吗？？」；用到这里：`FABLE_DECISION.md` 2.1】。
   会话 coercion 给了通用的做法（E1 (c) 第 6 条）：应用一个决定时，所选的项最外层 λ 上写的类型与占位的类型里那个操作数的类型合一，在查看（`examine`）与 final round（`examine_final`）里都这样。
   它进来之后，kind 对丢掉参数的 `g` 直接答"定下"，所选的项的类型照 `P(g)` 的一个新实例写：最外层 λ 上写操作数的类型，体里写结果的类型
   （`empty_part⇘G⇙` 选 monoid 的条目时：`λs::?'e monoid. (monoid.empty_part :: ?'e set)`）；不再先细化。进来之前先细化、再定下。
   【自决，`concept_D_node_plan_review_2026-12-10/FABLE_DECISION.md` 2.1；会话 coercion 的决定 `coercion_feature_team_2026-11-30/stage3/abbrev_review/DECISION.md`；
   做法：`coercion_feature_team_2026-11-30/stage3/node_simplify/DECISION.md` 第 5 节第 4 条】
3. R5：参数里的 node 定下时，引擎再问包着它的 node；kind 每次从参数读出 `r`，现算候选（6.6 的 R5）。【通用的说法：自决，评审 `concept_D_overdesign_review_2026-12-05` 2.5】
4. 写进候选的结构项与它写出来的那一处是同一个结构：类型连在一起（6.6 的 R6.2），写出来的类型约束不抄。
5. `report`（final round 之后）：全部没定的占位一次报一个错，照 E2 的"最后检查"；E1 (d) 的读入里另照 E1 (d)。
6. `decided`：对引擎定下的每个占位，交回旁表里记下的位置上的 entity 标记（6.4"位置的约定"），自己不发。
7. 输出由引擎做：所选的项作用到参数上；6.11 包了谓词的，`C` 写在所选的项里。
   temporary placeholder check 在删去之前用 D 区自己的输出函数（E1 (a)）【自决，小组 `concept_D_trigger_positions_team_2026-12-05/RULING.md`】。
8. 带 coercion 时：每个被接受的批次都等于引擎对"把每个占位写成它的选择"的那段文本的读法（coercion 计划 11.1 的 R1；参数怎样读见 E1 (c) 第 1 条）；占位只在未解的子类型约束已经改变不了的类型上查看；有占位的批次不走跳过占位的捷径。
   最后核对时选中的候选对不上：引擎报它自己的错（E7），不重选。遵守 E2 的 kind 上还没有找到走得到这里的文本；真走到了，报给会话 coercion（它只核对 final round 里作出的决定：coercion 计划第 3 节第 27 条 D6）【作者 2026-12-10「可以」，取代他 2026-12-06 赞同的"重选"】。
9. 对自动插入视图的那一步读复合参数的那一条：占位的候选里写着的变量与推断参数算"外面管得着的"（标记计划 12.1）。
10. 引擎自己的报错经 D 区的 uncheck 印，占位印成用户写的 notation（E2 末条）。
- **coercion 必须独立于 concept**【作者 2026-12-03 在会话 coercion「绝对不能混进去！concept 可以依赖可以配置 coercion，但 coercion 必须独立于 concept」「如果是通用的是可以接受的，如果是特设/专门的，那就很难接受了」；concept D 在它的转录里核过】。
  所以上面各条是 D 区对"一个通用的接口"的要求，不是让引擎为 concept 特设什么。
- 某一条在接口里立不住时，先查原因在哪一边：在接口的，请会话 coercion 改成通用的做法；在 D 区设计的，D 区改自己的设计。不在 D 区绕弯，也不给用户加限制。
  【作者 2026-12-10「确认一下，为了采用 coercion，你这边不会要实现什么奇怪的别扭的东西吧？」「很多问题可能是 coercion 那边要去做的，而非你这边」】

**E1 (c) 由哪个引擎来定占位：coercion 加进 Pure 的 deferred node 接口**（`deferred_node.ML`，coercion 计划第 11 节）
【作者 2026-12-10「建议支持启用了 coercion 和不启用的模式，两种模式都要支持」「可以在不启用 coercion 时候 fallback to the deferred node 接口」；
取代 2026-11-09 的"在 dot_syntax 的两个推断引擎里做"：作者 2026-12-10「可以」；小组 `concept_D_coercion_rebase_team_2026-12-10/RULING.md`，Fable `concept_D_node_interface_decision_2026-12-10/DECISION.md`】
- 不开 coercion 时由 stage 0 的 `Deferred_Node.infer_types` 定，开着时由新引擎在 −100 定。D 区只写一个 node kind，两边共用；它的各个函数照 E1 (b)，调 E2 现有的函数。
- 依赖会话 coercion 的几件。都是通用的，由会话 coercion 定（要作者批的由它报）：
  1. 选中的项可以丢掉或重复参数：会话 coercion 已定（`coercion_feature_team_2026-11-30/stage3/abbrev_review/DECISION.md`，coercion 计划第 3 节第 26 条），还没实现。
     【作者 2026-12-10 在会话 coercion：「"参数使用恰好一次" 这个限制很强啊！」「你为了一个 baseline 去人为制造了一堆功能限制？？？」】
     D 区靠的是：每个参数在写下的地方、按 notation 那一处的许可读一次；丢掉的参数的类型照占位的类型（头上写的类型加细化的答；第 6 条进来之后，再与所选的项最外层 λ 上写的类型合一）；用到的参数在它落下的每一处各自插 coercion。
     所以它与 abbreviation 在读的先后与丢掉上相同，在用到的操作数的 coercion 插在哪里上不同。
     用到它的：写了结构而条目不提结构、提几次或把结构拆开的（6.4 第一步 (d)；6.6 的 R2.3）；丢掉或重复操作数的 λ 条目（6.4 第一步 (d)）。
  2. node kind 的回调 `decided`：已实现（coercion 私有树 `91a28a9`，连同 `Syntax_Phases.add_term_check_reports`）；PIDE 下的标记与悬停还要实测。
  3. stage 0 带 node 时类型错误照 Isabelle 平常的样子报（带 Operator/Operand）：已修（`ba65a01`）。
  4. 标记的带常量的复合结构项，写进候选的与写出来的那一处类型相等（6.6 的 R6.2）：未定。会话 coercion 2026-12-08 的规则下，写出的类型约束是 coercion 的目标，不是等式；
     D 区先测，先试把类型连同它的 type constructor 写出；确实不行时报给会话 coercion。
  5. `Refine`（细化）留着：会话 coercion 已定（`coercion_feature_team_2026-11-30/stage3/node_simplify/DECISION.md`）；以后拿 D 区的真实情形量，量不出好处、又没有文本要它时才去掉。D 区靠它做 E2 的细化。
  6. 所选的项最外层 λ 上写的类型，应用决定时与 head 在那个操作数上的类型合一（检查与 final round 里都这样）：会话 coercion 已定（同一份决定），与第 1 条一起进来、一起复审，还没实现。
     它解决 E1 (b) 第 2 条的 final round 问题；会话 coercion 先把那种文本录进它的测试 T11。
  7. 外层绑定变量不再写成层号，改作 node 的参数：会话 coercion 已定，census 之后与 D 区一起改，改之前通知 D 区。
     那时 D 区候选里提到外层绑定变量的两处（标记的结构项正文、实例条目里拆出来的部分），把这些变量作为占位的参数交出（6.6 的 R6.2）。
  接口改了 kind 跟着改，E2 的规则不变。
- 删去 E1 (a) 的条件：第 1 至 3 条做完；node kind 在 Main 上通过 `Concept_D_Dev` 的全部测试，每个输入都与把选择写出来的文本比（E1 (a) 的测试办法）；
  Complex_Main 上加 `options [coercion_legacy = false]` 跑同样的比较，列出差别，每处用 coercion 计划 11.1 的 R1 说明。
- 过渡期（开着 coercion 而 `coercion_legacy` 为 `true`）：含 node 的 batch 也由新引擎读，没有 node 的由原版读（会话 coercion 的决定，coercion 计划第 3 节第 27 条 D1；已提交，coercion 私有树 `8512494`）。
  所以这样的 theory 里，一条语句由哪个推断读，取决于它有没有占位，也就取决于 −200 是否当场定下了它的记号；要整个 theory 都由新引擎读，在 theory 头上写 `options [coercion_legacy = false]`。这是 feature coercion 过渡期的做法，D 区不另做什么。不为这种设置留 temporary placeholder check。
  【作者 2026-12-10「过渡期的事情全部交给你自决」；自决：那个检查有 E1 (a) 的缺口，夹在 −100 与 0 之间会破坏 coercion 计划第 8 节 P2 的前提，又只为一个 TR4 之后就不存在的设置】
- 实现之前 D 区的原型仍用 E1 (a)。合并 coercion 进 concept 的私有树见 6.5。

**E1 (d) 只问"类型对不对得上"的读入**【自决；用处是 `concept_instance` 第 1 步一条一条试类型线索（C 区文件 5.1 第 1 步，今天是 `can (Syntax.check_terms ctxt) …`，改调下面的检查函数）】
- 本质：有的调用方读一批项，只是为了问"加上这条类型线索之后，类型还对不对得上"，不要读出来的项。对这种读入，"类型未定"不算读不通。
- D 区提供一个检查函数（名字待定，11.3）：收一批项，答"类型对不对得上"。它设 D 区自己的开关，把 context 设成不可见（`Context_Position.set_visible false`，Isabelle 自己试着读声明时的做法，`Isar/specification.ML:106-109`），跑 `Syntax.check_terms`；试读不报任何标记。
  - 算作对不上的：stage −200 当场的报错（没有任何来源提供这个 key；`k⇘C K⇙` 而 `C` 没有 `k`；下标前面不是名字类 key）；一个占位的候选被类型全部排除（"没有候选对得上"）；E2"一起查看"的顶层定住失败（没有哪种组合通过类型检查）；Isabelle 自己的类型错误。
  - 算作对得上的：操作数或结构的类型未定；类型已定而几个候选分不开的歧义。它们由调用方最后那一次照常的读入来报。
- 调用方只得到"对得上与否"，不得到读出来的项。
- 用处：`concept_instance` 第 1 步试每条线索时用它，最后一次读入照常。
  例：`concept_instance (in group) sub: group where carrier = H  mult = mult … if closed: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H" … for H`，`H` 没写类型。
  `x * y` 有群的与 `times` 两个候选；只读必须读得通的那一部分时它的类型未定。没有这种读入的话，每次试读都因此失败，每条线索都被放下，这条本来读得出的声明最后报"类型未定"。
  有了它，线索 `carrier = H`、`mult = mult` 都留下；最后一次读入时 `H :: 'a set`，`x * y` 是群的乘法。
- 怎样做，不向引擎要任何东西【自决，`concept_D_node_plan_review_2026-12-10/FABLE_DECISION.md` 2.6；先例：dot_syntax 用自己的 exception 结束一次检查（coercion 计划 11.8 的 `LEARNT`）】：
  在这样的 context 里，node kind 的 `report` 看到它每个没定的 node 都还剩着候选时，抛 D 区自己的一个 exception；否则照常报错。检查函数接到这个 exception，就算对得上。
  `report` 只在这一批没有类型冲突地解出之后才被调到（stage 0 走完之后；−100 解出副本之后），所以这时类型确实对得上。
  代价：这种读入里引擎之后的 check stage 不跑；别的 kind 有没定的 node 排在前面时，它的报错先出，这条线索算对不上。
  这种读入只由 D 区自己的开关打开，不由 `allow_dummies` 打开：Isabelle 用 `allow_dummies` 试读几棵语法树（`syntax_phases.ML:422-424`），那里若也不报"类型未定"，留下哪几棵树就变了。
- temporary placeholder check（E1 (a)）删去之前仍用旧做法：剩着候选的没定占位由它定成 Isabelle 的 dummy pattern（`Pure.dummy_pattern`，`term.ML:1077`），作用到参数上，并设 `Proof_Context.allow_dummies`（`proof_context.ML:771-783`）。
  【旧做法：自决，2026-12-04；评审 `concept_D_marks_positions_review_2026-12-06` S15】

**E2 决定规则**
- **原则**：一个占位只在"不论它的类型以后怎样补全，凡有读法的补全读法都相同"时定下。补全是这一批的类型的补全；"有读法"指这一批的每个占位在那里都有读法。这保住作者 2026-11-09 的"定不下来的报错、不按先后兜底"；它只是把一些类型没标全的输入读成它们标全之后本来的读法。
- **类型完全确定时的读法是什么**（下面的做法要守的标准）：
  - 没有写结构：按来源的先后，第一个有读法的来源给出读法；一个来源的读法是它的各个 concept 的共同读法；一个 concept 的读法，是它在这个来源的结构上的条目里照 R4 挑出的那条（匹配 τ 的里面最具体的；不唯一就是错）；
    同一个来源的几个 concept 读法不同是歧义（条目都不匹配 τ 的 concept 没有读法，不算在内）；所有来源之后是类型自带的那一条。
  - 写了 `k⇩∅`：只有类型自带的那一条，几个原常量之间照 R4 挑（匹配 τ 的里面最具体的；不唯一就是错）。
  - 写了结构：同上，只在 6.4 第一步 (c) 第 1、2 条的那些来源上，没有类型自带的那一条；或按类型读（R2）时，结构的拥有者类型上各个候选 concept 的共同读法。
  - 结构对得上的实例的表里的条目，在上面每一种里都添上（6.4 第一步 (c)）：它与同一处的其余读法不同时是歧义，不靠 R4 的具体程度排在谁前面（11.2 第 11 条）。
- **−200 为每个占位记下**（R5 的占位，候选由 kind 每次重算，E1 (b) 第 3 条）：候选（项 `g`；它在这个位置的 type pattern `P(g)` 就是 `g` 的类型）；候选之间的先后：
  - 没有写结构：靠前的来源的候选在靠后的来源的之前；同一个来源、同一个 concept 的条目之间，`P(g)` 是 `P(h)` 的严格实例时 `g` 在 `h` 之前（R4）；同一个来源里不同 concept 的候选之间没有先后；
    类型自带的排在所有来源之后，它们之间，`P(g)` 是 `P(h)` 的严格实例时 `g` 在 `h` 之前（R4）。`k⇩∅` 的候选只有类型自带的，照同一条。
  - 写了结构（6.4 第一步 (c) 第 1、2 条）：同上，只在那几条来源上。
  - 按类型读（R2）：同一张表内照 R4；不同 concept 的候选之间没有先后；不同拥有者的候选之间没有先后。
  - 实例的表里的条目（6.4 第一步 (c)）：与同一处的其余候选之间没有先后。
  - 带类型的项相同的候选各自记下，各有自己的先后（照上面三条），不并成一个；它们给出同一个读法（"类型完全确定时"与 (i)、(ii) 里的"类型实例"已经这样算）。报错里列候选时，项相同的只列一行。
    【自决，小组 `wf_3307468d-b55` 留的选择，评审 `wf_f045b628-a6e` 之后定：并成一个的话，下面 (ii) 的例子定不下来，"类型完全确定时"的规则还会对每个 concept 读法相同的输入报歧义】
- **用词**：候选的项是它作为这个出现处各个参数的函数（写了结构时 `r` 是第一个参数）；不同拥有者的不提结构的候选因此项不同，不并成一个读法（6.6 的 R2.3）。
  τ 是占位当前的类型，其中的推断参数还可以被实例化。"剩下的候选"是 `P(g)` 还能与 τ 合一的那些（含 sort）。`g` "匹配" τ 指 τ 是 `P(g)` 的实例（τ 的参数当作固定）。
- **类型完全确定时**：在匹配 τ 的候选里，留下"没有别的匹配候选排在它前面"的那些；它们给出同一个带类型的项，那就是读法；没有候选匹配，就没有读法；否则是歧义。没有写结构、每条来源只有一个 concept 时，这就是"第一个匹配的候选"。打印问"读回来会选中哪个"调的是同一个函数（6.8）。
- **看一个占位**：剩下的候选 `g` 在这时定下：其余每个剩下的候选 `h`，要么它的项是 `g` 的项的类型实例，要么它赢不了。
  "赢不了"：在 τ 与 `P(h)` 合一得到的类型上（其中的参数当作固定，带着合一给它们的 class），有一个排在 `h` 之前、项是 `g` 的项的类型实例的候选匹配；这个候选可以是 `g` 自己。
  这就是上面原则的字面：每个有读法的补全，都是某个剩下的候选读得出的那个类型的实例；在那里，排在最前面的匹配的候选都给出 `g` 的项。
  不另问"`g` 在 τ 上匹配"：τ 里还没定的变量不带 class，这样问会把每个自己的类型变量上写着 class 的候选挡在外面（哪怕只写着 `type`）。
  定下时把 τ 与 `P(g)` 的一个新实例合一（在接口上怎样答，见 E1 (b) 第 2 条）。否则，τ 还不是剩下的候选的 anti-unifier 的实例时，与它合一（细化）。再否则，等。"只剩一个就定"与类型确定时的规则都是它的特例。
  代价：`g` 在 τ 上还不匹配时就可能定下；之后类型对不上时（那时没有任何读法），报的是 Isabelle 的合一错误，里面点名选中的项，不是最后检查的 A1。其余候选的项都是 `g` 的项的类型实例时定下，本来就会这样。
  【裁定 `concept_D_design_review_2026-12-11/RULING.md` 4.1；代价：作者 2026-12-11 12:18 UTC「交给你自决了」，concept D 定照这条定法，不另问"`g` 在 τ 上匹配"】
  例：`'a monoid` 上（monoid 没有 `⊗`），refinement `A` 把 `⊗` 绑到 `A.op`（`'a ⇒ 'a ⇒ 'a`）；`B1`、`B2` 经 header 里的 `A \<S>` 拿到它；
  `B1` 另有 `notation h1 (infixl "⊗" 70)`，`h1 :: 'a ⇒ 'b ⇒ 'a`；`B2` 另有 `notation h2 (infixl "⊗" 70)`，`h2 :: 'b ⇒ 'a ⇒ 'a`（都是另一个 key，允许）。
  `x ⊗⇘M⇙ y`，`M :: "'a monoid"`，`x y :: 'a`：每个 concept 都读成 `A.op`。`h1`、`h2` 的项都不是 `A.op` 的实例；它们赢不了：在它们读得出的类型上，与它同表的那一份 `A.op` 排在它前面（R4），也匹配。所以定成 `A.op`。
- **排除**：候选的 type pattern 不再能与 τ 合一时退出"剩下的候选"，此后不再回来。−200 时不写结构的写法不排除任何候选；按类型读时，6.3.9 的第一条（拥有者有这个 key 名就只用它的）在造候选时就用上，它只看 key 名与拥有者。
- **anti-unifier**：各 type pattern 的最小一般化，按结构算，相同的一组不同成分给同一个变量，新变量是推断参数。
  新变量带的 class：各成分都是 concept 类型时带 `concept`（按类型读的占位的结构那一位，R2.3、R5），否则不带。定下不靠它："看一个占位"在别的候选读得出的类型上问。
  例：6.6 R4 的 `foo :: 'b ⇒ 'c ⇒ 'c`（块的条目，排在前面）与 `plus :: 'a::plus ⇒ 'a ⇒ 'a`，`(m::nat) + n`：在 `plus` 读得出的类型 `nat ⇒ nat ⇒ nat` 上 `foo` 也匹配，读成 `foo`；`foo :: 'b ⇒ 'c::plus ⇒ 'c` 时一样。
  `x - (A :: _ set)`，块的 `h1 :: 'b ⇒ 'c::ord ⇒ 'c` 与 `minus`：在 `minus` 读得出的类型上，那个还没定的类型经 `set` 的 arity 得到 `type`，`h1` 在那里匹配，读成 `h1`。
  出现处的类型不属于任何候选要的 class 时（`fixes R :: "nat pad" (structure)` 下的 `(b::bool) + c`），最后检查报 10.1 的 A1。
  时间：每个新变量约 0.1 微秒以内（2026-12-11 实测，`concept_D_fixes_review_2026-12-10/d1_time_*.txt` 的基准列）【作者 2026-12-12 09:02 UTC「签收」】。
  【sort `concept`：自决，小组 `wf_3307468d-b55`，没有 record extension 之后，占位对一个拥有者还没定的结构，能告诉类型推断的只有这一点，没有它 `carrier⇘quotient N⇙` 读不出。
  新变量不带别的 class：裁定 4.1】
  它是"每个还可能的候选都蕴含的那部分类型"，在定下任何东西之前交给推断：−200 时是占位的类型；查看时，τ 还不是它的实例就与它合一。它从不用来做决定。
- **最后检查**：只做一次，在不动点之后（这一批遍历完，没有待做的查看，最后又把每个没定的占位看过一次）。**没定的占位都是错误**，一次报出，每个占位一段，按文本里的位置排（位置取自旁表）。每段的文案由最后的 τ 上剩下的候选决定（各句在 10.1）。
  最后的 τ 里还没定、不带 class 的变量，这里一律按 object logic 的 base sort 看：推断接着就这样定它们（`Type_Infer.fixate`），所以只要 `type` 的候选对每种补全都匹配（复审 `rereview/RULING.md` C6、`RULING2.md` R3-7）：
  - 一个都不剩：没有候选对得上它的类型（10.1"类型已定、但没有候选对得上"，`k⇩∅` 的是它的变体）。
    按类型读、结构在 −200 没有类型（R2.3）时看结构现在的类型：没有 type constructor，或没有候选对得上它而有候选的结构类型带着这个 type constructor，是 10.1 A1 的 R2.3 变体（`(if G :: …)` 行、末行请标 `G` 的类型）；
    没有候选的结构类型带这个 type constructor（它出自文本），是"这个类型上没有 concept 提供它"。【复审 `rereview/RULING.md` C3，D 区定】
    代价：带着候选的 type constructor 的类型可能出自候选，也可能出自文本别处，最后检查看到的数据一样，分不开：`x ⊖⇘G⇙ y ∧ G = (H :: bool om)` 也报 R2.3 变体，末行请标 `G` 的类型，虽然文本已经定了它；照标了之后，报"这个类型上没有 concept 提供它"。要分开得记下类型从哪来，为少见的情形加机制。
    【复审 `rereview/RULING2.md` 第 4 节 (a)；dev 的 `Explicit_Test` 钉了这段全文；作者 2026-12-12 08:56 UTC「第六条你自决」，concept D 定保持这段报错，不记类型的来源】
  - 两个剩下的候选都匹配、彼此没有先后、项也不是彼此的类型实例：出自不同的 concept 时（按类型读，或同一个来源的几个 concept；pattern 相同与否都一样），是 10.1"带下标、按类型读出两个意思"或"没有写结构、同一个结构的几个 concept……"那句；
    符号出自同一张表、或都是类型自带的那一条，声明的 pattern 不同而都对得上时（含实例化之后才变得相同的，R4），是 A2（`k⇩∅` 的是它的变体）；名字没有 A2，同一张表里的两条是下面两种冲突之一；
    出自同一张表、由几个 concept 带来，符号的声明的 pattern 相同、名字不论类型时（6.3.3 第 2 条的第 2 类来源，原型还没做，见 11.4），用 10.1"没有写结构、同一个结构的几个 concept……"那句；
    读它们的那张表里，同一个 concept 在互不导入的两支 theory 里各把这个 key 绑了一次、合并后两条都算数时（6.12 的 (6)；经标记或块读到的也一样），用 10.1"同一个 concept 在两支 theory 里各绑了一次"那句，点名绑它的那个 concept；
    挂在同一个常量上的几张实例的表在实例上下文之外各给一个项的（6.3.5），用 10.1"带下标、按类型读出两个意思"那种。
  - 否则是类型未定【第 3 条：Fable agent 决定，见 R6.4】：
    1. 按类型读、`r` 的类型没有 type constructor（R2.3）："`r` 的类型未定"（10.1"带下标、结构的类型未定"）。
    2. 出现处的类型（τ 去掉下标的结构 `r` 那一位）还有没定的部分：操作数的类型未定（10.1 的"类型未定"，编号 B7，与它的变体）。
    3. 出现处的类型已经全定，剩下的候选里有不匹配 τ 的：读法取决于标记的结构里拷贝的类型，而它定不下来（R6.4）。报歧义，不点名哪份拷贝（10.1"标记的结构里拷贝的类型未定"）。
       每个不匹配 τ 的候选，候选行写出它要的拷贝类型：把 τ 与它的 pattern 合一；合一实例化了 τ 的一些参数（换成不是参数的类型、与 τ 的另一个参数等同、或 sort 变窄）；它用到的拷贝里（按来源的先后）第一个类型含这种参数的那份，取合一给它的类型。拷贝的类型经 `inst` 读（R6.2）。
    第 3 条里不匹配的候选总有这样一份拷贝：剩下的候选若都匹配 τ，这个占位要么已经定下，要么是上一条里的歧义；剩下却不匹配的候选要实例化 τ 的参数，这些参数只能在拷贝的类型里。
  - R5 的占位，它等的占位里有没定的时，只报里面的。
- **结果与查看的先后无关**（论证在 E 包的报告 E2 (e)，没有测试过；候选的记法改动后要重核）：查看是占位与 τ 的纯函数；每次定下或细化只添在每种有读法的补全里都成立的约束。
  一起查看（下一条）的每一遍都在同一个类型状态上看所有占位，每一轮的试都在同一个状态上做，一组合一的解与先后无关；所以结果只是（候选，类型）这个集合的函数。
- **一起查看**：逐个查看到了不动点、还有没定的占位时，把没定的占位放在推断留下的类型上一起看。
  - 一遍"看"：在一个局部的类型状态上，每个没定的占位先去掉 pattern 不再能与它的类型合一的候选（一个都不剩就是失败），再照上面"看一个占位"：定下时把类型与 `P(g)` 的新实例合一，细化时与 anti-unifier 的新实例合一；一遍里的合一都在这一遍的查看之后做，合一失败就是失败。重复到不再变（"定住"）。
  - "试"占位 `p` 的候选 `g`：在定住的状态上把 `p` 当作定成 `g`，类型与 `P(g)` 的新实例合一，再定住；失败就把 `g` 从 `p` 的候选里去掉。只试类型与别的没定的占位共有类型变量的占位（别的试不会失败）。
  - 定住，在同一个状态上做完所有的试，去掉失败的，再定住；重复到没有试失败。这时定下的就是定下；细化不传出去。顶层的定住就失败时，没有哪种组合通过类型检查，照旧报错。
  - 合一都用 Isabelle 的 `Sign.typ_unify`（带 sort，经 arity 判断 class）；不列举组合，不按先后选。
  - 保证：一个候选只在不属于任何通过类型检查的组合时才被去掉；所以去掉之后的查看仍守上面的原则。
  - 还剩的限制：从不同时试两个候选。例：`⋄` 有六个不排先后的候选 `A ⇒ B ⇒ bool`（A、B 是 nat、int、real 里不同的两个），`a ⋄ b ∧ a ⋄ c ∧ a ⋄ d ∧ b ⋄ c ∧ b ⋄ d ∧ c ⋄ d` 没有读法，六处都报"类型未定"。
  - 最后检查与它的各句不变；只有部分占位定下时，报错只有其余的段。
  - 例：`⊗` 的候选在 `nat` 上与带 `'a::linordered_idom`，`⊛` 的在 `bool` 与 `int` 上，`(x ⊗ y) ⊛ z`：试 `⊛` 的 `bool` 时 `⊗` 一个候选都不剩，去掉；`⊛` 定成 `int`，`⊗` 随之定成带 `linordered_idom` 的那个。
  - 时间（2026-12-12 在原型上实测，`concept_D_design_review_2026-12-11/shared_placeholders/MEASURED_2026-12-12.md`；机器负载 6–12，同一文本两次之间可差一倍）：
    - 没有卡住的占位时，一起查看一次都不进去（计数器实测）。
    - 上例 `(x ⊞ y) ⊛ z`：8 次查看、约 38 次小的合一，每次读比标了类型的同一段文本多 75–100 µs（约 640–710 µs 对 560–640 µs；写成显式常量的孪生文本约 420–430 µs）。
      这里面含多出来的一轮类型推断：原型在一起查看定下之后再推断一遍（2 轮对 1 轮）。
    - 卡住而什么都排除不了（N 个占位共用一个类型、各 2 个候选，结局是报歧义）：查看次数正是 N + N·2·(N−1)，随 N 平方增长，没有上限。
      一起查看本身：N = 30 约 12–15 ms，N = 50 约 24 ms；整个读到报错 N = 30 约 20–30 ms，其中造报错与推断本身花的与试差不多。
  【Fable 决定 `concept_D_design_review_2026-12-11/shared_placeholders/DECISION.md`（三个 Opus 设计者，作者「你自己傻了你可以 run Opus agents」）；读法的变化与还剩的限制：作者 2026-12-11 12:19 UTC「交给你自决」，concept D 定照此做，不搜索组合；
  卡住时的时间先实测（作者 2026-12-12 09:05 UTC「run an Opus agent 先测量」），【已知，暂未签收】：作者 2026-12-12 09:24 UTC 在会话 B3「请把所有的代价都列为已知，暂不签收」】
- **报错里的占位印成用户写的 notation**：语句的引擎（不开 coercion 时 stage 0，开着时新引擎）在占位还没定的时候发现类型冲突，它的报错里会出现占位这个 `Var`。D 区的 uncheck 按 indexname 查旁表认出它，印成用户写的那个符号或名字，写了结构的连结构一起，`k⇩∅` 印回 `k⇩∅`。原型的测试要有这样一例（几个候选的 `assumes "sub"`，6.11）。

**E3 性能怎样测**：用 dot_syntax 的 G6 那套办法：同一个进程里放补丁过的文件的几份复制，其中一份 stock、一份完全相同的对照，给出噪声带；正反两个方向各跑；concept 的文本与它写成显式常量的孪生文本相比；计数器只在观察用的构建里有。
要量的文本与热路径的清单在 E 包的报告 E3；另加：带占位的一批经 node 接口的开销（不开与开 coercion 两种），与开 coercion 时结构参数的子类型约束推迟 node 的情形。
对照：同样的文本走 temporary placeholder check。门槛的数字等测出数据后由作者定。自动插入视图的那一步自己的开销已量过、已批（标记计划 12.1）。

### 6.8 打印的细则

【自决，小组 `wf_10bfad0f-fd5` 的 P 包（报告 `concept_D_remaining_questions_reports_2026-11-22/package_P_judge.md`），评审 `wf_508e7a28-b15`；照现行设计重述：小组 `wf_3307468d-b55`（`RULING_P.md`）。原型里已实现，还没做的见 11.4】

**原则**：打印对"什么算数"没有自己的规则，它调读入的函数：一个位置的来源列表（6.3.7、6.3.8）；`k⇘r⇙` 的读法（标记计划 4.4；6.3.9；6.6）；类型已定时的规则（6.6 的 R4、6.7 的 E2）；实例的表（6.3.5）；
major parent 的视图则用自动插入视图的那一步的判断与插入（标记计划 12.1）。所以读入的每条规则不必重述就适用于打印，读入的规则变了，打印跟着变。
打印不为 notation 另跑类型推断：它的判断用被印的项的实际类型，只需要"类型已定时"的那条规则，与占位由哪个引擎来定无关。

**P1.1 printing table，印哪个下标，下标可以省掉哪些视图**
- **行由表算出，不由命令写**：每个 concept 建好的表的每个条目、每张实例的表的每个条目，各照 P1.2 的公式给出一行；符号的每个原常量给出一行不带结构的；名字的类型自带的那一条不给行：concept 机制接管这个名字的地方由 `printable_const` 的钩子印限定名（6.4 第 4 步），别处 stock 自己印；
  登记表里每个被顶替的 indexed 常量给出一行，结构是它的第一个参数（`mult ?R`，key 是它的模板 key；`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4"打印"）。
  行不是 theory 数据，不参与合并；用到时算、缓存，所出自的 theory 数据的值还是 `pointer_eq` 时有效。pattern（不计变量名）、key、结构 pattern 都相同的行是一行，它记着是哪些 concept 的表给出了它。
- **一行里有**：头常量、pattern、key、结构 pattern（P4）、那个 concept 的集合。
  例：monoid 的表给出（`monoid.Units ?R`，key `Units`，结构 `?R`）；group 的表给出（`monoid.Units (group.monoid ?R)`，`Units`，`?R`）。`monoid.Units (group.monoid G)` 两行都匹配，结构项分别是 `group.monoid G` 与 `G`。
- 第 3 步试 6.4 列的那些结构项，每种写法都调读入验过；印出来的下标因此总是验过的。
- **紧挨在结构项 `K` 上面的 major parent 视图**：从 `K` 在运算里的位置往上走，遇到的 major parent 视图常量的应用，直到第一个不是这种应用的子项为止。带下标 `K` 的写法不把它们印出来时，叫省掉它们（或因匹配到的行的条目里含着它们，或因 `K` 是从一串视图上剥下来的）。
  **这样的写法只在印出来的文本自己定得下 `K` 的 concept 时才许印；否则不印，改试别的写法或那串视图上再往上的一个结构项。`show_concepts` 打开时一律不印。** 定得下有两种情形：
  （一）隐藏视图的那一步在"把候选的视图都去掉"的文本上，判断出 `K` 属于拥有 `K` 的类型的那个 concept；
  （二）写法是 `k⇘C K⇙` 而 `C` 的类型就是 `K` 的类型（`C` 是这个类型的拥有者，或这个类型上的 refinement），那时读它 `K` 被约束到 `C` 的类型，视图出自 `C` 的条目。
  【自决，小组 `wf_3307468d-b55`：使下标里省掉的视图与隐藏的那一步藏掉的一样可靠（读回来不需要类型标注）；第二种是评审 `wf_f045b628-a6e` 之后加的，它使 `Units⇘group ?G⇙` 可以印，不必露出视图常量】
  - 缘由：读 `k⇘K⇙`、或 `C` 在 `K` 的类型之上的 `k⇘C K⇙` 时，那些视图是照 `K` 的 concept 补回来的：`K` 的类型已知时由 D 区，`K` 是没有声明的变量时照推断给它的类型（R2.3），视图由插入视图的那一步按它看出的 concept 插。
    所以印出来的文本自己要定得下 `K` 的 concept。
  - 条目里面不紧挨着 `K` 的视图属于声明这个 key 时的条目，随 notation 一起印：ring 的 `a +⇘R⇙ b` 代表 `monoid.mult (group.monoid (ring.add R)) a b`。带 qualifier 的视图不算省掉：`order.le (ordered_group.ord K) x y` 印成 `x ⊑⇘K⇙ y`。
  - 例：`fixes G :: "'a group"`：`Units⇘G⇙`。`∀H. monoid.Units (group.monoid H) = {}`，binder 的类型没印出来：`∀H. Units⇘group H⇙ = {}`（第二种）。
  - 它防的是：`P (group.finprod G A f) (monoid.finprod (group.monoid G) A f)`，`P` 是没有 notation 的常量，`G` 是上下文没有 fix 的自由变量。没有这个条件会印成 `P (finprod⇘G⇙ A f) (finprod⇘monoid G⇙ A f)`；
    读回来时 `monoid G` 把 `G` 定成幺半群，`finprod⇘G⇙` 随之读成 monoid 的，成了另一个项而不报错。有这个条件印成 `P (finprod⇘G⇙ A f) (finprod⇘group.monoid G⇙ A f)`，读回来正是原来的项。
- **`k⇘C K⇙` 里的 `C`**：在给出匹配到的那一行的各个 concept 里（`K` 是从一串视图上剥下来的时，是被剥的那个结构项所在的那一行），最一般的在前（祖先先于后代），再按全名；取第一个使 `k⇘C K⇙` 读得回去的。
  例：`finprod⇘monoid G⇙`；`x ⊑⇘div_monoid M⇙ y`；`structure "G" :: "_ monoid"` 之下 group 自己的 `finprod` 印成 `finprod⇘group G⇙`。
- 例：`structure "K" :: "'a ordered_group"`，`order.le (ordered_group.ord K) x y` 匹配 order 的行（结构 `ordered_group.ord K`）与 ordered_group 的行（结构 `K`）；第 2 步通过，印 `x ⊑ y`。没有标记时照 (二) 印 `x ⊑⇘K⇙ y`。

**P1.2 项是 λ 的条目怎样匹配**
- key 有 `n` 个槽位（名字是 0）的条目 `e`，pattern 是 `e[\<S> := ?R] ?a1 … ?an` 的 β 范式，变量都是新的。
- 只有结果的头是常量、且结果含每个 `?ai` 时才有这一行；λ 丢掉某个绑定变量的条目只供读入。不含 `?R` 的 pattern 没有结构。一个变量出现两次时 pattern 是非线性的。
- Net 只作过滤，`Pattern.match` 定；走项时遇到 binder 用新的自由变量打开。
- 第 2、3 步对每种条目同样地验：读入选中的候选作用到槽位的参数上、β 化简之后，要与匹配到的子项 `aconv`。
- 例：group 的 `notation` 条目 `⊛ ↦ λx y. monoid.mult (group.monoid \<S>) y x` 给出 `monoid.mult (group.monoid ?R) ?a2 ?a1`；`G` 有 group 的标记时 `monoid.mult (group.monoid G) b a` 印成 `a ⊛ b`
  （它也匹配 `*` 的行；自己的条目排在经 major parent 拿到的之前，6.4 第 2 步"几个 key 都可以时"）。
  `λx. f \<S> x x` 给出 `f ?R ?a1 ?a1`，匹配 `f G a a`，不匹配 `f G a b`。`λx y. f \<S> x` 没有行。

**P1.3 参数比槽位多或少**
- 对 `h t1 … tm`，`h` 的每一行与前缀 `h t1 … tj` 比，`j` 是这一行 pattern 的参数个数（符号：结构参数加槽位；名字：只有结构参数，所以 `monoid.mult G x` 印成 `mult x`【作者 2026-11-15「赞同」】），只比 `j ≤ m` 的；每个匹配的前缀都交给第 2、3 步；选中的前缀成为触发形状，`t(j+1) … tm` 照旧作用在它上面。
  例（`G` 有标记）：`monoid.mult (group.monoid G) f g x` 印成 `(f * g) x`。
- 中缀的运算参数不足时，照 stock 印成 section 作用到已有的参数上：`(*)`、`(*) x`、`(*⇘K⇙)`（6.12 的 (5)）。
  非中缀、不绑定变量的模板，参数不足只会来自打印器自己在所有 uncheck 之后做的部分 η 收缩；print translation 把缺的参数补成新的绑定变量，造 Isabelle 的 `_abs` 语法，名字取自 `Syntax_Trans.variant_bounds`（下标也算进去，免得与结构的名字相撞），不造项层的 `Abs`（它会再被 η 收缩，成循环）。
  binder 的模板不走这一条（它的触发形状本来就比槽位少一个参数）。

**P1.4 名字的 print translation**
- 一个 print translation，登记在 `Pure.concept_notation` 上，是两个 parse 钩子与 `_concept_name_index` 的 parse translation 的逆；它不做任何决定。
  符号的 key：查模板登记表得知下标排在第几位，放 `_concept_noindex`、`_concept_original`（体是记号 `concept_original`）或 `_concept_index $ s`，再接其余的参数。体是 `Bound 0` 的名字：`Free (k, dummyT)` 作用到参数上，印成普通标识符；裸名字因此不带实体标记，原型接受这一点。带结构的名字：`_concept_name_index $ Free (k, dummyT) $ s` 作用到参数上。
- 裸名字的判定（读入的钩子与裸印共用）与带下标的名字的判定就是 6.4 第 2、3 步里的；`printable_const` 经它的钩子只挡 concept 机制接管的名字（6.4 第 4 步）；绑定变量按打印器将要给它们的名字比。
- 名字过不了第 2 步时先试第 3 步，再到第 4 步。

**P1.5 uncheck 放在哪个 stage，输出怎样是类型正确的，各个动作的先后**
- `Syntax_Phases.term_uncheck 2 "concept_notation"`：在 stage 0（`standard`，它折回 abbreviation；`improvement`；`adhoc_overloading`）与 stage 1（`case`）之后，stage 98（`pattern_syntax`）之前。
- `Pure.concept_notation :: ('a ⇒ 'b) ⇒ 'a`，在 `pure_thy.ML` 里声明；payload 的 binder 带着运算的类型，所以触发形状有运算的类型；读入不受影响（那里它的头是 `dummyT`）。
- 一次调用依次做：
  1. 项里已有 `Pure.concept_notation` 或打印记号常量 `hidden_view`（规格 3.5）时原样返回。检查过的项里两者都没有，所以这样的项是这个函数自己的输出（Isabelle 把每个 uncheck 的 stage 重复到不再变化，`syntax_phases.ML:959-960`）。−200 报错时印的 pre-term 带着用户自己写的触发形状，照写的印。
  2. 定哪些运算折回 notation，每个都在还没有任何转换的项上定：第 2 步可以印的，或第 3 步里有一种不省视图的写法读得回去的。旁表里的占位印成用户写的 notation。
  3. 在"这些运算已是触发形状"的项上，做隐藏视图的那一步的准备（去掉候选的视图、算各变量的 concept）。触发形状是不透明的：不进它的 payload，它的操作数不要任何 concept。
  4. 给每个要折回的运算定写法（6.4 的第 2、3 步），P1.1 的条件用上一步算出的表。它不省视图的那种写法总是许可的，所以这一步不会失败。
  5. 在结果上做隐藏视图的那一步的后两个动作。
  6. 合成：把两个及以上、都印出来、一个直接套着一个的 major parent 视图换成合成名，走整个输出，trigger payload（下标）也进去；`show_concepts` 打开时也做；`show_abbrevs` 关着或在 abbreviation mode 里不做（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.3）。
  第 1 步认作自己的输出的，还有合成名：检查过的项里没有合成名（它是 internal 的 abbreviation，那份方案 3.1）。
- 不透明只会让隐藏藏得更少，不会藏错。
- 例：`inv_into UNIV f` 在 stage 0 折回成 `Hilbert_Choice.inv f`；concept 机制不接管 `inv` 的地方印成 `inv f`，接管的地方印限定名（6.4 第 4 步）。
- **以后启用点号写法时**：D 区的转换要排在 dot_syntax 的折回（也在 stage 2）之前，下标里面不折回点号写法；那时请作者定。

**P1.6 不另设按上下文的缓存**【自决，评审 `concept_D_overdesign_review_2026-12-05`】
- 每次查一个 key，照 6.3.8 从各来源与各表现算候选列表；各 concept 的表本身有缓存（6.3.1）。
- E3 量打印目标时反复查表的开销；数字说要缓存时，先用只活在一次 check 或 uncheck 调用里的备忘，不必记有效性。

**P1.7 打印用哪些来源**
- 打印只用 6.4"数据与打印处的来源"里的那些。被印的项自己的假设与前提从不给 notation；带下标的写法也不看 fact。
- 单位是一个项：交给 `Syntax.uncheck_terms` 的列表里每个项各自印。
- **一次检查当中**，−200 交回的 context 在这次检查余下的部分里带着这次检查里管整条语句的标记（在 6.3.7 第 3 级的位置），所以 stage 0 或 −100 的报错里印出的片段，用的是读它们时的来源。`check_terms` 只交回项，所以没有东西漏出这次检查。【自决，小组 `wf_3307468d-b55`】
  例：group 的块里，`lemma "(group (G::'a group) ⟦structure⟧ ⟹ x *⇘\<S>⇙ y = z) :: nat"` 在 stage 0 失败。没有这一条时报错里印 `x * y`（只有块的 `\<S>` 是来源），读起来却是 `G` 的乘法；有了它印 `x *⇘\<S>⇙ y`。
- 例：theory 顶层 `group G ⟹ monoid.mult (group.monoid G) x y = z` 印成 `group G ⟹ x *⇘G⇙ y = z`；导出的 `group ?G ⟹ monoid.mult (group.monoid ?G) ?x ?y = ?z` 印成 `group ?G ⟹ ?x *⇘?G⇙ ?y = ?z`。

**P2 符号列表的版式**
【作者 2026-11-22 给的例子：06:39 UTC「我建议：按符号分类，然后是类型的子类，不要按 concept 分类」；06:45「别 concept notations，不需要这个 header」「这里 ↝ 要用 Isabelle 打印语法时用的那个弯箭头」。下面是 concept D 从例子读出的规则与它没说到的细节，向他列过，他没有提出要改】
- 没有标题。每个 key 一组。
- **key 的写法**：符号写生效的模板的 mixfix 标注，照 `Mixfix.pretty_mixfix` 的印法但不带外面的括号（`infixl ‹*› 70`、`‹𝟭›`、`binder ‹⨆› 10`）：由生效的模板（一条产生式）写出它相当的标注，用 Pure 的 `Mixfix.pretty_mixfix_items` 印（6.12 的 (7)）；被顶替的 stock notation 也一样（`infixl ‹+› 65`、`infix ‹≤› 50`）。名字写裸名字。
- **分隔**：一个 key 只有一条时写在一行：key，四个空格，`类型  ↝  项`。有几条时 key 独占一行，每条缩进两格另起一行。`↝` 是 `\<leadsto>`（stock 打印 syntax 的翻译规则用的那个，`Syntax/ast.ML:99`），两边各两个空格。
  一个 key 下的几行让 `↝` 对齐（类型短的一行在类型后面补空格）；宽度照 10.1 候选行的对齐（看到的列数，`⇘`、`⇙` 各算 1 列）；类型长到要折行时那一行不参与对齐。不同 key 之间不对齐。
  【作者 2026-12-05「可以，符号列表也对齐」】
- **类型**：条目的 type pattern 按它的来源的结构类型实例化；类型自带的那一条保留它的 schematic 类型变量。
- **项**：用 stock 的写法，不折回 notation（一个内部的 configuration 开关把 D 区的折回关掉）；印这些行时把这个 key 排除（`exclude_consts`），所以名字类 key 自己的读法印成限定名，与 6.4"打印"第 4 步的钩子无关（那个钩子在 Isabelle 的读法排在前面时放行短名）。隐藏视图的那一步照常开着（`show_concepts` 打开时关，与别处一样）。
  D 区报错文案里候选的各行用同一个函数印。
- **key 之间的先后**：先符号，按模板的定界符序列（去掉槽位与排版）作为字符串比；再名字（只在带 `!` 时），按字母序。所以 `*`、`+`、`𝟭` 依次排。
- **一个 key 的几条**：正是读入在 context 的来源上查这个 key 得到的候选列表，先后相同：来源照标记计划 4.1；同一个来源里照它的表里的先后；靠后的来源里 key 与实例化之后的 pattern 相同的条目不出现；类型自带的那一条排最后。不标来源，项里的结构看得出。
  一个来源之内有两个意思的 key（6.16）两条都列。
- **一张表之内的先后**：自己的条目（6.3.2 第 6 类）按 build position 从大到小；然后是拿到的条目，照第 1 到 5 类，各类按自己的次序，一类之内照所出自的表里的先后。
  build position 只记在自己的条目与体内的 import 上。6.4 第 2 步在几个 key 之间取舍读的是同一个先后。
- **唯一的条目是类型自带的常量的 key 不列**（group 的块里不列 `+`）。
- **没有可列的时**，`print_concept_notations` 恰好印一行（文案在 10.1）：context 没有任何来源；有来源但它们不给符号（不带 `!`）；带 `!` 而符号与名字都没有。自动的打印在这三种情形什么都不印。
- **参数**：`print_concept_notations group`、`print_concept_notations! int.group`、`print_concept_notations group.sub`：`context` 接受的那种 concept 或实例的名字，印的是 `context <名字> begin` 会印的。名字不认识时报 `context` 会报的错。
- 例，group 的块里：

  ```
  infixl ‹*› 70
    'a ⇒ 'a ⇒ 'a     ↝  monoid.mult \<S>
    ?'a ⇒ ?'a ⇒ ?'a  ↝  times
  ‹𝟭›    'a  ↝  monoid.one \<S>
  ```

  条目是 `monoid.mult (group.monoid \<S>)` 与 `monoid.one (group.monoid \<S>)`；视图被藏掉，读入时补回来。
- 例，ring 的块里：

  ```
  infixl ‹*› 70
    'a ⇒ 'a ⇒ 'a     ↝  monoid.mult \<S>
    ?'a ⇒ ?'a ⇒ ?'a  ↝  times
  infixl ‹+› 65
    'a ⇒ 'a ⇒ 'a     ↝  monoid.mult (ring.add \<S>)
    ?'a ⇒ ?'a ⇒ ?'a  ↝  plus
  ‹𝟭›    'a  ↝  monoid.one \<S>
  ```

- 例，group 的块里、一条带标记 `structure "H" :: "'b group"` 的语句之内（标记排在块的结构前面）：

  ```
  infixl ‹*› 70
    'b ⇒ 'b ⇒ 'b     ↝  monoid.mult H
    'a ⇒ 'a ⇒ 'a     ↝  monoid.mult \<S>
    ?'a ⇒ ?'a ⇒ ?'a  ↝  times
  ‹𝟭›
    'b  ↝  monoid.one H
    'a  ↝  monoid.one \<S>
  ```

**P3 `show_concepts` 与给 agent 的回显**
【选项：作者 2026-11-15「检查一个我们的库所声明的 configuration option `show_concepts`，若打开了，则始终打印 `x op⇘R⇙ y`」；
回显：作者 2026-11-22 08:41 UTC「记一下，TAT 中的 Lemma node 必须在读取后回显给 agent，回显中要开启 show_structure，把一切隐藏的都打印出来以让 agent 确认是否书写正确」，"show_structure"读作 `show_concepts`；
2026-11-27 05:35 UTC 前「赞同 (b)」：回显里把每个变量的类型列一遍，类型变量带上它的 sort】
- `show_concepts` 是 session `Concept` 的 configuration option，默认关，写 `[[show_concepts]]`。打开时：
  - 每一行带结构的（concept 的符号与名字的行、实例的表的行）跳过第 2 步，各层都这样，下标里面也是；不带结构的行（类型自带的常量、不提 `\<S>` 的条目）照旧走第 2 步；
  - 第 3 步没有哪种写法省掉 major parent 的视图（P1.1）；
  - 隐藏视图的那一步关着。
  所以每个 major parent 的视图都印出来（以 stock 的形式，或在下标里），除了声明的条目里面、排在带 qualifier 的视图之上的那些（ring 的 `+`）；两个及以上直接套着的印成合成名，下标里也是
  【作者 2026-12-05「赞同 show_concepts 打开时（含 TAT 的回显），连着两层以上的视图印成合成名、下标里也算」；`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.3】。
  【"下标里也不省视图"：自决，小组 `wf_3307468d-b55`，使它与"`show_concepts` 打开时不藏任何视图"（标记计划 12.1）一致】
- 例：group 的块里 `monoid.mult (group.monoid \<S>) x y` 印成 `x *⇘group.monoid \<S>⇙ y`，`monoid.carrier (group.monoid \<S>)` 印成 `carrier⇘group.monoid \<S>⇙`；monoid 的块里 `carrier⇘\<S>⇙`；ring 的块里加法印成 `a +⇘\<S>⇙ b`；`order.le (ordered_group.ord K) x y` 印成 `x ⊑⇘K⇙ y`。
- D 区保证的性质：`show_concepts` 打开时，印成不带下标的符号或名字的，一定不是某个结构的运算；裸的 `x * y` 那时就是类型自带的运算。
- 为回显，D 区提供：这个选项与它的性质；一个打印 context 的符号列表的 ML 函数（`print_concept_notations`、自动的打印、TAT 与 AoA 共用）；回显忠实的条件：在这条语句为它的证明建的 context 里印，那里有语句里管整条语句的标记。
  只被一个被 binder 限住的标记标记的结构，在那里印成带下标的，读回来一样。回显的其余归 TAT（`CONCEPT_TAT_NOTES.md`）。
- 例：agent 写 `fixes G K :: "'a group" and x y :: 'a assumes "group G ⟦structure⟧" and "group K ⟦structure⟧" shows "x * y = y * x"`。在证明的 context 里、`show_concepts` 打开的回显是 `x *⇘group.monoid G⇙ y = y *⇘group.monoid G⇙ x`。
  不写标记、`x`、`y` 也不声明类型时，`*` 是 Isabelle 的 `times`；回显是 `x * y = y * x`，类型列表里有 `x :: 'a::times`，TAT 的 notice（标记计划第 5 节）指着它。

**P4 实例 context 里定义的名字也有 printing table 的行**
- 实例的表的条目（`context group.sub begin definition foo … end` 之后的 `foo ↦ group.sub.foo ?S ?H`）给出的行：头 `group.sub.foo`，key `foo`，pattern 是条目的项、参数作 pattern 变量，结构 pattern 是实例项 `group.sub ?S ?H`。
- 一行的值是（key 名，结构 pattern : term option）：提到 `\<S>` 的 concept 的行是 `SOME ?R`；被顶替的 indexed 常量的行也是 `SOME ?R`（`?R` 是它的第一个参数）；实例的表的行是 `SOME` 实例项（全局实例是 `int.group`）；类型自带的常量与不提 `\<S>` 的条目是 `NONE`。
  只有把结构 pattern 的每个变量都实例化了的匹配才试写了结构的写法（`k⇩∅` 不看结构 pattern，6.4"打印"第 3 步）。`show_concepts` 管每个 `SOME` 的行。
- 例：`context group.sub` 里 `group.sub.foo \<S> H` 印成 `foo`。theory 顶层、`fixes G :: "'a group"`，`group.sub.foo G K` 印成 `foo⇘sub⇘G⇙ K⇙`；`G` 有标记时 `foo⇘sub K⇙`。导出的 `group.sub.foo ?G ?K` 印成 `foo⇘sub⇘?G⇙ ?K⇙`。
  `context int.group` 里 `int.group.foo` 印成 `foo`；`show_concepts` 打开时 `foo⇘int.group⇙`。
- 不带宿主参数的条目（`group.sub.foo ?H`）还原不出结构，印成裸名字或 stock 的形式。

**P5 D 区的折回与隐藏视图在同一个项上**【小组 `wf_3307468d-b55` 新加的一条，说明两者怎样配合】
- 先后：stage 0 与 1；然后 D 区的 uncheck 照 P1.5 的次序；然后 print translation 与 Isabelle 的打印器。
- 折回的 notation 所代表的视图不是隐藏的那一步的对象：它们在触发形状里面，读这个 notation 就把它们读回来。折回的 notation 的操作数上的视图、或套在它外面的视图照旧露着（触发形状不透明）。下标的根以下，隐藏的那一步不动。
- `monoid.Units (group.monoid G)` 的各种情形：
  - group 的块里 `G` 就是块的 `\<S>`，或 `structure "G" :: "'a group"` 之下：`Units`（第 2 步）；
  - `G` 声明成群而不是 implicit structure（`fixes G :: "'a group"`）：`Units⇘G⇙`（第 3 步）；
  - `G` 是导出的定理的 schematic 变量、别处没有说它是什么：`Units⇘group ?G⇙`（P1.1 的第二种）；带前提 `group ?G` 时 `Units⇘?G⇙`；
  - `show_concepts` 打开：`Units⇘group.monoid G⇙`；
  - 哪种写法都印不了时（有个绑定变量叫 `Units`，又 `unbundle no concept_name_subscript_syntax`）：stock 的形式，隐藏之后是 `monoid.Units G`。
  所以 `Units` 与 `Units⇘G⇙` 出自 D 区用 group 的条目折回，不出自隐藏；隐藏只在折回留下 stock 形式的地方起作用。
- 合成（P1.5 第 6 步）不是隐藏：它在隐藏之后，走整个输出，下标里也做；隐藏了的视图断开一串（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.3）。
- 已知的代价（第一版接受，原型的测试里数出这类文本）：折回的 notation 的操作数上的视图不藏。【已知，暂未签收】
  例：group 的块里定义 `hom_to :: "'a group ⇒ 'b group ⇒ …"`；`group.hom_to \<S> (ordered_group.group O)` 印成 `hom_to (ordered_group.group O)`，虽然读 `hom_to O` 也会把视图补回来。

### 6.9 读 concept 的 header

【读 header 用这个 concept 将来的表：作者 2026-11-22 08:41 UTC「赞同 (a)」；哪些假设给 notation：作者 2026-11-30，标记计划 4.6；
细则：自决，小组 `wf_10bfad0f-fd5` 的 H 包（报告 `concept_D_remaining_questions_reports_2026-11-22/package_H_judge.md`）与核查 `wf_78948aa4-64c`（`concept_D_header_fixed_names_check_report_2026-11-22.md`），照现行设计重述：小组 `wf_3307468d-b55`】

本质：读 X 的 header 时，它就像 X 的块。只有一条来源 `(\<S>, X)`，表就是 X 定义完之后的表；header 里整条就是"concept 谓词作用到一个结构项"的假设都给 notation；不去找，不拆。
用户记一句话：块里能写的，header 里也能写（例外见 H1.2 与"固定成变量的名字"）。

**H1.1 读 header 时表的形状**
- 一条来源 `(\<S>, X)`。X 这时还不在 theory 数据里；读 header 的 context 带着 X 的表，由建表函数（H1.7）用此刻已知的部分算出。
- X 的表照 6.3.2、6.3.3 由这些算出：major parent（第 1 类）；整条是 `D (V \<S>)` 的假设（第 2 类）；视图（第 3 类）；整条是 `D K`、说别的结构的假设（第 4 类）；X 自己的字段。块里的 definition、notation、实例名与 import 是后来加的。
- "整条就是"：去掉 `Trueprop`、类型约束与标记的常量之后，这条假设是一个 concept 谓词作用到一个项。`∧`、`∀`、`⋀`、`⟹`、`⟶` 底下的都不算；不跟实例的宿主、`if` 子句、extraction rule 走。
  结构项提到 header 没有 fix 的变量的假设，A 区会用 `⋀` 把它封闭（H1.6），于是不是这个形状。
  整条是一个结构项、照 6.11 读成 `C K` 的假设（`q: "quotient N"`，读成 `group (group.quotient (X.group \<S>) N)`）同样算，认法在 6.11"在 concept 的 header 里"。
- 每条假设都看得见整张表，包括写在它后面的假设带来的【作者 2026-11-22 08:41 UTC】。假设之间的书写先后只在两处起作用：第 4 类来源之间谁的条目算数（6.3.3 第 3 条）；第 4 类假设自己的结构项用哪些来读（H1.2）。
- 与块里相同的后果：`assumes h: "group K ⟹ x * y = y * x"` 的前提什么都不给：`*` 的候选只有 X 的与 `times`，`x`、`y` 没有类型时照 H1.6 报错，写 `(x::'a)` 时是 X 的；要 `K` 的写 `x *⇘K⇙ y`（按类型读）。
  `c: "comm_monoid \<S> ∧ finite carrier"` 什么都不带；写成两条 `cm: "comm_monoid \<S>"` 与 `f: "finite carrier"`。
- 例：`concept 'a X = "'a group" + assumes cm: "comm_monoid \<S>"`，`(in comm_monoid) finprod` 与 `(in group) finprod` 都有：`cm` 读成 `comm_monoid (group.monoid \<S>)`；X 的 header 与块里的 `finprod` 都是 `group.finprod \<S>`（6.3.3 第 2 条）。

**H1.2 来源自己的结构项**
- 第 2 类假设靠 parse 之后的形状就认得出（头是 concept 谓词，参数是 `\<S>`，外面可以套着 major parent 视图的长名），它的结构项不需要先读任何东西。
  它进任何表之前，先在 `\<S>` 已 fix 成 X 的类型的 context 里把这条命题单独检查一遍，视图由自动插入的那一步补上；失败就是 Isabelle 自己在这条假设上的报错（`o: "order \<S>"`，order 有另一个类型）。
- **基础的表**：由 major parent、第 2 类假设、X 自己的字段与 qualifier、全部视图算出，即除第 4 类之外的全部。名字只从第 1、2 类来，所以基础的表里的名字正是 X 最终的表里的名字。
  【作者 2026-11-22 16:32 UTC 取 (a)：整条就是 `D \<S>` 的假设也算进基础的表。他 2026-11-23 02:56 UTC 另批过"合取支也算"，现已不算（作者 2026-12-03 08:06 UTC，6.3.2）】
- 第 4 类假设 `D K`：`K` 靠单独检查命题 `D K` 读出，按书写先后逐条做；检查时 context 的块来源带的是**基础的表加上写在它前面的第 4 类假设带来的条目**。
  【作者 2026-12-03 08:25 UTC「按你建议来」，concept D 的建议是"按书写先后：除基础的表外，还用写在它前面的同类假设"；他 2026-11-27 提过「concept 的 header 里，建议也照这个按书写先后的办法」。
  它改掉他 2026-11-22 定的"只用基础的表"。与标记之间的规则相同：「先左边生效，然后可影响右边的」】
  例：`assumes q: "comm_group (quotient N)" and c: "group (sub (A ⊙ B))"`，`⊙` 只由 `q` 带来：`c` 里的 `⊙` 读成 `q` 的，与 X 的块里相同；把 `c` 写在 `q` 前面则报错（10.1"没有写结构、没有任何候选"的 header 写法）。
  后写的假设只补还没有的 key（6.3.3 第 3 条），所以前面的假设读得出的 key，完整的表里仍读成同一个项。
  剩下的不同只有一种：一处符号在这里没有对得上的条目，而这条假设自己或写在它后面的第 4 类假设在完整的表里带来对得上的条目；
  这里读成类型自带的那一条（对得上时，否则报错，10.1"没有写结构、没有任何候选"的 header 写法），header 别处与 X 的块里读成那个条目。
  例：`m :: int`，`r: "ring (residue_ring (m + 1))"`：括号里的 `+` 是 `plus`，别处是这个环的加法。不出声，不做事后比较，与标记之间相同（标记计划 4.1"不出声"）。
  - `K` 的类型里只能有 X 的类型参数，否则报 10.1"header 里说别的结构的假设，结构项的类型里有不是 X 的类型参数的类型变量"那一句（不分是用户写的还是推断留下的）。里面写了结构的写法照标记计划 4.4（不看 fact；`\<S>` 是 implicit structure，concept 是 X）。检查过的 `K` 换掉 parse 出来的，完整的检查不再读它。
  - 这里单独检查、而一般语句不单独检查（标记计划 4.3），是因为 X 存下的条目里必须是检查过的结构项；在 header 里这样做是准的：`K` 里没有被绑定的变量，自由变量都是 fix 的、带着声明的类型。
  - 例：`concept 'a X = "'a group" + N :: "'a set" + assumes q: "group (quotient N)"`：单独检查里 `quotient` 的候选是 `group.quotient (X.group \<S>)`（group 体内的实例名）与 Isabelle 的 `Equiv_Relations.quotient`；`group` 要一个群，后者被排除；`K` 是 `group.quotient (X.group \<S>) N`，印成 `quotient N`。
- 然后建完整的表，A 区用它把全部假设放在一起检查。
- 对用户的后果：第 4 类假设的结构项里，只由这条假设自己或写在它后面的第 4 类假设带来的符号用不上：类型自带的那一条对得上时悄悄读成它，否则报错。
  把提供它的假设挪到前面（这条假设自己带来的不行），或写 `k⇘C K⇙`（标记计划 4.4 第 1 条）、长名。
- **header 里写的标记**：整条的 `C K`，带不带 `(structure)` 或 `⟦structure⟧`，都照 H1.1 是来源，标记不另起作用【自决，小组 `wf_3307468d-b55`；已告诉作者，2026-12-03】。
  header 的每条假设、每个 `where` 的右边各是一条语句（各自成为一条公理或一个值）：写在里面的标记只管它自己，不论结构项提到什么；被 binder 限住的标记照旧只管那个 binder 的体。
  `lemma` 一族照旧：语句里的标记管整条语句与它的证明（标记计划 3.4）。
  例：`N` 是字段，`assumes h: "⋀x y. group (quotient N) ⟦structure⟧ ⟹ x * y = y * x"` 里 `*` 读成 `quotient N` 的乘法，别的假设与 X 的块不受影响；
  `assumes h: "⋀K :: 'a group. group K ⟦structure⟧ ⟹ (x::'a) * y = y * x"` 在那个体里读成 `K` 的 `*`。
  【作者 2026-12-11 经会话 TAT concept 转来「这太奇怪了……把"管的是整个 header"这个行为仅作用于 lemma 之类的」，取代原来的"别的管整条语句的标记报错"；`where` 的右边：作者 2026-12-11「赞同 where 的右边照同样的规则」】
  注解 `t ⟦structure: C K⟧` 处处只管它注解的项 `t`（标记计划 3.4，作者 2026-12-03），从不交回。
  做法见 H1.7 的 (iii)：D 区的那一步交回整条 `C K` 的来源时去掉它的标记常量；A 区逐条检查假设，交回来的管整条语句的标记只在那一条里起过作用，丢掉。D 区的读法不为 header 另设规则：一起检查的一批项就是一条语句。

**固定成变量的名字**（核查 `wf_78948aa4-64c` 的修正）
- 加载了 D 区的文件时，一个名字在 X 的 header 里是 fix 的变量，恰好当 X 的表此刻读不了它：`\<S>`；X 自己的字段与 qualifier；读第 k 个视图的 `where` 时，从 k 起的自己的视图；不是名字类 key 的名字。
  继承来的名字都是名字类 key，经 X 的表读，读出来带着视图（X 有自己的类型、major parent 是 group 时，header 里的 `carrier` 是 `monoid.carrier (group.monoid (X.group \<S>))`）。
  【作者 2026-11-22 16:32 UTC 取 (a)：「(a) 不错，你可以自主设计，但建议 run an Opus agent team to verify 以防有你没想到的」；
  X 自己的字段：2026-11-23 02:50 UTC「建议 (a)」，02:56 确认「对，concept 自己的字段在自己的 header 里保持是变量」】
- 没有加载 D 区的文件时，A 区 fix 每个继承来的名字（经一个钩子问"这个名字是不是名字类 key"，钩子默认答"都不是"）。A 区的原型和测试因此不依赖 D 区。
  不变式：header 里一个继承来的名字要么是 fix 的，要么是触发形状，绝不会是被 `⋀` 封闭掉的自由变量（否则 `pt ∈ carrier` 会被封闭成 `⋀carrier. pt ∈ carrier`，公理悄悄错了）。
  测试：`concept 'a pointed = "'a monoid" + pt :: 'a + assumes pt_in: "pt ∈ carrier"`，有没有 D 区的文件，`pointed.pt_in` 都导出成 `pointed.pt \<S> ∈ monoid.carrier (pointed.monoid \<S>)`。
- 判"是不是 fix 的变量"用 `Variable.lookup_fixed`（6.1）。
- "header 像块"的例外：X 自己的字段在 header 里是变量。`sup` 是 lattice 自己的字段时，`assumes "sup x y = sup y x"` 在 lattice 自己的 header 里读得出，在 lattice 的块里、在建在 lattice 上的 concept 的 header 里是歧义（字段与 `Lattices.sup` 两个候选）。
- 代价【已知，暂未签收】：有 Isabelle 同名常量的继承来的名字（`inv`、`sup`、`inf`、`top`、`bot`、`norm`、`dist`、`less`、`min`、`max`、`inverse`、`uminus`、`abs`、`sgn`，以及借用的 `*`），在只靠它给变量定类型的假设里要标注一次
  （`assumes "inv (inv x) = x"`：加前提 `x ∈ carrier`、写 `(x :: 'a)`、写 `inv⇘\<S>⇙`，或写长名）。
  反过来，以前是类型错误的写法，现在若只有 Isabelle 的常量对得上，就读成它。没有同名常量的名字（`carrier`、`mult`）不受影响；导入了 HOL-Algebra 的 theory 里它们也有同名常量，同样如此。
- concept 的短名同时是某个名字类 key 时，以它为头的整条假设被拒绝，让用户写长名（文案在 10.1）。第 2 类与第 4 类都这样（`abelian \<S>`、`abelian (quotient N)`）。
- A 区关于 header 假设的报错，在 D 区那一步返回的 context 里印（那里才带着 X 的表，继承来的名字才印成用户写的样子）。"fix it first"在 header 里的变体见 10.1。

**H1.3 header 的 context**
- 它带着 X 为当前这一次读算出的表（第 k 个 `where` 的表、基础的表、基础的表加上前面的第 4 类假设带来的条目、或完整的表），并让 `(\<S>, X)` 作块的来源，所以 `k⇘\<S>⇙` 照标记计划 4.4 第 2 条读。查一个 concept 的表时先看它，再看 theory 数据。
  它不带任何 concept fact，也不带 parent 的名单：带下标的写法不看 fact，也没有东西再问"最靠后代的 concept"。
- D 区看一个结构项之前，A 区的导出映射先把每个 fix 的变量换成它在 `\<S>` 上的成分，所以存下的条目是对 `\<S>` 封闭的。
  例：自己的 qualifier `o: "'a order"`，`x ⊑⇘o⇙ y` 读成 `order.le o x y`，导出成 `order.le (X.o \<S>) x y`。
- X 自己的名字类 key 在读 header 之前登记：`N⇘\<S>⇙` 读成 `X.N \<S>`；裸写的 `N` 是 fix 的变量。
- 类型层在读任何 header 文本之前登记 X 的类型、它的拥有者与 major parent 的视图（标记计划 12.1；类型设计 5.4）。

**H1.4 自己字段的符号**：读成 X 的条目，即 selector 作用到 `\<S>`（`X.mult \<S>`），与块里相同；裸写的字段名是 fix 的变量；A 区导出之后两者是同一个项。自己字段的模板在 parse 任何 header 文本之前登记。
读 header 时 printing table 的行出自 header 的 context 带着的那张表（H1.3），所以关于 header 假设的报错里印得出 `x * y`。

**H1.5 `where` 的右边**
- 第 k 个视图的各个右边各自单独检查，来源是 `(\<S>, X)`，表由 major parent、第 2 类假设、X 自己的字段、第 1 到 k−1 个视图算出，在第 1 到 k−1 个视图已经定义的 theory 上。
  第 4 类不算，因为它们的结构项要用基础的表（加上写在前面的第 4 类假设带来的条目，H1.2）读，而基础的表要全部视图。
- 第 2 类假设在读第一个 `where` 之前就从 parse 出来的文本认出；A 区把假设的文本放进它传给类型层的那个闭包里，类型层的接口不变（H1.8 的 A-10）。
- 例：`concept 'a X = "'a group" + o1: "'a order" + l: "'a lattice" where le = "λx y. x ⊑ y"`：`⊑` 是 `o1` 的。
- 为什么第 2 类要算进来，而靠后的视图与第 4 类不算：第 1 类与第 2 类之间没有先后，冲突时两个都留（6.3.3）；第 3 至 5 类只补还没有的 key。
  所以少算靠后的视图或第 4 类，最多让一个 key 读不到、或退回类型自带的那一条，这是上面接受的角落，由视图定义的先后决定，躲不开。
  少算第 2 类却会让 `where` 的右边读到另一个 concept 的条目，与 X 的其余部分不同：上例再加 `assumes d: "div_monoid \<S>"`，X 的块里 `⊑` 是整除，而 `l` 的 `le = "λx y. x ⊑ y"` 会悄悄读成 `o1` 的序。
  视图定义的先后并不要求排除第 2 类【自决，评审 `concept_D_overdesign_review_2026-12-05` 2.9】。
- 已知的角落（接受）：X 最终的表里只由靠后的视图或第 4 类带来的 key，在这里读不到或读得不同；那时不用 notation、直接写项。
- 各个右边的单独检查同样用交回标记的读法：右边里的标记只管这个右边，交回来的丢掉（H1.2"header 里写的标记"；标记计划 3.5 表里 header 一行）。

**H1.6 header 里类型定不下来的符号**：没有专门的规则，照 6.7 的"最后检查"。
A 区在 parse 之后用 `⋀` 封闭每条假设里没 fix 的自由变量，再逐条检查（用交回标记的那个读法 `Syntax.check_terms_marks`，标记计划 7.1；H1.7 的 (iii)）。
假设之间不共用自由变量、fix 的变量都带着声明的类型，所以逐条检查与一起检查推出的类型相同；几条都有错时，前面的改好才看得到后面的。
例：自己的字段 `mult (infixl "*" 70)` 顶替了 `times`；`assumes comm: "x * y = y * x"` 的候选是 `X.mult \<S>` 与 `times`，`x`、`y` 没有类型，报"操作数的类型未定"；写 `x ∈ carrier ⟹ …` 或标类型。块里相同。

**H1.7 concept 命令调什么，使读 header 的表与存下的表是同一张**
- D 区的一个函数（建表函数）由一个 concept 的各个部分（major parent、自己的字段、视图与它们的常量、第 2 类与第 4 类来源连同检查过的结构项、体内的声明与 import）和它们提到的表算出一张表。6.3.3 的先后只写在它里面。
- 次序：
  (i) D 区登记 X 自己字段的模板与自己的名字类 key；
  (ii) 类型层声明 X（类型、拥有者、major parent 的视图与它的 coercion、各个视图），并接过 D 区"布置每个 `where` 的 context"的那个函数；
  (iii) A 区 parse 每条假设并用 `⋀` 封闭，然后把封闭的命题与 context 交给 D 区的那一步；那一步认出来源，单独检查第 2 类命题，按书写先后逐条检查第 4 类的结构项（每条用基础的表加上前面各条带来的条目，H1.2），建好完整的表、放在 context 里交回；
        第 2 类只认、只检查一次：(ii) 里为 `where` 认出的第 2 类（H1.5）就是这一批，(iii) 直接用它，不再认一遍；
        整条 `C K` 的来源交回时不带它的标记常量（它交回的本来就是检查过的 `K`）；A 区在这个 context 里逐条检查假设，各用交回标记的读法（`Syntax.check_terms_marks`，标记计划 7.1），
        交回来的管整条语句的标记丢掉（每条假设是一条语句，H1.2"header 里写的标记"）；
  (iv) A 区导出、定义谓词、造 parent 规则；
  (v) 声明的钩子存下 X 的各个部分（不存表）；交互模式下打印一次符号列表。
  没有哪一步从检查过的假设重新算表。

**H1.8 A 区要提供什么**（集成时与 concept A1 商定；在 D 区集成之前 A 区的原型不改）
- A-1 类型、selector、拥有者、major parent 的视图与每个视图，在读任何可能用到它们的 header 项之前就存在；
- A-2 一个函数给出 header 的 context 与它的导出映射，`where` 与假设共用；
- A-3 第 k 个 `where` 在第 1 到 k−1 个视图已存在的 theory 上读；
- A-4 `Concept_Type.declare` 接受 D 区布置 `where` 的 context 的函数；
- A-5 建表函数在那里看得见 major parent、自己的字段与已定义的视图；
- A-6 自己字段的 mixfix 交给 D 区；
- A-7 认 parent 边的同一个判定（整条是 `D (V \<S>)` 的假设），A 区用在检查过的项上，D 区用在 parse 出来的项上：A 区的 parent 边与 D 区的第 2 类是同一批假设；
- A-8 H1.7 的调用次序；
- A-9 逐条检查假设与 `where` 的右边，用交回管整条语句的标记的读法，交回来的标记丢掉（H1.7 的 (iii)）；
- A-10 A 区给类型层的那个读 `where` 的闭包里带着假设的文本，供 D 区在读第一个 `where` 之前认出第 2 类（H1.5）。

**H1.9 例**：`concept 'a X = "'a group" + N A B :: "'a set" + assumes q: "group (quotient N)" and c: "(A :: 'a set) * B = B * A"`。
`c` 里 `*` 的候选：X 的 `monoid.mult (group.monoid (X.group \<S>))`（对不上 `'a set`）；`q` 带来的 `monoid.mult (group.monoid (group.quotient (X.group \<S>) N))`；`times`（要 `'a set :: times`，Main 里没有）。`c` 读成 `q` 的。`A`、`B` 是声明了类型的字段，不写 `(A :: 'a set)` 也读成同一个。

### 6.10 常量覆盖在 notation 里怎样做

【"必须接受覆盖"：作者 2026-11-22 09:11 至 09:14 UTC；它在共用一个类型的 concept 之间由"一个类型上只有一个意思"取代：作者 2026-11-27、11-30，标记计划第 6 节；
怎样做：自决，concept C 的讨论小组 `wf_69f6f583-b0a`、检查 `wf_4bf893a4-cfb`，照现行设计重述：小组 `wf_3307468d-b55`】

**一句话**：一个 concept 类型上，一个 key 只有一个意思。它是这个类型的拥有者的条目（它的表里有这个 key 名时）；否则是这个类型上各个 refinement 一致同意的那一条。
拥有类型的 concept 可以把上面的类型来的 key 绑到别的项，只对它自己的类型生效；只有声明一个条目的那个 concept 自己可以取代它；不按 `concept_entailment` 排任何先后。

作者 2026-11-22 的话（在会话 concept C 里，concept D 核过）：「我认为常量覆盖是必须被接受的」「先 definition (in comm_monoid) finprod，后 definition (in group) finprod 这是太正常了，必须被接受」
「我建议就直接接受常量覆盖的后果，不报错，可以覆盖祖先的，也可以定义后被后代覆盖」；对"早先写的 lemma 一字未改、再检查时意思变了、又什么都不报"他说「这是自然的」。
这些话在覆盖的一方拥有自己的类型时照旧成立（group 重新定义 monoid 的 `finprod`）。共用一个类型的 concept 之间，它们与 2026-11-15 的「依旧允许 refinement concepts 声明任何的 notations，包括 override」里"包括 override"的部分，由 6.16 取代（标记计划 6.6；采纳之前 concept D 向他说明过）。

**用词**："C 声明 `x`"指 `x` 是 C 自己的条目（6.3.2 第 6 类）；经第 1 到 5 类拿到 `x` 不算声明。一个符号的条目由 C 声明，指它是 C 的字段的 mixfix、C 体内 definition 或 abbreviation 的 mixfix、或 C 体内的 `notation`。

**(1) 名字按名字盖，不按"名字加 type pattern"盖**【作者 2026-11-22 14:40 UTC「好的，赞同覆盖语义」】
一张表每个名字一条，pattern 不参与覆盖（例外：不是命令写下的冲突，两条都留着、用到时报，6.3.3 第 2 条）。
例：monoid 声明 `pow :: 'a ⇒ nat ⇒ 'a`，group（拥有类型）声明 `pow :: 'a ⇒ int ⇒ 'a`：group 的块里 `pow x 2` 是 `group.pow \<S> x 2`，`2 :: int`；`pow x (n::nat)` 是 Isabelle 的类型错误；monoid 的那个写 `monoid.pow (group.monoid \<S>) x n`。
符号不同：同一个 key 名、pattern 不同的条目并存（6.2）。

**(2) 一个 concept 的表里某个 key 是什么**：6.3.3。
作者的例子：comm_group 的 `finprod` 是 `group.finprod \<S>`，不论两条 definition 谁先。
"monoid 声明 `finprod`、comm_monoid 盖住它"不会再出现：comm_monoid 从 monoid 拿到 `finprod`，它再声明就被拒绝（6.16）。

**(3) 表跟着当前 theory 里看得见的声明走**
- 祖先后来才加的声明进入每个已有后代的表，除非 6.3.3 第 1、2 条在那里把它挡住。
  例：ordered_group 已经有了；后来 `definition (in group) normal`：ordered_group 的块里 `normal` 读成 `group.normal (ordered_group.group \<S>)`；ordered_group（拥有类型）自己有 `normal` 时是它自己的，先后无关。
- 同一个类型上一个 refinement 已经把这个 key 绑到别的项时：同一条 theory 线上，下游的声明在处理它的 theory 时报错；互不相干的两个 theory 里，合并后的表两条都在，用到时报（6.16）。
- 实现：theory 数据存每个 concept 的各个部分：自己的条目（带身份、build position、被它取代的条目的集合）；第 2 类与第 4 类来源连同检查过的结构项；视图；体内的 import 与它们的 build position。
  表由建表函数算出、缓存（读过的 theory 数据的值是否 `pointer_eq`）；合并是各部分取并集。
  作者 2026-11-20 说的「每个 concept 的 annotation table 还是提前计算好的」的用意（查表时不现算）由缓存满足。

**实例上下文里的声明**：`notation`、definition、abbreviation 写的是这个实例自己的表，只能是新的 key（6.3.5）；模板与声明时的 warning 同体内的 `notation`（6.12）。
例：`context group.sub begin notation foo (infixl "⊚" 70) end`，`⊚` 在 `'a group` 上没有意思：可以；`notation smul (infixl "*" 70)`，`smul :: 'a ⇒ 'a ⇒ 'a`：拒绝。

**(4)**（撤掉）"实例自己的条目按名字盖住 concept 的同名条目"不再有：实例的表只添 key（标记计划 6.1 第 3 条）。

**(5) 在一个结构上读名字 `x`**
- 裸写：6.3.8。带结构的 `x⇘r⇙`：标记计划 4.4（下标里写的 concept；implicit structure 的标记；形状对得上的实例的表；类型，6.3.9），不看 fact。
- 作者的例子在各种写法下（comm_monoid 与 group 各声明 `finprod`；comm_group 带 `cm`）：
  - comm_group 的块里裸写 `finprod`：`group.finprod \<S>`；
  - `finprod⇘G⇙`，`G :: 'a group` 或 `'a comm_group`，没有标记，或标记点名 monoid、group、comm_group：`group.finprod G`；标记点名 comm_monoid 时是 `comm_monoid.finprod (group.monoid G)`（6.3.9 的例）；
  - `structure "G" :: "_ comm_monoid"`（`G` 是群）：裸写的 `finprod` 读成 `comm_monoid.finprod (group.monoid G)`；
  - `M :: 'a monoid`，没有标记，monoid 没有 `finprod`：`finprod⇘M⇙` 读成 `comm_monoid.finprod M`，如果 `'a monoid` 上只有 comm_monoid 有它；
  - `lemma assumes "group G" "comm_monoid G"`（没有标记，`G` 没写类型）：自动插入视图的那一步把 `G` 定成群、把第二条读成 `comm_monoid (group.monoid G)`；`finprod⇘G⇙` 是 `group.finprod G`；裸写的 `finprod` 没有来源。

**(6) 哪些算错**：6.16。另外：
- 同一个 concept 在同一个 theory 里把同一个名字声明两次，拒绝（两处是同一个全名；已批的两行文案）。
- header 的字段与继承来的名字同名，照旧是 A 区的报错【concept A1 转告作者 2026-11-23 12:11 UTC「赞同 A 区照旧不许同名」「字段不能放开」，原话在它的会话里，concept D 没有核转录】。
- 被盖住的常量用 `k⇘C K⇙`（C 是声明它的祖先，`pow⇘monoid \<S>⇙`）、标成那个祖先的结构或长名（`monoid.pow (group.monoid \<S>) x n`）够得着，打印照 6.4"打印"（如 `finprod⇘monoid G⇙`）。
  同一个 concept 在后来的 theory 里取代掉的条目，只能用带 theory 名的全名（`A.group.foo`），没有更短的写法；打印时印成限定名，因为读回检查通不过。
- 名字 key 表与"名字 ↦ 各处声明"的表留着。
- 保留名、fact 名的冲突、family 的检查与覆盖无关，照旧（A 区、C 区的规则）。

**(7) header 里 fix 成变量的名字**：6.9"固定成变量的名字"【作者 2026-11-22 16:32 UTC】。

**(8) 点号写法**（只是设计，原型不启用点号）
- 照 6.16，同一个类型上不会有两个 concept 把一个名字登记成不同的常量，所以登记时的报错不再由同一条 theory 线上的声明引起；同一个 concept 再声明时登记要跟着换。
- 没有 record extension 之后，登记在 `'a monoid` 上的字段够不着群，点号访问要按类型沿 major 链去找（6.5；类型设计 2.10）。
- "`G.x` 与 `x⇘G⇙` 读得完全一样"这个提案，留到启用点号写法时请作者定。

**(9) 按类型读**：6.3.9。
- 原则与规则 (a)（refinement 的条目，在拥有它的类型的那个 concept 的表里有这个 key 名时，不作候选）照旧。
- 规则 (b)（按结构类型的具体程度给候选排先后）不再有：一个类型上的 refinement 之间不排先后，而不同 type constructor 上的候选不会同时对得上一个已知的类型。
- 规则 (c)（结构的类型成了排在前面的候选的结构类型的实例时退出）只剩同一个 type constructor 之内的合一，由 6.7 的排除做。
- 拥有者的表里没有这个 key 名时，用的是作者 2026-11-15 的规则：「同类型的几个 concept 之间不排序，绑的项相同就合并成一个，不同就报错」。
- 没有采纳的第二条放宽（给互不相干的 concept 按类型排先后）照旧不采纳。
【两条放宽：作者 2026-11-22 14:52 UTC「你可以自主设计，最好 run Opus agent team 检查一下你的设计，看有没有你没有想到的」】

### 6.11 结构项作命题、头是触发形状时怎样读

【方向由 concept C 定（作者 2026-11-22 06:59 UTC 给它的授权；他 13:33 UTC 对这一条在内的十二条答「那我就不看了」）；做法：自决，concept C 的讨论小组第 8 问（材料 `concept_unary_C_probes/design_teams_2026-11-22/Q8_synthesis.md`、`Q8_challenge.md`）；照现行设计重述：小组 `wf_3307468d-b55`。
分册 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 3 节引着本节。本节原有的"这样读出来的命题也作来源"一段取消：语句里只有标记给 notation】

**本质**：C 区的规则"`Trueprop e` 里只看 `e` 的头，头是 `concept_instance` 命令定义出的常量或视图的常量就读作 `C e`"【作者 2026-11-12，分册第 3 节】，
在 `e` 的头是触发形状（裸名字、符号，带不带下标都算）时，对这个触发形状的每个候选分别用一次，然后照常由类型在候选之间挑。不为它另设占位（`_concept_prop` 占位只留给点号写法，随点号一起推后）。
背景：不启用点号写法时，用户写的是短写（`assumes "sub K"`）或长写（`assumes "group.sub \<S> K"`）。长写的头就是常量，当场包谓词。短写的头是名字 `sub`。

**规则**（stage −200，在造候选的时候做）
- 适用于每个 `Trueprop e`，`e` 的头（看穿位置约束之后）是触发形状，不论候选有几个。
- 第 1 步：候选照别的位置一样造（6.4 第一步、6.6 的 R1、R2、R6、实例的表）。
- 第 2 步：设 `as` 是这个出现处的全部参数（写了结构时下标的结构 `r` 在前，然后是写出来的参数）。对候选 `t`，若 `t as` 的 β 范式是 `c u1 … um`，`c` 是 `concept_instance` 命令定义出的常量或视图的常量（major parent 的视图也算），且 `m` 恰好是 `c` 声明的类型里的参数个数，就把 `t` 换成 `λas. C (t as)`。
  `C` 取 C 区给 `c` 定的那个 concept（下文"`C` 取哪个"）。别的候选不动。−200 在这里不排除任何候选。
- 第 3 步：照 6.4 第一步 (d)。没有候选，报错；当场定不下的，换成占位，类型是第 2 步之后各候选类型的 anti-unifier。
  当场定下的：这个出现处照没有第 2 步时一样造（6.4 第一步 (d) 与"位置的约定"，连同它的 λ 一条）；选中的候选在第 2 步被包过谓词时，再在整个应用外面套上 `C`。
  得到的是 `C ((位置约束 $ t′) $ a1 … am)`，`t′` 是放进了结构项的条目；悬停在写的名字或符号上看到的是 `t′` 的类型，标记照"位置的约定"报给 `t′` 的头常量（`assumes "sub H"` 的 `sub` 得到 `group.sub` 的标记）。
  占位定下时，所选的项是第 2 步之后的那个（`λas. C (t as)`），由引擎作用到参数上（6.7 的 E1 (b) 第 7 条），得到 `C (t′ a1 … am)`，没有位置约束；悬停取自占位的头（6.4"留着"），标记经 `decided`。
  【评审 `concept_D_marks_positions_review_2026-12-06` S12：位置约束只有"位置的约定"一条摆法，6.11 不另设】
  `Trueprop` 要 `bool`，所以没有包上谓词的候选只在它的结果可以是 `bool` 时才留得下。引擎与 R4 不变。
- 占位旁表多记两样：这个占位是不是某个 `Trueprop e` 的整个 `e`（R5 以后才给出的候选也要过第 2 步）；每个候选原来的样子（R6.3 留给 kind 做的同 key 合并比的是原样；匹配、先后、报错文案用第 2 步之后的样子）。
- −200 仍然可以重复执行：第 3 步之后头是占位或 concept 谓词，两种都不会再被处理。

**例**
- group 的块里，`assumes "quotient N"`：候选是 `group.quotient \<S> :: 'a set ⇒ 'a set group` 与类型自带的 `Equiv_Relations.quotient`。第 2 步把前一个变成 `λx. group (group.quotient \<S> x) :: 'a set ⇒ bool`；后一个作用一个参数之后还是函数，成不了 `bool`。读成 `group (group.quotient \<S> N)`，`N :: 'a set` 是推断出来的。
- 语句里有标记 `group G ⟦structure⟧` 时，`assumes "sub H"` 读成 `group (group.sub G H)`。`G :: 'a group`、没有标记时，`assumes "sub⇘G⇙ H"` 按类型读成 `group (group.sub G H)`。
- `(in group) normal` 是一个实例常量、stock 另有 `normal :: 'a set ⇒ bool` 时，group 的块里 `assumes "normal N"`，`N :: 'a set` 读成 `group (group.normal \<S> N)`（块的来源排在类型自带的那一条之前）；`N :: nat set` 只有 stock 的对得上。
- 同一张表里一个名字只有一条（6.10 的 (1)；6.16 里用到时才报的冲突除外），所以同一个来源里不会有"实例"与"同名的 bool 定义"分不开的情形。
- `context group.quotient` 里 `assumes "sub K"`：来源是商群的实例项与宿主 `\<S>`（6.3.7 第 5 条），第 2 步之后两个候选的类型是 `'a set set ⇒ bool` 与 `'a set ⇒ bool`；
  `K :: 'a set set` 读成商群的 `sub`，`K :: 'a set` 读成宿主的，`K` 的类型定不下来时报"类型未定"的那句，`K :: nat set` 报"没有候选对得上"的那句。

**这样读出来的命题不是来源。** 语句里只有标记给 notation；要它的结构作 implicit structure，在它后面写 `⟦structure⟧`（`"sub H ⟦structure⟧"`，标记计划 3.4）【待核：`⟦structure⟧` 挂在一个读成 `C e` 的结构项后面，标记的 concept 取第 2 步选中的 `C`】。

**在 concept 的 header 里**【自决：作者 2026-11-30 说 header 里所有 assumes 都给，而他与各区举的"说别的结构的假设"的例子正是这种写法，`q: "\<S>.quotient N"`】
header 里整条是一个结构项、照本节读出来是 `C K` 的假设，与写明 `C K` 的假设同样给 notation（6.3.2 的第 2 类或第 4 类）。
- 长写（头是 `concept_instance` 命令定义出的常量或视图的常量）：靠形状就认得出。
- 短写（头是触发形状）：用 6.9 的 H1.2 给这条假设的那张表（基础的表加上写在它前面的第 4 类假设带来的条目）查它的头，第 2 步会给至少一个候选包上谓词的，照 H1.2 对 `C K` 的做法单独检查一次，把检查过的命题放回原处、不再读第二遍；结果是 `C K` 就作来源，失败就是 H1.2 已有的报错。其余的假设只在完整的检查里读。

**参数没给齐的头**（如 `assumes "sub"`）：一个候选时当场代入，之后是 Isabelle 自己的类型错误。几个候选时引擎的报错发生在占位还在项里的时候，占位照 6.7 的 E2 末条印成用户写的 `sub`。

**`C` 取哪个**（C 区的事，concept C 2026-11-22 定，写在分册 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 3 节的"本质"）：取定义这个常量的那条 `concept_instance` 写的 concept；视图常量取视图的 parent concept。所以每个常量恰有一个。
例：`int.monoid` 是 monoid；接在它上面、不定义常量的 family 成员（`int.comm_monoid`）不改变这一点。`Trueprop (group.monoid G)` 读成 `monoid (group.monoid G)`。

### 6.12 模板与文法在 theory 之间

【自决，小组 `wf_d1050a93-971`（裁定 `concept_D_template_merge_team_report_2026-11-22.md`，成员的答卷在 `concept_D_template_merge_team_members_2026-11-22/`），评审 `wf_508e7a28-b15` 第 6 块；
小组留给作者的两件他都交 concept D 设计：给 Pure 加函数，2026-11-22 14:22 UTC「这个你可以自主设计」，定在 (7)；标注与已生效的模板不同的声明还得不得到符号，14:28 UTC「这里你可以自主设计」，定在 (2)】

**本质**：concept 给字段的符号改了 theory 的文法，而 Isabelle 合并两个 theory 的文法时只会取并集。
所以凡是"撤掉了什么""几个模板里留哪个"这类事，都要在每个 theory 开头、import 合并之后再做一遍；D 区自己的 theory 数据则都存成"合并就是取并集"的样子。原型里已实现，还没做的见 11.4。

**实测的事实**（stock 的 Isabelle2026，session HOL，2026-11-22，concept D 的探针）
- theory A 里 `no_notation plus (infixl "+" 65)` 再给自己的常量声明 `infixl "+" 65`，A 里 `x + y` 正常；theory B 只 `imports Main`；
  theory C `imports A B`，`term "x + y"` 报 "Ambiguous input … produces 2 parse trees … 2 terms are type correct"。两种 import 顺序都一样。
  原因（读过）：`Syntax.merge_syntax`（`syntax.ML:629-652`）取两边产生式列表的并集，打印用的表也按并集合（`printer.ML:198-199`）；一边撤掉的产生式仍在另一边。
- `no_notation plus (infixl "+" 65)` 之后 `term "(+)"` 是语法错误：`infixl` 一条标注展开成两条产生式，中缀的那条和 `(+)` 这个 section（`mixfix.ML:228-248`），撤的时候一起撤掉。
  stock 把参数不足的 `plus x` 印成 `(+) x`。
- 同一个 syntax constant 的两条产生式，符号相同、只是优先级不同（一条 `[70, 71] 70`、一条 `[66, 65] 65`）时，`a ⊗⊗ b` 报 "Ambiguous input … 2 terms are type correct"，两棵树一模一样也报错。
  所以一个 theory 里同一个模板 key 只能有一个模板的产生式。

**用词**
- 模板 key 照作者 2026-11-14 的定义（6.1）：展开后产生式的定界符与参数位置，不含优先级与排版。
- 两个模板"相同"指 concept 命令为它们生成的产生式相同（不比标注的写法：种类不同的两个标注可以展开成同一条产生式）。
- 一个 theory 里某个模板 key **生效的模板**，是这个 theory 的文法里指向该 key 的 syntax constant 的那些产生式所属的那个模板。

**(1) 顶替怎样过 theory 合并**
- 模板登记表为每个模板 key 记下原常量的名字与被顶替的 indexed 常量（连同结构的类型）；不存要撤的产生式，撤哪些由下面的条件从文法里认出来。生效的模板本身存成 D 区固定形式的一条产生式（(7)"模板就是产生式"）。
- session `Concept` 用 `Theory.at_begin` 装一个函数。Isabelle 在每个 theory 开头、合并完 import 之后、parse 这个 theory 的任何文本之前运行它
  （`theory.ML:186-205`，读过；stock 自己就这样补合并后的数据，如 class 关系的传递闭包 `thm.ML:2758`、`Plugin` 的 `plugin.ML:169`）。
  - 它在两种情形立刻返回：每个 parent 的模板登记表都与合并后的是同一个值（只有一个 parent 时总是如此）；
    或登记表里"已在这个 theory 里整理过"的一栏已是这个 theory 的名字（否则包装函数的循环停不下来）。
  - 否则，对"某个 parent 的条目与合并后的条目不同"的那些模板 key
    （没有登记表数据的 parent 在每个 key 上都算不同；比的是生效的模板和原常量的集合两样），
    按"应当成立的状态"撤一遍产生式，打出合并时的 warning，记下这个 theory 的名字。
  - **撤哪些**：一次 `Syntax.remove_xprods`（(7)），条件是：这条产生式的 key 是这个模板 key（或它的 section），目标是这个 key 的某个原常量，或是一个 indexed 逻辑常量（下面 indexed 一条）；
    或者它的目标是这个模板 key 的 syntax constant，却不是这个 key 生效的模板的产生式。登记模板时撤产生式走的是同一个函数、同一个条件（代码里的 `displacing` 与 `remove_displaced`，后者也把被撤的 indexed 常量记进登记表）。
  - 不能写成"撤掉没留下的模板的全部产生式"：`infixl`、`infixr` 展开出的 section `(⊗)` 是同一条产生式（`mixfix.ML:228-238`），
    两个库的模板不同、被一起导入时，没留下的那个模板的产生式里就含生效的模板也有的 section，照清单撤会把它一并撤掉。
    合并时的 warning 也由这个函数在比较每个 parent 与合并后的条目时打出，不另存"没留下的模板"。
  - **indexed production**（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.3）：这个 key（或它的 section）的、目标是一个 indexed 逻辑常量的产生式撤掉；同一个常量在别的 key 下的产生式留着。
    rule 按常量存、同形的只存一份，所以 parse rule 与 print rule 只在文法里剩下的产生式都不带来它时才撤（同一个常量、下标在同一个参数处的产生式带来同一条）；
    撤的同时在登记表记下（常量、key、结构类型），记在撤它的 key 下，与登记的先后无关；
    它与这个 key 生效的模板的优先级或结合方向不同时，在 `theory` 那一行打 D16 的变体（文案在下面 D16 之后）。
- **不变式**：每个 theory 里，被登记过的模板顶替掉的产生式都不在文法里；indexed 常量的 rule 正是它留着的产生式带来的那些；每个模板 key 的 syntax constant 只是生效的那个模板的产生式的目标；每个模板 key 生效的模板的产生式都在文法里。
  theory 之内只有登记能破坏它，登记同时建立它；theory 之间只有合并能破坏它，由上面的函数恢复。
- 这个在 theory 开头修补的做法本身不需要改 Pure：`Theory.at_begin`、`Theory.parents_of` 都是导出的。撤产生式用的是 (7) 加的那个函数。
- 例：`Ring_Lib` 里 ring 给加法的 `+`（6.2 的例子里体内的那条 `notation`，`infixl "+" 65`）顶替了 `Groups.plus`；`Other` 只导入 Main；`User imports Ring_Lib Other`。
  `User` 开头，那个函数把 `Other` 带回来的 stock 的 `+` 的两条产生式再撤掉；`User` 里 `x + y` 只有一棵语法树，ring 的块里 `(x::'a) + y` 是 ring 的加法。
  没有它，`User` 就是上面实测的 theory C；而且 stock 的打印条目也回来了，`fixes R :: "nat ring" (structure)` 之下 `Groups.plus m n`（`m n :: nat`）会印成 `m + n`、读回来是 `R` 的加法，打印的保证也破了。
- **不处理的**【已知，暂未签收】：从没有被任何登记顶替过的 stock notation，如某个 import 开着 `lattice_syntax` 带来的 `inf` 的 `⊓`，或写在 concept 库之后的 `notation`。
  它与我们的并存，就像 stock 里两个库的 notation 相撞，用户用 `no_notation` 处理。
  没有采纳"每个 theory 开头扫整张文法、把这类 notation 也顶替"：合并时库的模板成不了生效的模板（(2)"算最先登记的"只是登记时的规则），顶替就要按 concept 模板的优先级重读库的文本，只在 `theory` 那一行有信号；
  indexed notation 为了与已有库兼容接受这个代价（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.3），普通 notation 留 Isabelle 自己的歧义报告，它在用到的地方报出来。
  原型里测 `My_Lattice_Lib`（登记 `⊓`）加 `HOL-Library.Complete_Partial_Order2` 有多常出歧义，再看要不要重提。

**(2) 同一个模板 key 的不同模板：一个 theory 里只有一个生效**
- 生效的是最先的那个：一个 theory 及其祖先里，最先登记的；被顶替的 stock notation 的模板算最先登记的
  （否则一个库写 `add (infixl "+" 70)` 会改变所有导入它的 theory 里 `a + b * c` 的读法）；登记时被顶替的 indexed production 也算最先登记的。
  排版也是：被顶替的 key 生效的模板就是被撤掉的那条产生式，concept 改不了库里符号的排版。例：字段写 `le (infix "≤" 50)`，印的时候照 HOL 在 `≤` 前面断行（`Orderings.thy:182`），读入不变。
  theory 合并时，是第一个带有这个 key 的 import 的；没有登记表数据的 parent 不带模板，所以生效的总是登记表里的。
- **theory 合并时**（两个互不相识的库各用一个模板，第三个 theory 都导入）：登记表留第一个 import 的模板（连同登记它的 theory）；
  `Theory.at_begin` 的函数照 (1) 撤产生式，并对生效的模板与合并后的不同（优先级或结合方向不同）的每个 parent，在 `theory` 那一行打 warning
  【自决，评审 `concept_D_overdesign_review_2026-12-05`：不存"没留下的模板"的集合；菱形导入时新合并的 theory 会再收到一次同样的 warning，那对它的作者是真的】。
  两个库已有的 concept 的表改不了也不必改：它们的条目都还够得着（见 (3)），按生效的模板读和印。两条产生式都留是不行的（上面的实测）。
  例：`L1` 里 `mult (infixl "⊗" 70)`，`L2` 里 `meet (infixr "⊗" 65)`，`U imports L1 L2`。`U` 里 `context lattice begin term "a ⊗ b ⊗ c" end` 是 `meet (meet a b) c`；在 `L2` 里是 `meet a (meet b c)`。
- `import_concept` 不登记模板，条目不带模板，所以对它没有模板的规则。
- **一条声明的标注与生效的模板不同时**
  （自己字段的 mixfix；体内的 `notation`；块里、含 `(in C)` 的 definition 或 abbreviation 带的 mixfix；后来的或不相干的 concept 的字段）：
  这个运算照样得到这个符号，以同一个 key 名进表，按生效的模板读和印；不加新的产生式。
  优先级或结合方向与生效的模板不同时打 warning，说明两个标注；只是排版不同不打，印的时候用生效的模板的排版。
  这改掉了作者 2026-11-14 定的"右边那条的项不入表，用户在体内用 `notation` 另给符号"，是照他 2026-11-22 14:28 UTC 的话定的。
  - 例：`magma` 有 `mul (infixl "⋅" 70)`，之后另一个有自己字段的 concept `lattice` 声明 `meet (infixr "⋅" 65)`：`meet` 得到 `⋅`，`a ⋅ b ⋅ c` 读成 `meet (meet a b) c`，打一条 warning。
  - 与被顶替的 stock 模板不同时同样：字段写 `le (infixl "≤" 55)`，`le` 得到 `≤`，按 stock 的 `[51, 51] 50` 读，打 warning。
  - theory 合并时的 warning 也只在优先级或结合方向不同时打；只是排版不同时悄悄留第一个 import 的。
  - 理由：处处一条规则（声明处与合并处的结果相同）；没有运算会丢掉它的符号；条目不必记自己声明时的标注。
  - 这条规则只管标注。一个运算能不能把已有的符号绑到自己身上，是另一条规则：refinement 不能把它拿到的符号改绑到别的运算（标记计划 6.1）。
- 随之：concept 命令并 parent 时不比模板（两个 parent 带来不同的模板只可能发生在 theory 合并之后，那时已由合并定下生效的模板），并 parent 时的模板冲突 warning 不再用。

**(3) 符号的 key 名只由模板 key 定**
- key 名就是我们的产生式所指的 syntax constant 的名字，它不随 mixfix 的种类、优先级、排版变：`infix "*"`、`infixl "*"`、`infixr "*"` 都是 `_infix_star`。
- 名字里的形状词从模板 key 读出：槽、定界符、槽是 `_infix_…`；定界符、槽是 `_prefix_…`；槽、定界符是 `_postfix_…`；单独一个定界符是 `_const_…`；
  定界符、绑定变量的槽、`.`、项的槽是 `_binder_…`；其余 `_mixfix_…`。
- 模板 key 区分绑定变量的槽与项的槽（否则 binder 与同定界符的普通 mixfix 共用一个 key）；别的非终结符名字不看；下标的槽（`index`、`concept_index`）不看；
  编码是单射的（一个定界符 `**` 与两个定界符 `*` `*` 名字不同）；下标的槽总是插在第一个定界符之后。
- 这样每个库存在某个 key 名下的条目，都能被这个 key 当前生效的任何一个模板读到。
  若名字带种类，(2) 的例子里 `U` 会去查 `_infixl_otimes`，而 lattice 的条目在 `_infixr_otimes` 下，查不到。
- 模板 key 本身含参数位置，arity 不同就是不同的 key（stock 里并存的前缀 `-` 与中缀 `-` 不相撞）。

**(4) 登记一个模板的步骤**
1. 先查模板登记表里有没有这个模板 key。有且模板相同：直接用，不动文法。有而模板不同：照 (2)。
2. 登记表里没有这个 key 时，才去找文法里这个 key 的已有产生式。由 (1) 的不变式，这时找到的不会有我们自己的。
   分开声明的 section 也要找到：stock 的 `≤` 的 section 是另一条声明 `'(≤')`，它 parse 成单独一个定界符 `(≤)`、没有槽（`syntax_ext.ML:283-305`，`Orderings.thy:180-182`），模板 key 与中缀的那条不同。
   所以条件加一种：没有槽、唯一的定界符是 `(d)`，`d` 是这个 key 的定界符，且目标是按这个 key 找到的逻辑常量之一。
   这样的 section 随它的常量一起撤掉（(1) 的条件里"或它的 section"）；它的常量已在原常量里；别的常量的 `(d)` 不动。ASCII 的 `(<=)` 不在内，与"别的输入写法不随之顶替"一致。
3. 按目标分：保留集合之外的逻辑常量，顶替，加进这个 key 的原常量的集合（有几个就都顶替）；撤哪些照 (1) 的条件；
   目标是逻辑常量的 indexed production（`\<^indexed>\<^const>c`），也顶替，rule 照 (1)；它的常量不进原常量的集合，记在登记表里：不写下标时作用到 Isabelle 的默认结构上作候选，写了 `k⇘X⇙` 时作用到 `X` 上（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.3、3.4）；
   保留集合里的常量、或任何 syntax constant（含 binder 的目标），拒绝，报已批的那句（10.1）。
- 先查登记表的缘由：照 6.1 的字面先找文法，会把我们自己登记的产生式也算作"目标是 syntax constant"而拒绝，第二个 concept 用同一个模板 `mul (infixl "*" 70)` 就会报 "Notation … is reserved"。
- 第 2、3 步在 Pure 现有的导出下做不干净，所以给 Pure 加一个函数，见 (7)。
- **原常量是一个集合**：几条原常量之间按 6.6 的 R4 里"类型自带的几条之间取最具体的"。

**(5) 中缀模板带 section**
- 模板 key 是"槽、定界符、槽"的模板总是另含一条 section 的产生式（`(⊗)`，可带下标 `(⊗⇘R⇙)`），目标是同一个 key，读出来是不带参数的触发形状。
  否则 `+` 被顶替的地方 `(+)`、`foldr (+) xs 0` 都读不了（实测）。
- 我们自己的 section 产生式里，`(` 与符号是两个定界符：按值造的四个符号（定界符 `(`、符号的定界符、下标、定界符 `)`，(7)），相当于声明 `'(' ⊗_')`，不照 stock 把它们并成一个定界符 `(⊗`。
  并成一个的话，某个 concept 声明了中缀 `-` 之后 `(-` 成了关键字，`(-1)`、`(- x)` 就读不了。
  原型的测试加一条：导入声明了中缀 `-` 的 concept 之后 `(-1)`、`(- x)` 照常读。
- 登记时，原常量另行声明的 section（stock 的 `≤`、`∈` 是分开声明的）照 (4) 第 2 步找到，照同一条顶替规则处理。
- 打印：中缀的运算参数不足时，照 stock 印成 section 作用到已有的参数上，`(*)`、`(*) x`、`(*⇘K⇙)`；uncheck 也对这样的出现处做匹配（结构参数齐、槽位参数不足）。见 6.8 的 P1.3。

**(6) D 区各份 theory 数据的合并：都是取并集。** 凡是"拿掉了什么"都存成"多了一条记录"。
- **模板登记表**：逐 key。原常量（名字）取并集；被顶替的 indexed 常量（常量、key、结构类型）取并集；生效的模板留左边的。"已在哪个 theory 里整理过"是单独的一栏。
- **名字 key 表**：并集，只是名字的集合。名字的"类型自带的那一条"不存，读的时候问 Isabelle（6.1 后果第 3 条）。
- **每个 concept 的各部分**（6.10 的 (3)）：按 concept 名对上，值是同一个时直接用。存法用 session `Concept` 已有的 `Superseding`（类型层的短名也用它）：每个 concept、每个 key（符号连同 type pattern）一份声明的记录，合并是并集；
  条目另记它被写进时所在 theory 的长名与 build position，只用于 P2 的先后。【评审 `RULING.md` reuse-2，D 区定】
- **取代**（符号与名字相同）【标记计划 6.1】：只有声明一个条目的那个 concept 自己可以取代它，办法是把同一个 key 再绑一次。
  新的条目记下登记时同一个 concept、同一个 key 还活着的那些条目的集合；一个条目活着，当且仅当没有存下的条目把它列为被取代的。
  - 一支 theory 取代了、另一支还带着旧条目：合并后读新的。
  - 两支各自取代：合并后两个都活着，读到这个 key 的地方报歧义；之后再声明一次，取代这两个。
  - 只记"我取代了哪一个"不够：一条连着取代三次的链上，最旧的会复活。
  - 名字另记声明它的 theory：同一个 concept 在同一个 theory 里把同一个名字再声明一次，拒绝；符号在同一个 theory 里再绑是允许的。
  例：`Base` 声明 group；`Mine imports Base` 里 `context group begin notation gmult (infixl "*" 70) end`（`gmult` 是 group 的块里定义的一个运算；group 拥有自己的类型，可以把 monoid 来的 `*` 改绑给它）；
  `Other imports Base`；`U imports Other Mine`：group 的块里 `*` 是 `gmult`，两种 import 顺序都一样。
  `Other` 若也把 `*` 改绑到它自己的 `omult`，`U` 里 group 的块里的 `(x::'a) * y` 报歧义，直到 `U` 再绑一次。
- build position 合并后不重排，印的时候位置相同的按身份分先后。
- **实例的表**：同样按部分存，同样的身份与取代。printing table 不是 theory 数据，由合并后的表算出（6.8），不参与合并。
- D 区不存"每个全局实例满足哪些 concept"（不看 fact）。两个索引按需要算、缓存："key 名 ↦ 表里有它的 concept"；"concept 类型 ↦ 这个类型上的 concept"，后一个由类型层的拥有者的数据算出。
- 不参与合并的（不是 theory 数据）：存标记的槽（标记计划 7.1）、占位旁表、各种缓存。

**已知的限制**
- `unbundle no concept_name_subscript_syntax` 过不了合并，与 stock 的 `no_notation` 一样。
- binder 的 stock notation 的目标是 syntax constant，照已定的规则被拒绝。
  （带 `\<index>` 的 stock notation 撞上 concept 的模板时被顶替，rule 照 6.12 的 (1)，`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.3；它不挡 concept 的符号。）
- 别的输入写法不随之顶替【已知，暂未签收】：`≤` 被顶替之后，`≥`、`>`（input abbreviation）与 ASCII 的 `<=` 仍读成 `Orderings.less_eq`。
  order 的 concept 里 `y ≥ x` 与 `x ≤ y` 是两个运算，除非这个 concept 也声明 `≥`。
- 每个模板的 parse translation 都用同一个 stamp 登记（6.1），合并时同名同 stamp 算相等，不会报错。
- 开工前要核一遍：我们的 syntax constant 名（`_infix_star` 之类）有没有与 HOL、AFP 里已有的 syntax constant 重名。

**合并时的 warning**【编号 D16；作者 2026-11-22 15:15 UTC 批了打这句；句式与 D15 统一：作者 2026-12-07 03:29 UTC「不需要点出 by theory "L1.Monoid", which comes through an earlier import 这些」、03:29:33「可以」，主语 03:30 UTC「可以」（见 D15）】
印在 `theory` 那一行，不带 `⌂`；只是排版不同时不打。只说被忽略的是哪个 theory 的，不说生效的形状来自哪个 theory、也不说 import 的先后：

```
The mixfix syntax of "⊗" is already specified as infixl ‹⊗› 70, and the incompatible specification "infixr ‹⊗› 65" of theory "L2.Lattice" is ignored
```

几条时与 D15 同一个开头，行末写是哪个 theory 的；不同 theory 的几条列在同一张表里，不分段：

```
The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:
  "⊗"    infixl ‹⊗› 70   ignored: infixr ‹⊗› 65 of theory "L2.Lattice"
  "⊕"    infixr ‹⊕› 55   ignored: infixl ‹⊕› 60 of theory "L2.Lattice"
```

**合并时被顶替的 indexed notation 与生效的模板优先级或结合方向不同**（D16 的变体；(1) 的 indexed production 一条，`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.3）【作者 2026-12-06「批准」打这句；句式同 D16】。
用 D16 的两句，库自己的标注照原样印，带 `\<index>`（`ignored: infixl ‹⊗\<index>› 70 of theory "HOL-Algebra.Group"`）。不论 import 的先后都是 concept 的模板生效，"already" 在这里就是"已经生效"。

**声明时的 warning**【编号 D15；何时显示：作者 2026-11-22 15:15 UTC 问「是何时显示？」，答案即下面第一条。
句式：作者 2026-12-07 03:01 UTC「但你这里的说法有点误导，读起来像是 is read with something of concept "group"」，建议「就直接说生效的是什么，你的什么被 ignore 了」；concept D 改三处（`your` 换成写明是哪条声明；句末无句号；主语，见下）并补上原有记号的变体，作者 03:06 UTC「按你建议来吧」；
字段、常量、几条一起列的三种：作者 03:22 UTC「可以」；主语 "The mixfix syntax of …"：作者 03:29 UTC 建议，concept D 把动词改成单数 "is" 并推到 D15、D16 每一句，作者 03:30 UTC「可以」】
- 何时显示：在声明处。一条 concept 命令里字段的 mixfix、体内的一条 `notation`、或块里（含 `(in C)`）的 definition、abbreviation 带的 mixfix，
  它给某个符号写的优先级或结合方向与这个 theory 里这个符号已经生效的不同，就在这条命令上打一次；批构建和交互模式都印。
- 要说的只有一件事：这个符号的语法形状照已经生效的那个，这条声明写的那个被忽略；这条声明给这个符号的意思照样生效。`⌂` 在生效的形状之后，指向定下它的那条声明。
  块里的 `notation` 绑一个复合项：

```
The mixfix syntax of "⊕" is already specified as infixl ‹⊕› 65⌂, and the incompatible specification "infixr ‹⊕› 60" in the notation of "mult⇘add⇙" is ignored
```

- 生效的形状来自被顶替的原有记号时，Isabelle 不记产生式写在哪里，没有位置可指，`⌂` 换成 `by` 加那个常量：

```
The mixfix syntax of "+" is already specified as infixl ‹+› 65 by "plus", and the incompatible specification "infixr ‹+› 60" in the notation of "mult⇘add⇙" is ignored
```

  原有记号的形状按定界符与优先级重写出来，能写成 `infix`、`infixl`、`infixr` 的就写成那样（`infix ‹≤› 50`）。
  D15、D16 引的每个标注（生效的与被忽略的）都这样由一个函数从它的产生式写出（6.12 的 (7)），交 Pure 的 `Mixfix.pretty_mixfix_items` 印：优先级正是某种中缀的写 `infix`/`infixl`/`infixr ‹d› p`；binder 写 `binder ‹d› q` 或 `binder ‹d› [p] q`；
  其余写模板本身、印在一行（不带块与断行），全 0 的 `[ps]` 与为 1000 的优先级省掉。例：`binder ‹⨁› 10`、`‹𝟭›`、`‹_ upd _ to _› [1000, 0, 0] 900`、`‹_ ⊗ _› [70, 70] 70`、被顶替的 `‹if _ then _ else _› [0, 0, 10] 10 by "If"`。
  已批的各句都是中缀的例子，一字不变；关键字 `infixl` 等带 Pure 的关键字标记。
- 体内的 `notation` 绑一个常量：同第一句，引号里是常量名（`in the notation of "join"`）。
- concept 命令里字段的 mixfix：

```
The mixfix syntax of "⋅" is already specified as infixl ‹⋅› 70⌂, and the incompatible specification "infixr ‹⋅› 65" of the component "meet" is ignored
```

- 块里 definition、abbreviation 带的 mixfix（没有 `notation` 命令，说成这个常量的 specification）：

```
The mixfix syntax of "⋅" is already specified as infixl ‹⋅› 70⌂, and the incompatible specification "infixr ‹⋅› 65" of "join" is ignored
```

- 一条命令里有几条时（一条 concept 命令的几个字段，或一条用 `and` 连着几项的 `notation`）：每行是符号、生效的形状、被忽略的那个，各列按可见宽度对齐；`notation` 的行末写 `in the notation of "join"`。

```
The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:
  "⋅"    infixl ‹⋅› 70⌂            ignored: infixr ‹⋅› 65 of the component "meet"
  "+"    infixl ‹+› 65 by "plus"   ignored: infixr ‹+› 60 of the component "add"
```

**(7) Pure 里加一个去掉产生式的通用函数**
- **本质**：给 `Syntax` 加一个函数，"把满足给定条件的产生式从一份文法里整个去掉，并把被去掉的产生式交回来"。顶替要的两个动作（找出某个符号已有的产生式、撤掉它们）都用它。Pure 不因此认识 concept。
  这超出了"Pure 的现有文件只加钩子或单处调用"，是照作者 14:22 UTC 的话定的。
- **对 Pure 的改动**（共四处，后两处见下面"concept 这边怎样用"）：
  1. `Pure/Syntax/syntax.ML`：signature 加一行，结构里加一个函数，放在 `remove_syntax` 之后。

     ```
     val remove_xprods: (Syntax_Ext.xprod -> bool) -> syntax -> Syntax_Ext.xprod list * syntax
     ```

     ```
     fun remove_xprods pred (syn as Syntax (tabs, _)) =
       let
         val {input, consts, prmodes, parse_ast_trtab, parse_ruletab, parse_trtab,
           print_trtab, print_ruletab, print_ast_trtab, prtabs, ...} = tabs;
         val (xprods, input') = List.partition pred input;
       in
         if null xprods then ([], syn)
         else
           (xprods,
             Syntax
              ({input = input',
                keywords =
                  make_keywords (Symset.build (input' |> (fold o Syntax_Ext.fold_delims) Symset.insert)),
                gram = new_gram input',
                consts = consts,
                prmodes = prmodes,
                parse_ast_trtab = parse_ast_trtab,
                parse_ruletab = parse_ruletab,
                parse_trtab = parse_trtab,
                print_trtab = print_trtab,
                print_ruletab = print_ruletab,
                print_ast_trtab = print_ast_trtab,
                prtabs = fold (fn mode => Printer.remove_prtabs mode xprods) prmodes prtabs}, stamp ()))
       end;
     ```

     这是照 stock 的 `remove_syntax`（`syntax.ML:598-624`，读过）写的，没有编译过。与它的差别只有两点：
     要去掉哪些由条件从文法自己的列表 `input` 里挑，不是由调用方给出一份重新展开的列表；
     打印的条目在每个用过的 print mode 里都去掉（`prmodes` 列着它们，含默认的 `""`），因为一条产生式既然不在文法里了，任何 mode 都不该再按它印。translation 的各张表不动。
  2. `Pure/sign.ML`：signature 加一行 `val map_syn: (Syntax.syntax -> Syntax.syntax) -> theory -> theory`。函数本身早就有（`sign.ML:160`），`Sign` 自己所有改文法的入口都经它，只是没有导出。
- 依据：`Syntax_Ext.xprod` 与 `xsymb` 两个 datatype 连同构造子是导出的（`syntax_ext.ML:14-21`），所以条件可以在 Pure 之外看一条产生式的定界符、槽位、目标与优先级；
  `Printer.remove_prtabs` 是导出的（`printer.ML:33`）；产生式不带源码位置，可以用 `op =` 比（stock 自己就这样比）。
- 先例：dot_syntax 这个 feature 已经在同一个文件里加了一个导出的通用函数 `Syntax.has_notation`。本函数放在 `remove_syntax` 之后，与那两处不相邻，补丁不会相撞。
- **concept 这边怎样用**（都在 `concept_notation.ML`）：
  - 找：`#1 (Syntax.remove_xprods 条件 (Sign.syntax_of thy))`，结果只拿列表，不用返回的文法。条件是 (4) 第 2 步的那两种。只看项一级的产生式；类型文法里的 `'a × 'b` 之类不算。
  - 分类：看每条的目标。带逻辑常量标记（`\<^const>`）的是逻辑常量；带 `\<^indexed>\<^const>` 的是 indexed 常量（`lexicon.ML:490, 497`），照 (4) 第 3 步也顶替；其余（syntax constant、binder 的目标、没有目标的产生式）照 (4) 第 3 步拒绝。
  - 撤：`Sign.map_syn (#2 o Syntax.remove_xprods 条件)`，条件见 (1)"撤哪些"。theory 合并之后重撤是同一个函数的一次调用，文法只重建一次。
  - **模板就是产生式**：一个模板存成 Pure 从它的标注展开出来的那条产生式（`Mixfix.syn_ext_consts` 的结果，`register_template` 本来就算），化成 D 区的固定形式：左边 `logic`，项的槽 `logic`，绑定变量的槽 `idts`，目标是这个 key 的 syntax constant。
    key、优先级、排版都从这一个值读出；两个模板相同就是这两个值相等（6.12"用词"照字面成立）。被顶替的 key 生效的模板就是被撤掉的那条产生式，排版也是库的（(2)"被顶替的 notation 算最先登记的"照字面做）。
  - **加我们自己的产生式按值加**：下标的槽 `Argument (concept_index, 1000)` 插在第一个定界符之后；中缀另有 section，四个符号（定界符 `(`、符号的定界符、下标、定界符 `)`）；
    连同 syntax constant 与 parse translation，一个 syntax extension 一次经 `Sign.map_syn (Syntax.update_syntax Syntax.mode_default …)` 加进去。
  - **报错里引标注**：一个函数从产生式写出它相当的 `mixfix` 值（优先级正是中缀或 binder 的时写成 `infixl ‹d› p`、`binder ‹d› q` 等，否则写模板本身，全 0 的 `[ps]` 与为 1000 的优先级省掉），交给 Pure 印（`Mixfix.pretty_mixfix_items`，不带外面的括号）。D15、D16、P2 都用它。
  - 所以对 Pure 的改动共四处：上面两处，加 `Syntax.update_syntax` 的导出（只加 signature 一行，函数本来就有，`syntax.ML:608`），把 `Mixfix.pretty_mixfix` 拆出 `pretty_mixfix_items`（印法不变）。
  - 没有取的：模板存文本（等于抄 Pure 不导出的展开与扫描，约 65 行，升级时会悄悄对不上；作者的话不容它，见下面的出处）；Isabelle 自己的 `\<index>`（空的下标会变成上下文的默认结构）；新加 `add_xprods`；
    不导出 `update_syntax`（别的导出入口都收标注的文本，产生式得再写回文本）；用 `Mixfix.pretty_mixfix` 连外面的括号一起印（已批的 D15/D16 各句都要改字）；Pure 的 `Printer.get_infix`（只认打印表里一个常量的三个符号的形状，没有 binder 的）；不存、每次从文法里找生效的模板（每次扫整张文法，合并时仍要存一个选择）。
  - `\<index>` 写在 concept 的标注里时在 `register_template` 拒绝（6.15 已批的那句）；随这一改动一起做，因为模板丢掉下标参数，不查就会悄悄接受。
  - 登记时写 `(structure)` 的那两行 `raise Fail` 不在这一改动里，归 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.5。
  - 已知的边界，都只在报错的引文里：两个定界符之间只隔着块的边界时印出来连在一起（实现时可在中间写一个空格）；
    `\<index>` 写在类型不是函数类型的字段上时，先得到 Pure 自己的 "Missing structure argument for indexed syntax"（`syntax_ext.ML:385-386`），轮不到 D 区那句。
  - 原型的测试与变异检查照 `template/FABLE_DECISION_2026-12-12.md` 第 6 节。
  【评审 `concept_D_design_review_2026-12-11/RULING.md` reuse-1；三个 Opus 设计者与 Fable 裁判 `template/DECISION.md`；
  作者 2026-12-11 05:58 UTC「复制了两份 Pure 不导出的代码肯定是不能接受了。我们都在改源码了，哪怕你加个导出接口都好。有太多方法去更优雅地做你这个功能的，多一个导出一个函数没问题，能接受。」，所以模板存文本不是可选的做法。
  用户看得到的变化（binder 与一般 mixfix 的标注在 D15/D16 里印规范的一行写法、被顶替的符号保留库的排版）与 Pure 补丁的量（两行导出、`pretty_mixfix` 拆成两个函数）：作者 2026-12-12 08:59 UTC「run a Fable agent 交给它决定」，Fable 定照此做，没有要作者再选的（`template/FABLE_DECISION_2026-12-12.md`）。
  实现与 coercion 并入 concept 的私有树一起做，Pure 只重建一次；在那之前原型仍是旧的文本做法】
- **与被顶替的 stock 模板怎样比**：只比模板 key 与优先级（各个槽的和整体的），不比排版。
  stock 的 `≤` 是 `("(‹notation=‹infix ≤››_/ ≤ _)" [51, 51] 50)`（`Orderings.thy:181-182`），排版没法要求用户照抄；字段写 `infix "≤" 50` 就接手 `≤`，因为它的优先级正是 `[51, 51] 50`。
  字段写 `infixl "≤" 55` 时优先级不同，照 (2)"一条声明的标注与生效的模板不同时"。
  被撤掉的产生式里有优先级，所以"被顶替的 stock notation 的模板算最先登记的"可以照字面做。
- 没有取的两种做法：加三个函数（列出、按值加、按值删），多于需要；
  不改 Pure、靠"造一段样本文本去 parse 再看语法树"来找，不干净，而且字段的标注与 stock 的一字不差才撤得掉。
- 已知的边界：只在某个 print mode 里声明、不进文法的 notation（`notation (output)`）不在 `input` 里，这个函数碰不到，被顶替的常量在那个 mode 下仍按它印；这与 stock 的 `no_notation` 相同。
- 顶替 indexed production 时，剩下的产生式都不带来的 parse rule 与 print rule 一起撤（(1)），用 stock 的 `Sign.translations_global false`（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.3），这个函数只管产生式。
- 原型里要测的：对 `+`、`*`、中缀与前缀的 `-`、`≤`、`<`、`∈`、`if _ then _ else _` 各找一次，找到的正是 stock 的那几条（含分开声明的 section）；
  撤掉之后 `Groups.plus m n` 印成 `plus m n`、`(+)` 读不了；theory 合并之后重撤，文法只重建一次。

### 6.13 （作废）syntactic destruction 怎样走、怎样停

D 区不在项上拆假设，也不去找 notation 的来源：语句里只有写出来的标记给 notation（标记计划第 1 节）；concept 的 header 里只认整条的假设（6.9），块给的是它自己的结构（6.3.7）。
本节原来的内容（在项上走的那一遍怎样结束、选项 `concept_notation_extraction_limit`）随之取消；那个选项不再有。

### 6.14 （作废）语句自己的 concept 假设按书写先后读

语句里没有标记的 concept 假设不给 notation。标记之间的先后、一个标记对写在它后面的标记的影响，见标记计划 4.1。

### 6.15 Isabelle 原有的 `\<index>` 语法与 `(structure)`：检查新写的声明的钩子

【钩子与 `expression.ML` 的修改：自决，小组 `wf_97fcaab9-26c`（裁定 `concept_D_disable_index_syntax_team_report_2026-11-27.md`，不提交）；规则在 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md`（6.1）】

**钩子 `Syntax.New_Mixfix`**
- 在文法那里分不出"用户新写的"与"重放的"（打开 locale、bundle、合并都走同一处），所以检查不能放在那里。
- Pure 在五处"第一次接到一条 mixfix 声明"的地方调一个通用钩子 `Syntax.New_Mixfix`：
  `Proof_Context.prep_var` 读文本时、`Sign.gen_add_consts`、`Local_Theory.gen_syntax`、`Local_Theory.gen_notation`、`Proof.gen_write`。这五处从不重放已存的声明。
- session `Concept` 在这个钩子上登记检查。查什么、何时 warning、何时报错：`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.5。
- **stock 的一处要修**：`locale my_group = group + fixes c :: 'a` 时，`locale` 命令把导入的 locale 的隐含参数连同存着的 `(structure)` 经 `Proof_Context.read_var` 重读一遍（`expression.ML`），会对用户没写过的声明误报。
  修法：隐含参数改为 certify（`cert_var`），只有 `for` 子句才读；这是 Isabelle 在 class 那条路上已有的做法。没有导入 `Concept` 的 theory 里行为不变。

**Pure 的补丁**（签名；连同"这个写出来的类型是不是 concept 类型"的钩子，比较在 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 第 4 节）
【作者 2026-12-06「批准」，批的是改动的量（两个钩子、六处调用、`expression.ML` 一处修改）；随后说明「我只批准这些量级的修改量是可以的。但具体怎么做，怎么改，这些全都交给你」】
```
structure New_Mixfix: HOOKS                                    (* arg = Proof.context * (string * typ * mixfix) list *)
val check_new_mixfix: Proof.context -> (string * typ * mixfix) list -> unit
val check_new_notation: Proof.context -> (term * mixfix) list -> unit   (* Proof_Context *)
```
- 另有：上面五处各一个调用；`expression.ML` 的那处修改。`Sign.map_syn` 的导出与 `Syntax.remove_xprods` 是 6.12 已有的。
- 基础 theory 的 `setup`：`Context.theory_map (Syntax.New_Mixfix.add 0 Concept_Notation.check_new_mixfix)`。

**接受的缺口**（不报 warning，也不报错）：ML 调用方（`cert_var`、`Proof_Context.notation`、`Sign.syntax_global`；ML 用户可信）；
locale target 里带 `\<index>` 的 datatype 构造子（不经那五处）。

**文案**：作者 2026-12-06 都已批，在 10.1（"不是 concept 类型的变量上写 `(structure)`""没写类型的变量上写 `(structure)`""新写带 `\<index>` 的记号"）与 6.12 的 D16 之后。

**块里的 `notation`**【Pure 的改动量：作者 2026-12-06 14:03:40 UTC「批」；做法：自决，小组 `concept_D_block_notation_team_2026-12-06/RULING.md`】
- 本质：块里（concept 的块、实例上下文）写的 `notation t (mx)` 把 `t` 按块里的项读，符号进这个 concept（或实例）的表；块外与没导入 `Concept` 的 theory 照原版。
- 原版做不到（2026-12-06 实测，`concept_D_prototype/dev/Block_Notation_Probe.thy`）：`notation` 只读常量名，块里 `notation mult (…)` 报 `Undefined constant: "mult"`；
  `notation plus (…)` 被接受，却给整个 theory 加了原版的记号，块外也读得出。读完的声明是看不进去的 `Morphism.declaration`，D 区截不到；`notation` 命令也不能在后面的 theory 里再定义一次（`outer_syntax.ML:120-123`）。
- Pure 的改动：`Isar/local_theory.ML` 里一个通用钩子 `Local_Notation`（名字暂定），在 `notation_cmd` 里一处调用。问的是"这个 local theory 里有没有包管 notation"，答案是那个包的声明函数；没有人管时是 `NONE`，原版的代码一字不变地跑。
  形状照 `Named_Target.Other_Target` 与类型一侧已批的 `Local_Type_Names`（`CONCEPT_TYPE_WORLD_NOTATION_PLAN.md` 5.1）：判断只看在哪里写，不看写了什么，所以块里的 `notation` 不会有一部分漏到原版的文法里。
- D 区在块里的处理：逐个参数按块里的项读（`Syntax.read_term`），导出到 target；登记模板、6.16 的检查、D15、进表，这一串与块里 definition 的 mixfix 共用一个函数。
  `\<index>` 与 `(structure)` 在登记模板时拒绝（与字段的 mixfix 同一处，同一句已批的报错）。
- 块里的 `notation` 因此不经 `Local_Theory.gen_notation`，也就不经那里的 `New_Mixfix` 检查；它的 `\<index>` 由上一条拒绝。
- 证明里的 `write` 照原版（证明里只有写出来的标记添来源，6.3.7）；ML 调用方直接调项一层的 `Local_Theory.notation` 时照原版（ML 用户可信，同本节"接受的缺口"）。
- 块里三种写法各报错【作者 2026-12-06 14:05:11 UTC「同意」】：
  `no_notation`（表没有撤掉条目的办法，只有声明它的 concept 再绑一次才能取代，6.12 (6)；要撤原版的记号在块外写）；
  带 print mode 的 `notation`（模板只在默认的文法里，表不分 print mode）；
  项里有块的结构（实例上下文里另有实例的 `for` 变量）之外的变量（如块里再开 `context fixes x begin notation "f x" …`）。
  只在 concept 的块与实例上下文里报，别处照原版【作者 2026-12-06 14:05:41 UTC 问「但能否只在 concept/concept instance context 下报错？之外的命令还是能正常用的？」，答"是"】。
  三句都已批（10.1"块里写 `no_notation`""块里写带 print mode 的 `notation`""块里 `notation` 的项里有块的结构之外的变量"）。

### 6.16 同一个类型上，一个符号或短名只有一个意思

【作者 2026-11-27「确认采纳"同一个 record 类型上，符号与短名必须一致"」；细则：自决，小组 `wf_181986a4-d2d`。规则的全文与来历在标记计划第 6 节，本节是它在本文件里的落点，两处不一致时以标记计划为准。
"record 类型"现在读作"拥有它的那个 concept 的类型"】

- **重叠**：两个条目当作它们结构的函数来比：名字比结构类型，符号比"结构类型 ⇒ 条目的类型"；两边的类型变量都当变量、错开之后能合一，就重叠（`natm` 的 `nat monoid` 与 `intm` 的 `int monoid` 不重叠；`natm` 的与 monoid 的重叠；两个 concept 的类型参数名字不同，结果一样）。
- **不变式**，对建好的表说，继承来的条目都算：
  1. refinement 不把它拿到的 key 绑到别的项；对符号，也不能声明一个等于、或是拿到的 pattern 的实例的 pattern 而项不同。
     "拿到的"是它从来源拿到、在它自己的类型参数上的样子，经 major parent 或视图，哪条路都算。
     比的时候在同一个结构上比：两边共用 refinement 的类型参数，它们可以取任何类型；拿到的条目自己的类型变量也可以；新条目自己的类型变量不动，类型参数取的类型里也不能有它们（结构的类型先定，与新条目每次用到时的类型无关）。有这样一种取法使新条目的类型是拿到的那条的实例，就算。
     `'a group` 上的 refinement 声明 `*` 于 `nat ⇒ nat ⇒ nat`，拒绝（`'a` 取 `nat`）；标量作用 `'b ⇒ 'a ⇒ 'a` 是另一个 key，允许（要 `'a` 取新条目自己的 `'b`）；
     `*` 于 `'a set ⇒ 'a set ⇒ 'a set`，允许（没有哪个结构上两个类型相同）；`*` 于 `'b list ⇒ 'b list ⇒ 'b list`，允许（要 `'a` 取含 `'b` 的类型）。原型 `Declaration_Test` 两种声明先后都钉了这几例。
     `nat monoid` 上的 refinement 声明 `+` 于 `nat set ⇒ nat set ⇒ nat set`，不是拿到的 `nat ⇒ nat ⇒ nat` 的实例，允许，两种声明先后都一样。
     【比法：复审 `concept_D_design_review_2026-12-11/rereview/RULING2.md` 第 5 节第 9 条指出两边各自当变量的比法连 `'a set` 也拒；照规则的目的（不许变相的覆盖）改，D 区定，2026-12-11 告诉作者】
  2. 同一个类型上的两个 concept，在条目重叠处，不把一个 key 绑到不同的项。`(in natm) half` 与 `(in intm) half` 并存；`(in natm) units` 对 `(in monoid) units`，拒绝。
  3. 实例的表只添 key。挂在同一个常量上的几张实例的表不要求一致，按查找链的先后取（6.3.5"挂在同一个常量上的几张实例的表"）。
  - 拥有类型的 concept 可以把上面的类型来的 key 绑到别的项，只对它自己的类型生效。
- **key 归 concept，不归类型**【作者 2026-11-30「好吧，保持」】：comm_group 自己的 key 只在 comm_group 及其后代的块里、或标记成它们的结构上能裸写，不进每个群的块。写了结构的写法没有"原来的意思"可被改变，所以它按类型读（6.3.9）。
- **声明处的检查**：D 区提供一个函数，凡是命令自己写下一条绑定的地方都调它
  （块里与 `(in C)` 的 definition、abbreviation，含包生成的常量；块里的 `notation`；体内的实例名；实例上下文里的同类声明），
  这条绑定破坏上面三条之一时，拒绝这条命令。调用方是 A 区、C 区的命令。
  header 里的字段与 qualifier 不调它：有字段或 qualifier 的 concept 拥有自己的类型（类型层把 view 的叶子算作它的叶子），它下面还没有别的 concept，没有可比的。
  拿它比的是：同一个类型上别的 concept 自己声明的条目；这个 concept（是 refinement 时）从来源拿到的条目；别的 refinement 已经声明过这个 key、又会因这条声明多拿到一条的情形，经哪条路拿到都算（标记计划 6.4"拿这条绑定与什么比"）；
  实例上下文里写下的 key，与按类型读（6.3.9）在这个实例的结构类型上给出的候选比（同处；例：comm_group 经 header 拿到 `finprod` 之后，`context group.sub begin definition finprod … end` 被拒绝）。
  不算冲突的：同一个 concept 在后来的 theory 里把一个 key 再绑一次；拥有类型的 concept 覆盖上面的类型来的 key；
  同一个类型上不相干的另一个 concept 只是经 header 从别的类型拿到、自己没有声明的条目（那种冲突用到时才报，下一条）。
  被拒绝的例：`(in comm_group) inv`；group 有 `center` 时的 `(in comm_group) center`；`context comm_group begin notation cmult (infixl "*" 70) end`；group 有 `sub` 时的 `concept_instance (in comm_group) sub …`；`context group.sub begin definition inv … end`。
  文案在 10.1"声明处被拒绝的绑定"。
  时间：一条绑定在一个用过就丢的 theory 值上，为每个已经自己声明了这个 key、又不拥有类型的 concept 算一次它拿到的条目（它来源的表在那个值上都重算一次）；别的 concept 只看它自己的条目。
  实测（2026-12-12，原型，负载约 4；经 `declare_notation` 在底层 concept 的块里声明一个符号）：一条声明约 25–36 µs；
  下面有 R 个各自声明了同一符号的 refinement 时，比它们声明别的符号时多花的，R 到 50 都在噪声以内（0.3–6 µs，不随 R 增长）。
  量的是每个 refinement 只有一个 parent 的平的结构；有视图或更深的祖先时，每张来源的表在那个值上仍只算一次（缓存）。
  【复审 `rereview/RULING2.md` 第 5 节第 11 条；代价【已知，暂未签收】：作者 2026-12-12 09:24 UTC 在会话 B3「请把所有的代价都列为已知，暂不签收」】
- **不是命令自己写下的冲突**（经 major parent、说 `\<S>` 的假设、视图、import 带进来的条目之间的，或 theory 合并之后才出现的）：声明处与导入处都不拒绝；读到同一个 key 有两个项的地方在那里报，只碰到一个意思的读法不受影响。
  【作者 2026-11-29「两个 concept 带进同一个符号时：接受声明，用到时报歧义并提示写 ⊑⇘div_monoid M⇙。是这样」】
- **接受的后果**：一个类型的名字空间里也包括包生成的常量；上游后来给拥有类型的 concept 加了名字，下游共用类型的 concept 已有同名定义时，下游报错。

---

## 10. 用户可见文案（本文件只收 D 区的）

对所有文案都适用的规则在 `CONCEPT_PLAN_INDEX.md` 第 10 节与 `CONCEPT_AGENT_README.md` 第 1 节。标记的各句文案（标记计划第 9 节第 10 条）批了的也收在本节。
各句例子里的名字、项、类型都是例子，用的时候填实际的。

### 10.1 已批

**D 区文案的通用规则**
- `⌂` 表示附位置（`Position.here`）：PIDE 里是红线，批构建里渲染成 `(line N of "file")`；不手写行号，不复述操作数。没有位置时 `⌂` 什么都不印（块的来源 `ring \<S>` 没有位置）。
- 已批的文案在它仍然为真的情形里一字不改；新情形只加变体，变体与新文案要作者逐字批。
- 文案里 concept 的字段叫 component，不叫 field；本节已批的几句照此只换了这个词
  【作者 2026-12-06 在会话 concept A1 里「我在 TAT 中的设计已把 `field` 统一命名为了 `component` 请统一改」「确认 把 field 统一改成 component，只改单词」】。
- 多个未决的占位各报一段。
- 候选的项怎样印，看候选之间靠什么区分【作者 2026-12-05：「能写 `center⇘group G⇙` 的就这样，实在不行的再 raw term」「别的文案也可以类似这样改」；分两种：自决，他批了照此改的各句】：
  - 靠类型以外的东西区分（几个 concept 或几个来源各给一个项）：用 D 区的打印在报错处的 context 里印，即读回来正是这个候选的最短写法，没有就印名字；运算单独出现时印成 section（`(⊙⇘comm_group G⇙)`）。行末不加括号。
  - 靠类型区分（类型未定；没有候选对得上类型）：按 stock 的形式印，关掉 D 区的折回，与印符号列表的项是同一个函数（6.8 的 P2）；短名是名字类 key、而这里的来源提供它的，印成限定名（`Hilbert_Choice.inv`；候选行只出现在来源提供这个 key 的地方）；隐藏视图的那一步照常开着。
    这时不能用 D 区的打印：它的保证（G1）以类型都已标好为前提，几个候选会印成同一个样子（`monoid.mult G` 与 `monoid.mult (group.monoid G)` 都印成 `(*⇘G⇙)`）。
- 对用户说 "write the structure"、"written without a structure"、"structure"；不说 index、subscript、implicit structure【"structure"：作者 2026-12-03 13:28 UTC「直接说“no structure here provides it” 会更好吗？我是在想 “implicit structure” 是否有点奇怪？」】。
- 叫用户去做什么的那句以 "Please" 开头【作者 2026-12-05「统一加」，规则在公共文件第 10 节】。
- 一段报错里不重复信息【作者 2026-12-05「我只是叫你别重复信息，不是叫你紧凑」】。
- 报错不猜用户想用哪个结构或哪个项，只说事实与写法【作者 2026-12-04「我建议你别假设用户的意图，太危险。」】；已批的提示照旧（如"没有写结构、没有任何候选"的第二行）。
- 候选行的 `:` 各行对齐，括号也各行对齐【作者 2026-12-05「如果能对齐的话还是对齐的好了」】。
  宽度按印出来的文本里看到的列数量：每个符号算 1 列，`⇘`、`⇙` 也各算 1 列（Isabelle 的 `Symbol.length` 把它们算 0，这里不照它）；
  候选行里的项与类型各印成一行（`Pretty.unformatted_string_of`），不在页宽处折开，所以每一行都参与对齐（2026-12-07 实测：照页宽印时，长的项在格子中间折行，整张表错开）
  【作者 2026-12-05「可以，冒号要对齐」，看的是 `center⇘group G⇙` 一行与 `comm_group.center G` 一行；量法：自决】。
- 列举带引号的几项：两项 `"a" or "b"`（作主语时 `"a"⌂ and "b"⌂`），三项及以上 `"a", "b" or "c"`（`"a"⌂, "b"⌂ and "c"⌂`）；单复数与 is/are 按个数算。
- 不是中缀的 notation 在句子里引定界符，参数位置写 `_`（`"[_, _]"`）；infix、prefix、postfix、零元的模板引符号本身。
- 引号：句子里有断句歧义的名字、项、类型加双引号；候选列表里单独成行的项与类型、mixfix 标注、括号里的 `G :: nat monoid` 不加
  【作者 2026-11-22「meet，magma 这些都要加双引号」；2026-11-23「句子里的类型也加引号 要加引号，候选列表的行 不要」「没有断句歧义的地方不需要加引号。」；2026-12-05 对假设的名字「这里 "c"⌂ 不需要加双引号」】。
- 靠类型区分的候选，行末的括号说这个候选从哪里来：来源是标记时引这个标记的意思 `C K`，`⌂` 在标记处（`fixes R :: "'a ring" (structure)` 也引成 `(from "ring R"⌂)`）；
  块的来源不带 `⌂`：`(from "ring \<S>")`、`(from "group int.group")`；header 的来源引它的那条假设；按类型读的候选写它在 `G` 是什么类型时算数（`(if G :: nat monoid)`）【自决，小组 `wf_3307468d-b55`；后一种的写法是作者 2026-12-05 给的】。
  来自 Isabelle 的默认结构的候选（被顶替的 indexed 常量作用到它上，`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）写 `(from the structure "G")`，不带 `⌂`【作者 2026-12-06「可以」】。
  类型自带的那一条（符号的原常量；名字的是 Isabelle 在此处对这个短名的读法，候选行印成限定名）写 `(without a structure)`。
  【名字也有这一行：作者 2026-12-07 05:02 UTC「可以」。说法：作者 2026-12-09 11:55 UTC「我们不要说 "original"」，13:37 UTC 赞同 concept D 的建议，用 D 区对用户已在用的 "without a structure"；
  已批各句随之改，作者交 concept D 自决（「这个交给你自决，酌情而定吧」），为的是同一个候选在各句里只有一种说法】。例（"类型未定"那句）：

  ```
  Ambiguous notation "𝟭"⌂
  Candidates:
    Concept_Alg.monoid.one M  : 'b    (from "monoid M"⌂)
    Group.monoid.one G        : 'a    (from the structure "G")
  Please annotate it with its type
  ```
- 带下标的各句用于名字时【作者 2026-11-22「好」，编号 B9】：`Ambiguous notation "k⇘G⇙"⌂` 换成 `Ambiguous name "k⇘G⇙"⌂`；`Notation "k⇘G⇙"⌂ cannot be resolved` 换成 `The name "k⇘G⇙"⌂ cannot be resolved`；
  理由里引的 key 是裸名字（`bind "inv"`、`provides "le"`）。名字没有 `k⇩∅` 的各句（`inv⇩∅` 照 `CONST` 读），也没有"多条重载都对得上"那一句（下文）。

**模板撞上目标是 syntax constant 的产生式、或保留集合里的常量**（2026-11-14 批；6.1）：

```
Notation "'_" is reserved and cannot be used for user constants
```

**类型未定**（出现处的类型还有没定的部分，通常是操作数的类型，几个候选都还可能；6.7 的 E2"最后检查"的第 2 种。已全定时报"标记的结构里拷贝的类型未定"）【作者 2026-11-09 批，变体 2026-11-22 批（编号 B7），末行 2026-12-05「批准这样改」；
首行不写原因、名字的末行：作者 2026-12-07 04:22 UTC 问「“the type "?'c" of its argument is not determined” 这个有点奇怪，你想说什么？」，04:28 UTC 建议首行只写 `Ambiguous name "inv"⌂`、末行 `Please annotate the operator with its type`；
concept D 建议名字的末行直接引名字、符号的末行保留给操作数标类型（给中缀符号标类型要改写成 `((+) :: …) a b`），作者 05:02 UTC「可以」】。
首行只说有歧义，原因由下面的候选列表说明（印 `?'a` 对用户没有信息）：

```
Ambiguous notation "+"⌂
Candidates:
  monoid.mult (ring.add R)  : 'a ⇒ 'a ⇒ 'a           (from "ring R"⌂)
  plus                      : ?'a::plus ⇒ ?'a ⇒ ?'a  (without a structure)
Please annotate an operand with its type
```

- 符号的末行：几个操作数共用这个类型时如上；只有一个操作数时 `Please annotate the operand with its type`；没有操作数时 `Please annotate it with its type`；操作数的类型各不相同时 `Please annotate its operands`。
- 名字的末行一律引这个名字（不论有几个参数、有没有参数；用户可以照候选行上印的类型直接写 `(inv :: 'a ⇒ 'a) x`）：

```
Ambiguous name "inv"⌂
Candidates:
  group.inv G         : 'a ⇒ 'a                  (from "group G"⌂)
  Hilbert_Choice.inv  : (?'a ⇒ ?'b) ⇒ ?'b ⇒ ?'a  (without a structure)
Please annotate "inv" with its type
```

- 提示不提写结构：写结构只能选到有结构的候选，标类型对每个候选都管用。
- `k⇩∅` 的变体（一个模板的几个原常量，操作数的类型未定；少见，下面的 `op1`、`op2` 是示意）：首行引用户写的 `"+⇩∅"`，末行照符号的规则；末行不提 `⇩∅`，理由同上一条
  【作者 2026-12-09 13:37 UTC 赞同 concept D 的建议用 "without a structure"（建议里给了这一句的全文）；引的写法改成 `⇩∅`：16:06:05 UTC「文案也批准」】：

```
Ambiguous notation "+⇩∅"⌂
Candidates:
  op1  : ?'a::foo ⇒ ?'a ⇒ ?'a  (without a structure)
  op2  : ?'a::bar ⇒ ?'a ⇒ ?'a  (without a structure)
Please annotate an operand with its type
```

**类型已定、但没有候选对得上**【作者 2026-11-22 批，编号 A1】。只对占位有这句；只有一个候选时当场代入，对不上是 Isabelle 自己的 "Type unification failed"。

```
Notation "⊗"⌂ cannot be resolved: no candidate fits its type "int ⇒ int ⇒ int"
Candidates:
  monoid.mult R  : 'a ⇒ 'a ⇒ 'a    (from "ring R"⌂)
  monoid.mult S  : 'b ⇒ 'b ⇒ 'b    (from "ring S"⌂)
```

名字的首行是 `The name "inv"⌂ cannot be resolved: no candidate fits its type "int ⇒ ?'c"`，末行加 `If "inv" is meant as a variable, please fix it first`。
列表列出这个占位的全部候选，按候选的次序；类型是报错那一刻出现处的类型。
带下标按类型读、`G` 的类型没定的占位（6.6 的 R2.3）：首行引用户写的形式；候选行末尾写这一行在 `G` 是什么类型时算数；末行请用户给 `G` 标类型
（这种情形正是因为不知道 `G` 的类型，标了之后要么读得出，要么换成指出真正问题的报错）【作者 2026-12-05「好」；括号的写法是他给的】：

```
Notation "⊙⇘G⇙"⌂ cannot be resolved: no candidate fits its type "real ⇒ real ⇒ real"
Candidates:
  natm.op G  : nat ⇒ nat ⇒ nat    (if G :: nat monoid)
  intm.op G  : int ⇒ int ⇒ int    (if G :: int monoid)
Please annotate "G" with its type
```

名字的首行是 `The name "inv⇘G⇙"⌂ cannot be resolved: no candidate fits its type …`。`G` 的类型已经定了的情形，候选都在 `G` 的类型上，照上面的原句，不加括号与末行。

`k⇩∅` 的变体（几个原常量，没有一个对得上）【作者 2026-12-09 13:37 UTC，同上；`⇩∅`：16:06:05 UTC「文案也批准」】：

```
Notation "+⇩∅"⌂ cannot be resolved: no candidate fits its type "int set ⇒ int set ⇒ int set"
Candidates:
  op1  : ?'a::foo ⇒ ?'a ⇒ ?'a  (without a structure)
  op2  : ?'a::bar ⇒ ?'a ⇒ ?'a  (without a structure)
```

**类型同时对得上同一张表里的几条、没有一条更具体**（6.6 的 R4）【作者 2026-11-22 批，编号 A2；
首行中段：作者 2026-12-10 03:37 UTC「several names "foo" match the type 也有点奇怪，需要更清晰地说明，例如 multiple overloaded bindings "foo" match ...」，concept D 照这个方向拟了下面的写法（主语是被重载的 key），03:38:22 UTC「可以」】：

```
Ambiguous notation "⊗"⌂: the overloaded "⊗" has multiple bindings that match the type "'a ⇒ 'a ⇒ 'a" of this occurrence, and none of them is more specific
Candidates:
  X.ract \<S>  : 'a ⇒ ?'c ⇒ 'a    (from "X \<S>")
  X.lact \<S>  : ?'b ⇒ 'a ⇒ 'a    (from "X \<S>")
Please write the intended term directly instead of the notation
```

候选按候选的次序列，同一张表里是 P2 的先后（自己的条目新的在前），所以 `lact` 先声明、`ract` 后声明时 `ract` 在前。
【两行的先后：表只有一种先后（评审 `concept_D_design_review_2026-12-11/RULING.md` 3a-3，D 区定）；作者批时两行的先后相反；作者 2026-12-12 08:57 UTC「交给你自决」，concept D 定照表的先后】

名字没有这一句：一张表里同一个名字的两条是没有哪条命令写下的冲突，报"同一个 concept 在两支 theory 里各绑了一次"或"没有写结构、同一个结构的几个 concept……"那句（6.7 E2 的最后检查）
【作者 2026-12-11「对对，就继续"两支都留着、用到时报歧义"」；原来批的名字变体随之删去】。
写了结构的出现处：首行开头引写出来的形式，中段引 key（`Ambiguous notation "⊗⇘G⇙"⌂: the overloaded "⊗" has multiple bindings that match …`），与 R2.2 那句引 key 一样；候选行与末行照上【作者 2026-12-10 03:38:22 UTC「可以」，四句一起批】。

`k⇩∅` 的变体（几个原常量都对得上已定的类型、没有哪个更具体；它们就是被模板顶替的那几条 stock 产生式的常量，"without a structure" 已在每一条候选行上，首行不再说）
【作者 2026-12-09 14:26 UTC「可以」，批的是首行中段；`⇩∅`：16:06:05 UTC「文案也批准」；中段随 A2 2026-12-10 03:38:22 UTC 改】：

```
Ambiguous notation "+⇩∅"⌂: the overloaded "+" has multiple bindings that match the type "nat ⇒ nat ⇒ nat" of this occurrence, and none of them is more specific
Candidates:
  op1  : ?'a::foo ⇒ ?'a ⇒ ?'a  (without a structure)
  op2  : ?'a::bar ⇒ ?'a ⇒ ?'a  (without a structure)
Please write the intended term directly instead of the notation
```

**没有写结构、没有任何候选**（这个位置的来源都不提供这个 key；符号没有原常量，名字 Isabelle 在这里也不把它读成常量；6.4 第一步 (d)）
【作者 2026-12-04「批准这两句」；"no structure here" 与 `"⊗⇘the structure⇙"` 的写法是他给的】：

```
Notation "⊗"⌂ cannot be resolved: no structure here provides it
Please write "⊗⇘the structure⇙" to say which structure is meant
```

```
The name "carrier"⌂ cannot be resolved: no structure here provides it
Please write "carrier⇘the structure⇙" to say which structure is meant; or if "carrier" is meant as a variable, please fix it first
```

header 里没有 `fixes`，末尾的 "fix it first" 照下面"在 concept 的 header 里的变体"换。

**`k⇩∅` 而模板没有原常量**（6.4 第一步 (a)、(d)；如 concept 自己引入的 `⊗`）【作者 2026-12-09 13:37 UTC，同"类型未定"的 `k⇩∅` 变体；`⇩∅`：16:06:05 UTC「文案也批准」】：

```
Notation "⊗⇩∅"⌂ cannot be resolved: "⊗" has no meaning without a structure
```

没有叫用户去做什么的一行：用户已经说了要类型自带的那一条，再提示写结构就是在猜他的意图（上文通用规则"报错不猜用户想用哪个结构或哪个项"）。
名字没有 D 区的句子：`inv⇩∅` 照 `CONST` 读，报的是 Isabelle 自己的。

**带下标、结构的类型上没有这个 key**（按类型读，这个类型上没有 concept 提供它；6.6 的 R2.2）【作者 2026-11-15 批，2026-12-03「批准」】：

```
Notation "⊑⇘G⇙"⌂ cannot be resolved: no concept with the type "'a group" of "G" provides "⊑"
```

用于名字时照 B9 换词，并在被查的 concept 有一个带名字的字段的 concept 提供这个名字时加第二行【第二行：作者 2026-11-22「好」，编号 B11】：

```
The name "le⇘G⇙"⌂ cannot be resolved: no concept with the type "'a ordered_group" of "G" provides "le"
"le" is a name of the component "ord" of "G"; please write the structure: "le⇘ord⇘G⇙⇙"
```

**带下标、按类型读出两个意思**（6.6 的 R2.2；6.7 的 E2"最后检查"；6.3.9）【作者 2026-12-05「可以」，候选按 D 区的打印印】：

```
Ambiguous notation "⊙⇘G⇙"⌂
Candidates:
  (⊙⇘comm_group G⇙)       : 'a ⇒ 'a ⇒ 'a
  (⊙⇘nilpotent_group G⇙)  : 'a ⇒ 'a ⇒ 'a
Please write one of the above terms
```

例子里的候选行假定 `⊙` 绑的项没有能读回去的名字。`⊙` 绑的是 comm_group 体内定义的常量 `cmult` 时（6.6 R2.2 的例子就是这样），`cmult` 是 comm_group 的名字（6.3.2 第 6 类），D 区的打印照 6.4"打印"第 3 步 (二)（同一个 `K`，`k⇘K⇙` 先于 `k⇘C K⇙`）印成 `cmult⇘G⇙`；原型测试 `Explicit_Merge_Test` 钉的就是这样的行【concept D 2026-12-07 判断，告诉作者】。

拥有者的表与一个共用类型的 concept 各给一个项（6.3.9），用于名字（B9）【这一句是作者 2026-12-05 自己写的；首行照 B9 用 `name`：作者 2026-12-05「可以，冒号要对齐」；
第二个候选行原是 `comm_group.center G`，改成 D 区实际印的下标写法（照上面"能写 `center⇘group G⇙` 的就这样"）：作者 2026-12-12 09:07 UTC「交给你自决」，concept D 定改】：

```
Ambiguous name "center⇘G⇙"⌂
Candidates:
  center⇘group G⇙       : 'a set
  center⇘comm_group G⇙  : 'a set
Please write one of the above terms
```

用于名字时首行都是 `Ambiguous name "k⇘G⇙"⌂`。
这两种局面多在互不导入的 theory 各自声明、合并之后出现（6.16）；一个 refinement 经 header 拿到的条目与另一个 refinement 自己的条目也会这样，不必合并（标记计划 6.5）。
这一句在两个项都对得上出现处的类型时才报；操作数的类型还没定时报的是"类型未定"那一句（6.6 的 R2.4 作废的那一行）。
挂在同一个常量上的几张实例的表在实例上下文之外各给一个项时（6.3.5）也用这一种，候选印全名：首行 `Ambiguous name "foo⇘int.monoid⇙"⌂`，候选 `int.monoid.foo` 与 `int.comm_monoid.foo`【作者 2026-12-06「可以」，答的是"照已批的歧义文案报错"】。

**带下标、结构的类型未定**（按类型读，`r` 的类型在类型推断之后仍没有 type constructor；6.6 的 R2.3）【作者 2026-12-05「批准这一句」；末行与括号的写法是他给的】：

```
Ambiguous notation "*⇘G⇙"⌂: the type of "G" is not determined
Candidates:
  monoid.mult G                 : 'a ⇒ 'a ⇒ 'a    (if G :: 'a monoid)
  monoid.mult (group.monoid G)  : 'a ⇒ 'a ⇒ 'a    (if G :: 'a group)
Please annotate "G" with its type
```

用于名字时首行是 `Ambiguous name "carrier⇘G⇙"⌂: the type of "G" is not determined`。

**标记的结构里拷贝的类型未定**（出现处的类型已经全定；一个标记的结构里有一份拷贝的类型推断定不下来；有剩下的候选不用这个结构；6.6 的 R6.4，6.7 的 E2"最后检查"的第 3 种）
【规则：Fable agent 决定，作者 2026-12-09「这个交给一个 Fable agent 去决策」。
候选行：作者看了 B7 式的候选行问「你不是说类型已经定了，甚至都一样吗？」，交 concept D 自决、与 Fable agent 讨论（「这里你自己自决吧，最好跟 Fable agent 讨论一下」），照它的建议定（`concept_D_copy_type_message_decision_2026-12-09/LINES.md`）。
首行与末行：作者问「这里的根因是 G 的类型不确定吗？那万一 G 就是关于 'a 的呢？」「但这个报错信息难道不奇怪吗？不误导吗？」「那后面的 "Please annotate "G" with its type" 不是就更加奇怪了吗？？」；
concept D 与 Fable agent 改成下面的写法（同目录 `OPTIONS.md`），作者 2026-12-09 10:37:08 UTC「批准」】：

```
Ambiguous notation "⊗"⌂
Candidates:
  mon.mult (grp.mon G)  : 'a ⇒ 'a ⇒ 'a    (from "grp G"⌂, if G :: 'a grp)
  mon.mult (grp.mon H)  : 'a ⇒ 'a ⇒ 'a    (from "grp H"⌂, if H :: 'a grp)
Please write one of the above terms
```

```
Ambiguous name "twice"⌂
Candidates:
  group.sub.twice G K  : 'a ⇒ 'a    (from "Instance_Test.group (group.sub G K)"⌂, if G :: 'a group)
  Instance_Test.twice  : 'a ⇒ 'a    (without a structure)
Please write one of the above terms
```

- 首行是 B7 的首行，不说原因；末行是"带下标、按类型读出两个意思"那一句。不叫用户去标拷贝的类型：标了之后哪个候选胜出由候选的先后定，报错里看不出（R6.4）。
- 候选行的类型都是出现处的类型（这时它没有类型变量，各行相同），照 R2.3 那句的样子。
- 对不上 τ 的候选，行末加它自己的条件 `if K :: T`：`K` 是这个候选要定类型的那份拷贝（E2"最后检查"第 3 种），`T` 是 τ 与它的 pattern 合一给这份拷贝的类型，里面留下的类型变量写成 `_`（`if f :: _ ⇒ 'a grp`）。对得上 τ 的候选不加条件。
- 来源与条件在同一个括号里：`(from "grp G"⌂, if G :: 'a grp)`；没有来源文字的候选只写条件 `(if K :: T)`，即 R2.3 的括号。类型自带的那一条照旧 `(without a structure)`。
- 候选行印的是写进了结构项的候选：结构项照写的印，类型推断之后定下的部分照推断出来的。写进文本读回来就是它自己，末行因此成立；写了结构的出现处也一样。
  这要核：候选行是在关掉 concept 记号折叠的上下文里印的，与用户读的上下文不同。每行先照现在的印法印，再在用户读的上下文里读回；读不回那个候选的行，改用 `Roundtrip_Syntax`（`contrib/Performant_Isabelle_ML/library/roundtrip_syntax.ML`）在用户读的上下文里印。
  已批文案的字句不变，变的只是这样的行里项的写法。【自决；concept A1 2026-12-10 转来的审查（作者令它查"印给人照抄却没用 Roundtrip_Syntax"一类的疏漏）】
- 写了结构的出现处首行照 B7 引写出来的形式（`Ambiguous notation "⊗⇘r⇙"⌂`）。

**没有写结构、同一个结构的几个 concept 把这个 key 绑到不同的项**（一个结构被几个 concept 标记，或一张表里一个 key 留着由几个 concept 带来的几个项；6.6 的 R1）
【写法是作者 2026-12-05 给的，「可以」；候选按 D 区的打印印，同日「可以」】：

```
Ambiguous notation "⊑"⌂
Candidates:
  (⊑⇘div_monoid M⇙)     : 'a ⇒ 'a ⇒ bool
  (⊑⇘suffix_monoid M⇙)  : 'a ⇒ 'a ⇒ bool
Please write one of the above terms
```

用于名字时首行是 `Ambiguous name "k"⌂`。

**同一个 concept 在两支 theory 里各绑了一次**（互不导入的两个 theory 各把同一个 concept 的同一个 key 绑到不同的项，合并之后两条都算数；6.12 的 (6)）【作者 2026-12-05「批准」】：

```
Ambiguous notation "*"⌂: concept "group" binds it in both "Mine" and "Other"
Candidates:
  gmult  : 'a ⇒ 'a ⇒ 'a
  omult  : 'a ⇒ 'a ⇒ 'a
Please write one of the above terms
```

候选按 D 区的打印印（`*`、`*⇘\<S>⇙` 读回来仍是歧义，退回名字）。在这个 theory 里再绑一次也能消除歧义，提示里不提（修法不止一种）。用于名字时首行是 `Ambiguous name "k"⌂: …`。

**带下标、`K` 是 implicit structure、它的标记所说的 concept 没有这个 key、按类型读又有两个意思**（6.4 第一步 (c) 第 2、3 条）
【首行是作者 2026-11-22 给的写法（编号 B10），`⌂` 在用户写的标记处；2026-12-05「我也觉得这里不需要"Please write one of the above terms" 其他都可以」】：

```
Ambiguous notation "÷⇘G⇙"⌂: "monoid G"⌂ does not provide "÷"
Candidates:
  (÷⇘comm_group G⇙)       : 'a ⇒ 'a ⇒ 'a
  (÷⇘nilpotent_group G⇙)  : 'a ⇒ 'a ⇒ 'a
```

`G` 上几个标记都没有时：`"monoid G"⌂ and "comm_monoid G"⌂ do not provide "÷"`；三个及以上 `"a"⌂, "b"⌂ and "c"⌂ do not provide …`。用于名字时首行是 `Ambiguous name "k⇘G⇙"⌂: …`。

**`k⇘C K⇙` 而 `C` 不提供 `k`**（6.4 第一步 (c) 第 1 条；不转去按类型读）
【作者 2026-12-05「我感觉这里 `Notation "⊙⇘monoid G⇙"⌂ cannot be resolved: "monoid" does not provide "⊙"` 就够了？」；修法不止一种，不加提示】：

```
Notation "⊙⇘monoid G⇙"⌂ cannot be resolved: "monoid" does not provide "⊙"
```

用于名字时是 `The name "pow⇘monoid G⇙"⌂ cannot be resolved: "monoid" does not provide "pow"`。

**下标前面的标识符不是名字类 key（`f⇘G⇙`）**【作者 2026-11-22 给的写法，编号 A5】：

```
The name "f"⌂ cannot be written with a structure "G": no concept has a component, definition or instance named "f"
```

**一个标记的结构项里用到只有写在它后面的标记才提供的 key**（6.6 的 R3）【作者 2026-11-27「赞同 A3 新稿」；2026-12-05「原本的写法就可以」】：

```
The name "sub"⌂ cannot be resolved inside "group (sub H)"⌂
Please write its structure: "sub⇘G⇙"; or if "sub" is meant as a variable, please fix it first
```

符号的写法：`Notation "⊠"⌂ cannot be resolved inside "group (H ⊠ K)"⌂` / `Please write its structure: "⊠⇘G⇙"`。
`inside` 后面引的是这个标记的意思 `C K`（与 `(from "…")` 同一个引法），`⌂` 在标记处。

concept 的 header 里的写法（6.9 的 H1.2：说别的结构的假设按书写先后读，写在后面的假设带来的符号在前面的结构项里用不上）【首行作者 2026-11-27「很好」，第二行 2026-12-05「可以」】：

```
Notation "⊙"⌂ cannot be resolved inside "group (sub (A ⊙ B))"⌂
Please write its structure: "⊙⇘comm_group (quotient N)⇙"
```

下标里写的是提供它的那条假设的 `C K`（读这条假设时那条假设还没生效，只写 `K` 不知道按哪个 concept 读）。
名字的第二行末尾接 header 里的变体：`…; or if "x" is meant as a variable, please bind it with "⋀x." or use another name`。

**一个标记写在另一个标记的结构项里**（标记计划 3.4；只想让结构项里的一段照某个结构读，用注解，它在结构项里照常读）【作者 2026-12-07 16:03:37 UTC「可以」】。第一个 `⌂` 在里面的标记处，第二个在外面的标记处：

```
The mark "grp H ⟦structure⟧"⌂ cannot be written inside "grp (F (grp H ⟦structure⟧))"⌂
Please write it before that mark, or annotate the term it is meant for with "⟦structure: grp H⟧"
```

**同一个 concept 在同一个 theory 里把同一个名字声明两次**（2026-11-15 批；6.10 的 (6)）：

```
The name "inv" is already bound to "group.inv" in concept "group"
Please use a different name
```

**声明处被拒绝的绑定**（6.16"声明处的检查"）。各句的首行与末行相同，第二行说为什么不行；符号的写法首行是 `The notation "*" is already bound to …`，末行是 `Please use a different symbol`。【以下各句：作者 2026-12-05「可以」】

refinement 重新绑定它拿到的名字或符号（6.16 第 1 条；名字的这句在 header 的字段上也是 A 区的报错）：

```
The name "center" is already bound to "group.center" in concept "group"
Concept "comm_group" inherits this name and cannot define it again
Please use a different name
```

```
The notation "*" is already bound to "monoid.mult" in concept "monoid"
Concept "comm_monoid" inherits this notation and cannot bind it to another term
Please use a different symbol
```

新声明的类型是拿到的那个类型的特例时（变相的覆盖）：

```
The notation "*" is already bound to "monoid.mult" in concept "monoid"
Concept "comm_group" inherits this notation and cannot bind it to another term, not even at the type "nat ⇒ nat ⇒ nat"
Please use a different symbol
```

同一个类型上另一个不相干的 concept 已经绑了这个 key（6.16 第 2 条；在同一条 theory 线上时于后一条声明处报，合并之后才碰到的用到时报）：

```
The name "center" is already bound to "comm_group.center" in concept "comm_group"
Concept "nilpotent_group" has the same type "'a group" and cannot bind it to another term
Please use a different name
```

拥有类型的 concept 声明一个名字，而共用它类型的 concept 已有自己的同名声明（拒绝的是后写的那一条）：

```
The name "center" is already bound to "comm_group.center" in concept "comm_group"
Concept "comm_group" inherits from "group" and would then have two meanings for it
Please use a different name
```

实例上下文里把结构上已有意思的 key 绑到别的项（6.16 第 3 条）：

```
The name "inv" is already bound to "group.inv" in concept "group"
The instance context "group.sub" cannot bind it to another term
Please use a different name
```

**header 的一条假设把 concept fact 写在合取里面**（标记计划 4.6；flex mode 报警，strict mode 报错）
【作者 2026-12-05「可以」；句式照他的「concept fact 应该单独成一个 assumption 但在 assumption c 这里它出现在了 conjunction 中」】：

```
The concept fact "comm_monoid \<S>" should be an assumption of its own, but in assumption c⌂ it appears inside a conjunction
```

strict mode 下 `should` 换成 `must`。同一条假设里查出几个时：

```
The concept facts "comm_monoid \<S>" and "finite_group \<S>" should each be an assumption of their own, but in assumption c⌂ they appear inside a conjunction
```

**header 里说别的结构的假设，结构项的类型里有不是 X 的类型参数的类型变量**（6.9 的 H1.2）
【作者 2026-12-05「可以了」；句式是他给的。不分这个类型变量是用户写的还是推断留下的】。
第一行是 A 区已批的原句（`CONCEPT_OWN_TYPE_PLAN.md` 3.11 第 3 句）；第二行用 A 区的 `Undetermined_Types` 找出该标类型的项：

```
Extra type variable 'b in concept "X": every type variable must be a type parameter of the concept
The assumption "q"⌂ may need a type annotation on the term "SOME G. True"
```

几个类型变量时第一行照 A 区的复数句 `Extra type variables 'b, 'c in concept "X": …`；第二行几个项时 `… may need type annotations on the terms …`。

**concept 的短名同时是某个 concept 里的名字**（6.9"固定成变量的名字"；作者 2026-11-27 02:19 UTC 交 concept D 定稿）：

```
The assumption "ab"⌂ applies "abelian" to "\<S>", but "abelian" is both a concept and a name in concept "group". Please write "Lib.abelian \<S>" for the concept
```

**"fix it first" 在 concept 的 header 里的变体**（header 没有 `fixes`；同上交 concept D 定稿）：`If "inv" is meant as a variable, please bind it with "⋀inv." or use another name`

**`print_concept_notations` 没有可列的时**（6.8 的 P2）：
- 有来源、没有符号但有名字，不带 `!`【作者 2026-11-22「C13 批准」】：
  `No concept symbols in this context. You may want to use "print_concept_notations!" to print the names of components, definitions and instances`
- 带 `!` 而符号与名字都没有，或 context 没有任何来源【作者 2026-11-22「好」，编号 C14；后一种 2026-12-05「按你建议来」】：`No concept notations in this context`

**不是 concept 类型的变量上写 `(structure)`**（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2、3.5）【作者 2026-12-06「批准」】。块外、flex mode 下是 warning：

```
Obsolete usage: the variable "G" marked with "(structure)"⌂ should have a concept type, but its type is "('a, 'b) monoid_scheme"
```

块里，或 strict mode 下，是报错；两种情形同一句：

```
The variable "G" marked with "(structure)"⌂ must have a concept type, but its type is "('a, 'b) monoid_scheme"
```

`⌂` 在 `(structure)` 处。类型照 Isabelle 自己的打印印，短名不唯一时印成长名（`Group.monoid_scheme`）。

**`structure "K" :: "T"` 子句的类型不是 concept 类型**（标记计划 3.1、7.2；`concept_instance` 类型写法的 `if G: "T" (structure)` 同此）【作者 2026-12-06「批准」】。`⌂` 在 `K` 处。写了类型、不是 concept 类型：

```
The structure "H"⌂ must have a concept type, but its type is "'a set"
```

没写类型，或写的是 `_`（两者读出来一样）：

```
The structure "G"⌂ must be annotated with a concept type
```

**被标记的不是 concept fact**（标记计划 3.2、3.4；被标记的不是"concept 谓词作用到一个项"）。`⌂` 在标记处。

命题后面的 `(structure)` 与项里的 `⟦structure⟧` 用同一句【作者 2026-12-07 11:29:11 UTC「可以」；此前 2026-12-06 批的是两句，各给一种写法】：

```
The marked term "finite M"⌂ must be a concept fact
```

为什么合成一句：Pure 读命题后面的 `(structure)` 时，把命题当作整条后面写了 `⟦structure⟧` 来读（标记计划 7.2），两者到 −200 是同一个项（同一个常量，位置的记法也相同；2026-12-07 探针 `concept_D_prototype/probes/mark_kinds/` 实测），D 区分不出用户写的是哪一种。
没有加载 `Concept` 时报的是 Pure 自己那一句（标记计划 7.2"没有导入 `Concept` 的 theory 里"），它在读 `(structure)` 的那一刻报，不受影响。

写在注解里的（另一个常量，分得出）【作者 2026-12-06「批准」】：

```
The term "finite M" written in "⟦structure: …⟧"⌂ must be a concept fact
```

**`context … begin` 里标记的结构有没 fix 的变量**（标记计划 3.5 表下：Isabelle 把没 fix 的变量绑成每条假设各自的 `⋀`，标记说的变量在块里不存在）。`⌂` 在标记处。
结构就是一个变量【作者 2026-12-06 给的句子：「为何不“The structure "G"⌂ is an unfixed variable, which is not allowed”」】：

```
The structure "G"⌂ is an unfixed variable, which is not allowed
```

结构是复合项；几个变量时照列举规则【照他的句式拟的变体，作者 2026-12-06「批准」】：

```
The structure "quotient G N"⌂ contains an unfixed variable "G", which is not allowed
```

```
The structure "quotient G N"⌂ contains unfixed variables "G" and "N", which is not allowed
```

**管整条语句的标记写在不接受它的地方**（标记计划 3.5 表与表下：locale 一族、`obtains` 的变量、证明里 `consider` 的变量、等式后面的 `for`、证明里语句的 `for`、`interpretation … for`；被 binder 限住的标记与注解不触发它）
【作者 2026-12-06 08:23 UTC「可以，但要说“which is not allowed”」，并写出这两句】。
`⌂` 在标记处。引号里是用户写的关键字（`locale`、`experiment`、`class`、`interpretation`、`global_interpretation`、`sublocale`、`interpret`、`obtains`、`for`、`consider`）：
【`consider`：作者 2026-12-06 12:12 UTC「可以」，答的是"证明里 `consider` 的变量上写 concept 类型的 `(structure)` 报错，沿用这句，引号里填 `consider`"】

```
The structure "G"⌂ is marked in "locale", which is not allowed
```

concept 的 header 里没有这一句：每条假设、每个 `where` 的右边各是一条语句，写在里面的标记只管它自己（6.9 的 H1.2）【作者 2026-12-11「赞同删掉 "The structure "H"⌂ is marked in a concept header, which is not allowed" 这句已批文案」】。

3.3 的括号写在通道够不着的命令上（`axiomatization`、HOL 的 `specification`、`sublocale A ⊆ …`，AFP 里同类的命令；标记计划 3.3、7.3）用同一句，引号里是命令名，`⌂` 在括号处【作者 2026-12-06「可以」】：

```
The structure "G"⌂ is marked in "axiomatization", which is not allowed
```

**没写类型的变量上写 `(structure)`**（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2；块里块外、两个模式都报错）【作者 2026-12-06「批准」】：

```
The variable "G" marked with "(structure)"⌂ must be annotated with its type
```

**新写带 `\<index>` 的记号**（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.5）【作者 2026-12-06「批准」】。句式同上一组：块外、flex mode 下是 warning；块里，或 strict mode 下，是报错。`⌂` 在 mixfix 标注处，标注本身不再印。
mixfix 标注里有 `\<index>`（`definition`、`notation`、`record` 的字段、`fixes` 等；concept 的 header 里字段的 mixfix 写了 `\<index>` 时用报错的那一句）：

```
Obsolete usage: the mixfix annotation of "conj"⌂ should not contain "\<index>"
```

```
The mixfix annotation of "conj"⌂ must not contain "\<index>"
```

`syntax` 声明的类型里有 `index`：

```
Obsolete usage: the syntax declaration of "_finsum"⌂ should not have an argument of type "index"
```

```
The syntax declaration of "_finsum"⌂ must not have an argument of type "index"
```

theory 层的定义命令与 `axiomatization` 上，warning 印两次，文字与位置相同（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.5；报批时已告诉作者）。

**模板的两条 warning**（D15、D16）：在 6.12。

**块里写 `no_notation`**（6.15"块里的 `notation`"；只在 concept 的块与实例上下文里报，别处照原版【作者 2026-12-06 14:05:41 UTC 问「但能否只在 concept/concept instance context 下报错？之外的命令还是能正常用的？」，答"是"】）【作者 2026-12-06 14:06:01 UTC「这两句可以」】。
`⌂` 在这条命令上。句式照 A 区已批的 `global_interpretation cannot be used in concept "group"`。

```
no_notation cannot be used in concept "group"⌂
Please write no_notation outside the concept
```

```
no_notation cannot be used in the instance context "group.sub"⌂
Please write no_notation outside the instance context
```

**块里写带 print mode 的 `notation`**（6.15"块里的 `notation`"；只在 concept 的块与实例上下文里报，别处照原版）【句子：作者 2026-12-07 02:15 UTC 建议「“"notation (output)" is unsupported in concept.” 就够了」；去掉句号、`⌂`、引号里填用户写的命令与 mode、实例上下文的变体：作者 2026-12-07 02:21 UTC「可以」】。
`⌂` 在这条命令上；引号里是用户写的命令名与 print mode（写 `notation (latex) …` 时是 `"notation (latex)"`）；只有一行，没有提示行。

```
"notation (output)"⌂ is unsupported in concept
```

```
"notation (output)"⌂ is unsupported in instance contexts
```

**块里的别名**（6.1"名字类 trigger"后果第 3 条）是报错，在别名声明之前报，`⌂` 在别名的名字上【作者 2026-12-07 09:43:28 UTC「可以 批准」】。
concept 的块里、对 concept 机制在此处接管的短名写别名（末行引别名的目标的全名）：

```
The alias "inv"⌂ is not allowed in concept, because the concept mechanism takes over the parsing of this short name
Please write "Hilbert_Choice.inv" instead
```

实例上下文里：

```
The alias "one"⌂ is not allowed in instance contexts, because the concept mechanism takes over the parsing of this short name
Please write "Groups.one_class.one" instead
```

兜底，concept 机制不接管这个短名，但别名将登记的全名已经是一个现有常量的名字（实例上下文里 `in concept` 换成 `in instance contexts`）：

```
The alias "f_rel"⌂ is not allowed in concept, because "group.f_rel" is already a constant
Please use a different name
```

类型一侧只换名词（第 3 句的 `constant` 换成 `type`），由会话"Pure 加局部类型缩写"写在它的计划里。

**看不见的别名**（6.1"名字类 trigger"后果第 3 条：在只有标记、concept 机制接管这个短名的 context 里，写指向它此处本来就读成的那个常量的别名）是 warning，打在 `alias` 这条命令上，`⌂` 在别名的名字上
【作者 2026-12-07 05:25 UTC「这个理由不是很对，应该说短名 inv 被 type-based 多态/多解析/overloading 机制之类的作用中」，05:27「一定要人能听懂」，05:28 自己写出一版，05:30:20 改定理由那半句，05:30:28「好」；末行 `Please … instead` 与去掉句号、缩写是 concept D 照规矩改的，随整句报批】：

```
The alias "inv"⌂ has no effect, because the concept mechanism takes over the parsing of the short name "inv", and the short name is overloaded with multiple terms
Please write "Hilbert_Choice.inv" instead
```

**块里 `notation` 的项里有块的结构之外的变量**（6.15"块里的 `notation`"；块的结构是 concept 块里的 `\<S>`，实例上下文里另有实例的 `for` 变量）【作者 2026-12-07 02:56:26 UTC 自己写出复数一句并「好了批准」；此前 02:55:41「此时出现 x 等是直接非法的……而不是 unsupported」、02:56:07「unexpected variables 这一类」】。
`⌂` 在这个项上。concept 的块与实例上下文用同一句（只在这两处报）。单复数按变量的个数分：

```
Unexpected free variable "x" in the notation of "f x"⌂
```

```
Unexpected free variables "x" and "y" in the notation of "f x y"⌂
```

### 10.2 要重批的与待拟的

【待定】，逐句报作者批之前不用：
- 带下标按类型读、`r` 的类型没定，而没有哪个拥有者在 `k` 上有意思时（6.6 的 R2.3）：原型现在报"not implemented yet"，要拟一句（D 区之前那一遍取消后这种情形更容易碰到；`PASS_BEFORE_D.md` 第 2 节）。
- （标记的各句、`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 第 8 节的各句作者 2026-12-06 都已批，在 10.1 与 6.12。）
- （引擎最后核对不过时是它自己的报错 E7（coercion 计划 11.6），D 区没有文案【作者 2026-12-10「可以」】，见 6.7 的 E1 (b) 第 8 条。）
- （块里 `notation` 的三句、D15 与 D16 的新句式、B7 的首行与名字的末行、名字的"类型自带的那一条"的行末，作者 2026-12-07 都已批，在 10.1 与 6.12。）

改写之前旧文件 10.1 里其余的已批文案都不再用。

---

## 11. 待定问题（本文件只收 D 区的）

### 11.2 等作者的

标记一侧等作者的在标记计划第 9 节。本文件的：
1. （已定，见 6.4"打印"的第 3 步末例：ring 的加法在没有标记时印成 `a +⇘R⇙ b`。作者 2026-12-03。）
2. （已定，见 6.9 的 H1.2：header 里第 4 类假设的结构项用基础的表加写在它前面的第 4 类假设来读。作者 2026-12-03。）
3. （已定：10.2 当时待批的文案作者 2026-12-06 都批了；之后新添的待拟的在 10.2。6.1"Pure 侧的改动"第 2 条的改动量作者 2026-12-06 也批了。）
4. （已定：indexed syntax 的 Pure 改动范围、文案、strict mode 下块外报错，作者 2026-12-06 都已批；6.15、10.1、`CONCEPT_D_INDEXED_SYNTAX_PLAN.md`。）
5. （已定：占位由 deferred node 接口来定，不开 coercion 时在 stage 0、开着时在新引擎里，作者 2026-12-10；过渡期交 D 区自决。见 6.7 的 E1 (c)。）
   concept 的 base 加上 coercion、开写 node kind 时合并：作者 2026-12-10「可以」，见 6.5。
   不再"悄悄重选"：作者 2026-12-10「可以」，见 E1 (b) 第 8 条。R6.1：作者交 D 区自决，见 6.6 的 R6。
   依赖会话 coercion 的各件与它们的状态见 E1 (c)：`decided`、stage 0 的报错文本、过渡期已做；丢掉或重复参数、所选的项最外层 λ 上写的类型与占位的类型合一，都已定、未实现；细化留着；外层绑定变量改作占位的参数，在 census 之后；复合结构项的类型相等由 D 区先测。
   过渡期照会话 coercion 的决定（E1 (c) 的"过渡期"一条），D 区没有自己的文案。
6. **点号写法**启用时要定的：`G.x` 是否与 `x⇘G⇙` 读得完全一样（6.10 的 (8)）；两个 uncheck 的先后（6.8 的 P1.5）；点号写法的结构在 stage −200 认不出时的做法（方案留档在 `concept_D_dot_form_structure_team_report_2026-11-22.md`）；名字将来改不改印成点号写法（与 dot_syntax 那边一起定）。
   dot_syntax 只按对象的类型挑字段；要 `G.x` 与 `x⇘G⇙` 读得一样，一个名字有两个项的地方，点号写法要由 D 区的函数来答（6.10 的 (8) 的钩子），否则两种写法在那里不同（`R2_4.md` 第 2 节）。
7. **D 区折回 notation 的性能门槛**，等原型测出数据【作者 2026-11-16 07:06 UTC「我建议在这个阶段。我们可以尝试实现一些 concept 的原型，实现后一边做测试一边做代码评审，看看是否有计划阶段看不到的问题暴露出来」】。
8. 以后要作者下令的：D 区原型开工；改别的 feature 的代码。
9. **在标记生效处打印符号列表要的 Pure 通知**（做符号列表时定，形状那时报作者）。
   - 印长名改在打印时现算之后（6.4"打印"第 4 步），作者批过的 `add_marks` 末尾与 `read_bracket` 末尾的两个钩子只剩这一个用途，暂不进 Pure【作者 2026-12-08 01:12:42 UTC「可以」】。
   - 这个用途仍要 Pure 在标记生效处通知 D 区：在读标记的检查里印不行（文本有几棵语法树时每棵都检查一次，`syntax_phases.ML:526-532`）；
     PIDE 的 print function 只看得到命令之后的状态，那时括号已经撤掉。
   - concept D 的打算：一个 `Hooks` 实例在 `add_marks` 与 `read_bracket` 两处调，只通知、不让包改 context（三个 agent 的一致意见，`concept_D_long_names_team_2026-12-08/REPORT_{A,B,C}.md`，不提交）。
   - 那时还要定的：自己的文本里有管整条语句的标记、却没有括号的命令（如没有括号的 `definition`），它的标记不进槽，没有"每条命令一次"的落点。
10. （已定，见 6.4"打印"第 4 步：印限定名的条件是"concept 机制接管这个短名"，从读入的 `candidates` 与先后读出，第 6 级的例外在内；两条别名文案的条件是同一个判断。Fable agent 定，作者交给它决定，2026-12-08。）
11. **实例的表与 concept 的表在同一个结构上怎样合**：规则已定（Fable agent，作者交给它决定，2026-12-08，`concept_D_print_exception_decision_2026-12-08/DECISION.md` 第 7 节）；"一个函数"已写；来源的结构的统一表示原型里按前导拷贝做了，要照 6.6 的 R6.1、R6.2 改：标记与块的结构写进候选，写了下标的结构作占位的参数。
   - 规则：在一个对得上某个实例项的结构上，那个实例的表的条目添到这个结构原有的条目上（来自它的标记指名的 concept，那些 concept 没有这个 key 时来自它的类型）；不排在前面，也不漏掉；同一个 key 两个不同的项，用到时报歧义（作者 2026-11-29、12-05 对 concept 之间同样情形的裁定）。
   - 一个函数（`structure_entries`）给出"key `k` 在结构 `K` 上、按这些 concept（按类型读时是 `K` 的类型上的那些）有哪些条目"：那几个 concept 的（R1），添上实例的表的。读入的来源、`k⇘C K⇙`、按类型读与打印都调它，不各自拼。
     实例的条目的候选记着它出自哪个实例，所以与别的表的候选之间没有先后（6.7 E2）。
     `check_instance_binding` 只调它按类型的 concept 那一半：6.16 第 3 条查的是"结构的类型上已有意思"，挂在同一个常量上的几张实例的表不要求一致（6.3.5，作者 2026-12-06「可以」），所以实例的表之间不互查。
     实例上下文之外，两张实例的表给同一个 key 不同的项，用到处报歧义；实例上下文里按 6.3.5 的查找链取。
   - 还没做：6.3.5 的查找链。现在 `structure_entries` 收下所有对得上的实例的表，实例上下文里几张表各给一个项时也报歧义；查找链要放进这个函数（照已批的规则做，不需要新的决定）。
   - "实例的表只添 key"只在实例声明时查（已有）。concept 声明 key 时不查它类型上的实例的表【作者 2026-12-08「可以」；他先问「常量名还要受制于 the concept 的实例吗？我觉得是否有点过分？实例不是本身已经 fully quantified？」】：
     concept 是上游、实例是下游，concept 的作者看不到、也管不着以后的实例；别的 theory 里的实例合并进来时本来也查不到。撞了就是上面的规则：在那个实例上用到时报歧义，写长名。不需要新文案。
   - 类型要推断的来源上也查实例的表：实例的表按写出来的结构项的形状查，R6.1 的单独推断只用来挑拥有者的表（6.3.5，6.6 的 R6.1）；只经视图才有类型的结构也查得到。
     还没做：原型的 `instance_entries` 仍按带类型的项匹配（`concept_notation.ML:959`）。
12. （已定并已做，见 6.4"数据与打印处的来源"：打印对存下的括号调读入读标记的那一遍。存下的括号是 parse 过、没有 check 的项，所以先照 check 做 `prepare_sorts` 与 `prepare_positions` 两步，再交给 `read_marks`。）


### 11.3 名字待定

2026-11-14/15 那批 notation 的实现名（trigger head `Pure.concept_notation`，占位 `_concept_placeholder`、`_concept_prop`，非终结符 `concept_index` 等）登记在 `CONCEPT_PLAN_INDEX.md` 的 11.3。
- "顶替"的英文写法是 **displace**【自决，小组 `wf_10bfad0f-fd5` 的 T 包】：一个模板顶替原常量的 notation（`+` 之于 `Groups.plus`）。rebind 留给"改绑"。
- 名字的带下标写法的 syntax constant `_concept_name_index` 与 bundle `concept_name_subscript_syntax`。英文里 `carrier⇘K⇙` 叫 the explicit form of a name。
- `k⇩∅`：下标槽的产生式 `_concept_original`，触发形状的体的记号常量 `concept_original`；名字的 `inv⇩∅` 用 Pure 现有的 `_context_const`，没有新名字。英文里 `⇩∅` 叫 the ∅ index（公共文件术语表）。
- 打印：stage 2 的 uncheck 名 `"concept_notation"`；`Pure.concept_notation :: ('a ⇒ 'b) ⇒ 'a`；条目的 build position。
- Pure 侧（6.1"Pure 侧的改动"）：term check 查位置的函数提议叫 `Syntax_Phases.check_positions`；Free 分支的钩子与"语法常量的头带不带定界符的位置"的钩子，两个 `Hooks` 实例的结构名待定；temporary placeholder check 换占位的输出函数（6.7 的 E1 (a)）名字待定，随那个 check 删去。
- 不再有的名字：context 数据 `Contextual_Notation_Table` 与它的两个入口、钩子 `Augment_Statement` 与 `Proof_Context.augment_statement`（来源改由标记给出，存在标记计划 7.1 的槽里）。
- 仍没有名字的："只问类型对不对得上"的检查函数（6.7 的 E1 (d)）、关掉 D 区折回的那个内部 configuration 开关、印符号列表的 ML 函数、建表函数、读 header 的入口、传进 `Concept_Type.declare` 的函数、temporary placeholder check 的登记名、声明处的检查函数（6.16）、认"合取支里的 concept fact"的函数。实现时起，起了登记到公共文件 11.3。

### 11.4 原型还没做的

原型在 dev session `Concept_D_Dev`，还没进 session `Concept`（提交等作者下令）。设计已定、原型还没做的（复审 `concept_D_design_review_2026-12-11/rereview/RULING.md` plan-D18 要的一张清单）：
- 模板改存产生式（6.12 的 (7)），与 coercion 并入 concept 的私有树一起做；deferred node 的 node kind（6.7 的 E1 (b)、(c)），temporary placeholder check 仍在（E1 (a)）。
- 标记到类型层 `provider` 的转换与三处钩子（会话"类型短名"在等，见备忘）。
- block 的结构共用一个函数（评审 reuse-5）：要改类型层的 `concept_type_notation.ML`，与那边一起做；那时 `table` 的缓存戳也改成"`Own_Entries` 与类型层的数据"两份（6.3.1）。
- 打印：P1.1 (一) 与"`C` 在 `K` 的类型之上"两种情形，原型用较窄的 `concept_known`、`with_C` 代替（印出来的仍读得回去；`carrier⇘?G⇙` 那类读不出，复审 plan-D5）；binder 模板的占位在报错里照原样印触发形状。
- 实例的表：条目还没有身份（复审 plan-D10、D-4），实例行缺槽位与实例化的检查（plan-D11），实例块里按类型读的条目（plan-D12），带结构的名字少 6.4 第 750 行的两个守卫（plan-D13），候选行只按项去重（plan-D14）。
- 实例的表里同一个 key 再绑（同一个实例上下文写两次）：条目有了身份之后照 concept 的取代办（plan-D10）；原型现在两条都留，用到时报 A2。
- 实例上下文里几张实例的表之间的查找链，与类型要推断的来源上按结构项的形状查实例的表（11.2 第 11 条的两处"还没做"）。
- 表的来源：6.3.2 的第 2、4、5 类（`compute_table` 只有自己的条目、major parent 与视图）；没有这几类，6.3.3 第 2 条"几个 concept 带来一个 key"的报错也还没有。
- 候选：默认结构与被顶替的 indexed 常量作候选（6.4 第一步），与它们的打印行；合成名（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md`）。
- P3 的 `show_concepts`、C13、C14；B11 的第二行；R6.4 的候选行读不回时改用 `Roundtrip_Syntax` 印（10.1 那条注）；经 `add_term_check_reports` 的报告。
- 6.10 那条"同一个 concept 在同一个 theory 里把同一个名字再声明一次，拒绝"（复审 plan-D17，用 `Superseding.declared_in`）。
- 测试还缺：`PASS_BEFORE_D.md` 第 5 节的 1、2、4、6、7、8；`R2_4.md` 第 5 节的 2、4、5、6（第 8 条按作者 12-11 的决定改成报歧义，`Explicit_Merge_Test` 的 `foo` 已钉）；最后检查里拷贝类型未定那种（R6.4）在 base sort 上的一例（复审 `RULING2.md` R3-7）。
- 点号写法（11.2 第 6 条）；符号列表的打印（11.2 第 9 条）。

