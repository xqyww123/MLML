# D 区：导入了 `Concept` 的 theory 里保留 Isabelle 的 indexed syntax（方案）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_D_NOTATION.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

状态：方案。评审 `wf_ebb51db9-5da`（`concept_D_indexed_syntax_review_2026-12-05/JUDGMENT.md`）之后照它的 A1 至 A14 改过；复审（同目录 `REREVIEW.md`）判"改完列出的几处即可接受"，那几处（F1 至 F8）已改；D 区文件、标记计划、公共文件里随之要改的句子都已改。它取代 `CONCEPT_D_NOTATION_PLAN.md`（下称 D 区文件）6.15 与 6.1 里"禁用 Isabelle 原有的 `\<index>` 语法与 `(structure)`"那一条（6.15 已改写成只留钩子）。
标记计划指 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`。Isabelle 的路径相对 `contrib/Isabelle2026/src/`。
依据：小组 `wf_a2792349-24a` 的裁定 `concept_D_index_fallback_team_2026-12-05/RULING.md`（三个成员各自得出同一个方案；裁判对着源码核过；没有运行过）；concept D 核过 `syntax_trans.ML:220-249, 505-508`、`local_syntax.ML:85-118`、`sign.ML:548-554`、`proof_context.ML:1348-1349`、`HOL/Algebra/Group.thy:20-30, 1295`、`Coset.thy:22-23`。

## 1. 本质

导入了 `Concept` 的 theory 里，已有库（HOL-Algebra 与基于它的 AFP 条目）带 `\<index>` 的记号与 Isabelle 的结构列表照原版保留；`(structure)` 按写出来的类型分给 concept 或 Isabelle；只有与 concept 模板同一个符号的记号让位，而且让位之后它仍是候选，排在 concept 的来源之后。
【作者 2026-12-05「我主要是想对已有库的兼容性」；对小组方案「可以」，这推翻了他 2026-11-27 的「赞同 (a)」与 2026-12-05 的「赞同维持整个 theory 禁用」】
兼容的对象是用 concept 新写的 theory：它们导入已有库、用已有库的记号；它们自己新写的 Isabelle 写法要写清楚，且给 warning。
【作者 2026-12-05「毕竟我们提供的兼容性是对使用了 Concept 机制的新写的 theories」】
标记计划第 1 节说不带下标的符号与名字"只由用户写出来的标记决定"。本方案多一级默认结构（3.4）：它是 Isabelle 的结构，不是标记，是这句的例外【作者 2026-12-05 对小组方案「可以」】；其中打开库里的 locale 得来的，连用户写的字都不是【作者 2026-12-05「可以，算」】。

## 2. 用词

- **indexed notation**：带 `\<index>` 槽的 mixfix，如 HOL-Algebra 的 `mult (infixl ‹⊗\<index>› 70)`（`Group.thy:21`）；Isabelle 叫这套机制 indexed syntax。它生成的产生式叫 **indexed production**，目标是 `\<^indexed>\<^const>c`（`syntax_ext.ML:382-384`）。
- **Isabelle 的结构列表**：`Syntax_Trans.Idents` 的 `structs`（`syntax_trans.ML:220-224`）。Isabelle 的 `(structure)` 把变量依次加到末尾（`local_syntax.ML:113-116`）。
- **默认结构**：结构列表的头（`Syntax_Trans.default_struct`，`syntax_trans.ML:229`）；省略下标的 indexed notation 由 parse translation `struct_tr` 在 parse 时填上它，没有时报 "Illegal reference to implicit structure"（`:245-249, 508`）。
- **撞**：一条 indexed production 与一个生效的 concept 模板，在不看下标槽时模板 key 相同（D 区文件 6.12 的 (3)）。
- **顶替（displace）**：D 区文件 6.1 的词：产生式撤出文法，常量留作候选。
  被顶替的 indexed 常量不是原常量（不是类型自带的那一条）：不写下标时它作用到默认结构上作候选，写了 `k⇘X⇙` 时作用到 `X` 上（3.4）。

## 3. 设计

### 3.1 照原版保留的

- 不撞的 indexed production 连同它的 parse rule、print rule 留在文法里，在每个 theory 里都如此。HOL-Algebra 里如 `#>`、`<#`、`rcosets`、`divides`、`[^]`、`⨂i∈A. f i`（`_finprod`）、`inv`。
- Isabelle 的结构列表照原版填：用户写的 Isabelle `(structure)`（3.2），与打开、扩展库里的 locale 时的重放（经 `cert_var`：`proof_context.ML:1348`，`element.ML:455`）。
  `interpret` 不重放参数：它只激活 notes（`locale.ML:556-564`），带 `(structure)` 的参数只由 `Locale.init` 的 `activate_all` 重放（`:574-586`）。
- 可以有几个结构，第一个是默认结构，与 Isabelle 一样；不限成一个。
  【作者 2026-12-05 对小组方案「可以」；方案里写明了这一处与他举的例子"唯一一个 fixes X (structure)"不同】
  理由：HOL-Algebra 自己的 `group_hom` 声明了两个（`Group.thy:1295`），每次 `lemma (in group_hom)` 都重放；只有头一个能省略下标，限成一个换不来什么。
- 打印：留着的 indexed notation 照原版印、照原版读回。
- 不再需要 D 区文件改写之前的 6.15 的：`Syntax.syntax` 记录里的开关字段与 `update_syntax`、`merge_syntax` 里的过滤，`disable_indexed_syntax`、`indexed_syntax_disabled`、`has_index_argument` 的导出，`local_syntax.ML:109` 的判断，`syntax.ML` 里共用的撤产生式的私有函数。

### 3.2 `(structure)` 归谁

- 变量上的 `(structure)`，写在哪里都照同一条规则分：语句头的 `fixes`、证明里的 `fix`、`obtain`、`define` 的变量与证明里语句的 `for`、`locale` 一族的 `fixes` 与 `for`、`obtains` 的变量、每条等式后面的 `for`、`interpretation … for`、`concept_instance` 的 `for`。以 `fixes X :: T (structure)` 为例：
  - `T` 的头（展开用户自己的 `type_synonym` 之后，标记计划 3.1）是 concept 类型：concept 的标记，照标记计划 3.2、7.2。
  - `T` 写了、不是 concept 类型：Isabelle 的结构，进结构列表；块外打 "obsolete usage" warning（strict mode 下报错），块里报错（3.5）。
  - 没写类型：报错【作者 2026-12-05「建议维持报错。毕竟我们提供的兼容性是对使用了 Concept 机制的新写的 theories」，维持 2026-11-27「fixes G :: type (structure) 必须带有 type」】。
    例：用户新写的 `locale my_ring = ring R for R (structure)` 报错，要写 `for R :: "('a, 'b) ring_scheme" (structure)`。库里已有的 locale 重放时参数带着类型，不经这条。
- 只属于 concept 的写法照旧要 concept 类型，否则报错（标记计划 3.1）：`structure "K" :: "T"` 子句；命题后面的 `(structure)`（`assumes "C K" (structure)`、`assume`、`have` 等）；`concept_instance` 的 `if` 子句后面的 `(structure)`（`if G: "T" (structure)`、`if g: "C K" (structure)`；前者还要从类型名得出条件的谓词，非 concept 类型没有）。
- `concept_instance … for H :: T (structure)`，`T` 不是 concept 类型：块外是 Isabelle 的结构，带 warning（strict mode 下报错）；`concept_instance (in C)` 在块里，报错。
  类型层再读 `where` 子句的值，是在由命令的 context 延伸出的 context 上做（标记计划 7.1，"类型层再读 `where` 子句的值、读 `rewrites`、开证明"那一句），所以看得见这个结构。
- 在哪里分：分的那一步必须在读命题之前，因为省略的下标在 parse 时就由 `struct_tr` 填上默认结构（`syntax_trans.ML:245-249, 508`），等不到 stage −200。
  所以语句头、证明里的 `fix`、`obtain`、`define`、`concept_instance` 的 `for` 由标记计划 7.2 那个"读语句时先把 `(structure)` 从变量上取走"的函数来分：只在写了类型、且 `T` 是 concept 类型时取走；否则（没写类型也在内）留在变量上。
- 留在变量上的 `(structure)` 都经 `Proof_Context.read_var` 到 3.5 的 `New_Mixfix` 检查，由它一处分：没写类型的（类型是 `dummyT`：`proof_context.ML:1167-1169`，`mixfix.ML:130-131`）报错；其余照 3.5，过了检查的经 `Local_Syntax` 成为 Isabelle 的结构。
  `locale` 一族、`obtains`、每条等式后面的 `for`、证明里语句的 `for`、`interpretation … for` 不经 7.2 的那个函数（标记计划 3.5 表的 `locale` 一行与 `obtains` 一行），也都到这里：`locale` 一族的元素在 `expression.ML:415-420`，`locale`、`interpretation` 的 `for` 在 `expression.ML:424`，`obtains` 在 `obtain.ML:131`，每条等式后面的 `for` 在 `specification.ML:141, 160`。
- 那个函数在 Pure 里，只有 session `Concept` 知道哪些是 concept 类型，所以 Pure 多一个通用的 `Hooks` 实例，问"这个写出来的类型是不是 concept 类型"，只在写了类型时问；答案由类型层给。
  没有登记这个钩子的 theory（没导入 `Concept`）里什么都不取走，也没有 `New_Mixfix` 的检查，一切照原版。

### 3.3 撞了的 indexed production：顶替，常量留作候选

- 在哪里找到，都在 D 区文件 6.12 已有的两步里：
  - 登记 concept 模板时（6.12 的 (4) 第 2 步）：目标是逻辑常量的 indexed production（`\<^indexed>\<^const>c`）顶替，不拒绝；
  - 每个 theory 开头（6.12 的 (1)）：撤产生式的条件多一条"目标是逻辑常量的 indexed production，它的模板 key 有登记的模板"；撤的同时照下面登记表那一条记下。没有登记表数据的 parent 在每个 key 上都算不同（6.12 (1) 的提前返回挡不住 `theory U imports ConceptLib "HOL-Algebra.Group"`）。
- 撤什么：这个 key 的 indexed production 与它的 section `(⊗\<index>)`（infix 生成的两条，`mixfix.ML:232-240`），不论目标是哪个常量；同一个常量在别的 key 下的 indexed production 留着。
  【concept D 2026-12-08 自决（作者「我交给你自决了」），Opus agent 核过，`concept_D_indexed_two_keys_check_2026-12-08/REPORT.md`，不提交】
  理由：一个 key 的登记只该动它自己撞上的产生式（撞的定义见 D 区文件 6.12 的 (3)）。按目标撤时，登记 `⊗` 把同一个常量的 `⊙` 也撤掉：`⊙` 没有模板时，库的 `⊙` 记号悄悄没了，与 3.1 第一条相反；`⊙` 有模板时，常量记在哪个 key 下、哪个 key 取库的优先级，看登记的先后。
- rule 随产生式走，不改 Pure：indexed production 带来一对 parse rule 与 print rule（`syntax_ext.ML:381-394, 465-468`），按常量存，完全相同的只存一份（`syntax.ML:499`），所以同一个常量的几条同形的产生式共用它们。
  - 一条 rule 只在文法里剩下的产生式都不带来它时才撤：rule 由常量与"下标在第几个参数"定（`syntax_ext.ML:384-391`），剩下的产生式里有同一个常量、下标在同一处的，这条 rule 就留着。
  - 撤用 `Sign.translations_global false (map Syntax.Parse_Print_Rule …)`（`syntax.ML:730-736`；`sign.ML:550-554`，stock 的 `no_translations` 那条路），rule 取自 `Syntax.parse_rules syn target`、去掉留着的产生式还要的。
  - 只看"这个常量还有没有产生式"不够：`⊛\<index>` 撤了、同一个常量的 mixfix `‹⦃_ ⋆\<index> _⦄›` 还在时，section 的那条一个参数的 rule 没有产生式要了，留着就把 `c H` 印成内部名字（打印器只按参数个数挑格式，`printer.ML:268-286`）。
  - 不撤 print rule 的话，`mult G x y` 会印成 `\<^indexed>\<^const>Group.monoid.mult x ⇘G⇙ y`。
  - 由此的不变式：撤完之后，一个常量的产生式与 rule 正是 Isabelle 只由它留着的记号会造出的那些。
  - stock 本来就有的一处：用户自己 `no_notation` 掉其中一个记号时，stock 按值撤 rule（`syntax.ML:638-664`），连带弄坏共用这些 rule 的另一个。D 区不另处理。
- 每个 theory 开头撤 indexed production 时，比它与这个 key 生效的模板的优先级与结合方向；不同时在 `theory` 那一行打 D16（D 区文件 6.12 的 (2)）的一个变体：写出库的 theory 与 concept 模板的 theory，不带 "because … comes through an earlier import" 那半句（那半句在这里两种 import 次序下都不对）。文案见第 8 节。
  这挡的是悄悄读错：HOL-Algebra 的 `⊗` 是 `infixl 70`（`Group.thy:21`），concept 模板若是 `infixr`，`U` 里 `lemma (in Group.monoid) "a ⊗ b ⊗ c = a ⊗ (b ⊗ c)"` 就读成一条平凡的等式。
- 每个 theory 开头只顶替 indexed production、不顶替撞了的普通 notation，理由：合并时库的模板成不了生效的模板（6.12 的 (2)"算作先登记的"只是登记时的规则），顶替就要按 concept 模板的优先级重读库的文本，只在 `theory` 那一行有信号；
  对 indexed notation 本方案接受这个代价，因为作者要的是与这些库兼容；对普通 notation，留 Isabelle 自己的歧义报告，它在用到的地方报出来。是否把两者合成一条规则，等 6.12 的 (1) 已定的原型测量之后再提。
- 登记表为每个被顶替的 indexed 常量记下它的 key，合并时取并集（6.12 的 (6)）；结构的类型不记，用时从常量声明的类型取。
  记在撤掉它那条产生式的 key 下，当场记；一个常量在几个 key 下都有被顶替的记号时，记在每一个下，与登记的先后无关。
- 登记时，被顶替的 indexed production 照 6.12 的 (2) 算作先登记的模板，与被顶替的 stock notation 一样。合并时没有登记表数据的 parent 不带模板，生效的总是登记表里的。
- 手写的 `syntax` 里有 `index` 参数的（`_finprod`、`_finsum`）不另立规则：它们的目标是 syntax constant，登记模板撞上时照 6.12 的 (4) 第 3 步用已批的那句拒绝，合并时撞上的照 6.12 的 (1) 不处理的那些一样留给 Isabelle 的歧义。已知没有这样撞的：它们的 key 里有约束变量槽后跟 `∈`（`FiniteProduct.thy:306-308`）。
- 词形的模板（HOL-Algebra 的 `inv`，`Group.thy:27-30`）与 concept 的名字类 key 不是同一种 key，不算撞，不顶替；它仍是关键字，挡住 concept 的名字 `inv`，这是 D 区文件已接受的限制；Isabelle 自己的开关是 `unbundle no m_inv_syntax`。
  不把它顶替成名字类 key 的理由：名字 `inv` 的类型自带的那一条是 Isabelle 在此处对 `inv` 的读法，即 HOL 的 `Hilbert_Choice.inv`（D 区文件 6.1 后果第 3 条；HOL-Algebra 的 `inv` 是 `m_inv` 的记号，不是叫 `inv` 的常量），HOL-Algebra 的 `inv x = y` 在类型没定时就成了"类型未定"的报错，而原版读得出。

### 3.4 被顶替的 indexed 常量怎样作候选

- **先后**：concept 的来源（D 区文件 6.3.7 第 1 至 5 级）在前；然后是 Isabelle 的默认结构，它的条目是那些被顶替的 indexed 常量作用到它上；最后是类型自带的那一条（第 6 级，`plus`、`times` 这种不带结构的常量）。
  【作者 2026-12-05「我认为 concept 机制的优先级最高，在 concept 无候选时才 fallback 到系统原本的」；"无候选"指没有类型对得上的候选】
  照现行规则先由类型挑：key 重合时留靠前的，类型已定、几条来源都对得上时取最靠前的那条来源；类型定不下来时报错，不按先后兜底（标记计划 4.1，D 区文件 6.6 的 R4，作者 2026-11-09）。
- **默认结构从哪里来**：用户写的 `fixes X :: T (structure)`（`T` 不是 concept 类型，块外，flex mode）；或打开了库里的 locale（`lemma (in Group.monoid)`、`context Group.monoid begin`），Isabelle 重放它的 `(structure)`【作者 2026-12-05「可以，算」】。
  在下面的 `U` 里要写限定名 `Group.monoid`：同一个短名既是 concept 又是 locale 时，`(in monoid)`、`context monoid begin` 打开的是 concept（A 区 `CONCEPT_A_DECLARATION_PLAN.md` 第 393 行）。
  没有默认结构时这一级没有条目。块里没有默认结构（3.5）。
- **带下标的写法**：`k⇘X⇙`，`X` 的类型不是 concept 类型时，按类型读多一支：候选是登记表里 key 为 `k`、结构类型对得上的被顶替的 indexed 常量作用到 `X` 上（D 区文件 6.3.9、6.6 的 R2.2、R2.3）。不需要任何 `(structure)`。
- 例：`theory U imports Concept_Alg "HOL-Algebra.Group"`，两边都有 `𝟭`（`Concept_Alg` 的 monoid 的 `one`；HOL-Algebra 的 `one`，`Group.thy:22`）：
  - `lemma (in Group.monoid) "x ⊗ 𝟭 ⊗ y = x ⊗ y"`（HOL-Algebra 的 locale）：没有 concept 的来源，`𝟭` 读成 `one G`；`⊗` 不撞，照原版。
  - `Concept_Alg` 的 monoid 块里的 `𝟭`：读成 `one \<S>`。
  - 一条语句里有 concept 的标记 `M :: "'a Concept_Alg.monoid"`，又有 Isabelle 的结构 `G`，`𝟭` 的类型两边都对得上：concept 的胜，读成 `one M`。
  - 同上，但上下文把 `𝟭` 的类型定成只有 HOL-Algebra 那边对得上：读成 `one G`。
  - 任何地方 `𝟭⇘H⇙`，`H :: "('a, 'b) monoid_scheme"`：读成 `one H`。
- **打印**：被顶替的 indexed 常量有 printing table 的行（D 区文件 6.8 的 P1.1），由 6.4"打印"的四步印成 `x ⊗ y`、`x ⊗⇘H⇙ y` 或名字；印之前都读回去验（G1）。`show_concepts` 对这些行照 P3 的现行规则。
- **代价**（不是代码的）：
  - 打印时，凡含这些常量的项都过一遍 D 区的折回，开销由 E3 量（D 区文件 6.6 末、11.2 第 7 条）。
  - 这类 key 的按类型读的占位，结构那一位不能再带 sort `concept`（D 区文件 6.6 的 R2.3），所以下标里自己有歧义的写法（`𝟭⇘quotient N⇙`）在导入了这类库的 theory 里可能报"类型未定"。
  - theory 合并时，库的模板与 concept 模板的优先级不同，库的文本按 concept 模板的优先级重读，只有 3.3 那条 D16 的变体在 `theory` 那一行提醒。

### 3.5 warning 与报错

- 用户写下的 Isabelle 写法都由 D 区文件 6.15 已有的钩子 `Syntax.New_Mixfix` 查（读文本时的 `Proof_Context.prep_var`，以及另外四处，D 区文件 6.15 列着）：
  - concept 类型上的 `(structure)` 写在标记计划 3.5 不支持的位置：报错（不变）。
    locale 一族由 Pure 在读法的 context 上设的旗子认出（`Proof_Context.marks_refused`，标记计划 7.2）；引号里的命令名从 thread 的标签取【concept D 判断，告诉作者】。
  - 没写类型的 `(structure)`（`dummyT`）：报错，块里块外都是（3.2）。
  - 非 concept 类型上的 `(structure)`，新写的带 `\<index>` 的 mixfix，类型里有 `index` 的 `syntax`：块外 "obsolete usage" warning；块里报错。
    【作者 2026-12-05 10:40 UTC「当然，在 concept block 内部是禁止用 `\<index>` 的」「然后在外部也要报警“obsolete usage” 之类的」】
  - strict mode 下（包的选项 `concept_strict_mode`，TAT 与 AoA 在这个模式下工作），块外这三样也报错，不只是 warning。
    【作者 2026-12-06「赞同strict mode 下，块外新写这三样是报错」】
    与已有的两处一致：flex mode 报警的，strict mode 报错（`[concept_extraction]` 的检查；header 里写在合取里面的 concept fact，标记计划 4.6）。
    strict mode 下仍能用已有库：打开库里的 locale（`lemma (in Group.group) "x ⊗ 𝟭 = x"`），或写出结构（`x ⊗⇘G⇙ 𝟭⇘G⇙ = x`，不需要 `(structure)`）。新声明带 `\<index>` 的记号没有替代，改用 concept。
- 这条 warning 不看 context 是否可见：语句头与 `locale` 的 `fixes` 只在设成不可见的 context 里经过 `read_var`（`expression.ML:414-420`），照 Isabelle 平常的样子只在可见时打，最典型的两种旧写法就永远看不到它。
- theory 层的定义命令（`definition` 等）与 `axiomatization` 带新写的 `\<index>` mixfix 时，这条 warning 打两次：读头的变量时一次（`definition` 等：`specification.ML:107-109`；`axiomatization`：`specification.ML:235` 的 `Proof_Context.read_stmt`，`proof_context.ML:1488, 1538`），声明常量时一次（`generic_target.ML:189-197` 到 `sign.ML:429-456`；`theory.ML:293-295`）。接受：读法与原版相同，治它要靠猜，为的只是外观。【已知，暂未签收：作者 2026-12-12 09:24 UTC 在会话 B3「请把所有的代价都列为已知，暂不签收」】
  只留一处不行：`record` 的字段只经 `Sign` 那一处（`record.ML:2063-2064`），而 `record … (infixl ‹⊗\<index>› 70)` 正是最典型的新写的 indexed 声明。原型若找到干净的只打一次的办法，concept D 可以直接换。
- 重放永远到不了这个钩子：它们走 `cert_var`（`proof_context.ML:1206, 1348`）。读文本这条路上唯一的重放是 `locale` 命令重读导入的 locale 的隐含参数（`expression.ML:138, 424`），D 区文件 6.15 那处修改（改为 certify）留着，所以 `locale my_group = group + fixes c` 不报。
- 用已导入的 indexed notation、打开库里的 locale、打印：永远不报。否则基于 HOL-Algebra 的 theory 每一行都在报。
- 新写的 indexed notation 的 key 已是 concept 模板时，不另报错：用到它的地方得到 Isabelle 自己的 "Ambiguous input"，与 6.12 的 (1) 不处理的那些记号同类；在声明处报只是把错提前。
- **块里**【作者 2026-12-05「只禁止在块里新写」】：
  - "块里"指有块的结构的 context（D 区文件 6.3.7 第 5 级）：concept 的块、实例的块，经 `concept … begin`（`contrib/concept/concept_package.ML:1148-1156`）、`context … begin` 或 `(in …)` 打开（后两者都走 `context_begin_named_cmd`，`target_context.ML:25-44`）；还有读 concept 的 header 的时候（D 区文件 6.9："读 X 的 header 时，它就像 X 的块"）。
  - 新写带 `\<index>` 的声明、写 Isabelle 的 `(structure)`：报错（上面）。所以块里没有默认结构。
  - 作者 2026-11-11 定的"用户的模板里不许写 `\<index>` 或 `(structure)`"（D 区文件 6.1）由这条报错执行。
    块里的 `notation` 与字段的 mixfix 都不经那五处：前者由 Pure 的钩子 `Local_Notation` 交给 D 区（D 区文件 6.15"块里的 `notation`"），后者今天的 `contrib/concept/concept_package.ML:171-181` 不交给任何声明；
    两者都由 D 区登记模板、算模板 key 时（D 区文件 6.12 的 (3)）自己拒绝，用同一句报错。
  - 已导入的 indexed notation 写了下标就照常能用：`context group begin lemma fixes G :: "('a, 'b) monoid_scheme" shows "H #>⇘G⇙ a = r_coset G H a"` 读得出。
  - 不写下标的已导入 indexed notation（`H #> a`）报 Isabelle 自己的 "Illegal reference to implicit structure"（`syntax_trans.ML:248`）。
  - 块从 theory 层开始：`context … begin` 与 `concept … begin` 经 `Toplevel.begin_main_target`，只接 theory 层的状态（`toplevel.ML:529-530, 548`）；`(in …)` 写在 local theory 里时先退回 theory 层（`target_context.ML:38-44`）。所以块外的 Isabelle 结构不会带进块里。
- D 区文件改写之前的 6.15 的 `theory` 那一行的 warning 不再要：撞了的记号仍读得出（3.4），不撞的原样留着，没有悄悄消失的记号。

## 4. 对 Pure 的改动，与 D 区文件改写之前的 6.15（禁用 Isabelle 原有 `\<index>` 语法的那一版）比

【作者 2026-12-06「批准」，批的是下表"本方案"一栏的"要"的量：两个钩子、六处调用、`expression.ML` 一处修改；
随后说明「我只批准这些量级的修改量是可以的。但具体怎么做，怎么改，这些全都交给你」】
行数是估计，没有写过代码。

| Pure 的部分 | 改写之前的 6.15 | 本方案 |
|---|---|---|
| `Syntax.syntax` 记录的开关字段（每个构造处）、`update_syntax` 与 `merge_syntax` 里的过滤与重建词典、`disable_indexed_syntax`、`indexed_syntax_disabled`（`syntax.ML`） | 要，几十行 | 不要 |
| `syntax.ML` 里共用的、也改 rule 表的撤产生式的私有函数 | 要 | 不要（stock 的 `Sign.translations_global false`） |
| `Syntax_Ext.has_index_argument` 的导出 | 要，2 行 | 不要（钩子用已导出的 `xsymb` 构造子自己认 `Argument ("index", _)`） |
| `local_syntax.ML:109` 的判断 | 要 | 不要 |
| `New_Mixfix` 钩子、`check_new_mixfix`、`check_new_notation`、五处调用（`syntax.ML`、`proof_context.ML`、`sign.ML`、`local_theory.ML` 两处、`proof.ML`） | 要 | 要，不变 |
| `expression.ML` 那处修改（隐含参数改为 certify） | 要 | 要，不变 |
| 钩子"这个写出来的类型是不是 concept 类型"，与标记计划 7.2 那个函数里的一处调用（那个文件已在标记计划 7.4 的清单上） | 不要 | 要，约 10 到 15 行 |
| `Syntax.remove_xprods`、`Sign.map_syn` 的导出 | 6.12 的 (7) | 6.12 的 (7)，不变 |
| `Syntax.update_syntax` 的导出（signature 一行）、`Mixfix.pretty_mixfix` 拆出 `pretty_mixfix_items`（约 15 行，印法不变） | 不要 | 要（D 区文件 6.12 的 (7)，模板存产生式） |

- 这一件涉及的文件从 8 个（`syntax_ext.ML`、`syntax.ML`、`local_syntax.ML`、`proof_context.ML`、`sign.ML`、`local_theory.ML`、`proof.ML`、`expression.ML`）减到 6 个（不再有 `syntax_ext.ML`、`local_syntax.ML`）；`syntax.ML` 里只剩钩子的声明。
- 去掉的是侵入最深的那一块：每次更新文法、每次合并 theory 都要过滤的新字段。加的是一个钩子与一处调用。

## 5. D 区要做的（与改写之前的 6.15 比）

- 6.12 的 (4)：这个 key 的、目标是逻辑常量的 indexed production 顶替（连同 section，与只有它们带来的 rule，3.3），不拒绝；登记表记下常量、key、结构类型。
- 6.12 的 (1)：撤产生式的条件多一条，用同一个撤的函数；撤的同时在登记表记下常量、key、结构类型（与 (4) 同一条记录）；优先级不同时打 D16 的变体（3.3）。
- 新钩子的答案（是不是 concept 类型），用标记计划 3.1 的"写出来的类型名指哪个 concept"的函数。
- `New_Mixfix` 检查的内容：concept 类型且位置不支持，报错；没写类型（`dummyT`），报错；非 concept 类型或新写的 `\<index>`，块外 warning（strict mode 下报错）、块里报错。
- 登记模板时拒绝字段的 mixfix 里的 `\<index>` 与 `(structure)`（3.5）。
- 来源多一级（默认结构，3.4），按类型读多一支（非 concept 类型的结构），printing table 多这些常量的行。
- 去掉：改写之前的 6.15 的禁用的 setup、`theory` 那一行的 warning。

## 6. 仍做不到的

- concept 的名字类 key 与已有库的词形记号同名（HOL-Algebra 的 `inv`，还有 `divides`、`polynomial`、`X`、`classes`、`pdivides`）：在同时导入两边的 theory 里，concept 的裸名字与 `name⇘K⇙` 都用不了，直到 `unbundle no m_inv_syntax`；块里报的是 Isabelle 的 "Illegal reference to implicit structure"。
  这会碰到例子里 group 的字段 `inv`：导入了 `HOL-Algebra.Group` 的 theory 里都如此。
- theory 中途才加进来的撞了的 indexed notation（`unbundle`、`includes`、body 里声明记号的 locale、interpret 一个带记号的 locale）：Isabelle 的 "Ambiguous input"，与 6.12 的 (1) 不处理的记号同类。
- `_concept_name_index` 与 AFP 的 `Nominal_Myhill_Nerode.thy:142`（`[_]⇩_\<index>`）的重叠回到 D 区文件 6.4 的重叠清单。
- 块里不写下标的已导入 indexed notation 不能用（3.5）。
- concept 与库里的 locale 同短名时（`monoid`、`group`），`(in N)` 与 `context N begin` 打开的是 concept（A 区 `CONCEPT_A_DECLARATION_PLAN.md` 第 393 行），库里的 locale 要写限定名。
  写错时：块里不写下标的已导入 indexed notation 报 "Illegal reference to implicit structure"；一条符号全属于 concept 的语句读成这个 concept 的引理，没有提示（A 区第 392 行：不为同名的 locale 发 warning）。
- 类型名也会同名：HOL-Algebra 的 `record 'a monoid` 声明了类型缩写 `monoid`（`record.ML:2058-2060`），concept monoid 的类型是 `'a monoid`。两边都有时，Isabelle 不出声地取其一（`name_space.ML:286-297`）。
  不是悄悄读错：取到 HOL-Algebra 那个时，`(structure)` 成了 Isabelle 的结构，有 "obsolete usage" warning；warning 里的类型照 Isabelle 自己的打印印，不唯一的短名印成长名（`names_unique`，`etc/options:82`）。

## 7. 悄悄读错

- 登记时的顶替不带来：被顶替的产生式与 concept 模板撞，它的定界符仍是 concept 产生式的关键字；常量留作候选，由类型与先后挑（优先级不同时在声明处有 warning，D 区文件 6.12 的 (2)）。
- theory 合并时带来一种：库里 indexed notation 的优先级或结合方向与生效的 concept 模板不同，库的文本按 concept 模板重读（3.3 的 `a ⊗ b ⊗ c` 例）；信号只有 `theory` 那一行的 D16 变体（3.3、3.4"代价"）。
- 用户本想写 concept 的标记、写出的类型却是非 concept 类型（如 `'a monoid` 解析成 HOL-Algebra 的 record 类型：两边都有这个类型名时，Isabelle 不出声地取其一，第 6 节）：成了 Isabelle 的结构，"obsolete usage" warning 是信号。没写类型的报错（3.2）。
- 一条语句里既有 Isabelle 的结构 `H` 又有 concept 的标记 `G` 时，留着的词形记号与 concept 的名字同名（`inv x`）读成 `m_inv H x`。`H` 是用户写的才有 warning；打开库里的 locale 得来的默认结构没有（重放到不了钩子，3.5）。少见。
- 同一个元素类型上，concept 的来源总是胜过默认结构，不论书写先后（3.4，这是作者要的 fallback）。
  所以同一条式子里，不撞的 indexed notation 与词形记号读默认结构，撞了的读 concept 的标记。
  例：`lemma (in Group.group) fixes M :: "'a Concept_Alg.group" (structure) shows "inv x ⊗ x = 𝟭"` 读成 `mult G (m_inv G x) x = monoid.one (group.monoid M)`。
  交互模式下这条命令印的符号列表（D 区文件 6.4"打印符号列表"：有标记生效的命令印）写出撞了的符号归谁。

## 8. 文案（逐句报作者批；批了的在 D 区文件 10.1）

- 非 concept 类型上的 `(structure)` 的 warning 与报错：已批（作者 2026-12-06），在 D 区文件 10.1"不是 concept 类型的变量上写 `(structure)`"。
- 新写的带 `\<index>` 的 mixfix 与 `syntax` 的 warning，二者在块里与 strict mode 下的报错：已批（作者 2026-12-06），在 D 区文件 10.1"新写带 `\<index>` 的记号"。
  theory 层的定义命令与 `axiomatization` 上这条 warning 打两次（3.5），报批时已告诉作者。
- D16 的变体（3.3）：已批（作者 2026-12-06），在 D 区文件 6.12 的 D16 之后。
- 没写类型的 `(structure)` 的报错：已批（作者 2026-12-06），在 D 区文件 10.1"没写类型的变量上写 `(structure)`"。
- 被顶替的 indexed 常量作候选时，候选行末的括号 `(from the structure "G")`：已批（作者 2026-12-06），在 D 区文件 10.1 的通用规则里。
- 本节的文案都已批。

## 9. 未决

- Pure 的改动范围（第 4 节）、文案（第 8 节）、strict mode（3.5）作者 2026-12-06 都已定。
- （已定，见 3.3：一个常量在两个模板 key 下都有 indexed 记号时，各 key 只撤自己的产生式，常量记在每个撤了它产生式的 key 下，与登记的先后无关。作者 2026-12-08「我交给你自决了」。）
