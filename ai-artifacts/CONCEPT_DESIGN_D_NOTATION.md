# concept：notation 与 mark（D 区）设计

本文件只写 D 区现在的设计：符号（mixfix 给的）与名字的写法、读法、印法；mark 与 implicit structure；带下标的写法与 ∅ index；
与 Isabelle 原有的 indexed syntax 的兼容；major chain 上的 projection 的自动插入与 composite name；块里声明的类型的短名；
concept 的登记在局部上下文里不生效时的 warning 与报错；用户可见的文案。

词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准；本文件自己用的词在第 1 节。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
已定而还没有实现的部分在文末"还没有实现的部分"一节。
维护：concept D（第 11 节与 concept B1 一起）。

## 0. 范围与原则

- 不写结构的符号或名字（implicit form）指哪个结构的运算，只由三样决定：用户写出来的 mark；所在的块的结构；读 concept 的 header 时，header 里整条是 `C K` 的假设。
  块外另有 Isabelle 的默认结构，只为兼容已有的库（2.11）。
  例外：读搜索的 term pattern 的那种读法（5.11），它不读用户写进 theory 的文本。
- 读 notation 不看任何 concept fact，不做 assumption destruction。activation、user-registered entailment 不给 notation，也不改变任何短名的读法；
  声明一个 nested concept instance 只把它的名字写进所在 concept 的表，不带来它的 concept 的符号；
  导入做规则的副本也不给：一个实例是不是 import site、它的 field 展开不展开，都不改变任何表（3.6）。
- 名字分两种，机制互不相干：fact 的短名只经名字空间找（lookup chain，A 区文件）；
  项一侧的名字（field、view 的名字、块里的 definition、实例名）由 D 区的表经此处的 implicit structure 找（2.4）。activation 从不打开名字空间。
- 一个 concept 的类型上，同一个符号、同一个类型只有一个意思，同一个名字（只看名字）只有一个意思（3.7）。
- 类型一侧照类型层的设计：每个拥有类型的 concept 是自己的 type constructor，都是 type class `concept` 的实例；major view 的 projection 是一个常量，名字用 parent 的名字
  （`group.monoid :: 'a group ⇒ 'a monoid`）；refinement 与它的 major parent 共用类型，它的名字（`'a comm_group`）是类型缩写。
- 读入时候选之间的先后只有一种：一个位置上 implicit structure 列表的先后，类型自带的那一条排最后；没有 priority。
  例外：mark 生效之后、在它的范围之内才有的常量排在这个 mark 之前（2.4）；instance context 里挂在同一个常量上的几张实例的表按 lookup chain 试（3.5）。
  类型能分开的由类型分；类型定不下来的一律报错，从不按先后兜底。
  列表的先后也只凭结构本身的意思起作用：近的一级只有别的结构的 view 或 instance 的意思、远的一级另有对得上的时报歧义；
  mark 的结构里含有远处那个结构时，两者不分先后（4.7 的两条例外）。
- 打印只有一条保证（8.1）。
- dot syntax 不启用；dot 写法（`G.sub H`、`ord.le`）只是设计（9.4）。

## 1. 用词

- 术语用英文（作者 2027-01-01）；正文里的"符号""名字"就是下面的 overloaded symbol 与 overloaded name，收工时全文译成英文再换。
- overloaded symbol：一条 mixfix 标注的定界符连同参数的位置（区分绑定变量的槽与项的槽），不含优先级与排版：
  `infixl "*" 70` 与 `infixr "*" 65` 是同一个（`_ * _`），前缀的 `"* _"` 是另一个；`⟨_, _⟩` 有两个定界符，是一个。
  production：Pure 从一条 mixfix 标注展开出的 grammar 的产生式，带着优先级与排版；一个 theory 里一个 overloaded symbol 有一条生效的 production（2.7）。
  overloaded symbol registry：每个 overloaded symbol 的生效的 production、original constant 的集合、被 displace 的 indexed 常量（theory 的数据）。
- overloaded syntax constant：每个 overloaded symbol 一个的 syntax constant，名字由 overloaded symbol 单射地定出（`_infix_star`），只作产生式的目标，读入时换成 trigger shape，不是逻辑常量。
- trigger shape：parse 阶段产出、活到 stage −200 的 `Pure.concept_notation $ Abs (binder 名, dummyT, 体) $ 参数…`；
  `Pure.concept_notation :: ('a ⇒ 'b) ⇒ 'a` 是 trigger head，那个 `Abs` 是 trigger payload，它的 binder 名记着是哪个符号或名字（2.2）。
- implicit form（不写结构：`x * y`、`carrier`）；explicit form（写了结构：`x *⇘G⇙ y`；名字的 `carrier⇘G⇙` 叫 the explicit form of a name）；∅ index（`k⇩∅` 里的 `⇩∅`）。
- entry：notation table 里的一条，把一个 overloaded symbol 或一个 overloaded name 连同它的类型对应到一个项（`k ↦ 项`）。
  overloaded symbol 是 mixfix 给的（`*`、`𝟭`、`≼`），表里记的是它的 overloaded syntax constant 的名字（2.1）；
  overloaded name 是不带点的短标识符（`carrier`、`R`、`sub`；2.4）。
  符号或名字的类型是 entry 的项自己的类型，即运算的完整类型（group 的 `*` 是 `'a ⇒ 'a ⇒ 'a`）；复合到一个 structure term 上时随之实例化。
  符号："同一个符号、同一个类型"指 overloaded syntax constant 的名字与类型都相同。
  名字只看名字，"同一个名字"就是名字相同；名字的类型只用来按类型挑（在几个结构之间、在它与类型自带的那一条之间），不参与覆盖。
  overloaded name table：所有 concept 用过的 overloaded name 的集合（theory 的数据）；读入时由它决定一个裸写的标识符是否变成 trigger shape（2.4）。
- 上面的类型：对一个 owner concept 说，是它的 major chain 上别的 concept 的类型（对群来说是 `'a monoid`）。
- original constant：overloaded symbol 所 displace 的 stock 的常量（`+` 的 `Groups.plus`），一个符号可以有几个；它的符号被 displace 之后才在 theory 层得到这个符号的 stock 的常量，
  与 theory 合并带进来的，也是（2.7）。displace：登记 overloaded symbol 时，或几个 stock 的常量共用一个符号时（2.6），撤掉指向逻辑常量的已有的产生式、换上自己的。
- 类型自带的那一条：排在此处全部 implicit structure 之后（2.4 的例外除外）的候选：符号的是 original constant；名字的是 Isabelle 在此处把这个短名读成的常量
  （Isabelle 把它读成自由变量时，名字没有这一条）。
  给用户看的文字里写 `(without a structure)`。
- 覆盖（override）：拥有类型的 concept 自己的 entry 盖住它本来会拿到的另一条 entry：符号是同一个符号、同一个类型的，名字是同一个名字的。
  改绑（rebind）：后代把继承来的符号（连同它的类型）或名字绑到另一个项。
  取代（supersede）：声明一个 entry 的 concept 自己把同一个符号、同一个类型（名字：同一个名字）再绑一次。
  挡住（block）：一个 owner concept 有某个符号或名字时，同一个符号或名字的另一些 entry 不论类型都不算：
  建 C 的表时，C 的 major parent 的类型的 owner concept O 挡住第 1、2 类里从 O 的上面的类型来的（3.3 第 2 条）；
  一条 implicit structure 的几个 concept 里，owner concept 挡住 refinement 的（5.2）。C 自己的 entry 只照覆盖：符号按符号与类型，名字按名字。
- mark：用户写出的"把 structure term `K` 按 concept `C` 读"的声明（第 4 节的各种写法）。
- implicit structure：mark 或所在的块给出的、不写下标时可用的结构；它带着 structure term、一个或几个 concept、出自哪个 mark 或哪个块。
  给用户看的文字里建议说 implicit structure（12.1）。
- 块的结构：一个位置所在的 concept 的块、instance context 或正在读的 header 给出的 implicit structure
  （concept 的块与 header 里是 `(\<S>, X)`；nested concept instance 的 instance context 里有两个，各一级，4.7 第 5 条）。"块里"指有块的结构的地方，其余是"块外"。
- 此处的 implicit structure 列表：一个位置上可用的 implicit structure 按先后排成的列表（4.7）；它后面依次是 Isabelle 的默认结构（只在块外）与类型自带的那一条。
- static notation table：每个 concept 一张（3.1）。实例的表：在自己的 instance context 里定义过东西的实例各一张（3.5）。
- 按类型读：`k⇘r⇙`（`r` 不是写成 `C K` 的）在 `r` 不是此处的 implicit structure、或那里没有 `k` 时，按 `r` 的类型的 owner concept 读（5.4）。
- 接管：读入把一个短名当 trigger shape，并且此处某个 implicit structure 的候选排在 Isabelle 的读法之前（8.4 第 4 步）。
- placeholder：stage −200 当场定不下的出现处放进项里的 schematic 变量；只有一个候选、而这个候选丢掉、重复或拆开了写出来的一段时也放。
  placeholder table：记它的候选，只活在一次检查里（5.11 的读法里活过一次读入的各次检查，5.11 第 9 条）；每个 placeholder 是 deferred node 接口的一个 node，由 node kind 回答（5.7）。
  （这里的 node 是类型推断那一侧的词，与结构的 view 无关。）
- deferred node：类型推断里先不定意思的一处子项；推断中途按类型去问登记它的一方给的回答者（node kind），
  node kind 答"定下（一个项）""细化（一个类型）""等"。这个接口是 feature coercion 加进 Pure 的通用接口，不认识 concept（5.7、9.2）。
- Isabelle 的 coercion：HOL 的 coercion，`coercion_enabled` 打开时在 stage −100 跑。
  feature coercion：给 Pure 加 deferred node 接口、修好 Isabelle 的 coercion 的那个 feature。
- printing table：打印时认出"这个运算能折回哪个符号或名字"的行，由表算出，不是 theory 的数据（8.3）。
- build position：一个 concept 自己声明的 entry 上记的整数；它定一张表之内 entry 的先后（打印用）；读入时从不拿它给候选排先后。
- composite name：两个及以上直接套着的 major view 的 projection 的一个名字（`group.semigroup G`，7.3）。
- `show_concepts`：session `Concept` 的配置选项（8.6）。符号列表：`print_concept_notations` 与交互模式下自动印出的列表（8.7）。
- `concept_unmarked_structure_warning`：session `Concept` 的配置选项，语句读通时 Isabelle 是否就没标的结构报 warning（9.5、12.2）；默认跟随交互模式。
- `concept_unmarked_structure_hint`：session `Concept` 的配置选项，语句被拒绝时 Isabelle 是否把没标的结构接在报错后面（9.5、12.2）；默认开。
- overloaded syntax：任意类型的 stock 的常量共用一个符号、由类型挑的那个 feature，与 concept 无关（2.6、2.7）。它的设计是 `overloaded_syntax_feature_2027-01-01/DESIGN.md`，本文件只写结论与 concept 用到的。
  `overloaded_syntax`：它的配置选项，默认开，只看 theory 里的值。`notation_precedence`：定一个符号的生效的 production 的 attribute（2.7）。

## 2. 写法

### 2.1 production、overloaded symbol 与 overloaded syntax constant

- 每个 overloaded syntax constant 的 parse translation 产出 trigger shape；binder 的每个绑定变量一层。它与生效的 production 在同一次语法的扩展里加进去。
- 一个 theory 里一个 overloaded symbol 只有一条生效的 production（2.7）。overloaded syntax constant 的名字只由 overloaded symbol 定，不随 mixfix 的种类、优先级、排版变：
  `infix "*"`、`infixl "*"`、`infixr "*"` 都是 `_infix_star`。
- 名字里的形状词：槽、定界符、槽是 `_infix_…`；定界符、槽是 `_prefix_…`；槽、定界符是 `_postfix_…`；单个定界符是 `_const_…`；
  定界符、绑定变量的槽、`.`、项的槽是 `_binder_…`；其余是 `_mixfix_…`。arity 不同就是不同的符号（前缀 `-` 与中缀 `-` 不相撞）。
- 生效的 production 存成 Pure 从标注展开出的那条产生式本身，放成 D 区固定的样子（左边 `logic`，项的槽 `logic`，绑定变量的槽 `idts`，目标是这个符号的 overloaded syntax constant）；
  符号、优先级、排版都从它读出；两条 production 相同就是这些值相等。
- 被 displace 的符号的生效的 production 就是被 displace 的那条产生式本身，排版在内：field `le (infix "≤" 50)` 印出来带 HOL 在 `≤` 前的断行。

### 2.2 trigger shape

- trigger payload 的体是 `Bound 0`（implicit form）、一个专用的常量（`k⇩∅`），或用户写的 structure term（explicit form）。
  只在打印里还有一种：另一个专用的常量作用到一个 original constant，印这个常量的名字（8.4）。
- 裸写的名字、Isabelle 在 parse 时把它读成自由变量的：payload 的体是 `Bound 0` 作用到那个自由变量；它仍是 implicit form（2.4）。
- 只有 trigger head 是逻辑常量。符号与名字用同一种形状。
- trigger payload 的 binder 名由符号或名字单射地定出，从不是变量名：符号的就是它的 overloaded syntax constant 的名字（以 `_` 开头）；
  名字的是 `_name_` 接这个名字（`gcar` 的是 `_name_gcar`）。读 trigger shape 时从 binder 名取回符号或名字。
- payload 的 `Abs` 不绑定用户写的变量。在 parse 与 check 之间把 binder 名当变量名的代码（HOL 的 `rewrite`，9.1）因此不把它当成用户写的 binder；
  用户写的 binder 与表里的名字同名（`λgcar. …`）时仍是普通的 binder。
  （这两条：Fable agent 2026-12-16 受作者委托定。）
- 位置的约束包在 trigger head 与 payload 外面、参数在它外面，语句的类型推断读它。当场代入的出现处一直留着它；换成 placeholder 的出现处去掉它，位置的类型另记（5.7）。
  两种情形的类型显示与 hover 都照常。
- entity markup 在整次检查的各个 stage 都成功之后才报，不在试读的中途报。

### 2.3 三种写法

- session `Concept` 声明自己的非终结符，三条产生式：空、`⇘_⇙`、`⇩∅`；它插在每条 production 的第一个定界符之后，所以每个 overloaded symbol（与它的 section）都有三种写法。
  下标的槽接受任意项。
- `k⇘C K⇙`：下标里写 concept 谓词作用到 structure term，把 `K` 按 `C` 读，只管这一个符号。例：`x ⊑⇘div_monoid M⇙ y`。
- `k⇩∅`：只读成 `k` 的类型自带的那一条，不看任何 implicit structure、块的结构、默认结构与实例的表。没有空下标 `k⇘⇙` 这种写法。
  theory `Concept` 登记输入的缩写 `=_{}`。打印也用 `k⇩∅`。符号列表在每个列出的符号之下列出它的 `k⇩∅` 读成什么（8.7）。
- `⇩∅` 不保留、也不禁止别的 notation 用；库把 `k⇘`、`k⇩` 或 `k⇩∅` 粘成一个定界符时，用户在那里写的 `k⇘K⇙`、`k⇩∅` 被切成库的定界符：照库的记号读或报 parse 的错误；打印避开这种情形（8.4；第 14 节第 43 条）。
- Isabelle 自己的 `\<index>` 非终结符照旧留着（2.11）。

### 2.4 名字

- 表里的名字：field 名、view 的名字、块里的 definition 与 abbreviation 的名字（含包生成的常量）、nested concept instance 的名字、
  instance context 里 definition 的名字。都不带点；带点的写法归 dot syntax 与常量的解析（`ord.le` 是两步）。entry 的项可以是 λ。
- 块里与 instance context 里的 `record`（`localized_record`）：字段的 selector 是表里的名字，它的 mixfix 是 concept 的 notation，与块里的 definition 一样；
  更新函数、`more`、`make`、`fields`、`extend`、`truncate` 不是，在块里也写长名（`C.px_update`、`C.p.make`）。
  record 语法（`⦇px = 1⦈`、`r⦇px := 1⦈`、`⦇px :: nat⦈`）里裸写的字段名照上下文带的 implicit structure 读，同一个项里写的 mark 不算：
  候选里第一个是字段的就是它，没有时照 stock；只在裸名读得回这个字段时印成裸名。长名的写法处处照旧。
  （Fable agent 2026-12-16 受作者委托定。）
  语句里，上下文带的 implicit structure 也包括同一条语句写在前面的元素的 mark（`fixes H :: "'a grp" (structure)`、`assumes "grp H" (structure)`）：
  Pure 存 mark 的槽有"正在读的语句"一格，记这条语句已 parse 的元素的 mark；`fixes … and …` 在每个 `(structure)` 的变量与每个 structure 子句之后切开，短格式的 `for` 同样。
- 裸写的短名在 overloaded name table 里、不是固定的变量、不带点时，在读入把名字变成项的那一步里（在 stock 的查找与报告之前）由一个钩子变成 trigger shape。
  field、view 的 qualifier、块里的 definition、instance context 里的 definition 的短名不登记成局部的 abbreviation（不像 locale 那样），
  一律经名字的 trigger shape 读出；带限定的名字照字面读。嵌套的 context 里用到它的变量的常量除外（下一条）。
- 块或 instance context 里嵌套的无名的 context（`context fixes H begin … end`）里定义的常量，用到这个 context 固定的变量时：
  - 表里的 entry 是还等着这些变量的常量（`dH ↦ group.dH \<S>`，类型 `'a set ⇒ 'a set`）；A 区在固定着这些变量的各层给它 Isabelle 的 abbreviation（`local.dH ≡ group.dH \<S> H`）。
  - 这些变量固定着的地方，裸写的名字只读成这条 abbreviation，与 stock 的 locale 相同；那条 entry 在那里不是候选，因为它是同一个常量少作用了几个参数，不是另一个意思。
    判定：Isabelle 在此处把这个名字读成一个 abbreviation，它的右边是这个候选的项再作用到参数上。再往里嵌套的层、只固定着其中几个变量的外面的层都照此。
  - 别处读 entry：这个 context 的 `end` 之后，重开的块，instance context，mark 之下。所以层外写 `dH H`。
  - 写了结构的 `dH⇘K⇙` 处处都是 entry，层里写在块的结构上也是：层里要换成另一个集合 `G`，写 `dH⇘\<S>⇙ G`。
  - 别的结构上的 entry 是另一个意思，仍是候选：层里另标了同一个 concept 的结构 `K` 时，`dH` 可以是 `group.dH K`，由类型挑，类型没有定下来时报 12.2 类型未定的那一段。
  - 经块的定义的入口定义常量的命令都一样（`definition`、`abbreviation`、`fun`、`inductive`、`lift_definition`、`datatype` 的常量等）；instance context 里用实例的表。
    没有用到这些变量的常量是块的普通的 entry。
  - （作者 2027-01-01 16:01:47 UTC「层里应该写 dH，层外才写 `dH H` 这样才自然吧？」；规则由 Fable agent 2027-01-02 定，`concept_D_open_items_2026-12-15/fable/nested_context_names.md` 2.1，
    作者 2027-01-02 09:14:32 UTC「接受，准许写进设计 D」。它是作者 2026-11-14 定的"不登记成局部的 abbreviation"的例外。代价见第 14 节第 133 条。）
- 名字的类型自带的那一条是 Isabelle 在此处把这个短名读成的常量（读成自由变量时没有这一条；stage −200 当场问），排在此处全部 implicit structure 之后；登记这个名字时不存。
- 没有 implicit structure 提供这个名字时，照 Isabelle 在此处的读法：读成常量就是那个常量，读成自由变量就是那个自由变量。
  加载一个 concept 库，从不改变没有结构提供的名字的读法。
  - Isabelle 在 parse 时把这个短名读成自由变量的，trigger payload 带着这个自由变量（2.2）；读成常量的照旧在 stage −200 问。
    所以在 parse 与 check 之间看项里有哪些自由变量的代码，看到的与没有加载 concept 时相同。
  - stage −200：这一处没有 implicit structure 提供这个名字，就读成 payload 带着的那一项，外面是出现处的位置的约束，与 Isabelle 自己读出的项相同；
    有 implicit structure 提供，就照表读，payload 带着的那一项不用（自由变量不是候选）。
  - 在 parse 之后、check 之前把命题对它的自由变量封闭的命令，照常把 payload 带着的自由变量封闭成 `⋀`：
    经 `Specification.read_multi_specs` 读 clause 的命令（`fun`、`function`、`inductive`、`primrec` 等）与 A 区读 header 的假设。
    读成自由变量的各处就是这个被绑住的变量。各处都由 implicit structure 读走、这个 `⋀` 不再有出现处时，stage −200 把它去掉
    （Pure 在检查的出口去掉只有 mark 用到的 `⋀`，是同一件事），命令拿到的命题与这个名字从来不是自由变量时相同。
    推断时才定下的候选丢掉一个变量仅有的出现处时，那个 `⋀` 留着（第 14 节第 130 条）。
    `definition`、`abbreviation`、`lemma` 一族、`axiomatization` 在 check 之后才处理自由变量，用不到这一步。
  - 例外：这个名字写在一个 mark 的 structure term 里、而写在它后面、范围盖住它的 mark 提供这个名字时，
    报 12.2 的 "cannot be resolved inside" 那一句（5.5）；那个 mark 的范围里的其余部分把这个名字读成那个结构的，
    悄悄读成自由变量会让同一个名字在同一个范围里有两个读法。
    写在它后面而范围盖不住它的 mark 不算（注解只管它的 `t`；被 binder 限住的 mark 只管那个 binder 的体；别的 clause 里的 mark 只管那条 clause，4.8）：
    这个名字照上面读成自由变量，与它在那个范围之外的别处相同。
  - 读成自由变量的出现处，D 区报 Isabelle 给自由变量的 markup。PIDE 里与 Isabelle 自己读时有两处不同（第 14 节第 46 条）。
- 例外：在一个 mark 生效之后、在它的范围之内才出现的常量（例：mark 之下 `definition inv`，之后裸写 `inv`），排在这个 mark 之前。
  只对名字；只在这个常量与 mark 的 entry 都对得上出现处的类型时起作用（5.6），类型没有定下来时照旧报错（5.8）。
  判定：每个 mark 生效时记下那时常量的名字空间，比较那时与现在的读法。
- 之后同名的 definition 或导入不改变 implicit structure 的候选（上一条的例外除外），不要任何特殊的处理：
  implicit structure 所指的常量都在必须写的 qualifier 之下，stock 的读法碰不到它们。
- 实例名是表里的名字：`sub ↦ group.sub \<S>` 在实例定义时就进它所在的 concept 的 static notation table，不论它是不是 import site。
  块外裸写 `sub H` 要有提供 `sub` 的 implicit structure，否则写 `sub⇘G⇙ H` 或 `group.sub G H`；
  没有 implicit structure 提供而裸写时，`sub` 照上一条是 Isabelle 读出的自由变量（TAT 给 notice，9.5）。
- field 与 view 只经它们的结构用：作函数值写 `λK. carrier⇘K⇙`；不支持 HOL-Algebra 式的 `carrier K`
  （import 了 HOL-Algebra、又没有 implicit structure 提供时，裸写的 `carrier K` 读成 HOL-Algebra 的 selector）。

### 2.5 名字的 explicit form 与 ∅ index

- 表里的每个名字都有 explicit form `carrier⇘K⇙`，可以嵌套，读法与符号的 explicit form 相同（5.3）。
- 文法：bundle `concept_name_subscript_syntax`（默认打开）里的一条普通的 `syntax` 声明；不改 Pure。
- `⇘` 前的标识符不是表里的名字时报错（12.2），不转去别的读法；带限定的名字写在 `⇘` 前是语法错误。
- `inv⇩∅` 是同一个 bundle 里的两条产生式，读法与 `CONST inv` 完全相同；同名的变量不影响它；它不产出 trigger shape，不用于打印。
- 名字带下标的产生式与 AFP 里七个库的记号重叠（`Q0_Metatheory` 的 `_FVar`、`Regular_Algebras` 的 `Rep_boffa_mon`、`CauchySchwarz` 的 `ith`；
  经别的文法间接重叠的 `Earley`、`HOL_in_HOL_Deep`、`Grothendieck_Schemes`；`Nominal_Myhill_Nerode` 的 indexed 模板）：
  同时导入时 `x⇘i⇙` 有两棵语法树，concept 的那棵因 `x` 不是表里的名字而报错，读法不变；Isabelle 印歧义的 warning，parse 变慢；
  退路是 `unbundle no concept_name_subscript_syntax`，它过不了 theory 合并（2.7）。
  import 了 HOL_in_HOL_Deep 或 Q0 之后 `⇙.` 是一个 token，`∀x∈carrier⇘K⇙. P x` 是语法错误（在点前加空格可以绕开；第 14 节第 43 条）。
- HOL-Algebra 的带 `\<index>` 的记号与名字的 explicit form 不重叠：它的模板里下标都紧跟一个定界符，字母的定界符（`inv`、`polynomial`）是关键字，不是 `id`。
  同时导入 HOL-Algebra 带这种记号的 20 个 theory 时，文法里在 `⇘` 前取一个参数的产生式只有名字的 explicit form 那一条；
  HOL-Algebra 的 `inv⇘G⇙ x`、`x ⊗⇘G⇙ y`、`polynomial⇘R⇙ K` 等都只有一棵 parse tree，即 HOL-Algebra 的那一棵
  （concept 的名字 `inv` 在那里写不出，2.11）。

### 2.6 displace 与拒绝

- 登记一个 overloaded symbol 的 production：先查 overloaded symbol registry；有这个符号且 production 相同，直接用；有而不同，照 2.7。
  overloaded symbol registry 里没有这个符号时，才在文法里找这个符号的已有的产生式；另行声明的 section 也找。
- 目标是保留集合之外的逻辑常量：displace，撤掉产生式，这些常量进这个符号的 original constant 的集合。
  类型自带的那一条只来自常量自己的 notation：登记 overloaded symbol 时与每个 theory 开头在文法里找到的（2.7），和 theory 层的声明给的（2.7）。没有给结构或实例声明默认的命令（作者 2026-11-09）。
  （原句「用户不能声明类型自带的那一条」，作者 2027-01-01 12:19:13 UTC「准许」改写。）没有 original constant 的 overloaded symbol（`⊗`）没有类型自带的那一条。
- 没有包登记的符号，几个 stock 的常量共用它时也 displace，与登记时一样（overloaded syntax 的设计 2.3）：
  - 条件：这个符号在项一级的产生式里有两个不同的逻辑常量作目标，又没有一条以保留集合里的常量或 syntax constant 为目标，也没有一条在命题上（`=simp=>` 一类）。与优先级无关。
  - 只有一个常量的符号不 displace，照 stock 读，不多花时间。
  - displace 之后只剩一个常量时仍 displace，不恢复原样；最后一个常量撤走时才放开，包登记过的除外。
- 目标是 indexed 的逻辑常量（HOL-Algebra 的 `.≠` 那样的 abbreviation 也算）：也 displace；它的常量不进 original constant 的集合，记在 overloaded symbol registry 里（常量、符号）：
  不写下标时作用到 Isabelle 的默认结构上作候选，写了 `k⇘X⇙` 时作用到 `X` 上（2.11）；`k⇩∅` 不看它们。
  它的 parse rule 与 print rule 只在文法里剩下的产生式都不带来它时才撤。
- 目标是 syntax constant（λ、case、binder 等）或保留集合里的常量（Pure 自己的 `_`、`⟹`、`⋀`、`≡` 等），或产生式在命题上（它的结果或一个参数是 `prop`，`=simp=>` 一类；符号自己的产生式只在项一级，读不了那样的文本）：拒绝，报 12.2 的 reserved 那一句。
  HOL 的 if-then-else 不在保留集合里。
- 撤产生式用 Pure 的一个通用的函数（9.1）。
- 只有这个符号的产生式被 displace；`≥`、`>`、ASCII 的 `<=` 等别的输入写法不随之 displace
  （它们读成 Isabelle 的：order 的 concept 的块里 `'a` 上的 `y ≥ x` 是类型错误，class `ord` 的类型上悄悄读成 Isabelle 的序，除非它也声明 `≥`）；
  `∀x≤y. P`、`∃x<y. P` 一类也不随之 displace（第 14 节第 45 条）。
- 一个符号被 displace 之后，按原常量的名字认参数的库的翻译失效（Compressed_Oracles 的 `[n⇩m]` 里的 `0`、`1`、前缀的 `-`、HOL Hoare 的 `VAR {z = t}` 里的 `=`、
  Simpl 的 `#`、`{}`、`!`；`translations` 规则同理），只在这个符号真被 displace、且同一个 theory 用到那个工具时发生（第 14 节第 44 条；打印一侧见 8.4）。

### 2.7 一个 overloaded symbol 只有一条生效的 production；theory 合并

- 生效的是最先登记的：一个 theory 及其祖先里最先登记的；被 displace 的 stock 的 notation 与被 displace 的 indexed 产生式在登记时算最先登记的（只是登记时的规则）。
  theory 合并时，是第一个在 overloaded symbol registry 里带有这个符号的 import 的。
  - 因共用而 displace 的符号（2.6）同样：一个 theory 里是最先声明的那个常量的；合并时是第一个已 displace 它的 import 的，都没有 displace 时是第一个有它的 import 的。
    别的常量都按它读，标注不同时印 12.5 的 warning（作者 2027-01-02 03:34:11 UTC「可以，批准」）。
  - 例外：attribute `notation_precedence`。`declare [[notation_precedence infixl "$" 75]]` 从这一行起，在这个 theory 与 import 它的 theory 里，把这个符号的生效的 production 定成这条标注的，
    concept 登记的符号也管（作者 2027-01-02 03:59:29 UTC「可以，批准」）。参数也可以是一般的 mixfix（`("_ $ _" [75, 76] 75)`）。
    没有 displace、而有逻辑常量的符号由这一行 displace；登记时会因已有的产生式被拒绝的符号（2.6），与没有逻辑常量的，拒绝（12.5）。
    合并时照旧按 import 的先后，不同时印 warning，可以再写一次。`notation` 与 `no_notation` 只给符号添、撤常量，从不改它的优先级。
  - 写在 class 的体里的这个 attribute，与 class 的体里给全局常量的 `notation`，当场作用于 theory；写在 locale 的体里的，在这个 locale 于 theory 层被 interpret 时作用
    （作者 2027-01-02 08:36:49 UTC「接受」）。
- 一条声明的标注与生效的 production 不同时（field 的 mixfix、块里的 `notation`、块里含 `(in C)` 的 definition 与 abbreviation 的 mixfix、后来的或不相干的 concept 的 field）：
  这个运算照样得到这个符号，按生效的 production 读与印，不加新的产生式；优先级或结合方向不同时在这条命令上印 12.5 的"声明时的那一种" warning
  （批构建与交互模式都印），只是排版不同不印。
- Isabelle 合并文法取并集，所以每个 theory 开头、合并 import 之后、parse 这个 theory 的任何文本之前，
  对"某个 parent 的 overloaded symbol registry 里的那一项与合并后的不同"的 overloaded symbol，把被 displace 的与不生效的产生式再撤一遍，并在 `theory` 那一行印 12.5 的"theory 合并时的那一种" warning
  （没有 `⌂`；只在优先级或结合方向不同时印）。这个 theory 已经整理过时立刻返回。
- 同一步里，文法里凡是 overloaded symbol 已登记、目标是保留集合之外的逻辑常量、又不在命题上的产生式都被 displace，不论它从哪里来
  （overloaded symbol registry 里没有这个符号的 import；某个 import 在 `overloaded_syntax` 关着时声明的 notation）：
  indexed 的记作被 displace 的 indexed 常量（2.11）；不带 index 的，它的常量进这个符号的 original constant 的集合，与登记时找到的一样。
  它成不了生效的 production；优先级或结合方向不同时印合并时的那一种 warning 的变体，库的标注照原样印（indexed 的带 `\<index>`）。
  （Fable agent 2026-12-16 受作者委托定未签代价第 5 条时定；那句 warning 用在不带 `\<index>` 的 stock notation 上，作者 2026-12-16 批。）
- theory 层的每条声明当场处理（overloaded syntax 的设计 2.4）：`notation`，`definition`、`abbreviation`、`consts`、`fun`、`datatype` 等命令上的 mixfix，`unbundle`，theory 层的 interpretation；
  写在 `context … begin`、`instantiation`、`overloading` 里的也是。
  - 符号已 displace：这个逻辑常量成为它的 original constant（带 `\<index>` 的成为被 displace 的 indexed 常量），产生式不进文法，标注不同时在这条命令上印 12.5 的 warning。
  - 这条声明使符号成为共用的：符号当场 displace（2.6）。此外照 Isabelle 加产生式。
  - theory 层的 `no_notation`、`unbundle no` 从符号撤掉这个常量。
  - 一条产生式都没有见过的 parent（没有这个 feature 的 theory）在 theory 开头整个文法读一遍；只有一个 parent、它的记录又是全的，这一步什么都不做。
- 不处理的留在符号旁边，留 Isabelle 自己的歧义（第 14 节第 79 条），用户用 `no_notation`、`unbundle no`，或不写那条声明：
  - 只加进局部上下文的（locale 的体里的局部 `notation`、`includes`、打开的 locale、`interpret`），而那个常量不在这个符号上；
    常量已在这个符号上时，局部的声明不加产生式，优先级不同不出声。局部的 `no_notation` 不改变已 displace 的符号的读法，打印照 Isabelle 的局部的表。
  - 目标是 syntax constant 或保留集合里的常量的，与在命题上的同形状的产生式。
- 选项 `overloaded_syntax` 关着时（只看 theory 里的值）：声明留给 Isabelle，符号不因共用而 displace；每个 theory 开头对已登记的符号做的那一步照旧。
- 不变式（在每个 theory 开头、这一步之后成立）：被登记的 overloaded symbol displace 的产生式都不在文法里；indexed 常量的 rule 正是留着的产生式带来的那些；
  每个 overloaded symbol 的 overloaded syntax constant 只是生效的 production 的目标；生效的 production 都在文法里。
- 例：`L1` 有 `mult (infixl "⊗" 70)`，`L2` 有 `meet (infixr "⊗" 65)`，`U imports L1 L2`：
  `U` 里 lattice 的块中 `a ⊗ b ⊗ c` 是 `meet (meet a b) c`，`theory` 行有那条 warning。两个库已有的表都不改。
- 报错与 warning 里引标注时，由一个函数从产生式写出它相当的 mixfix 的值：
  优先级正好是某一种中缀的，写成 `infix`/`infixl`/`infixr ‹d› p`；binder 写成 `binder ‹d› q` 或 `binder ‹d› [p] q`；
  其余写 production 本身，一行（如 `‹_ ⊗ _› [70, 70] 70`），省掉全是 0 的优先级表与 1000 的优先级。
  所以 binder 与一般的 mixfix 印成这个等价的写法，不是用户敲的原样。已批的文案一字不变。
- `unbundle no concept_name_subscript_syntax` 过不了 theory 合并（与 stock 的 `no_notation` 一样；第 14 节第 43 条）。

### 2.8 中缀的 overloaded symbol 带 section

- 槽、定界符、槽的 overloaded symbol 另含一条 section 的产生式 `'(' ⊗_')`：`(` 与符号是两个定界符，可带下标（`(⊗⇘R⇙)`），读出来是不带参数的 trigger shape。
  所以 `(+)`、`foldr (+) xs 0` 在 `+` 被 displace 处照常读，声明了中缀 `-` 之后 `(-1)`、`(- x)` 照常读。
- 每个中缀的符号另有一条把 section 写成一个定界符的产生式 `(⊗)`，不带下标：旁边有同一个定界符的局部中缀时，`foldr (⊗) xs e` 也读得通。
- original constant 另行声明的 section 随它的常量一起 displace。

### 2.9 块里的 `notation`

- 经 Pure 的一个通用的钩子：concept 的块与 instance context 里的 `notation t (mx)` 把 `t` 按块里的项读、进表
  （与块里 definition 的 mixfix 共用一个函数：登记 overloaded symbol、3.7 的检查、warning、进表）。theory 层的 `notation` 见 2.7。
- `t` 的读法与块里别的项完全相同，名字也不例外：`t` 是一个裸写的名字、Isabelle 在此处也把它读成一个常量时，它的类型定不下来，报 12.2 类型未定的那一段
  （import 了 `HOL-Library.Multiset` 的 theory 里，`sg` 的块中 `notation mult (infixl "⊗" 70)`；locale 里固定的变量遮住常量，同样的命令读得出）。
  写结构 `notation "mult⇘\<S>⇙" (…)`，或标类型、写长名。field 的 mixfix 与块里 definition 的 mixfix 不读项，没有这件事（第 14 节第 81 条）。
- 只在 concept 的块与 instance context 里报错：`no_notation`；带 print mode 的 `notation`；项里有块的结构之外的自由变量。

### 2.10 别名

- 指向一个短名此处本来就读成的那个常量的别名（`alias inv = Hilbert_Choice.inv`）不改变读法：
  它不算 2.4 的例外里"之后才出现的常量"；implicit structure 的 entry 与这个常量都对得上出现处的类型时，裸写的 `inv` 仍读 implicit structure 的（5.6）。
  类型没有定下来时照旧报 12.2 类型未定的那一段。
  在有 mark、而不是 concept 的块或 instance context 的上下文里，对 concept 的机制接管的短名写这样的别名：`alias` 照常执行，印 warning。
- concept 的块与 instance context 里，对 concept 的机制接管的短名写别名是报错，在别名登记之前报；兜底：别名将登记的全名已是一个现有的常量时也报错。
  例外：给一个名字起指向它自己的常量的别名（typedef 的 Rep、Abs）。
- 检查经 Pure 的一个只观察的通用的钩子。

### 2.11 Isabelle 原有的 indexed syntax 与 `(structure)`

- import 了 `Concept` 的 theory 里，已有的库的 `\<index>` 记号与 Isabelle 的结构列表照原样：没有撞上 concept 的 overloaded symbol 的 indexed 产生式连同 rule 处处都在；
  结构列表照原样由用户的 `(structure)` 与 locale 的重放填，可以有几个，第一个是默认结构。这份兼容是给使用 concept 的新 theory 的。
- 撞上 concept 的 overloaded symbol 的 indexed 产生式（目标是逻辑常量）在登记 overloaded symbol 时、theory 层声明它时（2.7）与每个 theory 开头被 displace，只撤这个符号的产生式与 section；它的常量仍是候选。
- Isabelle 的默认结构：结构列表的头，来自用户在块外写的非 concept 的类型上的 `fixes X :: T (structure)`，或打开已有的库的 locale。块里没有默认结构。
  被 displace 的 indexed 常量作用到它上的候选排在此处全部 implicit structure 之后、类型自带的那一条之前；
  写 `k⇘X⇙`、`X` 是非 concept 的类型时，按类型读多一支，取结构的类型对得上的被 displace 的 indexed 常量作用到 `X`，不需要 `(structure)`。
- 变量上的 `(structure)`，不论写在哪里：写出的类型的头是 concept 的类型时是 mark；是写出来的非 concept 的类型时是 Isabelle 的结构：
  块外 flex mode 下印 obsolete usage 的 warning，strict mode 下与块里报错；没写类型时报错（如 `locale my_ring = ring R for R (structure)`）。
- 新写带 `\<index>` 的 mixfix、`syntax` 里带 `index` 类型的参数：块外 flex mode 下 warning，块里与 strict mode 下报错。
  warning 不看上下文的可见性；import 进来的记号、打开的库的 locale 与打印从不 warning。
  只对还带着源文本位置的标注报：Isabelle 读过一次标注之后把它的位置去掉再往下传，
  所以 theory 层的定义命令与 `axiomatization` 只在读头上的变量时报一次；ML 里造出的、不带位置的标注不报。
- "块里"照第 1 节，指有块的结构的地方。块里 import 进来的 indexed 记号写下标照常用；
  不写下标时是 Isabelle 自己的 "Illegal reference to implicit structure"。
- 只属于 concept 的写法（structure 子句、命题后面的 `(structure)`、`concept_instance` 的 `if` 子句）仍要 concept 的类型。
- 用户在 concept 的 overloaded symbol 的标注里不能写 `\<index>` 或 `(structure)`：登记 overloaded symbol 时拒绝，在 Pure 检查这条标注之前。
- 这些检查经 Pure 的一个通用的钩子（在第一次收到 mixfix 声明的五处调）；变量上 `(structure)` 的归属在读命题之前定，
  经一个"这个写出的类型是不是 concept 的类型"的钩子；locale 表达式里 import 进来的 locale 的参数只做认证、不重读，重读的只有 `for` 子句
  （`locale my_group = group + fixes c` 什么都不报）。ML 的调用方与 locale 的 datatype 构造子不经这个钩子。
  同一个钩子也收到 concept 的类型上、没有命令把它当作 mark 的 `(structure)`：D 区拒绝它（4.6、12.4）。
- 没有 import `Concept` 的 theory 里一切照原样；Pure 读到写出来的 mark 时报它自己的三句（12.4）。
- 被 displace 的 indexed 常量有 printing table 的行，印成 `x ⊗ y`、`x ⊗⇘H⇙ y` 或名字。
  后果：按类型读的 placeholder 在结构那一位不带 sort `concept`，`𝟭⇘quotient N⇙` 可能"类型未定"；
  theory 合并时库的文本按 concept 的生效的 production 的优先级读，只有那条 warning 的变体提示。
- 已有的库的词形记号（HOL-Algebra 的 `inv`、`divides`）不 displace、仍是关键字，使 concept 的同名的名字读不到，直到 `unbundle no m_inv_syntax`（第 14 节第 47 条）。
- HOL-Algebra 的 `record 'a monoid` 也声明了类型名 `monoid`；两边都有时 Isabelle 不出声地取其一。
  取到 HOL-Algebra 的那个时，本想写的 mark 成了 Isabelle 的结构，信号只有 obsolete usage 的 warning（第 14 节第 47 条）。
- 一条语句里既有 Isabelle 的默认结构又有 concept 的 mark 时，不撞的 indexed notation 与词形记号读默认结构，撞了的读 mark，不出声：
  `lemma (in Group.group) fixes M :: "'a Concept_Alg.group" (structure) shows "inv x ⊗ x = 𝟭"` 读成 `mult G (m_inv G x) x = monoid.one (group.monoid M)`；
  要看撞了的符号归谁，用 `print_concept_notations` 或写下标（第 14 节第 47 条）。

## 3. 表

### 3.1 static notation table

- 每个 concept 一张，含符号与名字。theory 的数据存每个 concept 的各部分；表在用时算出并缓存，数据的值不变时有效。
  祖先后来声明的符号与名字因此进已有的后代的表（除非被挡住）。
- entry 把一个符号或名字（连同它的类型）对应到一个项，项以 `\<S>` 为唯一的自由变量，用 concept 的等式加 βη 规范化：
  由 projection 的定义式读出的等式在每个 view 上都用，映射的 field 的等式只用在 header 里带名字的 view 上（`Concept_Type.concept_equation_conv`）。
  不用实例的等式，所以 entry 里不出现实例给的值；实例上的 view 只化成下层的写法（view 上层的写法 `group_hom.GA (gp.h (gp.of2 K L))` 化成 `gp.G (gp.of2 K L)`）。
  （目的作者 2026-11-14 批：被映射的 field 指向 major 的 field；只用这一组是 D 区自决。
  由 projection 的定义式读出的等式原先只用在 view 没有 source 的地方；类型层改成处处先用它，`contrib/concept` f5b6714，
  `CONCEPT_DESIGN_T_TYPE_LAYER.md` 8.2，作者 2026-12-26「可以，费用 8 照改」。）
  这些等式的左边里直接套在结构变量上的都是 header 里带名字的 view 的 projection，所以 3.2 的第 1、2 类复合 major chain 上的 projection 不产生可化之处，只做 βη。
  例：`nb` 有 field `stuff`、`plus2`，`nm` 有 field `elems`、`mul`，`mul` 带符号 `⊙`；`concept 'a nr = "'a nb" + add: "'a nm" where elems = stuff  mul = plus2`：
  nr 的块里 `x ⊙ y` 读成 `plus2 x y`，`plus2 x y` 印成 `x ⊙ y`。
  映射到 λ 项的也一样：`nrel` 的 field `rel` 带符号 `⊲`，`concept 'a nw = "'a nb" + r: "'a nrel" where rel = "λx y. plus2 x y = y"`：
  nw 的块里 `x ⊲ y` 读成 `plus2 x y = y`，`plus2 x y = y` 照 8.3 印成 `x ⊲ y`。
  mark 与下标里写出的结构照用户的文本用（5.5），不经这一步：`x ⊙⇘nr.add \<S>⇙ y` 仍是 `nm.mul (nr.add \<S>) x y`。
  每条 entry 记着它的类别与声明它的 concept；concept 自己声明的 entry 另记着身份、build position 与它取代的 entry 的集合。
- 符号连同它的类型比：同一个符号、类型不同的 entry 并存，由类型挑。
  名字按名字比，一个名字一条；只有不由命令写下的冲突（3.7）会让一张表里同一个名字有两条。类型自带的那一条不在任何表里。
- field 的 mixfix 只进表、不挂到 selector 上；所以 concept 自己的符号（`⊗`）在没有 implicit structure 提供的地方没有意思。

### 3.2 一个 concept 的 static notation table 里有什么

1. major parent P 的整张表：C 有自己的类型时复合上 `C.P \<S>`（group 的 `*` 是 `monoid.mult (group.monoid \<S>)`）；C 是 refinement 时就是 P 的表，取 header 写的类型参数。
2. header 里整条是 `D (V \<S>)` 的假设（`V` 是一串 major chain 上的 projection，可以为空）：D 的表复合上 `V \<S>`。
   例：comm_group 的 `cm: "comm_monoid \<S>"` 读成 `comm_monoid (group.monoid \<S>)`。
3. header 里带名字的 view，从左到右：它的 concept 的 static notation table 复合上 `C.q \<S>`，只并符号；名字 `q` 自己是 C 的一个名字（`q ↦ C.q \<S>`）。
4. header 里整条是 `D K`、`K` 不是 `V \<S>` 的假设，按书写的先后：D 的表复合上检查过的 `K`，只并符号。
5. 自己的声明：field（名字；带 mixfix 的另给符号；只有拥有类型的 concept 有 field）、view 的名字、
   块里的 definition 与 abbreviation（带不带 mixfix 都算，含包生成的常量）、块里的 `notation`、nested concept instance 的名字。
- 第 1、2 类说的是 `\<S>` 本身，符号与名字都带。名字只经第 1、2、5 类进来
  （第 4 类若带名字，`carrier` 会有 `'a set` 与 `'a set set` 两条；它的名字写 `carrier⇘quotient N⇙`）。
- 别的都不进表：nested concept instance 的 concept 的符号与名字（带不带参数都一样，3.6）；拆出来的 fact；合取里面的（`c: "comm_monoid \<S> ∧ finite carrier"` 什么都不带）；假设里面的前提；关系 fact（`\<S>.normal N`）。
- header 的一条假设是合取、某个合取支整个是"concept 谓词作用到一个 structure term"时：照旧不给 notation，flex mode 下印 warning，strict mode 下报错，
  提示单独写成一条假设（12.3）。

### 3.3 一个符号或名字得到哪个 entry

1. 拥有类型的 concept 自己的 entry 覆盖它本来会拿到的另一条 entry（名字是同一个名字；符号是同一个符号、同一个类型），只对它自己的类型。
   refinement 只能新增符号（连同它的类型）或名字（3.7）。
   例：`concept 'a M = "'a group" + act :: "nat ⇒ 'a ⇒ 'a" (infixl "*" 70)`：`x * y`（`x :: 'a`）是群的运算，`n * y`（`n :: nat`）是 `act`。
2. 第 1、2 类：设 T0 是 major parent 的 structure term 的类型、O 是它的 owner concept。O 建好的表有符号或名字 `k` 时，从上面的类型来的 `k` 都被挡住，不论类型。
   否则每个有 `k` 的第 1、2 类都贡献；项相同的算一条；项不同时都留着，用到时报歧义。第 1 类与第 2 类之间不排先后。
   - 符号：同一个符号、同一个类型上项不同的两条都对得上出现处的类型时报歧义；类型不同的两条不算同一个，照 5.6 取最具体的。
   - 名字：一张表里同一个名字的两条从不按具体程度排，一个的类型严格包含另一个时也不排；两条都对得上出现处的类型时报歧义，只有一条对得上时读那一条。
   - 例：comm_monoid 与 group 各声明 `finprod`：comm_group 的 `finprod` 是 `group.finprod \<S>`（group 是 owner concept），与声明的先后无关。
   - 例：`fg_comm_group` 的 major parent `fg_group` 与 header 假设 `comm_monoid \<S>` 各有 `rank`：用到 `rank` 时报歧义。
3. 第 3、4 类只补表里还没有的：表里已有同一个符号、同一个类型的 entry 时不补，先并的胜；次序是 header 里带名字的 view、说别的结构的假设，各按自己的次序（从左到右、书写的先后）。
   例：ring 的 `*` 是乘法，view `add` 的 `*` 补不进来；加法写 `x *⇘add⇙ y`，或块里另给 `+`。
   例：`assumes q1: "group (quotient N)" and q2: "group (quotient M)"`：`A * B` 读成 q1 的陪集乘法。
   concept 自己声明的 entry 也算已有的，拥有类型的 concept 与 refinement 都一样：这两类说的是别的结构，`\<S>` 自己的 entry 在它们之前。
4. 符号或名字相同、项也相同的只留一条。
5. 任何合并都不印 warning；交互模式下在上下文开始带着新的 implicit structure 的命令处打印符号列表（8.7）。12.5 的两种 warning 不在此列。
6. 第 4 类的后果：块里可以同时有元素上的 `*` 与集合上的 `*`；元素的类型没被别处定下的 `x * y` 有三个候选，要写类型或 `x ∈ carrier`。
7. 被永久遮住的 entry 可以作为优化去掉；因为冲突留着的不去掉。

### 3.4 view 的 field 与 view

- 每张表含全部祖先的 entry，所以取一个 view 的 concept 的 static notation table 就拿到它整条祖先链的符号；没有新的机制。
  例：ordered_ring 的 view `oadd` 的序写 `le⇘ord⇘oadd⇙⇙`。

### 3.5 实例的表

- 在自己的 instance context 里定义过东西（definition、abbreviation、`notation`）的实例有一张表，按需创建，
  entry 以 ambient structure 与 `for` 的变量为参数（`foo ↦ group.sub.foo ?S ?H`），它的项也照 3.1 规范化。
- 它用在形状对得上的 structure term 上（头是这个实例的常量）：按写出来、复合 projection 之后的 structure term 的形状查，不看类型推断，不看任何 fact。
- 实例的表只添新的：instance context 里不能把结构的类型上已有意思的符号（连同它的类型）或名字绑到别的项。
  这只在实例声明时查；concept 后来声明同一个符号或名字时不查，撞了在用到处报歧义、写长名。
- 实例的 entry 添在这个结构原有的 entry 上（来自 mark 指名的 concept、来自 implicit structure、或按类型读），不排在前面，也不漏掉；两个不同的项是歧义。
  实例的表的 entry 从不与别的表的 entry 按具体程度排。读入与打印共用一个函数。
- 挂在同一个常量上的几张实例的表（family 里不定义常量的成员，如 `int.comm_monoid` 用 `int.monoid`）：
  在 instance context 里按这个上下文的 lookup chain（自己的在前）试，第一张有这个符号或名字的胜出；
  instance context 之外两张给出不同的项时，用到处报歧义，写全名。
- instance context 之外，`index` 写全名 `group.sub.index G K`、`index⇘group.sub G K⇙`，或在 `group.sub G K` 是 implicit structure 的地方裸写。

### 3.6 nested concept instance、`use_concept` 与表

- nested concept instance 只把它的名字写进所在 concept 的表（3.2 第 5 类），带不带参数都一样；它的 concept 的符号与名字都不进这张表。
  global concept instance（`int.group`）不加 entry。声明一个实例因此不改变任何已有文本的读法。
- 实例上的运算的写法，都是已有的：
  写下标（`x *⇘opp⇙ y`、`carrier⇘opp⇙`、`x *⇘sub H⇙ y`；5.3）；
  写点名它的 mark（第 4 节），只对 ambient structure 在那个类型上没有的符号与名字有用：两者都有的裸写报歧义（4.7 的例外（二）），注解里除外；
  在它的 instance context 里写，那里先读实例的、再读 ambient structure 的（4.7 第 5 条，4.7 的例外照用）。
- 要在 C 的块里不写下标地用实例的某一个符号，在 C 的块里给它一行 `notation`（2.9），如 `notation "(*⇘pw⇙)" (infixl "*" 70)`：
  这是 C 自己的声明，照 3.3 第 1 条与 3.7 的声明处的检查；实例的 concept 后来添的符号不跟着来。
- Isabelle 也是这样：`sublocale`、`interpretation` 把参数换成别的项时不带来 mixfix；HOL-Algebra 的 `units_of G` 上的运算写下标。
- 导入不往表里加 entry（第 0 节）。
- （Fable agent 2026-12-29 定，`concept_D_open_items_2026-12-15/fable/class5_evaluation.md`；它撤掉作者 2026-11-14 就块里的 `import_concept` 定的并表，
  也就是 2026-12-18 起随实例的声明自动并表的原第 5 类（现在的第 5 类是原先的第 6 类）。作者 2026-12-29 15:45:27 UTC「同意取消第 5 类，签代价」。）
- `use_concept K: "C t"` 自己不给 notation；它的语句里写了 mark 时，mark 管这条语句、它的证明，以及它后面直到证明块结束的证明文本。

### 3.7 一个 concept 的类型上一个符号（连同类型）或名字一个意思

- 重叠：两个 entry 当作结构的函数来比（名字比结构的类型，符号比"结构的类型 ⇒ entry 的类型"），类型变量错开之后能合一。
- 一个符号（连同类型）或名字一个意思，说的是读的时候：一张建好的表（含继承来的 entry）、一次读法碰到两个意思就报歧义。
  命令写下的绑定还要守下面三条，违反的命令被拒绝（声明处的检查）；建好的表经继承或 theory 合并仍可能违反它们，见"不由命令写下的冲突"：
  1. refinement 不把它拿到的符号（连同它的类型）或名字绑到别的项；
     对符号，不声明这样的 entry：它的类型在某个结构上等于拿到的类型或是它的实例，而项不同（变相的覆盖）。
     怎样比：在这个 refinement 自己的结构上比；两边共用的类型参数可以取任何类型；拿到的那条 entry 自己的类型变量可以实例化；
     新 entry 自己的类型变量固定不动，类型参数也不取含有它们的类型。
     例：`'a group` 上的 refinement 声明 `*` 于 `nat ⇒ nat ⇒ nat`，拒绝；
     `'b ⇒ 'a ⇒ 'a`（标量作用）、`'a set ⇒ 'a set ⇒ 'a set`、`'b list ⇒ 'b list ⇒ 'b list` 可以。
  2. 同一个类型上的两个 concept，在 entry 重叠处不把一个符号或名字绑到不同的项
     （`nat monoid` 上的 refinement natm 与 `int monoid` 上的 refinement intm：`(in natm) half` 与 `(in intm) half` 并存；`(in natm) units` 对 `(in monoid) units`，拒绝）。
  3. 实例的表不把结构的类型上已有意思的符号或名字绑到别的项（3.5）。
- 拥有类型的 concept 可以覆盖上面的类型来的符号或名字，只对自己的类型。一个符号或名字在 concept 的类型上的意思：
  owner concept 有这个符号或名字（不论类型）时是它的 entry，否则是 refinement 们一致的 entry。concept 之间的 entailment（`concept_entailment`，B 区文件）不在 refinement 之间产生先后。
  被覆盖的祖先的常量写 `k⇘C K⇙`（`C` 是声明它的那个祖先，如 `pow⇘monoid G⇙`）、写点名那个祖先的 mark、或写长名，打印也照此（`finprod⇘monoid G⇙`）；
  只有被同一个 concept 在后来的 theory 里取代的 entry 才要写带 theory 的全名。
- 符号与名字属于 concept，不属于类型：comm_group 自己的符号与名字只在 comm_group 与它的后代的块里、以及标为它们的结构上能裸写。
- D 区提供一个声明处的检查函数，A 区与 C 区的命令在每处写下一条绑定时调它
  （块里与 `(in C)` 的 definition、abbreviation，含包生成的常量；块里的 `notation`；
  nested concept instance 的名字，在定义了实例的常量之后查、查过当场写进表，与块里的 definition 一样；instance context 里的同类声明）；
  违反不变式的命令被拒绝。
  - nested concept instance 的声明自己的文本里，常量定义之后读的部分（`rewrites`、`shows`、它们上面的 attribute、证明）读短名就是新实例，与块里此后的文本一样；
    常量定义之前读的部分（`for`、`if` 的命题、`where`、`= t`）照声明之前的读法；`if` 上的 attribute 到证明之后才求值，它的参数里短名是新实例。证明失败或 `oops` 时这条命令对 theory 的改动整个丢掉，表里这一项随常量一起消失。
    两条命令的写法里，短名从 `concept_instance` 结束起就在表里（第 14 节第 122 条）。
    （Fable agent 2026-12-30 定，`concept_D_open_items_2026-12-15/fable/nested_instance_name_timing.md`，起因是 B5 的 CONCEPT_INSTANCE_RULE_SWITCH_PLAN.md 2.10；
    作者 2026-12-31 11:47:03 UTC「准许并签」。）
  - 它比三样：同一个类型上别的 concept 自己的声明；这个 refinement 拿到的 entry；会因这条声明多拿到一条、自己又声明过这个符号或名字的别的 refinement。
    同一个类型上不相干的另一个 concept，只是经它的 header 从别的类型拿到、自己没有声明的 entry 不比（第一样与第三样都不算它）；那样的冲突在用到处报。
    例：`cm` 是 `'a monoid` 上的 refinement、声明了 `k`；`both = "'a group" + assumes "cm (group.monoid \<S>)"`；`'a group` 上不相干的 `r2` 也声明 `k`：
    不论先后都接受，`k⇘G⇙` 报歧义。
  - 一个 refinement"拿到的"，指它在自己的类型参数上、能进它的表的 entry，不论经哪条路来（major parent、view、header 的假设）；新 entry 自己的类型变量不实例化。
    说别的结构的假设只补表里还没有的（3.3 第 3 条）：它自己已经声明的 entry 算已有的，与之同一个符号、同一个类型的 entry 经这样的假设拿不到。
    所以别的 concept 的声明经这样的假设落到它已经声明的同一个符号、同一个类型上，不拒绝（第 14 节第 50 条）。
  - instance context 里声明的符号与名字与按类型读在实例的结构的类型上给出的候选比。
  - header 的 field 与 view 的名字不调它：经它们带来的冲突是不由命令写下的冲突，在用到处报（下一条）。
- 不由命令写下的冲突（经 major parent、说 `\<S>` 的假设、header 里带名字的 view 带进来的 entry 之间的，或 theory 合并之后才出现的）
  不在声明时拒绝；一次读法碰到两个意思的地方报歧义，只碰到一个意思的读法不受影响。
- refinement 自己声明的 entry 与它拿到的不同的 entry 落在同一个符号、同一个类型上（名字：同一个名字上；第 1 节）时
  （两条声明在互不导入的两支 theory 里，合并之后才相遇），
  它的表里只留它自己的：它的块里与点名它的 mark 下读它自己的；
  按类型读、或一条 implicit structure 的几个 concept 一起读时，拿到的那一条还在一起读的另一个 concept 的表里，两条都是候选（5.2、5.4）；
  它只经这个 refinement 自己的 header 的假设来时，按类型读不报歧义：owner concept 没有这个符号或名字（不论类型）时悄悄读成它自己的，
  有时照 5.4 只读 owner concept 的（第 14 节第 50 条）。
- 同一个 concept 在同一个 theory 里把同一个名字声明两次：报错。header 的 field 或 view 与继承的名字同名：A 区报错。
- 后果：一个类型的名字空间里也包括包生成的常量；上游后来给拥有类型的 concept 加了名字、而下游共用类型的 concept 已有同名的定义时，下游报错。
- 声明处的检查的时间：随 theory 里各 concept 自己声明的 entry 的总数线性地涨；量过的数见第 14 节第 48 条。

### 3.8 取代与 theory 合并

- D 区的 theory 的数据都存成"合并就是取并集"：overloaded symbol registry 逐个符号（original constant 与被 displace 的 indexed 常量取并，生效的 production 留左边）；
  overloaded name table 取并；每个 concept 的各部分，每个 concept、每个符号（连同它的类型）或名字一份声明的记录。
- 只有声明一个 entry 的那个 concept 自己能取代它：把同一个符号、同一个类型（名字：同一个名字）再绑一次。
  新 entry 记下它取代的、此时还活着的 entry：同一个 concept 的、同一个符号与类型（名字：同一个名字）的；
  一个 entry 活着，当且仅当没有存下的 entry 把它列为被取代的。
- 一支 theory 取代了、另一支还带着旧的：合并后读新的。两支各自取代：合并后两个都活着，读到这个符号或名字的地方照 3.3 第 2 条办，直到再声明一次。
- 符号在同一个 theory 里再绑是允许的；名字不允许（3.7）。
- 实例的表同样按部分存，同样有身份与取代。printing table、存 mark 的槽、placeholder table 与各种缓存不是 theory 的数据。
- 两个索引按需算并缓存："符号或名字 ↦ 表里有它的 concept"、"concept 的类型 ↦ 这个类型上的 concept"。
- 这些缓存的做法（`contrib/concept` 958d0f2）：每个缓存是 `Theory_Cache` 的一个实例，包着 Pure 的 `Generation_Cache`；
  一个值在算出它的那份 theory 的数据没变（`pointer_eq`）时有效；缓存分两代，在老的一代里被查到的值抄进新的一代，没人再查的值换两次代后丢掉。
  上限是调出来的数（一代能存进的值的个数）：按 concept、owner、符号或名字存的三张表 2048，整个 theory 一份的两个值（每个 original constant 属于哪些符号、printing table）16。
  合并 theory 时第二支没有新东西就留第一支的数据原样，菱形的 import 因此不重算。

## 4. mark 与一个位置上的 implicit structure 列表

### 4.1 一个 mark 说什么

- 一个 mark 给出 structure term `K` 与读它用的 concept `C`，两种写法：
  - `"K" :: "T"`：`T` 写出来的类型名指哪个 concept 就用哪个；refinement 的名字是类型缩写，`"M" :: "'a div_monoid"` 用 div_monoid 的表；
    `T` 里可以写 `_`；用户自己的 `type_synonym` 按展开后的类型的 owner concept。
  - `C K`：等于 `"K" :: "_ C"`。
- mark 只给出写出来的那个 concept 的符号与名字，知道 `K` 的什么事实都不算。例：`divides` 是 commutative_ring 有、ring 没有的名字，
  `structure "poly_ring" :: "(nat ⇒ 'a) ring"` 之后 `poly_ring` 不给 `divides`，写 `:: "(nat ⇒ 'a) commutative_ring"` 才给；语句因此被拒绝时报错后面说出来（9.5）。
- 这两种写法里，`T` 的头（展开用户自己的 `type_synonym` 之后）不是 concept 的类型时报错：`"K" :: "_"`、没写类型、`'a group set` 都在其内。
  其余没定下的类型照 Isabelle 的常规变成类型变量。变量上写的 `(structure)` 带着非 concept 的类型时不是 mark，照 2.11。
- mark 与语句的命题在同一次检查里检查，不先单独检查。mark 的结构里上下文绑定了项的变量按那个项读（5.1）。
- 标记一个商群不使它的 ambient structure 成为 implicit structure。
- 带 mark 的假设作为假设，与没有 mark 的假设一样由 B 区处理；作 mark 是另一件事。

### 4.2 语句头上

- `fixes G :: T (structure)`：固定 `G` 并标记 `"G" :: "T"`；必须写类型（`T` 不是 concept 的类型时照 2.11）。
- `structure "K" :: "T" and …`：只标记，不是假设。`context fixes G structure "G" :: "_ group" begin` 可以写。
- 语句里的每个 structure 后面可写 `(is ?X)`：一个 schematic variable，不是 pattern；写别的是 outer syntax 自己的语法错误。
  - 语句头里 `?X` 不是 term binding：从这个子句起，后面解析出的项与命题里的每个 `?X` 在检查之前换成这里解析出的 `K :: T`，
    同一子句里后面的 structure、后面的 element、结论（`shows`、`obtains`）都换，`(is …)` pattern 不换。
    整条语句照旧只检查一次，等于把 K 写在每个 `?X` 处（4.1 不变）。
  - 换到同一个变量在语句里再被绑定为止，与语句的 `abbrevs`（abbrevs_element）同一个作用域：后面的 structure `(is ?X)`、`abbrevs ?X = "t"` 从它那里起接替。
    后面的 `assumes`、`defines` 的 `(is …)` pattern 用到 `?X` 时，那个 element 的命题仍换，从下一个 element 起（结论在内）不换；
    那里 `?X` 照 Isabelle 读没有 structure 子句的语句里 pattern 的变量：element 生效时绑到 pattern 匹配到的项，写在结构里（下标）时是类型未知的部分，按类型读。
    结论的 `(is …)` pattern 在语句里不结束什么，只在证明里绑定。
    例：`lemma fixes G H :: "'a mg" structure "G" :: "'a mg" (is ?X) assumes "H = H" (is "_ = ?X") shows "?X = H"` 的结论是 `H = H`，证明里 `?X` 是 `H`。
    （Fable agent 2026-12-22 受作者委托定，`concept_D_open_items_2026-12-15/fable/structure_is_scope.md`；文字由 D 区照作者 2026-12-22 08:58:52 UTC 的分工自定。）
  - 证明里 `?X` 绑到检查过的 mark 的结构 K（插了 projection 时是 projection 下的项），读法照 5.1 的那一步；
    语句里后面又绑定了同一个变量时，证明里是最后那个，与语句从那里起读的一样。
  - 不收的地方同 `assumes (is …)`：`context` 的声明报 Isabelle 的 "Illegal term bindings in context element"；locale 先拒 mark 本身，concept 的 header 没有 structure 子句。
    K 检查后仍含 schematic variable 时，在 activate 时报 Isabelle 的 "Unbound schematic variable"。
  - 命令的括号不收 `(is …)`。
  （作者 2026-12-18 07:32 UTC 立项；Fable agent 2026-12-18 定做法，`concept_D_open_items_2026-12-15/fable/structure_is.md`。
  代价已接受，见第 14 节第 86 至 93 条。）
- `assumes "C K" (structure)`：标记加一条普通的假设；与 `assumes "C K ⟦structure⟧"` 同义，两种都留。
- 这几处的命题后面能接 `(structure)`，与在那里写 `⟦structure⟧` 同义：语句头的命题（`assumes`、`shows "C K" (structure)`）、短格式的结论与 `if`、
  证明命令的命题、`concept_instance … if`、命令自己的 `if` 前提（多个 clause 的命令的每条 clause 的、`definition` 的、`axiomatization` 的）；
  命题不是 `C K`、也不照 5.10 读成 `C e` 时报错。
  - clause 的 `if` 前提上的只管那条 clause（4.8）；`definition` 与 `axiomatization` 的与写在引号里的一样管整条语句（4.4）。
  - `if` 前提后面不收 `(is …)`，Isabelle 原来就不收。
  - `where` 的值、`rewrites` 等式、规则的 `abbrevs` 的右边（4.8）后面不收，写了是命令自己的语法错误；那里用 4.4 的括号。
    clause 的结论与等式后面也不收，同样是语法错误；那里把 mark 写在引号里。
  （clause 的 `if` 前提：作者 2026-12-20 14:04:17 UTC 就 `inductive` 定。别的多个 clause 的命令、`definition`、`axiomatization`：Fable agent 2026-12-20 受作者委托定，
  `concept_D_open_items_2026-12-15/fable/clause_marks.md`。写进设计：作者 2026-12-21 14:15:56 UTC「批准」。）
- 在 parse translation 里对项的一个片段单独做一次检查的工具（Simpl 造 guard、Clean 的 cartouche）看不见这条语句里写在片段之外的 mark；
  上下文带着的照常看得见。片段里只由这些 mark 提供的 concept 自己的符号报错，借用的 stock 符号与名字不出声（第 14 节第 51 条）。
  读搜索的 term pattern 时见 5.11 第 9 条。

### 4.3 写在项里面的

- `k⇘C K⇙`（2.3）：`K` 约束到 `C` 的类型；某张表里有个名字恰与 `C` 的谓词同名时，把 `C K` 按那个名字读也作一个候选，由类型定。
- `C K ⟦structure⟧`：命题照旧是命题，同时标记 `C K`。`lemma "group M ⟦structure⟧ ⟹ f x"` 等于 `lemma structure "M" :: "_ group" shows "group M ⟹ f x"`，
  证明的体里也有这个 mark。
  - `⟦structure⟧` 比各个连接词结合得紧，管它前面那个应用（`group M ⟦structure⟧ ⟶ P`）。
  - 范围是 structure term 里的变量还有意义的最大的范围：没有被绑定的变量时是整条语句，`lemma` 一族与证明里的语句还包括它的证明的体；
    有被绑定的变量时是最靠里那个 binder 的体，不进证明的体。
  - 直接套在一起的 binder 算一个 binder（`⋀G H.`、`∀x. ∃y.`，写了类型的也是）：范围是这一串最里面的那个体。
  - 多个 clause 的命令里，一条 clause（结论连同它的 `if` 前提）对写在它里面的 mark 是一条单独的语句，与 header 的一条命题、`concept_instance` 的一个值一样（4.6、4.8）：
    没有被写出来的 binder 限住的 mark 的范围是这条 clause，不管别的 clause。
    structure term 里的变量是这条 clause 封闭的、命令的 `for` 固定的、上下文固定的，或者 structure term 里没有变量（`int.group`），都一样。
    多个 clause 的命令指经 `Specification.read_multi_specs` 或 `check_multi_specs` 读 clause 的命令，clause 之间用 `|` 隔开：
    `inductive`、`coinductive`、`inductive_set`、`coinductive_set`、`fun`、`function`、`primrec`、`primcorec`、`nominal_primrec`、`fixrec`，与 AFP 里经它读的工具。
    （作者 2026-12-20 14:04:17 UTC 就 `inductive` 与 `coinductive` 定；其余的命令：Fable agent 2026-12-20 受作者委托定。写进设计：作者 2026-12-21 14:15:56 UTC「批准」。）
  - `fun` 与 `inductive` 给每条 clause 加的封闭（A 区给 header 的假设加的同样，第 6 节）不定先后：
    说到封闭所绑住的变量的 mark 在这条 clause 里不算被 binder 限住的 mark，与这条 clause 的其余 mark 同一级、按书写的先后（4.7 第 3 级）。
    `obtains` 与 `consider` 给每个分支的变量加的量词照封闭处理（这两种量词形状相同、都不带位置，读入时分不开），范围由它定：
    说到分支的变量的 mark 只管那个分支，先后同上；不说到分支的变量的仍管整条语句（分支不是单独的语句）。
    否则谁胜出要看 Isabelle 封闭变量的次序、哪些变量是在 clause 之外固定的（`for`、上下文）、命令是固定变量还是加量词（`obtain` 固定，`consider` 加量词）；
    这些用户看不见，或不写在 clause 里。
    例（`R :: 'a group ⇒ 'a group ⇒ 'a ⇒ bool`，下同）：
    `inductive R for G where "group G ⟦structure⟧ ⟹ group H ⟦structure⟧ ⟹ R G H (x * y)"` 里 `*` 是 `G` 的，
    与不写 `for G` 时、与写成 `lemma` 时相同；要 `H` 的写 `x *⇘H⇙ y`、写注解，或把 binder 写出来。
    例：`lemma fixes G :: "'a group" (structure) obtains H :: "'a group" where "group H ⟦structure⟧" and "(x::'a) * y = z"` 里 `*` 是 `G` 的，
    与 `fixes G … (structure) and H … shows "group H ⟦structure⟧ ⟹ (x::'a) * y = z"` 相同；
    `shows "⋀H :: 'a group. group H ⟦structure⟧ ⟹ (x::'a) * y = z"` 里是 `H` 的。
    （封闭与分支的量词只定范围、不定先后：Fable agent 2026-12-15 受作者委托定。）
    封闭不是用户写的，所以它不与 clause 里写出来的 binder 算在一起，写在 clause 最前面的也一样：
    clause 自己的 mark 的范围是整条 clause，写在 clause 里的 binder 上的类型也在内；clause 与写成 `lemma` 的同一段文本读得一样（4.8）。
    例：`inductive R where "⋀H. group G ⟦structure⟧ ⟹ group H ⟦structure⟧ ⟹ R G H (x * y)"` 里，`G` 的 mark 的范围是整条 clause，
    `H` 的 mark 的范围是写出来的 `⋀H.` 的体，是第 1 级（4.7），在前，`*` 是 `H` 的；写成 `lemma` 时 `G` 的 mark 管整条语句，`*` 也是 `H` 的。
    （封闭自成一串：Fable agent 2026-12-14 受作者委托定。）
  - 范围在 stage −200 按读出的 structure term 定，每个还没定的候选都算：只要有一个候选的 structure term 提到被绑定的变量，就照它定。
    例：要管整条语句就写 `comm_group (quotient⇘G⇙ N) ⟦structure⟧`。
  - 在 concept 的 header 里，"整条语句"是它所在的那一条命题或那一个 `where` 的右边；
    一个假设名下有几条命题时，只是写着它的那一条（第 6 节）。
  - 在 `concept_instance` 里，写在 `where` 的一个值（`= t` 的 `t` 与 `others = t` 也算）里面的 mark 的"整条语句"是这个值（4.6）。
    （Fable agent 2026-12-15 受作者委托定。）
- 注解 `t ⟦structure: C K⟧`：只标记，不加前提；只管 `t`，处处如此，没有特例；不进任何证明的上下文。
  优先级同 `t :: T`（`(A ⟹ B) ⟦structure: m⟧` 才挂在整条上）。在 `t` 里它与被 binder 限住的 mark 同一级；4.7 的例外（二）不管它。第一版只读不印。
- 一个 mark 不能写在另一个 mark 的 structure term 里（报错）；注解可以，读 structure term 时当场读。

### 4.4 命令的括号

- 没有语句头的命令（`fun`、`definition`、`inductive`、`term` 等）用括号 `(structure "K" :: "T" and …)`：有 `where` 的写在第一个 `where` 之后；
  没有的写在命令名之后，带 `(in C)` 时在它之前。只标记。
  例：`fun f :: "…" where (structure "G" :: "'a group") "f G x = x * x"`；`term (structure "G" :: "'a group") "(x::'a) * y"`。
- 括号是多个 clause 的命令里唯一管得到几条 clause 的写法（4.8）；保留（作者 2026-12-20 14:04:17 UTC：「先按你建议来」）。
- 写错位置、写两处：由命令自己的 parser 拒绝，不另设文句；`lemma` 一族不接受括号。
- 括号里的名字指括号所在处的变量，项里的 binder 不截走它。
- 括号里的 mark 在命令自己读的项里与语句自己的、clause 自己的 mark 同一级（4.7 第 2 级），不分先后；
  读出的 structure term 里的变量被 `fun`、`inductive` 给 clause 加的封闭绑住的，范围是那条 clause，级不因此变（4.3）。
- 括号里的 mark 自己的 structure term 也按括号里写的先后读，每条 clause 都一样：只用括号里写在它前面的 mark 与上下文给的（5.5）。
  读出的结果与报的错，都与在每条 clause 里把括号里的每个 mark 各读一次相同。
  一个 mark 的读法可能用到括号里写在前面的、说到 clause 的变量的 mark 时，它每条 clause 读一次；
  其中读出的 structure term 不说到 clause 的变量的，仍管整条命令、进命令开的证明。
- 例（`R` 的类型同 4.3 的例）：`inductive R for G where (structure "G" :: "'a group" and "H" :: "'a group") "R G H (x * y)"` 里 `*` 是 `G` 的；
  `G` 由 `for` 固定、由上下文固定、或与 `H` 一样由 clause 封闭时都一样。（这几条：Fable agent 2026-12-15 受作者委托定。）
- 命令开证明时，读出的 structure term 的变量在证明里都已固定的括号成为外层语句的 mark（排在别的外层的 mark 之前）；其余的不进证明；证明结束后什么都不留。
- theory 层的 `notepad`：括号里的变量没有固定时报错（与 `context … begin` 同一句）。
- 在全新的 theory 上下文里读项的三个命令不收括号（写了报错），各自能用的 mark 不同：
  - `axiomatization`：写在项里的管整条语句的 mark 管每条前提与结论；`if` 前提后面的 `(structure)` 同样（4.2）；
  - HOL 的 `specification`：每个命题单独读，一个 mark 只管它自己的命题，够不到命令开的证明；
  - `sublocale A ⊆ …`：只能用被 binder 限住的 mark 与注解。
- 抄了读语句代码的 AFP 工具（AOT 等）里，引号里的 mark 只管那条语句，structure 子句抛 `Match`；
  开着 `pattern_aliases` 时，被括号套住的等式里的 `=:` 留着，`fun` 拒绝这条等式，绕法是在右边写注解 `t ⟦structure: C K⟧` 或写下标（第 14 节第 55 条）。

### 4.5 证明里

- 证明里只有写出来的 mark 添 implicit structure：调整不带 mark 的语句的顺序不改变读法，后写的 mark 也从不改变证明块里已经读过的文本；
  挪动一条带 mark 的 `assume` 可以改变读法。
  同一个证明块里的 mark 同一级、不分先后：两个同类型的 mark 都提供的裸符号报歧义，要写下标；
  正在读的语句自己的管整条语句的 mark 排在它们之前（4.7 第 2、3 级）：`assume "group G" (structure)` 之后 `have "group H ⟦structure⟧ ⟹ x * y = y * x"` 里 `*` 是 `H` 的。
  标准的写法是 `assume "group G" (structure)`，与 `assume "group G ⟦structure⟧"` 同义；`fix M assume "group M ⟦structure⟧"` 可写：
  这条 `assume` 里 `M` 还没有声明类型（5.5），做完之后有了。
- `fix`、`obtain`、`define` 的变量上可以写 `x :: T (structure)`（必须带类型），在命令做完时生效：不管 `obtain` 自己的 `where` 子句，不管 `define` 自己的等式；
  要管 `where` 子句写 `obtain G where "group G" (structure) and …`。
  - 变量取它的 mark 检查出的类型，此后是声明的变量（5.5）。
    `fix` 的 `T` 里没写的部分在这条命令里没有别的文本来定，照 Isabelle 的常规成为新的类型变量（4.1）：
    `fix S :: "_ magma" (structure)` 与 `fix S :: "'a magma" (structure)`（`'a` 是新的）相同，
    与不带 `(structure)` 的 `fix S :: "_ magma"` 不同（那里 `S` 到下一条声明它的语句才有整个类型）。
    后面的文本要 `S` 是别的类型时报 Isabelle 的类型错误（"Type unification failed"）；`nat` 上的借用符号照 5.6 不是 `S` 的。要 `S` 在 `nat` 上，把类型写全。
    `obtain`、`define` 的变量在命令自己的语句里已有整个类型，mark 的类型与它相同（第 14 节第 98 条）。
    （Fable agent 2026-12-21 受作者委托定；实现：contrib/concept 5e3168c，概念树 b1904b7。写进设计：作者 2026-12-22 01:07:51 UTC「批准」。）
- `have`、`show` 的 mark 管这条语句与它自己的证明；`obtain`、`define` 的 mark 管它后面的证明文本；
  `assume … for K`、`obtain … for K` 里说到 `for` 的变量的 mark 不往后带；`consider` 的各个分支不往后带。
- `consider` 的分支里说到分支的变量的 mark 照 4.3：只管那个分支，排在当前证明块里已写下的 mark 之后（4.7 第 3 级），
  先后与 `obtain H where …`、`have … for H` 的相同。
- 证明里语句的 `for`、`consider` 的变量上写 concept 的类型的 `(structure)`：报错。
- 不带 mark 的 `assume`、`obtain`、`case`、`note` 与证完的结果不添 implicit structure。

### 4.6 第一版哪里能写

- 长格式的 `lemma`、`theorem`、`corollary`、`proposition`：4.2 与 4.3 的都行。
- 短格式的 `lemma "…" if "…" for x :: T (structure)`：`for` 上的 `(structure)`、结论与 `if` 后面的 `(structure)`、4.3 的都行。
- `context … begin`：同长格式，mark 里的变量要先 `fixes`；`context assumes "group G ⟦structure⟧"` 而没有 `fixes G` 报错。
- concept 的块与 instance context 里的语句：同上，mark 排在块的结构前面。
- `notepad`：4.4 的括号。
- Isar 证明：4.5。
- `fun`、`definition`、`inductive`、`term` 等：4.4 的括号与 4.3 的；`if` 前提后面的 `(structure)`（4.2）。多个 clause 的命令里写在 clause 里的只管那条 clause（4.8）。
- `concept_instance`：
  - 括号照 4.4；`for G :: T (structure)` 与 `fixes` 上的同义；`if g: "C K" (structure)` 与 `if g: "C K ⟦structure⟧"` 同义；
    类型写法 `if G: "'a group" (structure)` 等于 `for G :: "'a group" (structure)` 加 `if G: "group G"`。
  - 没写类型的 `for` 变量在这些 mark 里按没有声明类型的变量读（5.5），它的类型由声明的推断定。
  - 命令的括号与参数上、条件上管整条语句的 mark 管整个声明、类型层逐个再读的 `where` 的值、`rewrites` 等式与命令开的证明；命令结束后没有。
  - 写在 `where` 的值、`rewrites` 等式里的注解只管那一段，不报错。
  - `where` 的每个值（`= t` 的 `t` 与 `others = t` 也算）对写在它里面的 mark 是一条单独的语句，与 header 的 `where` 的右边一样（4.3）：
    没有被绑定的变量的 `C K ⟦structure⟧` 只管这个值，不管别的值、`if`、`rewrites` 等式与命令开的证明；
    声明里有没有没写出的类型（那时值与条件一起推断一次，C 区文件第 4 节）都是这样。（Fable agent 2026-12-15 受作者委托定。）
  - 一个值里的 implicit structure 列表：命令的括号、值自己的 mark、参数上与条件上的 mark 同一级（4.7 第 2 级），不分先后；同类型时裸写共有的符号或名字报歧义。
    值单独读与和条件一起读时这张列表相同；一起读只共用类型推断与 placeholder；值里的 mark 不交回声明的上下文。
  - 要让它管别的部分，写在 `for` 的变量上、`if` 后面，或写在 `where` 之后的括号里；只给另一个值用时在那里再写一次、写注解或写下标。
    以为值里的 mark 管到别处时，那里与没有这个 mark 时一样读：concept 自己的符号报 12.2 的"没有写结构、没有任何候选"那一句，
    借用的 stock 符号读成 Isabelle 的，名字照 2.4 读（与 header 的同一种代价，第 14 节第 61 条）。
  - 声明里写的 mark 不进实例的 instance context：global 的 parameterized concept instance 的参数不因此成为那里的 implicit structure
    （要用就写下标、在语句里写 mark、套一层 `context structure "G" :: "'a group" begin … end`，或写成 nested concept instance）。
- `locale`、`experiment`、`class` 的元素，与 `interpretation`、`global_interpretation`、`sublocale`、`interpret` 的 locale 表达式：
  管整条语句的 mark 报错，不支持（含 `locale L = fixes G :: "'a group" (structure)`）；被 binder 限住的 mark 与注解可用；非 concept 的类型上的 `(structure)` 照 2.11。
  属性单独读的项算一条语句，里面的 mark 可用，只管这个项（作者 2026-12-19 批）。
  例如 `locale`、`experiment` 的 `notes foo = refl[where t = "grp G ⟦structure⟧ ∧ x ⊗ x = x"]` 里 `⊗` 用 `G`，下一个属性不能借用这个 mark。
  这不包括 `where … for G :: "'a grp" (structure)` 的变量上的标注，后者仍报错。
- concept 的 header：第 6 节。
- `obtains` 的变量、每条等式后面的 `for`、`interpretation … for` 上的 `(structure)`：concept 的类型上报错；非 concept 的类型上照 2.11；没写类型报错。
- 不能写的地方一律报错，不会悄悄不起作用：从文本读进来、没有命令从它取 mark 的变量上，concept 的类型上的 `(structure)` 都拒绝
  （如 `inductive … for`、`lemmas … for`、`where … for`、定义的头、固定变量上的 `notation G (structure)`、`write G (structure)`）。

### 4.7 一个位置上的 implicit structure 列表

- 列表里的一条：structure term `K`、一个或几个 concept、出自哪里。写在同一个 structure term 上、concept 的类型有同一个 owner concept 的几个 mark 是一条，
  位置取最靠前的；块的结构，项与 owner concept 都相同时也并进去。structure term 按不计类型的相等比；owner concept 不同的是不同的条。
- 物理上的表只有各 concept 的 static notation table 与实例的表；一个位置的逻辑的表是对这张列表的两级查找，不拼出来。
- 列表分级，靠前的级在先；同一级里不分先后：
  1. 被写出来的 binder 限住、范围盖住这里的 mark（含注解）：范围（直接套在一起的 binder 算一个，4.3）靠里的在前；
     clause 的封闭与 `obtains`、`consider` 的分支的量词不算（4.3）；
  2. 正在读的命令自己的 mark：语句头的、引号里的、命题后面的、`for` 与 `if` 上的、命令的括号；
     多个 clause 的命令里是这条 clause 的与括号的（4.8），别的 clause 里的 mark 不在列表里；
     `concept_instance` 里是括号的、参数与条件上的、正在读的那个值里的（4.6）；被分支的量词限住的 mark 在它的分支里也在这一级（4.3）；
  3. 当前证明块里已写下的 mark；
  4. 外层语句与 `context … begin` 的 mark，靠里的在前；每个外层语句或块自己是一级，它里面的不分先后；
  5. 所在的块的结构：X 的块里是 `(\<S>, X)`；`context int.group` 里是 `(int.group, group)`；
     nested concept instance 的 instance context 里是两级，像里外两层块：实例的 structure term 一级在前，ambient structure 一级在后
     （`context group.sub` 里先是 `(group.sub \<S> H, group)`，后是 `(\<S>, group)`）；ambient structure 的 concept 取自实例声明的 `(in C)`，不看 fact。
- 列表之后：块外是 Isabelle 的默认结构（2.11）；最后是类型自带的那一条（2.4 的例外除外）。
- 靠前的级胜出，不出声。同一级里几条都在出现处的类型上给出这个符号或名字时，裸写的这个符号或名字报几个意思的歧义（12.2），要写结构；从不按书写的先后挑。
  例（`G K :: 'a group`）：`lemma "f 1 = 1" if "group_hom G K f" for G :: "'a group" (structure) and K :: "'a group" (structure)` 两处 `1` 都报歧义，要写 `1⇘K⇙`；
  `K :: 'b group` 时类型分得开，照常读。出路：写结构；只给想作默认的那个标 mark；把公共的结构放到外层（块、`context`、lemma 头），局部的放在语句里（别的结构的 view 或 instance 带来的符号不在此列，见下面的例外）。
  （Fable agent 2026-12-31 定，`concept_D_open_items_2026-12-15/fable/same_type_marks.md`，推翻作者 2026-11-27 的「(a) 跟我们以前讨论的机制一样，左边的胜出」；
  作者 2026-12-31 14:40:13 UTC「签」，14:46:35「反转 1 接受」（证明块的 mark 排到正在读的语句自己的之后），并改为括号与 clause、值自己的 mark 同一级、
  类型相同时报错（Fable 原定把后者排在括号之前），14:49:00「好。准许」。）
- 例外：靠前的级只凭结构本身的意思胜出（一个标了 mark 的结构或块的结构本身，含它的 major view）。
  最近一级取到的意思属于一个结构的其他 view 或 instance（不是那个结构本身，也不是它的 major view；header 提到它，它的符号才跟着进来，如模 `M` 的 field `R` 里的环 `module.R M`；
  view 只带来符号，3.2），而更远的一级另有一个意思也对得上类型时，报几个意思的歧义（12.2），不取近的；远的那个是结构本身的意思、还是另一个结构的其他 view 或 instance 的，都一样。
  两级给出同一个带类型的项时是一个读法，不报。
  例 1：`context ring begin`（块的环 `\<S> :: 'a ring`）里 `lemma "module M ⟦structure⟧ ⟹ a + b = b + a" for M :: "('a, 'm) module" and a b :: 'a`：
  `a + b` 报歧义，写 `a +⇘\<S>⇙ b` 或 `a +⇘module.R M⇙ b`。
  例 2：`context module begin`（块的模 `\<S> :: ('r, 'm) module`）里
  `lemma "module N ⟦structure⟧ ⟹ module_hom \<S> N f ⟹ f ((a + b) ⋅ v) = (a + b) ⋅ f v" for N :: "('r, 'n) module" and a b :: 'r and v :: 'm`：
  两处 `a + b` 都报歧义，照意思写 `f ((a +⇘module.R \<S>⇙ b) ⋅ v) = (a +⇘module.R N⇙ b) ⋅ f v`。
  其余照"靠前的级胜出"：近的是结构本身的意思时（模的块里标环 `T :: 'r ring`，标量的 `a + b` 读成 `T` 的）；`N` 的标量类型是另一个 `'s` 时照类型分。
  名字 `R` 仍读成近的模的 field（`a +⇘R⇙ b` 是 `N` 的环里的和）。
  instance context 里的两级（上面第 5 级）照用以上各条，不另立规则。近的一级的结构就是实例的 structure term，它虽是从 ambient structure 做出来的，
  它自己的符号与名字仍是"结构本身的意思"（它的 concept 的表里第 1、2、5 类的 entry，3.2；连同实例的表的 entry，3.5），胜过 ambient structure 的，不出声；
  它只经其他 view 或 instance 带来的符号（第 3、4 类），ambient structure 另有对得上类型的意思时报歧义；只有 ambient structure 有的读它的。
  例 3：`context module.submodule`（实例 `module.submodule \<S> U` 与 ambient structure `\<S>` 都是 `('r, 'm) module`；`a b :: 'r`，`u v :: 'm`）里，
  `u + v`、`a ⋅ v`、名字 `carrier`、`R` 读成实例的；标量的 `a + b` 报歧义：写 `a +⇘R⇙ b`（实例的环）或 `a +⇘module.R \<S>⇙ b`，或在语句头上标 `structure "R" :: "'r ring"`。
  例 4：`context ring.free_module`（实例 `ring.free_module \<S> S :: ('a, 'i ⇒ 'a) module`，ambient structure `\<S> :: 'a ring`；`a b :: 'a`）里，
  `a + b` 报歧义：写 `a +⇘\<S>⇙ b`，或在语句头上标 `structure "\<S>" :: "'a ring"`。
  （Fable agent 2026-12-31 定，`concept_D_open_items_2026-12-15/fable/view_names_and_entries_rev2.md` 第二部分；作者 2026-12-31 15:15:22 UTC「好的赞同」。
  远处也不是结构本身的意思时也报：Fable agent 2027-01-01 定，`fable/view_meanings_two_levels.md`；作者 2027-01-01 08:56:30 UTC「签，准许写进设计 D」。
  instance context 里是两级：Fable agent 2027-01-01 定，`fable/instance_context_levels.md`；作者 2027-01-01 12:19:42 UTC「接受，准许写进设计 D」，
  问过只算一级如何、看过例子后 17:06:40「好的，赞同两级」。代价见第 14 节第 125 至 127 条。）
- 例外（二）：一个 mark 的结构不凭级的先后拿走它自己的 structure term 里含有的那个结构的符号与名字。
  - 靠前一级的 mark（注解除外）的结构 `M` 的 structure term 里含有靠后一级的结构 `X` 的 structure term 时，`M` 与 `X` 不分先后，与同一级的两条一样：
    两者都在出现处的类型上给出这个符号或名字、带类型的项又不同时，报几个意思的歧义（12.2），不取近的。
  - `M` 含有 `X`：它是 `X` 的 instance、`X` 的 major view 之外的 view，或别的含着 `X` 的项；structure term 按不计类型的相等比。`X` 只套上 major view 的 projection 的仍是 `X`，不在此列。
  - 类型分得开的照类型；只有 `M` 给出的照常读成 `M` 的；`M` 与别的结构之间、`X` 标在更近处时，照"靠前的级胜出"。
  - 不在此列：注解 `t ⟦structure: C K⟧`，它是给 `t` 写的结构，`t` 里仍读成 `K` 的；instance context 里实例的 structure term 与 ambient structure 那一对，它不是 mark，照第 5 级。
  - 例（`context ring begin`，块的结构 `\<S> :: 'a ring`；`quotient`、`ideal` 是 ring 的 nested concept instance，`ring.quotient \<S> I :: 'a ring`，`ring.ideal \<S> I :: 'a abelian_group`）：
    语句头上 `structure "quotient I" :: "'a ring"` 之后，裸写的 `ideal I`、`carrier`、`x * y`、`1`、`quotient J` 都报歧义。
    照意思写：不标这个 mark，`assumes "ideal I" and "q ∈ carrier⇘quotient I⇙"`；要短的写法加 `abbrevs ?Q = "quotient I"`，写 `carrier⇘?Q⇙`。
  - 标在变量上的 mark（`fixes T :: "'a ring" (structure)`）照旧：`T` 本身的意思胜出。
  - 缘由：这样的语句自己就在说 `X`（`M` 的 structure term 是照 `X` 读的，它的参数与条件也用 `X` 的名字说），"这个范围是讲近的结构的"不成立；
    库里讲 instance 的语句都是一个符号一个符号混着写的。
  - （Fable agent 2027-01-01 定，`concept_D_open_items_2026-12-15/fable/mark_containing_structure.md`，取代未签的 `fable/mark_on_instance_name.md`；
    作者 2027-01-02 04:20:54 UTC「接受，准许写进设计 D」。代价见第 14 节第 128 条。）
- 例：`context ring.units begin lemma "x ∈ carrier ⟹ x + y = y + x"`：`carrier` 是单位群的；单位群没有 `+`，读成环的加法；环自己的 `carrier` 写 `carrier⇘\<S>⇙`。
- 书写的先后不在 mark 之间挑读法，只管下面两件：先写的 mark 帮着读后写的 mark 的 structure term（5.5）；mark 的位置的配对。
  "书写的先后"是 Isabelle 读的次序：短格式里 `for` 与 `if` 先于结论；多个 clause 的命令的一条 clause 里，`if` 的前提先于结论，与短格式相同；
  `definition … where "C" if "A"` 例外，先读结论。
  `concept_instance` 照命令读的次序：括号在最前；然后参数上的 mark（`if K: "类型"` 引入的在前，然后 `for` 的变量）；
  然后各条 `if` 条件；`= t` 与 `where` 的值各自是单独的语句（4.6），`rewrites` 不在这一批里。
- 管整条语句的 mark 在源文本里的位置（文案里 `⌂` 指的地方）在 stage −200 记下，检查结束时与项里余下的 mark 按次序一一配对。
  缩写或 `case` 的写法在 stage 0、1 把两个这样的 mark 所在的参数换了次序时，配对错开：两个 mark 的位置对调，
  证明里这两个 mark 的先后也与读语句时相反，两者都提供的符号或名字在证明里读成另一个的（第 14 节第 52 条）。
- 会调换参数的写法（`[x←xs. P]` 内部是 `filter (λx. P) xs`）里，"书写的先后"照 Isabelle 读的次序，与文本的次序不同（第 14 节第 52 条）。
- 先写的 mark 帮着读后写的 mark 自己的 structure term，反过来不影响；语句的其余部分用全部 mark 读。同一段文本在 mark 里与在别处读法不同时不报告（例外（二）管到的符号与名字在别处报歧义）。
  括号里的 mark 之间也照这一条，先后是括号里写的先后（5.5）。
- 文本有几棵 parse tree 时 Isabelle 逐棵检查，语句头上的 mark 与写在别的命题里的 mark 那时看不到，换进去的绑定的右边与 `(is ?X)` 的项也一样（与写出来相同）；
  某棵树用到只有它们提供的符号时每棵树都失败，语句读不出；绕法是消掉歧义或写下标。
- 不添 implicit structure 的：没有 mark 的假设（`assumes "group G"`）、项里面的前提、上下文里的 fact、theorem、global concept instance 的 fact、证明里的 fact。
  没写 mark 时 `*` 悄悄读成 Isabelle 的 `times`，名字照 2.4 读成 Isabelle 的常量或自由变量（TAT 给 notice，9.5）。写了结构的写法与不写结构的写法不保证读成同一个常量。
- 级的先后只在两处起作用：两条 entry 的符号或名字相同、实例化之后类型也相同时留靠前一级的；类型已定、几条各有 entry 匹配时取最靠前一级的（5.6）。
  两处都是同一级里不止一条时报歧义，例外（二）的两个结构也是；后一处另有上面的第一条例外。

### 4.8 多个 clause 的命令；语句与它的证明

- 不另立规则，照 header 的命题与 `concept_instance` 的值的那一条：每条 clause 是一条单独的语句（4.3）。
  写在一条 clause 里的 mark（引号里的 `⟦structure⟧`、`if` 前提后面的 `(structure)`）只管这条 clause，不管别的 clause，不进命令开的证明，命令结束后没有；
  structure term 的变量由谁固定不改变这一点。
- `where` 之后的括号管每条 clause。几条 clause 共用一个结构时写括号，或在每条 clause 里各写一次；只管 clause 的一部分用注解或写出 binder。
- 所以一条 clause 与单独写成 `lemma` 的同一段文本读得一样（另加括号）：别的 clause 写了什么、clause 的先后、
  变量写在命令的 `for` 里、写在 clause 的 `for` 里、由上下文固定还是不写，都不改变它的读法。
  标在同一个 structure term 上的 mark，不同 clause 里的各有各的推断参数，注解也一样；同一条 clause 里的、括号里的与上下文带着的共用（5.5）。
- 写在 clause 自己的 `for` 上的类型有效：它约束这个变量在这条 clause 里的每一个出现处，与写在命令的 `for` 上、或由上下文固定在这个类型上一样（9.1）。
  类型里的类型变量照命令的 `for` 上的读：没写 sort、命令的变量与上下文也没定它的 sort 时取默认的 sort。
  例：`inductive rw :: "nat ⇒ bool" where "rw (x * y)" if "sring G" (structure) for G :: "nat sring"` 里 `*` 是 `G` 的，与 `G` 由上下文固定在 `nat sring` 上时相同。
  （Fable agent 2026-12-20 受作者委托定，`concept_D_open_items_2026-12-15/fable/clause_for_types.md`。写进设计：作者 2026-12-21 14:15:56 UTC「批准」。）
- 先后：被写出来的 binder 限住的 mark 与注解在前（4.7 第 1 级）；括号里的与这条 clause 自己的同一级、不分先后（4.7 第 2 级）：
  `(structure "G" :: "'a group") "R G H (x * y)" if "group H" (structure)`，`H :: 'a group` 时 `*` 报歧义，要写 `x *⇘H⇙ y` 或不把 `G` 放进括号。
- 以为一条 clause 里的 mark 管到别的 clause 时，那里与没有这个 mark 时一样读：concept 自己的符号报 12.2 的"没有写结构、没有任何候选"那一句，
  借用的 stock 符号读成 Isabelle 的，名字照 2.4 读（第 14 节第 96 条；TAT 给 notice，9.5）。
- 例（`R :: 'a group ⇒ 'a group ⇒ 'a ⇒ bool`）：
  `inductive R for G H where r1: "R G H (x * y)" if "group G" (structure) | r2: "R G H (x * y)" if "group H" (structure)`：
  `r1` 里的 `*` 是 `G` 的，`r2` 里的是 `H` 的；不写 `for G H`、把它写在每条 clause 的 `for` 里、或由上下文固定时都一样。
- 例：`inductive R for G :: "nat group" where "group G ⟦structure⟧ ⟹ R G x" | "R G ((x::nat) * y)"`：第二条 clause 里没有 mark，`*` 是 Isabelle 的 `times`；
  要 `G` 的，在这条 clause 里再写一次，或写 `where (structure "G" :: "nat group")`。
- 例（monoid 的块里有 `type_synonym q = "'a list"`，命令在块外）：`inductive R :: "'a monoid ⇒ 'a list ⇒ bool" where "⋀y :: q. monoid G ⟦structure⟧ ⟹ R G y"` 里 `y :: 'a list`：
  `G` 的 mark 管整条 clause，写在 clause 最前面的 binder 上的类型也在内（4.3）；同一段文本写成 `lemma` 读得一样。
- 做法：`Specification.prep_specs` 在把各条 clause 一起交去检查的上下文上设 `Proof_Context.separate_statements`（9.1），D 区照 header 的命题那样读。
  不经 `read_multi_specs`、自己封闭 clause 的工具没有这个标志，它的一批项照一条语句读；要同样的读法就在检查的上下文上设它。
  （作者 2026-12-20 14:04:17 UTC 就 `inductive` 定；其余：Fable agent 2026-12-20 受作者委托定，`concept_D_open_items_2026-12-15/fable/clause_marks.md`；
  不同 clause 不共用推断参数：评审 2026-12-20 提出、照办。写进设计：作者 2026-12-21 14:15:56 UTC「批准」。）
- `inductive`、`coinductive`、`inductive_set`、`coinductive_set` 的规则可以在自己的 `for` 之后（没有 `for` 时在它的位置）写一组 `abbrevs ?x = "t" and ?y = "u"`（做法见 9.1）。
  绑定只在这条规则的结论与 `if` 前提里代换，带 `(structure)` 的前提也在内；不在属性、别的规则与 `monos` 里，命令交回的上下文里没有。
  右边在这条规则的上下文里读，命令与这条规则的 `for` 的变量都可用；它在封闭与检查之前代进去。
  所以右边里的 mark 与写在每个用到它的地方一样：没有写出的 binder 限住时管这条规则、不管别的规则，书写的先后里占它第一个用处的位置；
  没用到的绑定里的 mark 不起作用；只管右边自己的写注解 `t ⟦structure: C K⟧`。
  右边不带命令的括号读：括号在它代进去的命题外面，带着读会让括号套在自己里面（`read_bracket` 读括号的结构项时也关着括号）。
  （由 D 区做：作者 2026-12-22 12:48:03 UTC 在 TAT concept 会话里答「4. 可以」；细节：Fable agent 2026-12-22 受作者委托定，`concept_D_open_items_2026-12-15/fable/rule_abbrevs.md`；
  文字由 D 区照作者 2026-12-22 08:58:52 UTC 的分工自定。）
- 语句与它的证明读得一样（例外：4.7 说的缩写或 `case` 换了两个 mark 的参数次序时，证明里两者的先后相反）。
- 命题后面的 `(is …)` pattern 与它的命题读得一样：pattern 在加上这条语句的命题里管整条语句的 mark 的上下文里读（9.1），
  `lemma fixes G :: "'a grp" (structure) shows "x ⊗ y = x ⊗ y" (is "?a ⊗ ?b = _")` 里 pattern 的 `⊗` 也是 `G` 的。
  只有 `=`、`⟹`、`⟷` 的 pattern（常见的 `(is "?l = ?r")`）不受影响。（Fable agent 2026-12-16 受作者委托定。）
  pattern 里借用的 stock 符号照第 14 节第 9 条：操作数的类型没被别处定下时要标类型、写 `⇩∅` 或下标（`(is "(?a::nat) * ?b = _")`），
  即使命题按类型选了 Isabelle 的常量。

## 5. 读入

### 5.1 stage −200

- D 区的读入是 stage −200（在 HOL 的 coercion 的 −100 之前）的一个 term check 里的一个动作（它能交回改过的上下文），每次检查跑一次。
- 这个 check 里的次序：展开整批项里的 composite name；把写出的结构（mark、括号、注解的结构，下标）里上下文绑定了项的变量
  （`let`、`(is …)`、structure 子句的 `?X`、`?thesis`）换成它绑定的项，文本读得与把那个项写出来相同：每一处都换，pattern 里不换，
  项里的 schematic 类型变量每处换成新的推断参数，β 化简、不 η 收缩（同 `Variable.expand_binds`），报错里印的是绑定的项
  （Fable agent 2026-12-18 定，`concept_D_open_items_2026-12-15/fable/bound_structure.md`；代价见第 14 节第 86 至 93 条）；把头是写明的实例或 view 的 projection 的命题 `e` 换成 `C e`（5.10）；把 binder 上写的类型抄进 λ 的类型槽；
  D 区读 mark、下标与记号（先按书写的先后读 mark：每个 mark 的 structure term 用排在它前面的 implicit structure 读，再按读出的 structure term 定它的范围；
  然后从里往外读每个 trigger shape）；在 D 区的输出上算各变量的 concept；插入 major view 的 projection（第 7 节）；最后把实例的 entry 要用的结构的部分照结构抄进 placeholder 的参数（5.7）。
- 对自己的输出原样返回（不留 trigger shape，placeholder 不再处理）；参数可以多于 production 的槽位，照接。

### 5.2 查一个符号或名字 `k`

1. 取这个位置的 implicit structure 列表。
2. 按先后，对每一条的 structure term `K` 与它的每个 concept `C`：取 C 的表里符号或名字为 `k` 的 entry（不论类型），`\<S>` 换成 `K'`，entry 的类型按 `K'` 的类型实例化；
   再加 `K'` 对得上的实例的表的 entry。
   - `K` 的类型只来自对这个 structure term 单独的那一次推断（5.5）。推断出它严格在 C 的类型之下时，`K'` 是 `K` 套上从它的类型到 C 的类型的 owner concept 的那串
     major view 的 projection；推断不出 concept 的类型时，`K'` 是写的 `K`，缺的 projection 由后面插入 projection 的那一步补。
   - 名字与符号一样：类型不同的 entry 都留着，由类型挑。
   - 裸写的名字，Isabelle 在此处把它读成一个 abbreviation、右边是某条 entry 的项再作用到参数上时，那条 entry 不算（嵌套的 context 里，2.4）；explicit form 不看这一条。
   - 一条的几个 concept：owner concept 的挡住 refinement 的；refinement 之间不排先后；仍有两个项时用到处报歧义。
   - 不同的条里符号或名字相同、实例化之后类型也相同的 entry 只留靠前一级的那一条的；同一级的、4.7 的例外（二）的两条都留着。
   - 例：`fixes G :: "'a group"`、`structure "G" :: "_ monoid"`：`pow x n` 读成 `monoid.pow (group.monoid G) x n`，即使 group 另声明了自己的 `pow`。
3. 块外有 Isabelle 的默认结构 `D` 时，加 overloaded symbol registry 里符号为 `k`、结构的类型对得上的被 displace 的 indexed 常量作用到 `D`。
4. 最后加类型自带的那一条。
- 读入、explicit form、按类型读与打印共用的是其中一个函数："concept `C` 在结构 `K` 上符号或名字 `k` 的 entry"，连同实例的表的。
  按类型读不走 implicit structure 列表，也不加默认结构与类型自带的那一条。

### 5.3 每个出现处

- (a) `k⇩∅`（只有符号到这里；名字的在 parse 时已读完）：候选只有 original constant。之后照 (d)：一个就当场代入，对不上是 Isabelle 自己的类型错误；
  几个时已知的类型定得下就当场代入，否则成为 placeholder。
- (b) implicit form：照 5.2，候选是各 implicit structure 给的 entry，再加类型自带的那一条。
  例：group 的块里 `x * y` 的候选依次是 `monoid.mult (group.monoid \<S>)` 与 `times`。
- (c) explicit form `k⇘r⇙`：先读 `r` 里面的。`r` 里上下文绑定了项的变量已在 5.1 换成那个项，下面按换过的 `r` 判断。
  1. `r` 是 `C K`：`C` 在 `K` 上的 entry 加实例的表的；都没有 `k` 时报错，不转去按类型读。例：`x ⊙⇘comm_group G⇙ y` 读成 `comm_group.cmult G x y`。
  2. `r` 与这里某几条 implicit structure 的 structure term 相同：候选是这几条给的，先后照旧，不含类型自带的那一条；加实例的表的。
  3. 否则，或那几条都没有 `k`：按类型读（5.4），加实例的表的。所以一个 mark 所说的 concept 没有 `k` 时也按类型读。
- (d) 没有候选：符号当场报错；implicit form 的名字照 2.4 读成 payload 带着的自由变量（mark 的 structure term 里先照 5.5）。只有一个候选（或几个候选带类型的项都相同），并且它把写的每一段（各操作数，写了结构时还有那个结构）恰好用一次：
  当场代入、β 化简，位置的约束留着。否则（含丢掉、重复用或拆开某一段的单个候选）换成 placeholder。
  - 有几个候选时，先在 stage −200 已知的类型上问一次 5.7 对一个 placeholder 的判断（操作数取已知的类型，其余的与结果取新的类型变量）：
    它定下一个候选、这个候选把写的每一段恰好用一次时，当场代入；否则照旧成为 placeholder，带着全部候选。只做合一，不看 coercion。
  - stage −200 已知的类型：声明了类型的变量（5.5）；binder 上写了类型的 bound 变量；常量取它的类型的一份新的实例；头是这几种的应用取头的结果的类型；
    当场代入的出现处；placeholder 的类型；操作数上写出的类型。
  - 例：concept `og` 有 field `og_el`，`notation gprod (infixr "×" 80)` 给它的积：`og_el⇘G × K⇙`（`G K :: 'a og`）里的 `×` 当场读成 `gprod`，所以这样的项也印成 `og_el⇘G × K⇙`（8.4）。
  - 搜索的读法（5.11）不变。
  - （Fable agent 定，`fable/product_notation_decision.md` 第二部分；作者 2027-01-02 09:13:54 UTC「全做，等 node kind 落地后再实现」。代价见第 14 节第 134 条；还没有实现，第 13 节。）
- λ 的 entry 先 η 收缩，只在每个操作数恰好用一次时当场 β 化简。名字与符号同一套。

### 5.4 按类型读

- `r` 的类型是 concept 的类型、owner concept 是 O：O 建好的表有符号或名字 `k`（不论类型）时（从 header 的假设拿到的也算），候选就是这些 entry 作用到 `r`；
  否则是这个类型上每个 refinement（含 major parent 带具体类型的 refinement，如 `natm = "nat monoid" + …`）的 entry，不排先后，带类型的项相同的给出同一个读法。
- 名字按类型读到时，照它的类型挑，与符号完全一样。
- theory 合并之后，这个类型上的 refinement 自己的 `k` 改绑了它拿到的 O 的那条时也是候选：两个都对得上出现处的类型时报歧义，只有一个对得上时读成它。
- 只有 `r` 自己的类型上的 concept 是候选；上面的类型上的要写出来（`order_of⇘fin_monoid G⇙`）。
  符号只看符号、不看类型：O 有某个类型上的 `k` 时，refinement 在另一个类型上新增的 `k` 按类型读不到（用 mark 或 `k⇘C r⇙`）。
- `r` 的类型不是 concept 的类型：候选是被 displace 的 indexed 常量里符号为 `k`、结构的类型对得上的作用到 `r`；没有时报 "no concept with the type" 那一句。
- `r` 的类型在 stage −200 还不知道（没有声明类型的变量都在此列，固定过而没写类型的也是，不论别的位置要它是什么；
  类型只写了一部分、而 type constructor 已写出的（`_ magma`）按它的 concept 读）：候选是每个在 `k` 上有意思的 owner concept 的 entry，
  连同 `k` 的被 displace 的 indexed 常量，写成结构的抽象，不排先后；全部候选都是 concept 的类型时，结构那一位带 sort `concept`；
  类型推断定下 type constructor 后别的 owner concept 退出；仍定不下报 "the type of "G" is not determined" 那一句。丢掉结构的 entry 不另报。
- 例：`x ⊑⇘M⇙ y`，`M :: 'a monoid`，`'a monoid` 上的 refinement div_monoid 与 suffix_monoid 各经一个全由 `where` 给出的 view 带来 `⊑`
  （不由命令写下的冲突，3.7）：报歧义，候选行写 `⊑⇘div_monoid M⇙` 与 `⊑⇘suffix_monoid M⇙`。
- 后果：想要 refinement 的 entry 的人要写 mark 或 `k⇘C r⇙`（已按别的 concept 标了 `r` 而语句被拒绝时，报错后面说出来，9.5）；owner concept 后来声明 `k` 时，读法悄悄移到它；
  把 `r` 的类型写成 `'a comm_group` 不改变按类型的读法，点名 comm_group 的 mark 才改变。

### 5.5 structure term

- stage −200 时 D 区知道一个结构属于哪个 concept，只靠对这个 structure term 单独的一次 Isabelle 的普通类型推断（不带 coercion）：
  声明的变量用声明的类型，binder 的槽用写的类型，常量取它的类型的一份新的实例，项里写出的类型照常约束；
  新的只是没有声明的变量、类型槽空着的 bound 变量与 λ 的部分。结果只用来挑 owner concept 的 static notation table、记候选的类型，不写进语句。
  没有声明类型的变量在 D 区读 mark、下标与记号时没有 concept，不论这一批别处要它是什么；
  之后插入 projection 的那一步照 7.2 给它 concept、插 projection，D 区的读入不用那一步算出的任何东西。
- 声明的变量指上下文里有它的类型、而且每一部分都写出来的变量。
  类型没写的（`fix S`、`for K`）与只写了一部分的（`_ magma`、`(_::type) magma`）不算声明过：写出的部分照用，其余是新的，与没有固定过的变量一样读；
  固定变量的各个命令都是这样。所以 `fix S` 之后 `magma S ⟦structure⟧ ⟹ (m::nat) * n = k` 报歧义，与 `S` 没有固定时相同（后果见第 14 节第 94 条）。
  `fix` 的变量上写了 `(structure)` 的不在此列：命令做完时它取它的 mark 的类型（4.5）。
  （Fable agent 2026-12-20 受作者委托定；作者 2026-12-20 13:16:16 UTC 准许写入：「准许，两项都写进设计 D 并提交」。）
- 只有不写在出现处的结构（mark 的结构、块的 `\<S>`、实例的 entry 里的部分）照用户的文本写进候选；写了下标的结构是 placeholder 的参数。
  语句的类型推断给一切定类型（含 coercion）。读 mark、下标与记号时，D 区只给自己放进去的 structure term 插 projection；
  插 projection 那一步走 placeholder 的候选，从不在候选之间挑。
- mark 的 structure term 在它写出来的那一处与写进候选的每一份里是同一个类型：那次单独的推断给它的类型，其中还不知道的部分是这个 mark 的推断参数。
  - 管的是这样的 structure term：不是单个变量，类型里又有不由它的变量的类型定下的还不知道的部分（`free_grp`、`pw n`）；
    那次单独的推断不成的也算，类型取 mark 的 concept 的类型。
    单个变量按名字只有一个类型；还不知道的部分都由变量的类型定下的（`group.sub G K`，`G`、`K` 没有声明）各处经这些变量相连。这两种不为这一条加约束。
  - stage −200 把它约束到这个类型，约束直接包着 structure term 的文本：写出来的那一处如此，写进候选的每一份也如此。
    候选里的那一份就是这段带约束的文本，entry 的项与 D 区套上的 projection 作用在它上面。
    D 区只加这个约束，不自己插 projection：structure term 属于 mark 的 concept 在 major chain 上的后代时，插入 projection 的那一步把那串 projection 插在约束与 structure term 之间
    （`monoid (G :: _ group) ⟦structure⟧` 是 `monoid ((group.monoid G) :: 'a monoid)`）。
  - 候选定下之前，这段带约束的文本也在这一批的项里，不只记在 placeholder table 里：推断给这一批的推断参数改名时它跟着改；
    定候选时这个类型算在出现处的类型里（5.7 的原则里"还没定的类型"包括它），一个候选只在这个类型取它要的值时才对得上。
  - 这几处都是"要这个类型的位置"（7.2）：不开 coercion 时是合一；开着时，type constructor 相同的两个 concept 的类型之间只有相等（9.2）。
    所以 structure term 自己的类型带着 concept 的 type constructor 时（头是 `concept_instance` 定义出的常量或 view 的 projection 时都是），
    各处的类型相等，与候选在哪一步定下、开不开 coercion 无关。
  - 推断参数按 structure term 分，"同一个 structure term"照 4.7；一个 mark 在它管的各处用同一套。
    写在同一个 structure term 上的几个 mark（同一个 concept 的、major chain 上不同 concept 的、refinement 的）各自套上 major view 的 projection 到同一个 concept 的类型之后是同一个类型，
    共用一套，与书写的先后无关；给类型参数加了 sort 的 refinement 的 mark 也一样，几个 sort 取交，合一造出的类型变量也是推断参数。
    不同的 structure term 各有各的，stage −200 从不把它们合起来。上下文里的 mark 也算；
    一批里各是单独的语句的项（clause、header 的命题、`concept_instance` 的值），各项里的 mark 只与本项的、管所有项的与上下文里的共用（4.8）。
  - 例：`free_grp :: 'a group` 是没有参数的实例。`group free_grp ⟦structure⟧ ⟹ (x::'a) * y = y * x` 读成
    `group (free_grp :: 'a group) ⟹ monoid.mult (group.monoid (free_grp :: 'a group)) x y = monoid.mult (group.monoid (free_grp :: 'a group)) y x`，整条语句只有一个类型变量。
    操作数都不写类型时照 5.8 报类型未定（`*` 是借用的）。
  - 这些推断参数定不下来时照本节末条报歧义；那里说的"部分"也包括类型没有定全的常量，候选行写 `if free_grp :: 'a group`。
    例：`group free_grp ⟦structure⟧ ⟹ (m::nat) * n = k` 报歧义，`free_grp` 的那一行写 `if free_grp :: nat group`，与 `G` 没有声明时的 `group G ⟦structure⟧ ⟹ (m::nat) * n = k` 相同。
  - 不管的一种：structure term 里一个常量的类型里的类型变量，既不在 structure term 的类型里，也不由它的变量的类型定下。
    它在写出来的那一处与每一份里各取各的，与把这个 structure term 在各处手写出来相同，不报错（第 14 节第 75 条）。
  （Fable agent 2026-12-16 受作者委托定待定第 6 条时定；做法：Fable agent 2026-12-16 受作者委托定，`concept_D_open_items_2026-12-15/fable/struct_link.md`。
  2026-12-16 量过：改之前的代码把 `grp fg ⟦structure⟧ ⟹ (x::'a) ⊗ y = z` 的前提与运算里的 `fg` 读成互不相干的两个类型；
  `smon fs ⟦structure⟧ ⟹ (m::nat) * n = k` 悄悄读成 `smult`；两个常量上的 mark 悄悄读第一个的；开着 coercion 时同一个 `fs` 读成两个类型。）
- mark 的 structure term 先读、再成为 implicit structure，只用排在它前面的；后写的 mark 不改先写的 mark 的 structure term；
  先写的 mark 的 structure term 里的符号或名字没有候选，而写在它后面、范围盖住它的 mark 提供这个符号或名字时，报错（12.2）；
  名字读成自由变量时也报这一句，不照 2.4 读成自由变量。
  写在它后面而范围盖不住它的 mark 不算（注解只管它的 `t`；被 binder 限住的 mark 只管那个 binder 的体；别的 clause 里的 mark 只管那条 clause，4.8）：
  那时符号报 12.2 的"没有写结构、没有任何候选"那一句，名字照 2.4 读成自由变量。
  例：`group (sub H) ⟦structure⟧ ⟹ group G ⟦structure⟧ ⟹ P` 报这一句；
  `group (sub H) ⟦structure⟧ ⟹ (⋀G. group G ⟦structure⟧ ⟹ P G)` 不报，`G` 的 mark 只管 `⋀G.` 的体，`sub` 是自由变量。
- 命令的括号里的 mark 照同一条，按括号里写的先后，每条 clause 都一样：一个 mark 的 structure term 用括号里写在它前面的 mark 与上下文给的读，
  不用括号里写在它后面的，也不用写在 clause 里的（它们都写在括号之后）；变量是 clause 封闭的还是固定的不改变这一点。
  括号里写在它后面的 mark 管得到每条 clause，所以只有它提供这个符号或名字、此外没有候选时，总是报 12.2 的 "cannot be resolved inside" 那一句。
  写在 clause 里、管得到那条 clause 的 mark（被写出来的 binder 限住的与注解除外）也算写在括号之后、范围盖住括号，因为括号在每条 clause 里都在：
  任何一条 clause 里有这样的 mark 提供这个符号或名字、此外没有候选时，也报这一句；
  括号里的 mark 的变量固定与否、clause 的先后都不改变这一点。
  clause 里那个 mark 的变量固定与否也不改变：它只管自己那条 clause，而括号在那条 clause 里。`concept_instance` 的一个值里的 mark 对命令的括号同样（4.6）。
  （这一条：Fable agent 2026-12-15 受作者委托定。）
  例（`⊗` 是 group 自己的符号，没有 original constant；`shift :: "'a ⇒ 'a group ⇒ 'a group"`）：
  `(structure "shift (a ⊗ a) H" :: "'a group" and "G" :: "'a group")` 报这一句，`G` 固定与否都一样；
  `(structure "H" :: "'a group" and "shift (a ⊗ a) G" :: "'a group")` 里 `⊗` 是 `H` 的，`H` 由 clause 封闭而 `G`、`a` 固定时也是：
  第二个 mark 读出的 structure term 说到 `H`，所以它只管各条 clause（各用各的 `H`），不进命令开的证明（4.3、4.4）；
  要它管整条命令，写 `shift (a ⊗⇘G⇙ a) G`。
- 下标的结构在 stage −200 之后仍含 placeholder 时，外面的出现处成为一个 placeholder，`r` 是它的参数（5.7）；
  它在里面的 placeholder 每次定下后重算候选；一直定不下时只报里面的那个。
- mark 的 structure term 里由那次单独的推断给出新类型变量的部分，在出现处的类型已全定时仍定不下：报歧义，候选行写各候选的 `if K :: T`；
  不叫用户给那部分标类型，从不取第一个候选。

### 5.6 类型已定时挑哪个

- 取有 entry 匹配出现处的类型 τ 的最靠前一级的 implicit structure（4.7）；那一级里不止一条有 entry 匹配时报几个意思的歧义（12.2），不按先后。
  那一级只有别的结构的 view 或 instance 的意思、更远一级另有匹配的时也报歧义；
  匹配的是一个 mark 的结构、而它含有的那个更远的结构也匹配时也报歧义（4.7 的两条例外）。
- 整条命题的位置上照 5.10 包着的两个候选之间，entry 与出现处的类型都照没包着时算（5.10）。
- 同一条的一个 concept 里，符号的匹配的各条 entry 中类型最具体的胜；没有最具体的报"几条都对得上、没有一条更具体"那一段（12.2），不按声明的先后。
  名字的两条不按具体程度排（3.3 第 2 条）。
- 一条里不同 concept 的 entry 不比较，读法不同是歧义；一个 concept 没有一条 entry 对得上 τ 时，它没有读法，不算进歧义。
- 类型自带的那一条排最后（2.4 的例外除外）：只在没有 implicit structure 的 entry 匹配 τ 时才用；
  它有几个 original constant 时，同样取匹配 τ 的里面最具体的，没有最具体的报 12.2 那一段。写了 `k⇩∅` 时候选只有这些，规则相同。
- build position 在读入时从不给候选排先后：一个 concept 自己声明的 entry 的 build position 只定打印的次序；
  第 3、4 类哪条进表各按自己的次序定（3.3 第 3 条：header 里带名字的 view 从左到右，说别的结构的假设按书写的先后）。

### 5.7 placeholder 与 deferred node

- placeholder 是一个专用名字的 schematic 变量作用到写下的参数上；它的类型是全部候选的类型的 anti-unifier。
  - 参数的次序：写了结构时先是结构，再是实例的 entry 要用的结构的部分（3.5），然后是各操作数。每个候选都对结构与这些部分抽象，用不到的也抽象。
    结构在前，类型推断先读写出来的那一处，里面的类型错误报在那里。
  - 结构的部分：结构里实例的常量的参数中，某个候选要用、其中又有 stage −200 不知道类型的一段的那几个；整个参数算一个部分（`hset⇘group.sub G K⇙` 里的 `K`）。
    它是结构里那段文本在结构之后又写了一遍；这一遍在 stage −200 的末尾、插完 projection（第 7 节）之后才照结构抄过来，抄之前那个位置是 `_`。
    所以插入 projection 的那一步只看到结构这一处，抄过来的与结构里的相同。
  - 这一串参数中间没有位置的约束：引擎认一个 node 时遇到约束就停，约束外面的参数就不算它的。这个出现处的位置的约束去掉，位置的类型由 D 区换进 Pure 附在一批末尾报类型用的 `TYPE` 项里，
    所以符号上显示的类型与今天相同（不含写出的结构那个参数）。
  （Fable agent 2026-12-31、2027-01-01 定，`concept_D_node_kind_2026-12-31/FABLE_DECISIONS.md`、`FABLE_DECISIONS_2.md`；作者 2027-01-02 07:50:27 UTC「接受，其余部分也一并准许」。
  次序、部分是什么与何时抄：第一步的代码评审之后重定，Fable agent 2027-01-02，`FABLE_DECISIONS_3.md`，代价经另一个 Fable agent 看过，`FABLE_DECISIONS_3_COSTS.md`；
  作者 2027-01-02 10:22:15 UTC「接受，准许写进设计 D」。代价见第 14 节第 135 条。）
- placeholder table 按变量记：候选连同它的类型与先后、出自哪条 implicit structure、位置、用户写的形式（三种写法里哪一种，写了结构的连同 structure term）。
- 每个 placeholder 是 feature coercion 加进 Pure 的 deferred node 接口的一个 node：不开 coercion 时由 stage 0 的类型推断定，开着时由 Isabelle 的 coercion（feature coercion 修好、带这个接口的那一个）在 −100 定；
  D 区为两种情形写同一个 node kind。有 placeholder 的一批只推断一次。经 node 接口读入的时间还没有量，等 node kind 做出来（指引见第 14 节"读入与打印的时间"）。
- node kind 答"等""细化（anti-unifier）""定下"；答案里的类型只由 schematic 的类型变量与写出来的类型参数造出，从不用从 node 上读到的类型；
  报错按 5.8 的规则各报一段；定下之后交回 entity markup。
- 定下的原则：一个 placeholder 只在"这一批里还没定的类型不论取什么值，只要每个 placeholder 都读得出，它读出来都是同一个读法（带类型的项）"时定下。
  "每个 placeholder 都读得出"含正在看的这一个：它自己在那里有歧义的取值没有读法，不算数。
  所以一个候选 `h` 只在与 `g` 打平（`g` 或项相同的候选也对得上、5.6 不分先后）的地方才对得上时，挡不住 `g`。
  （两个 mark 的类型都没写那件的规则 A，Fable agent 2026-12-31 定，`concept_D_open_items_2026-12-15/fable/open_mark_types.md`；是本条原意，代码 `examine` 的注释已这样写、实现漏了；
  随同一级不分先后一起准许写入：作者 2026-12-31 14:49:00 UTC「好。准许」。）
- 同一文件的例外 B（读入卡住时，去掉只有把 mark 没写的类型定成别的类型才对得上的候选）不采纳：有了同一级不分先后与上面的规则 A，它只在跨级时改变结果，
  而那里它会不出声地盖过用户的注解、装不进 node 接口（要整批退回重读）、读法随无关的前提变。
  所以跨级时 mark 的类型没写、读法随它变的，照第 0 节报"类型未定"；出路是写出那个结构的类型，或在语句里把另一个结构也标上（两者到同一级，由规则 A 定）。
  报错里是否指出这两条出路，与 `messages_ways_out.md` 第 (iv) 条一起定。
  （Opus 审查 `concept_D_open_items_2026-12-15/fable/open_mark_types_B_review.md`；作者 2027-01-01 03:23:09 UTC「好，赞同」。）
- 单独看一个 placeholder：一个候选 g，若剩下的每个别的候选要么项是 g 的项的类型实例、要么在任何取值下都胜不了，就定下 g；不另问 g 对不对得上 τ。
  排除了的候选不再回来（这说的是合一；合一都不中时问 `fits` 的那一步看全部候选，见下面开着 coercion 的那几条）。后来类型相抵时报 Isabelle 的合一错误（点名所选的项），不是"没有候选对得上"那一段；
  开着 coercion 时引擎先把所选的项当写下的文本读（下面"开着 coercion 时"两条），只在那样也读不出时报它自己的错。
- anti-unifier 的新类型变量：全部组成部分都是 concept 的类型时带 sort `concept`，否则不带 class；最后还自由、又不带 class 的变量在 object logic 的 base sort 上判。
- 推断再没有别的可走时，接口把全部未定的 placeholder 一次交给 kind（`examine_final`，coercion 的计划 11.5），规则 A 与一起看只用在这里；
  推断途中单独看一个 placeholder 时（`examine`）不用：接口要求途中的回答在类型变具体之后不变，规则 A 做不到，在 `g` 与 `h` 打平的类型上它不定 `g`。
  - 分组：拿到的类型里共用类型变量的 placeholder（直接共用，或经别的 placeholder 相连）算一组，各组分开算，互不相干。
  - 那一次里 kind 只在拿到的类型上用合一算，不跑推断，一个 placeholder 一个回答。一组里的次序：
    先一个一个看到不动点（定下一个，就把它的类型与所选候选的类型合一，再看类型变了的）；
    都不动时用规则 A，能定的在同一批类型上一起定下，再回到一个一个看；
    仍不动、每个未定的 placeholder 又都还有合一得上的候选时才一起看，一起看去掉了候选就从头再来。
    规则 A 排在一起看之前：两个 mark 的类型都没写的语句由它定，不付一起看随个数平方涨的开销（第 14 节第 54 条）。
  - 规则 A 定下的每个 placeholder，在那一次结束时的类型上再单独看一遍；看出来的不是同一个读法时（同一次里别的决定把类型带到了 `g` 与 `h` 打平的地方），
    它在这一次不定，之后照 5.8 报歧义，开不开 coercion 都一样。
    开着 coercion 时那一次是在解出的副本的类型上问的；最后的类型与副本不同而落在打平处时，引擎最后的核对报它自己的错，D 区不悄悄重选。
- 一个一个看到不动点、规则 A 也定不下别的、还有 placeholder 定不下时，在当时的类型上一起看：试的只是共用类型变量的 placeholder；
  一次"试"：把一个 placeholder 的类型与它的一个候选的类型合一、别的 placeholder 保持未定，再一个一个看（不用规则 A）到不动点，有 placeholder 没有候选合一得上就去掉这个候选；
  从不同时把两个 placeholder 定成候选。所以一个候选只在它不属于任何通过的组合（每个 placeholder 各取一个候选）时才去掉，也可以有该去掉而留下的。
  一个 placeholder 的候选全被去掉时，这一组没有哪种组合通过：这一步在这一组里什么都不去掉，仍未定的在这一次都不答，最后照 5.8 报错。别的组照常定，它们的 placeholder 不报。
  placeholder 卡住时这一步的时间：量过，例子上多 75–100 微秒；一个候选都排除不了时（N 个 placeholder 共用一个类型、各 c 个候选），试 N·c 次，看的次数随 N 平方涨，没有上限（第 14 节第 54 条）。
- 那一次里，一组的几个 placeholder 在同一遍定下或细化、要的类型相抵、kind 自己的合一做不下去时，这一组在这一次到此为止，照下面第一条合得上的：
  - 一起看已经去掉过这一组的候选：算没有哪种组合通过，去掉的候选与此后定下的都不算，之前定下的照答。
  - 这一遍之前这一组里已有定下的：它们照答，这一遍定下的这一次不答，等引擎用上前面的决定再看。
  - 这一遍之前什么都没定：这一遍定下的照答，规则 A 定下的也一样（单独看定下的不收回，见上面"单独看一个 placeholder"一条）。
    它们合不合得到一起由引擎读所选的项时说：开着 coercion 时可以经 coercion 读通，读不通报引擎自己的错；不开时报 Isabelle 的合一错误。
  - 这一遍只有细化、没有定下的：算没有哪种组合通过。
  - 缘由：开着 coercion 时这一次是在解出的副本上问的，副本里两个 placeholder 共用一个类型变量，可以只是因为副本多做了最后那一步合一，真正的状态里它们之间只是"要能转成"的约束。
  - 例（`⋅` 的候选 `M :: nat ⇒ int ⇒ int` 与 `N :: bool ⇒ real ⇒ real`，`a :: nat`，`b :: bool`，`x` 没写类型，登记了 `int` 到 `real` 的 coercion）：
    `b ⋅ (a ⋅ x)` 开着 coercion 读成 `N b (real (M a x))`；不开时在外面那个 `⋅` 上报"没有候选对得上"那一段。
  （规则 A 用在哪里、那一次的次序、分组与合一做不下去时怎样答：Fable agent 2027-01-01 定，`concept_D_node_kind_2026-12-31/FABLE_DECISIONS_2.md`；作者 2027-01-02 07:50:27 UTC「接受，其余部分也一并准许」。）
- 候选的项最外层的 λ 上写的类型与 placeholder 在那个操作数上的类型相等（9.2），写在那里的操作数照旧可以插 coercion；λ 的 entry 可以丢掉或重复参数。
- 开着 coercion 时，每个被接受的一批必须等于"把每个 placeholder 换成所选的项之后"引擎对文本的读法（就每个决定之前已做的选择说，coercion 的计划 11.1 的 R1）；所选的候选过不了引擎最后的核对时报引擎自己的错，
  D 区不悄悄重选。
- 开着与不开 coercion 都先按合一挑候选（5.6 与本节上面几条不变）：合一得上的候选从不让给只经 coercion 才对得上的。提前定下与一起看几个 placeholder 也只看合一。
  挑定之后，引擎把所选的项当写下的文本读，操作数上的 coercion 照插（所以只有一个候选、写了结构 `k⇘r⇙` 时，操作数上照样插 coercion）。
- 单独看一个 placeholder 时，一个候选都合一不上它的类型，kind 就对每个候选问接口一句 `fits t`（9.2），`t` 是这个候选的项：
  - 写出的结构从不经 coercion：候选的类型先要在结构那个参数上合一得上（5.11 第 7 条）。
  - 每个候选都问，kind 不按候选的项的样子筛：项最外层的 λ 上写的类型由 `fits t` 自己算上，它与 placeholder 在那个操作数上的类型相等（9.2）。
    所以每个操作数上都有这样的 λ 的候选（5.10 包着的候选都是）在这一步总答"对不上"；λ 比操作数少的 λ 的 entry 只经它没有 λ 的操作数上的 coercion 对得上（第 14 节第 120 条）。
    `fits` 与 `Decide` 拿的是同一个项。
    （Fable agent 2027-01-01 定待定第 16 条，`concept_D_open_items_2026-12-15/fable/pending16_fits_all_candidates.md`；另一个 Fable agent 同日独立复核、赞同并改了措辞，`fable/pending16_second_look.md`；
    作者 2027-01-01 09:10:15 UTC「交给 another Fable agent with unbiased prompt 再审视一下，如果它赞同我就附议」。
    取代 12-31 的"不问"：相对它，λ 比操作数少的 entry 只经 coercion 才对得上、又是唯一一个时改为读通；它与另一个候选都对得上时改为报"没有候选对得上"那一段。）
  - 恰好一个候选的回答是"对得上"（带类型的项相同的候选算一个）：定下它，引擎把它当写下的文本读、插 coercion；读不出时报引擎自己的错。
  - 一个都没有或不止一个：不定，最后照 5.8 报"没有候选对得上"那一段，一字不改；不按先后、也不按最小的类型挑。
  - 只在单独看一个 placeholder 时问；一起看几个与最后的检查里不问。不开 coercion 时 `fits` 就是合一，什么都不变。
  - kind 自己从不读 `coercion_enabled`。
  - 例（`ord1`、`ord2` 各给 `≼` 一个意思，`O1 :: 'a ord1`、`O2 :: real ord2` 都标了，`x y :: nat`）：`x ≼ y` 读成 `ord2.le2 O2 (real x) (real y)`；
    `O1 :: complex ord1` 时两个都对得上，报错（第 14 节第 120 条）。
  - 与 5.6 的"类型已定时挑哪个"、第 14 节第 116 条（写在 `e` 上的类型只按合一对）不冲突：那两处都不问 `fits`。
  （只按合一挑：Fable agent 2026-12-30 受作者委托定，`concept_D_open_items_2026-12-15/fable/placeholder_operand_coercion.md`；作者 2026-12-30 10:23:10 UTC「接受代价，准许写进设计 D」。
  合一都不中时问 `fits`：Fable agent 2026-12-30 受作者委托定，`fable/coercion_aware_reading.md`，探针在 cslh19 上量过（`concept_D_open_items_2026-12-15/fit_timing/`）；
  作者 2026-12-31 11:09:03 UTC「好，接受并采纳」，取代前一条里"只经 coercion 才对得上的候选不算对得上"。）
- coercion 独立于 concept：D 区只对通用的接口提要求（9.2），属于接口的修正在 coercion 一侧通用地做；D 区不做变通，不为此给用户加限制。

### 5.8 最后的检查

- 仍未定的 placeholder 一律报错，每个一段，按位置排，文句由剩下的候选定（12.2）：没有候选对得上（含写了结构、结构的类型未定的变体与 `k⇩∅` 的变体）；
  no concept with the type；各种歧义（按类型读出两个意思、同一条 implicit structure 的几个 concept、同一张表里几条符号都对得上、两支 theory 各绑一次、实例的表）；
  类型未定；mark 的结构里那部分类型未定；整条命题的位置上包着的候选给出的结构的类型不同（5.10）。嵌套的 placeholder 只报里面的。
- 后果：借用 stock 的符号（`+`、`*`）的 concept 的块里，以及它的 mark、括号管着的地方，与几个常量共用一个符号的 theory 及其后代里（2.6），元素的类型没被别处定下的语句要标类型；
  要选 original constant 也可写 `x +⇩∅ y`，要选块的结构或 mark 的结构的写 `x +⇘\<S>⇙ y`、`x +⇘G⇙ y`。用自己的符号（`⊗`）的不受影响。
- 后果：开着 coercion，操作数的类型（`x y :: nat`）不对任何候选、经 coercion 对得上的候选不止一个时（结构在 `real` 与 `complex` 上），报"没有候选对得上"那一段（12.2）；
  只有一个经 coercion 对得上时读成它（5.7）。
  出路：写结构 `x ≼⇘O2⇙ y`（当场代入，引擎插 coercion），或在操作数上写转换或类型（`real x ≼ real y`、`(x :: real) ≼ y`），或写长名（第 14 节第 120 条）。
- 后果：几个候选都要插上 major view 的 projection 才可能对得上时，靠的是 coercion（major view 默认登记为 Isabelle 的 coercion，开关 `concept_major_view_coercions`，`concept_type.ML`），D 区不另做。
  - projection 要插在 placeholder 的结果上时，引擎看它的时候结果的类型还开着（coercion 的计划 11.4），合一就定得下，用不着问 `fits`；引擎随后在外面那个参数处插 coercion。
    例（group 的块里，`subgroup` 既是 instance `group.subgroup`，又是库里一个结果为 `bool` 的 relation）：`monoid (subgroup H)` 开着 coercion 时读成那个 instance、插上 `group.monoid`；
    关着 coercion 时报"没有候选对得上"那一段。只有一个候选的 `monoid (normal H)` 关着 coercion 也读得通（7.2 插 projection）。
  - projection 要插在 placeholder 的操作数上时，靠 5.7 问 `fits`。例（group 的块里，`submonoid` 既是 instance `monoid.submonoid`，又是库里 monoid 之间的一个 relation）：
    `submonoid \<S> (subgroup H)` 只有那个 relation 对得上，两个操作数都插上 `group.monoid`。
  - （这两种机制的分别：coercion 一侧 2027-01-02 用引擎与一个替身的 kind 量出，这里两个例子本身还没有在引擎上读过，`coercion_feature_team_2026-11-30/stage3/fits_impl/frequency/REPORT.md`；原先两种都写成问 `fits`，读法不变。）
  - 出路：写结构 `subgroup⇘\<S>⇙ H`、写出 projection `group.monoid (subgroup H)`、写长名，或打开 coercion（HOL 的 `Real.thy` 打开它）。
  - （Fable agent 2026-12-31 定的是 D 区自己在合一不中处按 7.2 再问一次，`concept_D_open_items_2026-12-15/fable/view_step_candidates.md`；
    作者改为交给 coercion、关着 coercion 时不支持，2026-12-31 12:48:12 UTC「好，定，准许」，代价见第 14 节第 124 条。）
- 引擎的报错里，D 区把 placeholder 印成用户写的样子（带结构；`k⇩∅` 印回 `k⇩∅`）。
- 没有声明类型、也没有 mark 的结构变量上的 `k⇘G⇙`，每处照 5.4 对类型还不知道的结构的规则读，即使语句别处说了 `G` 是什么：
  有这个符号或名字的 owner concept 不止一个（或有被 displace 的 indexed 常量）时是一个 node；只有一个候选时，也要它把 `G` 和写出的各操作数恰好各用一次才当场代入（5.3 (d)）；
  候选是表里有这个符号或名字的 owner concept（继承来的也算），所以时间随 concept 的层级涨。
  那里操作数的类型与 placeholder 的类型（全部候选的类型的 anti-unifier）相抵时，推断在那里失败，报 Isabelle 的合一错误，placeholder 照用户写的样子印；
  与它相合、却没有候选对得上时，报"没有候选对得上"那一段或它的变体（12.2），不是 Isabelle 的合一错误。
  时间还没有量（指引见第 14 节"读入与打印的时间"）。
- 文本本身已把 `G` 的类型定下、没有候选的结构的类型与它相合、而有候选的结构的类型带着它的 type constructor 时，仍报那个变体、请用户标 `G` 的类型（不记一个类型是从哪里定下的）。
- 带下标按类型读、`r` 的类型还不知道、也没有找到候选时立即报错；正在读的 header 查得到这个符号或名字时，提示给 `r` 标类型（12.2）。

### 5.9 只问类型对不对得上的读法

- 给 `concept_instance` 试线索用（C 区文件）：只答类型对不对得上。类型未定与类型已定的歧义算对得上；
  stage −200 的报错、没有候选、Isabelle 的类型错误、一起看（5.7）时没有哪种组合通过类型检查算对不上。它在不可见的上下文里跑，用 D 区自己的开关。
- 做法：在这种读法里，kind 在 `examine_final` 的一次回答里把仍未定的 placeholder 答成 dummy（`Pure.dummy_pattern` 作用到它的参数上），条件是：
  - 没有一组得出"没有哪种组合通过"，也没有一组停在做不下去的合一上；
  - 每个未定的 placeholder 都还有合一得上的候选；
  - 这一次没有新定下什么（它定下的每个 placeholder，拿到的类型已经是所选候选的类型的实例）。
  否则不答，等引擎把这一次定下的用上、再问下一次。所以 dummy 只在最后那一次给出；先由别的决定定下类型、随后才定得下的 placeholder 读成它的候选，不是 dummy。
- 对不上时不给 dummy：没有一个 placeholder 定得下的那一次之后，kind 照 5.8 报错，调用方把报错当作对不上。
- 之后的检查的 stage 照常跑，调用方拿到读出的项（C 区取其中读出的变量；D 区的判断比较读出的项、看其中有没有 dummy）；别的 node kind 的 node 先定不下时算对不上。
  它只定 `concept_instance` 的一条线索留不留，最后那一次读入照常跑完（第 14 节第 53 条）。
  （Fable agent 2026-12-31、2027-01-01 定，`concept_D_node_kind_2026-12-31/FABLE_DECISIONS_2.md`；作者 2027-01-02 07:50:27 UTC「接受，其余部分也一并准许」。）

### 5.10 structure term 写在命题的位置

- `Trueprop e` 里 `e` 的头是 trigger shape 时（写不写结构都算）：每个候选，若作用后的 β 范式是一个 `concept_instance` 定义出的常量或 view 的 projection 的完整应用，
  就包成 `λas. C (t as)`；之后由类型挑。`C` 是定义那个常量的 `concept_instance` 写的 concept；view 的 projection 取它通到的 concept
  （`Trueprop (group.monoid G)` 读成 `monoid (group.monoid G)`）。
  头写了结构（`k⇘r⇙ as`）时候选照 5.3 (c) 取。例：`G :: 'a group`、此处没有 implicit structure 时，`Trueprop (sub⇘G⇙ K)` 按类型读成 `group (group.sub G K)`。
- 两个都这样包着的候选之间，类型照没包着时那样分，与写出来的 `C e` 相同：比的是各自给出的结构的类型（`t as` 的类型），不是包了之后的 `bool`。
  所以 5.6 的先后只在靠前的那个的 entry 也匹配靠后的那个在此处给出的结构的类型时才起作用；
  给出的结构的类型不同、操作数又分不开它们时报歧义（12.2），不按先后取。
  包着的候选与没包着的候选之间不变，照 5.6：两者在这里都是命题。
  例（`A :: 'a wp1`、`F :: 'a wp6` 都标了；`wsub` 是 `wp1` 的带一个操作数的实例，`wp6` 有 field `wsub :: 'a set ⇒ bool`）：
  两个 mark 同一级时整条命题 `wsub K` 报歧义（4.7），不按先后读；分在两级时读成靠前一级的，`wp1 A` 在前是 `wp1 (wp1.wsub A K)`，`wp6 F` 在前是 `wp6.wsub F K`，不出声；
  `F :: 'b wp6` 时两者的操作数类型不同，照 12.2 类型未定的那一段报，请用户标操作数。
  Isabelle 的同名常量是类型自带的那一条，排最后（第 14 节第 115 条）。
  例（`A :: 'a wp1`、`A2 :: 'b wp1` 都标了；`wsame` 是没有操作数的实例，`wp1.wsame :: 'a wp1 ⇒ 'a wp1`）：
  整条命题 `wsame` 报歧义，不读成先写的那个 mark 的，与写出来的 `wp1 wsame` 一样；要 `A2` 的写 `wsame⇘A2⇙`，或在名字上写类型：`(wsame :: 'b wp1)`（写成 `wp1 (wsame :: 'b wp1)` 也一样）。
  `A`、`A2` 类型相同时，或实例的类型不随结构的类型变时（`wp1.wfull :: 'a wp1 ⇒ 'c wp1`），是 4.7 说的名字相同、实例化之后类型也相同的情形：同一级时报歧义，分在两级时读成靠前一级的。
  concept 不同的两条 implicit structure 各提供一个同名的实例、操作数的类型相同时也报这一段。
  （Fable agent 2026-12-27 定，`concept_D_open_items_2026-12-15/fable/wrapped_no_operand.md`；改之前在 cf866db 上量过，
  `concept_D_open_items_2026-12-15/wrap_probe/results4.txt`：`… ⟹ wsame` 不出声地读成先写的那个 mark 的，`… ⟹ P wsame` 报歧义。
  作者 2026-12-27 06:57:31 UTC「准许这两件」准许写入；实现于 contrib/concept 4489498。）
- `e` 的头是写明的常量（长名：`group.sub G H`、`int.group`、`X.G \<S>`），是 `concept_instance` 定义出的常量或 view 的 projection 的完整应用时，
  在 stage −200 读 mark 与记号之前就换成 `C e`，`C` 同上，此后处处与写出来的 `C e` 一样，写在 `e` 后面的 mark 也是（C 区文件第 12 节）。
  `e` 的各个参数照常判是不是要 `bool` 的位置（下面讲要 `bool` 的位置的那一条），这个常量也是一个按自己的类型判的头：
  整条语句 `group.sub G {x. ∃K. group.sub G K ∧ x ∈ K}` 读成 `group (group.sub G {x. ∃K. group (group.sub G K) ∧ x ∈ K})`。
  例：`group.sub G K ⟦structure⟧ ⟹ twice x = y` 与 `group (group.sub G K) ⟦structure⟧ ⟹ twice x = y` 读法相同，`assumes "group.sub G K" (structure)` 同样。
  （长名后面的 mark：Fable agent 2026-12-15 受作者委托定。）
- `e` 上写了类型时（写在整个 `e` 外面的 `(e :: T)`；写在头上、或头与它的一部分参数外面的也算）：
  - 头是写明的常量：只看头，不看类型，写的类型留在原处。`(group.sub G K :: 'a group)` 读成 `group (group.sub G K :: 'a group)`，
    后面的 mark 同样（`(group.sub G K :: 'a group) ⟦structure⟧`）。
  - 头是 trigger shape：找头时越过写的类型，与头是写明的常量时一样；写的类型不妨碍本节第一条那一步，只约束这个名字或符号自己的类型。
    每个候选拿没包着时自己的类型去对：写在头与它的前 i 个参数外面的类型，对的是候选作用到这 i 个参数之后的类型
    （整个 `e` 外面的，对的是候选给出的结构的类型；不读成 concept fact 的候选在那里是 `bool`）；写的类型里的 `_` 什么都对得上；
    与 5.5 那次单独的推断一样不带 coercion，也不插 major view 的 projection。
    对不上的候选在这一处出局；对得上的照写的类型定下自己的类型，然后照第一条包、由类型挑。
    写的类型在这一步用掉，读出来的与写出来的 `C (e :: T)` 相同。
    例（`G :: 'a group`）：`(sub⇘G⇙ K :: 'a group)` 与 `(sub⇘G⇙ :: 'a set ⇒ 'a group) K` 都读成 `group (group.sub G K)`。
    例（`A :: 'a wp1`、`A2 :: 'b wp1` 都标了）：`(wsame :: 'b wp1)` 读成 `wp1 (wp1.wsame A2)`，`(wnat :: nat ⇒ 'b wp1) n` 读成 `wp1 (wp1.wnat A2 n)`；
    `(wsame :: _ wp1)` 两个候选都对得上，照上一条报歧义。
    对得上的候选里没有读成 concept fact 的时，这一步不做：这个出现处是按写的类型读的普通的出现处（5.3），写的类型留在原处。
    写的是另一个候选的类型时读成那个候选（`F :: 'a wp6` 也标了时 `(wsub :: 'a set ⇒ bool) K` 读成 `wp6.wsub F K`）；
    没有候选是这个类型时是 Isabelle 的类型错误（`(sub :: 'b set ⇒ bool) K`：`sub` 的候选自己的类型是 `_ set ⇒ _ group`）。
    后面写了 mark 时 `e` 本来就是普通的出现处、候选不包，写的类型留在原处；定 `C` 的是同一批对得上的候选（本节讲 mark 的那一条）。
    12.2 类型未定的那一段在列出照本节包成 `λas. C (t as)` 的候选时请用户标操作数：候选行印的是整条命题的读法的类型，不是名字上能写的类型。
  （头是写明的常量的那一半：Fable agent 2026-12-16 受作者委托定。头是 trigger shape 的那一半：作者 2026-12-28 裁定原先的"写了类型就不做这一步"是 bug
  （09:29:01 UTC「那这不就是个 bug 吗？！」「准许，交给 Fable 设计做法」）；做法 Fable agent 同日定，
  `concept_D_open_items_2026-12-15/fable/typed_short_name.md`，取代 `typed_head.md` 的那一半。作者 2026-12-28 10:33:38 UTC「准许」准许实现与写入；
  实现于 contrib/concept 3090c18。）
- 照本节读成 `C e` 的命题不添 implicit structure（要添就写 `⟦structure⟧`）；在 header 里例外：整条假设 `q: "quotient N"` 照此读成 `C K` 时
  （写长名的 `q: "group.sub M N"` 同样），与写出来的 `C K` 一样给 notation（第 6 节）。
- 写在 `Trueprop e` 的 `e` 后面的 mark（`e ⟦structure⟧`、命题后面的 `(structure)`），`e` 的头是 trigger shape、不是写成 `C K` 的：
  在 stage −200 用这个 mark 前面的 implicit structure 读 `e`，照本节第一条看它的头的候选；至少一个候选读成 concept fact、
  读成 concept fact 的都给出同一个 `C` 时，这个 mark 就是 `C e`，处处与写出来的 `C e ⟦structure⟧` 一样（报错里引成 "C e"；
  不是 concept fact 的候选因类型对不上而出局，在剩下的候选里由类型推断挑）。没有候选读成 concept fact、或给出的 `C` 不同时，
  照旧报 12.4 的 `The term "e"⌂ marked as an implicit structure must be a concept fact`，不按先后挑。
  头写了结构而那个结构不提供这个名字或符号时，报 12.2 里这个出现处自己的那一句。
  `e` 上写的类型（整个 `e` 外面的；写在头上、或头与它的一部分参数外面的）不妨碍：找头时越过写的类型，与头是写明的常量时一样；
  写的类型留在原处，在 `C` 里面约束这个出现处，与写出来的 `C (e :: T) ⟦structure⟧` 相同。
  它只约束：头的候选里没包着时自己的类型对不上写的类型的不算（与不带 mark 时出局的是同一批，见上面 `e` 上写了类型的那一条），
  `C` 由剩下的候选定；写的类型的名字不选 concept（本节代价）。
  例（group 的块里，`P :: 'a pt0` 标了，`pt0` 与 `group` 各有带一个操作数的实例 `sub`）：`sub K ⟦structure⟧` 报 "must be a concept fact"，
  `(sub K :: 'a group) ⟦structure⟧` 读成 `group (group.sub \<S> K) ⟦structure⟧`。
  例（`A :: 'a wp1`、`A2 :: 'b wp1` 都标了）：`wsame ⟦structure⟧` 报 12.2 类型未定的那一段，末行 `Please annotate "wsame" with its type`；
  照做写 `(wsame :: 'b wp1) ⟦structure⟧`，读成 `wp1 (wp1.wsame A2) ⟦structure⟧`；带操作数的写 `(wnat :: nat ⇒ 'b wp1) n ⟦structure⟧`。
  （Fable agent 2026-12-28 定，`concept_D_open_items_2026-12-15/fable/wrapped_followups.md`；改之前量过，
  `concept_D_open_items_2026-12-15/wrap_probe3/results.txt`：照那一行写的 `(wsame :: 'b wp1) ⟦structure⟧` 报 "must be a concept fact"。
  作者 2026-12-28 08:57:35 UTC「准许，写进设计 D 并提交推送」准许写入；实现于 contrib/concept 1071c6c。）
  （定 `C` 的只是对得上写的类型的候选：Fable agent 2026-12-28 定，`concept_D_open_items_2026-12-15/fable/typed_short_name.md`，
  取代同日早先的"`C` 仍由头的候选定"。作者 2026-12-28 10:33:38 UTC「准许」准许写入；实现于 contrib/concept 3090c18。）
  说到 `e` 里面的某个写法的两句（另一个 mark 写在里面，12.2；里面的符号或名字只由后面的 mark 提供，12.2）把这个 mark 引成写出来的 "e"：那时 `C` 还不知道。
  例：group 的块里 `sub K ⟦structure⟧ ⟹ twice x = y` 与 `group (sub K) ⟦structure⟧ ⟹ twice x = y` 读法相同；
  `G :: 'a group` 时 `sub⇘G⇙ K ⟦structure⟧ ⟹ twice x = y` 与 `group (sub⇘G⇙ K) ⟦structure⟧ ⟹ twice x = y` 读法相同。
  注解仍要写 `C K`。（Fable agent 2026-12-15 受作者委托定。）
- 本节与 5.1、5.6、5.8、12.1、12.2、第 14 节说的"整条命题的位置"（`Trueprop e` 的 `e`）指每个**要 `bool` 的位置**，判法同 7.2（看头自己的类型，在类型推断之前）：
  - 一个应用的第 i 个参数，头自己的类型的第 i 个参数类型恰是 `bool`（展开类型缩写；类型变量不算）。头自己的类型：常量声明的类型（abbreviation 也算）、声明了类型的变量、写了类型的头。
  - 站在要 `A ⇒ T` 的位置上、没有作用的 λ 的体，要 `T`；位置约束与写在后面的 mark 透明。
  - 写出的类型也透明（binder 上的类型也算）：`(t :: T)` 的 `t` 要的就是外面那个位置要的，写出的类型从不让一个位置变成要 `bool` 的位置。
    `∃H :: 'a set. sub H` 读成 `∃H. group (sub H)`；`P ((λH. sub H) :: 'a set ⇒ bool)` 是 Isabelle 的类型错误。
    这一点与 7.2 不同：那里写出的 `(t :: T)` 是一个要 `T` 的位置，写的是要投影到的类型；这里写在名字上的类型是用户按候选自己的类型挑候选的写法（上面 `e` 上写了类型的那一条）。
  - 所以 `∧ ∨ ⟶ ¬ ⟷` 的两边、`∀ ∃`、`∀x∈S.`、`{x. …}` 的体、`if` 的条件都是；`Trueprop` 本身也是这样一个头，原来的规则是特例。
  - 不是的：D 区自己读的名字或符号的参数、头是 bound 变量的应用的参数（binder 上写了类型也一样；类型写在头上时照"写了类型的头"判）、类型是类型变量的位置（`=`、`≠`、`∈`、序对、`if` 的两支、`≡`）、不是命题的项的顶上（`term "sub H"`）、注解的槽。
  - 例（`group` 的块里）：`subgroup H ∧ subgroup K` 读成 `group (subgroup H) ∧ group (subgroup K)`；`subgroup⇘units⇙ H ⟷ subgroup H` 两边都读成 `group (…)`；
    `subgroup H = subgroup K` 仍是两个群相等。打印照同一判法问读回（8.4）。
  - （Fable agent 2026-12-30 定，`concept_D_open_items_2026-12-15/fable/proposition_in_formula.md`，起因是 concept migration 移植代数库的第 9 件；
    作者 2026-12-30 16:19:11 UTC「准许第 9 件写进设计 D 并实现，签第 115 条扩大」。
    写出的类型透明、头是 bound 变量的不算、长名换成 `C e` 后接着判它的参数：Fable agent 2026-12-31 定，`concept_D_open_items_2026-12-15/fable/bool_positions_choices.md`；
    作者 2026-12-31 10:47:58 UTC「准许 (a)(b)(c) 写进设计 D，签 (a)(b) 的代价」。）
- 代价：
  - 下面几种仍报 "must be a concept fact"，报错不说为什么：
    - concept 不同的两条 implicit structure 各提供一个同名的实例：在头上写结构（`sub⇘G⇙ K ⟦structure⟧`），在 `e` 上写类型（`(sub K :: 'a group) ⟦structure⟧`），
      或写 `C e ⟦structure⟧`；
    - 提供这个名字的 mark 写在后面：在头上写结构，或把那个 mark 写到前面（写成 `C e ⟦structure⟧` 时报 5.5 的那个错）；
    - 头写了结构、结构的类型在 stage −200 还不知道、有这个名字的几个 owner concept 给出的 `C` 不同：给结构标类型，或写 `C e ⟦structure⟧`；
    - `e` 是变量、头是别的常量或没有带齐参数的这种常量、不在要 `bool` 的位置上，或是注解：写 `C e ⟦structure⟧`；
    - `e` 上写的类型对不上任何读成 concept fact 的候选：改类型，或写 `C e ⟦structure⟧`（头只有一个候选、已当场代入时不报这一句，是写出来的 `C (e :: T)` 的 Isabelle 的类型错误）；
  - 头写了结构时，候选里既有读成 concept fact 的、又有别的类型是 `bool` 的，两者都对得上就是歧义，报 12.2 那几段；写 `k⇘C r⇙` 或给 `r` 标类型。
  - 要按实例的 concept 以外的 concept 读时（它的祖先或一个 refinement），mark 不报错地取实例的 concept，要写 `C e ⟦structure⟧`。
    `e` 上写了 refinement 的类型名也一样（`(sub K :: 'a comm_group) ⟦structure⟧` 的 mark 是 `group` 的），与 structure 子句的 `"K" :: "T"` 不同。
  - 不是 concept fact 的候选在 mark 下选不到：不带 mark 时读成它的命题，带了 mark 是类型错误。
  - 头是 trigger shape 时 `e` 上写的类型在 stage −200 对完就用掉，不带 coercion、不插 projection；它不是任何读成 concept fact 的候选自己的类型时这一步不做，
    是 Isabelle 的类型错误，报错不提实例自己的类型：12.2 的候选行上印的 `… ⇒ bool` 写在名字上就是这样（第 14 节第 116 条）。
  - 两条 implicit structure 给出的结构的类型不同、包了之后类型相同的实例名，在整条命题的位置上不带结构、名字上也不写类型时报歧义，报错只叫用户照抄候选行（第 14 节第 112 条）。
  - 照本节包着的候选与另一条 implicit structure 的同名、操作数类型相同的 `bool` 候选（或 Isabelle 的同名常量）之间照 5.6 的先后，不出声（第 14 节第 115 条）。

### 5.11 读搜索的 term pattern

- 给 semantic search 读 `any_scope` 为 true 的 term pattern 用（`contrib/Semantic_Embedding/ai-artifacts/PATTERN_PLACEHOLDER_PLAN.md` 第 3.2、4.2、4.5、10.1 节）：
  D 区的一个函数 `Concept_Notation.read_search_pattern`，从一个上下文与一段文本，到每棵读得出的 parse tree 的一个结果：
  检查过的项，与项里每个 placeholder 的候选、这一处是不是写成 `k⇩∅`。
  它自己设 pattern mode、不可见的上下文与 D 区自己的开关。开关不导出：别的读入都不受影响，别的代码留不下 placeholder；读出的项不进任何 theory。
  `any_scope` 为 false 时照常读，不经这个函数。
- 它是第 0 节第一条与"类型定不下来的一律报错"、2.4、3.5、5.6、5.7、5.8 的例外，只在这个函数里：
  1. implicit form 的出现处不问此处的 implicit structure 列表，也不问 Isabelle 的默认结构；文本里写的 mark 也不问。候选依次是：
     类型自带的那一条；
     表里有这个符号或名字的每个 concept 的 entry，`\<S>` 换成一个只属于这个出现处的 schematic 变量，类型是这个 concept 的类型；
     有这个符号或名字的每张实例的表的 entry，实例的参数换成这样的变量；
     这个符号的每个被 displace 的 indexed 常量，作用到一个类型还不知道的这样的变量上。
     各 concept 的先后在每个出现处相同。候选之间不排先后；owner concept 不挡 refinement 的；实例的表不看 structure term 的形状，也不按 lookup chain 试。
     这些只属于一个出现处的变量名字以 `_` 开头（`?_S4`；实例的参数如 `?_\<S>3`、`?_H3`），文本里写不出，同 placeholder 的专用名字（5.7）；
     所以它们与 pattern 里写的 schematic 变量不会重名，不论是哪一次检查造的。
  2. Isabelle 把名字读成自由变量时，那个自由变量不是候选（同 2.4，名字没有类型自带的那一条）；有这个名字的 concept 或实例的表一张都没有时，才照 2.4 读成它。
     mark 的 structure term 里的出现处也照第 1 条取候选，所以 5.5 的 "cannot be resolved inside" 那一句在这里报不出。
  3. explicit form 的候选不变（5.3 (c)、5.4），写出的结构是此处的 implicit structure 时仍用那几条的；`k⇩∅` 的候选不变（5.3 (a)）。
  4. 只有一个候选（或几个候选带类型的项都相同）、并且它把写的每一段恰好用一次时照旧当场代入（5.3 (d)）；其余成为 placeholder，类型是全部候选的类型的 anti-unifier。
     `k⇩∅` 总成为 placeholder，只有一个候选时也是。
     这里 placeholder 不定下，它的类型留在交回的项里。所以 anti-unifier 的新类型变量，在 5.7 说「不带 class」的地方：
     全部组成部分都属于 object logic 的 base sort 时带这个 sort（HOL 里是 `type`），否则仍不带。照常读时这个 class 由定下的候选的类型带来，5.7 不变。
  5. `case` 子句的 pattern 里（parse 出的项里 `Ctr_Sugar.case_elem` 的第一个参数）：implicit form 的候选只有类型自带的那一条；`k⇩∅` 不照第 4 条，照 5.3 (d)；explicit form 不变。
     HOL 检查 `case` 的那一步（stage 1）要在那里看到 constructor，看到 placeholder 就报错。
  6. placeholder 一个都不定下：不按类型定，不按先后定，不一起看；类型未定与歧义都不报错。D 区的 node kind 在这里不认任何 placeholder。
     placeholder 作为普通的 schematic 变量走过之后的各个 stage：插入 projection 的那一步按它的类型看它的各个参数位置（7.2），Isabelle 的 coercion 与类型推断把它当变量。
  7. 检查结束后，项里每个还在的 placeholder 的各个候选：类型与 placeholder 在项里的类型能合一的留下，取合一后的类型。
     - 不能合一的候选单独检查一次。写了结构时，结构那个参数上的类型要先能合一，不能就出局：写出的结构只按它自己的类型上的 concept 读（5.4），不为它插 projection 或 coercion。
     - 这次检查：一个与候选同类型的新变量作用到新的变量上，写了结构时结构那个参数一个，取合一后的类型，检查在那里什么都不插；每个操作数一个，各写上 placeholder 在项里给这个操作数的类型，整个写上 placeholder 作用完之后的类型；
       placeholder 的类型里的 schematic 类型变量在这次检查里是推断参数；在 pattern mode 下照普通的项检查，不带这个开关。
     - 检查通过，候选留下：交回的项是把检查过的项里那个新变量换回候选、再对各个新变量抽象，带着检查加在操作数上与结果外面的 coercion 与 major view 的 projection。
       候选自己的项不再检查，它里面的缩写不展开。检查不过，候选出局。
     - 这次检查照上下文自己的设置：开着 Isabelle 的 coercion 才插 coercion；major view 的 projection 照常插（同普通的语句）。
       coercion 关着、候选在操作数上与结果上的类型里又没有 concept 的类型时不做这次检查，直接出局；一次读入里，同一个类型的候选在同一个类型的出现处共用一次。
     - 一个候选都不剩时报错：12.2 的"没有候选对得上"那一段或它的变体、"no concept with the type" 那一段，几处各报一段，在带着 placeholder table 的上下文里印；
       implicit form 的出现处只印首行，不列候选，名字不加末行（12.2）。
  8. 文本有几棵 parse tree 时不报 "Ambiguous input"：每棵各照上面检查一次，读得出的各交回一个结果，次序固定；一棵都读不出时报错。
     各棵 parse tree 取自 Pure 在检查每棵 parse tree 之前调的那个由调用者设的函数（`Syntax_Phases.set_disambiguation`），不改 Pure；Pure 自己对每棵的那次检查照常跑。
  9. 在 parse translation 里对项的一个片段单独做一次检查的工具（4.2；Simpl 造 guard、Clean 的 cartouche）：
     那一次检查在这个函数 parse 用的上下文里跑，所以也照这个读法取候选、留下 placeholder；片段之外的 mark 它照旧看不见（4.2）。
     工具把检查过的片段或其中的子项放进项里，这些 placeholder 就站在交回的项里，带着那一次检查记下的候选，照第 7 条筛，与别的 placeholder 没有分别。
     - 做法：开关带着一个变量，里面是这一次读入到此为止的 placeholder table，与新的 schematic 变量从哪个数起取（indexname 里的数）。
       这个读法里的每一次检查，stage −200 从这个变量接着取数、接着往表里记，做完把两样写回去；检查的上下文从 stage −200 起带着这张表。
       parse 时用一个变量；之后检查每棵 parse tree 各用一个新的变量，从 parse 留下的值起。
     - 所以一次读入里，两次检查造的 placeholder、只属于一个出现处的变量都不重名，各次的表不用合并。
       它们与文本里写的变量也不重名，靠的是名字（第 1 条），不是那个数：片段的检查看不见片段之外写了什么变量。
       Isabelle 自己的类型错误里，片段留下的 placeholder 也照用户写的样子印（5.8）。
     - Pure 对每棵 parse tree 的检查（试读，9.1）在同一个上下文里，同样接着取、同样写回。它们的项 Pure 不留，记下的各项没有人查，只把后面取的数推高。不拦它们：
       它们取的数都在已有的之上，占不了别的检查记的项；它们在各条 parse translation 跑完之后才跑、在那一次 parse 交回之前跑完，
       不与结果要留下的检查同时跑，写回时盖不掉那些检查记的项。
     - 工具原样放回检查过的片段时（Clean）：片段里的 schematic 类型变量连同它的 sort，在对整棵树的那次检查里是固定的（Isabelle 原来就这样，它们不是推断参数）。
       placeholder 的类型里还开着的类型变量因此只放得进容许任何属于 base sort 的类型的位置。
       所在的位置要一个具体的类型时报 Isabelle 的类型错误，照常读也一样（片段自己留下类型变量，如 `‹?x + ?y›`）。
       所在的位置要一个 class 时也报；照常读时那个类型变量带着定下的常量的 class（`*` 读成 `times` 时的 `times`），那里读得出。写上操作数的类型就没有这样的变量。
       这些类型变量的名字是 Isabelle 在片段的检查结束时起的，可以与文本别处写的同名类型变量（如 `?'a6`）成为同一个；Isabelle 原来就这样，不是 D 区造的变量。
     - 工具改过检查过的片段的类型时（Simpl 把带 schematic 类型变量的类型都换成 dummy）：placeholder 的类型由对整棵树的那次检查从它的参数与它所在的位置重新推出，
       可以比片段自己那次检查推出的更一般；第 7 条照这个类型筛，候选各取合一后的类型。片段的检查插好的 coercion 与 projection 留在参数里。
       写出的结构的部分就是 placeholder 排在结构之后的那几个参数（5.7）。
     - 交回的项里仍有不在表里的 placeholder 时不是文本的错，是内部错误（`TERM`）：要工具给检查过的片段里的 schematic 变量改名、把检查过的片段留到下一次读入、
       或把结果要留下的检查并行着做才到得了，已知的工具都不这样。
- 交回的候选是闭项，不含 placeholder，类型变量都是普通的 schematic 类型变量；这个出现处读成它，就是它作用到 placeholder 在项里的参数上再 β 化简。缩写不展开。
  实例的 entry 要用写出的结构的部分时，这些部分在交回的项里排在结构之后、作 placeholder 的参数，候选对它们抽象。
  部分是结构里的一段在后面又写了一遍，那一段里的 placeholder 因此在交回的项里站在两处，是同一个变量、同样的参数，表里只有一项；那一段里的 placeholder 自己带部分时两处一样带。
  那一段里写的 `_` 在交回的项里是两个变量。只用结构、或只用那一部分的候选，读出来只留下其中一个；两样都用的候选（instance context 里 `notation` 绑的项可以既说到整个结构、又说到它的参数）读出来两个都在，这一处比写的多匹配。
  一个 placeholder 在交回的项里可以站在不止一处（上面的部分；stage 0 展开一个把参数用了两次的缩写），各处类型相同、参数可以不同，表里只有一项；
  读成某个候选，是每一处都读成它作用到那一处的参数上。
  一个 placeholder 可以只有一个候选（第 4 条的两种，或只剩一个对得上的）。
- 其余照常：mark 的读法与报错、命令的括号、类型的短名、5.10、stage −200 的各种报错；Isabelle 自己的类型错误里 placeholder 照用户写的样子印（5.8）。
- 不保证的（作者在 search 的方案第 3.2 节签的那几条，在 D 区这一侧的来由）：
  - 一个候选要在别处（不在它自己的操作数上、也不在它的结果外面）有 coercion 或 projection 才对得上，或被别的候选留下的类型排除时，留不下：
    Isabelle 的 coercion 按 anti-unifier 只推一次。5.7 的"等于把每个 placeholder 换成所选的项之后引擎对文本的读法"在这里不成立。
  - 写出的结构里还有 placeholder 时，不按它的形状查实例的表（第 13 节已有的那一条）。
  - `case` 子句的 pattern 里，只由 concept 的表给出的 constructor（块里的 `notation` 或 abbreviation 绑到 constructor 上）读不到；
    有几个 original constant 的符号在那里仍是 placeholder，HOL 报 "Error in case expression"。这两种只有照常读的那一遍读得到。
- 另外不保证的：
  - coercion 关着时，第 7 条的检查只在候选的结果类型本身是 concept 的类型时在结果外面插 projection。
    结果类型是类型变量、由操作数才成为某个 concept 的类型的候选，在要它的 major parent 的地方留不下；
    照常读同一个候选、操作数的类型都写出时插得上（插入的那一步单独推一个常量的应用的类型，对变量不这样做，7.2）。placeholder 自己在主检查里也一样。
    开着 coercion 时这样的候选留得下：major view 默认登记为 Isabelle 的 coercion，那次检查里 coercion 的推断把它插上
    （2026-12-29 实测，`concept_D_open_items_2026-12-15/search_timing/m2/coercion_probe.txt`）。
  - 第 9 条那种工具照检查过的片段判断或算出来的东西，是对着 placeholder 做的：Simpl 不为一个开着的出现处造随运算而定的 guard
    （`*` 读成 `times` 时的 `in_range (a * b)`），只造它的参数的。这个出现处读成那个运算、带着那条 guard 的定理，这个读法对不上，只有照常读的那一遍读得到。
    这个读法造出的 guard 就是 Simpl 为 concept 的运算造的那一种（Simpl 只为 Isabelle 自己的几个运算造 guard），所以读成 concept 的意思的定理对得上。
  - 这种工具既留着 parse 出的片段、又放进检查过的片段时（Simpl：语句里是 parse 出的表达式，guard 里是检查过的子项），用户写的一个出现处在交回的项里是两个 placeholder：
    候选相同，各在自己的变量上，各自选；两处「没有候选对得上」的段落相同时只报一段（12.1）。工具把检查过的一个子项放进两处时，同一个 placeholder 站在两处（讲交回的项那一条）。
  - 交回的项里 schematic 变量的 indexname 里的数：一段文本有几棵 parse tree 时比只有一棵时大；多于十棵时（Pure 把对它们的检查分组并行），
    或片段被工具单独 parse 而自己多于十棵时，随调度而变。各个结果在变量改名之下不变，次序不变。
  - 片段被工具单独 parse、自己有几棵 parse tree 而恰有一棵读得出，整条文本的 parse 又报错（它也有几棵读得出）时，
    交回的结果里混着只读了这个片段的结果：第 8 条取 parse tree 的那个函数分不出片段的树。
- 时间随表里有这个符号或名字的 concept 的个数涨：2026-12-18 量过，每个出现处每个 concept 约 4 µs，同一段文本照常读约 0.21 ms
  （`concept_D_open_items_2026-12-15/probe_search/results/RESULTS.md`）。第 7 条每次单独的检查与一次检查一样大；有几棵 parse tree 的文本要多检查几次（第 14 节第 117 条）。
  一条文本里出现处很多、操作数的类型又都没写时，时间比线性涨得快：
  20 个 concept 有这个符号，1、5、20、50、100 个出现处读 0.20、0.62、2.8、9.9、32 ms；每个操作数都写了类型时到 200 个出现处每处 143 至 194 µs
  （cslh19，2026-12-29，`concept_D_open_items_2026-12-15/search_timing/reader/`、`profile/`）。
  多出来的在 Isabelle 的类型推断里：这些出现处的推断参数连成一串，收尾时项里每个类型都沿这串走到头；Isabelle 自己读 `?x0 + ?x1 + …` 也这样涨。这个读法不为它改。
  第 9 条不加随出现处或语句的条数涨的开销：每次检查多读一次、多写一次那个变量，往一张带着这一次读入前面各次检查的项的表里记。工具自己对片段的那次检查不是 D 区的。
  量过：k 段单独检查的片段，这个读法每段比照常读多 20 至 50 µs，不随 k 涨（1 至 100 段，`search_timing/m2/results_parts.txt`）。
  第 14 节"读入与打印的时间"的指引不管这种读法；它的时间在 search 的方案第 9 节里签。
- （Fable agent 2026-12-28 定，`concept_D_open_items_2026-12-15/fable/search_reader_rev11.md`，在 2026-12-17 的 `fable/search_reader.md` 之上；
  作者 2026-12-22 04:19 UTC 在 search 的方案里签第 3 节「同意」；2026-12-29 08:35:33 UTC「准许把 5.11 写进设计 D」，只印首行的两句同时「批准」。
  第 9 条、第 4 条讲 sort 的一句、第 1 条讲 `_` 的一句：Fable agent 2026-12-29 定，`fable/parse_translation_record.md`（作者 12:46:43 UTC「准许，交给 Fable 设计保存记录的补法」）；
  第 7 条两处写准、讲交回的项那一条加的两句、"另外不保证的"里讲 coercion 的一条、讲时间的两句：同一个 rev11 文件第 4、8、9、10 点；
  这些一起：作者 2026-12-29 14:23:01 UTC「准许写进设计 D」。）

## 6. 读 concept 的 header

- 读 X 的 header 像在 X 的块里：一条 implicit structure `(\<S>, X)`，用 X 将要有的表（由此刻已知的部分算出）。
- header 里每条整条是"concept 谓词作用到一个 structure term"的命题都给 notation，有没有 mark 都一样，不搜索、不拆：
  "整条"指去掉 `Trueprop`、类型约束与 mark 的常量、展开写出来的 abbreviation 与 composite name 之后就是这个形状；`∧`、`∀`、`⋀`、`⟹`、`⟶` 底下的不算。
  展开只用来判这个形状、分第 2 类与第 4 类，交去检查的仍是写出来的命题；abbreviation 不论是用户的还是库的都展开。
  缘由：检查过的命题里它们都已展开，X 建好的表照检查过的命题认这样的假设；读 header 时认出的要与它是同一批。
  A 区封闭时为 payload 带着的自由变量加的 `⋀`，在这个名字由表读走时不算：照读出来的命题判。
  说 `\<S>`（可套 major chain 上的 projection）的是第 2 类；说别的结构的是第 4 类；只是一个 structure term、照 5.10 读成 `C K` 的整条假设同样算，
  头是 trigger shape 的（`q: "quotient N"`）与写长名的（`q: "group.sub M N"`）都是。
  头上、头与它的一部分参数外面写了类型的也是（`q: "(quotient :: 'a set ⇒ 'a group) N"`，5.10）。
  major parent 与 header 里带名字的 view 总给 notation。
- 第 2 类的假设先在 `\<S>` 已固定成 X 的类型的上下文里单独检查，projection 由插入 projection 的那一步补上。
- 基础的表：除第 4 类之外的一切（major parent、第 2 类、X 自己的 field 与带名字的 view）。
  每条假设看得到整张表（含写在它后面的假设带来的），只有第 4 类的假设自己的 structure term 例外：它们按书写的先后，用基础的表加写在它前面的第 4 类假设读；
  这条假设自己与写在它后面的第 4 类假设带来的符号在它的 structure term 里用不上（写在后面的第 2 类假设在基础的表里，用得上）：
  类型自带的那一条对得上时悄悄读成它，否则报错（第 14 节第 59 条）。
  没有任何候选、而写在它后面的第 4 类假设里有提供这个符号的：报 12.2 的 header 那一句，下标里写其中按书写的先后第一条的 `C K`。
  写在后面的那条假设写成 `C K`（含长名）时照它写的；经缩写写的、`C` 上写了类型的（`(C :: T) K`），写展开之后的 `C K`；
  头是 trigger shape 时写 `C e`（`e` 照它写的样子），`C` 照 5.10 由它的头的候选定：
  至少一个候选读成 concept fact、读成 concept fact 的都给出同一个 `C`。它的头用报错的这条假设读到的那张表读，不等轮到它；定不出一个 `C` 的不算。
  没有这样的假设时（只由这条假设自己带来的符号也是）报"没有写结构、没有任何候选"那一段。
  （头是 trigger shape 的也算：Fable agent 2026-12-16 受作者委托定。）
- 第 4 类的 structure term 的类型只能含 X 的类型参数。
- X 的 header 里，此刻 X 的表读不了的名字是固定的变量：`\<S>`；X 自己的 field；
  view 的名字（都是固定的变量；读第 i 个 view 的 `where` 时，表里有第 1 到 i−1 个带来的符号，
  写第 i 个或其后的名字报 A 区"循环引用""尚未定义"那两句）。
  另有两种名字不经表读，是没有固定的自由变量，由 A 区封闭成 `⋀`：不在 overloaded name table 里的名字；在 overloaded name table 里、而 X 的表与这条命题里的 mark 都不提供的名字（2.4）。
  X 自己的 field 与带名字的 view 带来的符号经 X 的表读（`X.mult \<S>`），裸写的名字是固定的变量，A 区导出之后两者是同一个项。
  继承的名字经 X 的表读（带着 projection），读出的命题里没有封闭它的 `⋀`（A 区封闭时加的那个在 stage −200 去掉，2.4）。
- concept 的短名同时是表里的某个名字时，以它为头的 header 假设被拒绝，要写长名。
- `where` 的右边用 major parent、第 2 类、自己的 field 与写在前面的 view；只由这个 view 自己、后面的 view 或第 4 类带来的符号或名字在那里用不上：
  类型自带的那一条对得上时读成它，不出声，否则报错（第 14 节第 60 条）。
- header 假设的每条命题、每个 `where` 的右边各是一条语句：写在它里面的 mark 只管它自己，在它里面排在 concept 自己的表前面；
  structure term 提到被绑定的变量的照旧只管那个 binder 的体。别的命题（同一个假设名下的也在内）、concept 的块与表都不受它影响。
  没有声明的变量由 A 区封闭；说到这种变量的 mark 管整条命题，与别的管整条命题的 mark 同一级、按书写的先后（4.3）。
  整条就是 `C K` 的命题仍给 header 的 notation。
  例：`N` 是 field 时，`assumes h: "⋀x y. group (quotient N) ⟦structure⟧ ⟹ … x * y …"` 里裸写的 `x * y` 读成 `quotient N` 的乘法。
  - 一个假设名下的几条命题（`ax: "A" "B"`）各是一条语句：各是定义里的一个合取、一条定理，没有声明的变量各自封闭；
    假设的名字只管 fact 的名字与 attribute，不管读法。
  - 例：`H` 是 view（`H: "'a group"`）时，`assumes ax: "group H ⟦structure⟧ ⟹ x * y ∈ carrier" "inv x ∈ carrier"`
    的第二条命题里，裸写的 `inv` 与 `carrier` 照 concept 自己的表读，与没有这个 mark 时相同；
    要 `H` 的，就在这条命题里写注解 `(inv x ∈ carrier) ⟦structure: group H⟧`、再写一次 mark，或写下标（第 14 节第 61 条）。
  - A 区一个 `assumes` 子句一起做一次类型检查、每个 `where` 的右边各查各的，不采用整条语句交回的 mark。
    检查一个子句时 A 区用 Pure 的 `Proof_Context.separate_statements` 在上下文里设一个标志；D 区据此把子句里的每条命题当作单独检查时的语句来读，
    子句里共用的只有类型推断与 placeholder（连同对它们的决定）。对没有声明的变量，这样推出的类型与逐条查相同。
  - 同一个子句里共用的 `for` 变量只有一个类型，由这个子句的各条命题一起推出；所以一条命题的读法（包括它的 mark 带来的读法）
    可以经这个类型改变同一子句里别的命题的读法，mark 本身不进别的命题的 implicit structure 列表（与 `lemma … for x`、4.8 的 `inductive` 相同）。
  - header 的 `for` 变量上的 `(structure)` 报 12.4 的拒绝；拒绝由 D 区的一个函数给，带着用户写的关键字，A 区在固定之前对 parse 出的列表调它。
  - 后果：header 的错一次只报最先碰到的一处，后面的要等它改掉才报；同一次检查里还没定的 placeholder 一起报。
    碰到的先后不全照书写的先后：`where` 的右边、第 2 类与第 4 类假设的单独检查都先于各子句的检查（第 14 节第 58 条）。
- 注解 `t ⟦structure: C K⟧` 在 header 的假设与 `where` 的右边里照常可用。
  `+` 项的 mixfix 的位置上的 `(structure)` 报错，field 与 view 都一样：A 区的 Bad syntax，`⌂` 指那个 `(structure)`（A 区文件 1.2、12.1）。
- 读 header 时认出的第 2 类与第 4 类假设，必须就是 X 建好的表认的那一批；不是时 header 被拒绝（12.3）。
  读 header 时照写出来的形状认（上面"整条"那一条、5.10），X 建好的表照检查过的命题认（parent 边，与说别的结构的假设）。
  A 区检查完各子句之后，D 区逐条命题比较这两种认法；最先不同的那条假设报错，报错里写这条假设检查之后的那条 concept fact，用户照着把它写成 `C K`。
  比较不重读任何文本。
  两边不同出在假设的类别要读了才看得出的地方：
  (1) 整条假设只是一个名字或符号（可带参数，5.10），X 的表或 Isabelle 把它读成展开是 `C K` 的 abbreviation；
  (2) 写出的 `C K` 的 `K` 里有一个读成 abbreviation 的名字，展开后 `K` 是 `\<S>` 套着 major view 的 projection；
  (3) 整条假设的头是只由写在它后面的第 4 类假设带来的符号，照 5.10 读成 `C K`。
  (4) 整条假设写成 β-redex，化简之后才是 `C K`：照抄 12.2 的 λ 候选行写成整条假设就是这样。
  例：group 的块里 `abbreviation "ab ≡ comm_group \<S>"`、`abbreviation "cq N ≡ comm_group (quotient N)"`、`abbreviation "mon ≡ group.monoid \<S>"`，
  后代的 header 写 `a: "ab"`、`q: "cq N"`、`cm: "comm_monoid mon"` 都被拒绝；
  写 `a: "comm_group \<S>"`、`q: "comm_group (quotient N)"`、`cm: "comm_monoid \<S>"`。
  例（(4)；`\<S>` 上两个 concept 各给实例名 `w3k` 一个项）：`q: "(λx0. w3b (w3k⇘w3cm \<S>⇙ x0)) {}"` 被拒绝，
  报错给 `"w3b (w3k⇘w3cm \<S>⇙ bot)"`；写结构的 `q: "w3k⇘w3r2 \<S>⇙ {}"` 读得通。
  （(4)：2026-12-28 量过，`concept_D_open_items_2026-12-15/wrap_probe3/results.txt`；Fable agent 同日接受，`concept_D_open_items_2026-12-15/fable/wrapped_followups.md`。）
  （Fable agent 2026-12-16 受作者委托定，`concept_D_open_items_2026-12-15/fable/unsigned_G4.md` 第 6 节；文案作者 2026-12-16 批。）
- 后果：header 里 `k⇘r⇙` 的 `r` 类型还不知道、或是 X 的类型（X 是 refinement）时，按类型找不到 X 的条目（按类型找的只有已经存下的 concept），
  与在 X 的块里读法不同：读成别的 concept 的，或报错（§14 第 28 条）。
- 后果：`assumes h: "group K ⟹ x * y = y * x"` 的前提不给 notation；`c: "comm_monoid \<S> ∧ finite carrier"` 什么都不带，写成两条假设。
- 继承的、与 Isabelle 的常量同名的名字（`inv`、`sup`、`norm`）在只靠它们定类型的 header 假设里要标一次类型；
  继承的那一条类型对不上、Isabelle 的常量对得上时读成 Isabelle 的常量，不出声（第 14 节第 57 条）。
- 与 A 区的调用次序：(i) D 区登记 X 自己的 overloaded symbol 与 X 自己声明的名字；(ii) 类型层声明 X；
  (iii) A 区 parse 并封闭，D 区认出给 notation 的假设、检查第 2、4 类、建表，A 区按子句检查假设（每个子句一次）；(iv) 导出；(v) 存各部分并印符号列表。

## 7. major chain 上的 projection：自动插入与 composite name

### 7.1 major parent 的表怎样并进来

- major parent 的表经 major view 的 projection 并进来，符号与名字都并：群的块里 `Units`、`Units⇘G⇙`（`G` 是群）读成 `monoid.Units (group.monoid G)`，也印回 `Units⇘G⇙`。
- header 里 structure term 是 `\<S>` 外套一串 major chain 上的 projection 的假设，与说 `\<S>` 的假设同样处理。major parent 不写 qualifier。
- 把一个结构按祖先的 concept 读（`structure "G" :: "_ monoid"`、`Units⇘monoid G⇙`，`G` 是群）：对 `G` 单独的那一次推断知道它的类型的 owner concept 时，
  把那串 projection 复合到 `G` 上，复合到被点名的 concept 的类型的 owner concept 为止（`structure "G" :: "_ comm_monoid"` 也是 `group.monoid G`）；
  不知道时 `G` 照写的放进去，缺的 projection 由 7.2 的那一步补。
  类型层提供"一个类型的 owner concept"与"两个 concept 之间的那串 projection"两个函数。

### 7.2 直接写长名时自动插入 projection

- 问题：`monoid.Units G`（`G` 是群）是类型错误。
- D 区在 stage −200 的插入 projection 的那一步总是开着，排在 Isabelle 的 coercion 之前，与它并存；major view 的 projection 同时登记成 Isabelle 的 coercion，
  `Concept.thy` 不打开 `coercion_enabled`。开着 coercion 的 theory 里，−100 的 coercion 补上那一步管不到的位置：
  参数里有一个只经 concept 才知道、没有声明类型的结构时，如 `group H ⟹ monoid.Units (if b then G else H)`。
- major view 的 projection 在第一版就登记成 Isabelle 的 coercion。feature coercion 修好 Isabelle 的 coercion 之前，
  开着 coercion 的 theory（Complex_Main 打开了 `coercion_enabled`、登记了函数的 coercion map，所以 import 它的 theory 都是）里有三类文本读错：
  没写类型的 bound 变量（`∀H∈S. units H = {} ⟶ H = K` 读成 `∀x∈S. units (g2m x) = {} ⟶ g2m x = g2m K`，比写的弱，因为 projection 丢掉 field）、
  只出现在多态或要推断的位置的变量，这两类不出声；一条语句拖垮另一条：报错，但报错指向别处。
  给用户的建议：binder 的变量是结构时写出它的类型；用户文档的文字见 12.10。
- 它是类型推断之前的一次改写：在一个要 concept C 的参数位置上，给的项属于 C 在 major chain 上的后代时，套上那一串 projection。不用 placeholder，不改 Pure。
- 一个位置要哪个 concept，看头自己的类型：常量（含 abbreviation）、上下文里声明了类型的变量、类型槽里有类型的 bound 变量与 λ、
  D 区的 placeholder（按它记下的类型）；写出的 `(t :: T)` 也是一个要 `T` 的位置（所以 `[of G]`、`[where S = G]`、`rule_tac` 都管到）；
  参数的类型是类型变量的位置（`=`、`if`、pair、`concept`）不插；list 与 set 里面不插。
- 给的项属于哪个 concept，只看它自己：声明的、写出的、类型槽里的类型。
  复合的式子、头的类型说明不了结果的（`monoid.Units (id G)`、`fst p`、`Gs ! i`、`if`、`let`、`case`、`SOME`）：
  只当"不论文本没定下的类型取什么值，它都属于某个后代"时才套；做法是取这个参数的拷贝，把外面管得着的推断参数换成独立的固定的类型变量，
  做一次不带 coercion 的普通推断，成功且结果是 concept 的类型就是那个 concept，失败就不插。
- binder 上写的类型（展开缩写后含 concept 的类型）先抄进 λ 的空的类型槽（逐个 curried 的 binder）；之后 bound 变量的 concept 从类型槽取。
- 没有声明类型的变量：取它被给到的各位置里最靠后代的 concept，当这些位置在一条 major chain 上时；否则 Isabelle 报它自己的类型错误。
  D 区的读入造出的位置与 placeholder table 里的候选也算进去。只用 major chain，从不插 header 里带名字的 view 的 projection；有两条路时取 major parent 的。没有新文句。
- 性质：普通类型推断读得出的文本一个都不改（例外：有几棵 parse tree 时可能从读得出变成 "Ambiguous input"，第 14 节第 62 条）；重复做结果不变；不依赖书写的先后；
  它单独读得出的文本，之后任何"不改动类型正确的项"的 coercion 引擎都不改它的读法。
  例外：开着 coercion 时，把 binder 上写的类型抄进类型槽可以改变一个读法：
  `∀H :: 'a grp. H = M`、`∀H :: 'a grp. Qs {H}` 从（coercion 下）读得出变成类型错误，与 `fixes H :: "'a grp"` 时相同。
- 一个 projection 丢掉一个类型参数时读出更一般的类型，`definition` 里多一条 "additional type variable" 的 warning。
- 性能的要求：读入时的一次检查里、打印一个项时，每个常量只算一次各参数位置要哪个 concept、结果属于哪个；
  算好的用完就丢，不存在 theory 的数据里；一次遍历处理全部变量；读入与打印都有提前返回。
  不存的缘由：算出的结果取决于常量在当时的上下文里的类型和类型层的"一个类型的 owner concept"，两样都会变，存下来的会过时。
  这一步的时间见第 14 节"projection 的插入"。

### 7.3 composite name

- 每个拥有类型的 concept X，从 X 起、长度至少二的每串 major chain 上的 projection 有一个 composite name `X.P`（最外层的 projection 是 `Y.P`）：
  `group.semigroup G` 就是 `monoid.semigroup (group.monoid G)`。X 有 `max(0, d(X)−1)` 个（d(X) 是从 X 的类型沿 major chain 到顶经过的 projection 的个数），只沿 major chain；refinement 没有；写了 `(no_type_reuse)` 的算拥有类型。
- 它只是记号：读入时展开；逻辑、定理、simp、selector simproc、Sledgehammer 都看不到它。
  不用普通的 abbreviation（它在打印时的折回早于 D 区的打印，会让 projection 藏不掉、`x * y` 印不回）。
  类型层把它登记成只在内部的 print mode 下的 abbreviation（右边是那串 projection），没有 `_def`（登记法与它的缘由在类型层文件 3.3）。
- 它登记在 `X.` 之下，不是表里的名字。与 field 或 view 同名报"field 或 view 不能叫它 major chain 上的 concept 的名字"的那一句；块里的 definition、abbreviation、nested concept instance 与 view 的 projection 的基名同名报
  `The constant name … is already bound to the constant …`（A 区文件）。
- stage −200 的第一个动作是展开整批项里的 composite name（D 区按写法比较 structure term）。
- 打印：D 区打印的最后一步把直接套着的一串印成 composite name，走整个输出、下标里也做，取登记过的最长的一串；藏掉的 projection 断开一串；
  `show_abbrevs` 关着或在 abbreviation mode 时不做；候选行也做。没有 D 区的 theory 照 Isabelle 读它；用户的 abbreviation 里提到它时照常折回。
- 报错与 warning 里照写法引的 structure term 不折（那里的常量还没有类型，D 区只折每个 projection 都带着函数类型的一串）：
  用户写的 composite name 在那里印成它展开的那串 projection，其中的 projection 照常隐藏。
  例：`G` 声明成群时 `group.semigroup G` 印成 `monoid.semigroup G`，与检查过的同一个结构印的一样；`show_concepts` 开着时印成 `monoid.semigroup (group.monoid G)`（第 14 节第 63 条）。

## 8. 打印

### 8.1 保证

- 一切多态的变量与常量的类型都正确标注时，印出来的 notation 读回去就是它所来自的那个运算，绝不读成另一个候选。
- 打印时藏掉的 projection、下标里省掉的 projection，读入时补回来。文本有几棵 parse tree 时可能出 Isabelle 的 "Ambiguous input"，不会读成另一个项。
  读入再打印不必还原文本。检查过的项里从不印 mark。
- 打印对"什么算数"没有自己的规则，每个判断都调读入的函数；保证由构造给出，不另把印出的文本读一遍。

### 8.2 打印处的 implicit structure

- 与读入同一张列表，照打印的上下文带着的：当前证明块的 mark、命令的括号（经读 mark 的那一遍读；读不出的不算）、这条语句已读的部分的 mark（2.4）、
  外层的 mark、块的结构、默认结构、类型自带的那一条。
  被印的项自己的前提从不添 implicit structure。
- 一次检查里管整条语句的 mark 只带到这次检查的末尾；检查只交回项，这些 mark 不漏到检查之外。

### 8.3 printing table

- 行由建好的表、实例的表、original constant 与被 displace 的 indexed 常量算出，缓存、去重；不是 theory 的数据，不参与合并，不由命令写。
  一行有：头上的常量、项的 pattern、符号或名字、结构的 pattern（可以没有）、给出它的 concept 的集合。名字的类型自带的那一条不给行。
  行的项的 pattern 是 entry 的项把 `\<S>` 换成新变量、作用到各槽的新变量之后的 β 范式；结构的 pattern 是其中 `\<S>` 那一位。
- λ 的 entry 照作用之后的 β 范式匹配；只有头是常量、每个槽都用到时才有行。
- 按前缀匹配：多出的参数留着作用（名字只匹配结构的参数，`monoid.mult G x` 印成 `mult x`）；
  参数不足的中缀的运算印成 section（`(*)`、`(*) x`、`(*⇘K⇙)`）；
  参数不足、又不是中缀也不是 binder 的 overloaded symbol，缺的参数用新的约束变量补成 λ 的语法印出，从不在项里造 λ；binder 的不这样补。
  名字的项的 pattern 不带参数的位置。打印的翻译是读入的钩子的逆。
- 下标里可以省掉 K 正上方的 projection，只在印出的文本定得下 K 的 concept 时：隐藏那一步推得出，或写成 `k⇘C K⇙` 且 C 在 K 的类型上
  （给出这一行的各个 concept 从最一般的试起，再按全名的次序，取第一个使 `k⇘C K⇙` 读得回来的）。
  这按 `K` 本身判断，与 `K` 印成什么无关：下标里的写法都是读入当场定下的（8.4），读入读出的就是 `K`。
  - 隐藏那一步推不推得出，不等各个运算的写法定下来，在这样一份文本上判断：printing table 有行匹配的运算一律当作折回了的，
    只留每个匹配它的行都当作操作数的部分，它的头在各参数位置要的 concept 与它的结构都不算；binder 照折回时那样打开。
  - 这份文本留下的每一处，印出的文本里都有，所以在它上面推得出的，在印出的文本上也推得出；反过来不一定：
    有行匹配、却没有一种写法读得回来的运算照 stock 印，它的头要的 concept 这里没有算进去，别处的下标因此可能多写出 projection 或写成 `k⇘C K⇙`，
    读回去仍是同一个项（第 14 节第 64 条）。
- 实例的表的 entry 给出结构的 pattern 是实例的 structure term 的行；只在那个 pattern 完全实例化时才试写出结构的两种写法；
  不带 ambient structure 的参数的 entry 印成不带下标的或 stock 的。

### 8.4 印一个运算的四步

1. 匹配 printing table 的行。
2. 不带下标的写法：在此处按运算的实际类型读 `k`、恰好选中这个运算时才印；这是唯一的规则，与 `show_types` 无关。
   名字还要求这个标识符不是固定的变量、关键字或可见的 bound 变量的名字。
   几个符号或名字都可以时：implicit structure 最靠前的，然后符号先于名字，然后表里的先后。
3. `k⇘K⇙`、`k⇘C K⇙` 与 `k⇩∅`：先问文法里有没有粘成一个定界符的 `k⇘`、`k⇩` 或 `k⇩∅`，有就不印那种写法
   （只在打印时现查，不缓存，登记 notation 时不查）。
   名字的 explicit form 另要两个条件：这个标识符不是当前文法的关键字；名字带下标的那条产生式在当前的文法里
   （`unbundle no concept_name_subscript_syntax` 之后不印这种写法）。
   写法：`k⇘K⇙`，否则 `k⇘C K⇙`；`k` 是符号的每一行另试 `k⇩∅`（它不写结构，不看这一行的结构的 pattern）。每种只在读回去恰好是这个运算时才印；
   省掉 major view 的 projection 的写法要满足 8.3 的条件，`show_concepts` 下不省。explicit form 从不要求 concept fact。
   先后：(一) K 是此处的 implicit structure（与某个生效的 mark 写出来的 structure term、或块的结构相同）的在前，列表靠前的先；(二) structure term 小的先，`k⇘K⇙` 先于 `k⇘C K⇙`，`k⇩∅` 排在 (一) 之后、(二) 的其余之前；
   (三) 同一个结构、不同的符号或名字，照第 2 步里它们的先后；(四) structure term 的头上的常量的全名的字母序。global concept instance 没有特别的规则。
   例：没有 mark 时 ring 的加法印成 `a +⇘R⇙ b`；`plus m n` 在那里读不回时印成 `m +⇩∅ n`。
4. 否则印 stock 的写法。concept 的机制在此处接管这个常量的短名时（读入把这个名字当 trigger shape，并且某个 implicit structure 的候选排在 Isabelle 的读法之前），
   印限定的名字（`Hilbert_Choice.inv f`），不印 `inv⇩∅ f`；这在打印时经 Pure 的一个只否决的通用的钩子从读入的候选算出。
   这只按名字判断、不看类型，与 Isabelle 自己对被挡住短名的常量一样（第 14 节第 65 条）。
   嵌套的 context 里的常量（2.4）不需要另外的规则：`group.dH \<S> H` 在层里印成 `dH`，`group.dH \<S> G` 印成 `dH⇘\<S>⇙ G`；层里另标了同一个 concept 的结构时也是。
- 写出的结构（`k⇘K⇙` 与 `k⇘C K⇙` 里的 `K`）与项的其余部分一样印：里面的每个运算照这四步各自定写法，符号与名字都一样；
  它里面的操作数、再写出的结构也算在里面。
  那里的每种写法另要一个条件：读入在 stage −200 当场代入它（5.3 (d) 的那个判断，打印不另有规则）；
  没有这样的写法的运算照第 4 步印。
  只走选中的那个写法的结构，每处一次：各个写法排定先后之后才走排第一的那个的结构，不为落选的写法走。
  - 缘由：读入先读下标里面的，再拿读出的 structure term 比此处的 implicit structure、对它单独推断类型（5.3 (c)、5.5）；
    里面每一处都当场定下时，读出的就是 `K` 本身，外面那个写法验的正是它；
    里面留着 placeholder 时读入认不出它是此处的 implicit structure，外面会按类型读成另一个候选。
  - 按类型读的 `k⇘K⇙`，`K` 的类型不由它的变量的类型定下时，只在读入当场定下它时印，下标里外都一样：
    候选建在读入对 `K` 单独推断出的类型上（5.5：`K` 里的常量各取它的类型的一份新的实例，λ 的类型未知；
    变量照实际类型，是 8.1 的前提，打开的 bound 变量也照实际类型），恰有一个、或几个带类型的项都相同才印；
    那个类型只是一个类型变量时不印。不印的照旧试 `k⇘C K⇙`，它的候选不随 `K` 的类型变。
    - 类型由变量的类型定下的 `K`：变量；头是变量的；头是常量、类型推断给它的类型（它声明的类型或此处的约束）里结果的每个类型变量都出现在某个这样定下的参数的类型里的
      （`group.monoid G`、`sub⇘G⇙ H`、没有类型变量的 `int_ring`）。这样的 `K` 单独推断出的类型就是实际类型，打印不另推断，印法照旧。
      其余的：头上的常量的结果类型里有它的参数定不下的类型变量（`free_grp :: 'a group`，`pw :: nat ⇒ 'a om` 的 `pw n`），或定它的那个参数是 λ。
    - 缘由：读入在 stage −200 只凭 `K` 自己给它定类型，不看出现处（5.5），整条语句的推断后来给这个常量的类型那时用不上；
      照实际类型取候选，候选可以比读入看到的少，印出的写法在读入那里成为 placeholder（上一条）。
      这样的常量的类型读的人也看不到：Isabelle 从不在文本里印常量的类型（`show_types` 只标变量）。
    - 例：owner concept om 没有 `half`，`nat om` 上的 natm、`int om` 上的 intm 各有（3.7）；`pw :: nat ⇒ 'a om`。
      `natm.half (pw n) 3` 印成 `half⇘natm (pw n)⇙ 3`，不印 `half⇘pw n⇙ 3`（读入单独看 `pw n` 是 `?'a om`，natm 与 intm 都是候选）；
      om 自己的 `⊞` 照旧印成 `x ⊞⇘pw n⇙ y`；`G :: nat om` 时照旧印成 `half⇘G⇙ 3`。
    - 不给这样的常量印类型，不代替 `k⇘C K⇙`，也不加在选中的写法上（`half⇘pw n :: nat om⇙ 3`、`half⇘natm (pw n :: nat om)⇙ 3`）：
      - 类型分不开的情形仍要 `k⇘C K⇙`：同一个类型上两个 concept 各有这个符号或名字（5.4 的 div_monoid 与 suffix_monoid），theory 合并之后 refinement 改绑的那一条（5.4）。
      - `show_markup` 开着、`show_types` 关着时（交互模式的默认）Isabelle 把印出的类型约束变成 markup，文本里没有；常量的类型那时已经是它自己的 markup。
        D 区不另设一条只用于输出的产生式把它印成文本：那是绕开 Isabelle 的这个开关，同一个项里只有下标里带着类型。
      - 印出的类型里有上下文没有声明的类型变量时，读入给它默认的 sort，常量要 class 时读不回来；不写类型时由推断定。
      - 选中的写法已经定下候选；类型只多定下常量的类型实例，这与不在下标里的多态常量（`length [] = 0`）是同一件事，照 8.1 的前提，印法照 Isabelle。
      - D 区自己的报错照旧把结构的类型印成文本（候选行的 `if free_grp :: nat group`，5.5、12.2）：那里的上下文是 D 区自己的。
    - 操作数位置上的这种常量（`0`、`1`、数字、`[]`、`None`、`{}`）不特别处理：它们的类型由整条语句的推断定，
      定不下时读入报错、从不挑一个候选（5.7、5.8）；读不读得回来照 8.1 的前提，印法照 Isabelle。
    - （Fable agent 2026-12-30 定，`concept_D_open_items_2026-12-15/fable/result_only_polymorphism.md`；
      作者 2026-12-30 07:03:42 UTC「好」准许写入并实现。作者问过能否给这种常量统一印类型、又请 Fable 综合考虑另外印类型这一方向，
      Fable 同日两次答"不印"，理由即上面一条（同一文件的 Follow-up 一节）。原先打印照实际类型取这里的候选。）
  - 例：hg 的块里 `pt.pmul (hg.pwp \<S>) A B` 印成 `A ⊗⇘pwp⇙ B`；块外 `M :: ('a, 'a) module` 时 view `R` 上的和印成 `a +⇘R⇘M⇙⇙ b`；
    `x *⇘pw (n + 1)⇙ y`，在借用了 `+` 的块里（`n + 1` 有两个候选）：`n :: nat` 声明了类型时照样印，因为已知的类型定得下（5.3 (d)）；定不下时印成 `x *⇘pw (n +⇩∅ 1)⇙ y`。
    Isabelle 也把下标里的结构当普通的参数印（HOL-Algebra 的 `PIdl⇘K[X]⇘R⇙⇙ p`）。
  - （Fable agent 2026-12-29 定，`concept_D_open_items_2026-12-15/fable/subscript_names.md`；
    作者 2026-12-30 04:59:24 UTC「准许照 Fable 的改法改设计 D 并实现」。原先写出的结构照原样印，只有其中的 original constant 印名字。）
- 第 2 步选中的是不带下标的写法、读回去的是类型自带的那一条时，这个运算不换成 trigger shape，留成它的常量。
  D 区在登记 overloaded symbol 与 theory 开头的整理时给每个 original constant 登记一个打印的翻译，
  把留着的常量印成这个符号的不带下标的写法（参数不足时照 8.3 印成 section）。这个翻译在 Isabelle 的 print rule 与别的打印的翻译之后才写下符号，
  它们因此照旧认得这个常量（HOL 的 `∀x≤y. P`、`∃x<y. P`；共用了 `#` 时 `[a, b]` 仍印成 `[a, b]`；2.6，例外见第 14 节第 44 条）。
  - 用哪种写法照 Isabelle（overloaded syntax 的设计 2.8）：original constant 印成 Isabelle 会用的那条 notation，即当前 print mode 里合得上参数个数的最新的一条；
    那条在一个已 displace 的符号上、而这个常量是它的 original constant 时，才经这个符号印，照旧要读得回来；此外由 Isabelle 印，一条都没有时印名字。
    所以后来给了常量更新的 notation，就印成新的；`notation par (infixr "|" 30)` 之后 `A ∨ B` 仍印成 `A ∨ B`。
  - 这个翻译在关掉折回时不印（报错里的候选行、符号列表），常量照旧印它的名字；
    对没有类型的常量（解析出来、还没检查的文本，没有定过写法）也不印。
  - 第 4 步的 original constant（没有一种写法读得回来），以及带 placeholder 的项（报错）里的 original constant，
    由 D 区换成 trigger shape，它的 payload 的体是 ∅ index 那个专用常量之外的另一个专用常量作用到这个常量（2.2），印这个常量的名字；
    外面认它的 stock 的打印的翻译在那里不起作用（第 14 节第 44 条）。
  - 一个常量是不止一个符号的 original constant 时不另作处理：印 Isabelle 会用的那条（上面第一点）。
  - 上面这几条只管类型里没有 concept 的类型的出现处：看这个常量在这一处的类型，不看它声明的类型；
    concept 的类型包在别的类型里面（`'a grp set`）也算有。
    类型里有 concept 的类型的出现处照没有这一条时印：第 2 步选中不带下标的写法时换成 trigger shape；
    第 4 步的常量照原样留着，印它的名字；D 区登记的打印的翻译在这样的类型上不印。
    缘由：major view 的 projection 的参数与结果都是 concept 的类型，所以类型里没有 concept 的类型的出现处旁边没有 projection；
    藏 projection 的那一步只把 trigger shape 当折回的 notation（8.5），留着的常量在它看来是普通的常量。
    （Fable agent 2026-12-16 受作者委托定，`concept_D_open_items_2026-12-15/fable/print_views.md`；2026-12-16 量过：改之前 `sg (vgrp.vmon G) (vgrp.vmon H)` 印成 `G ⊴ H`，读回去是 `sgg G H`。）
  （Fable agent 2026-12-16 受作者委托定未签代价第 3 条时定；2026-12-16 量过：改之前借用 `≤`、`<` 之后 `∀x≤(n::nat). P x` 印成 `∀x. x ≤ n ⟶ P x`。）

### 8.5 打印的位置与次序

- D 区的打印排在 abbreviation 的折回与 case 之后、pattern 的语法之前。
  次序：定写法，有读得回来的写法的运算就折回（下标里省不省 projection 照 8.3 判断）；藏 projection；最后（不在 abbreviation mode、`show_abbrevs` 开着时）印 composite name。
  这一步的时间量过一次（待定第 10 条；指引见第 14 节"读入与打印的时间"）。
- 藏 projection：只藏读回去会被重新插入的 projection，不计类型地判断，不看 `coercion_enabled`；看得见的 projection 不帮着藏别的；Isabelle 的 coercion 插进来的 projection 照原样印。
  折回的 notation 的操作数上的 projection 不藏（`hom_to (ordered_group.group O)`；第 14 节第 66 条）。
  直接套在折回的 notation 上面的那个 major view 的 projection 也不藏，它外面的 projection 照常藏：
  `units (grp.mon (rng.add R))`（`units` 是块外定义的常量，参数的类型是 `'a mon`）印成 `units (grp.mon add⇘R⇙)`，不印成 `units add⇘R⇙`；印出来的读回去是同一个项。
  缘由：折回时的写法是按运算的完整类型验过读得回来的；紧挨着它的 projection 藏掉之后，文本在那里给它的类型就变了，读回去可能挑成另一个候选。
  留成常量的 original constant（8.4）碰不到这两条：它只出现在类型里没有 concept 的类型的地方，旁边没有 projection。
  藏 projection 的那一步遇到 trigger shape 直接答"定不出 concept"，不为它做类型推断（推断也只能答这个）。
- 一条规则的结论里有一个 projection 下面的变量、而目标在那里是实例的 source 时，规则用不上，打印藏着 projection，看不出为什么；
  办法是打开 `show_concepts`（8.6），或靠 TAT 的 notice（9.5）。
- 不另设按上下文的缓存；需要时只在一次读入或打印的调用里记。

### 8.6 `show_concepts`

- session `Concept` 的配置选项，默认关。开着时：带结构的行不印不带下标的写法；下标里不省 projection；隐藏 projection 关着；
  两个及以上直接套着的 projection 印成 composite name，下标里也算；original constant 不受影响。
  所以那时印出的不带下标的符号或名字一定不是某个结构的运算。

### 8.7 符号列表

- 交互模式下自动印，批构建从不印。印在上下文开始带着新的 implicit structure 之处，没有可列的时不印：命令的括号读进上下文时一次，命令把自己的 mark 存进上下文时一次。两样都有的命令只有 `concept_instance`，其余的命令每条一次：
  - 打开块的命令：`concept`（不带 `begin` 的也印）、`context C begin`、打开 instance context 的 `context`。
    列表接在 target 印的那几行之后（A 区文件 7.12），所以交互模式下 `print_context` 也印它。
  - 把 mark 存进上下文的命令，列的是存进去之后的上下文的：元素里写了 mark 的 `context … begin`；
    mark 管到它的证明的语句（`lemma` 一族、`have`、`show`、`concept_instance`、`use_concept`；mark 写在语句头上、命题后面或引号里都算）；
    mark 管它后面的证明文本的 `fix`、`assume`、`presume`、`define`；
    `obtain` 的 mark 到它的证明做完才生效，列表印在做完那个证明的命令处。
  - 带括号的命令（4.4），列的是带着括号的上下文的。
- `concept_instance` 既带括号、又有参数上或条件上的 mark 时印两张：先是只带括号的，再是整张，以后一张为准。
  整张里括号的在前，然后是参数上与条件上的（4.6 的先后，也是命令开的证明里的先后）。
  不把两张并成一张：括号在命令运行之前就读进上下文，那时还不知道命令有没有自己的 mark；命令在两者之间报错时，前一张仍在。
  （Fable agent 2026-12-21 受作者委托定；实现：contrib/concept 9c005f2，此前整张里命令自己的 mark 排在括号前。
  写进设计：作者 2026-12-22 01:07:51 UTC「批准」。）
- 只活在读它的那一次检查里的 mark 不引起打印：被 binder 限住的 mark、注解、写在 clause 里的 mark、只管一个分支的 mark、`concept_instance` 的值里的 mark、header 里的 mark，
  以及自己读项的命令（`definition`、`term`、`axiomatization`、`specification` 等）的项里写的管整条语句的 mark（`if` 前提后面的 `(structure)` 也算）；
  这样的命令另有括号时，括号印的列表里没有它。
  这样的 mark 不进任何上下文（8.2），检查之后印出的东西因此把它的结构写出来（`x *⇘G⇙ y`），读法从印出的文本看得出。要列表就把 mark 写进括号。
  （Fable agent 2026-12-16 受作者委托定。）
- 自动的打印只在 `Context_Position.is_visible` 的上下文里做：工具把上下文设成不可见再读语句时不印。
- 带括号的 `print_concept_notations` 在交互模式下也只印一次：括号已经印出同样的行时，命令自己不再印。
- `print_concept_notations [名字]` 按需印（名字是 `context` 接受的 concept 或实例的名字，印 `context <名字> begin` 会印的；名字不认识时报 `context` 会报的错）；
  默认只列符号，`print_concept_notations!` 也列名字。块的 term abbreviation 两种都列（见下）。
- 版式：没有标题；按符号或名字分组，不按 concept 分组；一个符号或名字一条时一行：符号或名字、四个空格、`类型  ↝  项`（`↝` 两边各两个空格）；
  几条时符号或名字独占一行，每条缩进两格；同一个符号或名字下的 `↝` 对齐（看到的列数，`⇘`、`⇙` 各算一列；类型长到折行的那一行不参与），不同符号或名字之间不对齐。
- 符号或名字怎样写：符号写生效的 production 的标注（`infixl ‹*› 70`、`‹𝟭›`、`binder ‹⨆› 10`；由 2.7 的那个函数从产生式写出），名字写裸名字；
  先符号（按定界符的序列比）、再名字（字母序）。
- 一个符号或名字的几条就是读入在此处查它得到的候选的列表，先后相同，类型自带的那一条排最后（保留它的 schematic 类型变量）；一个 implicit structure 里有两个意思的两条都列。
  类型按结构的类型实例化。项用 stock 的写法（关掉 D 区的折回、排除这个符号或名字），隐藏 projection 照常。
- 符号在自己的几行之后另有 `k⇩∅` 的几行，只在它的候选里有类型自带的那一条时：
  写符号的那一栏是同一条标注、`⇩∅` 接在第一个定界符之后（`infixl ‹*⇩∅› 70`，位置同 2.3）；
  下面的每条就是上面那几行里类型自带的那几条，类型与项逐字相同，也就是读入在此处查 `k⇩∅` 得到的候选（5.3 (a)）。
  版式同一个符号的：一条时一行，几条时标注独占一行、每条缩进两格，`↝` 只在这几行之内对齐。
  - 没有 original constant 的符号（`𝟭`、`⊗`）没有这几行；文法里有粘成一个定界符的 `k⇩` 或 `k⇩∅` 时也没有（8.4 第 3 步的同一个判断）。
  - 名字没有这几行：`inv⇩∅` 不用于打印（2.5、8.4 第 4 步），名字的类型自带的那一条的项已经印成读得回去的长名（`Hilbert_Choice.inv`）。
  - 上面那几行里类型自带的那几条照旧列。`print_concept` 的 other symbols 不带这几行。
  - 没有新的文字。命令、自动的打印、TAT 与 AoA 拿到的是同样的行（同一个 ML 函数）。
  （作者 2026-12-27 12:09:58 UTC：「我们对每个有如此 Isabelle's ordinary meaning 的符号都列出你觉得好吗？……然后就不用说 "Isabelle's ordinary" 这种模棱两可的了？」，
  2026-12-28 03:26:57 UTC「可以，转给 concept D」；Fable agent 2026-12-28 定，`concept_D_open_items_2026-12-15/fable/list_emptyset_lines.md`；
  作者 2026-12-28 08:19:04 UTC 批行的格式（「1. 可以」）、接受代价并准许写入（「3. 接受」），08:20:07 UTC「同意，名字不加」。）
- 一张表之内：自己的 entry 按 build position 从大到小，然后拿到的 entry 照第 1 到 4 类。
- 唯一的一条是类型自带的常量的符号或名字不列（group 的块里不列 `+`）。
- 列表的末尾是块的 term abbreviation：所在的块绑着的、由 `+ abbrevs` 写的 term binding（A 区文件 2.5）。带不带 `!` 都列，排在全部符号与名字的行之后。
  - 列哪些：concept 的块里是它自己的与从各个 parent 拿到的，同名只有一条；instance context 里是实例的 concept 的（换到实例上），再是它所在的 concept 的。块外没有。
    每条只在此处这个变量仍绑着块给的那个项时列。
  - 上下文里别的 term binding 不列：`?thesis`、`?this`、`…`、`?case`，证明里的 `let` 与 `(is …)`，语句自己的与 `context` 的 `abbrevs`。
    它们把块的某一条重新绑了或解了时，那一条在那里不列；列表不说谁盖住了它。
    缘由：列的是 concept 给的写法，与"唯一的一条是类型自带的常量的符号或名字不列"同理。要看全部的绑定，用 Isabelle 的 `print_term_bindings`。
    Isabelle 的绑定表不记是谁绑的，所以只有这一种与"除 Isabelle 自己的之外全列"两种做法；后一种会把普通证明里的 `let` 也列进来。
  - 版式：一条一行；第一条以 `abbrevs ` 开头，其余各条与第一条的变量对齐（前面空八格），不写 `and`，项不加引号：
    ```
    abbrevs ?C = carrier
            ?N = {x ∈ carrier. x ≠ 𝟬}
    ```
    单列一条或几条时也是这样，挑出的第一条以 `abbrevs ` 开头。没有新的文字。
    项照符号与名字的行那样不排版地印（`Pretty.unformatted_string_of`：断行处都印成空格），所以一条只占一行；
    印出的项自己带着换行符时，续行缩进到项开始的那一列。
  - 先后：按 `?x` 的写法，与列表里名字同一种比法；不按 concept，不按书写的先后。
  - 项在列表所在的上下文里照常印：D 区的折回开着，此处的 implicit structure 都算，印出的文本在此处读回去就是 `?x` 代表的项（8.1）。
    块里是 `?C = carrier`；此处另有排在前面的同类型的结构时（语句里写在同类型的 `H` 上的 mark，4.5 的先后）是 `?C = carrier⇘𝒮⇙`。
    符号与名字的行照旧用 stock 的写法：它说这个符号或名字读成什么，不能用这个符号或名字来写；这几行说 `?x` 是什么，照此处的写法写。
  - 整张列表的项里都不把子项印成 `?x`（关着 `show_term_bindings` 印，符号与名字的行也是）：这几行是 `?x` 的定义，折回会让一条用另一条来写（`?N = {x ∈ ?C. x ≠ 𝟬}`）。
  - 右边印 `+ abbrevs` 检查之后的项本身，不印绑定里封闭过的那一份（`?n = length []`，不是 `λ_. length []`）。
  - `Concept_Notation.notations` 不变：term abbreviation 不是表里的符号或名字，没有候选。`print_concept` 的各节列的东西因此不变；
    它的 other symbols 用的是同一个印符号与名字的行的函数，所以也不再把子项印成 `?x`（块里 `+ abbrevs ?M = "group.monoid \<S>"` 时原先印 `pm.mult ?M`，现在印出项本身）。
    `print_concept` 末尾另列块的 term abbreviation（用 `abbrevs_lines`），它的 assumes 照旧折成 `?x`：见 A 区文件 7.12。
    导出两个函数：`Concept_Notation.abbrevs ctxt` 给出列出的各条（名字与项，照上面的先后），`Concept_Notation.abbrevs_lines ctxt bs` 印给定的几条；
    `notation_lines` 就是符号与名字的行接上 `abbrevs_lines ctxt (abbrevs ctxt)`。
  - （作者 2026-12-30 06:39:45 UTC 在 TAT 的会话：「abbrevs 应该是更类似于 notation 之类的，我们也许应该在每个打印 notation 的地方也打印 abbrevs？」「基本上是把 abbrevs 视作 syntax 的一部分」，
    07:38:56 UTC 批四条：列语法的函数自己列、排在末尾、`only` 可单选一条、TAT 的 header 不再列。
    其余由 Fable agent 2026-12-30 定，`concept_D_open_items_2026-12-15/fable/abbrevs_in_list.md`；作者 08:34:50 UTC「赞同」只列块给的，
    08:48:37 UTC 定版式（第一行写 `abbrevs`、其余与 `?C` 对齐、不加引号；Fable 原拟 Isabelle 的 `abbrevs … and …` 加引号），08:48:49 UTC「准许把 abbrevs 的设计写进设计 D 并实现」。）
- 没有可列的（符号与名字的行、term abbreviation 的行都没有）时 `print_concept_notations` 只印一行（12.7）；自动的打印什么都不印。
- 例，group 的块里：

  ```
  infixl ‹*› 70
    'a ⇒ 'a ⇒ 'a     ↝  monoid.mult \<S>
    ?'a ⇒ ?'a ⇒ ?'a  ↝  times
  infixl ‹*⇩∅› 70    ?'a ⇒ ?'a ⇒ ?'a  ↝  times
  ‹𝟭›    'a  ↝  monoid.one \<S>
  ```

## 9. 接口

### 9.1 Pure 的改动（都是通用的）

- 读入：把名字变成项的那一步里一个在 stock 之前问的钩子；让选定的 syntax constant 的头带定界符的位置；把位置的表交给 term check；
  能交回改过的上下文的 term check。
- 文法：按条件整个去掉产生式并交回被去掉的（`Syntax.remove_xprods`，`{keep_formats}` 时留着打印的格式），只问不去掉的是 `Syntax.get_xprods`；
  从产生式印出 mixfix 的标注的那一段拆成单独的函数（印法不变）。
- overloaded syntax 用的（它的设计第 4 节；concept 的树 7568207）：theory 的文法收声明处的钩子 `Sign.Syntax_Declarations`；局部的文法收常量的声明处的钩子 `Local_Syntax.Const_Declarations`；
  问"Isabelle 会用哪条格式"的 `Syntax.print_format`；名字上的一个标记 `Lexicon.mark_extern`，带着它的一律印名字。
- 新 mixfix 声明的钩子；"写出的类型是不是 concept 的类型"的钩子；locale 表达式的 `for` 子句的变量重读一次（import 进来的参数只做认证）。
- 别名的只观察的钩子；块里的 `notation` 的钩子；常量的打印的一个只否决的钩子。
- mark 进上下文时的只观察的钩子（8.7）：`Proof_Context.add_marks` 存下至少一个 mark 之后、`Proof_Context.read_bracket` 装上括号之后各调一次，
  参数是这时的上下文，钩子不能改它。把 mark 从槽的一格挪到另一格的（进证明块、括号并进证明）与"正在读的语句"那一格不调。
  用 `add_marks` 搭试读用的上下文的 ML 代码先把上下文设成不可见，那一次不算一条命令的 mark 生效。
  为读语句的 `(is …)` pattern 搭的上下文也不调（它要可见，pattern 才有 markup）：Pure 另给一个只存 mark、不调钩子的函数，读 pattern 的两处用它；
  语句的 mark 只在它的上下文得到它们的那一处生效一次。
  `concept_instance` 用 `store_marks` 存它自己的 mark，在它交出的上下文上（mark 已并进外层、括号还在）自己调这个钩子，所以它的整张列表里括号在前（8.7）。
- `Syntax_Phases.parse_term` 检查每一棵 parse tree 时上下文设成不可见：这些检查是试读，命令自己对留下的那棵的检查照常可见
  （9.5 的 warning 不因此按树报多次；那几次检查的 sort 与类型的 report、D 区的 entity report 不再报，命令自己的检查照常报）。
  （已实现，Isabelle2026/concept 5fd02e7；`concept_D_open_items_2026-12-15/fable/unmarked_hint_design.md` 第 4 节。）
- 语句的 `(is …)` pattern 在加上这条语句的命题的管整条语句的 mark 的上下文里读（4.8）：`Proof_Context` 读命题之后读 pattern 的那一处与 `Expression` 读长语句的那一处，都改为在带着这些 mark 的上下文里读 pattern。
  2026-12-16 量过：改之前 pattern 看不见它自己的语句的 mark，报 12.2 的"no structure here provides it"。
- 检查的上下文上的一个标志（`Proof_Context.separate_statements`，读它的是 `statements_separate`）：这一批的每个项是一条单独的语句，管整条语句的 mark 只管写着它的那个项。
  `Specification.prep_specs`（`read_multi_specs` 与 `check_multi_specs`）在交去检查的上下文上设它，交回的上下文不带；A 区检查 header 的一个子句时也设它；D 区读它（4.8、第 6 节）。
  abbrevs_element 单独检查语句的 `abbrevs` 的每个右边时（`finish_elems`）也设它。这样的一批里，整个就是一个 mark 的项不是 structure 子句的 mark：
  照写在命题里的 mark 读（4.3），`?g = "grp G ⟦structure⟧"` 读成 `grp G`、只管这个右边，与写出来、与规则的绑定相同；别的形式照 4.3 报 "must be a concept fact"（第 101 条）。
  （Fable agent 2026-12-23 定，`concept_D_open_items_2026-12-15/fable/whole_mark_rhs.md`；原先这样的右边被当成 structure 子句的 mark，报 "must be annotated with a concept type"。）
  这次单独检查在语句检查之后、带着语句的全部 mark：右边等于在语句末尾再写一遍，它自己的 mark 只管它、不交出（第 102 条）。
- `Parse_Spec.if_assumes` 的每条前提后面收 `(structure)`，照 `Parse.propp` 记在输入的标注上，不收 `(is …)`；`propp` 的前一半拆成单独的 parser `Parse.marked_prop`。
  用它的命令都把前提的文本原样交给 Pure 读，不用改。
- 规则自己的 term binding（4.8），与 concept 无关：`Parse_Spec.multi_specs_abbrevs` 与 `multi_specs` 共用规则的 parser，规则的 `for` 之后（没有 `for` 时在它的位置）至多一组 `abbrevs`（`Parse_Spec.abbrevs`），
  别的位置、第二组、空的一组都是命令自己的语法错误；`fun`、`primrec` 等用 `multi_specs` 的命令不收。
  `Specification.read_multi_specs_abbrevs` 多一个按规则排的绑定列表，`read_multi_specs` 是每条都空的情形；`Inductive.gen_add_inductive_abbrevs_cmd` 同理，`gen_ind_decl` 用它。
  `read_multi_specs`、`check_multi_specs`、`multi_specs_cmd`、`add_inductive_cmd`、`gen_add_inductive_cmd` 的类型不变，树外调用它们的代码不用改。
  读法照 header 子句的 `where` 与 abbrevs_element 的长语句：右边在规则的上下文里、关着括号 parse，`_` 照 Isabelle 报 "Illegal dummy pattern(s) in term"；
  规则的命题在 `Expression.parse_context` 藏起这些名字的上下文里 parse，再 `Term.subst_Vars`，然后照旧 `dummy_frees`、封闭、一起检查。
  右边里没有声明的自由变量随规则一起封闭；同一组互不可见，右边里写的同名 `?x` 是外层的绑定；同名的后一个算数；没用到的只 parse，不检查，不报。
  parse 时的消歧检查照 abbrevs_element 的做法先把 `?x` 换成 parse 好的右边，再查每棵 parse tree，有绑定的规则与写出来的读法相同；余下的差异见第 14 节第 91 条。
  parse 这一步导出，给要照命令读法的 ML 代码（TAT）用，`prep_specs` 自己也经它，读法只有一份：
  `Specification.parse_prop_abbrevs ctxt bindings` 是一条命题在 clause 的上下文 `ctxt` 里带绑定的 parse（右边给绑定时 parse 一次，不检查，由调用者在 `ctxt` 里检查）；
  `Specification.parse_multi_specs_abbrevs` 是各 clause 的结论与前提，参数同 `read_multi_specs_abbrevs`，parse 而不检查。
  （Fable agent 2026-12-23 受作者委托定，`concept_D_open_items_2026-12-15/fable/parse_export.md`；文字由 D 区照作者 2026-12-22 08:58:52 UTC 的分工自定。）
  `parse_multi_specs_abbrevs` 连同每条 clause 的上下文交回（它的 `for` 的变量带着类型固定在里面）：parse 里的变量不带类型，要在这个上下文里检查；
  `prep_specs` 本来就有这些上下文，调用者不必再造一遍。9.5 的判断函数在这个上下文里读。
  （Fable agent 2026-12-24 定，`concept_D_open_items_2026-12-15/fable/judging_function_design.md`；作者 2026-12-24 准许写入。）
- clause 自己的 `for` 上的类型（4.8）：`Specification.prep_specs` 封闭一条 clause 时用这条 clause 自己的上下文（它的 `for` 的变量带着类型固定在里面），不用命令的上下文；
  `Logic.close_prop_constraint` 于是把写出的类型加在这个变量的每个出现处，它对上下文里已有类型的自由变量本来就这样做。
  经 `read_multi_specs`、`check_multi_specs` 读 clause 的命令都如此（4.3 列的那些）；`definition`、`abbreviation`、`axiomatization` 与语句的 `for` 原来就有效。
  与 concept、mark 无关。Isabelle 原来读了这个类型，parse 有歧义时也用它挑 parse tree，检查时却不用，写了不出声。
  （Fable agent 2026-12-20 受作者委托定；写进设计：作者 2026-12-21 14:15:56 UTC「批准」。）
- 块里的 `record` 用的两个钩子（2.4）：包在 local theory 里声明常量时问的钩子（有包接管常量的短名时交回登记的函数，A 区应答）；
  读一个裸名时问"有包把它读成哪些常量"的钩子（record 语法读字段名用，D 区应答）。
- mark 是 Pure 的常量，只在一次检查里存在，Pure 在检查的出口去掉；存 mark 的槽在证明上下文里（当前证明块、外层语句、"正在读的语句"，最后一格见 2.4）；
  语句的元素里多一种 structure 元素；命题后面的 `(structure)` 记在输入的标注上；locale 一族有一个拒绝的标志；
  括号经命令的 transition 里的一格与读命令时的一次预扫描传递，够不着的命令由 Pure 报错。
  Pure 的 mark 常量只包着用户写的项：命题 `C K`，或 structure term 连同写出的类型（`K :: T`）；
  哪个常量是 concept 谓词、写出的类型是哪个 concept 的，由 D 区在 stage −200 判（"是不是 concept 的类型"由上面那个钩子答）。
  所以 Pure 只认识"当作结构的项"，不认识 concept。
- 局部上下文的 warning：一次施加是哪一种的那个值（第 11 节），改三个文件。
- Pure 的用户可见的文字不提 concept；D 区的例外只有没加载 `Concept` 时读到 mark 的三句（12.4），全部的例外在公共文件 5.1。
- concept 另修补 HOL 的 `rewrite` 方法的一处：`rewrite` 在 check 之前从左到右找模式里的洞，进到每个 binder 时把它的名字固定成变量，
  名字不是变量名时报 `Bad name`（洞写在操作数上的 `x ⊗ ⌑` 也是）；
  trigger payload 的 binder 名从不是变量名（2.2）。补丁：名字不是变量名的 binder 不算模式的 binder，不固定成变量。
  `rewrite` 照常到它下面找洞，它外面与里面的 binder 照常算模式的 binder。
  所以洞可以写在操作数上，也可以写在写出的结构里，符号与名字都一样（`rewrite at "x ⊗⇘⌑⇙ y"`、`rewrite at "gcar⇘⌑⇙ ∪ A"`）。
  补丁不提 concept；在 concept 第一次公开发布之后提给上游，何时提由作者下令（公共文件 5.2）。
  （这种 binder 下面照常找洞：Fable agent 2026-12-16 受作者委托定。）

### 9.2 对 coercion 的要求（通用的接口）

- deferred node 的接口要做到：
  - 定下的候选可以丢掉或重复它的参数（与 abbreviation 相同）。
  - node kind 定下一个 node 时，接口把这个出现处的 markup 交回。
  - stage 0 带 node 时，类型错误照 Isabelle 平常的样子报（带 Operator 与 Operand）。
  - node kind 的回答里保留"细化"（anti-unifier，5.7）。
  - 应用决定时，所选的项最外层 λ 上写的类型与 head 在那个操作数上的类型合一。
  - 外层的 bound 变量不再写成 de Bruijn 下标（`Bound i`），改作 node 的参数；D 区把候选里提到的外层 bound 变量作为 placeholder 的参数交出。
- 修好的 Isabelle 的 coercion：没写类型的 bound 变量、只出现在多态或要推断的位置的变量、
  一条语句拖垮另一条（两段各自读得出的文本放进同一次检查就报错，报错指向别处），这三类不再读错；D 区插 projection 那一步读得出的文本读法不变。
- mark 的 structure term 写进候选的那一份与它写出来的那一处类型相等（5.5），不为此向 coercion 提要求。靠的是接口已有的三条（coercion 的计划 7.3、7.5、11.2）：
  - node kind 定下一个 node 时交回的项（coercion 的计划叫 decided term）里写在常量上的类型与这个常量的新实例合一，是等式；
  - stage −200 写下的推断参数，在这一批里与每个这样交回的项里是同一个；
  - 加在一个项上的类型是 coercion 的目标（当场代入的候选的常量上写的类型也是）；type constructor 相同、又没有 coercion map 的两个类型之间，
    这就是各个类型参数相等，由引擎不经 coercion map 直接合一的那一步得出（coercion 的计划 7.5 的 F2）。
    concept 的类型都没有 coercion map。
  修好的引擎下两处都带 concept 的 type constructor 而测出不等时，是 coercion 一侧的缺陷，报给 coercion，D 区不绕。（Fable agent 2026-12-16 受作者委托定。）
- kind 的 `examine` 拿到的记录里要有一个只读的入口 `fits: term -> bool`（`examine_final` 里没有）：
  `fits t` 答"现在对这个 node 用 `Decide t` 会不会相抵"：读 `t`、它写出的 slot 类型与头的操作数类型相等、在这个 node 与同一个 schematic 头的其余未定 node 上生成、结果相等、随后的 forced step。
  在副本上试，什么都不改、不进 stamp；答"否"是最终的，答"是"只保证此刻单独用 `Decide t` 不会当场失败；同一个 schematic 头的各个 node 答得一样。
  引擎在 −100 答；stage 0 与 7.1 的那次尝试里由 `Deferred_Node` 在存下的状态上试着 decide 再复原，就是合一。
  回答只在 stamp 或标记引起的那几次 examine 里取：几个候选都对得上而等着的 node，后来其中一个对不上了不会因此再被看；
  之后别的原因引起的 examine 或 `examine_final` 仍可定下它，都没定下时才报 kind 自己的错（5.8 那一段）。
  （coercion 一侧的决定：`coercion_feature_team_2026-11-30/stage3/fits_review/FABLE_DECISION.md`，作者 2026-12-31 准许，coercion 会话转告；取代先前的 `fits: typ -> bool`。）
  理由不提 concept：按 node 的类型挑项的 kind 要知道一个类型能不能站在 node 上，在引擎底下只有推断说得出，而 kind 的回答不许依赖 `coercion_enabled`（coercion 计划 11.2）。
  D 区只要这一个入口，不要求 node 的操作数的类型为此留着不定（5.7；`fable/coercion_aware_reading.md` 第 1.2、1.5 节）。
- `report` 拿到每个未定的 node 连同它外面的 binder（名字与类型，靠里的在前），kind 印候选行时要用。coercion 一侧已做（Isabelle2026/coercion 65e5f86，与 `fits` 一起）。
- 引擎认位置的参数时，取一批末尾那一串 `TYPE` 项，不论各项带的是不是参数；其中带着参数的，那个参数是位置的参数。
  之前的检查 stage 已经给某个位置定了类型时，那个位置的 `TYPE` 项带着类型，不打断这一串。
  理由不提 concept：位置的参数是这一批的普通推断参数，推断之前的 stage 可以给它类型。
  （Fable agent 2027-01-01 定，`concept_D_node_kind_2026-12-31/FABLE_DECISIONS_2.md` 第 1 节；作者 2027-01-02 07:50:27 UTC「接受，其余部分也一并准许」。）

### 9.3 与 A、C 区

- A 区与 C 区的声明命令调 3.7 的检查函数。读 header 的次序与要求见第 6 节。
  类型层提供"一个类型的 owner concept""两个 concept 之间的那串 projection"与 composite name 的登记。
- C 区用到的：instance context 里的名字、实例的表、`concept_instance` 的 mark（4.6）、只问类型对不对得上的读法（5.9）、
  "在哪里"的那一格（`Concept_Package.place_of`）。

### 9.4 dot syntax（不启用）

- 启用时：field 的访问与 notation 的挑选用同一个 deferred node 接口（dot_syntax 在 feature coercion 上重建之后）。
- `t.x`（`t` 的类型是 concept 的类型）由 dot_syntax 读，只看名字 `x` 与 `t` 的类型：读成名字 `x` 按类型读（5.4）的读法，不算实例的表。
  不问 mark、块的结构与默认结构；`t` 的类型推不出时是 dot_syntax 的报错。
- 候选由 D 区按类型读的那个函数在 dot_syntax 问到时现算；concept 不把表里的 entry 抄进 dot_syntax 的登记表。
  所以读得到的就是各张 static notation table 里的名字（2.4）：带名字的 field、view 的名字、nested concept instance 的名字、
  块里的 definition 与 abbreviation（不用 `\<S>` 的读成那个常量本身，不印回）；祖先的名字、祖先后来声明的、theory 合并之后才有的都读得到。
  concept 谓词不是名字；instance context 里的 definition 没有 dot 写法。读 X 的 header 时 X 还没有存下，`\<S>.x` 只读到 `\<S>` 的类型已有的（第 14 节第 28 条）。
- `G.x` 与 `x⇘G⇙` 不保证读成同一个项（启用时列入第 14 节）：`G` 是此处的 implicit structure、它的 mark 所说的 concept 的 `x` 不是这个类型的 `x` 时；
  实例的表里的名字；`G` 的类型还不知道时；一个名字在一个类型上有两个项时。
- 带点的标识符：第一段是 bound 或固定的变量时是 dot 的访问；否则整个标识符是常量时读成那个常量（dot_syntax 的规则）。`ord.le` 是两步（2.4）。
- 打印：D 区的打印那一步在 dot_syntax 的折回之前；D 区折回的 notation 的下标里 dot_syntax 不折回，操作数照常。名字照 8.4 印。
- structure term 写成 dot 写法、而 D 区在类型推断之前就要认出它的四处（下标、mark 的 structure term、写在命题的位置的、header 假设的分类）：
  读成它的长写法所是的那个结构，否则报错并说出别的写法；从不悄悄读成另一个结构，也不悄悄少了实例的表。
- （以上各条：Fable agent 2026-12-16 受作者委托定，`concept_D_open_items_2026-12-15/fable/pending_P4.md`。
  其中两条与作者先前批过的设想不同：`G.x` 只按类型读；名字不再逐个类型登记进 dot_syntax 的表，能点出的名字不变。）
- 【待定】启用时再定：dot_syntax 怎样问到 D 区的函数（dot_syntax 留一个查询的钩子，或每个名字在 sort `concept` 上登记一次、登记的项由 D 区的 node kind 读）；
  上一条那四处怎样读、读不出时的文案；名字要不要印成 dot 写法（作者看印出的样子定）。块里的 `record` 在自己的类型上的登记见 A 区文件待定。

### 9.5 TAT 与 AoA

- 一个 TAT 的 node（Theorem 等）的语句里有不带 mark 的 concept 谓词 `C K`（第二种形式的前提 `use_syntax` 为 false 或不写也算不带 mark），
  某个出现处同时满足：不带下标、不带 `⇩∅`；`C` 提供它（符号或名字）；照语句现在的样子没有结构读这一处（名字读成自由变量的也算）；
  把 `K` 当这个谓词处的 implicit structure 时，这一处读成 `K` 的且类型对得上。这时 TAT 说出这个结构与这些符号或名字：
  语句读通时是 notice，每个 node 一条，直到项改变；语句被拒绝时（Isabelle 拒读，或 TAT 自己的"变量未声明 / 未使用"），跟在拒绝的消息后面。
  逐个出现处判断；D 区提供这个判断的函数（接口见第 13 节）。同类型的 `G` 已标、`H` 没标，而那一处读成 `G` 的，不说。
  notice 的文字由 TAT 拟、作者批（TAT 的 `CONCEPT_NODE_PLAN.md` 第 12 节，D65，2026-12-14）。
  （只看不写结构的出现处：Fable agent 2026-12-16 受作者委托定；按 mark 判与拒绝时的分工：TAT 的 Fable 定，作者 2026-12-23 14:24:49 UTC 批，
  TAT 的 `CONCEPT_NODE_PLAN.md` D80、`ai-artifacts/review/d65_d78_division_2026-12-23/decision.md`。）
- Isabelle 自己也说上一条的判断，每次检查至多说一次：语句被拒绝时接在报错后面，读通时报 warning。
  只在可见的上下文里；判的是这次检查的各个 stage 拿到的那一批。
  语句被拒绝（检查的某个 stage 报错，D 区自己的报错在内）、选项 `concept_unmarked_structure_hint` 开着时：
  每一项的文字（12.2）接在这条报错的后面，原来的消息一字不改；不另报 warning。
  语句读通、选项 `concept_unmarked_structure_warning` 开着时：每一项报一条 warning（12.2）。
  两处都照文本的次序，一条里的符号与名字也照文本的次序。
  做法：Pure 的 term check 留一个包住各个 stage 的 hook（不认识 concept，第 13 节）；D 区登记在上面，接住报错、加上文字再报，读通之后报 warning。
  不可见的上下文里的检查是试读（9.1）：不判，报错原样。
  检查之外的报错不接：parse 的报错；检查读通之后 TAT 自己的拒绝（那里 TAT 自己调判断）。
  只有一处例外：检查读通之后，包因类型变量定不下来或多出来拒绝 header 的子句时，同样的文字接在包的这条报错后面，
  条件相同（上下文可见、选项 `concept_unmarked_structure_hint` 开着）。
  包在这个拒绝上留一个 hook（`Concept_Package.Clause_Refused`：arg 是子句检查用的上下文与交给检查的命题，state 是消息），D 区登记，对这些命题调同一个判断。
  这段文字不带 `⌂`、照判断的次序：判断在检查之外调，同 TAT 的调用（第 13 节"没有位置的文本"）。
  那次检查已经读通，warning 的选项开着时 warning 照报：编辑器里这条语句有 warning，包的报错后面又有这段文字；批构建里只有报错后面的一次。
  （这一处：Fable agent 2026-12-26 定，`hint_on_error.md` 第 11 节；A 区的 hook 经 concept A 评审。）
  warning 的选项默认跟随 Isabelle 的交互模式（与 Pure 的 `show_markup` 同法）：jEdit、VSCode 等编辑器里开，批构建、Isa-REPL、控制台里关；
  明写的值处处算数（批构建里写 `true`，warning 进 `build_log`）。报错的选项默认处处开。
  两个选项各管一样，关着的那一样不判、不花时间；读通的语句只在 warning 的选项开着时判。
  判断只看一条语句：concept 事实在上下文里（`context … assumes`、`assume`）时不报；读法不准写 mark 的地方（`locale`、`class`、interpretation 的目标）也不报，binder 下的事实除外。
  一批的每个项是一条单独的语句时（`Proof_Context.separate_statements`，9.1：多个 clause 的命令的各条 clause、header 一个子句的各条命题、
  一组 `abbrevs` 的各个右边），每条先单独判：试读只读这一条。各条单独判都没有结果时不报，整批不再读。
  有结果、而这一批不止一条语句时，再整批试读一遍来定：各条没标的事实都标上，结果里报出的每一处写上它的结构（12.2 第二行的写法）。
  读通，这些结果才报；读不通，都不报。一条语句有几项结果时每遍只写每条语句的一项，分几遍读，每一遍只定它写上的那些项。
  所以不误报：报出的每一处，放在整批里读成那个结构的并且类型对得上，别的语句给一个变量、给命令的括号定下的类型都算在内。
  少报的几种见第 14 节第 113 条。
  `concept_instance` 的一批不在此列：条件里的 mark 管每个值，整批一起判。
- 结构标了、但 mark 点的 concept 没有这个符号或名字时，语句里没有写出的 `C K` 也判，条件是：
  - `K` 是这个出现处的一条 implicit structure 的 structure term（4.7 的哪一级都算，块的结构也算），这一条的 concept 的表里都没有 `k`，不论类型；
  - `C` 是 `k⇘K⇙` 按类型读（5.4）取候选的 concept：`K` 的类型的 owner concept 的表里有 `k` 时是它；否则是这个类型上表里有 `k`、而 major parent 的表里没有的 refinement；
  - 其余与写出来的事实相同：出现处不带下标、不带 `⇩∅`，照语句现在的样子没有结构读它；在给出 `K` 的 mark（或块）旁边再标上 `C K` 时，它读成 `K` 的且类型对得上。
    所有这样的 `C K` 一起标上再判。
  - 只在语句被拒绝时说（选项 `concept_unmarked_structure_hint`），读通的语句不报 warning：这里语句没有写出事实，证据比上面的弱，读通的语句上会误报。
  - 语句里写着没标的 `C K` 时照上面的报。`unmarked_structures` 给 TAT 与 AoA 的结果不变，要不要用这一种由它们各自的区定。
  - 文字见 12.2。为什么不让 ring 的 mark 给出类型上所有 refinement 的名字：3.7，任何一个借用 `+` 的 refinement 都会不出声地改掉每个块里的 `x + y`。
  - （concept migration 2027-01-01 报的；Fable agent 同日定，`concept_D_open_items_2026-12-15/fable/mark_refinement_name.md`；
    作者 2027-01-02 04:30:30 UTC「接受代价」、05:11:16「批准文案，准许写进设计 D」。代价见第 14 节第 129 条。）
  （每条单独判：Fable agent 2026-12-28 定，`concept_D_open_items_2026-12-15/fable/judgment_batch_cost.md`。
  整批再读一遍：作者 2026-12-28「少报问题不大，但误报就不是很好了」；做法 Fable agent 同日定，同目录 `judgment_batch_no_false.md` 第 10 节；
  作者 2026-12-28 07:36:53 UTC「准许写进设计 D 并提交推送」准许写入。）
  TAT 在自己的 theory 里把两个选项都设成 false（它的每个 transition 都在交互模式下跑）：notice 与句子都出自它自己对判断函数的调用，
  Isabelle 的 warning 与报错后面的文字它那里都没有（TAT d4129d2；作者 2026-12-27 09:23:22 UTC「1. 可以」，TAT concept 的会话）。
  AoA 在它的上下文里把两个选项都设成 false。
  分工：D 区给判断、Isabelle 的 warning 与报错后面的文字；TAT 给它的 notice 与句子（D65、D78、D80）。
  （作者 2026-12-24：「让写 Isabelle 的人也看到这提示」，AoA 可以用选项关掉；warning 的文案、选项名、默认值与时间都由作者批；
  `concept_D_open_items_2026-12-15/fable/unmarked_hint_design.md`、`unmarked_hint_cost.md`，评审在同目录 `judging/`。
  接在报错后面：作者 2026-12-26「让 D 那边捕获到报错然后加一点报错信息」「责令 D 实现」；做法 Fable agent 同日定，同目录 `hint_on_error.md`；
  作者同日批：「批准选项名 concept_unmarked_structure_hint，默认开」，准许写入。）
- Isabelle 拒绝一条语句（Theorem 的语句、Inductive 的规则）时：node 的字段里写了 concept 的类型、语句 parse 出来没有 structure mark、
  又写了没有 implicit structure 提供而不带下标的 concept 符号，TAT 在 Isabelle 的消息后补一句，说哪个字段的哪个符号没读成结构的、怎样写；语句读通时不说
  （TAT fc96c6c，作者 2026-12-23 批；文字在 TAT）。
  同一条语句至多说一种：第一条的函数对它有结果时只说第一条的；没有结果（含判不了）时才说这一句（作者 14:24:49 UTC 批，出处同上）。
- TAT 读入 Lemma node 后回显给 agent：开着 `show_concepts`，列出每个变量的类型（带 sort），在这条语句为它的证明建的上下文里印。
  D 区提供选项、印符号列表的 ML 函数与这个条件。
- 符号列表：TAT 有一个打印一个 node 上的符号列表的工具。AoA 不给这个工具：列表在 `by aoa` 的上下文里取一次
  （`Concept_Notation.notation_lines ctxt {names = true}`，名字也列），放在每个 agent（含子 agent）的 system prompt 末尾的一段里
  （没有 system prompt 的 task 放在它第一条消息的末尾），印证明目标时不再重复；列表为空的证明没有这一段。
  AoA 的操作带不进 implicit structure，所以一个证明里各 node 的列表相同。都与 8.7 共用 ML 函数。
  列表里 `k⇩∅` 的几行（8.7）给出不写结构的读法的写法；TAT 的指引与 AoA 的那一段里说 `⇩∅` 的句子留不留，由它们各自定。
  块的 term abbreviation（8.7）经同一个函数到 TAT 与 AoA。TAT 的 `only` 用 `Concept_Notation.abbrevs ctxt`（列出的各条，名字与项）挑，用 `abbrevs_lines ctxt` 印挑中的，挑中的第一条带 `abbrevs`；
  TAT 的 `Concept` 声明的 notice 单用这几行：`abbrevs_lines ctxt (abbrevs ctxt)`。
  AoA 的那一段里这几行留不留、agent 写的陈述里 `?x` 读不读得成块的 term abbreviation，由 AoA 一侧定【待定，归 AoA】。
  （作者 2026-12-26：「赞同AoA 不给「打印符号列表」的工具，因为符号语法不会发生变化，只要在每个 agent 开头都列出就够了」，
  「赞同 列表里带名字（car、e、op），不只列符号 ⊙」，「我们直接把符号表给在 system prompt 里之后 printing goals 的时候就不用重复了」，
  位置「我觉得最后比较好」，没有 implicit structure 的证明「可以直接不说」；这一段的文字与 AoA 一侧在 `CONCEPT_A_MINILANG_PLAN.md` 第 8 节。）
- AoA 对 agent 在 `Have` 里写的陈述也说第一条的判断（作者 2026-12-26：「赞同加误读提醒」）。
  那里没标的 concept 事实在证明的上下文里、不在陈述里：AoA 把它们作为前置的一个 field 交给第一条的函数
  （`unmarked_structures ctxt [("context", facts), (路径, [陈述])]`；`facts` 用上下文里已检查的项，陈述是在这个上下文里 parse 的）。
  只传陈述时结果恒为空；前置的一项不产生符号或名字，结果里的符号与名字只带 agent 的 field 的路径
  （2026-12-26 实测，`concept_D_open_items_2026-12-15/have_probe/`）。文字由 AoA 拟、作者批。
- strict mode 下块外新写 Isabelle 的三种旧写法报错（2.11）。
- TAT 的 Inductive：rule 自己的 `(structure)` 记在那条前提的输入上（`Syntax.add_structure_mark`，与 Theorem 的前提相同）；
  `Specification.read_multi_specs`、TAT 自己的 parse 与 `Inductive.add_inductive_cmd` 读同一个 `multi_specs_cmd`，读法相同；
  公共参数从 rule 的 `for` 挪到命令的 `for` 不改变读法（4.8）。
- semantic search 读 `any_scope` 为 true 的 term pattern 用 5.11 的函数；`any_scope` 为 false 时照常读，不问 D 区。
  它把 structure term 换成变量时问"常量的哪个参数位置要哪个 concept"，用插入 projection 的那一步的同一个函数（`Concept_View_Step.constant_info`，7.2）。

## 10. 块里声明的类型的短名

- 作者 2026-12-20 在 TAT record 会话撤销了 type world 的 notation table：块里声明的类型不再隐式带上块的类型参数，短名用名字查找解决
  （06:31:56「好的，1. 我建议回滚 2. 取消类型这一侧的 notation table」，06:41:25「是的，此处我赞同用名字查找机制去解决」）；
  类型声明里显式的类型参数遮蔽外层同名的固定类型变量，另由 type_parameter_shadowing 做（06:51:42）。
  原来的设计在冻结的 `CONCEPT_TYPE_WORLD_NOTATION_PLAN.md`；实施计划 `CONCEPT_TYPE_ROLLBACK_PLAN.md`。
- 块里的类型声明照 Isabelle：`type_synonym q = "'a list"`（`'a` 是块的类型参数）报 `Extra variables on rhs`，要写 `type_synonym 'a q = "'a list"`；
  `typedecl`、`typedef` 的参数与块的类型参数同名时报 `Locally fixed type arguments`。块里声明的类型进 theory，全名带块的限定名（`monoid.tr`）；mixfix 进 theory 的文法。
- type_parameter_shadowing（经 localized_record 进来）管 `type_synonym`、`datatype`、`codatatype` 与 localized_record 的 `record`：
  这几条里写出的类型参数与块的同名类型变量无关、不带它的 sort（`datatype 'a box = Box 'a` 可写）；`typedecl`、`typedef` 不在其内。
  换了名的参数在印出的类型里以内部名出现（如 `'b_`）。
- 短名 `tr` 在声明它的块、重开的块、子 concept 的块里读成 `monoid.tr`：查块放在上下文上的 lookup chain，与 fact 同一条（设计 C 11.5）。
  几处都有同一个短名时排在前面的赢，不报错也不 warning；要别的就写长名。查找与打印在 default_fact_qualifiers 里
  （Fable agent 2026-12-23 受作者委托定，`concept_D_open_items_2026-12-15/fable/type_name_lookup_location.md`）。
- 实例上下文里短名照同一条 lookup chain 查：先是实例自己的限定名；global 的实例接着是同一个头的 family 成员的限定名，再是它的 concept 的链；
  concept 里的实例接着只有宿主 concept 的链，它所声明的 concept 不在宿主的链上时，那个 concept 的类型要写长名（作者 2026-12-23 11:05 UTC 准许）。
- 块外写长名（`monoid.tr`），带 mark 的语句、`lemma structure "G" :: "nat monoid" shows …` 与 concept 的 header 里也是：mark 与 implicit structure 不给类型短名。
- 实例上下文里声明类型与在 `context fixes "x :: 'a"` 里相同，concept 不另加拒绝。
  但包为它生成的常量是表里的名字（2.4）：实例的结构的类型上已经有同名的常量时（如实例的 concept 的块里同名的 datatype 生成的 `case_tr`），
  这条声明按 3.5 被拒绝（12.3 那几行）；换一个名字（第 14 节第 73 条）。
- 印：块里的类型名在读得回的地方印短名，读不回的印长名；块外照 Isabelle；`show_concepts` 不影响类型名，`names_long` 照旧印长名。

## 11. concept 的登记在局部上下文里不生效时

### 11.1 要求

- concept 的登记在它不生效的地方不能不出声：用户直接写在证明里（含 `lemma` 的假设）与 `context … assumes`、`context … notes` 上的报错
  （这些登记只进那个上下文，在哪里都不会生效；11.5），其余各处印 warning。局部上下文包括证明的上下文（如 `lemma` 开的）。
- 不设法让它生效，只报。locale、class 与它们的假设上只印 warning。
- 为此改 Pure 只能是本身通用的功能。

### 11.2 两组登记

- 在 theory 与证明里生效的：`[concept_intro]` 的添加（下面说的两种形状除外）、`[extract_concepts]`。
- 只在 theory 里生效的：`[concept_extraction]` 的添加与删除、`[concept_intro del]`、`[concept_import_simp]` 的添加与删除、
  用 `[concept_intro]` 登记的 introduction rule about an arbitrary structure 与恰好是 `C ?S ⟹ D ?S` 的引理（user-registered entailment）：
  证明里写报错，各层上印 warning（文案的状态见 B 区文件）。
  这两种形状用 `[concept_extraction]` 登记时，印 `concept_extraction` 自己的那几句。
- E 区的 `concept_import_too_general`（登记的是 term pattern，不是规则；添加与删除）也在只在 theory 里生效的一组，已经实现（`contrib/concept` 92e8c2b，测试在 `tests/Reasoner/Local_Context_Warn_Test.thy`）：
  theory 层、concept 的块、instance context 里作用在 theory 上；locale 或 class 里印 warning；证明里报错。
  它经 B 区的 `Concept_Reasoner.setup_attribute` 与 `on_theory_as`，句子里说 pattern（12.9）。
  （名字作者 2026-12-26 定：「可以，用 concept_import_too_general」；E 区的 `CONCEPT_E_DIRECTION_PLAN.md` 2.7 第 8 条。）

### 11.3 Pure 的一件通用的事实

- 施加：一个声明的函数（attribute 的，或 morphism declaration 的）在一个上下文上的一次调用。
- 一次施加是哪一种：调用方自己的施加（默认）；bundle 单独带进这个上下文；locale 存着的声明再施加；随后丢弃的上下文里的试算。
  theory 上的施加没有这个值。这个值由产生施加的函数设、在那里恢复。
- 它把 Isabelle 的 `Context_Position` 里没有导出的 `really`（stock 里只经 `is_really_visible` 读）扩成四个值并导出；Isabelle 现有的行为不变。
- "调用方自己的施加"作默认只在每个代人施加的 Pure 的机制都标明自己时才对。自己调 locale 的登记函数的包读作"locale 存着的声明再施加"。读这个值的人把四种都写出来。
- 这里的"locale 存着的声明再施加"是 Isabelle 的 locale 的事，与 concept 的 activation 无关。

### 11.4 出不出声的判据

- 块里的一条声明在 theory 上施加一次、在块的每一层各施加一次（公共文件）；下面的判据只管后者。
  层数是 Isabelle 的 `Local_Theory.level`（最底下的 target 是 1，每嵌套一个块加 1，不在 local theory 里是 0）。
  "在一层上"只说这个上下文既不是证明的体、也不在陈述的模式里，与层数是两回事。
- theory 上不出声。
- 调用方自己的施加：在一层上（既不是证明的体，也不在陈述的模式里）、最底下的 target 是 locale 或 class、
  并且可见或正在重新登记定理（Pure 的标记 `Local_Theory.redeclaring`，A 区文件 7.5）时出声。
- bundle 带进来的：出声。locale 存着的声明再施加：不在一层上时出声。试算：不出声。
- 在 theory 与证明里生效的一组：在一层上什么都不做，判据说出声时印 warning；不在一层上照常登记。
  - 例外：template_rules 的信号 `Template_Rules.running` 开着时，`extract_concepts` 与 `concept_intro` 在一层上也把定理交给正在跑的遍历（B2 的 JW6）。
  - 包读一条 rule 的 attribute 列表时这个信号也开着，那时两者什么都不交（B2 的 JW12）。
  - `Template_Rules.running` 是 template_rules 自己的不带 attribute 的 bool `Config.T`，默认关：一次遍历的全程（`together` 里）与读 rule 的列表时开着，
    `when_ended` 的函数里与 `template_instantiation` 的 note 处关上。
  - （作者 2026-12-31 在 B2 的会话里：12:26:11 UTC「好吧，我同意最初的特设方案，要用一个不带有 attribute 的 bool Config.T 来开启关闭此特设」，
    12:26:43「准确来说是 template instantiation 这边要给个信号，正在 walk 中之类」，12:36:41「同意」B3 的方案；
    Fable 报告 `concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/JW6/REPORT_fable_2026-12-31.md`。）
- 只在 theory 里生效的一组：判据说出声时印 warning；否则在一层上或不可见时什么都不做；不是证明的体、层数为 0 时什么都不做；否则报错。
- 这一组里的两种（introduction rule about an arbitrary structure 与 user-registered entailment）在一层上、判据不出声、
  且最底下的 target 不是 locale 或 class 时，不是什么都不做，而是那一层照 B 区文件 32.7 补全；
  判据出声时只印 warning、不补；最底下的 target 是 locale 或 class 的层一律不补。
- 用 `[concept_intro del]` 或 `[concept_extraction del]` 删上面那两种规则时，在同样的层上不是什么都不做，而是收回这条规则在那一层存下的，
  不写下别的（B 区文件 32.7）；删别的规则时在一层上什么都不做。判据出声时只印 warning，locale 或 class 的层不碰。
- 印 warning 的函数只管印句子，不自己判断。

### 11.5 各处

- 不出声、并且生效：theory、theory 上的块、concept 的块、instance context、`instantiation`、`overloading` 里直接写的；theory 层的 `unbundle`、`open_bundle`；
  theory 的 `interpretation`、任何地方的 `global_interpretation`、class 的声明。
- 不出声、也不留下什么：定义 bundle（只是存下）；试算（partial evaluation、method closure、Eisbach 的 method 的定义，结果丢弃）；
  theory 里的 `thm r [..]`。
- 一次 warning：locale、class 里写的（含嵌套的块、experiment、`lemma (in L)`、locale 里的 `thm r [..]`、locale 或 class 的假设上）；
  locale、class 里的 `unbundle`、`open_bundle`；`context includes b`、`lemma includes b`、`context L opening b`、locale 里的 `context includes b`；
  工具替用户带进他点名的 bundle。`locale … opening b` 两次、`class … opening b` 四次（同句同位置）。
- 证明里（`have`、`note`、`using`、`simp add: r [..]` 等）与 `lemma` 的假设上：第一组登记；只在 theory 里生效的报错。
  `context … assumes`、`context … notes` 上只在 theory 里生效的登记也报错，与 lemma 的假设上的一样：它只进这个上下文，在哪里都不会生效（第 14 节第 74 条）。
- Eisbach 定义的 method 里写的只在 theory 里生效的 attribute：定义处不出声，用处报错。
- 证明里的 `include b`、`including b`、`interpret`（含 theory 层的 `instance` 的证明里的）：第一组登记；只在 theory 里生效的，每条存着的声明一条 warning。
- template rule 的遍历里施加在一个 instance 上的 attribute 列表（11.4 的例外）：
  命令的遍历里 `extract_concepts` 与 `concept_intro` 把定理交给这次遍历，在一层上也是；命令随后在各层上的 note 什么都不做；在 theory 上的 note 照今天登记。
- 不出声的后果：
  - 不直接在 theory 上的 `interpretation`（concept 的块、instance context、locale、class、`instantiation`、`overloading`、`bundle … begin` 里的）：
    这个 interpretation 带来的 concept 的声明在那里不登记，用户得不到提示；
  - `sublocale`、`subclass`、locale 与 class 的 import、重开 locale（`context L begin`、`lemma (in L)`、`print_locale`）：
    存着的声明到 interpretation 处才生效，写声明处已印过 warning。
- 导入的重放读作调用方自己的施加，在设成不可见的上下文上，处处不出声；包不另加"正在重放"的标志。
  它留下的照 11.4 的判据：theory 上登记；证明里（`use_concept`）在 theory 与证明里生效的一组照常登记（E 区文件）；
  块的层上，以及只在 theory 里生效的一组在 theory 之外，什么都不做。
- `lemma includes b` 处印的句子说 "takes effect only in the theory and in proofs"；这个 lemma 自己的证明拿不到那条规则（要写 `including b`）；
  句子说的是在哪里生效，不改。

## 12. 用户可见的文案（逐字）

### 12.1 通用的规则

- 下面各段文案里的名字、项与类型都是例子（`op1`、`op2` 之类只是示意），用时填实际的；12.6 里引的 `"notation (output)"` 是用户写的命令与 print mode。
- `⌂` 附位置（PIDE 里是红线，批构建里渲染成行号）；没有位置时不印。不手写行号，不复述操作数。
- concept 的 field 与 view 在文案里叫 component。叫用户做什么的那句以 "Please" 开头。一段报错里不重复信息。不猜用户想用哪个结构或哪个项。
- 报错的行末不带句号（公共文件）；本节已批的 warning 逐字如此；新拟的 warning 与 trace 的行末同样不带句号（公共文件）。
- 对用户说 "write the structure"、"written without a structure"、"structure"；不说 index、subscript、original。
- 建议说 implicit structure（Isabelle 自己的报错也说 "Illegal reference to implicit structure"）；只说 mark 可能不清楚。
  （作者 2026-12-24：「设计 D 12.1 里"对用户不说 implicit structure"这条规则是整个放开 / 而且现在是建议说 implicit structure / 单独说 mark 可能不清晰」。）
- 候选行的 `:` 各行对齐，括号各行对齐；宽度按看到的列数（`⇘`、`⇙` 各算一列）；候选的项与类型各印成一行，不在页宽处折。
- 列举：说其中之一时两项 `"a" or "b"`、三项及以上 `"a", "b" or "c"`；说全部时用 and（`"a" and "b"`、`"a", "b" and "c"`，作主语时带 `⌂`）；
  单复数与 is/are 按个数算。
- 不是中缀的 notation 在句子里引定界符、参数的位置写 `_`（`"[_, _]"`）；infix、prefix、postfix、零元的引符号本身。
- 句子里有断句歧义的名字、项、类型加双引号；候选的列表里单独成行的项与类型、mixfix 的标注、括号里的 `G :: nat monoid` 不加。
- 候选的项怎样印：
  - 靠类型以外的东西区分时（几个 concept 或几个 implicit structure 各给一个项），用 D 区的打印在报错处的上下文里印读回来正是这个候选的最短的写法
    （项有读得回来的名字时如 `cmult⇘G⇙`），没有就印名字，运算单独出现时印成 section；这样的行行末不带括号。
  - 靠类型区分时（类型未定；没有候选对得上），按 stock 的形式印（关掉 D 区的折回，与符号列表同一个函数），隐藏 projection 照常；
    短名是此处有 implicit structure 提供的名字时印限定的名字。
  - 照 5.10 包成 `λas. C (t as)` 的候选印成这个 λ 项，binder 用普通的名字 `x0`、`x1`……，不印内部的名字；
    与项里的变量重名时取 Isabelle 给的不重名的名字（`x0a`）。例：`λx0. group (group.sub G2 x0)`。这样的行读得回去，可以照抄。
    header 的整条假设处照抄 λ 行例外：header 因读时认出的类别与建好的表不同被拒绝，报错给出要写的 `C K`（第 6 节、第 14 节第 80 条）；
    没有操作数的行（`wp1 (wp1.wsame hB)`）不在此列。
    （Fable agent 2026-12-26 定，`concept_D_open_items_2026-12-15/fable/audit_two_messages.md`；作者 2026-12-27 准许写入。）
- 靠类型区分的候选行末的括号说它出自哪里：mark 的写 `(from "C K"⌂)`（`fixes R :: "'a ring" (structure)` 也引成 `(from "ring R"⌂)`）；
  块的结构不带 `⌂`（`(from "ring \<S>")`、`(from "group int.group")`）；header 的引那条假设；按类型读的写 `(if G :: nat monoid)`；
  默认结构的写 `(from the structure "G")`；类型自带的那一条写 `(without a structure)`；两样同在时写 `(from "grp G"⌂, if G :: 'a grp)`。
- "没有候选对得上"那一段列出全部候选，照候选的次序；印的类型是报错那一刻出现处的类型。
- 报错里列候选时，带类型的项相同的候选只列一行。
- 多个未定的 placeholder 各报一段。
- 用于名字时：`Ambiguous notation "k⇘G⇙"⌂` 换成 `Ambiguous name "k⇘G⇙"⌂`；`Notation "k⇘G⇙"⌂ cannot be resolved` 换成 `The name "k⇘G⇙"⌂ cannot be resolved`；
  理由里引裸名字（`provides "le"`）。
  名字没有 `k⇩∅` 的各段（`inv⇩∅` 读作 `CONST inv`），也没有"几条都对得上、没有一条更具体"的那一段；也没有"没有写结构、没有任何候选"那一段（2.4）。
- 叫用户照抄的候选行（mark 的结构里那部分类型未定的那一段）按上面"靠类型区分时"的形式印（关掉 D 区的折回），
  再在用户读的上下文里读回去；读不回的那一行才改用读得回来的打印。
  哪一行怎样写都读不回时（如 mark 的结构里的变量被内层同名的 binder 遮住），那一段的末行换成 `Please annotate "S"⌂ with its type`（12.2）。

### 12.2 读入

reserved：

```
Notation "'_" is reserved and cannot be used for user constants
```

类型未定。首行只说有歧义：

```
Ambiguous notation "+"⌂
Candidates:
  monoid.mult (ring.add R)  : 'a ⇒ 'a ⇒ 'a           (from "ring R"⌂)
  plus                      : ?'a::plus ⇒ ?'a ⇒ ?'a  (without a structure)
Please annotate an operand with its type
```

- 符号的末行：几个操作数共用这个类型时如上；一个操作数 `Please annotate the operand with its type`；没有操作数 `Please annotate it with its type`；
  操作数的类型各不相同 `Please annotate its operands`。
- 名字的末行引这个名字，下一条的情形除外：

```
Ambiguous name "inv"⌂
Candidates:
  group.inv G         : 'a ⇒ 'a                  (from "group G"⌂)
  Hilbert_Choice.inv  : (?'a ⇒ ?'b) ⇒ ?'b ⇒ ?'a  (without a structure)
Please annotate "inv" with its type
```

- 名字的候选里列出了照 5.10 包成 `λas. C (t as)` 的时，末行照符号的规则（按操作数的个数与类型），不引名字：

```
Ambiguous name "sub"⌂
Candidates:
  λx0. group (group.sub G x0)   : 'a set ⇒ bool    (from "group G"⌂)
  λx0. group (group.sub G2 x0)  : 'b set ⇒ bool    (from "group G2"⌂)
Please annotate the operand with its type
```

  候选行上印的是整条命题的读法与它的类型（`'b set ⇒ bool`），不是这个名字自己的类型：照它写在名字上（`(sub :: 'b set ⇒ bool) K`）是 Isabelle 的类型错误。
  名字上能写的是实例自己的类型（`(sub :: 'b set ⇒ 'b group) K`，5.10），候选行上没有印；操作数的类型印着，写在操作数上读得通（`sub (K :: 'b set)`），所以末行请用户标操作数。
  列出的候选里有一个是这样的就照此，其余的不是也一样：标操作数对每一行都管用。
  一个都没有时照旧引名字；不在整条命题的位置上的名字没有这样的候选。
  写在 `e` 后面的 mark 的 `e`（5.10）也没有：那里候选不包，末行引名字，类型写在名字上读得通（`(wsame :: 'b wp1) ⟦structure⟧`）。
  （Fable agent 2026-12-27 定，`concept_D_open_items_2026-12-15/fable/wrapped_hint.md`；同日在 cf866db 上量过，
  `concept_D_open_items_2026-12-15/wrap_probe/results.txt`；作者 2026-12-27 06:57:31 UTC「准许这两件」准许写入；实现于 contrib/concept 4489498。）

- 默认结构的候选：

```
Ambiguous notation "𝟭"⌂
Candidates:
  Concept_Alg.monoid.one M  : 'b    (from "monoid M"⌂)
  Group.monoid.one G        : 'a    (from the structure "G")
Please annotate it with its type
```

- `k⇩∅` 的变体：首行 `Ambiguous notation "+⇩∅"⌂`，候选行都是 `(without a structure)`，末行照符号的规则。

类型已定、没有候选对得上（只对 placeholder；开着 coercion 时还要经 coercion 对得上的不是恰好一个，5.7）：

```
Notation "⊗"⌂ cannot be resolved: no candidate fits its type "int ⇒ int ⇒ int"
Candidates:
  monoid.mult R  : 'a ⇒ 'a ⇒ 'a    (from "ring R"⌂)
  monoid.mult S  : 'b ⇒ 'b ⇒ 'b    (from "ring S"⌂)
```

- 名字的首行 `The name "inv"⌂ cannot be resolved: no candidate fits its type "int ⇒ ?'c"`，末行加 `If "inv" is meant as a variable, please fix it first`。
- 5.11 的读法里，implicit form 的出现处报这一段时只印首行，不列候选，名字不加 `If "inv" is meant as a variable, please fix it first` 那一行；explicit form 与 `k⇩∅` 的各段不变。
  （作者 2026-12-29 08:35:33 UTC「批准」：首行照上面两句原样，后面什么都不接。）
- 带下标按类型读（不是写成 `k⇘C K⇙` 的）、读的时候结构的类型还没有全知道的变体（没有类型，或只知道一部分，如 `G::_ om`，5.4）：

```
Notation "⊙⇘G⇙"⌂ cannot be resolved: no candidate fits its type "real ⇒ real ⇒ real"
Candidates:
  natm.op G  : nat ⇒ nat ⇒ nat    (if G :: nat monoid)
  intm.op G  : int ⇒ int ⇒ int    (if G :: int monoid)
Please annotate "G" with its type
```

  最后的检查里，结构的类型没有 type constructor、或没有候选的结构的类型与它相合、而它的 type constructor 是某个候选的结构的类型也有的时候用它，
  即使文本在别处定了 `G` 的类型（`x ⊖⇘G⇙ y ∧ G = (H :: bool om)`）。
  读的时候类型只知道一部分的结构同样：最后没有候选的结构的类型与它相合时用这个变体，列出全部候选（`(x::bool) ⊖⇘G::_ om⇙ y`）。
  这个变体的候选行与末行里，结构不带写在它外面的类型（`(if G :: nat om)`、`Please annotate "G" with its type`）；首行照写出来的形式。
  （这一处：代码审计看到列表为空，Fable agent 2026-12-26 定，`concept_D_open_items_2026-12-15/fable/audit_two_messages.md`；作者 2026-12-27 准许写入。）
  没有一个候选的结构的类型有那个 type constructor 时不用这个变体，用下面"带下标、结构的类型上没有这个符号或名字"那一段。
  名字的首行 `The name "inv⇘G⇙"⌂ cannot be resolved: no candidate fits its type …`。
  读的时候 `G` 的类型已经全知道，或最后有候选的结构的类型与它相合时，照原句，只列结构的类型与它相合的候选，不加括号与末行。
- `k⇩∅` 的变体：

```
Notation "+⇩∅"⌂ cannot be resolved: no candidate fits its type "int set ⇒ int set ⇒ int set"
Candidates:
  op1  : ?'a::foo ⇒ ?'a ⇒ ?'a  (without a structure)
  op2  : ?'a::bar ⇒ ?'a ⇒ ?'a  (without a structure)
```

类型同时对得上同一张表里的几条符号、没有一条更具体（候选按候选的次序，同一张表里自己的 entry 新的在前）；
这个符号的几个 original constant 都对得上、没有一个更具体时也用这一段，那时首行引不带下标的符号，每行行末是 `(without a structure)`：

```
Ambiguous notation "⊗"⌂: the overloaded "⊗" has multiple bindings that match the type "'a ⇒ 'a ⇒ 'a" of this occurrence, and none of them is more specific
Candidates:
  X.ract \<S>  : 'a ⇒ ?'c ⇒ 'a    (from "X \<S>")
  X.lact \<S>  : ?'b ⇒ 'a ⇒ 'a    (from "X \<S>")
Please write the intended term directly instead of the notation
```

- 这一段只用于符号；名字的两条不按具体程度排，报下面"几个 concept"或"两支 theory"的那一段。
- 写了结构的出现处：首行开头引写出来的形式，中段引符号（`Ambiguous notation "⊗⇘G⇙"⌂: the overloaded "⊗" has multiple bindings that match …`）。
- `k⇩∅` 的变体：

```
Ambiguous notation "+⇩∅"⌂: the overloaded "+" has multiple bindings that match the type "nat ⇒ nat ⇒ nat" of this occurrence, and none of them is more specific
Candidates:
  op1  : ?'a::foo ⇒ ?'a ⇒ ?'a  (without a structure)
  op2  : ?'a::bar ⇒ ?'a ⇒ ?'a  (without a structure)
Please write the intended term directly instead of the notation
```

没有写结构、没有任何候选：

```
Notation "⊗"⌂ cannot be resolved: no implicit structure here provides it
Please write "⊗⇘the structure⇙" to say which structure is meant
```

只用于符号；没有 implicit structure 提供的名字照 Isabelle 的读法（2.4）。
（首行作者 2026-12-24 批：「批准 P1 P2 P3 P4 P5」。）

没标的结构（9.5；语句读通时是 warning，每个没标的结构一条；语句被拒绝时同样的文字接在报错后面；
符号或名字后的 `⌂` 是它第一个算数的出现处，符号与名字照这些出现处在文本里的次序列，第二行同序；事实后的 `⌂` 是事实写的地方）：

```
The structure "G" does not provide "*"⌂ here, as "group G"⌂ is not marked as an implicit structure
If "G" is meant, please write "group G ⟦structure⟧" or "*⇘group G⇙"
```

两个符号或名字：

```
The structure "G" does not provide "*"⌂ and "carrier"⌂ here, as "group G"⌂ is not marked as an implicit structure
If "G" is meant, please write "group G ⟦structure⟧", or "*⇘group G⇙" and "carrier⇘group G⇙"
```

三个及以上：

```
The structure "G" does not provide "*"⌂, "𝟭"⌂ and "carrier"⌂ here, as "group G"⌂ is not marked as an implicit structure
If "G" is meant, please write "group G ⟦structure⟧", or "*⇘group G⇙", "𝟭⇘group G⇙" and "carrier⇘group G⇙"
```

结构不是变量时如 `The structure "quotient G N" does not provide "*"⌂ here, as "group (quotient G N)"⌂ is not marked as an implicit structure`，
第二行 `If "quotient G N" is meant, please write "group (quotient G N) ⟦structure⟧" or "*⇘group (quotient G N)⇙"`。
事实照写出的样子引（其中的 composite name 照 7.3 印成它展开的那串 projection）；符号与名字用 `quoted` 引（不是中缀的照 12.1）；下标写判断试读过的 `k⇘C K⇙`。
只加标记、操作数的类型又定不下来时，接着是 Isabelle 要求标注类型的那一句（5.8）。
（作者 2026-12-24 批：「批准文案」，此前要求 "as an implicit structure"。）

接在报错后面时（9.5），格式固定：检查的报错原样在前，换一行，然后每个没标的结构各两行，就是上面的文字，一字不改；
结构之间只换行，次序与 warning 相同；不加别的字、别的分隔；判断没有项时报错不动。例（D 区自己的报错之后）：

```
Notation "⊗"⌂ cannot be resolved: no implicit structure here provides it
Please write "⊗⇘the structure⇙" to say which structure is meant
The structure "G" does not provide "⊗"⌂ here, as "group G"⌂ is not marked as an implicit structure
If "G" is meant, please write "group G ⟦structure⟧" or "⊗⇘group G⇙"
```

Isabelle 的类型错误自己以换行结尾，那里与这段文字之间有一个空行：

```
Type unification failed: Variable 'a::type not of sort times

Type error in application: incompatible operand type

Operator:  (*) :: ??'a ⇒ ??'a ⇒ ??'a
Operand:   x :: 'a

The structure "G" does not provide "*"⌂ here, as "group G"⌂ is not marked as an implicit structure
If "G" is meant, please write "group G ⟦structure⟧" or "*⇘group G⇙"
```

结构标了、mark 点的 concept 没有这个符号或名字时（9.5，只接在报错后面；排在上面那一种之后，按第一个算数的出现处排）：

```
The structure "poly_ring" does not provide "divides"⌂ here, as it is marked as "ring" rather than "commutative_ring"
If "poly_ring" is meant, please mark it as "commutative_ring", or write "divides⇘commutative_ring poly_ring⇙"
```

两个符号或名字：

```
The structure "poly_ring" does not provide "divides"⌂ and "prime_elem"⌂ here, as it is marked as "ring" rather than "commutative_ring"
If "poly_ring" is meant, please mark it as "commutative_ring", or write "divides⇘commutative_ring poly_ring⇙" and "prime_elem⇘commutative_ring poly_ring⇙"
```

三个及以上：

```
The structure "poly_ring" does not provide "divides"⌂, "prime_elem"⌂ and "principal_ideal"⌂ here, as it is marked as "ring" rather than "commutative_ring"
If "poly_ring" is meant, please mark it as "commutative_ring", or write "divides⇘commutative_ring poly_ring⇙", "prime_elem⇘commutative_ring poly_ring⇙" and "principal_ideal⇘commutative_ring poly_ring⇙"
```

没有 mark、结构来自所在的块时，第一行的后半句不同，其余相同：

```
The structure "\<S>" does not provide "⊙"⌂ here, as it is "ring" in this block rather than "commutative_ring"
If "\<S>" is meant, please mark it as "commutative_ring", or write "⊙⇘commutative_ring \<S>⇙"
```

同一个结构标了几个 concept 时都列出，如 `as it is marked as "ring" and "ordered_group" rather than "commutative_ring"`；又有 mark 又是块的结构时只说 mark 的。
（第一行的说法作者 2027-01-02 04:30:14 UTC 提出，05:11:16「批准文案，准许写进设计 D」。）

认这段文字（调用方改写或去掉它时）：一个结构的第一行以 `The structure "` 开头、以 ` is not marked as an implicit structure` 结尾，
或含 ` here, as it is ` 且以 ` rather than "C"` 结尾（`C` 是 concept 名），下一行以 `If "` 开头。
它紧跟检查的报错，不一定在整条消息的末尾：命令可以在后面接自己的话（顶层的 `At command "lemma"⌂`，`cat_error`）。
接在包的报错后面时（9.5 的例外）格式相同，只是没有 `⌂`。

`k⇩∅` 而 overloaded symbol 没有 original constant：

```
Notation "⊗⇩∅"⌂ cannot be resolved: "⊗" has no meaning without a structure
```

带下标、结构的类型上没有这个符号或名字：

```
Notation "⊑⇘G⇙"⌂ cannot be resolved: no concept with the type "'a group" of "G" provides "⊑"
```

```
The name "le⇘G⇙"⌂ cannot be resolved: no concept with the type "'a ordered_group" of "G" provides "le"
"le" is a name of the component "ord" of "G"; please write the structure: "le⇘ord⇘G⇙⇙"
```

（第二行只在被查的 concept 有一个带名字的 component 的 concept 提供这个名字时加。）

带下标、按类型读出两个意思：

```
Ambiguous notation "⊙⇘G⇙"⌂
Candidates:
  (⊙⇘comm_group G⇙)       : 'a ⇒ 'a ⇒ 'a
  (⊙⇘nilpotent_group G⇙)  : 'a ⇒ 'a ⇒ 'a
Please write one of the above terms
```

- 用于名字时首行是 `Ambiguous name "k⇘G⇙"⌂`。owner concept 的 static notation table 与一个共用类型的 concept 各给一个项时：

```
Ambiguous name "center⇘G⇙"⌂
Candidates:
  center⇘group G⇙       : 'a set
  center⇘comm_group G⇙  : 'a set
Please write one of the above terms
```

- "带下标、按类型读出两个意思"这一段（符号与名字都是）多半出在 theory 合并之后；不合并时，一个 refinement 经它的 header 拿到的 entry
  与另一个 refinement 自己的 entry 之间也会有。只在两个项都对得上类型时报这一段；操作数的类型未定时报"类型未定"的那一段。
- 挂在同一个常量上的几张实例的表在 instance context 之外各给一个项时也用这一种，候选印全名：
  首行 `Ambiguous name "foo⇘int.monoid⇙"⌂`，候选 `int.monoid.foo` 与 `int.comm_monoid.foo`。

带下标、结构的类型未定：

```
Ambiguous notation "*⇘G⇙"⌂: the type of "G" is not determined
Candidates:
  monoid.mult G                 : 'a ⇒ 'a ⇒ 'a    (if G :: 'a monoid)
  monoid.mult (group.monoid G)  : 'a ⇒ 'a ⇒ 'a    (if G :: 'a group)
Please annotate "G" with its type
```

用于名字时首行 `Ambiguous name "carrier⇘G⇙"⌂: the type of "G" is not determined`。

mark 的结构里那部分类型未定（出现处的类型已全定）：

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

- 对不上 τ 的候选行末加 `if K :: T`，留下的类型变量写成 `_`；写了结构的出现处首行引写出来的形式。

同一段，有一个候选怎样写都读不回时（12.1），末行换一句；`⌂` 在 mark 里的那个结构处，符号与名字都用这一句
（作者 2026-12-20 11:39:24 UTC 批：「同意，第三种情形用这一句」）。例：`∀S. magma S ⟦structure⟧ ⟶ (∀S. (m::nat) * n = S)`：

```
Ambiguous notation "*"⌂
Candidates:
  magma.mult S  : nat ⇒ nat ⇒ nat    (from "magma S"⌂, if S :: nat magma)
  times         : nat ⇒ nat ⇒ nat    (without a structure)
Please annotate "S"⌂ with its type
```

整条命题的位置上，几条 implicit structure 各给一个照 5.10 包着的候选，都对得上出现处的类型、给出的结构的类型不同（5.10）：

```
Ambiguous name "wsame"⌂
Candidates:
  wp1 (wp1.wsame A)   : bool    (from "wp1 A"⌂)
  wp1 (wp1.wsame A2)  : bool    (from "wp1 A2"⌂)
Please write one of the above terms
```

- 候选行照上一段的印法（叫用户照抄的候选行，12.1），行末写它出自哪里，对得上的候选行没有 `if K :: T`；
  对不上出现处的类型、所需的类型落在没有声明类型的结构上的行照上一段带上它
  （`wp8.wany E  : int list ⇒ bool    (from "wp8 E", if E :: int wp8)`，2026-12-28 量过，`concept_D_open_items_2026-12-15/wrap_probe3/results.txt`）；有操作数的候选是 λ 项
  （`λx0. wp1 (wp1.wnat A x0)  : nat ⇒ bool`）。列出全部剩下的候选，没包着的也在内。
  每行印的类型是出现处读成这一行的候选时的类型。对得上出现处的类型的候选印的就是出现处的类型，与上一段相同；
  出现处的类型未定、候选对不上它时，印的是出现处的类型与这个候选的类型合一之后的样子。
  例（`A :: 'a wp1`、`A2 :: 'b wp1`、`E :: 'c wp5` 都标了；`wp1.wany :: 'a wp1 ⇒ 'd ⇒ 'a wp1`，`wp5` 有 field `wany :: nat ⇒ bool`）：
  `… ⟹ wany y`、`y` 没有类型时，包着的两行印 `?'a ⇒ bool`，第三行是 `wp5.wany E  : nat ⇒ bool`。
  用于符号时首行 `Ambiguous notation "k"⌂`。
- 末行只有这一句：操作数上没有类型可标，候选行可以照抄。名字上写实例自己的类型也读得通（`(wsame :: 'b wp1)`，5.10），候选行上没有印它，末行不提；
  哪一行怎样写都读不回时也不换。
- 上一段的情形同时出现时，两种行列在同一段里。
- （Fable agent 2026-12-27 定，`concept_D_open_items_2026-12-15/fable/wrapped_no_operand.md`，作者 2026-12-27 06:57:31 UTC「准许这两件」准许写入；
  每行的类型：Fable agent 同日定，`fable/wrapped_rows_type.md`，改之前第三行印成 `?'a ⇒ bool`（`wrap_probe/results_after_change.txt` 的 G 段），
  作者 2026-12-27 09:27:39 UTC「准许」准许写入；实现于 contrib/concept 4489498。）

没有写结构、同一个结构的几个 concept 把这个符号或名字绑到不同的项（或一张表里一个符号或名字留着几个 concept 带来的几个项）：

```
Ambiguous notation "⊑"⌂
Candidates:
  (⊑⇘div_monoid M⇙)     : 'a ⇒ 'a ⇒ bool
  (⊑⇘suffix_monoid M⇙)  : 'a ⇒ 'a ⇒ bool
Please write one of the above terms
```

用于名字时首行 `Ambiguous name "k"⌂`。

同一个 concept 在两支或更多 theory 里各绑了一次（候选行印名字；提示里不提"在这个 theory 里再绑一次"）：

```
Ambiguous notation "*"⌂: concept "group" binds it in the theories "Mine" and "Other"
Candidates:
  gmult  : 'a ⇒ 'a ⇒ 'a
  omult  : 'a ⇒ 'a ⇒ 'a
Please write one of the above terms
```

用于名字时首行 `Ambiguous name "k"⌂: …`。
三支或更多时首行把这些 theory 都列出：`Ambiguous notation "*"⌂: concept "group" binds it in the theories "Mine", "Other" and "Third"`。
列的是候选行里这个 concept 在这个符号或名字上的各条声明所在的 theory，每支一次，照候选行的次序；不到两支时首行不说这个原因。
（Fable agent 2026-12-16 受作者委托定；"in the theories"、各种个数一种写法，作者 2026-12-24 批。）

带下标、`K` 是 implicit structure、它的 mark 所说的 concept 没有这个符号或名字、按类型读又有两个意思：

```
Ambiguous notation "÷⇘G⇙"⌂: "monoid G"⌂ does not provide "÷"
Candidates:
  (÷⇘comm_group G⇙)       : 'a ⇒ 'a ⇒ 'a
  (÷⇘nilpotent_group G⇙)  : 'a ⇒ 'a ⇒ 'a
```

`G` 上几个 mark 都没有时 `"monoid G"⌂ and "comm_monoid G"⌂ do not provide "÷"`；三个及以上 `"a"⌂, "b"⌂ and "c"⌂ do not provide …`。

`k⇘C K⇙` 而 `C` 不提供 `k`：

```
Notation "⊙⇘monoid G⇙"⌂ cannot be resolved: "monoid" does not provide "⊙"
```

用于名字时 `The name "pow⇘monoid G⇙"⌂ cannot be resolved: "monoid" does not provide "pow"`。

下标前面的标识符不是表里的名字：

```
The name "f"⌂ cannot be written with a structure "G": no concept has a component, definition or instance named "f"
```

mark 的 structure term 里用到只有写在它后面、范围盖住它的 mark 才提供的符号或名字（`inside "…"` 引的是那个 mark）：

```
The name "sub"⌂ cannot be resolved inside "group (sub H)"⌂
Please write its structure: "sub⇘G⇙"; or if "sub" is meant as a variable, please fix it first
```

符号的写法 `Notation "⊠"⌂ cannot be resolved inside "group (H ⊠ K)"⌂` / `Please write its structure: "⊠⇘G⇙"`。header 里的写法：

```
Notation "⊙"⌂ cannot be resolved inside "group (sub (A ⊙ B))"⌂
Please write its structure: "⊙⇘comm_group (quotient N)⇙"
```

下标里写的是提供这个符号的那条假设的 `C K`（只写 `K` 不知道按哪个 concept 读）；那条假设的头是 trigger shape 时写 `C e`，`e` 照它写的样子（第 6 节）。

名字的第二行末尾接 header 的变体 `…; or if "x" is meant as a variable, please bind it with "⋀x." or use another name`。

一个 mark 写在另一个 mark 的 structure term 里：

```
"grp H ⟦structure⟧"⌂ cannot be written inside "grp (F (grp H ⟦structure⟧))"⌂
Please write it before "grp (F (grp H ⟦structure⟧))", or annotate the term it is meant for with "⟦structure: grp H⟧"
```

带下标按类型读、结构的类型还不知道、也没有找到候选时：

```
Notation "⊛⇘G⇙"⌂ cannot be resolved: no concept provides "⊛"
The name "twice⇘G⇙"⌂ cannot be resolved: no concept provides "twice"
```

正在读 header、该 header 查得到这个符号或名字时，改用：

```
Notation "⊚⇘G⇙"⌂ cannot be resolved: the type of "G" is not determined
Please annotate "G" with its type
```

名字的第一行以 `The name "pe7⇘G⇙"⌂ cannot be resolved` 开头，余下不变。

### 12.3 声明处

同一个 concept 在同一个 theory 里把同一个名字声明两次：

```
The name "inv" is already bound to "group.inv" in concept "group"
Please use a different name
```

声明处被拒绝的绑定（符号的首行 `The notation "*" is already bound to …`，末行 `Please use a different symbol`）。
refinement 改绑它拿到的名字：

```
The name "center" is already bound to "group.center" in concept "group"
Concept "comm_group" inherits this name and cannot define it again
Please use a different name
```

refinement 改绑它拿到的符号：

```
The notation "*" is already bound to "monoid.mult" in concept "monoid"
Concept "comm_monoid" inherits this notation and cannot bind it to another term
Please use a different symbol
```

变相的覆盖：

```
The notation "*" is already bound to "monoid.mult" in concept "monoid"
Concept "comm_group" inherits this notation and cannot bind it to another term, not even at the type "nat ⇒ nat ⇒ nat"
Please use a different symbol
```

同一个类型上不相干的 concept：

```
The name "center" is already bound to "comm_group.center" in concept "comm_group"
Concept "nilpotent_group" has the same type "'a group" and cannot bind it to another term
Please use a different name
```

owner concept 声明一个共用类型的 concept 已经有的名字：

```
The name "center" is already bound to "comm_group.center" in concept "comm_group"
Concept "comm_group" inherits from "group" and would then have two meanings for it
Please use a different name
```

instance context 里：

```
The name "inv" is already bound to "group.inv" in concept "group"
The instance context "group.sub" cannot bind it to another term
Please use a different name
```

header 的一条假设把 concept fact 写在合取里面（flex mode 是 warning；strict mode 报错，`should` 换成 `must`）：

```
The concept fact "comm_monoid \<S>" should be an assumption of its own, but in assumption "c"⌂ it appears inside a conjunction
```

```
The concept facts "comm_monoid \<S>" and "finite_group \<S>" should each be an assumption of their own, but in assumption "c"⌂ they appear inside a conjunction
```

header 里说别的结构的假设，structure term 的类型里有不是 X 的类型参数的类型变量：

```
Extra type variable 'b in concept "X": every type variable must be a type parameter of the concept
The assumption "q"⌂ may need a type annotation on the term "SOME G. True"
```

复数：`Extra type variables 'b, 'c in concept "X": …`；`… may need type annotations on the terms …`。

concept 的短名同时是某个 concept 里的名字：

```
The assumption "ab"⌂ applies "abelian" to "\<S>", but "abelian" is both a concept and a name in concept "group". Please write "Lib.abelian \<S>" for the concept
```

读 header 时认出的类别与 X 建好的表认的不同（第 6 节；flex mode 与 strict mode 都是报错；引号里的项是检查之后的那条 concept fact，
照这条假设写成它之后读它用的表印（第 2 类的边与写在它前面的第 4 类），header 自己的名字写成名字，major view 的 projection 照常藏，不折回缩写：
`cm: "comm_monoid mon"` 给 `"comm_monoid \<S>"`，`q: "cq N"` 给 `"comm_group (quotient N)"`；作者 2026-12-16 批）：

```
The assumption "a"⌂ is read as a concept fact that its text does not show
Please write it as "comm_group \<S>"
```

"fix it first" 在 header 里的变体：`If "inv" is meant as a variable, please bind it with "⋀inv." or use another name`，用在"没有候选对得上"那一段的末行；
接在第二行末尾的小写写法用在 "cannot be resolved inside" 那一段（12.2）。

### 12.4 mark 与 indexed syntax

不是 concept 的类型的变量上写 `(structure)`（块外 flex mode 是 warning；块里与 strict mode 是报错；`⌂` 在 `(structure)` 处；
类型照 Isabelle 自己的打印，短名不唯一时印长名）：

```
Obsolete usage: the variable "G" marked with "(structure)"⌂ should have a concept type, but its type is "('a, 'b) monoid_scheme"
```

```
The variable "G" marked with "(structure)"⌂ must have a concept type, but its type is "('a, 'b) monoid_scheme"
```

没写类型的变量上写 `(structure)`：

```
The variable "G" marked with "(structure)"⌂ must be annotated with its type
```

structure 子句（与 `concept_instance` 的 `if G: "T" (structure)`）的类型不是 concept 的类型；没写类型或写 `_`（`⌂` 在 `K` 处）：

```
The structure "H"⌂ must have a concept type, but its type is "'a set"
```

```
The structure "G"⌂ must be annotated with a concept type
```

被标记的不是 concept fact（命题后面的 `(structure)` 与项里的 `⟦structure⟧` 同一句；注解另一句）：

```
The term "finite M"⌂ marked as an implicit structure must be a concept fact
```

（作者 2026-12-24 批。）

```
The term "finite M" written in "⟦structure: …⟧"⌂ must be a concept fact
```

`context … begin` 里 mark 的结构有没固定的变量：

```
The structure "G"⌂ is an unfixed variable, which is not allowed
```

```
The structure "quotient G N"⌂ contains an unfixed variable "G", which is not allowed
```

```
The structure "quotient G N"⌂ contains unfixed variables "G" and "N", which is not allowed
```

管整条语句的 mark 写在不接受它的地方（引号里：`locale`、`experiment`、`class`、`interpretation`、`global_interpretation`、`sublocale`、`interpret`
这七个命令里是命令的名字，变量上的 `(structure)` 与它们的 `for` 也是；concept 的 header 的 `for` 是 `for`；
括号写在传不到的命令上时（9.1）是命令的名字，`⌂` 在括号处）：

```
Marking "G"⌂ as an implicit structure is not allowed in "locale"
```

```
Marking "G"⌂ as an implicit structure is not allowed in "axiomatization"
```

结构不是变量时如 `Marking "quotient G N"⌂ as an implicit structure is not allowed in "locale"`；header 的 `for` 是 `… not allowed in "for"`。
（作者 2026-12-24 批。）

别处变量上写在 concept 的类型上、没有命令把它当作 mark 的 `(structure)`（`obtains`、`consider` 的变量，header 之外的各处 `for`，定义的头，
固定变量上的 `notation`、`write`；
不知道用户写的关键字；`⌂` 在 `(structure)` 处；作者 2026-12-18 批）：

```
Marking "H"⌂ as an implicit structure is unsupported here
```

（作者 2026-12-24 批。）

新写带 `\<index>` 的记号（块外 flex mode 是 warning；块里与 strict mode 报错；`⌂` 在 mixfix 的标注处；concept 的 header 里 field 的 mixfix 写了 `\<index>` 用报错那句）：

```
Obsolete usage: the mixfix annotation of "conj"⌂ should not contain "\<index>"
```

```
The mixfix annotation of "conj"⌂ must not contain "\<index>"
```

```
Obsolete usage: the syntax declaration of "_finsum"⌂ should not have an argument of type "index"
```

```
The syntax declaration of "_finsum"⌂ must not have an argument of type "index"
```

没有加载 `Concept` 时由 Pure 自己报的三句（9.1 说的例外）：命题后面的 `(structure)`：

```
The proposition "finite M" marked with "(structure)"⌂ must be a concept fact
```

structure 子句或括号写了类型的，用上面的 `The structure "H"⌂ must have a concept type, but its type is …`；
没写类型或写 `_` 的，用 `The structure "G"⌂ must be annotated with a concept type`。
加载了 `Concept` 时，命题后面的 `(structure)` 改用 `The term … marked as an implicit structure …` 那一句。
`Marking … is not allowed in "axiomatization"` 也由 Pure 报（没有命令接住的括号，一个 mark 一行），但它不提 concept，不在这三句里。

### 12.5 生效的 production 的 warning

下面每一条 warning 在印出的那些行之后都另有一行，讲怎样改优先级（2.7）；下面的例子里省去。说一个符号的，符号照首行那样引：

```
Please use the attribute "notation_precedence" to give "⊗" another precedence
```

印成一张表的（几行说的是同一个符号时也是）：

```
Please use the attribute "notation_precedence" to give a symbol another precedence
```

（作者 2027-01-02 09:51:47 UTC「按你建议来」；contrib/concept a84a78b。）

theory 合并时的那一种（印在 `theory` 那一行，不带 `⌂`；只是排版不同不印）：

```
The mixfix syntax of "⊗" is already specified as infixl ‹⊗› 70, and the incompatible specification "infixr ‹⊗› 65" of theory "L2.Lattice" is ignored
```

```
The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:
  "⊗"    infixl ‹⊗› 70   ignored: infixr ‹⊗› 65 of theory "L2.Lattice"
  "⊕"    infixr ‹⊕› 55   ignored: infixl ‹⊕› 60 of theory "L2.Lattice"
```

- 被 displace 的 indexed 的 notation 的变体：同两句，库的标注照原样印，带 `\<index>`（`ignored: infixl ‹⊗\<index>› 70 of theory "HOL-Algebra.Group"`）。
- theory 开头 displace 不带 `\<index>` 的 stock notation 时（2.7）也印这两句，库的标注照原样印（作者 2026-12-16 批）：

  ```
  The mixfix syntax of "⊗" is already specified as infixl ‹⊗› 70, and the incompatible specification "infixr ‹⊗› 65" of theory "A" is ignored
  ```

声明时的那一种（在这条命令上；`⌂` 在生效的形状之后、指向定下它的声明；生效的形状来自被 displace 的原有的记号时 `⌂` 换成 `by` 加那个常量）：

```
The mixfix syntax of "⊕" is already specified as infixl ‹⊕› 65⌂, and the incompatible specification "infixr ‹⊕› 60" in the notation of "mult⇘add⇙" is ignored
```

```
The mixfix syntax of "+" is already specified as infixl ‹+› 65 by "plus", and the incompatible specification "infixr ‹+› 60" in the notation of "mult⇘add⇙" is ignored
```

```
The mixfix syntax of "⋅" is already specified as infixl ‹⋅› 70⌂, and the incompatible specification "infixr ‹⋅› 65" of the component "meet" is ignored
```

```
The mixfix syntax of "⋅" is already specified as infixl ‹⋅› 70⌂, and the incompatible specification "infixr ‹⋅› 65" of "join" is ignored
```

```
The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:
  "⋅"    infixl ‹⋅› 70⌂            ignored: infixr ‹⋅› 65 of the component "meet"
  "+"    infixl ‹+› 65 by "plus"   ignored: infixr ‹+› 60 of the component "add"
```

- theory 层的声明一律写 `in the notation of "c"`，`definition` 等命令上的 mixfix 也是（钩子分不出是哪条命令）；一条声明使符号 displace 时，每个不再照写的标注读的常量各印一条。
  `⌂` 在写过 `notation_precedence`（2.7）的符号上指那个 attribute。合并时的那一种说的是第一个文法里有这条 notation 的 import。
- 块里的 `notation` 绑一个常量时引号里是常量的名字（`in the notation of "join"`）。原有的记号的形状能写成 `infix`、`infixl`、`infixr` 的就写成那样（`infix ‹≤› 50`）。
- 不是中缀的标注照 2.7 的写法引：`binder ‹⨁› 10`、`‹𝟭›`、`‹_ upd _ to _› [1000, 0, 0] 900`、`‹if _ then _ else _› [0, 0, 10] 10 by "If"`。
- 几个 theory 带来的合并时的 warning 并在一张表里印。

attribute `notation_precedence` 拒绝时的报错（2.7；`⌂` 在 attribute 里写的标注上），符号没有逻辑常量的，与登记时会因已有的产生式被拒绝的（2.6）：

```
The notation "⊠"⌂ is not declared for any constant
```

```
The precedence of the notation "≡"⌂ cannot be set: the notation is reserved
```

（作者 2027-01-02 04:14:05 UTC「按你建议来」。）

### 12.6 块里的 `notation` 与别名

下面三组只在 concept 的块与 instance context 里报，别处照 stock。

块里写 `no_notation`（`⌂` 在这条命令上）：

```
no_notation cannot be used in concept "group"⌂
Please write no_notation outside the concept
```

```
no_notation cannot be used in the instance context "group.sub"⌂
Please write no_notation outside the instance context
```

块里写带 print mode 的 `notation`（`⌂` 在这条命令上；引号里是用户写的命令名与 print mode；只有一行，没有提示行）：

```
"notation (output)"⌂ is unsupported in concept
```

```
"notation (output)"⌂ is unsupported in instance contexts
```

块里的 `notation` 的项里有块的结构之外的变量（`⌂` 在这个项上；块的结构是 concept 的块里的 `\<S>`，instance context 里另有实例的 `for` 的变量）：

```
Unexpected free variable "x" in the notation of "f x"⌂
```

```
Unexpected free variables "x" and "y" in the notation of "f x y"⌂
```

块里的别名（报错，`⌂` 在别名的名字上；末行引别名的目标的全名）：

```
The alias "inv"⌂ is not allowed in concept, because the concept mechanism takes over the parsing of this short name
Please write "Hilbert_Choice.inv" instead
```

```
The alias "one"⌂ is not allowed in instance contexts, because the concept mechanism takes over the parsing of this short name
Please write "Groups.one_class.one" instead
```

```
The alias "f_rel"⌂ is not allowed in concept, because "group.f_rel" is already a constant
Please use a different name
```

（instance context 里 `in concept` 换成 `in instance contexts`。）

不起作用的别名（warning，印在 `alias` 上，`⌂` 在别名的名字上；在只有 mark、concept 的机制接管这个短名的上下文里，
写指向它此处本来就读成的那个常量的别名时）：

```
The alias "inv"⌂ has no effect, because the concept mechanism takes over the parsing of the short name "inv", and the short name is overloaded with multiple terms
Please write "Hilbert_Choice.inv" instead
```

### 12.7 符号列表

- 有 implicit structure、没有符号也没有 term abbreviation、但有名字、不带 `!`：
  `No concept symbols in this context. You may want to use "print_concept_notations!" to print the names of components, definitions and instances`
- 没有任何可列的（带 `!` 时符号、名字、term abbreviation 都没有；不带 `!` 时符号与 term abbreviation 都没有、名字也没有；或上下文没有任何 implicit structure）：`No concept notations in this context`
- `k⇩∅` 的几行（8.7）没有新的文字：标注、类型、`↝`、项，同别的行。term abbreviation 的几行（8.7）也没有新的文字。

### 12.8 类型的短名

没有 concept 自己的文案：类型名的报错都是 Isabelle 的（第 10 节）。

### 12.9 局部上下文

warning（各层上印这几句；证明里的 `include b`、`including b`、`interpret` 带进来的，只印只在 theory 里生效的那几种登记的句子，
不印两句 "…takes effect only in the theory and in proofs"，因为那两种在证明里是生效的）：

```
A concept_intro rule⌂ cannot be added to a local context; it takes effect only in the theory and in proofs
```

```
A concept_extraction rule⌂ cannot be added to a local context; it takes effect only in the theory
```

```
A concept_intro rule⌂ cannot be deleted in a local context; the deletion takes effect only in the theory
```

```
A concept_extraction rule⌂ cannot be deleted in a local context; the deletion takes effect only in the theory
```

```
An extract_concepts fact⌂ cannot be added to a local context; it takes effect only in the theory and in proofs
```

```
A concept_intro rule about an arbitrary structure⌂ cannot be added to a local context; it takes effect only in the theory
```

- `[concept_import_simp]` 用 `[concept_extraction]` 两句的句式，名字换成 concept_import_simp。
- 最后一句用在恰好是 `C ?S ⟹ D ?S` 的引理上还没有给作者过目（B 区文件"待定"）。
- `concept_import_too_general`（11.2）用 `[concept_extraction]` 两句的句式，主语换成 pattern：

```
A concept_import_too_general pattern⌂ cannot be added to a local context; it takes effect only in the theory
```

```
A concept_import_too_general pattern⌂ cannot be deleted in a local context; the deletion takes effect only in the theory
```

证明里用户直接写的：

```
Cannot declare a concept_extraction rule inside a proof context
```

```
Cannot delete a concept_extraction rule inside a proof context
```

```
Cannot delete a concept_intro rule inside a proof context
```

```
Cannot declare a concept_intro rule about an arbitrary structure inside a proof context
```

- `[concept_import_simp]` 照同一句式，名字换成 concept_import_simp。
- `concept_import_too_general` 照同一句式，主语换成 pattern：

```
Cannot declare a concept_import_too_general pattern inside a proof context
```

```
Cannot delete a concept_import_too_general pattern inside a proof context
```

  （这四句作者 2026-12-26 13:33:16 UTC 在 E 区的会话里批；`del` 一条没声明过的 pattern 的 warning 是 E 区自己的句子，
  见 `CONCEPT_E_DIRECTION_PLAN.md` 2.7 第 8 条。）

### 12.10 用户文档里的一段（讲 parent 的那一节）

> In a theory where `coercion_enabled` is on, as in every theory that imports `Complex_Main`, write the type of a bound variable at its binder when the variable stands for a structure: `∀H :: 'a group. …`, `∀H :: 'a group ∈ S. …`.
> Without the type, Isabelle gives `H` the type that its first use expects, also when `S` is a set of groups, and then converts `H` wherever the statement uses it.
> For example, `∀H∈S. units H = {} ⟶ H = K`, where `units` takes a monoid and `K` is a group, is accepted without a message as `∀H∈S. units (group.monoid H) = {} ⟶ group.monoid H = group.monoid K`.
> This compares only the monoid parts of `H` and `K`, which is less than what is written.
> With the type, `H` is read like a variable that `fixes` declares with this type. Its monoid part is taken only where a monoid is expected, here `∀H∈S. units (group.monoid H) = {} ⟶ H = K`, and a statement that cannot be read so is rejected with a type error.

`group`、`monoid`、`units`、`H`、`K`、`S` 换成用户文档的例子里的名字。
（Fable agent 2026-12-16 受作者委托定。原版的推断不再读 import 了 `Concept`、又开着 coercion 的 theory 之后，这一段由 concept D 重新核对，那时删去或另拟。）

## 13. 还没有实现的部分

- D 区的 notation 与 mark 由 theory `Concept` 加载；C 区的两个钩子（实例的名字在证明之前查、试线索的读法；C 区文件第 18 节）已由 D 区填上。
- A 区的命令已接入 header 的 notation 表，识别并检查第 2 类与第 4 类的假设，并用表读取 `where` 的右边（第 6 节）。
  header 里 field 的 mixfix 已登记 overloaded symbol（7.7）；假设把 concept fact 写在合取里面时的 warning 与报错也已实现（3.2、12.3）。
- 读搜索的 term pattern 的函数 `read_search_pattern`（5.11）已实现（`contrib/concept` 6d0f5ca；它用的 `Concept_View_Step.constant_info` 与 `result_class` 由 f1ec865 导出）。
  第 7 条那次单独的检查先量过：5 至 100 种对不上的候选类型，每次 91 至 156 µs，线性（`concept_D_open_items_2026-12-15/search_timing/alone/results_m4_fixed.txt`）。
- 设计已定、还没有做的：
  - 生效的 production 改存产生式本身与标注的写法（2.1、2.7），随 coercion 并进 concept 的 Isabelle 树时一起做；
  - placeholder 作 deferred node 的那个 node kind（5.7、5.9、2.2 的位置、第 53、130、131 条）：方案 `concept_D_node_kind_2026-12-31/PLAN.md`，分三步，第一步只改 stage −200。
    coercion 一侧认位置参数的那一条（9.2）已做，连同 65e5f86 已并入 concept 的 Isabelle 树（d27d76f）；
    插入 projection 的那一步对 deferred node 的规则（SPEC_v4 3.3.6）等 Pure 的 deferred node 接口，到时经 context 问它；
  - 类型要推断才知道的结构上，按写出来的 structure term 的形状查实例的表（3.5），等 placeholder 作 deferred node 的那个 node kind；
  - markup 在整次检查成功之后才报的那条通道（2.2）。
  - 2026-12-16 定待定各条与未签代价时定下的：
    - mark 的 structure term 在写出来的那一处与候选里是同一个类型（5.5）还差一件，等 node kind：实例的 entry 不带着这个 structure term（它带的是实例的参数）；
      没有参数的实例、参数定不出类型的实例的 entry 被选中时，它的类型不与写出来的那一处相连，与把这个常量手写出来相同，不报错。
      node 的接口把所选的项最外层 λ 上写的类型与那个参数的类型合一（9.2），那时相连。
    - placeholder 现在由 session `Concept` 在 stage −1 的一个 term check 定，每轮推断整批一次、stage 0 再推断一次；node kind 做出来时去掉，它的时间量到时记在这里。
      2026-12-22 在 ba78ac1 上量（量法与出处见第 14 节"读入与打印的时间"末一条；只记，不照指引判）：

      | 行 | 写法 | 基准 | parse+check：带 concept / 基准（µs） | 倍数 | check 倍数 |
      |---|---|---|---|---|---|
      | C1 | `sring` 的块里借用 `+ * ≤`，操作数 `'a`，每条 3.3 处 | 写成常量 | 1658.2 / 1763.2 | 0.94 | 0.89 |
      | C2 | 同上，操作数 `nat` | 同一段文本在 `Main` 里 | 918.8 / 748.6 | 1.23 | 1.42 |
      | C3 | C1 的文本，块外，在 `R` 的 mark 下 | 写成常量，前提去掉 mark | 1362.9 / 1398.4 | 0.97 | 1.15 |
      | C4 | `sring` 的块里一条 `+` 的链，1、5、20、50 处 | 写成常量 | 466.4 / 483.2、1048.5 / 1450.7、4502.4 / 5360.2、15818.9 / 12686.1 | 0.97、0.72、0.84、1.25 | 1.13、0.94、1.25、2.01 |
      | D | 结构的类型不知道、有这个符号的 3 个 concept：300 条语句；一条语句里 1、5、20 处 | 写成常量 | 1574.0 / 1382.5；969.6 / 791.5、2082.8 / 1771.8、9513.4 / 7295.7 | 1.14；1.23、1.18、1.30 | 1.62；1.58、1.67、1.86 |
      | D | 同上，10 个 concept | 同上 | 1946.5 / 1501.1；1102.1 / 817.5、2706.2 / 2052.9、9966.1 / 6670.5 | 1.30；1.35、1.32、1.49 | 1.89；1.77、2.03、2.20 |

      C4 的 check 每多一处：带 concept 101、190、341 µs，写成常量 120、141、134 µs，是这个检查每轮推断整批一次的缘故。
- 9.5 的判断函数 `Concept_Notation.unmarked_structures`（TAT 的 notice 用），已经实现（`contrib/concept` 553f04f，`Isabelle2026/concept` 0466914）。
  接口（作者 2026-12-23 批的分工里定，TAT 的 `CONCEPT_NODE_PLAN.md` D80）：
  输入是一条语句与它的字段被 parse 时所在的上下文（变量带着声明的类型固定在里面；parse 里的变量不带类型）；
  语句是 `TAT_Theorem.symbol_messages` 收的那种的一条（若干字段，各是路径加它的 parse，前提在前），一次调用一条；
  （改为"parse 时所在的上下文"、一次一条：Fable agent 2026-12-24 定，`concept_D_open_items_2026-12-15/fable/judging_function_design.md`；作者 2026-12-24 准许写入。）
  上下文带着 `Proof_Context.separate_statements` 时，交来的每个项是一条单独的语句：函数先对每个项各判一次，字段的路径照旧，结果照项的次序相接。
  有结果、而语句不止一条（check 附在末尾的位置类型不算语句）时，对整批再试读：各条没标的事实都标上，
  每条语句的第一项结果报出的各处（每个符号或名字在文本里第一个算数的出现处）写成 `k⇘C K⇙`；读通，这些项留下，读不通，这些项去掉。
  再对各条语句的第二项如此，直到没有。只有一条语句的一批不再读。
  单独判时"没有结构读这一处"的回答不再问：试读只问类型对不对得上（5.9），类型没定的出现处不算错；
  整批里一条语句受的限制只比单独时多，单独读不通的写法整批也读不通。
  Isabelle 的 check 交来的一批就是这样判的；TAT 的调用一次一条，不变。
  （已实现，`contrib/concept` 2a45480。Fable agent 2026-12-28 定，`concept_D_open_items_2026-12-15/fable/judgment_batch_cost.md`、`judgment_batch_no_false.md` 第 10 节。）
  从 parse 出发，读通的与被拒绝的语句一次调用都答；不抛异常，读时不报 report；交回一个列表，没找到或判不了时是空的。
  一项有：写出的结构项；它的 concept 带参数的类型（定不了时没有，TAT 印 `...`）；这个结构能不能作前提（项里没有 binder 绑定它的变量）；
  每个字段的符号与名字，各一次，次序同 9.5 第三条那一句（前提在前，外层先于内层；Isabelle 的 warning 不照它，照文本的次序，见下）；只列有符号或名字的字段。
  做法是 5.9 的试读：给没标的谓词加 structure mark，在一处写 `k⇘C K⇙`（问"读成 `K` 的"）或 `k⇘S⇙`（问"读成那个 implicit structure 的"），看能否读通；读入器不改（出处同上）。
  语句里没有 trigger 或没有 concept 的常量时一次都不读。
  逐处单独试读之前先比较两种读法：给没标的 concept 事实都标上的读法（原来就读）与照写出的读法（多读一遍）。
  两者都读通、带类型的项相同、标上的读法里没有没定的出现处时，标上什么也不改，不再逐处试读；所以标上之后仍照写出的样子读的那一处不经单独试读算数。
  打开 coercion 时，这去掉了只经 coercion 才读成 `K` 的那一处给的项，9.5 本来就不算它（全部候选处都只经 coercion 读成 `K` 的见 14 第 109 条）。
  （Fable agent 2026-12-24 定，`concept_D_open_items_2026-12-15/fable/unmarked_judgment_comparison.md`，评审 `judging/comparison_review_judge.md`；
  差异试验约 4000 条语句，与不比较时的差别只有打开 coercion 的 14 条，都是上面这一种，`comparison_runs/diff.txt`；
  实现 `contrib/concept` d27bc2b；作者 2026-12-25 准许写入。）
  时间（2026-12-24，cslh19，单线程，每轮 20 次、8 轮取最小，每次判断的 µs，`comparison_runs/timing.txt`；
  基准是同一条语句照写出的样子 check 一次；右列是选项开着时 check 的合计，判断与 warning 在内）：

  | 语句 | 判断 | 基准 check | check 合计 |
  |---|---|---|---|
  | 没有 concept 谓词（`nat` 的 `*`） | 1 | 89 | 93 |
  | 写了 mark | 5 | 173 | 191 |
  | 忘了 mark，操作数带类型（Isabelle 拒读） | 162 | 94 | 486 |
  | 忘了 mark，操作数不带类型 | 161 | 172 | 561 |
  | 忘了 mark，20 处 | 836 | 380 | 1675 |
  | 只有一处，`nat` 的 `*` | 132 | 91 | 305 |
  | 没有一处读成结构的：`nat` 的 `*` 5 处、20 处 | 692、1879 | 221、772 | 1138、3328 |
  | `G` 标了、另一个类型的 `H` 没标，`G` 的类型上 5 处、20 处 | 1001、2682 | 370、1123 | 1653、4571 |
  | 结构旁有 `nat` 的 `*`（报 warning） | 1132 | 127 | 1618 |
  | `R :: int smon` 没标，`nat` 与 `int` 各一处（报 warning） | 1133 | 191 | 1742 |
  | 标上会改读法、又有一处对不上（不报）：块里与块的类型相同的 `T` 没标 | 2338 | 253 | 3179 |
  | 同上：没标的 `T` 写在同类型已标的 `S` 之前；写在之后 | 2584；919 | 315；317 | 3562；1451 |

  没有一处读成结构的语句不论几处都读三遍：全部按 `K` 试读一遍，标上的与照写出的各一遍。
  最坏的是标上会改读法、又有一处对不上的语句：比较之外逐处试读照旧，比不比较多读一遍；它读得对、不报（14 第 103 条）。
  "结构旁有 `nat` 的 `*`"与"忘了 mark，20 处"两行判断都有一项，语句照写出的样子按类型被拒读（待测确认）。
- 9.5 的 Isabelle 的 warning，已实现（`contrib/concept` 45728e9、605cb59、7e7a932）：原先 D 区的 check 在开头调判断的核心 `unmarked_structures'`，改由下一条的 hook 调；
  核心另交回事实、事实的位置、下标与每个符号或名字在文本里第一个算数的出现处，`unmarked_structures` 的类型不变、不交位置；
  事实只有一个候选时只读一次（原先读三次，答案相同）；check 拿到的一批末尾附带的位置类型留着，测试保证再准备一次不改变它们。
  引的事实取自展开了 composite name 的那一批（stage −200 的第一个动作，7.3）：其后的展开（写出的结构里绑定了项的变量、是结构的命题）
  与抄 binder 上的类型都不挪动找到的事实，它的路径在那一批里成立。
  所以事实写在 composite name 的参数里时照常判、照常引；事实里用户写的 composite name 印成它展开的那串 projection（第 14 节第 63 条），
  与同一条 warning 里的结构、下标相同。
  warning 里的符号与名字照文本的次序列，按各自的 `⌂` 排，第二行同序；没有位置的文本照 `keys` 的次序。交给 TAT 的 `keys` 的次序不变。
  （以上两件：Fable agent 2026-12-25 受作者委托定，`concept_D_open_items_2026-12-15/fable/warning_two_points.md`；作者 2026-12-26 准许写入。）
  上一条的表右列是在 check 里量的；未做：第一个移植过来的库在交互模式下量判断的总时间（14 第 103 条）。
  header 的子句与 inductive 的各条 clause 在 check 里量过：2026-12-28，cslh19（12th Gen i9-12900K），单线程，CPU 时间，每轮 20 次、8 轮取最小；
  概念树 34a462e；探针 `concept_D_open_items_2026-12-15/clause_timing/Clause_Timing.thy`（50、100 条的在 `clause_timing100/`，同一个生成器），
  结果在 `clause_timing/results_four_versions.txt`、`clause_timing100/results_batch3.txt`。
  基准是这次 check 自己的时间（warning 的选项关着，不判）；"判断"是在同一批上另量的判断的核心。
  下表每格是 5 条 / 20 条，µs：整批一起判（`contrib/concept` 45f662f）的判断，现在的判断，check 自己：

  | 这一批的各条语句 | 整批一起判 | 现在 | check |
  |---|---|---|---|
  | inductive，谓词写了类型，`smon S ⟹ R S (x * y)`（忘了 mark，每条都报） | 5234 / 82599 | 2111 / 8379 | 788 / 3039 |
  | inductive，`smon S ⟦structure⟧ ⟹ …`（写了 mark） | 56 / 264 | 80 / 371 | 996 / 3811 |
  | inductive，没有 concept 谓词（`nat` 的 `*`） | 8 / 31 | 18 / 83 | 382 / 1541 |
  | inductive，`smon S ⟹ un S (n * n)`，`un :: 'a smon ⇒ nat ⇒ bool`（读得对，不报） | 2953 / 35029 | 1297 / 5151 | 751 / 2939 |
  | header，`∀T :: 'a smon. smon T ⟶ (x :: 'a) * y = y * x`（读得对，不报） | 7906 / 110328 | 2315 / 9286 | 1114 / 4287 |
  | header，`(x :: 'a) * y = y * x` | 14 / 55 | 36 / 163 | 758 / 2937 |
  | inductive，谓词没写类型，`smon S ⟹ R S (x * y)`（忘了 mark，每条都报） | 8498 / 291237 | 2833 / 19677 | 1203 / 8891 |
  | 同上，只有第一条忘了，其余 `smon S ⟦structure⟧ ⟹ R S x` | 1122 / 6349 | 1374 / 6729 | 811 / 3950 |
  | inductive，谓词没写类型，第一条 `up S (Suc 0)`，其余 `smon S ⟹ up S n ⟹ up S (n * n)`（读得对，不报） | 2282 / 35544 | 1536 / 6240 | 823 / 3590 |
  | inductive，谓词写了类型，带括号 `(structure "K" :: "'b sk")`，每条 clause 忘了 `smon S` 的 mark | 6816 / 108126 | 2949 / 11928 | 1081 / 4270 |

  整批一起判时，每个没标的事实的每次试读都读整批：n 条语句各有一个这样的事实，就是把 n 条读 n 遍。
  现在各条单独判都没有结果的一批每条各付一次；有结果的另加整批的一遍（一条语句有几项结果时几遍）。
  同样的各行 50 条 / 100 条，现在的代码，ms：判断，check 自己，整条命令（批构建里量，warning 的选项关着、不判；
  定义与证明各条规则在内，CPU 时间，量一次；`clause_command/results_batch3.txt`）：

  | 这一批的各条语句（次序同上表） | 判断 | check | 整条命令 |
  |---|---|---|---|
  | 谓词写了类型，忘了 mark | 22.9 / 48.7 | 8.0 / 17.0 | 244 / 959 |
  | 写了 mark | 1.1 / 2.7 | 11.1 / 26.6 | 234 / 1017 |
  | 没有 concept 谓词 | 0.1 / 0.2 | 4.0 / 8.4 | 111 / 505 |
  | `un`，读得对，不报 | 13.0 / 26.6 | 7.8 / 16.5 | 181 / 774 |
  | header，binder 下的谓词 | 24.5 / 48.8 | 11.6 / 24.9 | 57 / 349 |
  | header，没有谓词 | 0.1 / 0.3 | 8.0 / 17.1 | 40 / 98 |
  | 谓词没写类型，忘了 mark | 115 / 542 | 51 / 246 | 272 / 1192 |
  | 同上，只有第一条忘了 | 30.6 / 130 | 16.1 / 59.9 | 173 / 757 |
  | `up`，读得对，不报 | 16.2 / 34.7 | 10.2 / 22.4 | 164 / 673 |
  | 带括号，忘了 mark | 33.3 / 75.6 | 12.0 / 27.1 | 230 / 983 |

  判断约是 check 的两倍上下，随条数线性涨；谓词没写类型的两行涨得更快，是 Isabelle 自己的 check 涨得快（50 → 100 条 51 → 246 ms），判断跟着它。
  一条命令有多条语句的，量到 100 条（作者 2026-12-28 07:29:10 UTC「对 inductive command 我们必须能支持 100 条 rule 的性能」）；
  上表作者 2026-12-28 看过（07:36:04 UTC「可以接受」）。
- 9.5 的 warning 与报错后面的文字的接口，已实现（概念树 b131924，`contrib/concept` 92a53d7；Fable agent 2026-12-26，`concept_D_open_items_2026-12-15/fable/hint_on_error.md`）：
  Pure 的 `Syntax_Phases.check_terms_marks` 把各个 stage 的运行交给一个 `Hooks` 实例 `Term_Check_Stages`（`src/Pure/hooks.ML`，与同一文件的 `Head_Position`、`Decode_Free` 同法）。
  hook 拿到各个 stage 拿到的上下文（带着这一批的位置）与那一批（末尾附带位置类型），state 是"跑各个 stage"这个函数，hook 包一层交回；没有 hook 时与原来相同。
  它不认识 concept，也不认识报错与 warning。
  D 区登记一个 hook（`say_unmarked_structures`）：上下文不可见时原样跑；否则跑各个 stage，接住 `ERROR`，报错的选项开着时把判断每一项的文字接在消息后面（`cat_lines`）再报，
  判断没有项时原来的异常原样再抛；跑通之后、warning 的选项开着时报 warning。
  判断的调用与次序照旧（`unmarked_structures' ctxt [("", 那一批)]`，按事实的位置排）；D 区的 check 开头那一段去掉；`unmarked_structures` 与交给 TAT 的东西不变。
  只接 `ERROR`：各个 stage 的报错都是它（类型推断、coercion、D 区自己的），异常的种类不变，上层的 `handle ERROR` 与 `cat_error` 照常。
  判断自己的试读、`parse_term` 对每棵 parse tree 的检查都在不可见的上下文里：只多一次 hook 的调用与一次可见性的检查，判断不会从自己里面再起。
  包的 hook（`concept_package.ML` 的 `read_clause`，`Clause_Refused`）：D 区登记的函数（`clause_refused`）在上下文可见、报错的选项开着时，
  把交给检查的命题照 `Syntax.check_props` 约束成 `prop`，调 `unmarked_structures'`，把各项的文字接在消息后面；与 Pure 的 hook 共用出文字的那个函数（`unmarked_texts`）。
  时间：读通的语句、两个选项都在批构建的默认值时，带 hook 与不带 hook 的检查在测量噪声之内
  （cslh19 单线程，每次检查的 µs，带 hook 对不带：没有 concept 谓词的一条等式 55.9 对 56.0，五处 211.7 对 210.8，一个标了的结构一处 190.9 对 189.9；
  `concept_D_open_items_2026-12-15/hint_probe/`）。
  被拒绝的语句在报错的选项开着时判一次，批构建里也判（原先那里选项关着、不判），数字是上表"判断"一列；TAT 把这个选项关了，不判（9.5）。
- 只有一个候选（或几个带类型的项相同）、却丢掉、重复用或拆开写出的某一段时也作 placeholder（5.3 (d)），已经实现（`contrib/concept` 777a319）。
  下标的结构作为一个参数参与整批推断；实例的 entry 要用它的部分时，从推断过的结构里取。
- 没写全类型的固定变量在 mark 里按没有声明类型的变量读（5.5），已经实现（`contrib/concept` 8ad6b19）。
- 打印：下标里省 projection 的两种情形、`show_concepts`、binder 的 overloaded symbol 在报错里的样子、按 2.7 引标注、`print_concept_notations` 与它的两句（8.3、8.6、8.7、12.7），已经实现。
  "no concept with the type" 那一段的第二行（12.2）已经实现。
  叫用户照抄的候选行逐行读回去，读不回的改用读得回来的打印（12.1），已经实现（`contrib/concept` e7a5808）。
  符号列表的自动打印（8.7、9.1），已经实现（`contrib/concept` 5e3168c，概念树 b1904b7）；它的时间已量（待定第 10 条），
  列表只看 structure term 里出现的实例（07af910），不随 theory 里的实例数变慢。
  列表里 `k⇩∅` 的几行（8.7），已实现（`contrib/concept` 9244af4）：`key_lines` 在一个符号的几行之后接它类型自带的那几条，标注带 `⇩∅`；
  能不能写 `k⇩∅` 与打印用同一个判断。时间 2026-12-28 量过（cslh19，单线程，8 轮取最小，`concept_D_open_items_2026-12-15/list_timing/`）：
  块里另有两个 mark、共 25 个符号的列表 35 行 801 µs → 38 行 827 至 844 µs，同一个上下文里读一条短命题约 360 µs；
  没有带类型自带常量的符号的列表行数不变，时间在噪声之内（22 个符号 434 → 449 µs）。
- 5.10 里头是 trigger shape、`e` 上写了类型的读法（不带 mark 的一半，与定 `C` 的候选）：已实现（contrib/concept 3090c18）。
  时间 2026-12-28 量过（cslh19，单线程；检查与判断取 8 轮 20 次的最小 CPU 时间，整条命令改前改后交替各跑 3 次取最小；
  `concept_D_open_items_2026-12-15/typed_timing/`，改前是 1071c6c）：
  - 第 13 节表里 100 条的各行：检查与判断的时间改前改后相差不到 3%；整条命令在噪声之内
    （不用 concept 的 `inductive` 519 → 516 ms，谓词没写类型、每条都忘了 mark 1195 → 1191 ms）。
  - 前提是带类型的短名的 100 条 `inductive`，括号里是同一个前提写成 `C (…)` 的：
    一个结构时检查 32.1 ms（32.9 ms），整条命令 509 ms（518 ms）；两个标了的结构时检查 49.1 ms（40.4 ms），整条命令 1163 ms（1153 ms）。
    50 条到 100 条的增长与写成 `C (…)` 的相近（两个结构时检查 2.4 倍，写成 `C (…)` 的 2.3 倍）。
- 多个 clause 的命令里 clause 自己的 mark 只管那条 clause、`if` 前提后面的 `(structure)`、clause 自己的 `for` 上的类型（4.2、4.8、9.1），
  已经实现（`contrib/concept` de8913e，概念树 e1f6faa、119e0b0）；A 区检查 header 的子句也改用同一个标志。
  `use_concept` 语句里的 mark 管到它后面直到证明块结束的证明文本（3.6），已经实现（`contrib/concept` 58e04cf）。
- 类型的短名（第 10 节），已经实现：
  - type world 的 notation table 已拆掉（回滚计划第 2 步，contrib/concept eb5d867、概念树 c3f8f59）；
  - type_parameter_shadowing 经 localized_record 作 concept 的 base 进来（第 3 步，概念树 c33cafb、contrib/concept dd52d77）；
  - 重开的块、子块与实例上下文里的短名：default_fact_qualifiers 的类型名查找（Isabelle2026/default_fact_qualifiers ecdee17，随 /3 发布），
    经 search_visibility 合并进来（第 4 步，概念树 d1dda4b、contrib/concept 1ce7914）。
- 被 displace 的 indexed 常量作用到 Isabelle 的默认结构上作候选、`k⇘X⇙` 按类型读多的那一支、它们的打印行（2.11）：已经实现。
- 局部上下文的 warning（第 11 节）：已经实现。
- nested concept instance 不带来它的 concept 的符号（3.2、3.6）：已经实现（contrib/concept 98e8d34），每个 concept 只剩一张缓存的表。
- 写出的结构与项的其余部分一样印（8.4）：已经实现（contrib/concept 8681a8b）。
  类型不由变量的类型定下的结构上按读入单独推断出的类型取候选（8.4）：已经实现（contrib/concept 524d369）。
- 5.10 扩到每个要 `bool` 的位置（读入与打印），含 (a)(b)(c)：已经实现（contrib/concept 5f1636a）。
  已知未修：打印时被 η 化简的 λ 头，`Envir.eta_contract` 连里面的 η-redex 一起化简，Isabelle 的打印只化简最外一串（只在 `show_abbrevs = false` 或 abbreviation mode 下看得到）。
- 合一都不中时问 `fits`（5.7、9.2）：还没有实现；等 D 区的 node kind（它的方案的第三步）。coercion 一侧的入口已做（65e5f86）。
  每个候选都问，拿它要交给 `Decide` 的同一个项（`concept_notation.ML` 的 `examine` 里 `if null rest then Waiting` 那一支）。
  测试：`fable/pending16_fits_all_candidates.md` 的例 1 至 4 与只标一个的对照，`fable/pending16_second_look.md` 第 1.4 节的 S1 至 S3。
  时间的上界：coercion 一侧 2027-01-01 在 cslh19 上量过真的试探（`coercion_feature_team_2026-11-30/stage3/fits_impl/PROFILE_REPORT.md`），
  每次 2.0–2.3 µs（尝试）、4.3–4.8 µs（求解器 `auto`）、6.5–8.4 µs（`fast`）；在 λ 的类型上相抵的更短。D 区的 kind 做出来后再量。
  实现时核对 5.8 后果里的两个例子：`submonoid \<S> (subgroup H)` 问 `fits` 读通；`monoid (subgroup H)` 不问 `fits`，在 node kind 那一步就读通，
  经 coercion 读出的项与 7.2 插 projection 得到的相同。
- 同一级的 mark 不分先后、同类型时报歧义（4.7，第 56 条），4.7 里跨级的那个例外（第 125 至 127 条，instance context 的块的两条来源各带一级），与 5.7 定下原则的规则 A：还没有实现。
  instance context 的测试：`Instance_Test` 84–121 与 `Table_Test` 588–600 不变；新加的见 `fable/instance_context_levels.md` 第 4 节。
  4.7 的例外（二）（第 128 条）同样还没有实现，与这几条一起做：两条来源的 structure term 一个含另一个时，`earlier_sources` 不去掉远的、`precedes` 不排先后，
  注解给的来源要分得出来；测试：`Instance_Test` 1789–1866 有四行改成报错、236–245 与 84–121 不变，新加的见 `fable/mark_containing_structure.md` 第 5 节。
  例外的代码只看近的那个意思是不是结构本身的（entry 记下"说的是结构本身"，经 major parent 与 view 的边保持）：`earlier_sources`、`precedes` 与它们的调用处；
  测试照 `fable/view_meanings_two_levels.md` 第 4 节（两级都是 view 的意思时报错、把环标在模旁边时读通、名字 `R`、另一个标量类型、块里有无 `structure "R"` 结果相同、打印）。
  要改：每条来源带上级；`earlier_sources`、`precedes`、`in_level_order`、`batch_sources_at`（concept_notation.ML）；Pure 补丁 `proof_context.ML` 的 `Marks` 的 `outer`
  按外层语句分组、`merge_marks`/`merge_bracket` 与 `proof.ML` 的调用处；E 区 `concept_import.ML` 读这个地方的代码（告 E 区）；
  测试：Marks_Test 117–135、Instance_Test 1409–1433 与第 115 条那一节、`vi7`、括号与 clause 的例子、Marks_Test 1509。
  用户指南第 246 行"With the same element type the first mark takes every symbol"要改。
- 几个候选在 stage −200 已知的类型上定得下时当场代入（5.3 (d)、8.4、第 134 条）：还没有实现，placeholder 作 node kind 落地之后由 overloaded syntax 那边做
  （`overloaded_syntax_feature_2027-01-01/DESIGN.md` 第 6 节）。那个判断要能在引擎的运行之外、对一个 placeholder 在给定的类型上问一次。在那之前下标里的 `n + 1` 一律印成 `n +⇩∅ 1`。
- 嵌套的 context 里用到它的变量的常量的短名（2.4、5.2、第 133 条）：还没有实现，随 A 区对嵌套的 context 的支持一起做。
  改一处：`candidates`（concept_notation.ML，约 15 行），Isabelle 读成的那个常量是 abbreviation 时，去掉项等于它 η 化简之后的右边的头与前几个参数的候选（不比类型）。
  在 A 区的原型上加了这一处跑过（2027-01-02，`concept_D_open_items_2026-12-15/nested_probe/`），读法与印法都如 2.4。测试见 `fable/nested_context_names.md` 第 6 节里关于名字的几条。
  实现时要量时间：每个裸写的名字多的那一次查找，与 50、100 条规则的 `inductive`。
- 结构标了、mark 点的 concept 没有这个符号或名字时的判断与文字（9.5、12.2、第 129 条）：还没有实现。代码处与测试见 `fable/mark_refinement_name.md` 第 4 节
  （`judging`、`worth_judging`、`unmarked_warning_text` 与调用处；文字以 12.2 为准）。先跑一遍 `poly_ring` 按 commutative_ring 标了之后 `divides p q` 读得通；
  量被拒绝的 `inductive`（50 与 100 条）；正在读的 header 里的结构适不适用"in this block"那一句，实现时看，不适用就请作者定文字。
- 11.4 的例外（遍历里 `extract_concepts` 与 `concept_intro` 在一层上也交出定理）：信号已经实现（B3：template_rules 51e21e9、contrib/concept 14eadbe；
  `Template_Rules.running` 是 bool `Config.T`，字符串 "template_rules_running"，没有 attribute，默认 false）；判据还没有实现，由 B2 随它的合并遍历一起改。
- nested concept instance 的短名在常量定义之后就写进表（3.7）：已经实现（contrib/concept 2764287）。
- 列表末尾的 term abbreviation（8.7）：已经实现（contrib/concept 1453e78；A 区的导出 `Concept_Package.block_abbrevs` 是 ba575b0）。
- 定理里结构的项或类型带着运算的类型里没有的 schematic 类型变量时（`efstx ?G ?z`，`?z :: ?'b`；`tw1.two ?T`；record 的结构的 more 类型，`mmul ?H ?x ?y`），
  先前任何带下标的写法都读不回来、印成长名：已修好（contrib/concept dd5612c）。
- 语句的 structure 子句的 `(is ?X)`（4.2）：已在 concept 的 Isabelle 树里（098c10b）。
  写出的结构里绑定了项的变量按那个项读（5.1），以及打印处类型错误的运算符缺了副本时照写法补齐（5.8）：已经实现（contrib/concept ce27b71）。
- 命令的括号里的 mark 逐个读，每个 mark 的类型看得见括号里写在前面的 mark；语句的 mark 记下它写在命题后面、
  HOL 的 `rewrite` 方法的补丁（9.1）：已在 concept 的 Isabelle 树里（6d05d19）。trigger payload 的 binder 名（2.2）已实现（contrib/concept 271d082）。
- 2026-12-16 代码评审之后定下的几件已实现（contrib/concept 467f36d）：第 6 节与 12.2 的 header 那一句（头是 trigger shape 的第 4 类假设，
  点名写在后面的、头是 trigger shape 的第 4 类假设，经缩写写的、`C` 上写了类型的照展开之后的 `C K`）；
  判第 4 类时只把读不出的部分当作未知；5.10 里 `e` 上写了类型时的两种头（注释与测试）。
- 块里的 `record`（2.4）：Pure 的两个钩子（9.1）已在 concept 的 Isabelle 树里（0d4a2b7），D 区与 A 区的应答已实现（contrib/concept 26f6863、191e2c4）；
  `localized_record` 那一侧也已做完：concept 的 Isabelle 树合进了 Isabelle2026/localized_record（12afdd1），块里的 record 由 `contrib/localized_record/tests/Concept/Concept_Test.thy` 测。
- 块的层上删除规则时的收回（11.4，B 区文件 32.7）：已实现（contrib/concept c619521，B1）。
- 2026-12-16 定下的三件已实现：mark 的 structure term 在写出来的那一处与候选里是同一个类型、同一个 structure term 上的几个 mark 共用推断参数（5.5；
  候选定下之前那段带约束的文本是 placeholder 的参数，stage −1 的检查与 Isabelle 的 coercion 都带着它；contrib/concept a1a932b）；
  original constant 留成常量、由 D 区登记的打印的翻译印（8.4、8.5；contrib/concept a1a932b）；
  语句的 `(is …)` pattern 看得见这条语句的 mark（4.8；concept 的 Isabelle 树 76de651）。
- 读 header 时认出的类别与 X 建好的表认的比较、不同时拒绝（第 6 节、12.3）：A 区的钩子 `Header_Checked`（contrib/concept 4ee463b），
  D 区的比较与报错（contrib/concept 4a2c910）。
- 每个 theory 开头的那一步（2.7）：文法里 overloaded symbol 已登记的 stock 产生式都 displace，不再因各 parent 的 overloaded symbol registry 相同而提前返回；
  新进来的 original constant 登记打印的翻译（8.4）；12.5 不带 `\<index>` 的那种 warning；打印在项里没有要折的、要藏的、placeholder 时提前返回
  （第 14 节"读入与打印的时间"）：已实现（contrib/concept 0749574）。
- 三支或更多 theory 的歧义首行从候选行的 entry 取（12.2）；藏 projection 的那一步遇到 trigger shape 直接答"定不出 concept"（8.5）：已实现（contrib/concept 66a56ee）。
- obsolete usage 的 warning 与报错（2.11、12.4）：只对带位置的标注报，已实现（contrib/concept 58fc250）；各命令印几次已量（第 14 节第 82 条）。
- 不接受 mark 的地方 concept 的类型上的 `(structure)` 由 D 区对 `Syntax.New_Mixfix` 的应答报错（4.6、12.4）；
  属性的名字不作命令名，属性单独读的项里的 mark 只管这个项（4.6）：已实现（contrib/concept 2f3fe7c）。
- dot syntax 不启用（9.4）。

## 14. 已接受的代价

写法与表：
1. 用自己的符号（`⊗`）的 concept，在没有 implicit structure 提供的地方那个符号没有意思（3.1）。
2. 第 4 类的 entry 带来的：块里可以同时有元素上的 `*` 与集合上的 `*`，元素的类型没被别处定下的 `x * y` 要标类型（3.3）。
3. 一个类型的名字空间里也包括包生成的常量；上游后来给拥有类型的 concept 加了名字、而下游共用类型的 concept 已有同名的定义时，下游报错（3.7）。
4. 被 displace 的 indexed 常量：按类型读的 placeholder 在结构那一位不带 sort `concept`，`𝟭⇘quotient N⇙` 可能"类型未定"；
   theory 合并时库的文本（indexed 的，与 theory 开头 displace 的不带 index 的，2.7）按 concept 的生效的 production 的优先级读，只有 warning 提示（2.11）。
5. 标注在报错与 warning 里印成等价的写法，不是用户敲的原样；被 displace 的符号保留库的排版（2.1、2.7）。

mark 与读入：
6. 同一段文本在 mark 里与在别处读法不同时不报告（4.7）。
7. 被 binder 限住的 mark 的范围在 stage −200 按每个还没定的候选定（4.3）。
8. 文本有几棵 parse tree 时，语句头上的 mark 与写在别的命题里的 mark 对每棵树不可见，换进去的绑定的右边里的文本也一样，语句可能读不出（4.7）。
9. 借用 stock 的符号的 concept 的块里，以及它的 mark、括号管着的地方，元素的类型没被别处定下的语句要标类型（5.8；含语句的 `(is …)` pattern，4.8）。
   与 concept 无关的共用符号在任何地方都一样（2.6；如 HOL-Library 里 `IArray` 与 `Stream` 的 `!!`）。
   名字也一样：Isabelle 在此处也把它读成一个常量时（theory 层的 `record tq = x :: bool`，块里的 `record p = x :: nat …` 也有字段 `x`，块里写 `x r`），
   类型没定下就报 12.2 类型未定的那一段，要标类型或写长名；record 语法里的字段名不在此列（2.4）。块里的 `notation` 见第 81 条。
10. 按类型读的三处后果（5.4 末）。
11. 没有声明类型、也没有 mark 的结构变量上的 `k⇘G⇙` 每处照 5.4 对类型还不知道的结构的规则读（有几个候选时是一个 node，5.8）；那里操作数的类型与 placeholder 的类型相合、却没有候选对得上时，
    报"没有候选对得上"那一段或它的变体，不是 Isabelle 的合一错误；文本已定下 `G` 的类型、而没有候选的结构的类型与它相合时，那个变体仍请用户标 `G` 的类型（5.8）。
12. 一个 placeholder 可以在对上出现处的类型之前就定下，之后不合时报 Isabelle 的合一错误（5.7）；anti-unifier 的每个新类型变量约 0.1 微秒或更少。
13. 一起看几个 placeholder 时从不同时试两个候选（5.7）。
14. header 假设的前提不给 notation，合取里面的 concept fact 什么都不带（第 6 节）。

projection 的插入：
15. binder 上写的类型抄进类型槽之后，`∀H :: 'a grp. H = M` 一类在开着 coercion 时从读得出变成类型错误（7.2）。
16. 一个 projection 丢掉一个类型参数时 `definition` 里多一条 "additional type variable" 的 warning（7.2）。
17. 一条规则的结论里有一个 projection 下面的变量、而目标在那里是实例的 source 时，规则用不上，打印藏着 projection，看不出为什么；
    办法是打开 `show_concepts`，或靠 TAT 的 notice（8.5、8.6）。
18. 自动插入 projection 的那一步的时间（真的 concept 类型，按 7.2 的实现；本机，开与关逐轮交替、取 8 轮最小值）：
    projection 都写出来的群的项（这一步完整跑一遍）检查 +5.4% 到 +7.0%（基准约 310 微秒）；
    同样的项不写 projection、由这一步插入，比写出 projection、不开这一步的检查快 7% 到 9%；打印时藏 projection −1% 到 +2%。
    没有 concept 的普通文本只有提前返回的判断，每条约 6 微秒（检查 +2.0%）。
    读复合参数的那一条：用得到它的单条语句比手写 projection 多 5% 到 23%；嵌套时按层数的平方涨（1 层 +46%，20 层 +294%）；
    推断失败的参数使一行语句的读入多 40% 到 83%（约 0.2 到 0.3 毫秒）（7.2）。
19. feature coercion 修好 Isabelle 的 coercion 之前，开着 coercion 时（import Complex_Main 的 theory 都开着）7.2 说的三类文本读错，其中前两类悄悄读弱（7.2）。

类型的短名：第 20 至 26 条随第 10 节的类型表撤销（2026-12-23）。

局部上下文：
27. `locale … opening b` 印两次、`class … opening b` 印四次同一句 warning；不直接在 theory 上的 `interpretation` 带来的 concept 的声明不登记、不提示（11.5）。

header：
28. header 里 `k⇘r⇙` 的 `r` 类型还不知道、或是 refinement X 的类型时，按类型找不到 X 的条目，与在 X 的块里读法不同（第 6 节；原未签代价 27）。

类型的短名（续）：第 29 至 33 条随第 10 节的类型表撤销（2026-12-23）。

mark 与读入（续）：
34. `concept_instance` 的 `where` 的值里写的 mark 只管这个值，不给声明的别的部分用；以为它管到别处时，那里与没有这个 mark 时一样读：
    concept 自己的符号报错，借用的 stock 符号读成 Isabelle 的，名字照 2.4 读（4.6）。
35. 写在读成 `C e` 的命题后面的 mark，只在至少一个候选读成 concept fact、读成 concept fact 的都给出同一个 `C` 时成立（5.10）；
    头是写明的 `concept_instance` 定义出的常量或 view 的 projection 时 `C` 由头定，总成立：
    - concept 不同的两条 implicit structure 各提供一个同名的实例时，或提供这个名字的 mark 写在后面时，报 "must be a concept fact"，不说为什么；
      头写了结构、结构的类型还不知道、几个 owner concept 给出的 `C` 不同时也是；
    - 头写了结构时，读成 concept fact 的候选与别的类型是 `bool` 的候选都对得上就是歧义（不写 mark 时也是）；
    - `e` 是变量、头是别的常量或没有带齐参数、不在要 `bool` 的位置上（5.10）或是注解时，照旧要写 `C K`；
    - `e` 上写的类型（整个 `e` 外面的、头上的）不妨碍这一步，带不带 mark、头是写明的常量还是 trigger shape 都一样
      （`(group.sub G K :: 'a group)` 与 `(sub⇘G⇙ K :: 'a group)`）；头是 trigger shape 时它只约束候选自己的类型，对不上的候选出局，
      定 `C` 的只是对得上的候选（5.10）；写的类型的名字不选 concept；余下的代价见第 116 条；
    - 要按实例的 concept 以外的 concept 读时不报错，要写 `C e ⟦structure⟧`；
    - 不是 concept fact 的候选在 mark 下选不到。
36. clause 的封闭与 `obtains`、`consider` 的分支的量词不定先后（4.3、4.4、4.5、4.8）：说到 clause 或分支自己的变量的 mark 不因此排在前面。
    - 写在它前面的同类型的 mark（括号里的；语句头上的；同一条 clause 里写在前面的；`consider` 之前证明块里的）
      提供的符号或名字读成前一个的，不出声；要自己的结构的写下标或注解，clause 里还可以把 binder 写出来。
    - 量词写出来与不写读法可以不同：4.3 的两个例子里 `*` 是 `G` 的，把 `⋀H.` 写出来之后是 `H` 的。
37. 括号里的 mark 的 structure term 只按括号里写的先后读（4.4、5.5）：
    - 用到括号里写在它后面的 mark 才提供的符号或名字、此外没有候选时报错（12.2），后面那个 mark 的变量是固定的也一样；要写下标，或把那个 mark 写到前面；
    - structure term 里写的都是固定的变量、而其中的符号或名字由括号里写在前面的、说到 clause 的变量的 mark 读出时，这个 mark 只管各条 clause，
      不进命令开的证明，不出声；要它管整条命令，就给那个符号或名字写一个固定的结构的下标；
    - structure term 里，只有写在某条 clause 里、管得到那条 clause 的 mark 才提供的符号或名字也报错（12.2）：
      那个 mark 只说到那条 clause 自己的变量也一样，括号里的 mark 的变量是固定的也一样；所以在一条 clause 里加一个 mark 可以让括号被拒绝；
    - structure term 说到 clause 的变量的括号 mark，与读法可能用到这样的 mark 的（它写在后面，自己又有符号或名字要读），每条 clause 读一次；别的只读一次。
- 第 34 至 37 条：Fable agent 2026-12-15 受作者委托定这几件事时接受，不再由作者签收
  （作者 2026-12-15 03:43 UTC：「既然是交给 Fable agents 了，就不用我定了，我是把决策交出去了」）。

header（续）：
38. 12.2 的 header 那一句的下标所写的那条假设，头是 trigger shape 时，它的 concept 是在报错的那条假设的位置上、用那里的表读它的头定的，不等轮到它（第 6 节）：
    - 它的头的候选给出不止一个 concept、或它的头在那里读不出（头是只由这两条之间的第 4 类假设带来的符号）时不算：
      下标里写的可以是更后面的一条假设的 `C K`，而 header 别处把这个符号读成它的；没有别的时报"没有写结构、没有任何候选"那一段；
    - 轮到它时类型挑了不是 concept fact 的候选、或它的头读出另一个 concept 的，下标里仍写着它。

类型的短名（续）：第 39 条随第 10 节的类型表撤销（2026-12-23）。
块里的 `record`：
40. record 语法里，同一个项里写的 mark 不提供字段名，要写长名（2.4）。
41. 几个候选都是字段时不出声地取排在前面的那个（2.4）；stock 的 record 语法同样不出声地取最新声明的。
42. 字段名进 concept 在它的类型上的名字（3.7）：与 component 同名、与这个 concept 在 theory 里已声明的名字同名、同一个块里两个 record 有同名字段，照现有的文案拒绝。
- 第 38、39 条与第 35 条里 `e` 上写了类型的那一项：Fable agent 2026-12-16 受作者委托定这几件事时接受，不再由作者签收（出处同上）。
- 第 35 条里 mark 后面的 `e` 上写了类型的那一半：Fable agent 2026-12-28 改（`concept_D_open_items_2026-12-15/fable/wrapped_followups.md`），
  取代 2026-12-16 接受的"带 mark 报 must be a concept fact"；作者 2026-12-28 08:57:35 UTC「准许，写进设计 D 并提交推送」。
- 第 35 条里头是 trigger shape、`e` 上写了类型的那一项 2026-12-28 重写：作者裁定"不带 mark 是 Isabelle 的类型错误"是 bug
  （09:29:01 UTC「那这不就是个 bug 吗？！」「准许，交给 Fable 设计做法」）；做法见 `concept_D_open_items_2026-12-15/fable/typed_short_name.md`，
  取代 2026-12-16 与 2026-12-28 早先的两处接受。作者 2026-12-28 10:33:38 UTC「准许」准许写入。
- 第 40–42 条：Fable agent 2026-12-16 定块里的 `record` 时接受，不再由作者签收（`concept_D_open_items_2026-12-15/fable/block_record.md`）。

写法与表（续）：
43. 名字带下标的产生式（bundle `concept_name_subscript_syntax`，默认打开）与 AFP 里七个库的记号重叠（2.5）：
    同时导入时这些库的 `x⇘i⇙` 有两棵 parse tree，concept 的那棵因 `x` 不是表里的名字而报错，读法不变；
    Isabelle 印歧义的 warning，一个项里 n 处这种写法有 2^n 棵 parse tree。
    退路 `unbundle no concept_name_subscript_syntax` 过不了 theory 合并（合并取并集，与 stock 的 `no_notation` 一样）；关掉之后名字的 explicit form 写不出，也不印。
    库把 `k⇘`、`k⇩` 或 `k⇩∅` 粘成一个定界符时（HOL-MicroJava、Jinja 的 `⊑⇘`、`⊑⇩`），用户在那里写的 `k⇘K⇙`、`k⇩∅` 被切成库的定界符：
    照库的记号读（多半是类型错误）或报 parse 的错误；打印避开（8.4）。
    import 了 HOL_in_HOL_Deep 或 Q0 之后 `⇙.` 是一个 token，`∀x∈carrier⇘K⇙. P x` 是语法错误，在点前加空格（2.3、2.5、2.7）。
44. 一个符号被 displace 之后，认原常量的名字的库的翻译有一部分失效（2.6）：
    - 读入：看用户写的文本里有没有这个常量的翻译（HOL Hoare 的 `VAR {z = t}` 里的 `=`；Simpl 的 `#`、`{}`、`!`；
      Compressed_Oracles 的 `[n⇩m]` 里的 `0`、`1`、前缀的 `-`；左边写着这个记号的 `translations` 规则）认不出它。
    - 打印：Isabelle 的 print rule 与别的打印的翻译照旧认得这个常量（8.4），只有下面几种除外，印出的文本读回去仍是同一个项：
      - 这个常量在一处印成 trigger shape 或它的名字时：第 3 步的 `k⇩∅`；第 4 步与带 placeholder 的报错里按名字印的；没有类型的文本；类型里有 concept 的类型的出现处。
        例：HOL 的 `∀x≤n. P x` 印成 `∀x. x ≤⇩∅ n ⟶ P x` 或 `∀x. less_eq x n ⟶ P x`；
        `≤` 被 displace、`'a grp` 是 class `ord` 的实例时，`∀H≤G. P H`（`G :: 'a grp`）印成 `∀H. H ≤ G ⟶ P H`；
        `#` 上另有一个与 `Cons` 同类型的常量时，`[a, b]` 印成 `Cons a (Cons b [])`。
      - 符号 displace 之后才写、左右两边用这个符号写模式的 `translations` 规则（`"my x y" ⇌ "x ⊗ y"`）匹配不到 original constant；出路是在规则里写 `CONST f x y`。
      - print rule 自己写出的常量（`¬ surj f` 一类）经它的符号印时，不验读不读得回来。
      （2027-01-02 随 overloaded syntax 第一步改写，它的设计 2.8；先前 print rule 在符号写下之后才看，认不出。）
    只在这个符号真被 displace、且同一个 theory 用到那个工具时发生。
45. 只有这个符号的产生式被 displace；别的输入写法不随之 displace（2.6）：`≥`、`>`（HOL 里是各自的 input abbreviation）、
    ASCII 的 `<=`、`>=`，以及 `∀x≤y. P`、`∃x<y. P` 一类（它们的翻译规则写着 Isabelle 的常量）。
    它们读成 Isabelle 的：操作数的类型不在 class `ord` 里时（块里的 `'a`）是类型错误，在 class `ord` 里时（`nat`、`real` 上的结构）悄悄读成 Isabelle 的序。
    concept 的作者要 `≥`、`>`、`<=`，就照 HOL 的做法在块里各声明一次 input abbreviation；`∀x≤y. P` 一类写成 `∀x. x ≤ y ⟶ P`。
46. 没有 implicit structure 提供的名字照 Isabelle 的读法（2.4）：读出的项与 Isabelle 的相同，PIDE 里有两处不同
    （trigger payload 带着的自由变量没有自己的位置）。
    - 被 `fun`、`inductive` 等命令或 header 封闭的这种变量，与 `definition`、`abbreviation` 左边的这种参数，只按自由变量着色，没有 Isabelle 给它们的那种标示。
    - `definition "k x = …"`、`abbreviation` 不先声明 `k` 而 `k` 是这样的名字时，新常量没有定义处的位置；写 `definition k :: … where` 就有。
47. 同时导入 HOL-Algebra 与 concept 的库的 theory（2.11）：
    - 已有的库的词形记号（HOL-Algebra 的 `inv`、`divides`、`polynomial` 等二十来个）不 displace、仍是关键字：concept 的同名的名字读不到，也不印成裸名字；
      块里写 `inv x` 是 Isabelle 的 "Illegal reference to implicit structure"。
      退路是 `unbundle no m_inv_syntax`（别的词用 `no_notation`），它过不了 theory 合并；或写长名。
    - HOL-Algebra 的 `record 'a monoid` 与 concept 的类型名 `monoid` 都可见时 Isabelle 不出声地取其一。
      取到 HOL-Algebra 的那个时，本想写的 mark 成了 Isabelle 的结构，信号只有 obsolete usage 的 warning（它用长名印出这个类型）；写 `'a Concept_Alg.monoid`。
    - 一条语句里既有 Isabelle 的默认结构又有 concept 的 mark 时，不撞的 indexed notation 与词形记号读默认结构、撞了的读 mark，不出声；
      要看归谁，用 `print_concept_notations` 或写下标。
48. 声明处的检查的时间（3.7）。块里每写下一条绑定查一次；带 mixfix 的 definition 查两次（名字一次，符号一次）。
    - 每次把 theory 里每个 concept 自己声明的 entry 走一遍：随 concept 与它们自己声明的 entry 的总数线性地涨。
    - 每有一个自己声明过这个符号或名字的 refinement，另在一个用过就丢的 theory 值上算一次它拿到的 entry；
      它的来源的表在那个值上各重算一次（一条声明之后的第一次读入也要重算它用到的表）。
    - instance context 里的绑定做一次按类型读（5.4）：走实例的结构的类型上的每个 concept。
    - 量过的（2026-12-12，原型，本机负载约 4；在一个 concept 的块里经 `declare_notation` 声明一个符号，它下面的 refinement 都只有这一个 parent）：
      一条声明约 25–36 微秒；其中 R 个 refinement 各自声明过同一个符号时，比它们声明的是别的符号时多 0.3–6 微秒，R 到 50 都在噪声之内。
      这些数是 contrib/concept 38dd0f2 之前量的；更大的规模没有量过。
49. 随原第 5 类（nested concept instance 带来的符号）撤销（2026-12-29，3.6）。
50. refinement 自己声明的 entry 与它拿到的另一个项落在同一个符号、同一个类型上（名字：同一个名字上；第 1 节）时，它的表里只留它自己的，与拥有类型的 concept 的覆盖是同一条建表的规则（3.7）。
    同一条 theory 线上的声明由声明处的检查拒绝，所以这只出在一处：两条声明在互不导入的两支 theory 里，合并之后才相遇。
    - 它与它的后代的块里、点名它们的 mark 下读它自己的，不报。
      theory 合并时，只有拿到的那一条的那一支里在这些地方读成那一条的写法，合并之后再写就悄悄读成它自己的；已经读过的语句不变。
      例：一支里 `(in group) definition center`，另一支里 `(in comm_group) definition center`：合并之后 comm_group 的块里 `center` 是 comm_group 的，
      group 的写 `center⇘group \<S>⇙`。
    - 按类型读（`center⇘G⇙`）：拿到的那一条还在这个类型上另一个 concept 的表里时（owner concept 的，或另一个 refinement 的），两条都是候选，报歧义（5.4）；
      它只经这个 refinement 自己的 header 的假设来时，按类型读不报歧义：
      owner concept 没有这个符号或名字（不论类型）时悄悄读成它自己的，有时照 5.4 只读 owner concept 的。
    说别的结构的假设只补表里还没有的，它已经声明的 entry 算已有的（3.3 第 3 条）：假设的 concept 后来才声明同一个符号、同一个类型，不拒绝也不报，裸写读它自己的。
    符号落在比它自己的类型更一般的类型上时不算同一个符号、同一个类型：别的 concept 后来的这条声明照 3.7 第 1 条被拒绝（变相的覆盖，两种先后都拒绝）。

mark 与读入（续）：
51. 在 parse translation 里对项的一个片段单独做一次检查的工具（AFP 的 Simpl 造 guard、Clean 的 cartouche）：
    那一次检查看不见正在读的这条语句里写在片段之外的 mark（语句头上的、别的命题里的、同一个命题里片段之外的）；
    上下文带着的（证明块的、外层语句的、块的结构）照常看得见（4.2）。
    - 片段里只由这些 mark 提供的 concept 自己的符号，在那一次报 12.2 的"没有写结构、没有任何候选"那一句；借用的 stock 符号读成 Isabelle 的，名字照 2.4 读，不出声。
    - Clean 的片段就照那一次读定；Simpl 只拿那一次的结果造 guard，语句本身照常读，guard 可以是照另一种读法造的。
    与 mark 无关的两件：Isabelle_DOF 把 `doc_class` 的属性的默认值存成 parse 过、没有检查的项，在使用处检查，其中的 trigger shape 照使用处的上下文读；
    Sepref 的 `sepref_decl_op` 不写 basename、操作是裸写的表里的名字或被 displace 的符号的 section 时，报它自己的 "Could not infer basename"，写上 basename 就行。
52. 管整条语句的 mark 的位置在检查结束时按次序配对：缩写或 `case` 在 stage 0、1 换了两个这样的 mark 所在的参数的次序时，
    两个 mark 的位置对调（报错的 `⌂` 指错地方）；两者同一级，不因此改读法（4.7）。
    另一件：会调换参数的写法（`[x←xs. P]` 内部是 `filter (λx. P) xs`）里，"书写的先后"照 Isabelle 读的次序，与文本的次序不同（4.7）。
53. 只问类型对不对得上的读法（5.9）：类型推断之后的检查的 stage 照常跑，后面的 stage 报的错也算对不上；
    别的 node kind 的 node 先定不下时算对不上（现在没有别的 node kind，dot syntax 启用之后有）。
    它只定 `concept_instance` 的一条线索留不留；最后那一次读入照常跑完、照常报错。
    仍未定的 placeholder 只在没有新决定的那一次回答里写成 dummy，所以有新决定的那一次之后引擎要再问一次。
    开着 coercion 时，引擎最后的核对不认某个回答（它是在副本的类型上给的，最后的类型不同）就报引擎自己的错，算对不上。
    （2027-01-02 改写：原先定的是后面的 stage 不跑，作 node kind 之后做不到，代码里一直是跑完；出处见 5.9。）
54. 一起看几个 placeholder（5.7）的时间，在 placeholder 作 node kind 之前的代码上量（2026-12-12）：
    - 没有卡住的 placeholder 时，这一步一次都不进。
    - 例子 `(x ⊞ y) ⊛ z`：每次读比标了类型的同一段文本多 75–100 微秒，其中有多出来的一轮类型推断。
    - 一个候选都排除不了时（N 个 placeholder 共用一个类型、各 c 个候选，结局是报歧义）：试 N·c 次，每次试把别的 placeholder 各看一遍，
      共看 N + N·c·(N−1) 次；看的次数随 N 平方涨，没有上限。这一步在 N = 30 时约 12–15 毫秒，N = 50 时约 24 毫秒。
    - 作 node kind 之后（5.7）一次"试"只是在 placeholder 的类型上合一，不跑推断；N 是共用类型变量的一组的大小，不是一批里的个数。到时照同样的例子重量。
55. 抄了读语句代码的 AFP 工具（AOT 等）里，引号里的 mark 只管那条语句，structure 子句抛 `Match`；
    开着 `pattern_aliases` 时，被括号套住的等式里的 `=:` 留着，`fun` 拒绝这条等式，绕法是在右边写注解 `t ⟦structure: C K⟧` 或写下标（4.4）。
56. （改写，作者 2026-12-31 14:40:13 UTC「签」，4.7）同一级的两个 mark 在同一个类型上都给出的符号或名字裸写时报歧义，要写下标：今天读得通的这种写法改报错
    （库里只见于探针 `product/o_1.thy`）。两个都要用时（同一个 `'a` 上的 group 与 ring）共有的符号与名字都得写下标。
    加一个 mark 可能让同一级后面的裸符号报错，不会不出声。证明块的 mark 排到正在读的语句自己的之后，这一处改读法不出声，
    只在语句自己的 mark 原先不起作用的地方（`assume "group G" (structure)` 之后 `have "group H ⟦structure⟧ ⟹ x * y = y * x"` 的 `*` 改为 `H` 的）。
    括号与 clause、值自己的 mark 同一级后，括号给了一个结构、clause 又标了同类型的另一个时，今天读成括号的写法改报错；库里有多少没查。
    仍不出声：靠前一级胜过靠后一级（4.7 的两条例外除外，第 125 至 128 条）；一个标了、一个没标的同类型结构。
    时间：读得通的文字预计不变；这种场合打印时每个运算写下标，约 30 至 45 µs（第 118 条量过的数）。Pure 补丁里存 mark 的地方要按外层语句分组（E 区读它的代码跟着改）。

header（续）：
57. X 的 header 里，继承的名字与 Isabelle 的常量同名时（`inv`、`sup`、`norm`），与在块里一样有两个候选（2.4、5.6）：
    只靠它定类型的假设报 12.2 类型未定的那一段，要标一次类型（写 `(x :: 'a)`、加 `x ∈ carrier` 这样的前提、写 `inv⇘\<S>⇙`，或写长名）；
    继承的那一条类型对不上、Isabelle 的常量对得上时读成 Isabelle 的常量，不出声。X 自己的 field 与 view 在自己的 header 里是固定的变量，没有这件事（第 6 节）。
58. header 的错一次只报最先碰到的一处，后面的要等它改掉才报；同一次检查里还没定的 placeholder 一起报（5.8）。
    碰到的先后不全照书写的先后：`where` 的右边、第 2 类假设与第 4 类假设的单独检查都先于各子句的检查（第 6 节）。
59. 第 4 类假设自己的 structure term 用基础的表与写在它前面的第 4 类假设读（第 6 节）：只由这条假设自己或写在它后面的第 4 类假设带来的符号在那里用不上。
    类型自带的那一条对得上时读成它，不出声，而 header 别处与 X 的块里读成那条假设带来的；
    对不上时报错（没有任何候选、而后面有提供者时是 12.2 的 header 那一句）。与 mark 之间的规则相同（第 6 条）。
60. view 的 `where` 的右边用 major parent、第 2 类、X 自己的 field 与写在它前面的 view 读（第 6 节）：
    只由这个 view 自己、写在它后面的 view 或第 4 类带来的符号在那里用不上：类型自带的那一条对得上时读成它，不出声，否则报错（12.2）；
    这个 view 自己与写在它后面的 view 的名字报 A 区的"循环引用""尚未定义"那两句。
61. header 里一个假设名下的几条命题各是一条语句（第 6 节）：要同一个 mark 时各写一次（注解 `t ⟦structure: C K⟧` 不加前提，写下标也行）。
    以为 mark 管到同名的别的命题时，那条与没有这个 mark 时一样读：X 的表提供的符号或名字读成 X 的；X 的表不提供的，
    concept 自己的符号报 12.2 的"没有写结构、没有任何候选"那一段，借用的 stock 符号读成 Isabelle 的，
    名字照 2.4 读（Isabelle 的常量，或被封闭成 `⋀` 的变量）；除那一段报错之外都不出声。

projection 的插入（续）：
62. 自动插入 projection 的那一步使文本的另一棵 parse tree 也类型正确时，原来只剩一棵类型正确的文本报 Isabelle 的 "Ambiguous input"（7.2）；
    从不悄悄读成另一个项，8.1 对有几棵 parse tree 的文本的保证靠的就是这一条。Isabelle 的 coercion 对这样的文本也是如此。
    例：`uM :: 'a mon ⇒ 'a set` 与 `uG :: 'a grp ⇒ 'a set` 共用记号 `UU _`，`G` 是群时 `UU G` 报这个错。
63. 报错与 warning 里照写法引的 structure term 里，用户写的 composite name 印成它展开的那串 projection（其中的 projection 照常隐藏，`show_concepts` 开着时是整串），不是用户写的那个名字（7.3）。
    默认下这就是 D 区印检查过的同一个结构的样子：`G` 声明成群时，写的 `group.semigroup G` 在报错里、在目标里都印成 `monoid.semigroup G`。
    两处不同的只有：`show_concepts` 开着时；默认下恰好两个 projection 的一串、套在单看自己定不下 concept 的结构上时
    （如没有声明类型的变量；检查过的项在那里可以印成 composite name，报错里印那两个 projection）。印出的读回去是同一个结构，`⌂` 指着用户写的原文。
    没标的结构的 warning 引的事实也照此（12.2、第 13 节）。

打印：
64. 下标里省 projection 的判断不等各个运算的写法定下来（8.3）：有行匹配、却没有一种写法读得回来的运算，它的头要的 concept 不算进判断，
    别处的下标因此可能多写出 projection 或写成 `k⇘C K⇙`；读回去仍是同一个项。
65. concept 的机制在此处接管一个短名时，Isabelle 的同名常量印限定的名字，只按名字判断、不看类型（8.4）：
    group 的块里 `Hilbert_Choice.inv f` 印成 `Hilbert_Choice.inv f`，即使裸写的 `inv f` 按类型读回去也是它。
    Isabelle 自己对被固定的变量或同名的常量挡住短名的常量也是这样按名字印。
66. 折回的 notation 旁边的 projection 不藏（8.5），印出的读回去都是同一个项：
    - 它的操作数上的 projection 整串都印（两个及以上时照 7.3 印成 composite name）：group 的块里写的 `hom_to O` 印成 `hom_to (ordered_group.group O)`，
      虽然那里读 `hom_to O` 也把 projection 补回来。
    - 直接套在它上面的那个 major view 的 projection 不藏，它外面的照常藏：`units (grp.mon (rng.add R))` 印成 `units (grp.mon add⇘R⇙)`，不印成 `units add⇘R⇙`。
      碰得到的只有结果的类型是 concept 的类型、又被折回成 notation 的运算（如 view 的名字），
      并且它作不折回的常量、或声明了类型的变量的参数，那个位置要的是它的 concept 的祖先。
    - 缘由：折回时的写法是按运算的完整类型验过读得回来的；紧挨着它的 projection 藏掉之后，文本在那里给它的类型就变了，读回去可能挑成另一个候选。

类型的短名（续）：
67. 块里类型的 mixfix 仍经 concept target 的声明进 theory 的文法、处处可读、不看 mark；短名只在第 10 节说的地方有。
    第 68 至 72 条随第 10 节的类型表撤销（2026-12-23）。
73. instance context 里声明的 datatype，与实例的结构的类型上已有的 datatype（实例的 concept 自己块里的、它继承来的、
    或同一个类型上别的 concept 块里的）同名时，包为它生成的常量（`case_tr` 等）撞上已有的表里的名字，这条声明按 3.5 被拒绝；
    报错说的是 `case_tr`，不是用户写的类型名；要换类型的名字（2.4、3.5）。

局部上下文（续）：
74. `context … assumes`、`context … notes` 上只在 theory 里生效的登记报错，与 lemma 的假设上的一样，不是 warning：它只进这个上下文，在哪里都不会生效（11.5）。
- 第 43 至 74 条：原是未签收的代价，Fable agent 2026-12-16 受作者委托定这些代价时接受，不再由作者签收
  （`concept_D_open_items_2026-12-15/fable/unsigned_G1.md` 至 `unsigned_G6.md`）。

定待定各条与未签代价第 5、26 条时接受的：
75. mark 的 structure term 里一个常量的类型里有一个类型变量，它既不在 structure term 的类型里、也不由它的变量的类型定下时（如 `quot_by {} G` 里 `{}` 的元素的类型）：
    写出来的那一处与每个候选里的那一份各取各的类型，读出的语句带着互不相干的几个类型变量，不报错；与把这个 structure term 在各处手写出来时相同（5.5）。
76. 符号列表的自动打印（8.7）：
    - 只活在一次检查里的 mark 不印列表；写在 `definition`、`fun`、`inductive`、`term` 等命令的项里的管整条语句的 mark 也是，要列表就写进括号。
    - 交互模式下每条让上下文带上新 mark 的命令都算一次列表、印一次，长证明里每条带 mark 的 `fix`、`assume`、`have` 都是；时间见待定第 10 条。
    - `obtain` 的列表印在做完它的证明的命令处；存了 mark 之后才失败的命令（对不上目标的 `show`），列表留在它的输出里。
77. 第 77、78 条随第 10 节的类型表撤销（2026-12-23）。
79. （缩小，2027-01-02）不在这个符号上的常量只加进局部上下文的同形状的 notation，与目标是 syntax constant 或保留集合里的常量的、在命题上的同形状的产生式，不 displace、留在符号旁边（2.7）：
    - 用到这个符号的文本有两棵 parse tree。只有一棵类型对得上时读它，Isabelle 每次印歧义的 warning，一个项里 n 处有 2^n 棵；两棵都对得上时是 "Ambiguous input" 的报错。
    - Isabelle 逐棵检查时看不到语句头上的 mark（4.7）：只有它提供这个符号时 concept 的那棵落选，stock 的那棵类型对得上就读成 stock 的常量，信号只有那条歧义的 warning。
    - 局部的 `no_notation`、`including no` 不改变已 displace 的符号的读法：那个常量仍是候选。常量已在这个符号上时，局部的声明不加产生式，优先级不同不出声。
    - theory 层的声明不在此列：当场成为 original constant（2.7），再声明一个已被 displace 的常量的 notation（下游再写 `unbundle lattice_syntax`）也不再带来两棵树。
    - 退路：`no_notation`、`unbundle no`，或不写那条声明。
    （作者 2027-01-02 04:16:42 UTC「三条都签，恢复原样不用做」。）
80. 读了才看得出是整条 `C K` 的 header 假设（或读 header 时认成第 4 类、检查之后是第 2 类的）使 header 被拒绝（第 6 节、12.3），
    header 别处没有用到它带来的名字或符号时也是；要照报错写成 `C K`。
    这条报错在各子句都读得出之后才报：别的假设因少了它带来的符号而先报错时，先看到的是那一句。
    报错里的项不折回缩写（折回会给回用户写的那个缩写）：库的缩写与 composite name 展开印（`N ∩ elems` 印成 `inf N elems`，`{}` 印成 `bot`），
    照写读得回同一个项。
    照抄 12.2 的 λ 候选行写成整条假设的也在此列（`q: "(λx0. w3b (w3k⇘w3cm \<S>⇙ x0)) {}"`）：先报歧义，照抄之后再报这一句，
    要照它写成 `C K`，或一开始就写结构（`w3k⇘w3r2 \<S>⇙ {}`）。header 之外照抄的行都读得通；header 里没有操作数的行照抄也读得通。
    （2026-12-28 量过，`concept_D_open_items_2026-12-15/wrap_probe3/results.txt`；Fable agent 同日接受，
    `concept_D_open_items_2026-12-15/fable/wrapped_followups.md`。）
81. 块里的 `notation` 的项照块里的项读（2.9）：项是一个裸写的名字、Isabelle 在此处也把它读成一个常量时，这条命令报 12.2 类型未定的那一段，
    要写结构（`notation "mult⇘\<S>⇙" (…)`）、标类型或写长名；locale 里同样的命令读成固定的变量。
    上游后来有了一个同名的常量时，原来读得出的 `notation k (…)` 与类型没定下的裸写的 `k` 报这个错，从不悄悄改读成别的。
- 第 75 至 80 条：Fable agent 2026-12-16 受作者委托定待定第 6、5、15 条与未签代价第 5、26 条时接受，不再由作者签收
  （`concept_D_open_items_2026-12-15/fable/pending_P3.md`、`pending_P2.md`、`stock_type_short_print.md`、`unsigned_G1.md`、`unsigned_G4.md`）。
- 第 81 条：Fable agent 2026-12-18 受作者委托接受（`concept_D_open_items_2026-12-15/fable/block_name_shadow.md`）。
82. 新写带 `\<index>` 的 mixfix 的 obsolete usage 的 warning，在把带位置的标注交到两处的命令上（`class`：`Class_Declaration.add_consts`
    照写的标注再声明一次常量）印两次（2.11）；别的命令各一次（`definition`、`fun`、`inductive`、`axiomatization`、`consts`、`record`、
    `datatype`、`locale`、`lemma … fixes`、`notation`、`syntax`，2026-12-18 量）。
- 第 82 条：Fable agent 2026-12-16 受作者委托定未签代价第 7 条第三部分时接受（`concept_D_open_items_2026-12-15/fable/unsigned_G1.md` 7.3）。
83. nested concept instance 不带来它的 concept 的符号，带不带参数都一样（3.6）：
    - 实例上的运算默认要写出结构：下标、注解、或在它的 instance context 里；点名它的 mark 只对 ambient structure 在那个类型上没有的有用（第 128 条）。
      裸写时，concept 自己的符号在此处没有任何结构有这个符号时报 12.2 的"没有写结构、没有任何候选"那一句，
      此处的结构在别的类型上有它时是那唯一的候选当场代入、报 Isabelle 自己的类型错误（5.3 (d)）；借用的 stock 符号读成类型自带的常量，不出声。
    - 要在 C 的块里裸写，每个符号一行 `notation`；实例的 concept 后来添的符号要再添一行。
    - 这样的一行是 C 自己的声明：refinement 里不能落在它拿到的符号（连同它的类型）上（3.7 第 1 条）。
- 第 83 条：Fable agent 2026-12-29 定（`concept_D_open_items_2026-12-15/fable/class5_evaluation.md`），它撤掉作者 2026-11-14 就块里的 `import_concept` 定的并表；
  作者 2026-12-29 15:45:27 UTC「同意取消第 5 类，签代价」。原先的第 83 条（随实例的声明自动并表的原第 5 类与它的代价，Fable agent 2026-12-17，`fable/class5_trigger.md`）随之撤销。
84. 不接受 mark 的地方 concept 的类型上的 `(structure)` 的拒绝（4.6、12.4）：
    - `obtains`、`consider` 与 header 之外各处 `for` 上的报错不说用户写的关键字，只说 `here`，位置指出在哪里；header 的 `for` 说 "for"，其余的 `for` 说 `here`。
    - locale 表达式的 `for` 上引的是命令的名字（"interpretation"），不是 "for"。
    - ML 里造的、不带位置的 `(structure)` 不拒绝，是 Isabelle 的结构（与 2.11 别的报告相同）。
    - 覆盖的是到达 Pure 的 `New_Mixfix` 钩子的（经 `Proof_Context.read_var` 读的变量、`notation`/`write`、`syntax`）；
      别的包另外从文本读声明的变量的，不在其内（Pure 里没有，AFP 没查）。
- 第 84 条：Fable agent 2026-12-18 受作者委托接受（`concept_D_open_items_2026-12-15/fable/refused_marks.md`）；那一句作者 2026-12-18 批。
85. 随第 10 节的类型表撤销（2026-12-23）。
86. 写出的结构里绑定了项的变量（5.1）：报错里印的是绑定的项，不是用户写的变量；`⌂` 在写的文本上（与第 63 条同类）。
- 第 86 条：作者 2026-12-19 接受。
87. 读入一批项时，stage −200 的 `expand_bound_variables` 在上下文有项绑定时先查这批项有没有 mark 或 concept notation，
    有才查有没有绑定了项的变量，两项查找都找到即停。后一项也找到时才计算新下标并走重建项的那一遍，只在写出的结构里替换。没有量。
88. `structure "K" :: "T" (is ?X)` 里不由 `T`、`K` 的变量、`K` 里写的类型变量定下的类型，每处 `?X`（与 mark）各取一个实例，同写出来的各处；
    上下文绑定的项里的 schematic 类型变量也是这样。例：`T` 里的 `_`；`qfree :: 'b set ⇒ 'a grp` 时 `qfree {}` 里 `{}` 的类型。
    在 `K` 里写出类型就连起来：`qfree ({} :: 'b set)`。
- 第 87、88 条：作者 2026-12-19 接受。
89. `?S` 绑定到 `G` 时，旧版（ce27b71 之前）读 `pw⇘?S⇙` 不认 `G` 上的 mark，可能按类型选了 `grp` 的 `pw`；
    现在同 `pw⇘G⇙`，`structure "G" :: "_ mon"` 指定了 `mon` 就读 `mon` 的 `pw`。两者都能读，含义可能不同。
90. `?S` 上的 mark 就是 `G` 上的 mark：同一条语句里的 `cg G` 与 `ng ?S` 两个 mark，`cg`、`ng` 的 owner 相同时合成一条（4.7）。
    两者对 `⊙` 绑定不同时，`⊙⇘G⇙` 与省略下标的 `⊙` 都可能有歧义（5.2）；旧版在这个次序下只读 `cg` 的。
    把 `ng ?S` 写成 `ng G` 在旧版也有歧义。指定 `⊙⇘cg G⇙` 或 `⊙⇘ng G⇙` 就不靠这两个 mark 选。
- 第 89、90 条：作者 2026-12-19 接受。
91. parse 时的消歧检查先把绑定（`abbrevs`、`(is ?X)`）换成它的项再查每棵 parse tree，与写出来相同；余下的几种情形仍不同：
    右边引用本组重绑的同名外层绑定、局部的右边引用 import 或 parent 的绑定、import 的绑定的类型由 locale 表达式的实例参数给出时，那个变量在消歧检查里仍是任意类型，
    最坏报 "Ambiguous input"，写 `(?x :: T)`；`obtains` 的变量与所用右边里的自由变量同名、子句又有几棵 parse tree 时，检查把两者当成一个变量，给 obtain 的变量改名。
    （Fable agent 2026-12-23 定，`concept_D_open_items_2026-12-15/fable/parse_trial_subst.md`，实例参数那一种出自 abbrevs_element 实现时的评审；作者 2026-12-23 04:10 UTC「用代换的做法」、06:00 UTC 前后「按 Fable 建议来」；实例参数那一种另经作者 07:02:36 UTC 在 Isar abbrev 会话「接受第 6 处差异，不加机制」。）
92. 语句头里每替换一处 `?X`，`K` 内各原子保留原文的位置，类型报告会再发到子句里相同的位置。`?X` 的使用处也有自己的类型报告。
    报错若引用 `K` 内原子的位置，指向子句；并非每个类型错误都指出原子的位置。
93. 证明里 `k⇘?S⇙` 展开时保留绑定项 `K` 上的类型，schematic 类型变量每处换成新的推断参数。
    下标与已有的 mark 相符且其 concept 提供 `k` 时，不为这个下标单独推断 `K`；要按类型查时仍对结构单独做推断（5.3 (c)、5.5）。
    展开后放进整批项的部分仍参加整批的类型推断。与写全 `K` 的耗时没有比较。
- 第 91 至 93 条：作者 2026-12-20 接受。
94. 没写全类型的固定变量在 mark 里按没有声明类型的变量读（5.5），所以它的 mark 提供的符号另有候选（别的 mark 的，或 original constant）、
    推断又定不下取哪一个时报歧义，用户要给变量写类型（`concept_instance … for K L :: "'a group"`）；只给操作数写类型不一定够。
    contrib/concept 8ad6b19 之前，`fix` 过或 `for` 里没写类型的变量在那里悄悄取写在前面的 mark 的。
- 第 94 条：Fable agent 2026-12-20 受作者委托定；作者 2026-12-20 准许写入。

95. 随第 10 节的类型表撤销（2026-12-23）。
96. 多个 clause 的命令里，写在一条 clause 里的 mark 只管这条 clause（4.8）：
    - 别的 clause 要同一个结构时要再写一次或写括号；没写时那里与没有这个 mark 时一样读：concept 自己的符号报错，
      借用的 stock 符号悄悄读成 Isabelle 的，名字照 2.4 读成 Isabelle 的常量或自由变量（与第 61 条同一种）。
    - 2026-12-20 之前靠别的 clause 里的 mark（说到 `for` 或上下文固定的变量的、不含变量的）读的 clause 读法改变，上一行的后两种不出声。
    - `obtains`、`consider` 的分支不照此：不说到分支的变量的 mark 仍管整条语句（4.3）。
    - 不经 `Specification.read_multi_specs`、自己封闭 clause 的工具不照此，除非它设 `Proof_Context.separate_statements`（9.1）；AFP 2026-10-26 里没有这样的工具。
    - 这样的 clause 里的报错，印的结构项带着类型（`G::nat smon`），类型是写在 `for` 上的也一样。
97. clause 自己的 `for` 上的类型有效（4.8、9.1）带来的：
    - 2026-12-20 之前写在那里、与推断出的类型不同的类型，现在或者让常量与 rule 的类型更具体，或者报 Isabelle 的类型错误；
      类型变量没写 sort、别处给同名的类型变量写了别的 sort 时，报 Isabelle 的 "Inconsistent sort constraints for type variable"。
    - 发行版里没有这样写的；AFP 2026-10-26 里只有 IsaGeoCoq 的一条命令（`FOF`，9 条 rule），写的类型与推断的相同（2026-12-20 抄 7 条实测，读出的 rule 相同）。
    - 同一段文本在 stock Isabelle 里照旧读，不用这个类型。
- 第 95 至 97 条：Fable agent 2026-12-20 受作者委托定时接受（第 95 条 `concept_D_open_items_2026-12-15/fable/mark_type_names_cost.md` 与它之后的两次答复；
  第 96 条 `fable/clause_marks.md`；第 97 条 `fable/clause_for_types.md`）；写进设计：作者 2026-12-21 14:15:56 UTC「批准」。

98. `fix S :: "_ magma" (structure)` 当场把 `_` 定成新的类型变量（4.5），与不带 `(structure)` 的 `fix` 不同：
    后面的文本不能再给 `S` 定类型，想让后文来定的用户得到 Isabelle 的类型错误，文句不提 mark。
    contrib/concept 5e3168c 之前 `S` 自己的类型仍开着，后文给它别的类型之后，mark 悄悄不再起作用。
99. 写在命题里、管整条语句的 mark 自己的读入时间：读这个 mark 的那一遍（5.1、5.5）与 Pure 为它的位置多做的事是净增的，语句用不用它的符号都一样，每个 mark 一份。
    量法：`Syntax.parse_prop` 与 `Syntax.check_prop`，单线程，不含 GC 的 CPU 时间，8 轮取最小，每条语句的时间；
    300 条 `group G ⟦structure⟧ ⟹ (x::'a) = y`，块外，`G :: 'a group` 已固定（B3m 行）；基准是同一个上下文里去掉 mark 的同一条语句。
    机器有别的负载，各次运行之间绝对时间不可比（基准自己从 333 µs 到 526 µs），倍数可比。
    2026-12-20（contrib/concept e7a5808，`concept_D_open_items_2026-12-15/read_timing/results_run1.txt`、`results_run2.txt`，负载 3.7 至 6.0），两次运行：

    | | 带 mark（µs） | 基准：去掉 mark（µs） | 差（µs） | 倍数 |
    |---|---|---|---|---|
    | parse | 328.1、160.8 | 281.6、144.7 | 46.5、16.1 | 1.17、1.11 |
    | check | 561.7、271.7 | 407.5、188.4 | 154.2、83.3 | 1.38、1.44 |
    | 合计 | 889.8、432.5 | 689.1、333.0 | 200.7、99.5 | 1.29、1.30 |

    补救（contrib/concept 9c005f2）：`check_statement_mark` 的报错文字只在报错时才拼（原先每个 mark 印一次 structure term）；`dest_mark` 只在头是 mark 时才查位置（原先每个带约束的节点查一次）。
    2026-12-21 与 12-22 补救前后用同一个探针再量（`results_remedy_before_1.txt`、`results_remedy_before_2.txt`、`results_remedy_after_1.txt`、`results_remedy_after_2.txt`；负载：补救前两次 5.7 至 3.4、4.4 至 6.4，补救后两次 3.0 至 9.7、5.3 至 10.9）：

    | | 补救前：带 mark / 基准（µs） | 倍数 | 补救后：带 mark / 基准（µs） | 倍数 |
    |---|---|---|---|---|
    | parse | 195.0 / 170.6、250.6 / 223.2 | 1.14、1.12 | 242.7 / 216.9、229.2 / 226.7 | 1.12、1.01 |
    | check | 333.4 / 227.5、434.2 / 303.0 | 1.47、1.43 | 396.4 / 307.9、363.8 / 283.9 | 1.29、1.28 |
    | 合计 | 528.3 / 398.1、684.8 / 526.3 | 1.33、1.30 | 639.1 / 524.8、593.0 / 510.6 | 1.22、1.16 |
    | 两个 mark，合计 | 809.0 / 598.7、1250.3 / 817.3 | 1.35、1.53 | 882.2 / 720.1、1555.3 / 892.2 | 1.23、1.74 |
    | 三个 mark，合计 | 1087.8 / 781.0、1224.2 / 899.3 | 1.39、1.36 | 1094.0 / 847.2、1335.5 / 992.7 | 1.29、1.35 |

    基准相近的两次（526.3 与 524.8 µs）里，一个 mark 的差从 158.5 µs 降到 114.3 µs。
    补救后第二次两个 mark 的 1.74 里，parse 是 818.0 / 390.7 µs，比同一次三个 mark 的 parse（471.8 / 409.4 µs）还慢。
    2026-12-22 在 ba78ac1 上整表量的一次（`results_full_2026-12-22.txt`，负载 5.5 至 7）：一个、两个、三个 mark 合计
    571.1 / 467.2、849.9 / 662.6、1363.3 / 1074.7 µs（1.22、1.28、1.27），一个 mark 的 check 353.8 / 269.4 µs（1.31）；B3 一个 mark 0.74，三个 0.89。
    补救后的代码上另两次只量 check 的运行（`prof_b3m.log`、`nopos.log`）：416.2 / 313.4 µs（1.33）、435.9 / 314.7 µs（1.39）；所以 check 在 1.28 至 1.39，合计约 1.16 至 1.28（1.28 是推算）。
    这一行不照指引的表判：表里 mark 下的写法以把 notation 写成常量的同一条语句为基准（B3 行），
    补救后一个 mark 0.78、0.77 倍（1417.9 / 1822.6、1529.7 / 1990.0 µs），三个 mark 0.87、0.87 倍（2011.5 / 2301.8、2117.2 / 2422.1 µs），check 单独 1.02、0.91 与 1.04、1.06，在指引之内
    （补救前 0.76、0.71 与 0.94、0.95；2026-12-20 是 0.76、0.68 与 0.90、0.91）；B3m 是把其中 mark 自己的那一份单独量出来的。
    余下的不再补救。补救后的 profile（`prof_b3m.log`，只量 check）里多出的时间分散：最大的一项是各处的查表，合计约三成（其中 `Table().retrieve` 的查找约两成）；D 区自己的函数约一成三；印字约一成。
    多出的 check 时间约一半随位置而来（`nopos.log`：不带位置地 parse 的同两条语句 200.8 / 140.0 µs，差 61 µs；带位置的差 121 µs）：
    mark 的头多一个报告的位置，Pure 为每个报告的位置印一次类型（`Syntax.string_of_typ`，`'a group` 量得 14.7 µs），带位置的项也更大。
    其余是对 structure term 单独的那一次类型推断（5.5）与 mark 的范围、来源；parse 多的是多写的记号。
    再省要跨调用地记 mark 的读法（8.5 不设）或改 Pure 的检查。
100. 加载了 `Concept` 的 theory 里，每一项的 parse 与 check 都比在 `Main` 里慢，用不用 concept 都一样：
    三次运行的中位数：parse 慢 3% 至 8%，check 慢 2% 至 6%，合计慢 4% 至 7%，每条语句多出的多在 40 至 75 µs（一条约 0.8 至 1.1 ms）；
    parse 四行里三行超出指引第一行的 1.05，check 在它上下。
    量法：`Syntax.parse_prop` 与 `Syntax.check_prop`，单线程，不含 GC 的 CPU 时间，8 轮交替取最小，每条语句的时间；基准是同一段文本在同一个进程里 `Main` 的上下文中读。
    四段文本：A1（2912 条 HOL 命题，上下文 L）、A1t（2983 条，带类型印出的）、A2 与 A3（2348 条不含 `+ * ≤` 的，上下文 LB，块外与 `group` 的块里）。
    contrib/concept ba78ac1，Isabelle 树 f34738e；2026-12-22 三次运行，每次在 1 分钟负载 2 以下开始
    （`concept_D_open_items_2026-12-15/read_timing/results_a_run1.txt` 至 `results_a_run3.txt`）：

    | 行 | 运行 | parse：Concept / Main（µs） | check：Concept / Main（µs） | 合计：Concept / Main（µs） | 倍数：parse、check、合计 |
    |---|---|---|---|---|---|
    | A1 | 1 | 331.2 / 314.7 | 622.3 / 590.5 | 953.5 / 905.1 | 1.05、1.05、1.05 |
    | A1 | 2 | 331.9 / 312.7 | 615.7 / 594.7 | 947.6 / 907.5 | 1.06、1.04、1.04 |
    | A1 | 3 | 342.8 / 319.5 | 651.3 / 629.9 | 994.2 / 949.4 | 1.07、1.03、1.05 |
    | A1t | 1 | 369.6 / 344.0 | 466.4 / 449.9 | 836.1 / 793.9 | 1.07、1.04、1.05 |
    | A1t | 2 | 391.6 / 365.8 | 511.5 / 470.1 | 903.2 / 835.9 | 1.07、1.09、1.08 |
    | A1t | 3 | 367.9 / 349.1 | 456.3 / 436.7 | 824.2 / 785.8 | 1.05、1.04、1.05 |
    | A2 | 1 | 370.0 / 347.0 | 699.7 / 674.8 | 1069.7 / 1021.8 | 1.07、1.04、1.05 |
    | A2 | 2 | 339.4 / 313.6 | 629.5 / 594.9 | 968.9 / 908.5 | 1.08、1.06、1.07 |
    | A2 | 3 | 367.6 / 341.8 | 712.7 / 662.1 | 1080.3 / 1003.9 | 1.08、1.08、1.08 |
    | A3 | 1 | 360.8 / 374.8 | 738.2 / 674.4 | 1099.1 / 1049.2 | 0.96、1.09、1.05 |
    | A3 | 2 | 349.2 / 317.3 | 660.2 / 649.6 | 1009.4 / 966.9 | 1.10、1.02、1.04 |
    | A3 | 3 | 369.2 / 340.5 | 650.6 / 657.8 | 1019.8 / 998.3 | 1.08、0.99、1.02 |

    中位数（parse、check、合计）：A1 1.06、1.04、1.05；A1t 1.07、1.04、1.05；A2 1.08、1.06、1.07；A3 1.03、1.02、1.04。
    基准量两遍之比在 0.97 至 1.03 之外的那一项不计入：A3 第 3 次的 parse（1.05）。
    之后试过一处只改借用符号的读法的改动，又量三次（`results_memo_run1.txt` 至 `results_memo_run3.txt`），够不到这四行，合计的中位数 1.06、1.06、1.06、1.05。
    来历（2026-12-22 console 实测，`read_timing/attr_ab.txt`、`attr2.txt`；2973 条，负载 0.6 至 1.7）：
    - parse：`Main` 268.4、266.8 µs；`Main` 上只加 `Concept.thy` 第 37–76 行那几条产生式的 theory 289.0、289.8；只有 `Concept`、没有定义 concept 的 291.5、292.1。
      约 22 µs 是这些产生式本身（mark 与 annotation、符号与名字的下标、`⇩∅`），D 区在 parse 时的钩子约 2 µs。
    - check：`Main` 555.2、547.1 µs；只有 `Concept` 的 575.0、567.1。stage −200 那一步在 `Main` 0.8 µs，在 `Concept` 14.7 µs，关掉 `concept_view_step` 8.1 µs：
      `Concept_View_Step` 的检测约 6.6 µs（第 18 条），D 区自己的检测约 7 µs；约 6 µs 没有分清（`Main` 量两遍，推断那一段就差 70 µs）。
      不带位置地读，多出的一样，所以不是 typing report。没有定义 concept 也有这份代价，不来自 concept 的表。
    查过：这样一批上 stage −200 的每一步本身就是提前返回的检测（批里有没有 mark、复合名、
    `expand_propositions` 在每个 `Trueprop` 处问是不是结构、`Concept_View_Step` 的 `needs_step`、有没有 trigger 或 mark），没有哪一步做了已有的检测本可跳过的事。
    再省要少写或收窄这些产生式，或跨调用地记读法（8.5 不设），都没有做。没有量：22 µs 在各条产生式之间怎样分。
    四行中任一行的合计超过 1.08 时，这一条重新交回。
- 第 98、99 条：Fable agent 2026-12-21 受作者委托定（第 99 条 2026-12-22 据补救后的数接受，`concept_D_open_items_2026-12-15/fable/three_points_2026-12-21.md`、`three_points_q3_ruling_2026-12-22.md`）；
  写进设计：作者 2026-12-22 01:07:51 UTC「批准」。
- 第 100 条：Fable agent 2026-12-22 受作者委托判（`concept_D_open_items_2026-12-15/fable/full_table_2026-12-22.md` 3.5、`full_table_2026-12-22_ruling2.md`）；
  文字由 D 区照作者 2026-12-22 08:58:52 UTC 的分工自定（「与文案、测试相关的，在不影响设计且不产生代价的情况下是你自决的」）。

读入与打印的时间（【待定】：数还没有量全，待定第 10 条）：
- 不设死门槛（作者 2026-12-05 11:12:05 UTC）。下面是指引，不是死线：超出的先照"超了怎么办"做、再量，仍超出的连同绝对时间报作者。
  （指引与量法：Fable agent 2026-12-16 受作者委托定待定第 10 条时定，`concept_D_open_items_2026-12-15/fable/pending_P5.md`；1.05 这个数是它定的。）
- 读入的基准：同一条语句把每处 notation 写成它读出的常量、在同一个上下文里由 Isabelle 完整地读（parse 加 check）的时间，另列 check 单独的时间；
  与 feature coercion 量 deferred node 时的基准相同。
- 打印的基准：同一个检查过的项关掉 D 区的折回印的时间；整个 `Syntax.string_of_term` 地量，uncheck（`Syntax.uncheck_terms`）另列。
- 没有用到 concept 的文本与项的基准：同一段文本在 `Main` 的上下文里读、印的时间。
- node kind 做出来之前，带 placeholder 的一批经 stage −1 的那个检查量到的数只记（第 13 节），不照下表判。

| 量什么 | 指引 | 超了怎么办 |
|---|---|---|
| 没有用到 concept 的文本与项（没有 trigger shape、没有 mark，库没有 displace 它用的符号）：parse、check、打印 | 各在基准的 1.05 倍以内 | 补上提前返回（读入现在的代价见第 100 条） |
| 库 displace 了它用的符号的普通文本与项：读入（在借用这个符号的块与 mark 之外，当场定的）、打印（处处） | 1.2 倍以内 | 只在一次读入或打印的调用里记（8.5） |
| concept 的文本，常见的写法（块里、mark 下、结构声明了类型的下标），在 stage −200 当场定的：读入 | 1.2 倍以内 | 同上 |
| 同样的写法、成为 placeholder 的（5.7），经 node 接口：读入 | 1.2 倍以内 | 同上 |
| 没有声明类型、也没有 mark 的结构变量上的 `k⇘G⇙`（5.8），有几个候选时经 node 接口：读入 | 1.2 倍以内；随有这个符号或名字的 owner concept 的个数的增长另报 | 同上 |
| concept 的项的打印：不带下标的写法、带下标的写法，符号与名字分开 | 1.2 倍以内 | 同上 |
| 增长 | 每处的时间不随一条语句里的处数涨，也不随没有这个符号或名字的 concept 的个数涨 | 报作者 |
| 第一个移植过来的库 | 全部语句的 check、全部目标的打印，照出现的次数合计，各在基准的 1.2 倍以内 | 报作者 |

- 量到的表整张报作者；在指引之内的由这条决定接受，超出的先补救再量，仍超出的请作者定。
- 2026-12-22 在现在的代码上量的读入（Pure f34738e，contrib/concept ba78ac1；`concept_D_open_items_2026-12-15/read_timing/results_full_2026-12-22.txt`；
  探针 `read_timing/probe_full/Read_Timing.thy`；单线程，不含 GC 的 CPU 时间，8 轮取最小，每条语句的时间；负载 5.5，中途约 7，末了 2.6）。
  在指引之内、由这条接受的各行（判法：Fable agent 2026-12-22 受作者委托定，`concept_D_open_items_2026-12-15/fable/full_table_2026-12-22.md`）：

  | 行 | 写法 | 基准 | parse+check：带 concept / 基准（µs） | 倍数 | check：带 concept / 基准（µs） | 倍数 |
  |---|---|---|---|---|---|---|
  | A2 | 借用 `+ * ≤` 的 HOL 命题，564 条，块与 mark 外 | 同一段文本在 `Main` 里 | 1178.2 / 1019.3 | 1.16 | 814.6 / 657.3 | 1.24 |
  | A3 | 同上，在 `group` 的块里 | 同上 | 1115.4 / 1007.2 | 1.11 | 735.2 / 646.1 | 1.14 |
  | B1 | `k⇘G⇙`，`G :: 'a group` 已固定，块外 | 把 notation 写成常量 | 1422.5 / 1756.3 | 0.81 | 859.2 / 941.2 | 0.91 |
  | B2 | 块里不写结构 | 同上 | 1237.6 / 1903.5 | 0.65 | 773.8 / 1014.2 | 0.76 |
  | B3 | 一个 mark 下不写结构 | 同上，前提去掉 mark | 1421.5 / 1919.5 | 0.74 | 899.4 / 1029.0 | 0.87 |
  | B3 | 三个 mark 下不写结构 | 同上 | 2022.8 / 2280.8 | 0.89 | 1298.0 / 1239.4 | 1.05 |
  | D | 结构的类型不知道、有这个符号的只一个 concept，300 条语句 | 把 notation 写成常量 | 1181.2 / 1297.4 | 0.91 | 679.8 / 585.7 | 1.16 |
  | D | 同上，一条语句里 1、5、20 处 | 同上 | 984.6 / 947.6、1756.2 / 1914.0、7004.8 / 8492.0 | 1.04、0.92、0.82 | 624.2 / 510.7、1167.1 / 988.5、5268.5 / 5001.0 | 1.22、1.18、1.05 |
  | G1 | B1 的文本，theory 里另有 11 个没有这些符号的 concept | 同一段文本在只有前两个 concept 的上下文里 | 1235.9 / 1203.3 | 1.03 | 717.0 / 699.4 | 1.03 |

  借用符号的普通文本另在 1 分钟负载 2 以下量了三次（`read_timing/results_a_run1.txt` 至 `results_a_run3.txt`，探针 `read_timing/probe_a/Read_Timing.thy`），
  合计的中位数：A2 1.17、A3 1.17；更密的文本（C2 的 300 条，每条 3.3 处，`LB` 里块外、`group` 的块里）1.18、1.20，后者在边上，算在内；
  check 单独都超过 1.2（A2 1.22、A3 1.21、更密的 1.32、1.36），指引按合计判。这一行已没有余量，第一个移植过来的库量时要看。
  试过"只在一次读入的调用里记"（8.5）：一批里没有 mark 时按符号或名字记下候选，一条语句至多省 4.4 µs，量不出差别，没有留（`symbol_list/memo.diff`）。
  一条语句里的处数增长：D 行一个 concept 时带 concept 的读法与写成常量的读法一样随处数涨，关掉 `concept_view_step` 也一样（2026-12-22 console 实测，`read_timing/attr2.txt`），是 Isabelle 自己的类型推断。
  没有用到 concept 的文本（A1、A1t、A2 与 A3 里不含借用符号的）超出 1.05，由第 100 条接受；
  E 行（语句头上的类型短名）随第 10 节的类型表撤销，B3m 行见第 99 条，带 placeholder 的各行只记（第 13 节）。
- 2026-12-29 在 cslh19 上记的一笔，只记，不照指引判：左结合的一串 n 个出现处（`?x0 ⊗ ?x1 ⊗ …`，20 个 concept 有这个符号），在第一个 concept 的块里照常读，
  操作数不写类型（类型由块的结构定），每处的时间从 50 个时的 78 µs 涨到 200 个时的 125 µs；Isabelle 自己读操作数都写了类型的 `?x0 + ?x1 + …` 是 61 到 74 µs。
  原因未查（`concept_D_open_items_2026-12-15/search_timing/profile/results_growth_200.txt`；Fable agent 2026-12-29 的 `fable/search_reader_rev11.md` 第 10 点）。
- 2026-12-30 在 cslh19 上量的打印（单线程，不含 GC 的 CPU 时间，8 轮取最小；探针 `concept_D_open_items_2026-12-15/print_timing/Print_Timing.thy`，
  `results_stamp.txt`；剖析在同目录 `profile/`），只记，不照指引判。基准是同一个项关掉折回印的时间：
  - 原先每个名字行都让 Isabelle 的分析器分析一遍 `x⇘x⇙`，问名字带下标的产生式在不在文法里，占打印的 30% 至 38%；
    contrib/concept 1121995 起同一份文法只问一次（文法每改一次就是新的一份，`Syntax.eq_syntax`），行为不变。
  - 此后：`x ⊙⇘G0⇙ y` 28.0 µs，基准 13.6 µs（2.06 倍；先前 57.8 µs）；顶层四个运算 80.9 / 27.1 µs（2.98 倍；先前 194.7 µs）；
    经两层 view 的名字 36.7 / 22.0 µs（1.67 倍；先前 125.1 µs）；一个项里 50 个运算 1184.4 / 345.5 µs（3.43 倍；先前 2493.8 µs）。
  - 仍超出 1.2 倍；剩下的主要在读入的函数给每个运算取候选（表的查找、类型的匹配）。
101. 语句的 `abbrevs` 的右边单独检查（9.1）时，整个就是一个 mark 的右边照写在命题里的 mark 读，不是 structure 子句的 mark。所以：
    整个是 5.10 的 `e ⟦structure⟧`（`e` 的头是 trigger）的右边单独检查报 "must be a concept fact"，虽然它用在整条命题处时照写出来读得出；写 `C e ⟦structure⟧`。
    整个是 `(K :: T) ⟦structure⟧` 的右边也报这一句（原先单独检查通过，但绑到的是命题 `C K`，用处都被拒）；要绑一个结构并标记它，写 `structure "K" :: "T" (is ?K)`。
    （Fable agent 2026-12-23 定，`concept_D_open_items_2026-12-15/fable/whole_mark_rhs.md`。）
102. 语句的 `abbrevs` 的右边单独检查时等于在语句末尾再写一遍，语句的 mark 全都生效，它自己的用处带给语句的 mark 也在内（9.1）；证明里的 `?x` 就是这样读出的项。
    一个用处里，右边的一部分若是一个 mark 的 structure term（右边里写的 mark，或右边用在 `C ?x ⟦structure⟧`、structure 子句里），那一部分只带前面的 mark 读（5.5）。
    这一部分里有一个符号或名字也由这个 mark 或后面的 mark 提供时，证明里的 `?x` 与那个用处不同，与同一段文字写在语句后面或写在证明里相同。
    例：group 的块里 `abbrevs ?h = "group (sub K) ⟦structure⟧" assumes "?h"`，假设是 `group (group.sub 𝒮 K)`，证明里 `?h` 是 `group (group.sub (group.sub 𝒮 K) K)`；
    右边不写 mark（`abbrevs ?S = "sub K" assumes "group ?S ⟦structure⟧"`）一样。structure 子句是镜像：`structure "sub K" :: "'a group" (is ?X)` 后面 `assumes "P ?X"` 读成
    `P (group.sub (group.sub 𝒮 K) K)`，证明里 `?X` 是 `group.sub 𝒮 K`。补救：给这个符号或名字写上结构（`sub⇘𝒮⇙ K`）；要绑一个结构并标记它，写 `structure "K" :: "T" (is ?X)`。
    header 的 `+ abbrevs` 不出这种差别（header 的命题各是一条语句，不交出 mark）；规则的绑定只代换、不另绑。
    【2027-01-02 起】上面例子里的写法（mark 的结构是 `\<S>` 的实例）照 4.7 的例外（二）在右边单独检查处报歧义，不再读成两样（第 128 条）；
    本条只剩 mark 的结构里不含远处那个结构时的情形。
    （Fable agent 2026-12-23 定，`concept_D_open_items_2026-12-15/fable/rhs_own_check.md`，不改代码；两处读法 2026-12-23 实测，`abbrev_tests/probe2`，测试在 Instance_Test、Marks_Test。）

103. 编辑器里（交互模式下、选项默认开着），没标的 concept 事实旁边在别的类型上不带结构写这个 concept 的符号或名字的语句，读得对、不报，
    每次检查多读三遍整条语句，不随处数多读（单线程：5 处 692 µs，check 221 µs；20 处 1879 µs，check 772 µs；第 13 节的表）；只有一处时多读一遍。
    超出读入时间 1.2 倍的指引；在"增长"一行之内（多读的三遍各随整条语句的读入涨）。
    第 13 节的比较让两类语句比不比较多读一遍（约 180 至 250 µs）：
    报 warning 的混合语句（标上后每一处都定了）；标上会改读法、又有一处对不上的语句，它读得对、不报，有两种写法：
    块里与块的类型相同的第二个结构的事实没标、旁边在别的类型上写符号或名字（2.3 ms，check 253 µs）；没标的事实写在同类型已标的事实之前、旁边在别的类型上写符号或名字（2.6 ms，check 315 µs）。
    后一类的出路是选项或在符号或名字上写结构，不是 mark（标上会改语句的意思）。
    报 warning 的语句多 161 至 1133 µs。批构建里读通的语句只多一次 hook 的调用与一次选项的查询；被拒绝的语句判一次（9.5）。这类写法多常见没测过（D 14 写下标的写法加上不带结构的运算、照提示写了下标而没写 mark 的语句也在内）。
    第一个移植过来的库在交互模式下量判断的总时间，按本节第一个移植过来的库那一行判，超过 1.2 倍再报作者。
    一批有几条单独的语句时每条各付一次，不随条数多付；单独判有结果时整批另读一遍（第 113 条，第 13 节）。
    （作者 2026-12-24：「好吧费用这里我不反对，但我还是期望正确的能被解析的语句是不应该受到太大影响的」；
    读得对的语句的优化即第 13 节的比较，Fable agent 2026-12-24 定，作者 2026-12-25 准许写入。）
104. 默认在交互模式之外不报没标的结构的 warning（批构建、控制台）：读通的语句在没在编辑器里打开过的 theory 里要显式打开选项才有；
    被拒绝的语句的报错处处带那段文字（9.5）。
105. 没标的结构的判断只看一条语句：concept 事实在上下文里、或读法不准写 mark 的地方不报（9.5）。结构标了、mark 点的 concept 没有这个名字的一种见第 129 条。
106. 一段有歧义的文本的 parse tree 全部检查失败时，没有没标的结构的 warning，报错后面也不接（那些检查是试读，9.1）。
107. 在可见的上下文里检查同一条语句两次的命令报两次 warning（与第 82 条一同数）；包里的回退读法（`concept_type.ML` 的 `read_given` 的 `misfit`、`lifted`，
    `concept_instance` 的 `says_nothing`）也算。包里的回退读法先被拒绝、再读通时，报错里与 warning 里可能各说一次。
108. 两个没标的结构各报同样的符号或名字（判断不替用户挑）：同一个类型的两个；类型不同、而那一处单独标上哪一个都读得通的也是，
     如整条命题的位置上没有操作数的实例名（5.10）：`wp1 A ⟹ wp1 A2 ⟹ wsame`（`A :: 'a wp1`、`A2 :: 'b wp1`）报 `A` 与 `A2` 的 `wsame`。
     每一项说的是指它时的写法，照其中一项写（标上那一个，或写 `wsame⇘wp1 A2⇙`）读成它的；
     两个都标上时，类型相同的读成先写的（第 56 条），类型不同的报 12.2 的歧义（如 5.10 的那一段），照报错写。
     一个已标、另一个没标、那一处读成已标的那个时不说（9.5），这两种情形都是。
     被别的原因拒绝的语句的报错后面也接，那里它仍然属实。
     （类型不同的两个：2026-12-28 量过，`concept_D_open_items_2026-12-15/wrap_probe3/results.txt`；Fable agent 同日接受，
     `concept_D_open_items_2026-12-15/fable/wrapped_followups.md`。）
109. 打开 coercion 时，没标的结构的每个候选处都只经 coercion 才读成 `K` 的，判断仍给这一项，虽然 9.5 不算这种处、标上也不改读法：
    `R :: int smon` 没标、`n m :: nat` 时，`smon R ⟹ n * m = m * n` 报 `R` 的 `*`；再加一处什么都读不成的就不报（第 13 节的比较去掉它）。
    改它要把比较挪到"全部按 `K` 试读"之前，忘了 mark 的语句就要多读一两遍，没有做。
    （Fable agent 2026-12-24，`concept_D_open_items_2026-12-15/fable/unmarked_judgment_comparison.md` 第 3、7 节；测试在 Marks_Test；作者 2026-12-25 准许写入。）
110. 检查读通之后包才拒绝的 header 子句（类型变量定不下来或多出来），编辑器里说两次：检查的 warning（带 `⌂`）与包的报错后面的文字
    （不带 `⌂`，照判断的次序）；判断在这条语句上跑两次。批构建里只有报错后面的一次；TAT 把两个选项都关了，一次也没有（9.5）。
    别的在检查读通之后的拒绝报错后面不接：TAT 自己的"变量未声明 / 未使用"，TAT 在那里自己调判断。
111. 调用方在可见的上下文里拿检查来试（`try (Syntax.check_terms ctxt)`），每次失败判一次、文字被丢掉；试读照 9.1 设成不可见就不判。
    打开报错的选项的调用方，被拒绝的语句若再自己调判断，就判两次（Isabelle 的检查一次，自己的调用一次）；TAT 把这个选项关了（9.5），只判它自己调的一次。
    （第 110、111 条：Fable agent 2026-12-26，`concept_D_open_items_2026-12-15/fable/hint_on_error.md` 第 5、11 节；作者同日准许写入。）
112. 整条命题的位置上，两条 implicit structure 给出的结构的类型不同、而包了之后类型相同的实例名（没有操作数的，或操作数的类型不随结构的类型变的；
     concept 不同而操作数的类型相同的也是），不带结构、名字上也不写类型时报歧义（5.10、12.2）：操作数上没有类型可标，
     要在名字上写实例自己的类型（`(wsame :: 'b wp1)`）、写结构（`wsame⇘A2⇙`）或照抄候选行；报错只说照抄，不提前两种。
     候选行里结构的变量被内层同名的 binder 遮住时那一行读不回，末行不换。
    （第 112 条：Fable agent 2026-12-27 定这件事时接受，`concept_D_open_items_2026-12-15/fable/wrapped_no_operand.md`；
    作者 2026-12-27 06:57:31 UTC「准许这两件」准许写入。）
113. 一批的每个项是一条单独的语句时，没标的结构的判断每条先单独判；有结果、而这一批不止一条语句时，
    把结果里报出的各处写上结构、各条事实都标上，整批再试读一遍，读通才报（9.5）。
    不误报：报出的每一处在整批里读成那个结构的并且类型对得上。代价：
    - 少报：单独判没有结果的语句不再问整批，整批一起判会报而单独判不报的那一种就没有了。
      例：`smon` 的块里 `inductive up for T :: "nat smon" where "up T (Suc 0)" | "smon T ⟹ up T n ⟹ up T (n * n)"`。
      整批里 `n` 由第一条 clause 定成 `nat`，`n * n` 是 `nat` 的 `times`，标上 `T` 就读成 `T` 的，整批一起判报 `T` 的 `*`；
      单看第二条，`up` 的类型还没定，块的结构读得了 `n * n`，没有结果，不报。同一条命令写在块外照报。
      出路：给谓词写上类型（`up :: "nat smon ⇒ nat ⇒ bool"`）。
    - 少报：整批的那一遍读不通时，这一遍写上的各项都不报。
      同一批里别的语句读不通（它有别的错，或它的事实标上后被拒）时如此，整批一起判时本来也如此：
      一条 clause 有别的错的 `inductive`，其余 clause 忘了的 mark 不接在报错后面，改掉那个错之后才有。
      有一项在整批里对不上时也如此，同一遍里别的语句对得上的项跟着不报。
      例：`inductive up for S :: "'a smon" where "up S (Suc 0)" | "smon S ⟹ up S n ⟹ up S (n * n)"`：`n` 由第一条 clause 定成 `nat`，`n * n` 读得对；
      单看第二条，`n * n` 读成 `S` 的也对得上，有结果；整批的那一遍对不上，不报（只单独判时这里误报）。
      这条命令别的 clause 若真忘了 mark，也不报；给谓词写上类型（`up :: "'a smon ⇒ nat ⇒ bool"`）之后第二条单独判就没有结果，别的照报。
    - 少报：第 13 节的比较按条做：单独判的语句标上后读法不变、没有没定的出现处，就不逐处试读，不管同一批里别的语句如何。
      比整批一起判少的只是标上也不改读法的那一处给的项，9.5 本来不算它（与第 109 条同类）。
    - 时间：各条单独判都没有结果的一批每条各付一次，不随条数多付；读得对的语句除下面一种外都在此列。
      有结果的一批另读整批一遍（一条语句有几项结果时几遍），也不随条数多付。
      读得对的语句里只有一种付这一遍：单独判有结果、整批里对不上的，即上面 `up` 的例（第 13 节的表里"读得对，不报"的第三行）。
      100 条 clause 时判断最多约半秒（谓词没写类型、每条都忘了 mark），整条命令约 1.2 秒（第 13 节）。
    TAT 的 Inductive 的每条规则、concept 的每条假设由 TAT 在各自的上下文里各判一次，不经整批的这一遍：
    TAT 的字段检查要求每个常量写出类型、拒绝 agent 给的类型里的 `_`，于是一条规则不给另一条定类型，单独读与整条命令里读得一样，
    逐条判不会误报（TAT 4f55de8；TAT 的 `ai-artifacts/review/no_dummy_type_2026-12-28/decision.md` 第 6 节）。
    （每条单独判：Fable agent 2026-12-28 定，`concept_D_open_items_2026-12-15/fable/judgment_batch_cost.md`；
    作者 2026-12-28「少报问题不大，但误报就不是很好了」；整批再读一遍：Fable agent 同日定，同目录 `judgment_batch_no_false.md` 第 10 节；
    作者 2026-12-28 07:36:53 UTC「准许写进设计 D 并提交推送」准许写入。）
114. 符号列表里每个借用的 stock 符号多一行（有 n ≥ 2 个 original constant 的多 n + 1 行；8.7）：
     交互模式下每张自动印出的列表、TAT 的 `concept_syntax` 的答复与 AoA 每个 agent 的 system prompt 都随之变长（量过的一张 35 行变 38 行，第 13 节）。
     名字的 `inv⇩∅` 不列：要写 Isabelle 的那个常量，照列表里那一行的长名写。
    （第 114 条：Fable agent 2026-12-28 定这件事时接受，出处同 8.7；作者 2026-12-28 08:19:04 UTC「3. 接受」。）
115. 整条命题的位置上，照 5.10 包着的候选与没包着的候选之间照 5.6 的先后，不出声（5.10）：
     一条 implicit structure 提供实例名 `k`、另一条提供同名而操作数类型相同的 `bool` 的名字时，分在两级的读成靠前一级的，同一级的报歧义（4.7）；Isabelle 的同名常量排最后，实例的那一条对得上时读成 `C (k as)`。
     同一个名字不在整条命题的位置上时两者类型不同，由类型分（类型未定时报 12.2 类型未定的那一段）。
     要 `bool` 的位置都算（5.10），所以 `∧`、`⟶` 等连接词底下也照此：`wp1 A` 在比 `wp6 F` 靠前的一级时 `wsub K ∧ True` 读成 `wp1 (wp1.wsub A K) ∧ True`，原先读成 `wp6.wsub F K ∧ True`。
     （扩大到连接词底下：作者 2026-12-30 16:19:11 UTC「签第 115 条扩大」，`fable/proposition_in_formula.md`。）
     要另一个的写结构（`wsub⇘F⇙ K`、`wsub⇘A⇙ K`），或在名字上写它自己的类型（`(wsub :: 'a set ⇒ bool) K`，5.10）；要 Isabelle 的常量写 `k⇩∅` 或长名。
     （2026-12-28 量过，`concept_D_open_items_2026-12-15/wrap_probe3/results.txt`；连接词底下的那一句由测试确认，Instance_Test。）
    （第 115 条：Fable agent 2026-12-28 定这件事时接受，`concept_D_open_items_2026-12-15/fable/wrapped_followups.md`；
    作者 2026-12-28 08:57:35 UTC「准许，写进设计 D 并提交推送」准许写入。）
116. 整条命题的位置上，头是 trigger shape 的 `e` 上写的类型在 stage −200 拿去对各候选没包着时自己的类型，对完用掉（5.10）：
     - 不带 coercion，不插 major view 的 projection（同 5.5 那次单独的推断）：只有经它们才对得上的类型不算对得上，同一段文本写成长名也是类型错误；
     - 报错的候选行上印的是整条命题的读法的类型（`'b set ⇒ bool`），不是名字上能写的类型：照它写在名字上是 Isabelle 的类型错误，
       报错不提实例自己的类型（`'b set ⇒ 'b group`）；12.2 的两段都不叫用户给名字标类型（一段请他标操作数，一段请他照抄），照做都读得通；
     - 写的类型不是任何读成 concept fact 的候选自己的类型时这一步不做，这个出现处照普通的出现处读；
     - mark 后面的 `e`：对得上的候选里没有读成 concept fact 的，报 "must be a concept fact"；头只有一个候选、已当场代入时是写出来的 `C (e :: T)` 的 Isabelle 的类型错误。
    （第 116 条：Fable agent 2026-12-28 定这件事时接受，`concept_D_open_items_2026-12-15/fable/typed_short_name.md`；
    作者 2026-12-28 10:33:38 UTC「准许」准许写入。）
117. 读搜索的 term pattern（5.11）。它读不到的各种意思，作者在 search 的方案第 3.2 节签（2026-12-22）；D 区这一侧另有：
     - 时间：一个出现处的类型排除掉的候选，每种类型多一次检查，与一次普通的检查一样大（search 一侧 2026-12-22 量过 0.22 至 0.40 ms）；
       只在开着 coercion、或候选在操作数上、结果上的类型里有 concept 的类型时做。
       有 T 棵 parse tree 的文本，Pure 照常各检查一次；只有一棵读得出时这个函数只再检查那一棵，否则各再检查一次。数字在 search 的方案第 9 节里签。
       出现处多、类型都没写的文本比线性涨得快（5.11），100 个出现处约 32 ms，照前 20 个的速度是 14 ms。
     - implicit form 的出现处"没有候选对得上"时只印首行，不列各个 concept 的意思（12.2）。
     - `case` 子句的 pattern 里没有 original constant 的符号报 12.2 的"没有写结构、没有任何候选"那一句；那句请用户写结构，
       在这个读法里写了结构也读不成 constructor（写出的结构留下 placeholder，`case` 照旧报错）；照常读时写明结构的类型就读得出
       （`a ⊕⇘?G :: ?'b monoid⇙ b` 在所有块外读成 `Nd a b`，search 一侧 2026-12-29 量过，`contrib/Semantic_Embedding/ai-artifacts/fable_case_constructor_2026-12-29/`）。
     - 在 parse translation 里单独检查片段的工具（5.11 第 9 条）照检查过的片段算出来的东西对着 placeholder 算：Simpl 的随运算而定的 guard 不造，
       那个意思的定理只有照常读的那一遍读得到。
     - 这种工具既留 parse 出的片段、又放进检查过的片段时，一个写出来的出现处是两个 placeholder，各自选。
     - 一段文本的 parse tree 多于十棵时，交回的项里变量的 indexname 里的数随调度而变；结果在变量改名之下不变。
     - 片段被单独 parse、自己有歧义而恰有一棵读得出，整条文本也有几棵读得出时，结果里混着只读了这个片段的结果。
     - 原样放回检查过的片段的工具（Clean）：片段里 placeholder 的类型还开着的类型变量只带 base sort，不带照常读时定下的常量的 class；
       所在的位置要那个 class 时这个读法报 Isabelle 的类型错误，这条 pattern 只有照常读的那一遍读得到。写上操作数的类型可免。
    （第 117 条：Fable agent 2026-12-28 定这件事时接受，`concept_D_open_items_2026-12-15/fable/search_reader_rev11.md`；
    作者 2026-12-29 09:08:07 UTC「接受第 117 条」。
    2026-12-29 加的五点：Fable agent 2026-12-29 定，`fable/parse_translation_record.md`；另一个 Fable agent 同日受作者委托判（`fable/parse_translation_costs.md`）：
    讲 guard、讲两个 placeholder、讲 sort 的三点自然，照原样接受；讲片段有歧义的一点不用作者定，照原样接受。
    作者 13:34:25 UTC 接受讲 indexname 的一点；13:40:45 UTC 讲 sort 的一点「如果 Fable 的结果没有意见的话我就接受了」；14:23:01 UTC「签第 1、2 点」（讲 guard、讲两个 placeholder 的两点）。）
118. 写出的结构与项的其余部分一样印，只印读入当场定下的写法（8.4）：
     - 块外，结构是 view 或实例时印出套在一起的下标（`a +⇘R⇘M⇙⇙ b`、`twice⇘sub⇘G⇙ K⇙ x`），不再印 `a +⇘module.R M⇙ b`；两种写法读入都接受。
     - 同一个子项在下标里与下标外的印法可以不同：借用了 stock 符号的块里与 mark 下，已知的类型定不下候选时（5.3 (d)）下标里的 `n + 1` 印成 `n +⇩∅ 1`；
       Isabelle 在此处也读成常量的名字（`sub`）在下标里印成 `sub⇘𝒮⇙ H`；只有一个候选、却丢掉或重复操作数的 entry 在下标里照 stock 印。
     - 时间：每个印成带下标的写法的运算多走一遍它的结构，只走选中的那个写法的，每处一次；结构是变量时只多一次判断，
       里面每个有 printing table 的行匹配的运算照一个运算算。
       2026-12-30 在 cslh19 上量过（单线程，不含 GC 的 CPU 时间，8 轮取最小；`concept_D_open_items_2026-12-15/print_timing/`）：
       下标里每折回一个名字或运算多 31 至 42 µs，顶层多折回一个运算约 45 µs；套一、二、三层分别多 32、65、93 µs；
       同一个项里 10 处与 50 处时每处 99、108 µs（改之前 59、70 µs）；下标里没有可折回的项改前改后一样。
       这些数在 contrib/concept 1121995（名字的产生式同一份文法只问一次）之前量；之后下标里每折回一个名字多约 8 µs（"读入与打印的时间"末一条）。
     - 类型不由它的变量的类型定下的结构（8.4）上，按类型读的候选在读入单独推断出的类型上不止一个的符号或名字印成 `k⇘C K⇙`，
       出现处的类型本来挑得出的也是（`half⇘natm (pw n)⇙ m`，`m :: nat`；原先印 `half⇘pw n⇙ m`）；
       同一个结构上 owner concept 自己的符号与名字照旧印 `k⇘K⇙`，两种写法并排出现。
       单独推断出的类型只是一个类型变量的结构（`undefined`）上一律印 `k⇘C K⇙`，只有一个 owner concept 有这个符号或名字时也是。
     - 这一条的时间：按类型读的 `k⇘K⇙` 每个多一次判断（从 `K` 的头走到定它类型的变量，每个常量查一次类型推断给它的类型；`K` 是变量时不查）；
       类型不由变量的类型定下的结构在一次打印里多一次对 `K` 的类型推断，每个符号或名字多一次取候选（结论按结构与符号或名字记下）。
       2026-12-30 在 cslh19 上量过（单线程；`print_timing/results_rop3.txt`，基准 `results_rop_base.txt`）：类型由变量定下的结构多不到 1 µs；
       `ec n` 上一处由 36.4 µs 到 55.0 µs，一个项里 50 处由 1372 µs 到 1420 µs。
       作者签时看的是先前的一版（一处 63.0 µs，50 处 2079 µs）；之后按结构与符号或名字记下结论，降到上面的数。
    （第 118 条：Fable agent 2026-12-29 定这件事时接受，`concept_D_open_items_2026-12-15/fable/subscript_names.md`；
    作者 2026-12-30 04:59:24 UTC 逐点「接受」。Fable 另列的一点（定理里的 `?G` 上印出的 `sub⇘?G⇙` 读回去要标 `?G` 的类型）在 8.1 的前提之内，不算代价：
    作者同日 04:19:59 UTC「我们可以假设 free or schematic variables 总是有 for clause 给类型信息的」。
    后加的两点（类型不由变量定下的结构）：Fable agent 2026-12-30 定这件事时接受，`fable/result_only_polymorphism.md`；作者 2026-12-30 08:33:59 UTC「签」。）
119. 符号列表末尾的 term abbreviation（8.7）：
     - 只列块给的、此处仍绑着的。语句自己的与 `context` 的 `abbrevs`、证明里的 `let` 与 `(is …)` 不列；被它们重新绑过的块的那一条在那里不列，列表不说谁盖住了它。要看全部用 `print_term_bindings`。
     - 同一条在不同的上下文里印法不同：此处另有排在前面的同类型的结构时带下标（`carrier⇘𝒮⇙`）。
     - 列表的符号与名字的行不再把子项印成 `?x`；原先随上下文的 `show_term_bindings`。
     - 时间：块外、没有 term abbreviation 的块里不花；每条一次查绑定、一次比较、印一个项，与条数成正比。
       2026-12-30 在 cslh19 上量过（单线程；`print_timing/abbrevs/abbrevs_results.txt`；每条的项形如 `card {x ∈ tc. x ⊙ tu = x} = 1`）：
       整张列表在块外 0.3 µs、没有缩写的块里 19.8 µs（只有符号与名字的行）；10、50、100 条时 581、2882、5783 µs，每条 55 至 57 µs，几乎全是印那个项；挑出仍绑着的几条 100 条共 51 µs。
    （第 119 条：Fable agent 2026-12-30 定这件事时接受，`concept_D_open_items_2026-12-15/fable/abbrevs_in_list.md`；
    作者 2026-12-30 08:34:50 UTC「赞同」只列块给的，又对单列一条与带下标的两点「可以」「接受」，08:48:37 UTC「签 119 号代价」。
    Fable 原列的"每张列表多出那么多行""块里每条带 mark 的命令重印一次"两点，作者指出前者是要的功能、后者是 8.7 原有的自动打印，不算代价；
    "单列时以 `abbrevs` 开头、整张里以 `and` 开头"一点随作者定的版式（8.7）不再有。）
120. 开着 coercion 时先按合一挑候选，合一都不中时只在恰好一个候选经 coercion 对得上时选它（5.7）：
     - 经 coercion 对得上的不止一个时报错。例（`ord1`、`ord2` 各给 `≼` 一个意思，`O1 :: complex ord1`、`O2 :: real ord2` 都标了，`x y :: nat`），
       在 cslh19 上实际印出（`concept_D_open_items_2026-12-15/fit_timing/readings_concept.txt` 的 text 3）：
       ```
       Notation "≼" cannot be resolved: no candidate fits its type "nat ⇒ nat ⇒ bool"
       Candidates:
         ord1.le1 O1  : complex ⇒ complex ⇒ bool    (from "ord1 (O1::complex ord1)")
         ord2.le2 O2  : real ⇒ real ⇒ bool          (from "ord2 (O2::real ord2)")
       ```
       出路见 5.8 的"后果"：写结构、在操作数上写转换或类型、写长名（`x ≼⇘O2⇙ y` 与 `(x::nat) ≼ (r::real)` 实测读得出）。
       首行只说合一不上，不说两个都经 coercion 对得上，也不点出路。
     - 这样读出的文本，再标一个也经 coercion 对得上的结构、或新声明一条 coercion，就变成上面的报错。
     - 操作数变量的类型在哪里都没给出时，取挑选之前的类型再被转换：`u ≼ (x::nat)` 里 `u :: nat`，读成 `ord2.le2 O2 (real u) (real x)`；手写 `ord2.le2 O2 u x` 时 `u :: real`。
       `u` 声明了类型时照声明。
     - 漏标的结构可能被别的结构经 coercion 不出声地读走：`N :: nat ord1` 是想用的、没标，`O1 :: 'a ord1`、`O2 :: real ord2` 标了，`x ≼ y` 读成 `O2` 的；
       今天只标 `O2` 一个时已是如此（唯一的候选当场代入）。
     - 项的最外层在每个操作数上都有写了类型的 λ 的候选（5.10 包着的候选都是；每个操作数都有 λ 的没 η 收缩的 λ 的 entry 也是），在问 `fits` 的那一步总答"对不上"（5.7），从不经 coercion 被选中。
       只有它一个候选时同样的操作数读得通（当场代入，或 placeholder 的类型就是它的类型，引擎插 coercion）；合一都不中、另有候选时：别的候选也对不上就报错，恰好一个对得上就不出声读成那一个。
       例（`st1`、`st2`、`st3` 是各自拥有类型的 concept；`lvl` 在 `st1` 里是带一个操作数的实例，`st1.lvl :: 'a st1 ⇒ int ⇒ 'a st1`，
       在 `st2`、`st3` 里是 field，`st2.lvl :: 'a st2 ⇒ real ⇒ bool`、`st3.lvl :: 'a st3 ⇒ bool ⇒ bool`；`A :: 'a st1`、`F :: 'a st2`、`F3 :: 'a st3`，`n :: nat`）：
       整条命题 `lvl n`，只标 `A` 时读成 `st1 (st1.lvl A (int n))`；标 `A` 与 `F3` 时报"没有候选对得上"那一段；标 `A` 与 `F` 时不出声读成 `st2.lvl F (real n)`。
       出路同第一点：写结构 `lvl⇘A⇙ n`、在操作数上写转换 `lvl (int n)`、写长名。
       （Fable agent 2027-01-01 定待定第 16 条时指出，`fable/pending16_fits_all_candidates.md`；另一个 Fable agent 同日复核，受作者委托定补这一行，`fable/pending16_second_look.md` 第 3 节。
       不为此让 kind 按项的样子定 λ 上写不写类型。）
     - 这类文本有多常见没有量。
     - 时间（`fit_timing/results.txt`，cslh19 单线程，不含 GC 的 CPU 时间，8 轮取最小；D 区的 node kind 还没做，量的是真引擎上的替身 kind，基准是手写常量）：
       走这条路的 1.01–1.12 倍（`x ≼ y` 171.9 µs 对 170.0 µs，`k ⊙ v = v` 255.8 对 227.8）；每处多 1–6 µs，不随处数涨；不走这条路的 1.02 倍；问一句约 0.09 µs。
    （第 120 条：只按合一挑，Fable agent 2026-12-30 受作者委托定，`concept_D_open_items_2026-12-15/fable/placeholder_operand_coercion.md`，起因是 coercion 会话的 r8 探针；
    作者 2026-12-30 10:23:10 UTC「接受代价，准许写进设计 D」。合一都不中时问 `fits`，Fable agent 2026-12-30 定，`fable/coercion_aware_reading.md`；
    作者 2026-12-31 11:05:57 UTC「接受此代价，也接受上一点」（前两点），11:09:03 UTC「好，接受并采纳」（漏标一点与规则）。）

121. 5.10 扩到每个要 `bool` 的位置：
     - 仍要写 `C e` 的位置：类型是类型变量的（`P (subgroup H)` 而 `P` 没声明、`if` 的两支）、`{(H, K). …}` 那样直接在 `case_prod` 底下的体、concept 自己的符号的操作数、`Collect subgroup`。
     - 有几棵 parse tree 的文本，可能多一棵通过类型检查，报 "Ambiguous input"（同第 62 条）。
     - 时间：没有量；实现时照 `fable/proposition_in_formula.md` 第 6 节量（不带 concept 的文本、50 与 100 个合取、inductive 50 与 100 条、打印）。
     - 写出的类型透明（5.10）：用 `[of …]`、`[where …]`、`rule_tac` 给 `bool` 变量代入裸的 structure term 是类型错误，带不带 λ、长名短名都一样
       （`exI[of "λH. sub H"]`、`[where P = "λH. sub H"]`；`rule_insts` 把变量的类型套在文本外面），要写 `C e`；`[of "λH. sub H ∧ …"]` 照连接词读。
     - 头是 bound 变量的应用的参数不算（5.10）：`G :: 'a pg` 时 `∀P :: bool ⇒ 'a pg ⇒ bool. P (psub K) G` 是 Isabelle 的类型错误；
       写 `P (pg (psub K)) G`，或把类型写在头上：`∀P. (P :: bool ⇒ 'a pg ⇒ bool) (psub K) G`。
    （第 121 条：Fable agent 2026-12-30 定这件事时接受，`concept_D_open_items_2026-12-15/fable/proposition_in_formula.md`；作者 2026-12-30 16:19:11 UTC「准许第 9 件写进设计 D 并实现」。
    末两点：Fable agent 2026-12-31 定，`fable/bool_positions_choices.md`；作者 2026-12-31 10:47:58 UTC「准许 (a)(b)(c) 写进设计 D，签 (a)(b) 的代价」。）

122. nested concept instance 的短名在常量定义之后就写进表（3.7）：
     - 两条命令的写法（`concept_instance` 之后再 `satisfies_concept_axioms`）里，短名从第一条命令结束起就在表里，那时实例还没有 concept fact；
       第二条一直不写时名字一直留着（常量本来就留着，C 区文件第 17 节第 22 条）。
     - 同一条声明里名字有两种读法：常量定义之前读的（`where`、`= t`、`if` 的命题）照声明之前的意思，之后读的（`rewrites`、`shows`、证明、`if` 上 attribute 的参数）是新实例。
       以前在后面这些地方把这个名字当变量或祖先的名字用的文本，现在读成新实例，或因类型定不下报歧义；那里的报错改印短名。
     - 时间：不花，只是一次写入挪了地方。
    （第 122 条：Fable agent 2026-12-30 定这件事时接受，`concept_D_open_items_2026-12-15/fable/nested_instance_name_timing.md`；作者 2026-12-31 11:47:03 UTC「准许并签」。）
123. template rule 的遍历里 `extract_concepts` 与 `concept_intro` 在一层上也交出定理（11.4 的例外）：
     - 时间：一条命令里，这样的实例 concept 拆两次（命令的遍历里一次、theory 上的 note 一次），在 lemma 上写 attribute 只拆一次；
       每次中位 0.25 ms，90% 在 1.24 ms 以内（别的报告里的数）；没有哪条 rule 的列表带 concept 的 attribute 时不花，计划中的库里没有。
     - 块里，concept 在这样的实例上停下或打转，提示说两遍：命令的遍历说一次（如对 `HH (m + 3)`），theory 上的 note 对导出的形式说一次
       （`HH (?m + 3) ⟹ GR (?m + 3)`）；在 theory 上只说一遍。包是否该知道导出的形式归 B3。
    （第 123 条：B2 的 JW6，`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/JW6/REPORT_fable_2026-12-31.md`；作者 2026-12-31 12:42:48 UTC「接受」，B2 的会话。）
124. 只插上 major view 的 projection 才对得上的候选交给 coercion（5.8 的后果）：关着 coercion 时，只有一个候选的写法读得通（`monoid (normal H)`，7.2 插 projection），
     多出一个不可能站在那里的候选就报"没有候选对得上"（`monoid (subgroup H)`，`subgroup` 另有一个结果为 `bool` 的 relation）。
     开着 coercion 时的其余代价同第 120 条。
    （第 124 条：作者 2026-12-31 12:48:12 UTC「好，定，准许」。）
125. 4.7 跨级的那个例外：今天读得通、改报错的，是最近一级取到一个标了 mark 的结构的其他 view 或 instance 的意思、更远一级有结构本身的意思也对得上的裸写（如环的块里标模 `M` 后标量的 `a + b`）；
     这种语句里共有的符号与名字要写下标。库里除同一级的 30 对之外没有这样的语句（migration 数过 tasks/FLT/Algebra 的 1095 条命令）。
     两个读法的值由假设或定义相等也要写：环的块里标了 `free_module S` 时写 `1⇘\<S>⇙`（`Free_Module.thy` 第 568、587 行，那两处另外也标了 `\<S>`，本来就要写）。
     没有新文案；类型还没定时先报"类型未定"那一段，两个意思同列。
     仍不出声：近的是结构本身的意思，而 mark 的结构里不含远处那个结构（第 128 条）；同一级的照第 56 条报错。（原先还有"远处也没有结构本身的意思"一种，由第 126 条改为报错。）
     时间：读得通的文字预计不变（待量 Read_Timing 的 B3 行与 100 条的 inductive）。代码约 50 行。
    （Fable agent 2026-12-31 定这件事时列的代价，`fable/view_names_and_entries_rev2.md` 第 5 节；规则作者 2026-12-31 15:15:22 UTC「好的赞同」；
    代价作者 2026-12-31 16:10:33 UTC 逐点签：「那此时的确应该显示标注，对吗？」「> 两个读法值相等也要写 赞同」「> 报错不加新文案 赞同」「> 仍然不出声的 好」「> 时间 好」。）
126. 4.7 的例外扩到远处也不是结构本身的意思：
     - 第 125 条里"远处也没有结构本身的意思时近的胜出"这一种改为报错：模的块里标模 `N :: ('r, 'n) module`，标量的 `a + b` 报歧义（4.7 例 2），今天读成 `module.R N` 的。
     - 在近的一级（语句、`context` 或证明块）再标一个标量类型相同的模之后，裸写的标量符号都要写结构，或把要用的环也标上。库里没有这样的语句（migration 的数，没有重数）。
     - 名字 `R` 仍不出声地读成近的模的 field，而这个环的符号报错。
     - 块里标一个同类型的第二个结构时，它自己的符号不出声地取代块的（它的 structure term 里含有块的结构时除外，第 128 条），它经 view 带来的符号报错。
     - 4.7 的出路"公共的放外层、局部的放语句里"对这类符号不管用；出路是写结构、把要用的环放在它的模旁边或更近处标上、只标一个模。
     - 时间：读得通的文字预计不变，每条 clause 不多做事（与第 125 条同量）。没有新文案。
    （Fable agent 2027-01-01 定，`concept_D_open_items_2026-12-15/fable/view_meanings_two_levels.md` 第 3 节；作者 2027-01-01 08:56:30 UTC「签，准许写进设计 D」。）
127. instance context 里实例与 ambient structure 是两级、4.7 的例外照用：
     - 今天读得通、改报错的：实例只经其他 view 或 instance 带来、ambient structure 在同一个类型上也有的符号裸写。
       库里是 `context module.submodule`、`context module.quotient`、`context ring.free_module` 里标量的 `+`、`*`、`0`、`1`、`-`。库里没有打开 instance context 的文本。
     - 在 concept 的块里读得通的文本，搬进它的实例的 instance context 不一定读得通：标量的 `a + b` 在 `context module` 里读得通，在 `context module.submodule` 里报错。
     - 名字 `R`、`carrier` 仍不出声地读成实例的，那个环的符号却报错（同第 126 条）。
     - 两个读法的值由实例的子句相等（`R = R`、`others = \<S>`）也要写（同第 125 条）。
     - 那里的 goal 里，实例的环的运算印出结构，今天是裸印。
     - 仍不出声：实例本身的意思胜过 ambient structure 的。`context ring.ideal` 里 `a * b` 读成 `ideal I` 自己的运算，也就是 `I` 上的加法，环的乘法写 `a *⇘\<S>⇙ b`；
       `context group.quotient` 里裸写的 `x * y` 是商群的。
     - 出路：写结构，或在语句头上、外层的 `context` 里标要用的环。时间预计不变（与第 125、126 条一起量）。没有新文案。
    （Fable agent 2027-01-01 定，`concept_D_open_items_2026-12-15/fable/instance_context_levels.md` 第 3 节；作者 2027-01-01 12:19:42 UTC「接受，准许写进设计 D」、17:06:40「好的，赞同两级」。）
128. mark 的 structure term 里含有更远的那个结构时两者不分先后（4.7 的例外（二））：
     - 今天读得通、改报错的：这样的 mark（注解除外）之下，两者在出现处的类型上都有、项又不同的符号与名字裸写。
       代数库里没有标在 subgroup、quotient 这类同类型的实例上的 mark；约 24 处 mark 的结构里含有块的结构（`monoid_ring M`、`free_module …`），
       共有的符号与名字由类型分开，或已归第 125 条（搜过，没有跑）。
     - 这样的 mark 不再能让整条语句读成实例的：ring 的块里 `structure "quotient (ideal_generated {1 + 1})" :: "'a ring" shows "1 + 1 = 0"` 报错
       （`ideal_generated` 是这个块里的 definition）。要写下标、注解，或打开 instance context。
     - 两个读法的值相等也要写（同第 125 条）：monoid 的块里标 `structure "units" :: "'a group"`（`units` 是 monoid 的 nested concept instance）后 `x * y` 报错，`x⁻¹` 读得通。
     - 第 102 条的例子里的写法改报错；`abbrevs ?h = "group (sub K) ⟦structure⟧" assumes "?h"` 唯一的用处读得通时也是。
     - 这样的范围里两者都有的运算印出来都带结构，每个约 30 至 45 µs（第 118 条量过的数）。
     - 仍不出声：标在同类型的变量上的 mark；注解的 `t` 里；instance context 里的那一对；`X` 标得比 `M` 近时；
       `M` 所含的结构在那里不是 implicit structure 时（`fixes G structure "quotient⇘G⇙ N" :: "'a group" assumes "normal N"` 的 `normal` 读成商群的）。
     - 时间：读得通的文字不多做事；每个 mark 的复合的 structure term 对每个更远的结构扫一遍。没有量，与第 56、125 至 127 条一起量。没有新文案。
    （Fable agent 2027-01-01 定，`concept_D_open_items_2026-12-15/fable/mark_containing_structure.md` 第 4 节；作者 2027-01-02 04:20:54 UTC「接受，准许写进设计 D」。）
129. 结构标了、mark 点的 concept 没有这个符号或名字时，报错后面说出来（9.5、12.2）：
     - 读通的语句在这种情形下什么都不说：名字照旧不出声地读成自由变量、常量，或同类型的另一个结构的。
     - 被拒绝的语句判得更多：先前语句里要有 concept 的常量才判，这样之后凡有不写结构的符号或名字的都多走一遍，有出现处满足条件才试读。
       没有量；被拒绝的 `inductive` 每条 clause 都付（同第 113 条）。读通的语句不受影响。
     - 少报与写出来的事实相同（第 108、113 条）：语句另有别的错时不说；两个互不为 major parent 的 refinement 各带来同一个名字时各说一次。
     - 试读是把 mark 加在给出 `K` 的那个 mark 旁边；`K` 原来标在外层、用户在语句里另标时，`K` 到更靠前的一级（4.7），读法可能与试读的不同。
     - TAT 与 AoA 暂时看不到这一种。
    （Fable agent 2027-01-01 定，`concept_D_open_items_2026-12-15/fable/mark_refinement_name.md` 第 3.1 节；作者 2027-01-02 04:30:30 UTC「接受代价」。）
130. 推断时才定下的候选丢掉一个变量仅有的出现处时，先给 clause 封闭自由变量的命令留下一个空的 `⋀`（2.4、5.7）：
     - 例：group 的块里 `definition empty_part :: "'a set" where "empty_part = {}"`，这个常量与结构无关，entry 丢掉结构。块外 `G` 没有固定过，
       `inductive` 的 clause `x ∈ empty_part⇘G⇙ ⟹ P x` 读出后留着空的 `⋀G`；placeholder 作 node kind 之前的代码把它去掉。
     - 后果：归纳规则与 `cases` 规则的这一条多一个用不到的变量，`case (a x G)` 里要多给一个名字；intro 规则不受影响。
       原版 Isabelle 里丢掉参数的 abbreviation 也一样（2027-01-02 在 Isabelle2026 的 HOL 上实测，`inductive` 与 `fun`；`concept_D_node_kind_2026-12-31/vacuous_probe/`）。
     - 只在结构没有固定、它在这条 clause 里别处都没有出现时才有；前提里有 `group G`、在块里、写了 `for G` 时都没有。
     - 要去掉它，推断之后得再加一步检查，还要记住读之前的文本。
    （Fable agent 2026-12-31 定，`concept_D_node_kind_2026-12-31/FABLE_DECISIONS.md` 的 Q3；作者 2027-01-02 07:50:27 UTC「接受，其余部分也一并准许」。）
131. 开着 coercion 时，有一种要靠 coercion 才读得通的语句被引擎最后的核对拒绝，要给变量写上类型：
     - 例：`a ⊑ (♯ y) ∧ b ⊙ y`，`a :: nat`，`b :: bool`，`y` 没写类型；`⊑` 的候选在 `nat ⇒ int ⇒ bool` 与 `bool ⇒ bool ⇒ bool` 上，
       `⊙` 的在 `bool ⇒ real ⇒ bool` 与 `nat ⇒ bool ⇒ bool` 上，`♯` 的在 `real ⇒ nat` 与 `bool ⇒ bool` 上。
       `⊑` 先在 `nat ⇒ int ⇒ bool` 上定下，随后 `♯ y` 成为 `nat`、在所选的项里面被转换，最后的类型 `nat ⇒ nat ⇒ bool` 上没有候选对得上。把常量写出来时读得通。
     - 出路：写 `(y::real)`。手工推出来的，没有跑；库里没有见过。
    （Fable agent 2027-01-01 定 5.7 那几条时带出，第二次评审的评委给出例子，`concept_D_node_kind_2026-12-31/PLAN.md` 第 6 节；作者 2027-01-02 07:50:27 UTC「接受，其余部分也一并准许」。）
132. overloaded syntax（2.6、2.7；它的设计第 8 节，那里有全部细节与量到的数）：
     - 共用一个符号的几个常量给的优先级或结合方向不同时，先来的对全部生效：照别的那个写的文本可能解析失败，或不出声地读成另一个类型对得上的项。
       例：`vec_nth` 的 `infixl "$" 90` 生效之后，`f $ n ^ 2`（`f :: 'a fps`）读成 `fps_nth f n ^ 2`，stock 读成 `fps_nth f (n ^ 2)`。信号只有声明处或 `theory` 行的 warning；出路是加括号，或写 `notation_precedence`。
     - 一个符号 displace 之后只剩一个常量也不恢复原样：读法对，读入稍慢，第 44 条的例外照旧。
     - 以保留集合里的常量或 syntax constant 为目标的产生式、命题上的产生式使符号不因共用而 displace；它们在 displace 之后才来时留在符号旁边，所以声明的先后有影响。
     - 选项在 theory 层关掉之后，import 它的 theory 里也关着，直到再打开；几个 parent 的值不同时取第一个 import 的。
     - 时间（cslh19，单线程，不含 GC 的 CPU 时间，8 轮取最小；机器不空）：读入不变（没有 displace 的 HOL 文本每条 675 µs 对 681 µs）；只有一个 parent 的 theory 开头不多花时间；
       使符号 displace 的一条 `notation` 586 µs，随后第一次 parse 重建文法约 55 ms；成为已 displace 的符号的常量的一条 364 µs；
       共用而 displace 的符号的文本打印约是 `Main` 的两倍（共用了 `#` 时列表每条 29.8 µs 对 15.7 µs）；concept 登记的符号的打印不变。
     （作者 2027-01-02：优先级 03:34:11 UTC「可以，批准」，attribute 03:59:29「可以，批准」，其余三条 04:16:42「三条都签，恢复原样不用做」，位置、名字与分两步 04:18:49「可以，批准，开始第一步」。
     第一步已实现：contrib/concept 3828d9d，concept 的树 7568207。第二步把它拆成单独的 feature，在 placeholder 作 node kind 之后，另写计划。）
133. 嵌套的 context 里用到它的变量的常量，裸写只是带上这些变量的那个（2.4）。例：`context fixes H :: "'a set" begin` 里的 `definition dH where "dH = H ∩ carrier"`：
     - 层里写 `dH H`、`dH G` 是 Isabelle 的类型错误；要换成另一个集合，写 `dH⇘\<S>⇙ G`。stock 的 locale 也一样。
     - 层里另标了同一个 concept 的结构 `K` 时，类型没有定下来的 `dH` 报 12.2 类型未定的那一段：`K` 的 `dH` 是另一个意思。
     - 层里的名字盖过 Isabelle 里同名的常量（在层里定义了 `inv`，裸写的 `inv` 就不再是 HOL 的）；直接在块里定义时两个都是候选，由类型挑。
     - 层外单写 `dH` 是一个还等着 `H` 的函数，漏写 `H` 时不一定报错（`f dH`，`f` 多态）。stock 也一样。
     - 读每个裸写的、Isabelle 也读成常量的名字时多查一次这个常量。没有量过，实现时量（第 13 节）。
     （作者 2027-01-02 09:14:32 UTC「接受，准许写进设计 D」。）
134. 几个候选在 stage −200 已知的类型上定得下时当场代入（5.3 (d)）：
     - 后来才显出的类型冲突是 Isabelle 的合一错误，说的是选中的那个项；先前 D 区列出各候选。
     - 开着 coercion，操作数的类型在 stage −200 已知、别的候选与它合得上时，要靠这个操作数上的 coercion 才对得上的那个读法不再找得到。没有确定的例子，placeholder 作 node kind 落地之后跑，丢了读法就告诉作者。
     - 下标里写出的结构含有这样的出现处、操作数有类型时，认得出它就是此处的 implicit structure，外面的符号于是按 mark 读、不按类型读（`fable/subscript_names.md` 第 4 节的例子；推出来的，没有跑）。
     - 每个有几个候选的出现处多一次判断，估计几 µs；定得下的处省去 placeholder，估计约 50 µs（第 C2 行）。没有量过。
     （作者 2027-01-02 09:13:54 UTC「全做，等 node kind 落地后再实现」。）
135. 实例的 entry 要用的结构的部分在 placeholder 的参数里站两处：结构里一处，结构之后一处（5.7）。例：`hset⇘group.sub G K⇙`，`hset` 在 `context group.sub` 里定义：
     - `K` 这段文本检查两遍。这样的下标写在另一个这样的下标的部分里时（`hset⇘group.sub G (hset⇘group.sub G H⇙)⇙`），每套一层，项的大小与检查的时间翻一倍；随 clause 的条数仍是线性的。
       时间在 node kind 的第一步提交之前量。代数库（`tasks/FLT/Algebra`，87 个 theory）里没有 instance context，所以今天没有一处这样的下标。
     - 管整条语句的 mark 写在这样一个部分里时（`hset⇘group.sub G {x. group M ⟦structure⟧}⇙`），它在 stage −200 之后站两处、定下之后剩一处，Pure 按个数对不上：
       这条语句的 mark 照旧生效，它们的位置都不报，此后说到这些 mark 的报错不带位置。
     （作者 2027-01-02 10:22:15 UTC「接受，准许写进设计 D」。）
136. 不开 coercion 时，mark 的结构里类型还不知道的一段（λ、集合描述）之中，要靠单独推断才知道属于哪个 concept 的参数不插 projection，报 Isabelle 的类型错误：
     `group (group.sub G {x. x ∈ monoid.carrier (id L)}) ⟦structure⟧`，`G L :: nat group`。同一段文本不在 mark 的结构里时读得出；开着 coercion 时也读得出（2027-01-02 量过）。
     - 缘由：这一段在 mark 处与它管的每个读法里各站一处，各标识符的位置的推断参数相同，插入 projection 的那一步把它们当成外面也用到的类型。
     - 出路：写出 projection（`group.monoid (id L)`）或类型，或打开 coercion。node kind 落地后 coercion 默认开着。
     - 去掉它要改 SPEC_v4 3.3.6 的"Shared"那一条（位置的推断参数不算），定理 2 多一个前提、要单独评审；办法写在 `FABLE_DECISIONS_3_COSTS.md` 第 4 节。
     （旧有的，2027-01-02 查出；作者同日 10:22:15 UTC「接受，准许写进设计 D」。）

## 待定

原先的第 5、6、8、11、13、14、15 条已由 Fable agent 2026-12-16 受作者委托定下（8.7、5.5 与 9.2、9.5、12.10、12.2）；
其中类型短名的部分（第 13 条的一半与第 14、15 条）随第 10 节的类型表撤销。
7. dot syntax 启用时再定的三件（9.4）：dot_syntax 怎样问到 D 区按类型读的函数；写成 dot 写法的 structure term 在类型推断之前要认出的四处；名字要不要印成 dot 写法（作者定）。
   启用 dot syntax、把 dot_syntax 放进 feature 的链里由作者下令。块里的 `record` 在自己的类型上的登记见 A 区文件待定。
10. 读入与打印的时间：指引与量法已定（第 14 节"读入与打印的时间"）；读入已在 ba78ac1 上量过、判过（2026-12-22，同处末一条与第 100 条）。
    还开着的：经 node 接口的（等 node kind）；第一个移植过来的库。
    没标的结构的判断在 header 的子句与 inductive 的各条 clause 的 check 里的时间 2026-12-28 量过、判过（第 13 节，到 100 条）。
    没标的结构的判断（9.5）2026-12-24 在第 13 节的比较之前与之后各量一次（同一套量法，`concept_D_open_items_2026-12-15/comparison_runs/timing.txt`，单位 µs）：
    没有一处读成结构的语句 5 处 1768 → 692、20 处 14447 → 1879；`G` 标了、`H` 没标 5 处 2272 → 1001、20 处 17182 → 2682；
    报 warning 的混合语句 950 → 1132；标上会改读法的两种写法 2114 → 2338、2339 → 2584；其余各行不变（第 13 节的表是之后的数）。
    符号列表的自动打印的时间（8.7）已量（2026-12-20，07af910，负载约 5，单线程，不含 GC 的 CPU 时间，8 轮取最小，
    `concept_D_open_items_2026-12-15/read_timing/list.txt`）：算一次列表，2 个符号 48 µs，22 个符号 524 至 529 µs，
    块里另有两个 mark、共 25 个符号 35 行 918 µs；theory 里多 50 个不相干的实例时 2 个符号 64 µs、22 个符号 569 µs；
    同一个上下文里读一条短命题 378 至 464 µs。只在交互模式下、每条带来新的 implicit structure 的命令花一次。
    加了 `k⇩∅` 的几行之后再量过（2026-12-28，第 13 节）：带类型自带常量的符号的列表多 3% 至 5%，其余在噪声之内。
    打印已量一次（2026-12-16，负载 4.5 至 5.8，`concept_D_open_items_2026-12-15/review/rereview/RESULTS.md`）：
    借用了符号的普通文本 1.13 至 1.15 倍，在指引之内；没有用到 concept 的文本 1.06 至 1.11 倍，改之前的代码也一样，超出指引。
    补了提前返回之后（contrib/concept 0749574）再量（2026-12-17，负载 < 2，`concept_D_open_items_2026-12-15/review/batch2/RESULTS.md`，
    同一套量法，含 GC 的经过时间，带对照）：没有用到 concept 的文本 string_of_term 1.04 倍（约 29 µs，基准约 28 µs），在指引之内；
    借用了符号的普通文本 1.17 倍（约 43 至 45 µs，基准约 37 至 39 µs），在指引之内，登记了 103 个符号时算上对照的波动贴着上限；
    比 1.13 至 1.15 高，是因为基准（folding off）自己也走了提前返回、变快了。
16. 【2027-01-01 定下】5.7 的"不问"去掉，每个候选都问 `fits`（5.7、第 14 节第 120 条）。
17. 【2027-01-01 定下】instance context 里实例的 structure term 与 ambient structure 是两级，4.7 的例外照用（4.7、第 14 节第 127 条）。
## 已知、暂未签收的代价

原先的 27 条都已由 Fable agent 2026-12-16 受作者委托定下：接受的在第 14 节第 43 至 74 条、第 79 条与第 80 条；
第 3 条、第 5 条、第 26 条与第 7 条的第三部分改了设计（8.4 的打印的翻译、2.7 每个 theory 开头的那一步、第 6 节读 header 时的类别与建好的表比较、
2.11 只对带位置的标注报）；第 12 条里"印长名"那一件随第 10 节的类型表撤销。
第 5 条与第 26 条要的两句文字作者 2026-12-16 批（12.5、12.3）。

`(is ?X)`（4.2）与写出的结构里绑定了项的变量（5.1）带来的八项代价均已接受，见第 14 节第 86 至 93 条
（`fable/structure_is.md` 第 6 节、`fable/bound_structure.md` 第 4 节）。
