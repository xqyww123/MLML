# concept：notation 与 mark（D 区）设计

本文件只写 D 区现在的设计：符号（mixfix 给的）与名字类 key 的写法、读法、印法；mark 与 implicit structure；带下标的写法与 ∅ index；
与 Isabelle 原有的 indexed syntax 的兼容；major chain 的 view 的自动插入与 composite name；块里声明的类型的短名；
concept 的登记在局部上下文里不生效时的 warning 与报错；用户可见的文案。

词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准；本文件自己用的词在第 1 节。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
已定而还没有实现的部分在文末"还没有实现的部分"一节。
维护：concept D（第 10 节与类型短名的那一位、第 11 节与 concept B1 一起）。

## 0. 范围与原则

- 不写结构的符号或名字（implicit form）指哪个结构的运算，只由三样决定：用户写出来的 mark；所在的块的结构；读 concept 的 header 时，header 里整条是 `C K` 的假设。
  块外另有 Isabelle 的默认结构，只为兼容已有的库（2.11）。
- 读 notation 不看任何 concept fact，不做 assumption destruction。activation、user-registered entailment 不给 notation，也不改变任何短名的读法；
  导入做规则的副本也不给：一个实例是不是 import site、它的 field 展开不展开，都不改变任何表（3.6）。
- 名字分两种，机制互不相干：fact 的短名只经名字空间找（lookup chain，A 区文件）；
  项一侧的名字类 key（field、类型是 concept 的 field 的名字、块里的 definition、实例名）由 D 区的表经此处的 implicit structure 找（2.4）。activation 从不打开名字空间。
- 一个 concept 的类型上，一个 key（符号连同 type pattern；名字只看名字）只有一个意思（3.7）。
- 类型一侧照类型层的设计：每个拥有类型的 concept 是自己的 type constructor，都是 type class `concept` 的实例；major parent 是 view 的常量，名字用 parent 的名字
  （`group.monoid :: 'a group ⇒ 'a monoid`）；refinement 与它的 major parent 共用类型，它的名字（`'a comm_group`）是类型缩写。
- 读入时候选之间的先后只有一种：一个位置上 implicit structure 列表的先后，类型自带的那一条排最后；没有 priority。
  例外：mark 生效之后、在它的范围之内才有的常量排在这个 mark 之前（2.4）；instance context 里挂在同一个常量上的几张实例的表按 lookup chain 试（3.5）。
  类型能分开的由类型分；类型定不下来的一律报错，从不按先后兜底。
- 打印只有一条保证（8.1）。
- dot syntax 不启用；dot 写法（`G.sub H`、`ord.le`）只是设计（9.4）。

## 1. 用词

- template：一条 mixfix 标注展开成的 grammar 的产生式。template key：它的定界符与参数的位置（区分绑定变量的槽与项的槽），不含优先级与排版。
  template registry：每个 template key 的生效的 template、original constant 的集合、被 displace 的 indexed 常量。
- notation constant：每个 template key 一个的 syntax constant，名字由 template key 单射地定出（`_infix_star`），只作产生式的目标，读入时换成 trigger shape，不是逻辑常量。
- trigger shape：parse 阶段产出、活到 stage −200 的 `Pure.concept_notation $ Abs (binder 名, dummyT, 体) $ 参数…`；
  `Pure.concept_notation :: ('a ⇒ 'b) ⇒ 'a` 是 trigger head，那个 `Abs` 是 trigger payload，它的 binder 名记着 key 名（2.2）。
- implicit form（不写结构：`x * y`、`carrier`）；explicit form（写了结构：`x *⇘G⇙ y`；名字的 `carrier⇘G⇙` 叫 the explicit form of a name）；∅ index（`k⇩∅` 里的 `⇩∅`）。
- key：key 名加 type pattern。type pattern 是 entry 的项自己的类型，即运算的完整类型（group 的 `*` 是 `'a ⇒ 'a ⇒ 'a`）；复合到一个 structure term 上时随之实例化。
  符号的 key 名是 notation constant 的名字，"同一个 key"指 key 名与 type pattern 都相同。
  名字类 key 的 key 名是不带点的短标识符，"同一个 key"只看名字；它的 type pattern 只用来按类型挑（在几个结构之间、在它与类型自带的那一条之间），不参与覆盖。
  name key table：所有 concept 用过的名字类 key 的集合（theory 的数据）。
- 上面的类型：对一个 owner concept 说，是它的 major chain 上别的 concept 的类型（对群来说是 `'a monoid`）。
- original constant：template 所 displace 的 stock 的常量（`+` 的 `Groups.plus`），一个 key 可以有几个。displace：登记 template 时撤掉指向逻辑常量的已有的产生式、换上自己的。
- 类型自带的那一条：排在此处全部 implicit structure 之后（2.4 的例外除外）的候选：符号的是 original constant；名字的是 Isabelle 在此处把这个短名读成的常量
  （Isabelle 把它读成自由变量时，名字没有这一条）。
  给用户看的文字里写 `(without a structure)`。
- entry：notation table 里的一条 `key ↦ 项`。
- 覆盖（override）：拥有类型的 concept 自己的 entry 盖住它本来会拿到的同一个 key 的 entry。改绑（rebind）：后代把继承来的 key 绑到另一个项。
  取代（supersede）：声明一个 entry 的 concept 自己把同一个 key 再绑一次。
  挡住（block）：一个 owner concept 有某个 key 名时，同名的另一些 entry 不论 pattern 都不算：
  建 C 的表时，C 的 major parent 的类型的 owner concept O 挡住第 1、2 类里从 O 的上面的类型来的（3.3 第 2 条）；
  一条 implicit structure 的几个 concept 里，owner concept 挡住 refinement 的（5.2）。C 自己的 entry 只照覆盖，按 key。
- mark：用户写出的"把 structure term `K` 按 concept `C` 读"的声明（第 4 节的各种写法）。
- implicit structure：mark 或所在的块给出的、不写下标时可用的结构；它带着 structure term、一个或几个 concept、出自哪个 mark 或哪个块。
  给用户看的文字里不说 implicit structure，说 structure。
- 块的结构：一个位置所在的 concept 的块、instance context 或正在读的 header 给出的 implicit structure
  （concept 的块与 header 里是 `(\<S>, X)`，instance context 里见 4.7 第 5 条）。"块里"指有块的结构的地方，其余是"块外"。
- 此处的 implicit structure 列表：一个位置上可用的 implicit structure 按先后排成的列表（4.7）；它后面依次是 Isabelle 的默认结构（只在块外）与类型自带的那一条。
- static notation table：每个 concept 一张（3.1）。实例的表：在自己的 instance context 里定义过东西的实例各一张（3.5）。
- 按类型读：`k⇘r⇙`（`r` 不是写成 `C K` 的）在 `r` 不是此处的 implicit structure、或那里没有 `k` 时，按 `r` 的类型的 owner concept 读（5.4）。
- 接管：读入把一个短名当 trigger shape，并且此处某个 implicit structure 的候选排在 Isabelle 的读法之前（8.4 第 4 步）。
- placeholder：stage −200 当场定不下的出现处放进项里的 schematic 变量；只有一个候选、而这个候选丢掉、重复或拆开了写出来的一段时也放。
  placeholder table：记它的候选，只活在一次检查里；每个 placeholder 是 deferred node 接口的一个 node，由 node kind 回答（5.7）。
  （这里的 node 是类型推断那一侧的词，与 view 的 node 无关。）
- deferred node：类型推断里先不定意思的一处子项；推断中途按类型去问登记它的一方给的回答者（node kind），
  node kind 答"定下（一个项）""细化（一个类型）""等"。这个接口是 feature coercion 加进 Pure 的通用接口，不认识 concept（5.7、9.2）。
- Isabelle 的 coercion：HOL 的 coercion，`coercion_enabled` 打开时在 stage −100 跑。
  feature coercion：给 Pure 加 deferred node 接口、修好 Isabelle 的 coercion 的那个 feature。
- printing table：打印时认出"这个运算能折回哪个 key"的行，由表算出，不是 theory 的数据（8.3）。
- build position：一个 concept 自己声明的 entry 上记的整数；它定一张表之内 entry 的先后（打印用），不带参数的 nested concept instance 的名字的 build position
  另定第 5 类并入的先后；读入时从不拿它给候选排先后。
- 不带参数的 nested concept instance：除 ambient structure 外没有参数的（C 区文件把 ambient structure 算作第一个参数），如 `opp`；
  带参数的如 `sub H`。
- composite name：两个及以上直接套着的 major parent 的 view 的一个名字（`group.semigroup G`，7.3）。
- `show_concepts`：session `Concept` 的配置选项（8.6）。符号列表：`print_concept_notations` 与交互模式下自动印出的列表（8.7）。
- type world 的 notation table：块里声明的类型的短名的表（第 10 节）。它的 key 是类型的短名（不带 type pattern）；第 10 节说"key"时指这种。

## 2. 写法

### 2.1 template、key 与 notation constant

- 每个 template 的 parse translation 产出 trigger shape；binder 的 template 每个绑定变量一层。它与这个 template 的产生式在同一次语法的扩展里加进去。
- 一个 theory 里一个 template key 只有一个生效的 template（2.7）。symbol key 的 key 名只由 template key 定，不随 mixfix 的种类、优先级、排版变：
  `infix "*"`、`infixl "*"`、`infixr "*"` 都是 `_infix_star`。
- 名字里的形状词：槽、定界符、槽是 `_infix_…`；定界符、槽是 `_prefix_…`；槽、定界符是 `_postfix_…`；单个定界符是 `_const_…`；
  定界符、绑定变量的槽、`.`、项的槽是 `_binder_…`；其余是 `_mixfix_…`。arity 不同就是不同的 key（前缀 `-` 与中缀 `-` 不相撞）。
- 一个 template 存成 Pure 从它的标注展开出的那条产生式本身，放成 D 区固定的样子（左边 `logic`，项的槽 `logic`，绑定变量的槽 `idts`，目标是这个 key 的 notation constant）；
  key、优先级、排版都从它读出；两个 template 相同就是这些值相等。
- 被 displace 的 key 的生效的 template 就是被 displace 的那条产生式本身，排版在内：field `le (infix "≤" 50)` 印出来带 HOL 在 `≤` 前的断行。

### 2.2 trigger shape

- trigger payload 的体是 `Bound 0`（implicit form）、一个专用的常量（`k⇩∅`），或用户写的 structure term（explicit form）。
  只在打印里还有一种：另一个专用的常量作用到一个 original constant，印这个常量的名字（8.4）。
- 裸写的名字、Isabelle 在 parse 时把它读成自由变量的：payload 的体是 `Bound 0` 作用到那个自由变量；它仍是 implicit form（2.4）。
- 只有 trigger head 是逻辑常量。符号与名字用同一种形状。
- trigger payload 的 binder 名由 key 名单射地定出，从不是变量名：符号的就是 key 名（notation constant 的名字，以 `_` 开头）；
  名字类 key 的是 `_name_` 接 key 名（`gcar` 的是 `_name_gcar`）。读 trigger shape 时从 binder 名取回 key 名。
- payload 的 `Abs` 不绑定用户写的变量。在 parse 与 check 之间把 binder 名当变量名的代码（HOL 的 `rewrite`，9.1）因此不把它当成用户写的 binder；
  用户写的 binder 与名字类 key 同名（`λgcar. …`）时仍是普通的 binder。
  （这两条：Fable agent 2026-12-16 受作者委托定。）
- 位置的约束包在 trigger head 与 payload 外面、参数在它外面；它一直留着，语句的类型推断读它，类型显示与 hover 照常。
- entity markup 在整次检查的各个 stage 都成功之后才报，不在试读的中途报。

### 2.3 三种写法

- session `Concept` 声明自己的非终结符，三条产生式：空、`⇘_⇙`、`⇩∅`；它插在每个 template 的第一个定界符之后，所以每个 template（与它的 section）都有三种写法。
  下标的槽接受任意项。
- `k⇘C K⇙`：下标里写 concept 谓词作用到 structure term，把 `K` 按 `C` 读，只管这一个符号。例：`x ⊑⇘div_monoid M⇙ y`。
- `k⇩∅`：只读成 `k` 的类型自带的那一条，不看任何 implicit structure、块的结构、默认结构与实例的表。没有空下标 `k⇘⇙` 这种写法。
  theory `Concept` 登记输入的缩写 `=_{}`。打印也用 `k⇩∅`。
- `⇩∅` 不保留、也不禁止别的 notation 用；库把 `k⇘`、`k⇩` 或 `k⇩∅` 粘成一个定界符时，用户在那里写的 `k⇘K⇙`、`k⇩∅` 被切成库的定界符：照库的记号读或报 parse 的错误；打印避开这种情形（8.4；第 14 节第 43 条）。
- Isabelle 自己的 `\<index>` 非终结符照旧留着（2.11）。

### 2.4 名字类 key

- 名字类 key：field 名、类型是 concept 的 field 的名字、块里的 definition 与 abbreviation 的名字（含包生成的常量）、nested concept instance 的名字、
  instance context 里 definition 的名字。都不带点；带点的写法归 dot syntax 与常量的解析（`ord.le` 是两步）。entry 的项可以是 λ。
- 块里与 instance context 里的 `record`（`localized_record`）：字段的 selector 是名字类 key，它的 mixfix 是 concept 的 notation，与块里的 definition 一样；
  更新函数、`more`、`make`、`fields`、`extend`、`truncate` 不是，在块里也写长名（`C.px_update`、`C.p.make`）。
  record 语法（`⦇px = 1⦈`、`r⦇px := 1⦈`、`⦇px :: nat⦈`）里裸写的字段名照上下文带的 implicit structure 读，同一个项里写的 mark 不算（同 10.6 的 record 类型语法）：
  候选里第一个是字段的就是它，没有时照 stock；只在裸名读得回这个字段时印成裸名。长名的写法处处照旧。
  （Fable agent 2026-12-16 受作者委托定。）
- 裸写的短名在 name key table 里、不是固定的变量、不带点时，在读入把名字变成项的那一步里（在 stock 的查找与报告之前）由一个钩子变成 trigger shape。
  field、view 的 qualifier、块里的 definition、instance context 里的 definition 的短名不登记成局部的 abbreviation（不像 locale 那样），
  一律经名字类 key 的 trigger shape 读出；带限定的名字照字面读。
- 名字的类型自带的那一条是 Isabelle 在此处把这个短名读成的常量（读成自由变量时没有这一条；stage −200 当场问），排在此处全部 implicit structure 之后；登记 key 时不存。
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
- 实例名是名字类 key：`sub ↦ group.sub \<S>` 在实例定义时就进它所在的 concept 的 static notation table，不论它是不是 import site。
  块外裸写 `sub H` 要有提供 `sub` 的 implicit structure，否则写 `sub⇘G⇙ H` 或 `group.sub G H`；
  没有 implicit structure 提供而裸写时，`sub` 照上一条是 Isabelle 读出的自由变量（TAT 给 notice，9.5）。
- field 只经它的结构用：作函数值写 `λK. carrier⇘K⇙`；不支持 HOL-Algebra 式的 `carrier K`
  （import 了 HOL-Algebra、又没有 implicit structure 提供时，裸写的 `carrier K` 读成 HOL-Algebra 的 selector）。

### 2.5 名字的 explicit form 与 ∅ index

- 每个名字类 key 都有 explicit form `carrier⇘K⇙`，可以嵌套，读法与符号的 explicit form 相同（5.3）。
- 文法：bundle `concept_name_subscript_syntax`（默认打开）里的一条普通的 `syntax` 声明；不改 Pure。
- `⇘` 前的标识符不是名字类 key 时报错（12.2），不转去别的读法；带限定的名字写在 `⇘` 前是语法错误。
- `inv⇩∅` 是同一个 bundle 里的两条产生式，读法与 `CONST inv` 完全相同；同名的变量不影响它；它不产出 trigger shape，不用于打印。
- 名字带下标的产生式与 AFP 里七个库的记号重叠（`Q0_Metatheory` 的 `_FVar`、`Regular_Algebras` 的 `Rep_boffa_mon`、`CauchySchwarz` 的 `ith`；
  经别的文法间接重叠的 `Earley`、`HOL_in_HOL_Deep`、`Grothendieck_Schemes`；`Nominal_Myhill_Nerode` 的 indexed 模板）：
  同时导入时 `x⇘i⇙` 有两棵语法树，concept 的那棵因 `x` 不是名字类 key 而报错，读法不变；Isabelle 印歧义的 warning，parse 变慢；
  退路是 `unbundle no concept_name_subscript_syntax`，它过不了 theory 合并（2.7）。
  import 了 HOL_in_HOL_Deep 或 Q0 之后 `⇙.` 是一个 token，`∀x∈carrier⇘K⇙. P x` 是语法错误（在点前加空格可以绕开；第 14 节第 43 条）。
- HOL-Algebra 的带 `\<index>` 的记号与名字的 explicit form 不重叠：它的模板里下标都紧跟一个定界符，字母的定界符（`inv`、`polynomial`）是关键字，不是 `id`。
  同时导入 HOL-Algebra 带这种记号的 20 个 theory 时，文法里在 `⇘` 前取一个参数的产生式只有名字的 explicit form 那一条；
  HOL-Algebra 的 `inv⇘G⇙ x`、`x ⊗⇘G⇙ y`、`polynomial⇘R⇙ K` 等都只有一棵 parse tree，即 HOL-Algebra 的那一棵
  （concept 的名字 `inv` 在那里写不出，2.11）。

### 2.6 displace 与拒绝

- 登记一个 template：先查 template registry；有这个 key 且 template 相同，直接用；有而不同，照 2.7。
  registry 里没有这个 key 时，才在文法里找这个 key 的已有的产生式；另行声明的 section 也找。
- 目标是保留集合之外的逻辑常量：displace，撤掉产生式，这些常量进这个 key 的 original constant 的集合。
  用户不能声明类型自带的那一条。没有 original constant 的 template（`⊗`）没有类型自带的那一条。
- 目标是 indexed 的逻辑常量（HOL-Algebra 的 `.≠` 那样的 abbreviation 也算）：也 displace；它的常量不进 original constant 的集合，记在 registry 里（常量、key）：
  不写下标时作用到 Isabelle 的默认结构上作候选，写了 `k⇘X⇙` 时作用到 `X` 上（2.11）；`k⇩∅` 不看它们。
  它的 parse rule 与 print rule 只在文法里剩下的产生式都不带来它时才撤。
- 目标是 syntax constant（λ、case、binder 等）或保留集合里的常量（Pure 自己的 `_`、`⟹`、`⋀`、`≡` 等）：拒绝，报 12.2 的 reserved 那一句。
  HOL 的 if-then-else 不在保留集合里。
- 撤产生式用 Pure 的一个通用的函数（9.1）。
- 只有这个 key 的产生式被 displace；`≥`、`>`、ASCII 的 `<=` 等别的输入写法不随之 displace
  （它们读成 Isabelle 的：order 的 concept 的块里 `'a` 上的 `y ≥ x` 是类型错误，class `ord` 的类型上悄悄读成 Isabelle 的序，除非它也声明 `≥`）；
  `∀x≤y. P`、`∃x<y. P` 一类也不随之 displace（第 14 节第 45 条）。
- 一个符号被 displace 之后，按原常量的名字认参数的库的翻译失效（Compressed_Oracles 的 `[n⇩m]` 里的 `0`、`1`、前缀的 `-`、HOL Hoare 的 `VAR {z = t}` 里的 `=`、
  Simpl 的 `#`、`{}`、`!`；`translations` 规则同理），只在这个符号真被 displace、且同一个 theory 用到那个工具时发生（第 14 节第 44 条；打印一侧见 8.4）。

### 2.7 一个 template key 只有一个生效的 template；theory 合并

- 生效的是最先登记的：一个 theory 及其祖先里最先登记的；被 displace 的 stock 的 notation 与被 displace 的 indexed 产生式在登记时算最先登记的（只是登记时的规则）。
  theory 合并时，是第一个在 registry 里带有这个 key 的 import 的。
- 一条声明的标注与生效的 template 不同时（field 的 mixfix、块里的 `notation`、块里含 `(in C)` 的 definition 与 abbreviation 的 mixfix、后来的或不相干的 concept 的 field）：
  这个运算照样得到这个符号，按生效的 template 读与印，不加新的产生式；优先级或结合方向不同时在这条命令上印 12.5 的"声明时的那一种" warning
  （批构建与交互模式都印），只是排版不同不印。
- Isabelle 合并文法取并集，所以每个 theory 开头、合并 import 之后、parse 这个 theory 的任何文本之前，
  对"某个 parent 的 registry 里的那一项与合并后的不同"的 template key，把被 displace 的与不生效的产生式再撤一遍，并在 `theory` 那一行印 12.5 的"theory 合并时的那一种" warning
  （没有 `⌂`；只在优先级或结合方向不同时印）。这个 theory 已经整理过时立刻返回。
- 同一步里，文法里凡是 template key 已登记、目标是保留集合之外的逻辑常量的产生式都被 displace，不论它从哪里来
  （registry 里没有这个 key 的 import；某个 import 在登记之后才声明的 notation）：
  indexed 的记作被 displace 的 indexed 常量（2.11）；不带 index 的，它的常量进这个 key 的 original constant 的集合，与登记时找到的一样。
  它成不了生效的 template；优先级或结合方向不同时印合并时的那一种 warning 的变体，库的标注照原样印（indexed 的带 `\<index>`）。
  （Fable agent 2026-12-16 受作者委托定未签代价第 5 条时定；那句 warning 用在不带 `\<index>` 的 stock notation 上，作者 2026-12-16 批。）
- 在已有这个 key 的 theory 里才声明的同形状的 stock notation（新写的 `notation` 与带 mixfix 的声明，theory 中途的 `unbundle`），
  到这个 theory 结束为止不处理；`includes`、打开的 locale、`interpret` 只加进局部上下文的，在那个上下文里不处理；
  目标是 syntax constant 的同形状的产生式从不处理。它们与 concept 的产生式并存，留 Isabelle 自己的歧义（第 14 节第 79 条），
  用户用 `no_notation`、`unbundle no`，或不写那条声明。
- 不变式（在每个 theory 开头、这一步之后成立）：被登记的 template displace 的产生式都不在文法里；indexed 常量的 rule 正是留着的产生式带来的那些；
  每个 template key 的 notation constant 只是生效的 template 的产生式的目标；生效的 template 的产生式都在文法里。
- 例：`L1` 有 `mult (infixl "⊗" 70)`，`L2` 有 `meet (infixr "⊗" 65)`，`U imports L1 L2`：
  `U` 里 lattice 的块中 `a ⊗ b ⊗ c` 是 `meet (meet a b) c`，`theory` 行有那条 warning。两个库已有的表都不改。
- 报错与 warning 里引标注时，由一个函数从产生式写出它相当的 mixfix 的值：
  优先级正好是某一种中缀的，写成 `infix`/`infixl`/`infixr ‹d› p`；binder 写成 `binder ‹d› q` 或 `binder ‹d› [p] q`；
  其余写 template 本身，一行（如 `‹_ ⊗ _› [70, 70] 70`），省掉全是 0 的优先级表与 1000 的优先级。
  所以 binder 与一般的 mixfix 印成这个等价的写法，不是用户敲的原样。已批的文案一字不变。
- `unbundle no concept_name_subscript_syntax` 过不了 theory 合并（与 stock 的 `no_notation` 一样；第 14 节第 43 条）。

### 2.8 中缀的 template 带 section

- 槽、定界符、槽的 template 另含一条 section 的产生式 `'(' ⊗_')`：`(` 与符号是两个定界符，可带下标（`(⊗⇘R⇙)`），读出来是不带参数的 trigger shape。
  所以 `(+)`、`foldr (+) xs 0` 在 `+` 被 displace 处照常读，声明了中缀 `-` 之后 `(-1)`、`(- x)` 照常读。
- original constant 另行声明的 section 随它的常量一起 displace。

### 2.9 块里的 `notation`

- 经 Pure 的一个通用的钩子：concept 的块与 instance context 里的 `notation t (mx)` 把 `t` 按块里的项读、进表
  （与块里 definition 的 mixfix 共用一个函数：登记 template、3.7 的检查、warning、进表）；别处照 stock。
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
- 类型一侧同一套（10.7）。两侧共用 Pure 的一个只观察的通用的钩子。

### 2.11 Isabelle 原有的 indexed syntax 与 `(structure)`

- import 了 `Concept` 的 theory 里，已有的库的 `\<index>` 记号与 Isabelle 的结构列表照原样：没有撞上 concept 的 template 的 indexed 产生式连同 rule 处处都在；
  结构列表照原样由用户的 `(structure)` 与 locale 的重放填，可以有几个，第一个是默认结构。这份兼容是给使用 concept 的新 theory 的。
- 撞上 concept 的 template 的 indexed 产生式（目标是逻辑常量）在登记 template 时与每个 theory 开头被 displace，只撤这个 key 的产生式与 section；它的常量仍是候选。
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
- 用户在 concept 的 template 里不能写 `\<index>` 或 `(structure)`：登记 template 时拒绝，在 Pure 检查这条标注之前。
- 这些检查经 Pure 的一个通用的钩子（在第一次收到 mixfix 声明的五处调）；变量上 `(structure)` 的归属在读命题之前定，
  经一个"这个写出的类型是不是 concept 的类型"的钩子；locale 表达式里 import 进来的 locale 的参数只做认证、不重读，重读的只有 `for` 子句
  （`locale my_group = group + fixes c` 什么都不报）。ML 的调用方与 locale 的 datatype 构造子不经这个钩子。
  同一个钩子也收到 concept 的类型上、没有命令把它当作 mark 的 `(structure)`：D 区拒绝它（4.6、12.4）。
- 没有 import `Concept` 的 theory 里一切照原样；Pure 读到写出来的 mark 时报它自己的三句（12.4）。
- 被 displace 的 indexed 常量有 printing table 的行，印成 `x ⊗ y`、`x ⊗⇘H⇙ y` 或名字。
  后果：按类型读的 placeholder 在结构那一位不带 sort `concept`，`𝟭⇘quotient N⇙` 可能"类型未定"；
  theory 合并时库的文本按 concept 的 template 的优先级读，只有那条 warning 的变体提示。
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
- entry 是 `key ↦ 项`，项以 `\<S>` 为唯一的自由变量，用 concept 的等式加 βη 规范化：
  node 的等式只用在 view 的 node 没有 source 的地方，映射的 leaf 的等式只用在类型是 concept 的 field 的 view 上（`Concept_Type.node_leaf_conv`）。
  不用实例的等式，所以 entry 里的实例的 structure term 保持写出来的样子。（目的作者 2026-11-14 批：被映射的 field 指向 major 的 field；只用这一组是 D 区自决。）
  这些等式的左边里直接套在结构变量上的都是类型是 concept 的 field 的 view，所以 3.2 的第 1、2 类复合 major chain 的 view 不产生可化之处，只做 βη。
  例：`nb` 有 field `stuff`、`plus2`，`nm` 有 field `elems`、`mul`，`mul` 带符号 `⊙`；`concept 'a nr = "'a nb" + add: "'a nm" where elems = stuff  mul = plus2`：
  nr 的块里 `x ⊙ y` 读成 `plus2 x y`，`plus2 x y` 印成 `x ⊙ y`。
  映射到 λ 项的也一样：`nrel` 的 field `rel` 带符号 `⊲`，`concept 'a nw = "'a nb" + r: "'a nrel" where rel = "λx y. plus2 x y = y"`：
  nw 的块里 `x ⊲ y` 读成 `plus2 x y = y`，`plus2 x y = y` 照 8.3 印成 `x ⊲ y`。
  mark 与下标里写出的结构照用户的文本用（5.5），不经这一步：`x ⊙⇘nr.add \<S>⇙ y` 仍是 `nm.mul (nr.add \<S>) x y`。
  每条 entry 记着它的类别与声明它的 concept；concept 自己声明的 entry 另记着身份、build position 与它取代的 entry 的集合。
- 符号的 key 是 key 名加 type pattern，pattern 不同的 entry 并存，由类型挑。
  名字按名字比，一个名字一条；只有不由命令写下的冲突（3.7）会让一张表里同一个名字有两条。类型自带的那一条不在任何表里。
- field 的 mixfix 只进表、不挂到 selector 上；所以 concept 自己的符号（`⊗`）在没有 implicit structure 提供的地方没有意思。

### 3.2 一个 concept 的 static notation table 里有什么

1. major parent P 的整张表：C 有自己的类型时复合上 `C.P \<S>`（group 的 `*` 是 `monoid.mult (group.monoid \<S>)`）；C 是 refinement 时就是 P 的表，取 header 写的类型参数。
2. header 里整条是 `D (V \<S>)` 的假设（`V` 是一串 major chain 的 view，可以为空）：D 的表复合上 `V \<S>`。
   例：comm_group 的 `cm: "comm_monoid \<S>"` 读成 `comm_monoid (group.monoid \<S>)`。
3. 类型是 concept 的 field，从左到右：它的 concept 的 static notation table 复合上 `C.q \<S>`，只并符号；名字 `q` 自己是 C 的一个名字（`q ↦ C.q \<S>`）。
4. header 里整条是 `D K`、`K` 不是 `V \<S>` 的假设，按书写的先后：D 的表复合上检查过的 `K`，只并符号。
5. C 的不带参数的 nested concept instance `x`（声明在 C 的块里或带 `(in C)`），按它的名字的 build position，先声明的在先：
   `x` 的 concept 在每一层都不算第 5 类时会有的那张表，复合上 `C.x \<S>`，只并符号。
   - 随实例的声明进表，与它的名字同时（证明之后），不另写命令。带不带条件都一样；不看它是不是 import site，不看它的 field 展开不展开。
   - 它跟着实例的名字那条 entry：那条 entry 被取代之后（3.8），旧的实例不再带来第 5 类。
   - 不取 `x` 的 concept 建好的表：`x` 可以是 C 自己的实例，也可以是 C 下面的 concept 的实例，它建好的表要用到 C 建好的表。
   - 算这张表时，每一层的第 1 至 4 类也都不带第 5 类。所以一个实例带来什么，与任何别的实例无关。
   - 第 5 类的 entry 照第 1 至 4 类传给用到 C 的表的 concept（C 的后代拿到 C 的整张表）；只是不经另一个实例再传。
   - `x` 的 concept 自己的块读的是它建好的表；两张表在某个实例填过的符号的 key 名上可以不同（第 14 节第 49 条）。
6. 自己的声明：field（名字；带 mixfix 的另给符号；只有拥有类型的 concept 有 field）、类型是 concept 的 field 的名字、
   块里的 definition 与 abbreviation（带不带 mixfix 都算，含包生成的常量）、块里的 `notation`、nested concept instance 的名字。
- 第 1、2 类说的是 `\<S>` 本身，符号与名字都带。名字只经第 1、2、6 类进来
  （第 4 类若带名字，`carrier` 会有 `'a set` 与 `'a set set` 两条；它的名字写 `carrier⇘quotient N⇙`）。
- 别的都不进表：拆出来的 fact；合取里面的（`c: "comm_monoid \<S> ∧ finite carrier"` 什么都不带）；假设里面的前提；关系 fact（`\<S>.normal N`）。
- header 的一条假设是合取、某个合取支整个是"concept 谓词作用到一个 structure term"时：照旧不给 notation，flex mode 下印 warning，strict mode 下报错，
  提示单独写成一条假设（12.3）。

### 3.3 一个 key 得到哪个 entry

1. 拥有类型的 concept 自己的 entry 覆盖它本来会拿到的同一个 key 的 entry（名字同名；符号还要 pattern 相同），只对它自己的类型。refinement 只能新增 key（3.7）。
   例：`concept 'a M = "'a group" + act :: "nat ⇒ 'a ⇒ 'a" (infixl "*" 70)`：`x * y`（`x :: 'a`）是群的运算，`n * y`（`n :: nat`）是 `act`。
2. 第 1、2 类：设 T0 是 major parent 的 structure term 的类型、O 是它的 owner concept。O 建好的表有 key 名 `k` 时，从上面的类型来的 `k` 都被挡住，不论 pattern。
   否则每个有 `k` 的第 1、2 类都贡献；项相同的算一条；项不同时都留着，用到时报歧义。第 1 类与第 2 类之间不排先后。
   - 符号：同一个 key（同一个 pattern）上项不同的两条都对得上出现处的类型时报歧义；pattern 不同的是不同的 key，照 5.6 取最具体的。
   - 名字：一张表里同一个名字的两条从不按具体程度排，一个的类型严格包含另一个时也不排；两条都对得上出现处的类型时报歧义，只有一条对得上时读那一条。
   - 例：comm_monoid 与 group 各声明 `finprod`：comm_group 的 `finprod` 是 `group.finprod \<S>`（group 是 owner concept），与声明的先后无关。
   - 例：`fg_comm_group` 的 major parent `fg_group` 与 header 假设 `comm_monoid \<S>` 各有 `rank`：用到 `rank` 时报歧义。
3. 第 3、4、5 类只补还没有的 key，先并的胜；次序是类型是 concept 的 field、说别的结构的假设、不带参数的 nested concept instance，各按自己的次序（从左到右、书写的先后、build position）。
   例：ring 的 `*` 是乘法，field `add` 的 `*` 补不进来；加法写 `x *⇘add⇙ y`，或块里另给 `+`。
   例：`assumes q1: "group (quotient N)" and q2: "group (quotient M)"`：`A * B` 读成 q1 的陪集乘法。
   concept 自己声明的 key 也算已有的，拥有类型的 concept 与 refinement 都一样：这三类说的是别的结构，`\<S>` 自己的 entry 在它们之前。
   例：refinement `rp` 的块里先声明集合上的 `⊙`，再声明 `prp`（`prp` 是 `rp` 在集合上的实例）：
   `A ⊙ B` 读 rp 自己的，实例上的写 `A ⊙⇘prp⇙ B`，不报。
4. 同一个 key 同一个项只留一条。
5. 任何合并都不印 warning；交互模式下在上下文开始带着新的 implicit structure 的命令处打印符号列表（8.7）。12.5 的两种 warning 不在此列。
6. 第 4 类的后果：块里可以同时有元素上的 `*` 与集合上的 `*`；元素的类型没被别处定下的 `x * y` 有三个候选，要写类型或 `x ∈ carrier`。
7. 被永久遮住的 entry 可以作为优化去掉；因为冲突留着的不去掉。

### 3.4 类型是 concept 的 field 的 field

- 每张表含全部祖先的 entry，所以取一个 field 的 concept 的 static notation table 就拿到它整条祖先链的符号；没有新的机制。
  例：ordered_ring 的 field `oadd` 的序写 `le⇘ord⇘oadd⇙⇙`。

### 3.5 实例的表

- 在自己的 instance context 里定义过东西（definition、abbreviation、`notation`）的实例有一张表，按需创建，
  entry 以 ambient structure 与 `for` 的变量为参数（`foo ↦ group.sub.foo ?S ?H`），它的项也照 3.1 规范化。
- 它用在形状对得上的 structure term 上（头是这个实例的常量）：按写出来、复合 view 之后的 structure term 的形状查，不看类型推断，不看任何 fact。
- 实例的表只添 key：instance context 里不能把结构的类型上已有意思的 key 绑到别的项。
  这只在实例声明时查；concept 后来声明同名的 key 时不查，撞了在用到处报歧义、写长名。
- 实例的 entry 添在这个结构原有的 entry 上（来自 mark 指名的 concept、来自 implicit structure、或按类型读），不排在前面，也不漏掉；两个不同的项是歧义。
  实例的表的 entry 从不与别的表的 entry 按具体程度排。读入与打印共用一个函数。
- 挂在同一个常量上的几张实例的表（family 里不定义常量的成员，如 `int.comm_monoid` 用 `int.monoid`）：
  在 instance context 里按这个上下文的 lookup chain（自己的在前）试，第一张有这个 key 的胜出；
  instance context 之外两张给出不同的项时，用到处报歧义，写全名。
- instance context 之外，`index` 写全名 `group.sub.index G K`、`index⇘group.sub G K⇙`，或在 `group.sub G K` 是 implicit structure 的地方裸写。

### 3.6 nested concept instance、`use_concept` 与表

- 不带参数的 nested concept instance `opp`：声明时带来第 5 类 entry（只补还没有的符号）；它的名字写 `carrier⇘opp⇙`。
  块里已经声明的符号算已有的（3.3 第 3 条）。
- 带参数的 nested concept instance `sub` 不往表里加 entry（写 `x *⇘sub H⇙ y`）；global concept instance（`int.group`）不加 entry。
- 导入不往表里加 entry（第 0 节）。
- `use_concept K: "C t"` 自己不给 notation；它的语句里写了 mark 时，mark 管这条语句、它的证明，以及它后面直到证明块结束的证明文本。

### 3.7 一个 concept 的类型上一个 key 一个意思

- 重叠：两个 entry 当作结构的函数来比（名字比结构的类型，符号比"结构的类型 ⇒ entry 的类型"），类型变量错开之后能合一。
- 一个 key 一个意思，说的是读的时候：一张建好的表（含继承来的 entry）、一次读法碰到两个意思就报歧义。
  命令写下的绑定还要守下面三条，违反的命令被拒绝（声明处的检查）；建好的表经继承或 theory 合并仍可能违反它们，见"不由命令写下的冲突"：
  1. refinement 不把它拿到的 key 绑到别的项；对符号，不声明一个在某个结构上等于或是拿到的 pattern 的实例、而项不同的 pattern（变相的覆盖）。
     怎样比：在这个 refinement 自己的结构上比；两边共用的类型参数可以取任何类型；拿到的那条 entry 自己的类型变量可以实例化；
     新 entry 自己的类型变量固定不动，类型参数也不取含有它们的类型。
     例：`'a group` 上的 refinement 声明 `*` 于 `nat ⇒ nat ⇒ nat`，拒绝；
     `'b ⇒ 'a ⇒ 'a`（标量作用）、`'a set ⇒ 'a set ⇒ 'a set`、`'b list ⇒ 'b list ⇒ 'b list` 可以。
  2. 同一个类型上的两个 concept，在 entry 重叠处不把一个 key 绑到不同的项
     （`nat monoid` 上的 refinement natm 与 `int monoid` 上的 refinement intm：`(in natm) half` 与 `(in intm) half` 并存；`(in natm) units` 对 `(in monoid) units`，拒绝）。
  3. 实例的表只添 key。
- 拥有类型的 concept 可以覆盖上面的类型来的 key，只对自己的类型。一个 key 在 concept 的类型上的意思：
  owner concept 有这个 key 名时是它的 entry，否则是 refinement 们一致的 entry。concept 之间的 entailment（`concept_entailment`，B 区文件）不在 refinement 之间产生先后。
  被覆盖的祖先的常量写 `k⇘C K⇙`（`C` 是声明它的那个祖先，如 `pow⇘monoid G⇙`）、写点名那个祖先的 mark、或写长名，打印也照此（`finprod⇘monoid G⇙`）；
  只有被同一个 concept 在后来的 theory 里取代的 entry 才要写带 theory 的全名。
- key 属于 concept，不属于类型：comm_group 自己的 key 只在 comm_group 与它的后代的块里、以及标为它们的结构上能裸写。
- D 区提供一个声明处的检查函数，A 区与 C 区的命令在每处写下一条绑定时调它
  （块里与 `(in C)` 的 definition、abbreviation，含包生成的常量；块里的 `notation`；
  nested concept instance 的名字，在定义了实例的常量之后、证明之前查，证明之后才写进表；instance context 里的同类声明）；
  违反不变式的命令被拒绝。
  - 它比三样：同一个类型上别的 concept 自己的声明；这个 refinement 拿到的 entry；会因这条声明多拿到一条、自己又声明过这个 key 的别的 refinement。
    同一个类型上不相干的另一个 concept，只是经它的 header 从别的类型拿到、自己没有声明的 entry 不比（第一样与第三样都不算它）；那样的冲突在用到处报。
    例：`cm` 是 `'a monoid` 上的 refinement、声明了 `k`；`both = "'a group" + assumes "cm (group.monoid \<S>)"`；`'a group` 上不相干的 `r2` 也声明 `k`：
    不论先后都接受，`k⇘G⇙` 报歧义。
  - 一个 refinement"拿到的"，指它在自己的类型参数上、能进它的表的 entry，不论经哪条路来（major parent、view、header 的假设、不带参数的 nested concept instance）；新 entry 自己的类型变量不实例化。
    说别的结构的来源（说别的结构的假设、不带参数的 nested concept instance）只补还没有的 key（3.3 第 3 条），它自己已经声明的 key 算已有的，经这些来源拿不到。
    所以先声明实例、后声明这个 key，拒绝；先声明这个 key、后声明实例，不拒绝也不报；别的 concept 的声明经这样的来源落到它已经声明的 key 上，也不拒绝（第 14 节第 50 条）。
  - instance context 里的 key 与按类型读在实例的结构的类型上给出的候选比。
  - header 的 field 与类型是 concept 的 field 的名字不调它：经它们带来的冲突是不由命令写下的冲突，在用到处报（下一条）。
- 不由命令写下的冲突（经 major parent、说 `\<S>` 的假设、类型是 concept 的 field、nested concept instance 带进来的 entry 之间的，或 theory 合并之后才出现的）
  不在声明时拒绝（实例的声明只查它的名字）；一次读法碰到两个意思的地方报歧义，只碰到一个意思的读法不受影响。
- refinement 自己声明的 entry 与它拿到的不同的 entry 落在同一个 key（符号是 key 名连同 type pattern，名字只看名字；第 1 节）上时
  （它经第 1、2 类用到的某张表后来因一个不带参数的 nested concept instance 才多出另一条：那个实例声明在它的 major parent、更上面的祖先、
  或它们的表用到的 concept 的块里；theory 合并），
  它的表里只留它自己的：它的块里与点名它的 mark 下读它自己的；
  按类型读、或一条 implicit structure 的几个 concept 一起读时，拿到的那一条还在一起读的另一个 concept 的表里，两条都是候选（5.2、5.4）；
  它只经这个 refinement 自己的 header 的假设或自己的 nested concept instance 来时，按类型读不报歧义：owner concept 没有这个 key 名时悄悄读成它自己的，
  有时照 5.4 只读 owner concept 的（第 14 节第 50 条）。
- 同一个 concept 在同一个 theory 里把同一个名字声明两次：报错。header 的 field 与继承的名字同名：A 区报错。
- 后果：一个类型的名字空间里也包括包生成的常量；上游后来给拥有类型的 concept 加了名字、而下游共用类型的 concept 已有同名的定义时，下游报错。
- 声明处的检查的时间：随 theory 里各 concept 自己声明的 entry 的总数线性地涨；量过的数见第 14 节第 48 条。

### 3.8 取代与 theory 合并

- D 区的 theory 的数据都存成"合并就是取并集"：template registry 逐个 key（original constant 与被 displace 的 indexed 常量取并，生效的 template 留左边）；
  name key table 取并；每个 concept 的各部分，每个 concept、每个 key（符号连同 type pattern）一份声明的记录。
- 只有声明一个 entry 的那个 concept 自己能取代它：把同一个 key 再绑一次。新 entry 记下它取代的、此时还活着的同 concept 同 key 的 entry；
  一个 entry 活着，当且仅当没有存下的 entry 把它列为被取代的。
- 一支 theory 取代了、另一支还带着旧的：合并后读新的。两支各自取代：合并后两个都活着，读到这个 key 的地方照 3.3 第 2 条办，直到再声明一次。
- 符号在同一个 theory 里再绑是允许的；名字不允许（3.7）。
- 实例的表同样按部分存，同样有身份与取代。printing table、存 mark 的槽、placeholder table 与各种缓存不是 theory 的数据。
- 两个索引按需算并缓存："key 名 ↦ 表里有它的 concept"、"concept 的类型 ↦ 这个类型上的 concept"。

## 4. mark 与一个位置上的 implicit structure 列表

### 4.1 一个 mark 说什么

- 一个 mark 给出 structure term `K` 与读它用的 concept `C`，两种写法：
  - `"K" :: "T"`：`T` 写出来的类型名指哪个 concept 就用哪个；refinement 的名字是类型缩写，`"M" :: "'a div_monoid"` 用 div_monoid 的表；
    `T` 里可以写 `_`；用户自己的 `type_synonym` 按展开后的类型的 owner concept。
  - `C K`：等于 `"K" :: "_ C"`。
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
  - 证明里 `?X` 绑到检查过的 mark 的结构 K（插了 view 时是 view 下的项），读法照 5.1 的那一步；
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
  优先级同 `t :: T`（`(A ⟹ B) ⟦structure: m⟧` 才挂在整条上）。在 `t` 里它与被 binder 限住的 mark 同一级。第一版只读不印。
- 一个 mark 不能写在另一个 mark 的 structure term 里（报错）；注解可以，读 structure term 时当场读。

### 4.4 命令的括号

- 没有语句头的命令（`fun`、`definition`、`inductive`、`term` 等）用括号 `(structure "K" :: "T" and …)`：有 `where` 的写在第一个 `where` 之后；
  没有的写在命令名之后，带 `(in C)` 时在它之前。只标记。
  例：`fun f :: "…" where (structure "G" :: "'a group") "f G x = x * x"`；`term (structure "G" :: "'a group") "(x::'a) * y"`。
- 括号是多个 clause 的命令里唯一管得到几条 clause 的写法（4.8）；保留（作者 2026-12-20 14:04:17 UTC：「先按你建议来」）。
- 写错位置、写两处：由命令自己的 parser 拒绝，不另设文句；`lemma` 一族不接受括号。
- 括号里的名字指括号所在处的变量，项里的 binder 不截走它。
- 括号里的 mark 在命令自己读的项里都在第 3 级的最前（4.7），先于语句自己的与 clause 自己的 mark，彼此按括号里写的先后；
  读出的 structure term 里的变量被 `fun`、`inductive` 给 clause 加的封闭绑住的，范围是那条 clause，先后不因此变（4.3）。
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
  同一个证明块里先写的 mark 在前，所以后写的同类型的 mark 对两者都提供的符号不起作用，要写下标；
  正在读的语句自己的管整条语句的 mark 也排在它们之后（第 14 节第 56 条）。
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
  - 一个值里的 implicit structure 列表：命令的括号在最前（4.4），然后是值自己的 mark，然后是参数上与条件上的 mark（作外层语句的 mark，4.7 第 4 级）。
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
- 列表，靠前的在先：
  1. 被写出来的 binder 限住、范围盖住这里的 mark（含注解）：范围（直接套在一起的 binder 算一个，4.3）靠里的在前，范围相同的按书写的先后；
     clause 的封闭与 `obtains`、`consider` 的分支的量词不算（4.3）；
  2. 当前证明块里已写下的 mark，按书写的先后；
  3. 正在读的语句里管整条语句的 mark，按书写的先后（语句头的与引号里的同一层；命令的括号在命令自己读的项里排最前，括号里的按括号里写的先后）；
     多个 clause 的命令里"正在读的语句"是这条 clause（4.8），别的 clause 里的 mark 不在列表里；
     被分支的量词限住的 mark 在它的分支里也在这一级，照它写的位置排（4.3）；
  4. 外层语句与 `context … begin` 的 mark，靠里的在前；
  5. 所在的块的结构：X 的块里是 `(\<S>, X)`；`context int.group` 里是 `(int.group, group)`；
     nested concept instance 的 instance context 里先是实例的 structure term、再是 ambient structure
     （`context group.sub` 里是 `(group.sub \<S> H, group)` 与 `(\<S>, group)`），ambient structure 的 concept 取自实例声明的 `(in C)`，不看 fact。
- 列表之后：块外是 Isabelle 的默认结构（2.11）；最后是类型自带的那一条（2.4 的例外除外）。
- 例：`context ring.units begin lemma "x ∈ carrier ⟹ x + y = y + x"`：`carrier` 是单位群的；单位群没有 `+`，读成环的加法；环自己的 `carrier` 写 `carrier⇘\<S>⇙`。
- "书写的先后"是 Isabelle 读的次序：短格式里 `for` 与 `if` 先于结论；多个 clause 的命令的一条 clause 里，`if` 的前提先于结论，与短格式相同；
  `definition … where "C" if "A"` 例外，先读结论。
  `concept_instance` 照命令读的次序：括号在最前；然后参数上的 mark（`if K: "类型"` 引入的在前，然后 `for` 的变量）；
  然后各条 `if` 条件；`= t` 与 `where` 的值各自是单独的语句（4.6），`rewrites` 不在这一批里。
- 管整条语句的 mark 在源文本里的位置（文案里 `⌂` 指的地方）在 stage −200 记下，检查结束时与项里余下的 mark 按次序一一配对。
  缩写或 `case` 的写法在 stage 0、1 把两个这样的 mark 所在的参数换了次序时，配对错开：两个 mark 的位置对调，
  证明里这两个 mark 的先后也与读语句时相反，两者都提供的 key 在证明里读成另一个的（第 14 节第 52 条）。
- 会调换参数的写法（`[x←xs. P]` 内部是 `filter (λx. P) xs`）里，"书写的先后"照 Isabelle 读的次序，与文本的次序不同（第 14 节第 52 条）。
- 先写的 mark 帮着读后写的 mark 自己的 structure term，反过来不影响；语句的其余部分用全部 mark 读。同一段文本在 mark 里与在别处读法不同时不报告。
  括号里的 mark 之间也照这一条，先后是括号里写的先后（5.5）。
- 文本有几棵 parse tree 时 Isabelle 逐棵检查，语句头上的 mark 与写在别的命题里的 mark 那时看不到，换进去的绑定的右边与 `(is ?X)` 的项也一样（与写出来相同）；
  某棵树用到只有它们提供的符号时每棵树都失败，语句读不出；绕法是消掉歧义或写下标。
- 不添 implicit structure 的：没有 mark 的假设（`assumes "group G"`）、项里面的前提、上下文里的 fact、theorem、global concept instance 的 fact、证明里的 fact。
  没写 mark 时 `*` 悄悄读成 Isabelle 的 `times`，名字照 2.4 读成 Isabelle 的常量或自由变量（TAT 给 notice，9.5）。写了结构的写法与不写结构的写法不保证读成同一个常量。
- 先后只在两处起作用：key 重合（key 名相同、实例化之后 pattern 相同）时留靠前的；类型已定、几条各有 entry 匹配时取最靠前的那一条（5.6）。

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
- 先后：被写出来的 binder 限住的 mark 与注解在前（4.7 第 1 级）；然后括号里的，按括号里写的先后；然后这条 clause 自己的，按书写的先后，`if` 的前提先于结论。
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
  （Fable agent 2026-12-18 定，`concept_D_open_items_2026-12-15/fable/bound_structure.md`；代价见第 14 节第 86 至 93 条）；把头是写明的实例或 view 的命题 `e` 换成 `C e`（5.10）；把 binder 上写的类型抄进 λ 的类型槽（类型里有短名的照 10.5：读 mark 要用的在读到它时抄，其余的在 mark 读完后抄）；
  D 区读 mark、下标与记号（先按书写的先后读 mark：每个 mark 的 structure term 用排在它前面的 implicit structure 读，再按读出的 structure term 定它的范围；
  mark 读完后换项里其余的类型短名（10.5）；然后从里往外读每个 trigger shape）；在 D 区的输出上算各变量的 concept；插入 major parent 的 view（第 7 节）。
- 对自己的输出原样返回（不留 trigger shape，placeholder 不再处理）；参数可以多于 template 的槽位，照接。

### 5.2 查一个 key `k`

1. 取这个位置的 implicit structure 列表。
2. 按先后，对每一条的 structure term `K` 与它的每个 concept `C`：取 C 的表里 key 名为 `k` 的 entry，`\<S>` 换成 `K'`，pattern 按 `K'` 的类型实例化；
   再加 `K'` 对得上的实例的表的 entry。
   - `K` 的类型只来自对这个 structure term 单独的那一次推断（5.5）。推断出它严格在 C 的类型之下时，`K'` 是 `K` 套上从它的类型到 C 的类型的 owner concept 的那串
     major parent 的 view；推断不出 concept 的类型时，`K'` 是写的 `K`，缺的 view 由后面插入 view 的那一步补。
   - 名字与符号一样：pattern 不同的 entry 都留着，由类型挑。
   - 一条的几个 concept：owner concept 的挡住 refinement 的；refinement 之间不排先后；仍有两个项时用到处报歧义。
   - 不同的条里 key 名相同、实例化之后 pattern 也相同的 entry 只留靠前的那一条的。
   - 例：`fixes G :: "'a group"`、`structure "G" :: "_ monoid"`：`pow x n` 读成 `monoid.pow (group.monoid G) x n`，即使 group 另声明了自己的 `pow`。
3. 块外有 Isabelle 的默认结构 `D` 时，加 registry 里 key 为 `k`、结构的类型对得上的被 displace 的 indexed 常量作用到 `D`。
4. 最后加类型自带的那一条。
- 读入、explicit form、按类型读与打印共用的是其中一个函数："concept `C` 在结构 `K` 上 key `k` 的 entry"，连同实例的表的。
  按类型读不走 implicit structure 列表，也不加默认结构与类型自带的那一条。

### 5.3 每个出现处

- (a) `k⇩∅`（只有符号到这里；名字的在 parse 时已读完）：候选只有 original constant。之后照 (d)：一个就当场代入，对不上是 Isabelle 自己的类型错误；
  几个成为 placeholder。
- (b) implicit form：照 5.2，候选是各 implicit structure 给的 entry，再加类型自带的那一条。
  例：group 的块里 `x * y` 的候选依次是 `monoid.mult (group.monoid \<S>)` 与 `times`。
- (c) explicit form `k⇘r⇙`：先读 `r` 里面的。`r` 里上下文绑定了项的变量已在 5.1 换成那个项，下面按换过的 `r` 判断。
  1. `r` 是 `C K`：`C` 在 `K` 上的 entry 加实例的表的；都没有 `k` 时报错，不转去按类型读。例：`x ⊙⇘comm_group G⇙ y` 读成 `comm_group.cmult G x y`。
  2. `r` 与这里某几条 implicit structure 的 structure term 相同：候选是这几条给的，先后照旧，不含类型自带的那一条；加实例的表的。
  3. 否则，或那几条都没有 `k`：按类型读（5.4），加实例的表的。所以一个 mark 所说的 concept 没有 `k` 时也按类型读。
- (d) 没有候选：符号当场报错；implicit form 的名字照 2.4 读成 payload 带着的自由变量（mark 的 structure term 里先照 5.5）。只有一个候选（或几个候选带类型的项都相同），并且它把写的每一段（各操作数，写了结构时还有那个结构）恰好用一次：
  当场代入、β 化简，位置的约束留着。否则（含丢掉、重复用或拆开某一段的单个候选）换成 placeholder。
- λ 的 entry 先 η 收缩，只在每个操作数恰好用一次时当场 β 化简。名字与符号同一套。

### 5.4 按类型读

- `r` 的类型是 concept 的类型、owner concept 是 O：O 建好的表有 key 名 `k` 时（从 header 的假设拿到的也算），候选就是这些 entry 作用到 `r`；
  否则是这个类型上每个 refinement（含 major parent 带具体类型的 refinement，如 `natm = "nat monoid" + …`）的 entry，不排先后，带类型的项相同的给出同一个读法。
- 名字按类型读到时，照它的类型挑，与符号完全一样。
- theory 合并之后，或后来声明的一个不带参数的 nested concept instance 带来 `k` 之后（声明在 O 的块里、更上面的祖先的块里、或它们的表用到的 concept 的块里，3.7），
  这个类型上的 refinement 自己的 `k` 改绑了它拿到的 O 的那条时也是候选：两个都对得上出现处的类型时报歧义，只有一个对得上时读成它。
- 只有 `r` 自己的类型上的 concept 是候选；上面的类型上的要写出来（`order_of⇘fin_monoid G⇙`）。
  符号按 key 名：O 有某个 pattern 的 `k` 时，refinement 在另一个 pattern 上新增的 `k` 按类型读不到（用 mark 或 `k⇘C r⇙`）。
- `r` 的类型不是 concept 的类型：候选是被 displace 的 indexed 常量里 key 为 `k`、结构的类型对得上的作用到 `r`；没有时报 "no concept with the type" 那一句。
- `r` 的类型在 stage −200 还不知道（没有声明类型的变量都在此列，固定过而没写类型的也是，不论别的位置要它是什么；
  类型只写了一部分、而 type constructor 已写出的（`_ magma`）按它的 concept 读）：候选是每个在 `k` 上有意思的 owner concept 的 entry，
  连同 `k` 的被 displace 的 indexed 常量，写成结构的抽象，不排先后；全部候选都是 concept 的类型时，结构那一位带 sort `concept`；
  类型推断定下 type constructor 后别的 owner concept 退出；仍定不下报 "the type of "G" is not determined" 那一句。丢掉结构的 entry 不另报。
- 例：`x ⊑⇘M⇙ y`，`M :: 'a monoid`，`'a monoid` 上的 refinement div_monoid 与 suffix_monoid 各经一个全由 `where` 给出的、类型是 concept 的 field 带来 `⊑`
  （不由命令写下的冲突，3.7）：报歧义，候选行写 `⊑⇘div_monoid M⇙` 与 `⊑⇘suffix_monoid M⇙`。
- 后果：想要 refinement 的 entry 的人要写 mark 或 `k⇘C r⇙`；owner concept 后来声明 `k` 时，读法悄悄移到它；
  把 `r` 的类型写成 `'a comm_group` 不改变按类型的读法，点名 comm_group 的 mark 才改变。

### 5.5 structure term

- stage −200 时 D 区知道一个结构属于哪个 concept，只靠对这个 structure term 单独的一次 Isabelle 的普通类型推断（不带 coercion）：
  声明的变量用声明的类型，binder 的槽用写的类型，常量取它的类型的一份新的实例，项里写出的类型照常约束；
  新的只是没有声明的变量、类型槽空着的 bound 变量与 λ 的部分。结果只用来挑 owner concept 的 static notation table、记候选的 pattern，不写进语句。
  没有声明类型的变量在 D 区读 mark、下标与记号时没有 concept，不论这一批别处要它是什么；
  之后插入 view 的那一步照 7.2 给它 concept、插 view，D 区的读入不用那一步算出的任何东西。
- 声明的变量指上下文里有它的类型、而且每一部分都写出来的变量。
  类型没写的（`fix S`、`for K`）与只写了一部分的（`_ magma`、`(_::type) magma`）不算声明过：写出的部分照用，其余是新的，与没有固定过的变量一样读；
  固定变量的各个命令都是这样。所以 `fix S` 之后 `magma S ⟦structure⟧ ⟹ (m::nat) * n = k` 报歧义，与 `S` 没有固定时相同（后果见第 14 节第 94 条）。
  `fix` 的变量上写了 `(structure)` 的不在此列：命令做完时它取它的 mark 的类型（4.5）。
  （Fable agent 2026-12-20 受作者委托定；作者 2026-12-20 13:16:16 UTC 准许写入：「准许，两项都写进设计 D 并提交」。）
- 只有不写在出现处的结构（mark 的结构、块的 `\<S>`、实例的 entry 里的部分）照用户的文本写进候选；写了下标的结构是 placeholder 的参数。
  语句的类型推断给一切定类型（含 coercion）。读 mark、下标与记号时，D 区只给自己放进去的 structure term 插 view；
  插 view 那一步走 placeholder 的候选，从不在候选之间挑。
- mark 的 structure term 在它写出来的那一处与写进候选的每一份里是同一个类型：那次单独的推断给它的类型，其中还不知道的部分是这个 mark 的推断参数（10.6 的那一套）。
  - 管的是这样的 structure term：不是单个变量，类型里又有不由它的变量的类型定下的还不知道的部分（`free_grp`、`pw n`）；
    那次单独的推断不成的也算，类型取 mark 的 concept 的类型。
    单个变量按名字只有一个类型；还不知道的部分都由变量的类型定下的（`group.sub G K`，`G`、`K` 没有声明）各处经这些变量相连。这两种不为这一条加约束。
  - stage −200 把它约束到这个类型，约束直接包着 structure term 的文本：写出来的那一处如此，写进候选的每一份也如此。
    候选里的那一份就是这段带约束的文本，entry 的项与 D 区套上的 view 作用在它上面。
    这与 10.6 的约束是同一种，用同一套推断参数；两个都要加时可以并存。
  - 候选定下之前，这段带约束的文本也在这一批的项里，不只记在 placeholder table 里：推断给这一批的推断参数改名时它跟着改；
    定候选时这个类型算在出现处的类型里（5.7 的原则里"还没定的类型"包括它），一个候选只在这个类型取它要的值时才对得上。
  - 这几处都是"要这个类型的位置"（7.2）：不开 coercion 时是合一；开着时，type constructor 相同的两个 concept 的类型之间只有相等（9.2）。
    所以 structure term 自己的类型带着 concept 的 type constructor 时（头是 `concept_instance` 定义出的常量或 view 的常量时都是），
    各处的类型相等，与候选在哪一步定下、开不开 coercion 无关。
  - 同一个 structure term 上的几个 mark 共用一套推断参数（10.6），上下文里的 mark 也算；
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
  先写的 mark 的 structure term 里的 key 没有候选，而写在它后面、范围盖住它的 mark 提供这个 key 时，报错（12.2）；
  名字读成自由变量时也报这一句，不照 2.4 读成自由变量。
  写在它后面而范围盖不住它的 mark 不算（注解只管它的 `t`；被 binder 限住的 mark 只管那个 binder 的体；别的 clause 里的 mark 只管那条 clause，4.8）：
  那时符号报 12.2 的"没有写结构、没有任何候选"那一句，名字照 2.4 读成自由变量。
  例：`group (sub H) ⟦structure⟧ ⟹ group G ⟦structure⟧ ⟹ P` 报这一句；
  `group (sub H) ⟦structure⟧ ⟹ (⋀G. group G ⟦structure⟧ ⟹ P G)` 不报，`G` 的 mark 只管 `⋀G.` 的体，`sub` 是自由变量。
- 命令的括号里的 mark 照同一条，按括号里写的先后，每条 clause 都一样：一个 mark 的 structure term 用括号里写在它前面的 mark 与上下文给的读，
  不用括号里写在它后面的，也不用写在 clause 里的（它们都写在括号之后）；变量是 clause 封闭的还是固定的不改变这一点。
  括号里写在它后面的 mark 管得到每条 clause，所以只有它提供这个 key、此外没有候选时，总是报 12.2 的 "cannot be resolved inside" 那一句。
  写在 clause 里、管得到那条 clause 的 mark（被写出来的 binder 限住的与注解除外）也算写在括号之后、范围盖住括号，因为括号在每条 clause 里都在：
  任何一条 clause 里有这样的 mark 提供这个 key、此外没有候选时，也报这一句；
  括号里的 mark 的变量固定与否、clause 的先后都不改变这一点。类型短名同样（10.6、12.8）。
  clause 里那个 mark 的变量固定与否也不改变：它只管自己那条 clause，而括号在那条 clause 里。`concept_instance` 的一个值里的 mark 对命令的括号同样（4.6）。
  （这一条：Fable agent 2026-12-15 受作者委托定。）
  例（`⊗` 是 group 自己的符号，没有 original constant；`shift :: "'a ⇒ 'a group ⇒ 'a group"`）：
  `(structure "shift (a ⊗ a) H" :: "'a group" and "G" :: "'a group")` 报这一句，`G` 固定与否都一样；
  `(structure "H" :: "'a group" and "shift (a ⊗ a) G" :: "'a group")` 里 `⊗` 是 `H` 的，`H` 由 clause 封闭而 `G`、`a` 固定时也是：
  第二个 mark 读出的 structure term 说到 `H`，所以它只管各条 clause（各用各的 `H`），不进命令开的证明（4.3、4.4）；
  要它管整条命令，写 `shift (a ⊗⇘G⇙ a) G`。
- 下标的结构在 stage −200 之后仍含 placeholder 时，外面的出现处成为一个 placeholder，`r` 是第一个参数；
  它在里面的 placeholder 每次定下后重算候选；一直定不下时只报里面的那个。
- mark 的 structure term 里由那次单独的推断给出新类型变量的部分，在出现处的类型已全定时仍定不下：报歧义，候选行写各候选的 `if K :: T`；
  不叫用户给那部分标类型，从不取第一个候选。

### 5.6 类型已定时挑哪个

- 取最靠前、有 entry 匹配出现处的类型 τ 的那一条 implicit structure。
- 同一条的一个 concept 里，符号的匹配的 pattern 中最具体的胜；没有最具体的报"几条都对得上、没有一条更具体"那一段（12.2），不按声明的先后。
  名字的两条不按具体程度排（3.3 第 2 条）。
- 一条里不同 concept 的 entry 不比较，读法不同是歧义；一个 concept 没有一条 entry 对得上 τ 时，它没有读法，不算进歧义。
- 类型自带的那一条排最后（2.4 的例外除外）：只在没有 implicit structure 的 entry 匹配 τ 时才用；
  它有几个 original constant 时，同样取匹配 τ 的里面最具体的，没有最具体的报 12.2 那一段。写了 `k⇩∅` 时候选只有这些，规则相同。
- build position 在读入时从不给候选排先后：一个 concept 自己声明的 entry 的 build position 只定打印的次序；
  第 3–5 类哪条进表各按自己的次序定（3.3 第 3 条：类型是 concept 的 field 从左到右，说别的结构的假设按书写的先后，
  不带参数的 nested concept instance 按它的名字的 build position）。

### 5.7 placeholder 与 deferred node

- placeholder 是一个专用名字的 schematic 变量作用到写下的参数上，写了结构时结构是第一个参数；它的类型是全部候选的类型的 anti-unifier。位置的约束包在外面。
- placeholder table 按变量记：候选连同 pattern 与先后、出自哪条 implicit structure、位置、用户写的形式（三种写法里哪一种，写了结构的连同 structure term）。
- 每个 placeholder 是 feature coercion 加进 Pure 的 deferred node 接口的一个 node：不开 coercion 时由 stage 0 的类型推断定，开着时由 Isabelle 的 coercion（feature coercion 修好、带这个接口的那一个）在 −100 定；
  D 区为两种情形写同一个 node kind。有 placeholder 的一批只推断一次。经 node 接口读入的时间还没有量，等 node kind 做出来（指引见第 14 节"读入与打印的时间"）。
- node kind 答"等""细化（anti-unifier）""定下"；答案里的类型只由 schematic 的类型变量与写出来的类型参数造出，从不用从 node 上读到的类型；
  报错按 5.8 的规则各报一段；定下之后交回 entity markup。
- 定下的原则：一个 placeholder 只在"这一批里还没定的类型不论取什么值，只要每个 placeholder 都读得出，它读出来都是同一个读法（带类型的项）"时定下。
- 单独看一个 placeholder：一个候选 g，若剩下的每个别的候选要么项是 g 的项的类型实例、要么在任何取值下都胜不了，就定下 g；不另问 g 对不对得上 τ。
  排除了的候选不再回来。后来类型相抵时报 Isabelle 的合一错误（点名所选的项），不是"没有候选对得上"那一段。
- anti-unifier 的新类型变量：全部组成部分都是 concept 的类型时带 sort `concept`，否则不带 class；最后还自由、又不带 class 的变量在 object logic 的 base sort 上判。
- 一个一个看到不动点、还有 placeholder 定不下时，在推断出的类型状态上一起看：试的只是共用类型变量的 placeholder；
  一次"试"：在定住的状态上把一个 placeholder 当作定成它的一个候选、别的 placeholder 保持未定，跑一次推断，失败就把这个候选去掉；
  从不同时把两个 placeholder 定成候选。所以一个候选只在它不属于任何通过类型检查的组合（每个 placeholder 各取一个候选）时才去掉，也可以有该去掉而留下的。
  placeholder 卡住时这一步的时间：量过，例子上多 75–100 微秒；一个候选都排除不了时（N 个 placeholder 共用一个类型、各 c 个候选），试 N·c 次，看的次数随 N 平方涨，没有上限（第 14 节第 54 条）。
- 候选的项最外层的 λ 上写的类型与 placeholder 的类型合一；λ 的 entry 可以丢掉或重复参数。
- 开着 coercion 时，每个被接受的一批必须等于"把每个 placeholder 换成所选的项之后"引擎对文本的读法；所选的候选过不了引擎最后的核对时报引擎自己的错，
  D 区不悄悄重选。
- coercion 独立于 concept：D 区只对通用的接口提要求（9.2），属于接口的修正在 coercion 一侧通用地做；D 区不做变通，不为此给用户加限制。

### 5.8 最后的检查

- 仍未定的 placeholder 一律报错，每个一段，按位置排，文句由剩下的候选定（12.2）：没有候选对得上（含写了结构、结构的类型未定的变体与 `k⇩∅` 的变体）；
  no concept with the type；各种歧义（按类型读出两个意思、同一条 implicit structure 的几个 concept、同一张表里几条符号都对得上、两支 theory 各绑一次、实例的表）；
  类型未定；mark 的结构里那部分类型未定。嵌套的 placeholder 只报里面的。
- 后果：借用 stock 的符号（`+`、`*`）的 concept 的块里，以及它的 mark、括号管着的地方，元素的类型没被别处定下的语句要标类型；
  要选 original constant 也可写 `x +⇩∅ y`，要选块的结构或 mark 的结构的写 `x +⇘\<S>⇙ y`、`x +⇘G⇙ y`。用自己的符号（`⊗`）的不受影响。
- 引擎的报错里，D 区把 placeholder 印成用户写的样子（带结构；`k⇩∅` 印回 `k⇩∅`）。
- 没有声明类型、也没有 mark 的结构变量上的 `k⇘G⇙`，每处照 5.4 对类型还不知道的结构的规则读，即使语句别处说了 `G` 是什么：
  有这个 key 的 owner concept 不止一个（或有被 displace 的 indexed 常量）时是一个 node；只有一个候选时，也要它把 `G` 和写出的各操作数恰好各用一次才当场代入（5.3 (d)）；
  候选是表里有这个 key 的 owner concept（继承来的也算），所以时间随 concept 的层级涨。
  那里操作数的类型与 placeholder 的类型（全部候选的类型的 anti-unifier）相抵时，推断在那里失败，报 Isabelle 的合一错误，placeholder 照用户写的样子印；
  与它相合、却没有候选对得上时，报"没有候选对得上"那一段或它的变体（12.2），不是 Isabelle 的合一错误。
  时间还没有量（指引见第 14 节"读入与打印的时间"）。
- 文本本身已把 `G` 的类型定下、没有候选的结构的类型与它相合、而有候选的结构的类型带着它的 type constructor 时，仍报那个变体、请用户标 `G` 的类型（不记一个类型是从哪里定下的）。
- 带下标按类型读、`r` 的类型还不知道、也没有找到候选时立即报错；正在读的 header 查得到这个 key 时，提示给 `r` 标类型（12.2）。

### 5.9 只问类型对不对得上的读法

- 给 `concept_instance` 试线索用（C 区文件）：只答类型对不对得上。类型未定与类型已定的歧义算对得上；
  stage −200 的报错、没有候选、Isabelle 的类型错误、一起看（5.7）时没有哪种组合通过类型检查算对不上。它在不可见的上下文里跑，用 D 区自己的开关。
- 之后的检查的 stage 不跑；别的 node kind 的 node 先定不下时算对不上。它只定 `concept_instance` 的一条线索留不留，最后那一次读入照常跑完（第 14 节第 53 条）。

### 5.10 structure term 写在命题的位置

- `Trueprop e` 里 `e` 的头是 trigger shape 时（写不写结构都算）：每个候选，若作用后的 β 范式是一个 `concept_instance` 定义出的常量或 view 的常量的完整应用，
  就包成 `λas. C (t as)`；之后由类型挑。`C` 是定义那个常量的 `concept_instance` 写的 concept；view 的常量取这个 view 通到的 concept
  （`Trueprop (group.monoid G)` 读成 `monoid (group.monoid G)`）。
  头写了结构（`k⇘r⇙ as`）时候选照 5.3 (c) 取。例：`G :: 'a group`、此处没有 implicit structure 时，`Trueprop (sub⇘G⇙ K)` 按类型读成 `group (group.sub G K)`。
- `e` 的头是写明的常量（长名：`group.sub G H`、`int.group`、`X.G \<S>`），是 `concept_instance` 定义出的常量或 view 的常量的完整应用时，
  在 stage −200 读 mark 与记号之前就换成 `C e`，`C` 同上，此后处处与写出来的 `C e` 一样，写在 `e` 后面的 mark 也是（C 区文件第 12 节）。
  例：`group.sub G K ⟦structure⟧ ⟹ twice x = y` 与 `group (group.sub G K) ⟦structure⟧ ⟹ twice x = y` 读法相同，`assumes "group.sub G K" (structure)` 同样。
  （长名后面的 mark：Fable agent 2026-12-15 受作者委托定。）
- `e` 上写了类型时（写在整个 `e` 外面的 `(e :: T)`；写在头上、或头与它的一部分参数外面的也算）：
  - 头是写明的常量：只看头，不看类型，写的类型留在原处。`(group.sub G K :: 'a group)` 读成 `group (group.sub G K :: 'a group)`，
    后面的 mark 同样（`(group.sub G K :: 'a group) ⟦structure⟧`）。
  - 头是 trigger shape：本节第一条那一步（候选包成 `λas. C (t as)`）只在 trigger shape 连同它的参数就是整个 `e` 时做。两者之间隔着写的类型时不做，
    这个出现处与别处的一样按写的类型读（5.3）：`(sub⇘G⇙ K :: 'a group)` 读成 `(group.sub G K :: 'a group)`，作命题是 Isabelle 的类型错误；
    后面写了 mark 时报 12.4 的 "must be a concept fact"。要写 `C e`（`group (sub⇘G⇙ K :: 'a group)`），或把类型写在参数或结构上。
  （Fable agent 2026-12-16 受作者委托定。）
- 照本节读成 `C e` 的命题不添 implicit structure（要添就写 `⟦structure⟧`）；在 header 里例外：整条假设 `q: "quotient N"` 照此读成 `C K` 时
  （写长名的 `q: "group.sub M N"` 同样），与写出来的 `C K` 一样给 notation（第 6 节）。
- 写在 `Trueprop e` 的 `e` 后面的 mark（`e ⟦structure⟧`、命题后面的 `(structure)`），`e` 的头是 trigger shape、不是写成 `C K` 的：
  在 stage −200 用这个 mark 前面的 implicit structure 读 `e`，照本节第一条看它的头的候选；至少一个候选读成 concept fact、
  读成 concept fact 的都给出同一个 `C` 时，这个 mark 就是 `C e`，处处与写出来的 `C e ⟦structure⟧` 一样（报错里引成 "C e"；
  不是 concept fact 的候选因类型对不上而出局，在剩下的候选里由类型推断挑）。没有候选读成 concept fact、或给出的 `C` 不同时，
  照旧报 12.4 的 `The marked term "e"⌂ must be a concept fact`，不按先后挑。
  头写了结构而那个结构不提供这个名字或符号时，报 12.2 里这个出现处自己的那一句。
  说到 `e` 里面的某个写法的两句（另一个 mark 写在里面，12.2；里面的 key 只由后面的 mark 提供，12.2）把这个 mark 引成写出来的 "e"：那时 `C` 还不知道。
  例：group 的块里 `sub K ⟦structure⟧ ⟹ twice x = y` 与 `group (sub K) ⟦structure⟧ ⟹ twice x = y` 读法相同；
  `G :: 'a group` 时 `sub⇘G⇙ K ⟦structure⟧ ⟹ twice x = y` 与 `group (sub⇘G⇙ K) ⟦structure⟧ ⟹ twice x = y` 读法相同。
  在 `∧`、`⟶` 等 HOL 的连接词底下（不是一整条 `Trueprop e`）的 `e ⟦structure⟧` 与注解仍要写 `C K`。（Fable agent 2026-12-15 受作者委托定。）
- 这样的 mark 写在语句头上时，写在它后面的元素的类型也看得见它（10.6）：读那个类型时照同一步用它前面的 implicit structure 读 `e`、定出 `C`。
  （Fable agent 2026-12-16 受作者委托定。）
- 代价：
  - 下面几种仍报 "must be a concept fact"，报错不说为什么：
    - concept 不同的两条 implicit structure 各提供一个同名的实例：在头上写结构（`sub⇘G⇙ K ⟦structure⟧`），或写 `C e ⟦structure⟧`；
    - 提供这个名字的 mark 写在后面：在头上写结构，或把那个 mark 写到前面（写成 `C e ⟦structure⟧` 时报 5.5 的那个错）；
    - 头写了结构、结构的类型在 stage −200 还不知道、有这个名字的几个 owner concept 给出的 `C` 不同：给结构标类型，或写 `C e ⟦structure⟧`；
    - `e` 是变量、头是别的常量或没有带齐参数的这种常量、在连接词底下，或是注解：写 `C e ⟦structure⟧`；
    - 头是 trigger shape、`e` 上写了类型（`(sub⇘G⇙ K :: 'a group) ⟦structure⟧`）：写 `C e ⟦structure⟧`，或把类型写在参数或结构上。
  - 头写了结构时，候选里既有读成 concept fact 的、又有别的类型是 `bool` 的，两者都对得上就是歧义，报 12.2 那几段；写 `k⇘C r⇙` 或给 `r` 标类型。
  - 要按实例的 concept 以外的 concept 读时（它的祖先或一个 refinement），mark 不报错地取实例的 concept，要写 `C e ⟦structure⟧`。
  - 不是 concept fact 的候选在 mark 下选不到：不带 mark 时读成它的命题，带了 mark 是类型错误。
  - 由候选定 concept 的这种 mark 写在后面时，不算类型短名的提供者（10.6"mark 自己的 structure term 里写的类型"那一条）；头是写明的常量的算。
  - 头是 trigger shape、`e` 上写了类型而没有 mark 时是 Isabelle 的类型错误，报错不提要写 `C e`；同一个结构写成长名时读得出。

## 6. 读 concept 的 header

- 读 X 的 header 像在 X 的块里：一条 implicit structure `(\<S>, X)`，用 X 将要有的表（由此刻已知的部分算出）。
- header 里每条整条是"concept 谓词作用到一个 structure term"的命题都给 notation，有没有 mark 都一样，不搜索、不拆：
  "整条"指去掉 `Trueprop`、类型约束与 mark 的常量、展开写出来的 abbreviation 与 composite name 之后就是这个形状；`∧`、`∀`、`⋀`、`⟹`、`⟶` 底下的不算。
  展开只用来判这个形状、分第 2 类与第 4 类，交去检查的仍是写出来的命题；abbreviation 不论是用户的还是库的都展开。
  缘由：检查过的命题里它们都已展开，X 建好的表照检查过的命题认这样的假设；读 header 时认出的要与它是同一批。
  A 区封闭时为 payload 带着的自由变量加的 `⋀`，在这个名字由表读走时不算：照读出来的命题判。
  说 `\<S>`（可套 major chain 的 view）的是第 2 类；说别的结构的是第 4 类；只是一个 structure term、照 5.10 读成 `C K` 的整条假设同样算，
  头是 trigger shape 的（`q: "quotient N"`）与写长名的（`q: "group.sub M N"`）都是。
  major parent 与类型是 concept 的 field 总给 notation。
- 第 2 类的假设先在 `\<S>` 已固定成 X 的类型的上下文里单独检查，view 由插入 view 的那一步补上。
- 基础的表：除第 4 类之外的一切（major parent、第 2 类、X 自己的 field 与类型是 concept 的 field）。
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
  类型是 concept 的 field 的名字（都是固定的变量；读第 i 个这种 field 的 `where` 时，表里有第 1 到 i−1 个带来的符号，
  写第 i 个或其后的名字报 A 区"循环引用""尚未定义"那两句）。
  另有两种名字不经表读，是没有固定的自由变量，由 A 区封闭成 `⋀`：不是名字类 key 的名字；X 的表与这条命题里的 mark 都不提供的名字类 key（2.4）。
  X 自己的 field 与类型是 concept 的 field 带来的符号经 X 的表读（`X.mult \<S>`），裸写的名字是固定的变量，A 区导出之后两者是同一个项。
  继承的名字经 X 的表读（带着 view），读出的命题里没有封闭它的 `⋀`（A 区封闭时加的那个在 stage −200 去掉，2.4）。
- concept 的短名同时是某个名字类 key 时，以它为头的 header 假设被拒绝，要写长名。
- `where` 的右边用 major parent、第 2 类、自己的 field 与写在前面的类型是 concept 的 field；只由这个 field 自己、后面的这种 field 或第 4 类带来的 key 在那里用不上：
  类型自带的那一条对得上时读成它，不出声，否则报错（第 14 节第 60 条）。
- header 假设的每条命题、每个 `where` 的右边各是一条语句：写在它里面的 mark 只管它自己，在它里面排在 concept 自己的表前面；
  structure term 提到被绑定的变量的照旧只管那个 binder 的体。别的命题（同一个假设名下的也在内）、concept 的块与表都不受它影响。
  没有声明的变量由 A 区封闭；说到这种变量的 mark 管整条命题，与别的管整条命题的 mark 同一级、按书写的先后（4.3）。
  整条就是 `C K` 的命题仍给 header 的 notation。
  例：`N` 是 field 时，`assumes h: "⋀x y. group (quotient N) ⟦structure⟧ ⟹ … x * y …"` 里裸写的 `x * y` 读成 `quotient N` 的乘法。
  - 一个假设名下的几条命题（`ax: "A" "B"`）各是一条语句：各是定义里的一个合取、一条定理，没有声明的变量各自封闭；
    假设的名字只管 fact 的名字与 attribute，不管读法。
  - 例：`H` 是类型是 concept 的 field（`H: "'a group"`）时，`assumes ax: "group H ⟦structure⟧ ⟹ x * y ∈ carrier" "inv x ∈ carrier"`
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
  `+` 项的 mixfix 的位置上的 `(structure)` 报错，field 与类型是 concept 的 field 都一样：A 区的 Bad syntax，`⌂` 指那个 `(structure)`（A 区文件 1.2、12.1）。
- 读 header 时认出的第 2 类与第 4 类假设，必须就是 X 建好的表认的那一批；不是时 header 被拒绝（12.3）。
  读 header 时照写出来的形状认（上面"整条"那一条、5.10），X 建好的表照检查过的命题认（parent 边，与说别的结构的假设）。
  A 区检查完各子句之后，D 区逐条命题比较这两种认法；最先不同的那条假设报错，报错里写这条假设检查之后的那条 concept fact，用户照着把它写成 `C K`。
  比较不重读任何文本。
  两边不同出在假设的类别要读了才看得出的地方：
  (1) 整条假设只是一个名字或符号（可带参数，5.10），X 的表或 Isabelle 把它读成展开是 `C K` 的 abbreviation；
  (2) 写出的 `C K` 的 `K` 里有一个读成 abbreviation 的名字，展开后 `K` 是 `\<S>` 套着 major parent 的 view；
  (3) 整条假设的头是只由写在它后面的第 4 类假设带来的符号，照 5.10 读成 `C K`。
  例：group 的块里 `abbreviation "ab ≡ comm_group \<S>"`、`abbreviation "cq N ≡ comm_group (quotient N)"`、`abbreviation "mon ≡ group.monoid \<S>"`，
  后代的 header 写 `a: "ab"`、`q: "cq N"`、`cm: "comm_monoid mon"` 都被拒绝；
  写 `a: "comm_group \<S>"`、`q: "comm_group (quotient N)"`、`cm: "comm_monoid \<S>"`。
  （Fable agent 2026-12-16 受作者委托定，`concept_D_open_items_2026-12-15/fable/unsigned_G4.md` 第 6 节；文案作者 2026-12-16 批。）
- 后果：header 里 `k⇘r⇙` 的 `r` 类型还不知道、或是 X 的类型（X 是 refinement）时，按类型找不到 X 的条目（按类型找的只有已经存下的 concept），
  与在 X 的块里读法不同：读成别的 concept 的，或报错（§14 第 28 条）。
- 后果：`assumes h: "group K ⟹ x * y = y * x"` 的前提不给 notation；`c: "comm_monoid \<S> ∧ finite carrier"` 什么都不带，写成两条假设。
- 继承的、与 Isabelle 的常量同名的名字（`inv`、`sup`、`norm`）在只靠它们定类型的 header 假设里要标一次类型；
  继承的那一条类型对不上、Isabelle 的常量对得上时读成 Isabelle 的常量，不出声（第 14 节第 57 条）。
- 与 A 区的调用次序：(i) D 区登记 X 自己的 template 与名字类 key；(ii) 类型层声明 X；
  (iii) A 区 parse 并封闭，D 区认出给 notation 的假设、检查第 2、4 类、建表，A 区按子句检查假设（每个子句一次）；(iv) 导出；(v) 存各部分并印符号列表。

## 7. major chain 的 view：自动插入与 composite name

### 7.1 major parent 的表怎样并进来

- major parent 的表经它的 view 并进来，符号与名字都并：群的块里 `Units`、`Units⇘G⇙`（`G` 是群）读成 `monoid.Units (group.monoid G)`，也印回 `Units⇘G⇙`。
- header 里 structure term 是 `\<S>` 外套一串 major chain 的 view 的假设，与说 `\<S>` 的假设同样处理。major parent 不写 qualifier。
- 把一个结构按祖先的 concept 读（`structure "G" :: "_ monoid"`、`Units⇘monoid G⇙`，`G` 是群）：对 `G` 单独的那一次推断知道它的类型的 owner concept 时，
  把那串 view 复合到 `G` 上，复合到被点名的 concept 的类型的 owner concept 为止（`structure "G" :: "_ comm_monoid"` 也是 `group.monoid G`）；
  不知道时 `G` 照写的放进去，缺的 view 由 7.2 的那一步补。
  类型层提供"一个类型的 owner concept"与"两个 concept 之间的那串 view"两个函数。

### 7.2 直接写长名时自动插入 view

- 问题：`monoid.Units G`（`G` 是群）是类型错误。
- D 区在 stage −200 的插入 view 的那一步总是开着，排在 Isabelle 的 coercion 之前，与它并存；major parent 的 view 同时登记成 Isabelle 的 coercion，
  `Concept.thy` 不打开 `coercion_enabled`。开着 coercion 的 theory 里，−100 的 coercion 补上那一步管不到的位置：
  参数里有一个只经 concept 才知道、没有声明类型的结构时，如 `group H ⟹ monoid.Units (if b then G else H)`。
- major parent 的 view 在第一版就登记成 Isabelle 的 coercion。feature coercion 修好 Isabelle 的 coercion 之前，
  开着 coercion 的 theory（Complex_Main 打开了 `coercion_enabled`、登记了函数的 coercion map，所以 import 它的 theory 都是）里有三类文本读错：
  没写类型的 bound 变量（`∀H∈S. units H = {} ⟶ H = K` 读成 `∀x∈S. units (g2m x) = {} ⟶ g2m x = g2m K`，比写的弱，因为 view 丢掉 field）、
  只出现在多态或要推断的位置的变量，这两类不出声；一条语句拖垮另一条：报错，但报错指向别处。
  给用户的建议：binder 的变量是结构时写出它的类型；用户文档的文字见 12.10。
- 它是类型推断之前的一次改写：在一个要 concept C 的参数位置上，给的项属于 C 在 major chain 上的后代时，套上那一串 view。不用 placeholder，不改 Pure。
- 一个位置要哪个 concept，看头自己的类型：常量（含 abbreviation）、上下文里声明了类型的变量、类型槽里有类型的 bound 变量与 λ、
  D 区的 placeholder（按它记下的类型）；写出的 `(t :: T)` 也是一个要 `T` 的位置（所以 `[of G]`、`[where S = G]`、`rule_tac` 都管到）；
  参数的类型是类型变量的位置（`=`、`if`、pair、`concept`）不插；list 与 set 里面不插。
- 给的项属于哪个 concept，只看它自己：声明的、写出的、类型槽里的类型。
  复合的式子、头的类型说明不了结果的（`monoid.Units (id G)`、`fst p`、`Gs ! i`、`if`、`let`、`case`、`SOME`）：
  只当"不论文本没定下的类型取什么值，它都属于某个后代"时才套；做法是取这个参数的拷贝，把外面管得着的推断参数换成独立的固定的类型变量，
  做一次不带 coercion 的普通推断，成功且结果是 concept 的类型就是那个 concept，失败就不插。
- binder 上写的类型（展开缩写后含 concept 的类型）先抄进 λ 的空的类型槽（逐个 curried 的 binder）；之后 bound 变量的 concept 从类型槽取。
- 没有声明类型的变量：取它被给到的各位置里最靠后代的 concept，当这些位置在一条 major chain 上时；否则 Isabelle 报它自己的类型错误。
  D 区的读入造出的位置与 placeholder table 里的候选也算进去。只用 major chain，从不插类型是 concept 的 field 的 view；有两条路时取 major parent 的。没有新文句。
- 性质：普通类型推断读得出的文本一个都不改（例外：有几棵 parse tree 时可能从读得出变成 "Ambiguous input"，第 14 节第 62 条）；重复做结果不变；不依赖书写的先后；
  它单独读得出的文本，之后任何"不改动类型正确的项"的 coercion 引擎都不改它的读法。
  例外：开着 coercion 时，把 binder 上写的类型抄进类型槽可以改变一个读法：
  `∀H :: 'a grp. H = M`、`∀H :: 'a grp. Qs {H}` 从（coercion 下）读得出变成类型错误，与 `fixes H :: "'a grp"` 时相同。
- 一个 view 丢掉一个类型参数时读出更一般的类型，`definition` 里多一条 "additional type variable" 的 warning。
- 性能的要求：读入时的一次检查里、打印一个项时，每个常量只算一次各参数位置要哪个 concept、结果属于哪个；
  算好的用完就丢，不存在 theory 的数据里；一次遍历处理全部变量；读入与打印都有提前返回。
  不存的缘由：算出的结果取决于常量在当时的上下文里的类型和类型层的"一个类型的 owner concept"，两样都会变，存下来的会过时。
  这一步的时间见第 14 节"view 的插入"。

### 7.3 composite name

- 每个拥有类型的 concept X，从 X 起、长度至少二的每串 major chain 的 view 有一个 composite name `X.P`（最外层的 view 是 `Y.P`）：
  `group.semigroup G` 就是 `monoid.semigroup (group.monoid G)`。X 有 `max(0, d(X)−1)` 个（d(X) 是从 X 的类型沿 major chain 到顶经过的 view 的个数），只沿 major chain；refinement 没有；写了 `(no_type_reuse)` 的算拥有类型。
- 它只是记号：读入时展开；逻辑、定理、simp、selector simproc、Sledgehammer 都看不到它。
  不用普通的 abbreviation（它在打印时的折回早于 D 区的打印，会让 view 藏不掉、`x * y` 印不回）。
  类型层把它登记成只在内部的 print mode 下的 abbreviation（右边是那串 view），没有 `_def`（登记法与它的缘由在类型层文件 3.3）。
- 它登记在 `X.` 之下，不是名字类 key。与 field 同名报"field 不能叫它 major chain 上的 concept 的名字"的那一句；块里的 definition、abbreviation、nested concept instance 与 view 的基名同名报
  `The constant name … is already bound to the constant …`（A 区文件）。
- stage −200 的第一个动作是展开整批项里的 composite name（D 区按写法比较 structure term）。
- 打印：D 区打印的最后一步把直接套着的一串印成 composite name，走整个输出、下标里也做，取登记过的最长的一串；藏掉的 view 断开一串；
  `show_abbrevs` 关着或在 abbreviation mode 时不做；候选行也做。没有 D 区的 theory 照 Isabelle 读它；用户的 abbreviation 里提到它时照常折回。
- 报错与 warning 里照写法引的 structure term 不折（那里的常量还没有类型，D 区只折每个 view 常量都带着函数类型的一串）：
  用户写的 composite name 在那里印成它展开的那串 view，其中的 view 照常隐藏。
  例：`G` 声明成群时 `group.semigroup G` 印成 `monoid.semigroup G`，与检查过的同一个结构印的一样；`show_concepts` 开着时印成 `monoid.semigroup (group.monoid G)`（第 14 节第 63 条）。

## 8. 打印

### 8.1 保证

- 一切多态的变量与常量的类型都正确标注时，印出来的 notation 读回去就是它所来自的那个运算，绝不读成另一个候选。
- 打印时藏掉的 view、下标里省掉的 view，读入时补回来。文本有几棵 parse tree 时可能出 Isabelle 的 "Ambiguous input"，不会读成另一个项。
  读入再打印不必还原文本。检查过的项里从不印 mark。
- 打印对"什么算数"没有自己的规则，每个判断都调读入的函数；保证由构造给出，不另把印出的文本读一遍。

### 8.2 打印处的 implicit structure

- 与读入同一张列表，照打印的上下文带着的：当前证明块的 mark、命令的括号（经读 mark 的那一遍读；读不出的不算）、外层的 mark、块的结构、默认结构、类型自带的那一条。
  被印的项自己的前提从不添 implicit structure。
- 一次检查里管整条语句的 mark 只带到这次检查的末尾；检查只交回项，这些 mark 不漏到检查之外。

### 8.3 printing table

- 行由建好的表、实例的表、original constant 与被 displace 的 indexed 常量算出，缓存、去重；不是 theory 的数据，不参与合并，不由命令写。
  一行有：头上的常量、项的 pattern、key、结构的 pattern（可以没有）、给出它的 concept 的集合。名字的类型自带的那一条不给行。
  行的项的 pattern 是 entry 的项把 `\<S>` 换成新变量、作用到各槽的新变量之后的 β 范式；结构的 pattern 是其中 `\<S>` 那一位。
- λ 的 entry 照作用之后的 β 范式匹配；只有头是常量、每个槽都用到时才有行。
- 按前缀匹配：多出的参数留着作用（名字只匹配结构的参数，`monoid.mult G x` 印成 `mult x`）；
  参数不足的中缀的运算印成 section（`(*)`、`(*) x`、`(*⇘K⇙)`）；
  参数不足、又不是中缀也不是 binder 的 template，缺的参数用新的约束变量补成 λ 的语法印出，从不在项里造 λ；binder 的 template 不这样补。
  名字的项的 pattern 不带参数的位置。打印的翻译是读入的钩子的逆。
- 下标里可以省掉 K 正上方的 view，只在印出的文本定得下 K 的 concept 时：隐藏那一步推得出，或写成 `k⇘C K⇙` 且 C 在 K 的类型上
  （给出这一行的各个 concept 从最一般的试起，再按全名的次序，取第一个使 `k⇘C K⇙` 读得回来的）。
  - 隐藏那一步推不推得出，不等各个运算的写法定下来，在这样一份文本上判断：printing table 有行匹配的运算一律当作折回了的，
    只留每个匹配它的行都当作操作数的部分，它的头在各参数位置要的 concept 与它的结构都不算；binder 照折回时那样打开。
  - 这份文本留下的每一处，印出的文本里都有，所以在它上面推得出的，在印出的文本上也推得出；反过来不一定：
    有行匹配、却没有一种写法读得回来的运算照 stock 印，它的头要的 concept 这里没有算进去，别处的下标因此可能多写出 view 或写成 `k⇘C K⇙`，
    读回去仍是同一个项（第 14 节第 64 条）。
- 实例的表的 entry 给出结构的 pattern 是实例的 structure term 的行；只在那个 pattern 完全实例化时才试写出结构的两种写法；
  不带 ambient structure 的参数的 entry 印成不带下标的或 stock 的。

### 8.4 印一个运算的四步

1. 匹配 printing table 的行。
2. 不带下标的写法：在此处按运算的实际类型读 `k`、恰好选中这个运算时才印；这是唯一的规则，与 `show_types` 无关。
   名字还要求这个标识符不是固定的变量、关键字或可见的 bound 变量的名字。
   几个 key 都可以时：implicit structure 最靠前的，然后符号先于名字，然后表里的先后。
3. `k⇘K⇙`、`k⇘C K⇙` 与 `k⇩∅`：先问文法里有没有粘成一个定界符的 `k⇘`、`k⇩` 或 `k⇩∅`，有就不印那种写法
   （只在打印时现查，不缓存，登记 notation 时不查）。
   名字的 explicit form 另要两个条件：这个标识符不是当前文法的关键字；名字带下标的那条产生式在当前的文法里
   （`unbundle no concept_name_subscript_syntax` 之后不印这种写法）。
   写法：`k⇘K⇙`，否则 `k⇘C K⇙`；key 是符号的每一行另试 `k⇩∅`（它不写结构，不看这一行的结构的 pattern）。每种只在读回去恰好是这个运算时才印；
   省掉 major parent 的 view 的写法要满足 8.3 的条件，`show_concepts` 下不省。explicit form 从不要求 concept fact。
   先后：(一) K 是此处的 implicit structure（与某个生效的 mark 写出来的 structure term、或块的结构相同）的在前，列表靠前的先；(二) structure term 小的先，`k⇘K⇙` 先于 `k⇘C K⇙`，`k⇩∅` 排在 (一) 之后、(二) 的其余之前；
   (三) 同一个结构、不同的 key，照第 2 步的 key 的先后；(四) structure term 的头上的常量的全名的字母序。global concept instance 没有特别的规则。
   例：没有 mark 时 ring 的加法印成 `a +⇘R⇙ b`；`plus m n` 在那里读不回时印成 `m +⇩∅ n`。
4. 否则印 stock 的写法。concept 的机制在此处接管这个常量的短名时（读入把这个名字当 trigger shape，并且某个 implicit structure 的候选排在 Isabelle 的读法之前），
   印限定的名字（`Hilbert_Choice.inv f`），不印 `inv⇩∅ f`；这在打印时经 Pure 的一个只否决的通用的钩子从读入的候选算出。
   这只按名字判断、不看类型，与 Isabelle 自己对被挡住短名的常量一样（第 14 节第 65 条）。
- 第 2 步选中的是不带下标的写法、读回去的是类型自带的那一条时，这个运算不换成 trigger shape，留成它的常量。
  D 区在登记 template 与 theory 开头的整理时给每个 original constant 登记一个打印的翻译，
  把留着的常量印成这个 key 的不带下标的写法（参数不足时照 8.3 印成 section）。
  认这个常量的 stock 的打印的翻译因此照旧起作用（HOL 的 `∀x≤y. P`、`∃x<y. P`；2.6）。
  - 这个翻译在关掉折回时不印（报错里的候选行、符号列表），常量照旧印它的名字；
    对没有类型的常量（解析出来、还没检查的文本，没有定过写法）也不印。
  - 第 4 步的 original constant（没有一种写法读得回来），以及写出的结构里、带 placeholder 的项（报错）里的 original constant，
    由 D 区换成 trigger shape，它的 payload 的体是 ∅ index 那个专用常量之外的另一个专用常量作用到这个常量（2.2），印这个常量的名字；
    外面认它的 stock 的打印的翻译在那里不起作用（第 14 节第 44 条）。
  - 一个常量是不止一个 key 的 original constant 时，第 2 步照旧换成 trigger shape，第 4 步与写出的结构里照旧留着、印它的名字。
  - 上面这几条只管类型里没有 concept 的类型的出现处：看这个常量在这一处的类型，不看它声明的类型；
    concept 的类型包在别的类型里面（`'a grp set`）也算有。
    类型里有 concept 的类型的出现处照没有这一条时印：第 2 步选中不带下标的写法时换成 trigger shape；
    第 4 步的常量照原样留着，印它的名字；D 区登记的打印的翻译在这样的类型上不印。
    缘由：major parent 的 view 的参数与结果都是 concept 的类型，所以类型里没有 concept 的类型的出现处旁边没有 view；
    藏 view 的那一步只把 trigger shape 当折回的 notation（8.5），留着的常量在它看来是普通的常量。
    （Fable agent 2026-12-16 受作者委托定，`concept_D_open_items_2026-12-15/fable/print_views.md`；2026-12-16 量过：改之前 `sg (vgrp.vmon G) (vgrp.vmon H)` 印成 `G ⊴ H`，读回去是 `sgg G H`。）
  （Fable agent 2026-12-16 受作者委托定未签代价第 3 条时定；2026-12-16 量过：改之前借用 `≤`、`<` 之后 `∀x≤(n::nat). P x` 印成 `∀x. x ≤ n ⟶ P x`。）

### 8.5 打印的位置与次序

- D 区的打印排在 abbreviation 的折回与 case 之后、pattern 的语法之前。
  次序：定写法，有读得回来的写法的运算就折回（下标里省不省 view 照 8.3 判断）；藏 view；最后（不在 abbreviation mode、`show_abbrevs` 开着时）印 composite name。
  这一步的时间量过一次（待定第 10 条；指引见第 14 节"读入与打印的时间"）。
- 藏 view：只藏读回去会被重新插入的 view，不计类型地判断，不看 `coercion_enabled`；看得见的 view 不帮着藏别的；Isabelle 的 coercion 插进来的 view 照原样印。
  折回的 notation 的操作数上的 view 不藏（`hom_to (ordered_group.group O)`；第 14 节第 66 条）。
  直接套在折回的 notation 上面的那个 major parent 的 view 也不藏，它外面的 view 照常藏：
  `units (grp.mon (rng.add R))`（`units` 是块外定义的常量，参数的类型是 `'a mon`）印成 `units (grp.mon add⇘R⇙)`，不印成 `units add⇘R⇙`；印出来的读回去是同一个项。
  缘由：折回时的写法是按运算的完整类型验过读得回来的；紧挨着它的 view 藏掉之后，文本在那里给它的类型就变了，读回去可能挑成另一个候选。
  留成常量的 original constant（8.4）碰不到这两条：它只出现在类型里没有 concept 的类型的地方，旁边没有 view。
  藏 view 的那一步遇到 trigger shape 直接答"定不出 concept"，不为它做类型推断（推断也只能答这个）。
- 一条规则的结论里有一个 view 下面的变量、而目标在那里是实例的 source 时，规则用不上，打印藏着 view，看不出为什么；
  办法是打开 `show_concepts`（8.6），或靠 TAT 的 notice（9.5）。
- 不另设按上下文的缓存；需要时只在一次读入或打印的调用里记。

### 8.6 `show_concepts`

- session `Concept` 的配置选项，默认关。开着时：带结构的行不印不带下标的写法；下标里不省 view；隐藏 view 关着；
  两个及以上直接套着的 view 印成 composite name，下标里也算；original constant 不受影响。
  所以那时印出的不带下标的符号或名字一定不是某个结构的运算。块里声明的类型那时也印 Isabelle 读得出的长名（10.7）。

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
  默认只列符号，`print_concept_notations!` 也列名字。
- 版式：没有标题；按 key 分组，不按 concept 分组；一个 key 一条时一行：key、四个空格、`类型  ↝  项`（`↝` 两边各两个空格）；
  几条时 key 独占一行，每条缩进两格；一个 key 下的 `↝` 对齐（看到的列数，`⇘`、`⇙` 各算一列；类型长到折行的那一行不参与），不同 key 之间不对齐。
- key：符号写生效的 template 的标注（`infixl ‹*› 70`、`‹𝟭›`、`binder ‹⨆› 10`；由 2.7 的那个函数从产生式写出），名字写裸名字；
  先符号（按定界符的序列比）、再名字（字母序）。
- 一个 key 的几条就是读入在此处查它得到的候选的列表，先后相同，类型自带的那一条排最后（保留它的 schematic 类型变量）；一个 implicit structure 里有两个意思的两条都列。
  类型按结构的类型实例化。项用 stock 的写法（关掉 D 区的折回、排除这个 key），隐藏 view 照常。
- 一张表之内：自己的 entry 按 build position 从大到小，然后拿到的 entry 照第 1 到 5 类。
- 唯一的一条是类型自带的常量的 key 不列（group 的块里不列 `+`）。
- 没有可列的时 `print_concept_notations` 只印一行（12.7）；自动的打印什么都不印。
- 例，group 的块里：

  ```
  infixl ‹*› 70
    'a ⇒ 'a ⇒ 'a     ↝  monoid.mult \<S>
    ?'a ⇒ ?'a ⇒ ?'a  ↝  times
  ‹𝟭›    'a  ↝  monoid.one \<S>
  ```

## 9. 接口

### 9.1 Pure 的改动（都是通用的）

- 读入：把名字变成项的那一步里一个在 stock 之前问的钩子；让选定的 syntax constant 的头带定界符的位置；把位置的表交给 term check；
  能交回改过的上下文的 term check。
- 文法：按条件整个去掉产生式并交回被去掉的；从产生式印出 mixfix 的标注的那一段拆成单独的函数（印法不变）。
- 新 mixfix 声明的钩子；"写出的类型是不是 concept 的类型"的钩子；locale 表达式的 `for` 子句的变量重读一次（import 进来的参数只做认证）。
- 别名的只观察的钩子；块里的 `notation` 的钩子；常量与类型的打印各一个只否决的钩子。
- 打印器把 type constructor 换成名字时问短名的钩子（10.7）：在 `Proof_Context.extern_entity` 里问，`extern_type` 不变，`names_long` 开着时不问。
- mark 进上下文时的只观察的钩子（8.7）：`Proof_Context.add_marks` 存下至少一个 mark 之后、`Proof_Context.read_bracket` 装上括号之后各调一次，
  参数是这时的上下文，钩子不能改它。把 mark 从槽的一格挪到另一格的（进证明块、括号并进证明）与"正在读的语句"那一格不调。
  用 `add_marks` 搭试读用的上下文的 ML 代码先把上下文设成不可见，那一次不算一条命令的 mark 生效。
  为读语句的 `(is …)` pattern 搭的上下文也不调（它要可见，pattern 才有 markup）：Pure 另给一个只存 mark、不调钩子的函数，读 pattern 的两处用它；
  语句的 mark 只在它的上下文得到它们的那一处生效一次。
  `concept_instance` 用 `store_marks` 存它自己的 mark，在它交出的上下文上（mark 已并进外层、括号还在）自己调这个钩子，所以它的整张列表里括号在前（8.7）。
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
- clause 自己的 `for` 上的类型（4.8）：`Specification.prep_specs` 封闭一条 clause 时用这条 clause 自己的上下文（它的 `for` 的变量带着类型固定在里面），不用命令的上下文；
  `Logic.close_prop_constraint` 于是把写出的类型加在这个变量的每个出现处，它对上下文里已有类型的自由变量本来就这样做。
  经 `read_multi_specs`、`check_multi_specs` 读 clause 的命令都如此（4.3 列的那些）；`definition`、`abbreviation`、`axiomatization` 与语句的 `for` 原来就有效。
  与 concept、mark 无关。Isabelle 原来读了这个类型，parse 有歧义时也用它挑 parse tree，检查时却不用，写了不出声。
  （Fable agent 2026-12-20 受作者委托定；写进设计：作者 2026-12-21 14:15:56 UTC「批准」。）
- 块里的 `record` 用的两个钩子（2.4）：包在 local theory 里声明常量时问的钩子（有包接管常量的短名时交回登记的函数，A 区应答）；
  读一个裸名时问"有包把它读成哪些常量"的钩子（record 语法读字段名用，D 区应答）。
- mark 是 Pure 的常量，只在一次检查里存在，Pure 在检查的出口去掉；存 mark 的槽在证明上下文里（当前证明块、外层语句、类型短名用的"正在读的语句"）；
  语句的元素里多一种 structure 元素；命题后面的 `(structure)` 记在输入的标注上；locale 一族有一个拒绝的标志；
  括号经命令的 transition 里的一格与读命令时的一次预扫描传递，够不着的命令由 Pure 报错。
  Pure 的 mark 常量只包着用户写的项：命题 `C K`，或 structure term 连同写出的类型（`K :: T`）；
  哪个常量是 concept 谓词、写出的类型是哪个 concept 的，由 D 区在 stage −200 判（"是不是 concept 的类型"由上面那个钩子答）。
  所以 Pure 只认识"当作结构的项"，不认识 concept。
- 类型一侧：parse 时问一个名字是不是 key 的钩子、块里声明类型时问的钩子、类型名的 stand-in 的编码与解码、换掉 stand-in 的函数（第 10 节）。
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
  一条语句拖垮另一条（两段各自读得出的文本放进同一次检查就报错，报错指向别处），这三类不再读错；D 区插 view 那一步读得出的文本读法不变。
- mark 的 structure term 写进候选的那一份与它写出来的那一处类型相等（5.5），不为此向 coercion 提要求。靠的是接口已有的三条（coercion 的计划 7.3、7.5、11.2）：
  - node kind 定下一个 node 时交回的项（coercion 的计划叫 decided term）里写在常量上的类型与这个常量的新实例合一，是等式；
  - stage −200 写下的推断参数，在这一批里与每个这样交回的项里是同一个；
  - 加在一个项上的类型是 coercion 的目标（当场代入的候选的常量上写的类型也是）；type constructor 相同、又没有 coercion map 的两个类型之间，
    这就是各个类型参数相等，由引擎不经 coercion map 直接合一的那一步得出（coercion 的计划 7.5 的 F2）。
    concept 的类型都没有 coercion map。
  修好的引擎下两处都带 concept 的 type constructor 而测出不等时，是 coercion 一侧的缺陷，报给 coercion，D 区不绕。（Fable agent 2026-12-16 受作者委托定。）

### 9.3 与 A、C 区

- A 区与 C 区的声明命令调 3.7 的检查函数。读 header 的次序与要求见第 6 节。
  类型层提供"一个类型的 owner concept""两个 concept 之间的那串 view"与 composite name 的登记。
- C 区用到的：instance context 里的名字类 key、实例的表、`concept_instance` 的 mark（4.6）、只问类型对不对得上的读法（5.9）、
  声明类型时说"在哪里"的那一格（10.3）。

### 9.4 dot syntax（不启用）

- 启用时：field 的访问与 notation 的挑选用同一个 deferred node 接口（dot_syntax 在 feature coercion 上重建之后）。
- `t.x`（`t` 的类型是 concept 的类型）由 dot_syntax 读，只看名字 `x` 与 `t` 的类型：读成名字 `x` 按类型读（5.4）的读法，不算实例的表。
  不问 mark、块的结构与默认结构；`t` 的类型推不出时是 dot_syntax 的报错。
- 候选由 D 区按类型读的那个函数在 dot_syntax 问到时现算；concept 不把表里的 entry 抄进 dot_syntax 的登记表。
  所以读得到的就是各张 static notation table 里的名字类 key（2.4）：带名字的 field、类型是 concept 的 field 的名字、nested concept instance 的名字、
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

- 一个 TAT 的 node（Theorem 等）里有 concept 谓词 `C K`，某个出现处读成了 Isabelle 自己的读法（符号或名字类 key；名字读成自由变量的也算），而 C 提供它、且那个读法类型对得上时：
  每个 node 一条 notice，直到项改变；逐个出现处判断。D 区提供这个判断的函数。名字类 key 同样；语句被 Isabelle 拒绝时这个函数也要能答。
  notice 的文字已由 TAT 拟、作者批（TAT 的 `CONCEPT_NODE_PLAN.md` 第 12 节，D65，2026-12-14）。
  只看不写结构的出现处：写了 `k⇩∅` 的与写了结构的不算（Fable agent 2026-12-16 受作者委托定）。
- Isabelle 拒绝一条语句（Theorem 的语句、Inductive 的规则）时：node 的字段里写了 concept 的类型、语句 parse 出来没有 structure mark、
  又写了没有 implicit structure 提供而不带下标的 concept 符号，TAT 在 Isabelle 的消息后补一句，说哪个字段的哪个符号没读成结构的、怎样写；语句读通时不说
  （TAT fc96c6c，作者 2026-12-23 批；文字在 TAT）。
- TAT 读入 Lemma node 后回显给 agent：开着 `show_concepts`，列出每个变量的类型（带 sort），在这条语句为它的证明建的上下文里印。
  D 区提供选项、印符号列表的 ML 函数与这个条件。
- TAT 与 AoA 都有一个打印一个 node 上的符号列表的工具；AoA 在每个 agent（含子 agent）开始时印一次；与 8.7 共用 ML 函数。
- strict mode 下块外新写 Isabelle 的三种旧写法报错（2.11）。
- TAT 的 Inductive：rule 自己的 `(structure)` 记在那条前提的输入上（`Syntax.add_structure_mark`，与 Theorem 的前提相同）；
  `Specification.read_multi_specs`、TAT 自己的 parse 与 `Inductive.add_inductive_cmd` 读同一个 `multi_specs_cmd`，读法相同；
  公共参数从 rule 的 `for` 挪到命令的 `for` 不改变读法（4.8）。

## 10. 块里声明的类型的短名

### 10.1 本质

- 块里声明的类型的短名只在声明它的 concept 拥有的 type world 的 notation table 里，不在 theory 的类型签名里，没有全局的缩写。
- 一个裸写的类型短名的意思只由此处的 implicit structure（mark 给的与块的结构）决定；打开一个块什么都不做；
  不开块的 `lemma structure "G" :: "'a group" shows …` 一样可用。
- 声明短名只在 concept 的块里行；locale、class、`context fixes …`、`instantiation` 里的声明照 stock（`Extra variables on rhs`）。
  读短名在这个 concept 的 mark 生效的任何地方都行，`context fixes G :: "nat cm" (structure) begin … end` 里也行。
- 没有结构提供、或几个结构读法不同时，退路是写展开后的类型；有全局实体的类型可以写全局的名字。

### 10.2 entry

- 一条 entry 记：声明的 concept、短名、用户参数的个数、右边（用户参数按位置存为 schematic 变量，concept 的类型参数存为带 concept 的 sort 的固定的类型变量）、
  位置与序号、声明它的 theory、它取代的 entry 的集合。
- 三种来历、同一种 entry：提到 concept 的类型参数的 `type_synonym`（没有 theory 的实体，`q ↦ 'a list`）；
  带隐藏的参数的类型（下游 `local_datatype` 在块里声明的、构造子的类型提到 concept 的类型参数的 `datatype t`，`t ↦ 'a monoid.t`；
  `localized_record` 在块里声明的、字段的类型提到 concept 的类型参数的 record，`'b act ↦ ('b, 'a) group.act`，连同它的 `act_scheme`；
  12.8"结构的类型还不知道"那一句对它们用类型的变体）；
  块里照 stock 声明的其余类型（`tr ↦ monoid.tr`），块里不再做 stock 的别名。
- 后果：
  - `monoid.tr` 在它自己的块里印成短名（10.7）；印出来的 arity 里也是短名，下一条那些地方读回去要写长名；
  - 只认 type constructor 的名字的地方（`@{type}`、`\<^type_name>`、`\<^Type>`、`induct … type:`、`datatype_compat`、`type_notation`、`type_alias` 的目标、
    `hide_type`、`instantiation`、arities、`copy_bnf`、`lift_bnf`、代码生成）忽略短名、要写长名：
    写了短名时是 Isabelle 的 `Undefined type name`（没有 12.8 的那两行），Isabelle 有同名的类型时悄悄读成它（第 14 节第 68 条）；只认整个类型的地方（`\<^typ>`、`@{typ}`、`typ`）看得到短名；
  - 新增的拒绝：`typedecl`、`typedef`、不提类型参数的 `type_synonym` 的名字与同一个类型上已有的短名意思不同时被拒绝；
    不加新 leaf 的 refinement 的块里声明一个与祖先的 datatype 同名、而构造子的名字不同的 datatype 也被拒绝；
  - 块里声明的每个类型名在之后的 theory 里都成为 key。用户看得到的只有一处：没有结构提供这个名字的地方，项里写这样的类型时，
    报错少了 stock 的 `Failed to parse term` 那一行，并且在检查时才报（第 14 节第 69 条）。

### 10.3 声明

- Pure 的一个钩子：答案是登记的函数本身或"没有"；在三处问：声明类型的基本的那一步（取代 stock 的别名）、
  声明类型缩写时（右边提到块里固定的类型变量、没有 schematic、变量都是参数或固定的时）、下游的包（在决定把类型参数藏起来之前问）。
  "没有"走 stock 的路与 stock 的报错。
- 给了短名之后不读回检查；不因名字读成别的类型而拒绝声明。类型的短名这一侧按名字拒绝的只有三种：10.4 的第 3 条、第 5 条，与某个 concept 的类型同名；
  包生成的常量另照名字类 key 的规则（3.5，见下）。
- D 区登记在这个钩子上的函数读一格"在哪里"（在 concept C 里、在实例 x 的 instance context 里、在外面）：C 的块里，声明提到的块里固定的类型变量都是 C 的类型参数时登记
  （一个都不提的也登记，如 `datatype tr`、`typedecl u`），有一个不是 C 的类型参数时答"没有"；concealed 的类型不给短名；
  instance context 里第一处答"没有"、后两处报专门的错；别处答"没有"。
  entry 是 theory 的数据，在声明的块、重开的块、`(in …)` 与块外都一样。
- instance context 里依赖它固定的类型变量的声明第一版拒绝（与 Isabelle 在 `context fixes` 里一样；第 14 节第 70 条）；别的照 stock（短名只在那个块里）；
  与实例的 concept 提供的短名同名的类型可以声明，从声明起到块结束读成它。
  但包为它生成的常量是名字类 key（2.4）：实例的结构的类型上已经有同名的常量时（如实例的 concept 的块里同名的 datatype 生成的 `case_tr`），
  这条声明按 3.5 被拒绝（12.3 那几行）；换一个名字（第 14 节第 73 条）。
- 经表读的类型（提到类型参数的 `type_synonym`、带隐藏的参数的类型）带 mixfix 时第一版在登记前拒绝。
  stock 的路的块里的类型的 mixfix 照旧进 theory 的文法、处处可读、不看 mark；所以这样的类型，短名要有结构提供才读得出，记号不用（第 14 节第 67 条）。

### 10.4 表的规则

1. key 属于声明它的 concept，只在它与后代的块里、或标为它们的结构上能裸写。
2. 一个 concept 的 type world 的 notation table 只并 major parent 的、与 header 里整条说 `\<S>`（可套 major chain 的 view）的假设的这张表；
   类型是 concept 的 field、说别的结构的假设、不带参数的 nested concept instance 都不带类型短名；
   并时按 parent 的类型代入 concept 的类型参数。合取里面的不算。
3. 一个结构的类型上一个 key 一个意思：不新加 leaf 的 refinement 只能新增 key；不相干的 concept 在结构的类型重叠处要一致；
   拥有自己的类型的 concept 可以给继承的 key 新意思，只对自己的类型。
4. 两条 entry 意思相同：代入到同一个结构的类型后完全展开的类型相等，用户参数的个数相等；两个各自声明、展开相同的缩写不冲突。
5. 同一个 concept 再声明同一个短名：同一个 theory 里报错；后来的 theory 里新 entry 取代旧的。
   一条 entry 算数当且仅当没有存下的 entry 列它为被取代的；数据只增，合并取并。
6. 第 3、5 条在声明处查，拒绝命令；经 header 的 parent 与假设带来的、或 theory 合并后才出现的冲突在声明与合并时不查，读到时报。
   同一个 concept 在两支 theory 里各绑一次、合并之后两条都算数时，读到这个短名报歧义，首行说出这个 concept 与那几支 theory（12.8）。
7. 与 Isabelle 的普通类型同名的短名照常声明、不警告，普通的声明也不因它被拒；有结构提供这个名字的地方读短名，Isabelle 的类型不是候选、不报错。
   唯一的例外：在结构生效之后、它的范围之内声明的类型，从它的声明起读成它。
   判定：每个结构生效时记下类型的名字空间，比较那时与现在对这个名字的读法；块自己的结构与 theory 的读法比。
   concept 的块声明一个短名时，块的结构对这个名字从这条声明起算，所以之前的别名不遮住后声明的短名。
8. 短名与某个 concept 的类型名相同（`group`）在声明处拒绝。
9. 类型的表与项的表分开；并哪些表出自同一个函数。theory 的数据存各 concept 自己的 entry，不存建好的表；查一个名字时现找，不缓存。
- 一处一个读法：此处提供这个名字的每个 implicit structure 必须读成同一个类型，否则报错并列出各读法；它们的先后对类型不起作用；有未定的参数的读法按写的样子比。
  后果：monoid 的块里只要语句标记了另一个类型不同的 monoid（如 `nat monoid`），`q` 就不能裸写，两边都要写展开的类型；两个同类型的结构读出同一个类型，不算冲突。
  例外：写在那个 mark 前面的 mark 自己的类型里，`q` 仍读成块的（10.6 末条）。
- 与项一侧不同：没有带下标的写法；不按类型挑（读法不同就报错）；
  不按参数的个数挑，个数不对报错、不退回 Isabelle 的同名类型（如 concept 有零元的 `list` 时写 `nat list`）。
- datatype 包的递归出现读成新 entry：块自己的 entry 遮住并进来的；块的结构盖住更早的 theory 的类型；短名比更早的别名新。

### 10.5 读法

- parse 时，在认类型名的那一步之前问钩子这个名字是不是 key；是就造一个 stand-in 的 type constructor（带短名与位置），不报 markup；
  带点的名字从不是 key；翻译规则里不问。stand-in 不会与真类型相撞，漏出去时是 `Undeclared type constructor`。
- 单独读的类型：在读类型的函数里、每棵语法树各自换掉，所以那个函数从不交回 stand-in；没有结构提供这个名字的地方，stock 的报错与 markup 照旧。
  不经那个函数而到类型检查的类型（HOL 的 record 语法）由 stage 0 之前额外的一步换，用的是读类型的函数用的同一个钩子（换 stand-in 的函数，10.8）。
- 项里的类型（`(x :: q)`、`TYPE(q)`、binder 的类型、mark 自己的 structure term 里写的类型）在 D 区 stage −200 的那一遍里换。
  项里没有写 mark 的一批处处的 implicit structure 都相同，在开头一次换完。有 mark 的一批里：
  - mark 自己的 structure term 里写的类型：读到这个 mark 时换，只用排在它前面的 implicit structure（10.6 末条）。
  - 其余的类型（binder 的类型在内）：全部 mark 读完之后、读 trigger shape 之前换，各用范围盖住它的全部 mark（4.7 的第 1 到 5 级），写在它后面的也算。
    被一个 binder 限住的 mark 的范围只是那个 binder 的体（直接套在一起的 binder 算一个，写了类型的 binder 也在内，4.3），盖不住写在这个 binder 上的类型；
    写在体里而管整条语句的 mark 盖得住；写在 clause 里、没有被写出来的 binder 限住的 mark 的范围是整条 clause（4.3、4.8），clause 里写的 binder 上的类型它都盖得住。
  - 读 mark 要用的 binder 的类型：binder 的体里有 mark（含注解）的 structure term 提到这个 binder 的变量时，读那些 mark 要用它的槽（5.5），这个 binder 的类型多一条要求。
    它里面每个有 mark 提供的短名，都要有排在这个 binder 前面的 implicit structure 提供：
    在这一处写一个 mark 时读它的 structure term 的那一批（4.7 的第 2、4、5 级，命令的括号，写在这个 binder 前面、范围盖住它的 mark）。
    只有写在这个 binder 后面的 mark 提供时报错（12.8），有 Isabelle 的同名类型也不退回它；写在后面的 mark 照它写的样子判断（10.6 末条）。
    读到这个 binder 时先用那一批读它的类型、抄进槽（7.2），然后才读它的体；全部 mark 读完之后它照上一条再读一次，
    提供者读法不同照 10.4"一处一个读法"报错，所以抄进槽的类型就是最后读出的类型。
    体里没有这样的 mark 的 binder，读 mark 时用不到它的槽。
    （这一条与 10.6 末条：Fable agent 2026-12-14 受作者委托定。）
  - "写在前面"照 4.7 的书写的先后；注解排在它管的 `t` 之前，所以 `t` 里的类型看得见这个注解。
  - 后果：把一个短名换成它在那里读成的类型，这一批读出来不变。
  - 例（monoid 的块里有 `type_synonym q = "'a list"` 与 `type_synonym mq = "'a list monoid"`，语句在块外）：
    `(x :: q) = x ⟹ monoid (H :: nat monoid) ⟦structure⟧ ⟹ True` 里 `x :: nat list`；
    `(∀y :: q. y = y) ⟹ monoid (H :: nat monoid) ⟦structure⟧ ⟹ True` 里 `y :: nat list`（没有 mark 提到 `y`）；
    `∀G :: nat monoid. monoid G ⟦structure⟧ ⟶ (∀y :: q. y = y)` 里 `y :: nat list`；
    `∀G :: nat monoid. ∀y :: q. monoid G ⟦structure⟧ ⟶ y = y` 里没有结构提供 `q`（`G` 的 mark 被 `∀G y` 这一串限住）；
    `(∀G :: mq. monoid G ⟦structure⟧ ⟶ P G) ⟹ monoid (H :: nat monoid) ⟦structure⟧ ⟹ Q` 报错；
    `monoid (H :: nat monoid) ⟦structure⟧ ⟹ (∀G :: mq. monoid G ⟦structure⟧ ⟶ P G)` 里 `G :: nat list monoid`。
- 换的时候：每个提供它的 implicit structure 给一个读法（先查参数的个数，再同时实例化）；读法都相同时取它；不同时报错列出；
  没有提供者时用 stock 的读法，没有全局的类型时在 stock 的报错后加两行提示（12.8）；
  例外是上一条与 10.6 末条说的两处：那里只有写在后面的 mark 提供这个短名时报错。
  有结构提供这个名字的地方从不退回 Isabelle 的同名类型，参数的个数不对或类型参数未知时也不退回。
- 每个换掉的 stand-in 报指向它的 entry 的 entity markup（右边是全局的构造子的报那个构造子的）；项里的类型的 markup 经 D 区的通道从 stage −200 报。

### 10.6 读类型时看得见哪些 mark

- 一个类型看得见读它时生效的 mark 与块的结构。块的结构：concept 的块里是 `\<S>`；instance context 里是实例的 structure term，
  它里面有 `\<S>` 时再加 ambient structure（类型从那个项里取）；concept 的类型参数从结构的类型取；两者读法不同时报错。
- 项里的类型看得见 4.7 的第 1 到 5 级。
  mark 自己的 structure term 里写的类型只看得见其中排在这个 mark 前面的（本节末条），读 mark 要用的 binder 的类型另有 10.5 的那条要求。
  有 mark 的一批里读类型短名的时间：在空闲的机器上量过，用短名与写全类型相差在两次测量之间的波动之内（每条语句 0.4 至 0.55 ms 里差 0 至 0.06 ms）；
  比加入短名之前的版本（contrib/concept 4e212e1）每条多 0 至 0.1 ms。作者 2026-12-15 08:10 UTC 看过这些数，答「可接受」。
  语句头上的类型照检查读写在前面的 mark 之后（2026-12-16 量，`concept_D_open_items_2026-12-15/TIMING9_SUMMARY.md`）：
  短名在 mark 之后的语句头每条多 0 至 0.07 ms（基准 0.6 至 1.1 ms）；Fable agent 2026-12-16 受作者委托接受。
  这个数跨构建量，三个 mark 的那一行只有一轮干净的数。
- 语句头上的类型（`fixes`、`constrains`、`obtains`、mark 自己的类型）看得见外层的 mark 与同一条语句里写在前面的元素的 mark；命题看得见语句的全部 mark。
  看不见后面的 mark 时，悄悄读成块的或全局的同名类型，不加检查。
- 一个元素的 mark 在它声明并 parse 之后生效：`fixes … and …` 在每个 `(structure)` 的变量与每个 structure 子句之后切开，短格式的 `for` 同样；
  写在前面的元素里引号中、不在 binder 里的 mark 也算。
  例：`lemma fixes G :: "nat monoid" (structure) and x :: q shows …`，`q` 读成 `nat list`。
- 读语句头上的一个类型时，写在它前面的 mark 照检查读 mark 的那一遍读（5.1、5.5），只是没有写在它后面的：
  按书写的先后，每个 mark 的 structure term 连同其中的 key 与类型短名用排在它前面的 implicit structure 读，它的 concept 与结构的类型取读出的。
  照 5.10 由候选定 concept 的 mark 也这样定出 `C`，对这个类型就是 `C e`。
  例（monoid 的块里有 `type_synonym q = "'a list"`，没有全局的类型 `q`）：`lemma fixes G :: "nat group" assumes "sub⇘G⇙ K" (structure) fixes x :: q shows …` 里 `q` 读成 `nat list`，
  与写成 `assumes "group (group.sub G K)" (structure)` 时相同；`obtains x :: q`、`constrains`、写在这个 mark 后面的 `structure "M" :: "q monoid"` 同样。
- 这一遍只为读这个类型，不是对 mark 的检查（4.1）：不报 mark 的错、不报 markup，读出的不留给语句；mark 仍在语句的那一次检查里读、在那里报错。
  它用的是读到这个类型时已有的：写在这个类型后面的变量那时还没有声明。一条语句头里几个这样的类型、几个 mark 时的数见第 14 节第 95 条。
  那时读它出错的 mark、照 5.10 定不出 `C` 的 mark，对这个类型不算提供者；结构的类型那时定不全的照下面"mark 的类型参数还不知道"那一条。
  （这两条：Fable agent 2026-12-16 受作者委托定。）
- 命令单独读的类型看得见命令读它时生效的 mark。看不见的三处：
  证明命令的 `for` 看不见它自己的命题里的 mark；短格式的 `for` 看不见 `if` 的引号里的 mark；
  `concept_instance` 的参数的类型（`for` 的变量的、`if K: "类型"` 的）看不见这条声明自己的参数带来的 mark（第 14 节第 72 条）。
- 没有语句头的命令上的括号管命令读的一切，含写在括号前面的类型。
- header 的项（`assumes`、`where`）里的类型看得见 concept 将要有的 type world 的 notation table。header 的 `+` 项的类型不能用短名（A 区文件）。
- Isabelle 把语句头上的类型读两次；两次看得见同样的 mark，读法一致。
- mark 的类型参数还不知道（写了 `_`，或对它的 structure term 的那一次推断（5.5）定不全它的类型，如 `C K` 的 `K` 是没有声明类型的变量）：
  - 项里：不报错（例外见第 14 节第 33 条：共用推断参数之前读的短名）。这个 mark 的 structure term 的类型里还不知道的部分各是一个推断参数，经这个 mark 读出的类型里用的就是它们
    （`monoid G ⟦structure⟧ ⟹ (x :: q) = (y :: q)`、`G` 没有声明：`G :: 'a monoid`，`x`、`y :: 'a list`）。
    这个类型里已有的别的 mark 的推断参数（经写在前面的 mark 读出的短名带进来的）原样留着。写在另一个 mark 的 structure term 里的注解也一样。
    - 共用：推断参数按 structure term 分，"同一个 structure term"照 4.7。一个 mark 在它管的各处用同一套；
      写在同一个 structure term 上的几个 mark（同一个 concept 的、major chain 上不同 concept 的、refinement 的）各自套上 major parent 的 view 到同一个 concept 的类型之后是同一个类型，
      共用一套，所以它们读出同一个类型、不算冲突，与书写的先后无关。
      给类型参数加了 sort 的 refinement 的 mark 也一样：共用时几个 sort 取交，合一造出的类型变量也是推断参数
      （`mo G ⟦structure⟧ ⟹ monoid (G :: (nat ⇒ _) monoid) ⟦structure⟧ ⟹ (x :: q) = x`，`mo` 给 `'a` 加了 `order`：`x :: (nat ⇒ 'a::order) list`）。
      不同的 structure term 各有各的，stage −200 从不把它们合起来：两个这样的结构（块的结构也在内）都提供一个意思用到类型参数的短名时照 10.4 报歧义，
      没定的部分印成 `_`，即使类型推断后来会给两者同一个类型。
    - 约束：读法实际用到这些推断参数的 mark，stage −200 在它写的地方把它的 structure term 约束到 mark 的 concept 的类型（带着这些参数），
      所以这些参数就是类型推断给这个 structure term 定的类型；没有用到的 mark 不加约束。
    - view：D 区只加这个约束，不自己插 view。这个约束与写出的 `(t :: T)` 一样是一个要 `T` 的位置（7.2）：structure term 属于 mark 的 concept 在 major chain 上的后代时，
      插入 view 的那一步把那串 view 插在约束与 structure term 之间（`monoid (G :: _ group) ⟦structure⟧` 是 `monoid ((group.monoid G) :: 'a monoid)`）。
  - 单独读的类型里报错（12.8），只对意思用到 concept 的类型参数的短名报（`colour ↦ monoid.colour` 照常读）；几个这样的结构都提供这个名字时只报第一个。
- HOL 的 record 类型语法 `⦇f :: q⦈` 写在项里时，短名只看上下文的 implicit structure，不看同一个项里的 mark（悄悄地）；
  文档的 `@{typ}`、record 的 field 的类型、concept 的 header 把短名印成展开的。
- `monoid.q` 写不出；翻译规则里的类型名不经表读（第 14 节第 68、71 条）。concealed 的 BNF 的类型没有短名（用户看不到这一点）。
- mark 自己的 structure term 里写的类型（`(structure "K :: q")`、`structure "K :: q"`、`C (K :: q) ⟦structure⟧`、注解的 `⟦structure: C (K :: q)⟧`）：parse 时造 stand-in，读这个 mark 时换，
  在找它的 concept、读它的 structure term 之前（它的 concept 可以正是从这个类型来的：`(structure "K :: hm")`，`hm ↦ 'a monoid`）。
  用的是读它的 structure term 里的 key 的那一批 implicit structure（4.7、5.5）：第 2、4、5 级，命令的括号里排在它前面的，同一批里写在它前面、范围盖住它的 mark。
  有排在前面的提供这个短名时照它们读，不问写在后面的 mark。
  没有排在前面的提供它、而写在这个 mark 后面、范围盖住它的 mark 提供它时报错（12.8），有 Isabelle 的同名类型也不退回它；
  这一句里写在后面的 mark 照它写的样子判断（读到这个短名时它还没有读）：范围按它的 structure term 里写出的被绑定的变量定，不是 4.3 的读出的 structure term；
  concept 取写出的，要读了类型短名才知道 concept 的 mark 不算；是不是同一个 structure term 也按写的比。
  照 5.10 由候选定 concept 的 mark（`sub K ⟦structure⟧`）也不算；头是写明的常量的（`group.sub G K ⟦structure⟧`）算，concept 取头给出的。
  这个 mark 自己与写在同一个 structure term（照 4.7）上的 mark 不算提供者。此外没有提供者时照 10.5 用 stock 的读法。
  与写在语句头上或命令的括号里、写成 `"K" :: "q"` 的 mark 自己的类型只在这一处不同：那里看不见后面的 mark，悄悄读成块的或全局的同名类型（上面"语句头上的类型"一条）；
  括号里的（`(structure "G" :: "q monoid" and "H" :: "nat monoid")`）看得见外层的 mark 与括号里写在它前面的 mark，看不见括号里写在它后面的与 clause 里的。
  检查之前读别的单独读的类型要用到这个 mark 时（语句头上写在它后面的元素、命令单独读的类型），它的类型在那时只用排在它前面的读出；
  那时还看不到写在后面的 mark，上面那个错到检查时才报。
  它的类型参数还不知道时照上一条。
  例：`monoid (H :: nat monoid) ⟦structure⟧ ⟹ monoid (G :: q monoid) ⟦structure⟧ ⟹ …` 里 `G :: nat list monoid`；
  `monoid (G :: q monoid) ⟦structure⟧ ⟹ monoid (H :: nat monoid) ⟦structure⟧ ⟹ P` 报错；`lemma structure "G :: q monoid" shows True` 没有结构提供 `q`。

### 10.7 别名与打印

- concept 的块与 instance context 里，对此处有结构提供的短名写 `type_alias` 报错，不论目标；没有结构提供、但别名的全名已经是一个类型也报错；
  包给它自己的新类型做的别名（目标是自己的全名）两者都免。
- 块外（有 mark 的上下文）：指向这个结构生效时这个名字读成的那个类型的别名不起作用；命令照常执行，在这条别名之后这个结构仍提供这个名字时印 warning。
- 打印：有结构提供 `u` 的地方，别的名叫 `u` 的类型印成下一个读得回去的写法（如带 theory 名的全名）；
  经 Pure 的那个只否决的钩子，它的判断与读入用的是同一个。
- 块里走 stock 的路声明的类型（`tr ↦ monoid.tr`）在有结构提供 `tr`、且 `tr` 在那里读回去正是这个类型、参数相同的地方印成 `tr`，
  照"读回去是同一个东西才印短的"（8.1）。不在 D 区的 term uncheck 里做：单独印的类型与项里的类型只在打印器把 type constructor 换成名字的那一步相遇。
  - 那一步经 Pure 的一个钩子问短名（9.1）；`names_long` 开着时不问。只认 type constructor 的名字的地方（`@{type}`、代码生成的消息）不经这一步，照旧印长名。
  - D 区的答：type constructor 的 base name `x` 是 key、不是当前文法的关键字（8.4 第 2 步对名字的同一个条件）、
    此处有提供者提供它，各提供者的 entry 意思相同、不要类型还不知道的结构的类型，并且那个意思正是这个 type constructor 作用到 entry 的参数上时，答 `x`。
    判断与读入共用一个不报错的核心（读入的三种报错由它的结果报出），不在 `try` 里调读入：歧义的报错在造文句时就印候选的类型，会无穷地问下去。
  - `show_concepts` 开着时印长名（8.6）。
  - 带隐藏的参数的类型照旧印长名（`'a monoid.t`）：短名丢了一个参数，名字做不到。
  - 检查给每个原子的类型做的 typing report（PIDE 的悬停提示）在检查交出的 context 里印，与检查的报错相同，看得见这一批的 mark；
    一次检查里提供者只读一次，不设按上下文的缓存（8.5）。
  （Fable agent 2026-12-16 受作者委托定待定第 15 条时定，`concept_D_open_items_2026-12-15/fable/stock_type_short_print.md`。）
  提到类型参数的缩写读完就展开，从不折回（与 Isabelle 自己的缩写相同）。

### 10.8 与 D 区其余部分的接口

- D 区提供：存 mark 的槽的"正在读的语句"部分；每个 mark 的 concept 与结构的类型（不知道时没有）；给出此处全部 implicit structure（块的结构与 mark）的函数；元素的切开。
- 读法的函数收一条条"提供者"的记录（concept、结构的类型、"生效时的读法"的函数、写出的形式、位置），每个结构每个 concept 一条；
  D 区把 mark 转成记录，打印、项的读入与类型的读入共用这个转换；D 区登记四个钩子（换 stand-in 的函数、别名的检查、类型的打印的否决、类型的短名，10.7）。
- A、C 区提供"在哪里"的那一格；类型层提供沿 major parent 的代入。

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
- concept 的 field 在文案里叫 component。叫用户做什么的那句以 "Please" 开头。一段报错里不重复信息。不猜用户想用哪个结构或哪个项。
- 报错的行末不带句号（公共文件）；本节已批的 warning 逐字如此；新拟的 warning 与 trace 的行末同样不带句号（公共文件）。
- 对用户说 "write the structure"、"written without a structure"、"structure"；不说 index、subscript、implicit structure、original。
- 候选行的 `:` 各行对齐，括号各行对齐；宽度按看到的列数（`⇘`、`⇙` 各算一列）；候选的项与类型各印成一行，不在页宽处折。
- 列举：说其中之一时两项 `"a" or "b"`、三项及以上 `"a", "b" or "c"`；说全部时用 and（`"a" and "b"`、`"a", "b" and "c"`，作主语时带 `⌂`）；
  单复数与 is/are 按个数算。
- 不是中缀的 notation 在句子里引定界符、参数的位置写 `_`（`"[_, _]"`）；infix、prefix、postfix、零元的引符号本身。
- 句子里有断句歧义的名字、项、类型加双引号；候选的列表里单独成行的项与类型、mixfix 的标注、括号里的 `G :: nat monoid` 不加。
- 候选的项怎样印：
  - 靠类型以外的东西区分时（几个 concept 或几个 implicit structure 各给一个项），用 D 区的打印在报错处的上下文里印读回来正是这个候选的最短的写法
    （项有读得回来的名字时如 `cmult⇘G⇙`），没有就印名字，运算单独出现时印成 section；这样的行行末不带括号。
  - 靠类型区分时（类型未定；没有候选对得上），按 stock 的形式印（关掉 D 区的折回，与符号列表同一个函数），隐藏 view 照常；
    短名是此处有 implicit structure 提供的名字类 key 时印限定的名字。
- 靠类型区分的候选行末的括号说它出自哪里：mark 的写 `(from "C K"⌂)`（`fixes R :: "'a ring" (structure)` 也引成 `(from "ring R"⌂)`）；
  块的结构不带 `⌂`（`(from "ring \<S>")`、`(from "group int.group")`）；header 的引那条假设；按类型读的写 `(if G :: nat monoid)`；
  默认结构的写 `(from the structure "G")`；类型自带的那一条写 `(without a structure)`；两样同在时写 `(from "grp G"⌂, if G :: 'a grp)`。
- "没有候选对得上"那一段列出全部候选，照候选的次序；印的类型是报错那一刻出现处的类型。
- 报错里列候选时，带类型的项相同的候选只列一行。
- 多个未定的 placeholder 各报一段。
- 用于名字时：`Ambiguous notation "k⇘G⇙"⌂` 换成 `Ambiguous name "k⇘G⇙"⌂`；`Notation "k⇘G⇙"⌂ cannot be resolved` 换成 `The name "k⇘G⇙"⌂ cannot be resolved`；
  理由里引的 key 是裸名字（`provides "le"`）。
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
- 名字的末行一律引这个名字：

```
Ambiguous name "inv"⌂
Candidates:
  group.inv G         : 'a ⇒ 'a                  (from "group G"⌂)
  Hilbert_Choice.inv  : (?'a ⇒ ?'b) ⇒ ?'b ⇒ ?'a  (without a structure)
Please annotate "inv" with its type
```

- 默认结构的候选：

```
Ambiguous notation "𝟭"⌂
Candidates:
  Concept_Alg.monoid.one M  : 'b    (from "monoid M"⌂)
  Group.monoid.one G        : 'a    (from the structure "G")
Please annotate it with its type
```

- `k⇩∅` 的变体：首行 `Ambiguous notation "+⇩∅"⌂`，候选行都是 `(without a structure)`，末行照符号的规则。

类型已定、没有候选对得上（只对 placeholder）：

```
Notation "⊗"⌂ cannot be resolved: no candidate fits its type "int ⇒ int ⇒ int"
Candidates:
  monoid.mult R  : 'a ⇒ 'a ⇒ 'a    (from "ring R"⌂)
  monoid.mult S  : 'b ⇒ 'b ⇒ 'b    (from "ring S"⌂)
```

- 名字的首行 `The name "inv"⌂ cannot be resolved: no candidate fits its type "int ⇒ ?'c"`，末行加 `If "inv" is meant as a variable, please fix it first`。
- 带下标按类型读（不是写成 `k⇘C K⇙` 的）、读的时候结构还没有类型的变体：

```
Notation "⊙⇘G⇙"⌂ cannot be resolved: no candidate fits its type "real ⇒ real ⇒ real"
Candidates:
  natm.op G  : nat ⇒ nat ⇒ nat    (if G :: nat monoid)
  intm.op G  : int ⇒ int ⇒ int    (if G :: int monoid)
Please annotate "G" with its type
```

  最后的检查里，结构的类型没有 type constructor、或没有候选的结构的类型与它相合、而它的 type constructor 是某个候选的结构的类型也有的时候用它，
  即使文本在别处定了 `G` 的类型（`x ⊖⇘G⇙ y ∧ G = (H :: bool om)`）。
  没有一个候选的结构的类型有那个 type constructor 时不用这个变体，用下面"带下标、结构的类型上没有这个 key"那一段。
  名字的首行 `The name "inv⇘G⇙"⌂ cannot be resolved: no candidate fits its type …`。
  读的时候 `G` 的类型已经知道，或最后有候选的结构的类型与它相合时，照原句，只列结构的类型与它相合的候选，不加括号与末行。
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
- 写了结构的出现处：首行开头引写出来的形式，中段引 key（`Ambiguous notation "⊗⇘G⇙"⌂: the overloaded "⊗" has multiple bindings that match …`）。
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
Notation "⊗"⌂ cannot be resolved: no structure here provides it
Please write "⊗⇘the structure⇙" to say which structure is meant
```

只用于符号；没有 implicit structure 提供的名字照 Isabelle 的读法（2.4）。

`k⇩∅` 而 template 没有 original constant：

```
Notation "⊗⇩∅"⌂ cannot be resolved: "⊗" has no meaning without a structure
```

带下标、结构的类型上没有这个 key：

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

没有写结构、同一个结构的几个 concept 把这个 key 绑到不同的项（或一张表里一个 key 留着几个 concept 带来的几个项）：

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
Ambiguous notation "*"⌂: concept "group" binds it in both "Mine" and "Other"
Candidates:
  gmult  : 'a ⇒ 'a ⇒ 'a
  omult  : 'a ⇒ 'a ⇒ 'a
Please write one of the above terms
```

用于名字时首行 `Ambiguous name "k"⌂: …`。
三支或更多时首行把这些 theory 都列出，不写 `both`：`Ambiguous notation "*"⌂: concept "group" binds it in "Mine", "Other" and "Third"`。
列的是候选行里这个 concept 在这个 key 上的各条声明所在的 theory，每支一次，照候选行的次序；恰好两支时是上面那一句，不到两支时首行不说这个原因。
（Fable agent 2026-12-16 受作者委托定。）

带下标、`K` 是 implicit structure、它的 mark 所说的 concept 没有这个 key、按类型读又有两个意思：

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

下标前面的标识符不是名字类 key：

```
The name "f"⌂ cannot be written with a structure "G": no concept has a component, definition or instance named "f"
```

mark 的 structure term 里用到只有写在它后面、范围盖住它的 mark 才提供的 key（`inside "…"` 引的是那个 mark）：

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

正在读 header、该 header 查得到这个 key 时，改用：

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
照这条假设写成它之后读它用的表印（第 2 类的边与写在它前面的第 4 类），header 自己的名字写成名字，major parent 的 view 照常藏，不折回缩写：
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
The marked term "finite M"⌂ must be a concept fact
```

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
The structure "G"⌂ is marked in "locale", which is not allowed
```

```
The structure "G"⌂ is marked in "axiomatization", which is not allowed
```

别处变量上写在 concept 的类型上、没有命令把它当作 mark 的 `(structure)`（`obtains`、`consider` 的变量，header 之外的各处 `for`，定义的头，
固定变量上的 `notation`、`write`；
不知道用户写的关键字；`⌂` 在 `(structure)` 处；作者 2026-12-18 批）：

```
The structure mark on "H"⌂ is unsupported here
```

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
加载了 `Concept` 时，命题后面的 `(structure)` 改用 `The marked term …` 那一句。`… is marked in "axiomatization" …` 也由 Pure 报，但它不提 concept，不在这三句里。

### 12.5 template 的 warning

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

- 块里的 `notation` 绑一个常量时引号里是常量的名字（`in the notation of "join"`）。原有的记号的形状能写成 `infix`、`infixl`、`infixr` 的就写成那样（`infix ‹≤› 50`）。
- 不是中缀的标注照 2.7 的写法引：`binder ‹⨁› 10`、`‹𝟭›`、`‹_ upd _ to _› [1000, 0, 0] 900`、`‹if _ then _ else _› [0, 0, 10] 10 by "If"`。
- 几个 theory 带来的合并时的 warning 并在一张表里印。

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

- 有 implicit structure、没有符号但有名字、不带 `!`：
  `No concept symbols in this context. You may want to use "print_concept_notations!" to print the names of components, definitions and instances`
- 带 `!` 而符号与名字都没有，不带 `!` 而有 implicit structure、符号与名字都没有，或上下文没有任何 implicit structure：`No concept notations in this context`

### 12.8 类型的短名

一处有不同的读法（10.4"一处一个读法"）：

```
Ambiguous type name "q"⌂
Candidates:
  nat list    (from "monoid G"⌂)
  int list    (from "monoid H"⌂)
Please write one of the above candidate types
```

- 块自己的结构不带位置（`'a list    (from "monoid \<S>")`）；经 header 带进几个 concept 的短名时括号里写带来它的 concept（`(from "cm \<S>")`）；
  没定的部分印成 `_`；短名带参数时首行引名字、候选印整个类型。

同一个 concept 在两支或更多互不 import 的 theory 里把同一个短名绑到不同的类型，一个 theory 把它们都 import 之后读到它：

```
Ambiguous type name "q"⌂: concept "monoid" binds it in both "Mine" and "Other"
Candidates:
  nat list
  int list
Please write one of the above candidate types
```

三支或更多时首行照 12.2 把这些 theory 都列出：`Ambiguous type name "q"⌂: concept "monoid" binds it in "Mine", "Other" and "Third"`
（Fable agent 2026-12-16 受作者委托定）。

同一个 concept 在同一个 theory 里再声明同一个短名（10.4 第 5 条）：

```
The type name "q"⌂ is already bound to the type "'a list" in concept "monoid"
Please use a different name
```

没有自己类型的 concept 重新定义它继承的短名（10.4 第 3 条）：

```
The type name "ov"⌂ is already bound to the type "'a set" in concept "group"
Concept "comm_group" inherits this name and cannot define it again
Please use a different name
```

祖先声明一个短名，而某个没有自己类型的后代已经用另一个意思声明过它（10.4 第 3 条）：

```
The type name "cq"⌂ is already bound to the type "'a × 'a" in concept "comm_group", which inherits the names of concept "group"
Please use a different name
```

同一个类型上另一个 concept 已有意思不同的短名（10.4 第 3 条）：

```
The type name "k"⌂ is already bound to the type "bool" in concept "r2"
Concepts "r2" and "r3" both apply to structures of the type "'a group", and on that type a name must have only one binding
Please use a different name
```

- 引号里的类型照声明它的 concept 写的样子印（用户参数用声明时的名字）；"Concepts … both apply" 一行引两个结构的类型重叠的那一部分。

写的参数个数与短名的不同（10.4）：

```
Bad number of arguments for the type "q"⌂: 1 given, 0 expected
```

经表读的类型带了 mixfix（10.3）：

```
It is not supported yet to bind a mixfix annotation to the type "r2"⌂, which depends on the type parameter "'a" of concept "monoid"
Please remove the mixfix annotation
```

（复数 `the type parameters "'a" and "'b"`。）

instance context 里声明一个依赖它固定的类型变量的类型（10.3）：

```
It is not supported yet to declare the type "t"⌂, which depends on the type variable "'a", in the context of a concept instance
```

（复数 `the type variables "'a" and "'b"`。）

短名与某个 concept 的类型名相同（10.4 第 8 条）：

```
The type name "group"⌂ is already the name of a concept and of its type
Please use a different name
```

接在 Isabelle 原有的报错后面的提示（几个 concept 时按字母排，前三个照列，多出的写 `and N more`）：

```
Undefined type name: "q"⌂
It is a type name of concept "monoid", but no structure here provides it
Please write the intended type directly instead of the name
```

不起作用的别名（warning，`type_alias` 照常执行）：

```
The alias "gq"⌂ has no effect, because the concept mechanism takes over the parsing of the short name "gq", and the short name is overloaded with multiple types
Please write "My.gq" instead
```

块里的别名（报错，`type_alias` 不执行；instance context 里 `in concept` 换成 `in instance contexts`）：

```
The alias "gq"⌂ is not allowed in concept, because the concept mechanism takes over the parsing of this short name
Please write "My.gq" instead
```

```
The alias "gq"⌂ is not allowed in instance contexts, because the concept mechanism takes over the parsing of this short name
Please write "My.gq" instead
```

```
The alias "gq"⌂ is not allowed in instance contexts, because "lm.gq" is already a type
Please use a different name
```

结构的类型还不知道（单独读的类型）：

```
The type abbreviation "seq"⌂ depends on the type of the structure "word_monoid"⌂, which is not known yet
Please declare the type of "word_monoid" before this place, or write the unfolded type instead of the abbreviation
```

短名是带隐藏的参数的类型（10.2 的第二种来历）时用这一种；引号里是这个类型在此处印出的名字，argument 的单复数照它全部参数的个数：

```
The type "t"⌂ depends on the type of the structure "word_monoid"⌂, which is not known yet
Please declare the type of "word_monoid" before this place, or write "monoid.t" with its type argument instead
```

```
The type "t3"⌂ depends on the type of the structure "word_monoid"⌂, which is not known yet
Please declare the type of "word_monoid" before this place, or write "monoid.t3" with its type arguments instead
```

`type_synonym` 声明的短名一律用上面那一句，右边恰好是一个 type constructor 作用到类型参数的也是；用哪一句照登记时记下的来历定，不照 entry 的形状。
（Fable agent 2026-12-16 受作者委托定。）

只有写在后面的 mark 提供一个读 mark 之前就要读的短名（10.5、10.6）：

```
The type name "q"⌂ in the type of the structure "G" cannot be read yet: only the structure "H"⌂, written after "G", provides it
Please write "H" before "G", or write the intended type directly instead of the name
```

```
The type name "q"⌂ in the type of the structure "G" cannot be read yet: only the structures "H"⌂ and "K"⌂, written after "G", provide it
Please write one of them before "G", or write the intended type directly instead of the name
```

短名写在 binder 上、体里的结构提到它的变量时：

```
The type name "q"⌂ in the type of "y" cannot be read yet: the structure "F y"⌂ uses "y", and only the structure "H"⌂, written after "y", provides it
Please write "H" before "y", or write the intended type directly instead of the name
```

- 那个结构就是这个变量自己时（`∀G :: mq. monoid G ⟦structure⟧ ⟶ …`）用第一种，`G` 是这个变量。
- 体里有几个结构用到这个变量时，`the structure "F y"⌂` 说体里写在最前面的那一个。
- 两个以上：`and only the structures "H"⌂ and "K"⌂, written after "y", provide it`，第二行 `Please write one of them before "y", …`。
- 三个以上：`only the structures "H"⌂, "K"⌂ and "L"⌂, written after "G", provide it`，第二行同两个的那版。同一个结构后面写了几个 mark 时只列一次。
- 有 Isabelle 的同名类型时第二行末尾加 `; or please write "My.q" if that type is meant`（印它的长名）。
- 短名写在 structure term 里、但不在写给整个结构的类型里时（`monoid (f (G :: q monoid)) ⟦structure⟧`），
  `in the type of the structure "G"` 换成 `in the structure "f G"`，其余的 `"G"` 换成 `"f G"`。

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
  header 里 field 的 mixfix 已登记 template（7.7）；假设把 concept fact 写在合取里面时的 warning 与报错也已实现（3.2、12.3）。
- 设计已定、还没有做的：
  - template 改存产生式与标注的写法（2.1、2.7），随 coercion 并进 concept 的 Isabelle 树时一起做；placeholder 作 deferred node 的那个 node kind（5.7）；
    插入 view 的那一步对 deferred node 的规则（SPEC_v4 3.3.6）等 Pure 的 deferred node 接口，到时经 context 问它；
  - 类型要推断才知道的结构上，按写出来的 structure term 的形状查实例的表（3.5），等 placeholder 作 deferred node 的那个 node kind；
  - markup 在整次检查成功之后才报的那条通道（2.2）。
  - 2026-12-16 定待定各条与未签代价时定下的：
    - mark 的 structure term 在写出来的那一处与候选里是同一个类型（5.5）还差一件，等 node kind：实例的 entry 不带着这个 structure term（它带的是实例的参数）；
      没有参数的实例、参数定不出类型的实例的 entry 被选中时，它的类型不与写出来的那一处相连，与把这个常量手写出来相同，不报错。
      node 的接口把所选的项最外层 λ 上写的类型与那个参数的类型合一（9.2），那时相连。
    - 9.5 的判断函数（TAT 的 notice 用），随 TAT 的 notice 做；
    - placeholder 现在由 session `Concept` 在 stage −1 的一个 term check 定，每轮推断整批一次、stage 0 再推断一次；node kind 做出来时去掉，它的时间量到时记在这里。
      2026-12-22 在 ba78ac1 上量（量法与出处见第 14 节"读入与打印的时间"末一条；只记，不照指引判）：

      | 行 | 写法 | 基准 | parse+check：带 concept / 基准（µs） | 倍数 | check 倍数 |
      |---|---|---|---|---|---|
      | C1 | `sring` 的块里借用 `+ * ≤`，操作数 `'a`，每条 3.3 处 | 写成常量 | 1658.2 / 1763.2 | 0.94 | 0.89 |
      | C2 | 同上，操作数 `nat` | 同一段文本在 `Main` 里 | 918.8 / 748.6 | 1.23 | 1.42 |
      | C3 | C1 的文本，块外，在 `R` 的 mark 下 | 写成常量，前提去掉 mark | 1362.9 / 1398.4 | 0.97 | 1.15 |
      | C4 | `sring` 的块里一条 `+` 的链，1、5、20、50 处 | 写成常量 | 466.4 / 483.2、1048.5 / 1450.7、4502.4 / 5360.2、15818.9 / 12686.1 | 0.97、0.72、0.84、1.25 | 1.13、0.94、1.25、2.01 |
      | D | 结构的类型不知道、有这个 key 的 3 个 concept：300 条语句；一条语句里 1、5、20 处 | 写成常量 | 1574.0 / 1382.5；969.6 / 791.5、2082.8 / 1771.8、9513.4 / 7295.7 | 1.14；1.23、1.18、1.30 | 1.62；1.58、1.67、1.86 |
      | D | 同上，10 个 concept | 同上 | 1946.5 / 1501.1；1102.1 / 817.5、2706.2 / 2052.9、9966.1 / 6670.5 | 1.30；1.35、1.32、1.49 | 1.89；1.77、2.03、2.20 |

      C4 的 check 每多一处：带 concept 101、190、341 µs，写成常量 120、141、134 µs，是这个检查每轮推断整批一次的缘故。
- 只有一个候选（或几个带类型的项相同）、却丢掉、重复用或拆开写出的某一段时也作 placeholder（5.3 (d)），已经实现（`contrib/concept` 777a319）。
  下标的结构作为一个参数参与整批推断；实例的 entry 要用它的部分时，从推断过的结构里取。
- 没写全类型的固定变量在 mark 里按没有声明类型的变量读（5.5），已经实现（`contrib/concept` 8ad6b19）。
- 打印：下标里省 view 的两种情形、`show_concepts`、binder 的 template 在报错里的样子、按 2.7 引标注、`print_concept_notations` 与它的两句（8.3、8.6、8.7、12.7），已经实现。
  "no concept with the type" 那一段的第二行（12.2）已经实现。
  叫用户照抄的候选行逐行读回去，读不回的改用读得回来的打印（12.1），已经实现（`contrib/concept` e7a5808）。
  符号列表的自动打印（8.7、9.1），已经实现（`contrib/concept` 5e3168c，概念树 b1904b7）；它的时间已量（待定第 10 条），
  列表只看 structure term 里出现的实例（07af910），不随 theory 里的实例数变慢。
- 多个 clause 的命令里 clause 自己的 mark 只管那条 clause、`if` 前提后面的 `(structure)`、clause 自己的 `for` 上的类型（4.2、4.8、9.1），
  已经实现（`contrib/concept` de8913e，概念树 e1f6faa、119e0b0）；A 区检查 header 的子句也改用同一个标志。
  `use_concept` 语句里的 mark 管到它后面直到证明块结束的证明文本（3.6），已经实现（`contrib/concept` 58e04cf）。
- 类型的短名：表与声明、声明处的检查与拒绝、按块的结构（concept 的块里的 `\<S>`；instance context 里实例的 structure term，含 ambient structure 的那条规则）
  换 stand-in（单独读的类型与项里的类型）、块里的别名的报错、类型的打印的钩子、同一个 concept 在两支 theory 里各绑一次同一个短名时的那一段（12.8），都已经实现。
  mark 已转成"提供者"的记录：块的、外层的、语句头上的与括号里的 mark 提供类型短名；三个钩子由 D 区按此处的全部 implicit structure（块的结构与 mark）登记，
  项里的短名在 stage −200 由同一组提供者读（10.5、10.8）。
  一批里写的 mark 给这一批提供短名也已实现（contrib/concept 790bab3）：推断参数、按 structure term 共用、mark 自己的类型只经它前面的、
  binder 上的类型（10.5 的两种情形）、后写的才提供时报错（12.8）、封闭自成一串（4.3）。
  块里走 stock 的路声明的类型印成短名（10.7）也已实现：Pure 的钩子（概念树 0caf667，同时让检查的 typing report 在检查交出的 context 里印）与 D 区的应答
  （contrib/concept 2368d68；一次检查里第 3 级的提供者只读一次，8.5）。
- 被 displace 的 indexed 常量作用到 Isabelle 的默认结构上作候选、`k⇘X⇙` 按类型读多的那一支、它们的打印行（2.11）：已经实现。
- 局部上下文的 warning（第 11 节）：已经实现。
- 第 5 类随不带参数的 nested concept instance 的声明而来（3.2 第 5 类）：已经实现（contrib/concept 87d2dbf），不再读 `import_concept`。
- 语句的 structure 子句的 `(is ?X)`（4.2）：已在 concept 的 Isabelle 树里（098c10b）。
  写出的结构里绑定了项的变量按那个项读（5.1），以及打印处类型错误的运算符缺了副本时照写法补齐（5.8）：已经实现（contrib/concept ce27b71）。
- 命令的括号里类型写在引号外的 mark 的类型看得见括号里写在前面的 mark（10.6）、语句的 mark 记下它写在命题后面、
  HOL 的 `rewrite` 方法的补丁（9.1）：已在 concept 的 Isabelle 树里（6d05d19）。trigger payload 的 binder 名（2.2）已实现（contrib/concept 271d082）。
- 2026-12-16 代码评审之后定下的几件已实现（contrib/concept 467f36d）：第 6 节与 12.2 的 header 那一句（头是 trigger shape 的第 4 类假设，
  点名写在后面的、头是 trigger shape 的第 4 类假设，经缩写写的、`C` 上写了类型的照展开之后的 `C K`）；
  判第 4 类时只把读不出的部分当作未知；括号 mark 的类型短名不随 clause 的先后变（5.5）；
  语句头上的类型照检查读写在前面的 mark（10.6）；5.10 里 `e` 上写了类型时的两种头（注释与测试）。
- 块里的 `record`（2.4）：Pure 的两个钩子（9.1）已在 concept 的 Isabelle 树里（0d4a2b7），D 区与 A 区的应答已实现（contrib/concept 26f6863、191e2c4）；
  `localized_record` 那一侧还没有做完。
- 块的层上删除规则时的收回（11.4，B 区文件 32.7）：已实现（contrib/concept c619521，B1）。
- 2026-12-16 定下的三件已实现：mark 的 structure term 在写出来的那一处与候选里是同一个类型、同一个 structure term 上的几个 mark 共用推断参数（5.5、10.6；
  候选定下之前那段带约束的文本是 placeholder 的参数，stage −1 的检查与 Isabelle 的 coercion 都带着它；contrib/concept a1a932b）；
  original constant 留成常量、由 D 区登记的打印的翻译印（8.4、8.5；contrib/concept a1a932b）；
  语句的 `(is …)` pattern 看得见这条语句的 mark（4.8；concept 的 Isabelle 树 76de651）。
- 读 header 时认出的类别与 X 建好的表认的比较、不同时拒绝（第 6 节、12.3）：A 区的钩子 `Header_Checked`（contrib/concept 4ee463b），
  D 区的比较与报错（contrib/concept 4a2c910）。
- 每个 theory 开头的那一步（2.7）：文法里 template key 已登记的 stock 产生式都 displace，不再因各 parent 的 registry 相同而提前返回；
  新进来的 original constant 登记打印的翻译（8.4）；12.5 不带 `\<index>` 的那种 warning；打印在项里没有要折的、要藏的、placeholder 时提前返回
  （第 14 节"读入与打印的时间"）：已实现（contrib/concept 0749574）。
- 三支或更多 theory 的歧义首行从候选行的 entry 取（12.2、12.8）；带隐藏的参数的类型的"结构的类型还不知道"，登记时记下来历（12.8、10.2）；
  藏 view 的那一步遇到 trigger shape 直接答"定不出 concept"（8.5）：已实现（contrib/concept 66a56ee）。
- obsolete usage 的 warning 与报错（2.11、12.4）：只对带位置的标注报，已实现（contrib/concept 58fc250）；各命令印几次已量（第 14 节第 82 条）。
  记来历靠下游的包登记时以 binding 在此处的全名为类型名；`Typedecl.Local_Type_Names` 的文档已补（concept 的 Isabelle 树 0caf667）。
- 不接受 mark 的地方 concept 的类型上的 `(structure)` 由 D 区对 `Syntax.New_Mixfix` 的应答报错（4.6、12.4）；
  属性的名字不作命令名，属性单独读的项里的 mark 只管这个项（4.6）：已实现（contrib/concept 2f3fe7c）。
- dot syntax 不启用（9.4）。

## 14. 已接受的代价

写法与表：
1. 用自己的符号（`⊗`）的 concept，在没有 implicit structure 提供的地方那个符号没有意思（3.1）。
2. 第 4 类的 entry 带来的：块里可以同时有元素上的 `*` 与集合上的 `*`，元素的类型没被别处定下的 `x * y` 要标类型（3.3）。
3. 一个类型的名字空间里也包括包生成的常量；上游后来给拥有类型的 concept 加了名字、而下游共用类型的 concept 已有同名的定义时，下游报错（3.7）。
4. 被 displace 的 indexed 常量：按类型读的 placeholder 在结构那一位不带 sort `concept`，`𝟭⇘quotient N⇙` 可能"类型未定"；
   theory 合并时库的文本（indexed 的，与 theory 开头 displace 的不带 index 的，2.7）按 concept 的 template 的优先级读，只有 warning 提示（2.11）。
5. 标注在报错与 warning 里印成等价的写法，不是用户敲的原样；被 displace 的符号保留库的排版（2.1、2.7）。

mark 与读入：
6. 同一段文本在 mark 里与在别处读法不同时不报告（4.7）。
   类型的短名也是：mark 自己的 structure term 里写的类型，有排在这个 mark 前面的 implicit structure 提供它的短名时照它们读，不问写在后面的 mark；
   同一个类型写在 binder 上时由全部 mark 读，读法不同报歧义（10.5、10.6；原未签代价 31）。
7. 被 binder 限住的 mark 的范围在 stage −200 按每个还没定的候选定（4.3）。
8. 文本有几棵 parse tree 时，语句头上的 mark 与写在别的命题里的 mark 对每棵树不可见，换进去的绑定的右边里的文本也一样，语句可能读不出（4.7）。
9. 借用 stock 的符号的 concept 的块里，以及它的 mark、括号管着的地方，元素的类型没被别处定下的语句要标类型（5.8；含语句的 `(is …)` pattern，4.8）。
   名字也一样：Isabelle 在此处也把它读成一个常量时（theory 层的 `record tq = x :: bool`，块里的 `record p = x :: nat …` 也有字段 `x`，块里写 `x r`），
   类型没定下就报 12.2 类型未定的那一段，要标类型（`x (r :: p)`）或写长名；record 语法里的字段名不在此列（2.4）。块里的 `notation` 见第 81 条。
10. 按类型读的三处后果（5.4 末）。
11. 没有声明类型、也没有 mark 的结构变量上的 `k⇘G⇙` 每处照 5.4 对类型还不知道的结构的规则读（有几个候选时是一个 node，5.8）；那里操作数的类型与 placeholder 的类型相合、却没有候选对得上时，
    报"没有候选对得上"那一段或它的变体，不是 Isabelle 的合一错误；文本已定下 `G` 的类型、而没有候选的结构的类型与它相合时，那个变体仍请用户标 `G` 的类型（5.8）。
12. 一个 placeholder 可以在对上出现处的类型之前就定下，之后不合时报 Isabelle 的合一错误（5.7）；anti-unifier 的每个新类型变量约 0.1 微秒或更少。
13. 一起看几个 placeholder 时从不同时试两个候选（5.7）。
14. header 假设的前提不给 notation，合取里面的 concept fact 什么都不带（第 6 节）。

view 的插入：
15. binder 上写的类型抄进类型槽之后，`∀H :: 'a grp. H = M` 一类在开着 coercion 时从读得出变成类型错误（7.2）。
16. 一个 view 丢掉一个类型参数时 `definition` 里多一条 "additional type variable" 的 warning（7.2）。
17. 一条规则的结论里有一个 view 下面的变量、而目标在那里是实例的 source 时，规则用不上，打印藏着 view，看不出为什么；
    办法是打开 `show_concepts`，或靠 TAT 的 notice（8.5、8.6）。
18. 自动插入 view 的那一步的时间（真的 concept 类型，按 7.2 的实现；本机，开与关逐轮交替、取 8 轮最小值）：
    view 都写出来的群的项（这一步完整跑一遍）检查 +5.4% 到 +7.0%（基准约 310 微秒）；
    同样的项不写 view、由这一步插入，比写出 view、不开这一步的检查快 7% 到 9%；打印时藏 view −1% 到 +2%。
    没有 concept 的普通文本只有提前返回的判断，每条约 6 微秒（检查 +2.0%）。
    读复合参数的那一条：用得到它的单条语句比手写 view 多 5% 到 23%；嵌套时按层数的平方涨（1 层 +46%，20 层 +294%）；
    推断失败的参数使一行语句的读入多 40% 到 83%（约 0.2 到 0.3 毫秒）（7.2）。
19. feature coercion 修好 Isabelle 的 coercion 之前，开着 coercion 时（import Complex_Main 的 theory 都开着）7.2 说的三类文本读错，其中前两类悄悄读弱（7.2）。

类型的短名：
20. 参数的个数不对时报错，不退回 Isabelle 的同名类型（10.4）。
21. concept 的 header 的 `+` 项的类型不能用短名（10.6）。
22. 新增的拒绝：与同一个类型上已有的短名意思不同的 `typedecl`、`typedef`、不提类型参数的 `type_synonym`；
    refinement 的块里与祖先的 datatype 同名而构造子不同的 datatype（10.2）。
23. 证明命令的 `for`、短格式的 `for` 看不见的 mark；项里的 record 类型语法只看上下文的 implicit structure，不看同一个项里的 mark（10.6）。
24. 文档的 `@{typ}`、record 的 field 的类型、concept 的 header 把短名印成展开的（10.6）。
25. 语句头上或命令的括号里的类型看不见写在它后面的 mark 时，悄悄读成块的或全局的同名类型（10.6）。
26. monoid 的块里只要语句标记了另一个类型不同的 monoid，`q` 就不能裸写（10.4）。
    例外：写在那个 mark 前面的 mark 自己的类型里，`q` 仍读成块的（10.4、10.6；原未签代价 32）。

局部上下文：
27. `locale … opening b` 印两次、`class … opening b` 印四次同一句 warning；不直接在 theory 上的 `interpretation` 带来的 concept 的声明不登记、不提示（11.5）。

header：
28. header 里 `k⇘r⇙` 的 `r` 类型还不知道、或是 refinement X 的类型时，按类型找不到 X 的条目，与在 X 的块里读法不同（第 6 节；原未签代价 27）。

类型的短名（续）：
29. binder 的体里有 mark 的 structure term 提到这个 binder 的变量时，binder 上写的类型里的短名要由写在这个 binder 前面的 mark 或上下文的 implicit structure 提供；
    只有写在它后面、范围盖住它的 mark 提供时报错。所以在 binder 的体里加一个这样的 mark，可以让原来读得出的语句报错（10.5；原未签代价 28）。
30. mark 自己的 structure term 里写的类型与上一条说的 binder 上写的类型里，一个短名只有写在它后面、范围盖住它的 mark 提供时报错，
    有 Isabelle 的同名类型也不退回它；要那个类型就写它的长名（10.5、10.6；原未签代价 29）。
31. mark 自己的类型的两种写法有一处不同：只有写在它后面的 mark 提供 `q` 时，语句头上的 `structure "G" :: "q monoid"`
    与命令的括号里的 `(structure "G" :: "q monoid" and "H" :: "nat monoid")` 照第 25 条悄悄读成全局的同名类型，
    写在引号里的 `structure "G :: q monoid"` 与 `monoid (G :: q monoid) ⟦structure⟧` 报错（10.6；原未签代价 30）。
32. 第 29、30 条的报错里，"写在它后面、范围盖住它的 mark 提供这个短名"照那个 mark 写的样子判断，不照它读出的样子：读到这个短名时，它后面的 mark 都还没有读。
    范围按它的 structure term 里写出的被绑定的变量定；concept 取写出的（`C K` 的 `C`、写出的类型的头），不读其中的类型短名。结果有两处与照读出的样子判断不同：
    - structure term 里没有写被绑定的变量、其中的 key 读出的项才提到被绑定的变量的 mark，算作管整条语句，它读出的范围盖不住的地方也报这个错；
      照读出的范围，那里该用 stock 的读法（有 Isabelle 的同名类型时悄悄读成它，没有时报 "no structure here provides it" 那一段）。
      例：`monoid (K :: q monoid) ⟦structure⟧ ⟹ (⋀G :: nat group. group G ⟦structure⟧ ⟹ monoid (sub H) ⟦structure⟧ ⟹ P) ⟹ True`，
      `sub H` 读成 `group.sub G H`，它的 mark 只管 `⋀G.` 的体，`K` 的 `q` 仍报"只有 `sub H` 提供"。
    - concept 要读了类型短名才知道的 mark（`structure "H :: hm"`，`hm ↦ 'a monoid`）不算提供者：该报这个错的地方用 stock 的读法，
      有 Isabelle 的同名类型时悄悄读成它（10.5、10.6；原未签代价 33）。
33. 给类型参数加了 sort 的 refinement（如 `concept 'a mo = "('a::order) monoid" + …`）的 mark 与别的 mark 写在同一个 structure term 上、
    结构的类型又没有全定（没定的部分在一个 type constructor 下面，或两个 refinement 加的 sort 互不包含）时，
    在这些 mark 共用推断参数之前读的短名在项里也报 12.8 "结构的类型还不知道"那一句（10.6 说项里不报）。这样的短名在两处：
    写在这些 mark 后面的 mark 或注解的 structure term 里（`mz` 给 `'a` 加 `zero`；`mo G ⟦structure⟧ ⟹ mz G ⟦structure⟧ ⟹ monoid (H :: q monoid) ⟦structure⟧ ⟹ H = H`）；
    binder 上写的类型、它体里的 mark 要用这个变量时（`… ⟹ (⋀K :: q monoid. monoid K ⟦structure⟧ ⟹ True)`）。
    其余的短名照 10.6 读：`mo G ⟦structure⟧ ⟹ mz G ⟦structure⟧ ⟹ (x :: q) = x` 读成 `x :: 'a::{zero,order} list`（2026-12-16 量过）。
    绕法照那一句说的：先声明结构的类型，或写展开的类型（10.6；原未签代价 34）。
- 第 29 至 33 条与第 6、26 条的补充：作者把决策交给 Fable agent，由 Fable agent 接受，不再由作者签收
  （作者 2026-12-15 03:43 UTC：「既然是交给 Fable agents 了，就不用我定了，我是把决策交出去了」）。

mark 与读入（续）：
34. `concept_instance` 的 `where` 的值里写的 mark 只管这个值，不给声明的别的部分用；以为它管到别处时，那里与没有这个 mark 时一样读：
    concept 自己的符号报错，借用的 stock 符号读成 Isabelle 的，名字照 2.4 读（4.6）。
35. 写在读成 `C e` 的命题后面的 mark，只在至少一个候选读成 concept fact、读成 concept fact 的都给出同一个 `C` 时成立（5.10）；
    头是写明的 `concept_instance` 定义出的常量或 view 的常量时 `C` 由头定，总成立：
    - concept 不同的两条 implicit structure 各提供一个同名的实例时，或提供这个名字的 mark 写在后面时，报 "must be a concept fact"，不说为什么；
      头写了结构、结构的类型还不知道、几个 owner concept 给出的 `C` 不同时也是；
    - 头写了结构时，读成 concept fact 的候选与别的类型是 `bool` 的候选都对得上就是歧义（不写 mark 时也是）；
    - `e` 是变量、头是别的常量或没有带齐参数、在连接词底下或是注解时，照旧要写 `C K`；
    - 头是 trigger shape 时，`e` 上写的类型（整个 `e` 外面的、头上的）使这一步不做：不带 mark 是 Isabelle 的类型错误，带 mark 报 "must be a concept fact"，
      都不说要写 `C e`；头是写明的常量时同样的类型不妨碍，所以同一个结构的两种写法一个读得出、一个报错
      （`(group.sub G K :: 'a group)` 与 `(sub⇘G⇙ K :: 'a group)`）；
    - 要按实例的 concept 以外的 concept 读时不报错，要写 `C e ⟦structure⟧`；
    - 不是 concept fact 的候选在 mark 下选不到；由候选定 concept 的这种 mark 写在后面时不算类型短名的提供者（头是写明的常量的算）。
36. clause 的封闭与 `obtains`、`consider` 的分支的量词不定先后（4.3、4.4、4.5、4.8）：说到 clause 或分支自己的变量的 mark 不因此排在前面。
    - 写在它前面的同类型的 mark（括号里的；语句头上的；同一条 clause 里写在前面的；`consider` 之前证明块里的）
      提供的 key 读成前一个的，不出声；要自己的结构的写下标或注解，clause 里还可以把 binder 写出来。
    - 量词写出来与不写读法可以不同：4.3 的两个例子里 `*` 是 `G` 的，把 `⋀H.` 写出来之后是 `H` 的。
37. 括号里的 mark 的 structure term 只按括号里写的先后读（4.4、5.5）：
    - 用到括号里写在它后面的 mark 才提供的 key、此外没有候选时报错（12.2），后面那个 mark 的变量是固定的也一样；要写下标，或把那个 mark 写到前面；
    - structure term 里写的都是固定的变量、而其中的 key 由括号里写在前面的、说到 clause 的变量的 mark 读出时，这个 mark 只管各条 clause，
      不进命令开的证明，不出声；要它管整条命令，就给那个 key 写一个固定的结构的下标；
    - structure term（连同写在引号里的类型）里，只有写在某条 clause 里、管得到那条 clause 的 mark 才提供的 key 或类型短名也报错（12.2、12.8；
      写在引号外的类型见第 31 条）：
      那个 mark 只说到那条 clause 自己的变量也一样，括号里的 mark 的变量是固定的也一样；所以在一条 clause 里加一个 mark 可以让括号被拒绝；
    - structure term 说到 clause 的变量的括号 mark，与读法可能用到这样的 mark 的（它写在后面，自己又有 key 或类型短名要读），每条 clause 读一次；别的只读一次。
- 第 34 至 37 条：Fable agent 2026-12-15 受作者委托定这几件事时接受，不再由作者签收（出处同上）。

header（续）：
38. 12.2 的 header 那一句的下标所写的那条假设，头是 trigger shape 时，它的 concept 是在报错的那条假设的位置上、用那里的表读它的头定的，不等轮到它（第 6 节）：
    - 它的头的候选给出不止一个 concept、或它的头在那里读不出（头是只由这两条之间的第 4 类假设带来的符号）时不算：
      下标里写的可以是更后面的一条假设的 `C K`，而 header 别处把这个符号读成它的；没有别的时报"没有写结构、没有任何候选"那一段；
    - 轮到它时类型挑了不是 concept fact 的候选、或它的头读出另一个 concept 的，下标里仍写着它。

类型的短名（续）：
39. 读语句头上的一个类型时，写在它前面的 mark 只用读到这个类型时已有的读（10.6）：
    - 写在这个类型后面的变量那时还没有声明：structure term 里靠它定的部分那时定不出；按类型读的下标照类型还不知道的读（5.4），
      与检查按声明的类型读出的可以不同，不出声。
    - 那时读它出错的 mark、照 5.10 定不出 `C` 的 mark 对这个类型不算提供者：这个类型悄悄读成块的或全局的同名类型，
      没有时报 12.8 的 "no structure here provides it" 那一段。语句的检查却读得出这个 mark 的，只有它靠后面才声明的变量这一种；
      别的情形里检查也报错，只是先看到的可能是这个类型的报错。
块里的 `record`：
40. record 语法里，同一个项里写的 mark 不提供字段名，要写长名（2.4）。
41. 几个候选都是字段时不出声地取排在前面的那个（2.4）；stock 的 record 语法同样不出声地取最新声明的。
42. 字段名进 concept 在它的类型上的名字（3.7）：与 component 同名、与这个 concept 在 theory 里已声明的名字同名、同一个块里两个 record 有同名字段，照现有的文案拒绝。
- 第 38、39 条与第 35 条里 `e` 上写了类型的那一项：Fable agent 2026-12-16 受作者委托定这几件事时接受，不再由作者签收（出处同上）。
- 第 40–42 条：Fable agent 2026-12-16 定块里的 `record` 时接受，不再由作者签收（`concept_D_open_items_2026-12-15/fable/block_record.md`）。

写法与表（续）：
43. 名字带下标的产生式（bundle `concept_name_subscript_syntax`，默认打开）与 AFP 里七个库的记号重叠（2.5）：
    同时导入时这些库的 `x⇘i⇙` 有两棵 parse tree，concept 的那棵因 `x` 不是名字类 key 而报错，读法不变；
    Isabelle 印歧义的 warning，一个项里 n 处这种写法有 2^n 棵 parse tree。
    退路 `unbundle no concept_name_subscript_syntax` 过不了 theory 合并（合并取并集，与 stock 的 `no_notation` 一样）；关掉之后名字的 explicit form 写不出，也不印。
    库把 `k⇘`、`k⇩` 或 `k⇩∅` 粘成一个定界符时（HOL-MicroJava、Jinja 的 `⊑⇘`、`⊑⇩`），用户在那里写的 `k⇘K⇙`、`k⇩∅` 被切成库的定界符：
    照库的记号读（多半是类型错误）或报 parse 的错误；打印避开（8.4）。
    import 了 HOL_in_HOL_Deep 或 Q0 之后 `⇙.` 是一个 token，`∀x∈carrier⇘K⇙. P x` 是语法错误，在点前加空格（2.3、2.5、2.7）。
44. 一个符号被 displace 之后，认原常量的名字的库的翻译有一部分失效（2.6）：
    - 读入：看用户写的文本里有没有这个常量的翻译（HOL Hoare 的 `VAR {z = t}` 里的 `=`；Simpl 的 `#`、`{}`、`!`；
      Compressed_Oracles 的 `[n⇩m]` 里的 `0`、`1`、前缀的 `-`；左边写着这个记号的 `translations` 规则）认不出它。
    - 打印：模式里写着这个常量的 `translations` 规则不再起作用；登记在这个常量自己身上的打印的翻译排在 D 区登记的那一条之后，也不再起作用（8.4）。
    - 打印：这个常量在一处印成 trigger shape 时，外面认它的 stock 的打印的翻译在那里也不起作用，印出的文本读回去仍是同一个项。
      印成 trigger shape 的有：第 3 步的 `k⇩∅`；第 4 步、写出的结构里与带 placeholder 的报错里按名字印的（只有一个 key、类型里没有 concept 的类型的）；
      第 2 步选中不带下标的写法时，不止一个 key 的 original constant 与类型里有 concept 的类型的出现处（8.4）。
      例：HOL 的 `∀x≤n. P x` 印成 `∀x. x ≤⇩∅ n ⟶ P x` 或 `∀x. less_eq x n ⟶ P x`；
      `≤` 被 displace、`'a grp` 是 class `ord` 的实例时，`∀H≤G. P H`（`G :: 'a grp`）印成 `∀H. H ≤ G ⟶ P H`。
    只在这个符号真被 displace、且同一个 theory 用到那个工具时发生。
45. 只有这个 key 的产生式被 displace；别的输入写法不随之 displace（2.6）：`≥`、`>`（HOL 里是各自的 input abbreviation）、
    ASCII 的 `<=`、`>=`，以及 `∀x≤y. P`、`∃x<y. P` 一类（它们的翻译规则写着 Isabelle 的常量）。
    它们读成 Isabelle 的：操作数的类型不在 class `ord` 里时（块里的 `'a`）是类型错误，在 class `ord` 里时（`nat`、`real` 上的结构）悄悄读成 Isabelle 的序。
    concept 的作者要 `≥`、`>`、`<=`，就照 HOL 的做法在块里各声明一次 input abbreviation；`∀x≤y. P` 一类写成 `∀x. x ≤ y ⟶ P`。
46. 没有 implicit structure 提供的名字类 key 照 Isabelle 的读法（2.4）：读出的项与 Isabelle 的相同，PIDE 里有两处不同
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
    - 每有一个自己声明过这个 key 的 refinement，另在一个用过就丢的 theory 值上算一次它拿到的 entry；
      它的来源的表在那个值上各重算一次（一条声明之后的第一次读入也要重算它用到的表）。
    - instance context 里的绑定做一次按类型读（5.4）：走实例的结构的类型上的每个 concept。
    - 量过的（2026-12-12，原型，本机负载约 4；在一个 concept 的块里经 `declare_notation` 声明一个符号，它下面的 refinement 都只有这一个 parent）：
      一条声明约 25–36 微秒；其中 R 个 refinement 各自声明过同一个符号时，比它们声明的是别的符号时多 0.3–6 微秒，R 到 50 都在噪声之内。
      这些数是 contrib/concept 38dd0f2 之前量的；更大的规模没有量过。
49. 第 5 类带来的是 `x` 的 concept 在每一层都不算第 5 类时会有的表，不是它建好的表（3.2 第 5 类）。
    - 它、或它的表经第 1 至 4 类用到的 concept，经第 5 类拿到的符号不跟着来。
      E 区在同一处截断：经过一个 nested concept instance 的 note 不再导入到另一个 nested concept instance 上（E 区文件 3.5），
      所以不跟着来的符号所说的结构上本来也没有规则的副本。
    - 读成另一个项，不出声：它的表经第 1 至 4 类用到 concept E，E 的一个不带参数的 nested concept instance 在它建好的表里填了一个符号 key；
      它的第 3、4 类里排在 E 之后的（类型是 concept 的 field、第 4 类假设）也有这个 key。
      它自己的块读 E 的实例填的那一项；经第 5 类的 `x` 读到的是排在后面的那一个的项。
      例：`pt` 的块里声明它在集合上的实例 `ppt`；`pq = "'a pt" + assumes q: "pt (pset \<S>)"`；`pr` 的块里声明 `py`，`py` 是 `pq` 的实例。
      集合上的 `A ⊗ B` 在 `pq` 的块里是 `pt.pmul (pt.ppt \<S>) A B`，在 `pr` 的块里是 `pt.pmul (pset (pr.py \<S>)) A B`。
    - 第 2 类假设同理：建好的表里被这个 key 名挡住的那一条（不论 pattern），经第 5 类读得到；与实例的项并存、在它的块里报歧义的，经第 5 类只读到一条。
50. refinement 自己声明的 entry 与它拿到的另一个项落在同一个 key（符号是 key 名连同 type pattern，名字只看名字；第 1 节）上时，它的表里只留它自己的，与拥有类型的 concept 的覆盖是同一条建表的规则（3.7）。
    同一条 theory 线上的声明由声明处的检查拒绝，所以这只出在两处：两条声明在互不导入的两支 theory 里，合并之后才相遇；
    refinement 先声明，它经第 1、2 类用到的某张表后来因一个不带参数的 nested concept instance 才多出另一条
    （那个实例声明在它的 major parent、更上面的祖先、或它们的表用到的 concept 的块里；实例的声明只查它的名字）。
    - 它与它的后代的块里、点名它们的 mark 下读它自己的，不报。
      theory 合并时，只有拿到的那一条的那一支里在这些地方读成那一条的写法，合并之后再写就悄悄读成它自己的；已经读过的语句不变。
      例：一支里 `(in group) definition center`，另一支里 `(in comm_group) definition center`：合并之后 comm_group 的块里 `center` 是 comm_group 的，
      group 的写 `center⇘group \<S>⇙`。
    - 按类型读（`center⇘G⇙`）：拿到的那一条还在这个类型上另一个 concept 的表里时（owner concept 的，或另一个 refinement 的），两条都是候选，报歧义（5.4）；
      它只经这个 refinement 自己的 header 的假设或它自己的 nested concept instance 来时，按类型读不报歧义：
      owner concept 没有这个 key 名时悄悄读成它自己的，有时照 5.4 只读 owner concept 的。
    refinement 自己的 nested concept instance 与说别的结构的假设只补还没有的 key，它已经声明的 key 算已有的（3.3 第 3 条）：
    先声明 `⊛`、后声明带来同一个 key 的实例 `x`，或声明实例之后 `x` 的 concept 才声明这个 key，都不拒绝也不报，裸写读它自己的，实例上的写 `A ⊛⇘x⇙ B`；
    先声明实例、后声明这个 key，声明被拒绝（12.3 那一句，第二行说 "inherits"）。同一个最后的状态因此随命令的先后或被接受或被拒绝；被接受的先后都不改变已有的读法。
    符号落在比它自己的 pattern 更一般的 pattern 上时不是同一个 key：别的 concept 后来的这条声明照 3.7 第 1 条被拒绝（变相的覆盖，两种先后都拒绝）；
    后来的实例不查，两个 key 并存，两个都对得上的地方照 5.6 读它自己的。

mark 与读入（续）：
51. 在 parse translation 里对项的一个片段单独做一次检查的工具（AFP 的 Simpl 造 guard、Clean 的 cartouche）：
    那一次检查看不见正在读的这条语句里写在片段之外的 mark（语句头上的、别的命题里的、同一个命题里片段之外的）；
    上下文带着的（证明块的、外层语句的、块的结构）照常看得见（4.2）。
    - 片段里只由这些 mark 提供的 concept 自己的符号，在那一次报 12.2 的"没有写结构、没有任何候选"那一句；借用的 stock 符号读成 Isabelle 的，名字照 2.4 读，不出声。
    - Clean 的片段就照那一次读定；Simpl 只拿那一次的结果造 guard，语句本身照常读，guard 可以是照另一种读法造的。
    与 mark 无关的两件：Isabelle_DOF 把 `doc_class` 的属性的默认值存成 parse 过、没有检查的项，在使用处检查，其中的 trigger shape 照使用处的上下文读；
    Sepref 的 `sepref_decl_op` 不写 basename、操作是裸写的名字类 key 或被 displace 的符号的 section 时，报它自己的 "Could not infer basename"，写上 basename 就行。
52. 管整条语句的 mark 的位置在检查结束时按次序配对：缩写或 `case` 在 stage 0、1 换了两个这样的 mark 所在的参数的次序时，
    两个 mark 的位置对调，证明里两者的先后也与读语句时相反，两者都提供的 key 在证明里读成另一个的。
    另一件：会调换参数的写法（`[x←xs. P]` 内部是 `filter (λx. P) xs`）里，"书写的先后"照 Isabelle 读的次序，与文本的次序不同（4.7）。
53. 只问类型对不对得上的读法（5.9）：类型推断之后的检查的 stage 不跑，只有后面的 stage 才报的错不算对不上；
    别的 node kind 的 node 先定不下时算对不上（现在没有别的 node kind，dot syntax 启用之后有）。
    它只定 `concept_instance` 的一条线索留不留；最后那一次读入照常跑完、照常报错。placeholder 作 node kind 之前的代码里，试读跑完全部的 stage。
54. 一起看几个 placeholder（5.7）的时间，在 placeholder 作 node kind 之前的代码上量（2026-12-12）：
    - 没有卡住的 placeholder 时，这一步一次都不进。
    - 例子 `(x ⊞ y) ⊛ z`：每次读比标了类型的同一段文本多 75–100 微秒，其中有多出来的一轮类型推断。
    - 一个候选都排除不了时（N 个 placeholder 共用一个类型、各 c 个候选，结局是报歧义）：试 N·c 次，每次试把别的 placeholder 各看一遍，
      共看 N + N·c·(N−1) 次；看的次数随 N 平方涨，没有上限。这一步在 N = 30 时约 12–15 毫秒，N = 50 时约 24 毫秒。
55. 抄了读语句代码的 AFP 工具（AOT 等）里，引号里的 mark 只管那条语句，structure 子句抛 `Match`；
    开着 `pattern_aliases` 时，被括号套住的等式里的 `=:` 留着，`fun` 拒绝这条等式，绕法是在右边写注解 `t ⟦structure: C K⟧` 或写下标（4.4）。
56. 同一个证明块里先写的 mark 在前（4.5；4.7 第 2、3 级）：后写的同类型的 mark 对两者都提供的 key 不起作用，不出声。
    正在读的语句自己的管整条语句的 mark 也排在证明块里已写下的 mark 之后：`assume "group G" (structure)` 之后，`have "group H ⟦structure⟧ ⟹ x * y = y * x"` 里的 `*` 是 `G` 的。
    要后一个结构的，写下标或注解，或把 binder 写出来。Isabelle 自己的 `(structure)` 同样以先声明的为默认结构。

header（续）：
57. X 的 header 里，继承的名字与 Isabelle 的常量同名时（`inv`、`sup`、`norm`），与在块里一样有两个候选（2.4、5.6）：
    只靠它定类型的假设报 12.2 类型未定的那一段，要标一次类型（写 `(x :: 'a)`、加 `x ∈ carrier` 这样的前提、写 `inv⇘\<S>⇙`，或写长名）；
    继承的那一条类型对不上、Isabelle 的常量对得上时读成 Isabelle 的常量，不出声。X 自己的 field 在自己的 header 里是固定的变量，没有这件事（第 6 节）。
58. header 的错一次只报最先碰到的一处，后面的要等它改掉才报；同一次检查里还没定的 placeholder 一起报（5.8）。
    碰到的先后不全照书写的先后：`where` 的右边、第 2 类假设与第 4 类假设的单独检查都先于各子句的检查（第 6 节）。
59. 第 4 类假设自己的 structure term 用基础的表与写在它前面的第 4 类假设读（第 6 节）：只由这条假设自己或写在它后面的第 4 类假设带来的符号在那里用不上。
    类型自带的那一条对得上时读成它，不出声，而 header 别处与 X 的块里读成那条假设带来的；
    对不上时报错（没有任何候选、而后面有提供者时是 12.2 的 header 那一句）。与 mark 之间的规则相同（第 6 条）。
60. 类型是 concept 的 field 的 `where` 的右边用 major parent、第 2 类、X 自己的 field 与写在它前面的类型是 concept 的 field 读（第 6 节）：
    只由这个 field 自己、写在它后面的这种 field 或第 4 类带来的符号在那里用不上：类型自带的那一条对得上时读成它，不出声，否则报错（12.2）；
    这个 field 自己与写在它后面的这种 field 的名字报 A 区的"循环引用""尚未定义"那两句。
61. header 里一个假设名下的几条命题各是一条语句（第 6 节）：要同一个 mark 时各写一次（注解 `t ⟦structure: C K⟧` 不加前提，写下标也行）。
    以为 mark 管到同名的别的命题时，那条与没有这个 mark 时一样读：X 的表提供的 key 读成 X 的；X 的表不提供的，
    concept 自己的符号报 12.2 的"没有写结构、没有任何候选"那一段，借用的 stock 符号读成 Isabelle 的，
    名字照 2.4 读（Isabelle 的常量，或被封闭成 `⋀` 的变量）；除那一段报错之外都不出声。

view 的插入（续）：
62. 自动插入 view 的那一步使文本的另一棵 parse tree 也类型正确时，原来只剩一棵类型正确的文本报 Isabelle 的 "Ambiguous input"（7.2）；
    从不悄悄读成另一个项，8.1 对有几棵 parse tree 的文本的保证靠的就是这一条。Isabelle 的 coercion 对这样的文本也是如此。
    例：`uM :: 'a mon ⇒ 'a set` 与 `uG :: 'a grp ⇒ 'a set` 共用记号 `UU _`，`G` 是群时 `UU G` 报这个错。
63. 报错与 warning 里照写法引的 structure term 里，用户写的 composite name 印成它展开的那串 view（其中的 view 照常隐藏，`show_concepts` 开着时是整串），不是用户写的那个名字（7.3）。
    默认下这就是 D 区印检查过的同一个结构的样子：`G` 声明成群时，写的 `group.semigroup G` 在报错里、在目标里都印成 `monoid.semigroup G`。
    两处不同的只有：`show_concepts` 开着时；默认下恰好两个 view 的一串、套在单看自己定不下 concept 的结构上时
    （如没有声明类型的变量；检查过的项在那里可以印成 composite name，报错里印那两个 view）。印出的读回去是同一个结构，`⌂` 指着用户写的原文。

打印：
64. 下标里省 view 的判断不等各个运算的写法定下来（8.3）：有行匹配、却没有一种写法读得回来的运算，它的头要的 concept 不算进判断，
    别处的下标因此可能多写出 view 或写成 `k⇘C K⇙`；读回去仍是同一个项。
65. concept 的机制在此处接管一个短名时，Isabelle 的同名常量印限定的名字，只按名字判断、不看类型（8.4）：
    group 的块里 `Hilbert_Choice.inv f` 印成 `Hilbert_Choice.inv f`，即使裸写的 `inv f` 按类型读回去也是它。
    Isabelle 自己对被固定的变量或同名的常量挡住短名的常量也是这样按名字印。
66. 折回的 notation 旁边的 view 不藏（8.5），印出的读回去都是同一个项：
    - 它的操作数上的 view 整串都印（两个及以上时照 7.3 印成 composite name）：group 的块里写的 `hom_to O` 印成 `hom_to (ordered_group.group O)`，
      虽然那里读 `hom_to O` 也把 view 补回来。
    - 直接套在它上面的那个 major parent 的 view 不藏，它外面的照常藏：`units (grp.mon (rng.add R))` 印成 `units (grp.mon add⇘R⇙)`，不印成 `units add⇘R⇙`。
      碰得到的只有结果的类型是 concept 的类型、又被折回成 notation 的运算（如类型是 concept 的 field 的名字），
      并且它作不折回的常量、或声明了类型的变量的参数，那个位置要的是它的 concept 的祖先。
    - 缘由：折回时的写法是按运算的完整类型验过读得回来的；紧挨着它的 view 藏掉之后，文本在那里给它的类型就变了，读回去可能挑成另一个候选。

类型的短名（续）：
67. 块里走 stock 的路声明的类型的 mixfix 进 theory 的文法、处处可读、不看 mark；这样的类型，短名要有结构提供才读得出，记号不用（10.3）。
68. 只认 type constructor 的名字的地方不经表读：块里声明的类型在那里写长名，在它自己的块里、在有结构提供它的短名的地方也一样；
    写了短名时是 Isabelle 的 `Undefined type name`（没有 12.8 的那两行），Isabelle 有同名的类型时悄悄读成它（10.2）。翻译规则里的类型名同样（10.6）。
69. 块里声明的每个类型名在之后的 theory 里都成为 key：没有结构提供这个名字的地方，项里写这样的类型时，
    报错少了 stock 的 `Failed to parse term` 那一行，并且在检查时才报（10.2）。
70. instance context 里依赖它固定的类型变量的类型声明被拒绝（10.3）；退路：在 ambient structure 的 concept 的块里声明，或在 theory 里把类型变量写成参数。
71. 经表读的短名没有长名，`monoid.q` 写不出（10.1、10.6）。
72. `concept_instance` 的参数的类型（`for` 的变量的、`if K: "类型"` 的）看不见这条声明自己的参数带来的 mark；
    看不见时照第 25 条悄悄读成块的或全局的同名类型，没有时 `for` 的变量报 12.8 的 "no structure here provides it" 那一段（10.6）。
73. instance context 里声明的 datatype，与实例的结构的类型上已有的 datatype（实例的 concept 自己块里的、它继承来的、
    或同一个类型上别的 concept 块里的）同名时，包为它生成的常量（`case_tr` 等）撞上已有的名字类 key，这条声明按 3.5 被拒绝；
    报错说的是 `case_tr`，不是用户写的类型名；要换类型的名字（10.3）。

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
77. 块里走 stock 的路声明的类型印成短名（10.7）之后，只认 type constructor 的名字的地方（10.2 列的那些）不收印出来的 `tr`；
    长名只在 hover、`names_long`、`show_concepts` 下或块外看得到。`print_concept` 在块里印，类型是祖先的块里的类型的 component 印成 `f :: "tr ⇒ 'a"`，
    而 header 的 `+` 项不读短名（第 21 条）。
78. `show_concepts` 开着时块里声明的类型印长名（8.6、10.7）；带隐藏的参数的类型（`'a monoid.t`）总印长名。
79. 在已有这个 template key 的 theory 里才声明的、或只加进局部上下文的同形状的 stock notation 不 displace（2.7）：
    - 用到这个符号的文本有两棵 parse tree。只有一棵类型对得上时读它，Isabelle 每次印歧义的 warning，一个项里 n 处有 2^n 棵；两棵都对得上时是 "Ambiguous input" 的报错。
    - Isabelle 逐棵检查时看不到语句头上的 mark（4.7）：只有它提供这个符号时 concept 的那棵落选，stock 的那棵类型对得上就读成 stock 的常量，信号只有那条歧义的 warning。
    - 再声明一个已被 displace 的常量的 notation（concept 借用了 `lattice_syntax` 的 `⊓`，下游再写 `unbundle lattice_syntax`）把它的产生式带回文法：
      这个符号在 stock 的类型上两棵树读成同一个项，Isabelle 仍报 "Ambiguous input"；去掉那条声明或写 `unbundle no` 之后恢复，这个符号照旧由类型自带的那一条读出。
    - 到下一个 theory 开头，theory 层声明的这些产生式被 displace；只在局部上下文里的、目标是 syntax constant 的不变。
    - 退路：`no_notation`、`unbundle no`，或不写那条声明。
80. 读了才看得出是整条 `C K` 的 header 假设（或读 header 时认成第 4 类、检查之后是第 2 类的）使 header 被拒绝（第 6 节、12.3），
    header 别处没有用到它带来的名字或符号时也是；要照报错写成 `C K`。
    这条报错在各子句都读得出之后才报：别的假设因少了它带来的符号而先报错时，先看到的是那一句。
    报错里的项不折回缩写（折回会给回用户写的那个缩写）：库的缩写与 composite name 展开印（`N ∩ elems` 印成 `inf N elems`，`{}` 印成 `bot`），
    照写读得回同一个项。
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
83. 第 5 类随不带参数的 nested concept instance 的声明而来（3.2 第 5 类；作者 2026-12-18 批了 E 区去掉 `import_concept` 之后）：
    - 没有另写的一步，也关不掉；块的作者不再用一行 `import_concept` 选。
    - 从声明起，它填的 key 在 C 的块里、C 下面的块里与点名 C 的 mark 下照它读：原来没有候选、报错的符号读成实例的运算；
      实例的类型上借用的 stock 符号从类型自带的常量改读成实例的运算（5.6）。
    - 实例在另一个类型上、与 C 共用一个符号时，此后元素的类型没被别处定下的语句要标类型（3.3）；库给一个 concept 加这样的实例，会使用户后来的语句要标类型。
    - refinement 里先声明实例、后声明它带来的 key，声明被拒绝（3.7，"inherits" 那一句）；要先声明这个 key。
    - 两个实例带来同一个 key：先声明的胜，另一个写下标。
    - 名字被取代的 nested concept instance 不再给第 5 类；之后读的文本读新实例的或别的实例的符号。
- 第 83 条：Fable agent 2026-12-17 受作者委托接受（`concept_D_open_items_2026-12-15/fable/class5_trigger.md`）。
84. 不接受 mark 的地方 concept 的类型上的 `(structure)` 的拒绝（4.6、12.4）：
    - `obtains`、`consider` 与 header 之外各处 `for` 上的报错不说用户写的关键字，只说 `here`，位置指出在哪里；header 的 `for` 说 "for"，其余的 `for` 说 `here`。
    - locale 表达式的 `for` 上引的是命令的名字（"interpretation"），不是 "for"。
    - ML 里造的、不带位置的 `(structure)` 不拒绝，是 Isabelle 的结构（与 2.11 别的报告相同）。
    - 覆盖的是到达 Pure 的 `New_Mixfix` 钩子的（经 `Proof_Context.read_var` 读的变量、`notation`/`write`、`syntax`）；
      别的包另外从文本读声明的变量的，不在其内（Pure 里没有，AFP 没查）。
- 第 84 条：Fable agent 2026-12-18 受作者委托接受（`concept_D_open_items_2026-12-15/fable/refused_marks.md`）；那一句作者 2026-12-18 批。
85. 块里照 stock 声明的类型印短名（10.7）在检查之外、带命令括号的 context 里打印时（`term`、`typ`、`value` 等带括号的诊断命令；证明里的目标不在这种状态），
    一次打印里每个由 key 命名的 type constructor 把括号的 mark 重读一遍（M7）：比关掉短名的钩子每次打印多 0.02 至 0.21 ms，
    一个结构 1.22 至 2.12 倍、三个结构 2.43 至 3.10 倍，超出指引。补救要把 Pure 的钩子改成每次打印先建一次，没有做。
    （2026-12-18 量，负载 1.9 至 6.6，`concept_D_open_items_2026-12-15/review/batch6_remedy/RESULTS.md`。）
- 第 85 条：作者 2026-12-18 10:30 UTC 接受。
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

95. 语句头上写成短名的类型，每读一次把这条语句写在它前面的 mark 重读一遍（10.6），两个这样的类型之间什么也不留；
    Isabelle 把语句头上每个变量的类型读两次，所以 m 个 mark 之后的 k 个这样的变量读 2·k·m 次 mark。
    2026-12-20 量（`concept_D_open_items_2026-12-15/read_timing/results_run1.txt`、`results_run2.txt`，负载 3.7 至 6.0）：
    整条 `lemma` 命令 parse 并运行到证明之前，单线程，不含 GC 的 CPU 时间，8 轮取最小；
    `G :: nat monoid` 上 m 个 `assumes "monoid G" (structure)`，之后 k 个 `x :: q`；基准是同一条命令把类型写成 `"nat list"`。两次运行：

    | mark 数 m | 变量数 k | 短名（µs） | 基准：类型写全（µs） | 差（µs） | 倍数 |
    |---|---|---|---|---|---|
    | 1 | 1 | 1183、1163 | 1056、1051 | 127、112 | 1.12、1.11 |
    | 1 | 5 | 1701、1901 | 1359、1474 | 341、428 | 1.25、1.29 |
    | 3 | 1 | 1706、1722 | 1495、1512 | 210、210 | 1.14、1.14 |
    | 3 | 5 | 2609、2558 | 1781、1779 | 828、780 | 1.47、1.44 |
    | 10 | 1 | 3616、4234 | 2970、3858 | 646、376 | 1.22、1.10 |
    | 10 | 5 | 6235、7064 | 3321、3712 | 2914、3352 | 1.88、1.90 |

    每个这样的变量：一个 mark 之后多 0.07 至 0.13 ms，三个之后 0.16 至 0.21 ms，十个之后 0.38 至 0.67 ms。
    一个变量的各行在指引之内（十个 mark 的一次运行 1.22）；五个变量的各行超出。
    "只在一次读入的调用里记"（8.5）在这里没有可记的：读一个类型的那一次调用里 mark 只读一次，重复出在两次调用之间。
    补救是每个 mark 在它生效时读一次、存在语句头的上下文里：要 Pure 在 `add_statement_marks` 处让钩子交回改过的上下文，
    读 mark 用的也从"读到这个类型时已有的"变成"这个 mark 生效时已有的"（10.6、第 39 条随之改）。
    读法因此不同的是在 mark 之后、类型之前才给 mark 的结构里的变量定类型或给其中的类型变量定 sort 的语句，
    现在都读得出（2026-12-20 实测，contrib/concept 07af910）：
    - `assumes "monoid G" (structure) constrains G :: "nat monoid" fixes x :: q`：`x :: nat list`；
    - `structure "G" :: "_ monoid" fixes G :: "nat monoid" and x :: q`：`x :: nat list`；
    - `assumes "monoid (G :: 'a monoid)" (structure) fixes y :: "'a::order" and x :: q`：`x :: 'a list`。
    前两种那时报 12.8 的"还不知道"，其中"before this place"那半句在那里不对；第三种那时怎样读没有查。
    `assumes` 的 mark 之后再 `fixes` 它的变量本来就被 Isabelle 拒绝（`Duplicate fixed variable(s)`），不在其内。
    没有做：省下的至多是上表里的差（一至三个 mark 时每个变量 0.07 至 0.21 ms），
    换来的是上下文里留一份跨调用的读法（8.5 不设）和这三种写法被拒。
    2026-12-22 在 ba78ac1 上再量一次（`read_timing/results_full_2026-12-22.txt`，负载 5.5 至 7）：短名 / 类型写全（µs）按上表的行序
    1287.6 / 1194.5、1909.6 / 1626.0、1983.5 / 1920.1、2836.2 / 2231.5、4227.1 / 3625.8、7962.7 / 4208.3，
    倍数 1.08、1.17、1.03、1.27、1.17、1.89，不比 2026-12-20 差。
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
    - check：`Main` 555.2、547.1 µs；只有 `Concept` 的 575.0、567.1。stage −200 那一步在 `Main` 0.8 µs，在 `Concept` 14.7 µs，关掉 view step 8.1 µs：
      view step 的检测约 6.6 µs（第 18 条），D 区自己的检测约 7 µs；约 6 µs 没有分清（`Main` 量两遍，推断那一段就差 70 µs）。
      不带位置地读，多出的一样，所以不是 typing report。没有定义 concept 也有这份代价，不来自 concept 的表。
    查过：这样一批上 stage −200 的每一步本身就是提前返回的检测（批里有没有 mark、类型短名的表空不空与有没有 stand-in、复合名、
    `expand_propositions` 在每个 `Trueprop` 处问是不是结构、view step 的 `needs_step`、有没有 trigger 或 mark），没有哪一步做了已有的检测本可跳过的事。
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
| 没有声明类型、也没有 mark 的结构变量上的 `k⇘G⇙`（5.8），有几个候选时经 node 接口：读入 | 1.2 倍以内；随有这个 key 的 owner concept 的个数的增长另报 | 同上 |
| concept 的项的打印：不带下标的写法、带下标的写法，符号与名字分开 | 1.2 倍以内 | 同上 |
| 增长 | 每处的时间不随一条语句里的处数涨，也不随没有这个 key 的 concept 的个数涨 | 报作者 |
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
  | D | 结构的类型不知道、有这个 key 的只一个 concept，300 条语句 | 把 notation 写成常量 | 1181.2 / 1297.4 | 0.91 | 679.8 / 585.7 | 1.16 |
  | D | 同上，一条语句里 1、5、20 处 | 同上 | 984.6 / 947.6、1756.2 / 1914.0、7004.8 / 8492.0 | 1.04、0.92、0.82 | 624.2 / 510.7、1167.1 / 988.5、5268.5 / 5001.0 | 1.22、1.18、1.05 |
  | G1 | B1 的文本，theory 里另有 11 个没有这些 key 的 concept | 同一段文本在只有前两个 concept 的上下文里 | 1235.9 / 1203.3 | 1.03 | 717.0 / 699.4 | 1.03 |

  借用符号的普通文本另在 1 分钟负载 2 以下量了三次（`read_timing/results_a_run1.txt` 至 `results_a_run3.txt`，探针 `read_timing/probe_a/Read_Timing.thy`），
  合计的中位数：A2 1.17、A3 1.17；更密的文本（C2 的 300 条，每条 3.3 处，`LB` 里块外、`group` 的块里）1.18、1.20，后者在边上，算在内；
  check 单独都超过 1.2（A2 1.22、A3 1.21、更密的 1.32、1.36），指引按合计判。这一行已没有余量，第一个移植过来的库量时要看。
  试过"只在一次读入的调用里记"（8.5）：一批里没有 mark 时按 key 记下候选，一条语句至多省 4.4 µs，量不出差别，没有留（`symbol_list/memo.diff`）。
  一条语句里的处数增长：D 行一个 concept 时带 concept 的读法与写成常量的读法一样随处数涨，关掉 view step 也一样（2026-12-22 console 实测，`read_timing/attr2.txt`），是 Isabelle 自己的类型推断。
  没有用到 concept 的文本（A1、A1t、A2 与 A3 里不含借用符号的）超出 1.05，由第 100 条接受；
  E 行见第 95 条，B3m 行见第 99 条，带 placeholder 的各行只记（第 13 节）。
101. 语句的 `abbrevs` 的右边单独检查（9.1）时，整个就是一个 mark 的右边照写在命题里的 mark 读，不是 structure 子句的 mark。所以：
    整个是 5.10 的 `e ⟦structure⟧`（`e` 的头是 trigger）的右边单独检查报 "must be a concept fact"，虽然它用在整条命题处时照写出来读得出；写 `C e ⟦structure⟧`。
    整个是 `(K :: T) ⟦structure⟧` 的右边也报这一句（原先单独检查通过，但绑到的是命题 `C K`，用处都被拒）；要绑一个结构并标记它，写 `structure "K" :: "T" (is ?K)`。
    （Fable agent 2026-12-23 定，`concept_D_open_items_2026-12-15/fable/whole_mark_rhs.md`。）
102. 语句的 `abbrevs` 的右边单独检查时等于在语句末尾再写一遍，语句的 mark 全都生效，它自己的用处带给语句的 mark 也在内（9.1）；证明里的 `?x` 就是这样读出的项。
    一个用处里，右边的一部分若是一个 mark 的 structure term（右边里写的 mark，或右边用在 `C ?x ⟦structure⟧`、structure 子句里），那一部分只带前面的 mark 读（5.5）。
    这一部分里有一个 key 也由这个 mark 或后面的 mark 提供时，证明里的 `?x` 与那个用处不同，与同一段文字写在语句后面或写在证明里相同。
    例：group 的块里 `abbrevs ?h = "group (sub K) ⟦structure⟧" assumes "?h"`，假设是 `group (group.sub 𝒮 K)`，证明里 `?h` 是 `group (group.sub (group.sub 𝒮 K) K)`；
    右边不写 mark（`abbrevs ?S = "sub K" assumes "group ?S ⟦structure⟧"`）一样。structure 子句是镜像：`structure "sub K" :: "'a group" (is ?X)` 后面 `assumes "P ?X"` 读成
    `P (group.sub (group.sub 𝒮 K) K)`，证明里 `?X` 是 `group.sub 𝒮 K`。补救：key 写上结构（`sub⇘𝒮⇙ K`）；要绑一个结构并标记它，写 `structure "K" :: "T" (is ?X)`。
    header 的 `+ abbrevs` 不出这种差别（header 的命题各是一条语句，不交出 mark）；规则的绑定只代换、不另绑。
    （Fable agent 2026-12-23 定，`concept_D_open_items_2026-12-15/fable/rhs_own_check.md`，不改代码；两处读法 2026-12-23 实测，`abbrev_tests/probe2`，测试在 Instance_Test、Marks_Test。）

## 待定

原先的第 5、6、8、11、13、14、15 条已由 Fable agent 2026-12-16 受作者委托定下（8.7、5.5 与 9.2、9.5、12.10、12.2 与 12.8、10.2 与 12.8、10.7）。
7. dot syntax 启用时再定的三件（9.4）：dot_syntax 怎样问到 D 区按类型读的函数；写成 dot 写法的 structure term 在类型推断之前要认出的四处；名字要不要印成 dot 写法（作者定）。
   启用 dot syntax、把 dot_syntax 放进 feature 的链里由作者下令。块里的 `record` 在自己的类型上的登记见 A 区文件待定。
10. 读入与打印的时间：指引与量法已定（第 14 节"读入与打印的时间"）；读入已在 ba78ac1 上量过、判过（2026-12-22，同处末一条与第 100 条）。
    还开着的：经 node 接口的（等 node kind）；第一个移植过来的库。
    符号列表的自动打印的时间（8.7）已量（2026-12-20，07af910，负载约 5，单线程，不含 GC 的 CPU 时间，8 轮取最小，
    `concept_D_open_items_2026-12-15/read_timing/list.txt`）：算一次列表，2 个符号 48 µs，22 个符号 524 至 529 µs，
    块里另有两个 mark、共 25 个符号 35 行 918 µs；theory 里多 50 个不相干的实例时 2 个符号 64 µs、22 个符号 569 µs；
    同一个上下文里读一条短命题 378 至 464 µs。只在交互模式下、每条带来新的 implicit structure 的命令花一次。
    类型的短名的打印的时间（10.7，`fable/stock_type_short_print.md` 第 7 节的 M1 至 M7）已量
    （2026-12-18，`concept_D_open_items_2026-12-15/review/batch6_remedy/RESULTS.md`）：M1 至 M5 在波动之内；
    检查里的 typing report 每处重读 mark（M6，1.19 至 1.34 倍）补救后 0.99 至 1.04 倍；M7 超出，见第 14 节第 85 条。
    打印已量一次（2026-12-16，负载 4.5 至 5.8，`concept_D_open_items_2026-12-15/review/rereview/RESULTS.md`）：
    借用了符号的普通文本 1.13 至 1.15 倍，在指引之内；没有用到 concept 的文本 1.06 至 1.11 倍，改之前的代码也一样，超出指引。
    补了提前返回之后（contrib/concept 0749574）再量（2026-12-17，负载 < 2，`concept_D_open_items_2026-12-15/review/batch2/RESULTS.md`，
    同一套量法，含 GC 的经过时间，带对照）：没有用到 concept 的文本 string_of_term 1.04 倍（约 29 µs，基准约 28 µs），在指引之内；
    借用了符号的普通文本 1.17 倍（约 43 至 45 µs，基准约 37 至 39 µs），在指引之内，103 个 key 时算上对照的波动贴着上限；
    比 1.13 至 1.15 高，是因为基准（folding off）自己也走了提前返回、变快了。
## 已知、暂未签收的代价

原先的 27 条都已由 Fable agent 2026-12-16 受作者委托定下：接受的在第 14 节第 43 至 74 条、第 79 条与第 80 条；
第 3 条、第 5 条、第 26 条与第 7 条的第三部分改了设计（8.4 的打印的翻译、2.7 每个 theory 开头的那一步、第 6 节读 header 时的类别与建好的表比较、
2.11 只对带位置的标注报）；第 12 条里"印长名"那一件由 10.7 的决定去掉（已实现，contrib/concept 2368d68）。
第 5 条与第 26 条要的两句文字作者 2026-12-16 批（12.5、12.3）。

`(is ?X)`（4.2）与写出的结构里绑定了项的变量（5.1）带来的八项代价均已接受，见第 14 节第 86 至 93 条
（`fable/structure_is.md` 第 6 节、`fable/bound_structure.md` 第 4 节）。
