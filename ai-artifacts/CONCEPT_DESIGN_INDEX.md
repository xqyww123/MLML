# concept：公共设计（入口、术语表、跨区的规则、文案的通用规则）

本文件是 concept 设计的入口。它只写不属于单个区的设计：concept 是什么、设计原则、名字与 activation 与导入与补全四件机制的分工、跨区的规则、术语表、
代码的架构、用户可见的文案的通用规则、与 TAT、AoA 及语义检索的接口。
词义以第 4 节的术语表为准；各区文件给出更细的定义，不得与它矛盾。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
维护：concept B2。

## 0. 各区与它们的文件

| 区 | 文件 | 管什么 |
|---|---|---|
| A 区 | `CONCEPT_DESIGN_A_DECLARATION.md` | `concept` 命令与 header、声明的生成物、名字的规则、concept 的块、lookup chain、块里的定理怎样存、填 concept 前提、隐藏已有的 locale |
| 类型层 | `CONCEPT_DESIGN_T_TYPE_LAYER.md` | concept 的类型与值、view 的 projection、view 与 field、source、selector simproc 与 selector Simpset、`C.equality` |
| B 区 | `CONCEPT_DESIGN_B_REASONING.md` | `concept_fact` 的搜索、intro table、条件的关闭、assumption destruction 与 activation、item rule、各种规则怎样进表、补全、缓存 |
| C 区 | `CONCEPT_DESIGN_C_INSTANCE.md` | `concept_instance`、instance context、family |
| D 区 | `CONCEPT_DESIGN_D_NOTATION.md` | notation、mark 与 implicit structure、projection 的自动插入、类型的短名（块里声明的类型照 Isabelle；短名经 lookup chain）、局部上下文里的 warning |
| E 区 | `CONCEPT_DESIGN_E_IMPORT.md` | 导入：import site 与自动导入、`use_concept`、`of_concept`、`[concept_export]` |
| 关系的 entailment | `CONCEPT_DESIGN_R_RELATION_ENTAILMENT.md` | feature `extended_cong` 里关系之间的 entailment 的引擎（不属于 concept 包，concept 建在它上面） |

## 1. concept 是什么

### 1.1 本质

- concept 是一元的结构定义：一个 concept 的全部参数装进一个值，这个值的类型是 concept 的类型（refinement 用它的 major parent 的类型，1.3）；
  块里只有一个固定的变量 `\<S>`，就是这个值。
- concept predicate `C` 只收这一个值；`C t` 读作"`t` 是一个 `C`"。
- 所以导出的 lemma 里，concept 的机制引入的 schematic 变量只有 `?\<S>`（连同它的类型里的类型变量），
  而 `?\<S>` 只出现在常量的参数的位置（selector、view 的 projection、块里定义的常量、concept predicate），从不在项的头上。
  - 例：结合律导出为 `monoid ?\<S> ⟹ monoid.mult ?\<S> (monoid.mult ?\<S> ?x ?y) ?z = monoid.mult ?\<S> ?x (monoid.mult ?\<S> ?y ?z)`，
    左边的头是常量 `monoid.mult`，不是 schematic 变量。
  - 导出的 lemma 都是 first-order 的，可以放心挂 `simp`、`intro`、`elim`；消掉前提 `C ?\<S>` 是 first-order 的匹配。
- 这是 HOL-Algebra 手工做的那一套（`'a monoid_scheme` 加 `(structure)`）的自动化。
- concept 不是 locale：谓词由 `concept` 命令自己定义；块由 concept 自己那种命名的 target 打开（5.1）。
- 一切 fact 只有 global form（`C ?S ⟹ …`），块里也一样：块里 `by (rule assoc)` 之后留下子目标 `C \<S>`，要写成 `by (rule assoc) (rule C_axiom)` 这样。

### 1.2 值从哪里来

- 用户只用 `concept_instance` 造实例；构造子与 `Abs` 对用户封死。
- 带具体内容的值只有两个来历：`concept_instance` 定义出的常量（及其应用），与 projection 取出的 view。
- 用户的文本里的 structure term 可以是任何类型为 concept 的类型的项（变量、实例、view 的项、`if`、`SOME`、用户的函数的值），但它们的值都来自上面两处。
- `concept_fact` 自己的规则只处理变量、`concept_instance` 定义出的常量及其应用、projection 取出的 view 这几种形状；
  其余的形状（用户的函数、`if`、`SOME`）用以那个头部常量或固定变量为键的 `[concept_intro]` 规则（B 区文件 3.2），没有这样的规则时由用户自己证。
- notation 与结构分开：notation 只按用户写出的 mark 与所在的块读到具体的结构（3.2，D 区文件）。
- proof method 不猜结构：没有一个 proof method 自己消掉 concept 前提，也没有一个自己实例化结构变量；
  `rule`、`erule`、`drule`、`frule`、`OF` 把规则的每条 concept 前提都留成新的子目标。
  例外只有 `concept_fact`：它默认从证明里已有的 concept fact 给目标的 schematic variable 取值（参数 `no_inst` 关掉；B 区文件）。

### 1.3 类型

- 除了 concept 本身，没有 record extension。
- 每个拥有类型的 concept（存新 field 的、没有 major parent 的、或写了 `concept (no_type_reuse)` 的）有自己的类型构造子，是 type class `concept` 的实例；
  这个 class 唯一的运算是谓词 `concept`，它读的是值里的 hidden field。
- refinement 是不拥有类型的 concept：没写 `(no_type_reuse)`、又不存新 field 的（只加假设，或它的 view 全由 `where` 给出）；它与它的 major parent 共用类型。
- 结构里的 view 经 projection 取：major view 的 projection 用 parent 的名字（`group.monoid`）；header 里带名字的 view 的 projection 用这个 view 的名字（`ordered_group.ord`）。
- 每个拥有类型的 concept 绑一条 `C.equality`（各 component 相等则结构相等），挂 `[intro?]`。
- 细节在类型层文件。

### 1.4 两条硬性要求

- 像 `string` 这样的类型要能成为加法的 concept 的实例。例：先 `instantiation string :: plus`，再用 `concept_instance` 把加法那个 field 设成 `plus`；
  `+` 本身仍是 stock 的 `plus`，selector 的等式把两边接起来。
- ring 的加法群要能重用 group 的证明。

### 1.5 设计原则

- Isabelle/ML 层的用户可信：调用 `global_form` 的包、往 intro table 登记规则的代码、调用 assumption destruction 的接口的代码，都假定遵守文档写明的契约。
  不加运行时的防御性的检查；违约的后果由内核兜底，不会不健全。
- 假设用户的行为合理，不为故意配置出的问题场景设计。
  concept 假设用户的配置满足的条件（工况）、测试与例子怎样以它们为准，收在 3.6；各区的测试都在这些条件之下。
- 不在 concept 的系统设计上做 hack；不属于 concept 的逻辑的写法检查放到 TAT。
- 不过度设计：只为提前报错而加的检查不加；错误到证明里才暴露是可以接受的。
- "少做"不是设计上的理由。
- 一般情况下，后向（等目标来时由搜索去用）比前向（fact 出现时就做出来、存下）好；选前向要有充分的理由（B 区文件）。
- 不给单条规则的使用计数来剪枝；每次运行由总的上限 `concept_extraction_limit` 结束，维持停机的责任在写规则的人，规则最好从设计上就不会回环（B 区文件）。
- 包内的证明不直接用系统的 simplifier：用固定规则的 rewrite 加 `rule`，或换掉规则集。
- 凡是由 simproc 给出的等式，都有对应的 Sledgehammer 的 fact trigger
  （fact trigger：Sledgehammer 的一个扩展，目标里出现某种项时现场产出候选 fact；与 D 区的 trigger shape、trigger payload 无关）。
- 印成文字、之后要被读回的（交给 Sledgehammer 的名字、生成的证明文字、存起来再解析的字符串），只用读回过、确实是同一个项的文字：
  一律经 Performant_Isabelle_ML 的 `Roundtrip_Syntax`（包里经类型层的 `Concept_Type.text_of` 印、`Concept_Type.read_text` 读），不直接用系统的 printer。
  只给人看的报错不在此列。

## 2. 名字、activation、导入、补全：四件分开的机制

一句话：块里的短名怎样读（名字）、一条 concept fact 交给包之后拆出的每条 concept fact 怎样放进 intro table（activation，2.2）、
一个 concept 的规则怎样在一个实例上得到副本（导入）、表里已有的规则碰上后来的声明时补什么（补全），是四件分开的事。它们各有各的触发、各读各的表：
activation 不打开名字空间，也不触发导入；user-registered entailment 不改变短名，也不引起导入；导入不递归；补全不重做已做过的 activation。
它们相接的地方：where an import's copy or a completion by an instance's rewrites goes into the intro table, it is taken apart and activated as a theorem handed over is
only where it is no rule (a copy), or where the entry completed comes from a theorem handed over or from what the package makes at a concept (a completion; B 区文件 3.5, 32.4);
otherwise it is stored as it stands (2.2, 2.4)；
实例的源等式与 selector 的值补出来的规则只存下（2.4）；导入读哪些 concept 的表，照名字用的那条 lookup chain（2.3）。

### 2.1 名字

- fact、bundle、attribute、method 的短名只经名字空间读：上下文带一串前缀（feature `default_fact_qualifiers`），这一串叫 lookup chain。
  - 短名 `x` 先照上下文自己的名字读（它本地的名字，或它做的别名），再按 lookup chain 的次序试 `q.x`；第一个命中的就用，不报歧义、不出 warning；
    都没有时照 Isabelle 平常的规矩。
  - 不复制任何 fact。
- lookup chain 由 target 打开时放上：
  - concept 的块（声明时的块与重开的块相同）：这个 concept，然后是沿 parent 边到得了的各个 concept
    （major parent，与形如 `D u` 的 header 假设，`u` 是 `\<S>` 外面套着零个或多个 major chain 上的 projection）；次序与前缀在 A 区文件。
  - view 的名字：在 `ring` 的块里写 `add.x`，照这条链读成 `ring.add.x`；不读成这个 view 的 concept 的 `comm_group.x`，
    要那个 concept 的 lemma 就写它自己的名字（A 区文件 7.4）。
  - instance context：实例自己的在前，后面排上：
    global concept instance 排所声明的 concept 的 lookup chain（`context int.group` 是 `[int.group, group, monoid, …]`）；
    nested concept instance 排 ambient structure 的 concept 的 lookup chain（`context group.sub` 是 `[group.sub, group, monoid, …]`）；
    family 里不定义常量的成员先排它所接的成员，与同样接在那个成员上、concept 是它祖先的成员（近的在前），再排所声明的 concept 的 lookup chain
    （`context int.comm_monoid` 是 `[int.comm_monoid, int.monoid, comm_monoid, monoid, …]`）。细则在 C 区文件。
- 例：`context ordered_group begin` 里写 `rule mono` 找到 `ordered_group.mono`，写 `rule assoc` 找到 `monoid.assoc`。
- 块里证的 lemma 只存一次，照 stock 的导出存成 `C.foo: C ?\<S> ⟹ …`；块里不留本地的副本，块的各层也不用任何名字再记它；
  声明性的 attribute 作用在存下的 global form 上，theory 一次、块的每一层各一次，它的参数与定理经同一个导出离开块（A 区文件 7.5）；
  短名经 lookup chain 读到 `C.foo`（A 区文件）。
- assumption destruction 不绑任何名字。要某一条拆出的条件时写全局的 destruction lemma，
  如 `group.sub.closed[xOF s]`、`group.sub.closed[of_concept "group (group.sub G H)"]`。
- activation 从不打开名字空间；user-registered entailment 不改变任何短名。
- 项里的短名（field、块里定义的常量、view 的名字、实例名）不是 fact 的名字：它们是 D 区的 static notation table 里 entry 的名字。
  同一个常量上可以挂几张实例的表（family 里不定义常量的成员用它所接的成员的常量，如 `int.comm_monoid` 用 `int.monoid`）：
  在 instance context 里照这个上下文的 lookup chain 的先后，第一张有这个名字的表胜出；
  instance context 之外两张表给出不同的项时，在用到处报歧义，要写全名（D 区文件）。

### 2.2 activation

- 一条 concept fact `C t` 交给包时做的整件事叫 assumption destruction，分两段：
  - 拆：用实例的 destruction lemma 与用 `[concept_extraction]` 登记的规则，从进来的命题里取出它推得出的 concept fact。
  - activation：对走到的每条 concept fact `C t`，把 `C` 的 activation list 在 `t` 上实例化，化成 selector-normalized form，放进 intro table；
    表里已有一模一样的就不放。列表里能由一条声明时登记的规则倒着够到的条（带标记的条）由闸决定跳不跳过，多数情形跳过。
    放进去的不挂 `[intro!]`、不给 notation、不起名。
  - A fact formed while a concept-fact condition of a selector equation stays open is stored as written, and also with the condition in front and the rewrite made (B 区文件第 25a 节),
    so what is proved later does not depend on when the fact that closes the condition comes.
- A theorem handed over is taken apart and activated: the theorem of an instance, a theorem declared `[concept_intro]` without a concept-fact premise and such a copy at an import,
  a fact handed over in a proof, a completion by an instance's rewrites where the entry completed comes from a theorem handed over or from what the package makes at a concept
  (B 区文件 3.5, 第 21 节).
  A rule is stored as it stands and nothing is taken out of its conclusion: a theorem declared `[concept_intro]` with a concept-fact premise and its copy at an import, the rule of an instance,
  the rule about `concept` at a rewrite, parent, view and item rules, a rule about an arbitrary structure;
  so are the completions of rules, and those made with the equations of a concept, the source equations of an instance and the values of selectors
  (the owner, 2027-01-01: the package joins no two rules in advance; `contrib/concept` e46af76).
- 证明里得到的 concept fact 默认不交给包（选项 `auto_concept_extraction` 默认关）。交给包的办法：打开这个选项，在 fact 上写 `[extract_concepts]`，
  或由代码调 `extract_concepts`。Minilang 把每条命令的新 fact 合成一批，用一次不带名字的 note 交给包（7.3）。
- activation 只往 intro table 里放规则；它不打开名字空间，也不触发导入。

### 2.3 导入

- 导入把一个 concept 的规则在一个 import site 上做成副本，并用 selector Simpset（含各实例的 `rewrites` 等式）改写成用户在那里写的样子。
- import site：header 里带名字的 view（major view 不是）；用户的 simp 在它上面改写得了东西的实例，声明时自动导入。
  改写得了东西指：有标了记的组，或有取自另一个结构的 view（实例自己不算），或带 `rewrites`；带不带参数、带不带条件、是不是多态、是不是 nested 都一样。
  不定义常量的 family 成员随它所接的成员；同类型的条件 refinement 成员总是 import site。
- 用户的 simp 什么都不改写的实例不是 import site：要用它上面的规则时写 `foo[xOF …]` 或 `foo[of_concept "…"]`，
  或在证明里用 `use_concept K: "D t"`（它不留 import site）。
  nested 实例作用在 nested 实例的项上（子群的子群）也没有 import site。
- 没有 `import_concept` 命令：theory 层、块里、instance context 里的三种写法都去掉，不换成别的命令。
- 一次导入只读这个 concept 与它 lookup chain 上的 concept 的表；导入进来的东西不再递归地触发别的导入。
- 导入不随 user-registered entailment 走，也不随 introduction rule about an arbitrary structure 走：
  一个只经这两种规则才是 `D` 的结构上，没有 `D` 的规则的副本；要用时写 `use_concept "D t"` 或 `r[of_concept "D t"]`。
  例：登记了 `cc: cyc ?G ⟹ comm_group ?G`，`Z7` 是 `cyc` 的实例：`concept_fact` 证得出 `comm_group Z7`，但 `comm_group` 的规则在 `Z7` 上的副本不会自动做出。
- 导入的是有登记过的 handler 的那些声明：`simp`、`iff`、`intro`、`elim`、`dest`、`rule`（只为 `[rule del]`）、`[concept_intro]`、extended cong 的 `cong`、
  Calculation 的 `trans`、`sym`（`contrib/concept` bdd70a7），连同它们带 `!`、`?` 的写法；别的包可以为自己的 attribute 登记 handler。副本只在不导入就用不上时才挂声明；
  `trans`、`sym` 的副本另在 Calculation 已有能推出它的规则时不挂（E 区文件 4.4）；
  concept 前提里有变量的副本，还要匹配时定得下这些变量、并看得见一个结构，才挂。
  A copy that is too general is not declared: at an instance that gives a field as a bare parameter, a copy whose matched part
  has that parameter on its own, such as the closure rules on a subgroup
  (the direction check and the pattern test, E 区文件第 5 节).
- 为这些声明做出来、又变了样的副本得到名字（`K.foo`），按 fact 给，不为起名多做副本；没有声明的 lemma 没有副本。
  标了 `[concept_export]` 的 lemma 在每个 import site 得到有名字的副本，原件的声明重挂到副本上。
  其中的 `[concept_intro]` 也照写的重挂：concept 前提里有一个结论与条件都没有的变量时，副本也登记（E 区文件 4.3）；
  证明里显式写 `use_concept` 也一样。33.1 的变量检查只用于补全（B 区文件）。
  【E 区的决定 A3（Fable，`concept_E_import/own_part_20261226/decision_fable.md`），作者 2026-12-27「按 Fable 的决策来」；`contrib/concept` c6d370d】
- 导入不做 case 分解：用模式写的 field 的值在副本里原样留着。
- 细节在 E 区文件。

### 2.4 补全

- intro table 在 theory 层始终补全：表里已存的一条 concept intro rule，与一条会改变它的声明同在一个 theory 时，包把两者合起来的结果存一次。
  会改变它的声明：五种等式（由 projection 的定义式读出的等式、header 的 `where` 映射的 field 的等式、实例的 source 的等式、selector 在实例上的值、`rewrites` 等式）。
  Also a rule added by `[concept_import_simp]` (B 区文件 33.6); its concept-fact premises are put in front as those of an instance's equations are.
  selector 在实例上的值喂进补全，由导入那边在实例处的对照检查定（B 区文件 33.1）：实例带条件时，每条值前面带这个实例的 `concept` 前提，与它的 `rewrites` 等式一样。
- 只加，不重做：不重做已做过的 activation，activation list 不变，搜索不倒着用等式。证明里不补。
- 补出来的规则怎样进表，按等式的种类分：what an instance's rewrites complete is taken apart and activated only where the entry completed comes from a theorem handed over
  or from what the package makes at a concept (B 区文件 32.4);
  concept 的等式、实例的 source 的等式、selector 在实例上的值补出来的只存它自己（source 的等式量过：不拆时没有丢目标，38.4 第 3 项；
  selector 的值由导入那边在实例处重做的对照检查查；B 区文件 32.4）。
  补全的一步用到的等式里有一条要拆，这一步补出来的就拆。
- A forward-use rule (such as `pg`) acts only where a context takes a fact apart; it gives nothing to the table of a theory or to an activation list, declared early or late (B 区文件第 28 节).
- 工具的规则（simp、intro、elim、dest、iff、extended cong、trans、sym）不补全，在 import site 得到副本。另有两条路让它们碰上 concept 的等式：
  - concept 自己的 notes（块里存下的、header 假设、theory 层写的）里的 intro、elim、dest、iff 的 classical 一半、extended cong 的 `cong`、`trans`、`sym`，
    在 concept 自己的结构变量上还有一份用 concept 的等式改写过的副本；
    这一步不是 import site（E 区文件）。
  - simp 规则进 simpset 之前先化成下层的写法（类型层文件）。
- theory 层写的这类规则，恰有一条 concept 前提 `C ?x`、`?x` 是 schematic 变量、并出现在工具拿去匹配的那一部分里时，
  也记成 `C` 的一条 note，在各 import site 得到副本（E 区文件）。
- theory 层的 concept intro rule 由补全处理。导入只在 `use_concept` 里或对标了 `[concept_export]` 的 note 才登记这类副本（2.3、B 区文件 33.3）。
- 细则、深度的规则、仍不补的例外与施工的次序在 B 区文件。

## 3. 跨区的规则

### 3.1 一个类型上一个意思

- 共用一个类型的所有 concept 里，同一个符号连同同一个类型、或同一个名字（名字只看名字）只指一个项；由一条命令写下的冲突在声明处报错。
- 不由命令写下的冲突（经 header 带进来的，或 theory 合并之后才出现的）两边都留着，在用到处报歧义。
  - 其中一边是 refinement 自己声明的那一条时，refinement 自己的表里只留它自己声明的；按类型读时两条都是候选（D 区文件第 14 节第 50 条）。
- refinement 与拥有类型的 concept 共用类型，所以 refinement 不能给继承来的符号或短名另绑一个项。
- 细则与文案在 D 区文件。

### 3.2 notation 从哪里来

- 不写结构的符号或名字指哪个结构的运算，只由三样决定：用户写出的 mark，如 `fixes G :: "'a group" (structure)`（类型是 concept 的类型时）、
  `structure "K" :: "T"`、`assumes "C K" (structure)`；所在的块的结构；读 concept 的 header 时，header 里整条是"concept predicate 作用在一个 structure term 上"的假设。
  块外另有 Isabelle 的默认结构，只为已有的库里被 displace 的 indexed 常量给候选。
- 没有 mark 的 concept 假设不给 notation；concept fact 从不给 notation；assumption destruction 与 notation 无关。
- 没有 mark 时，`x * y`、`x + y` 读作 Isabelle 自己的运算，Isabelle 这一层不出 warning（提醒由 TAT 做，第 7 节）。
- 有几个候选时按类型挑，在类型推断里做：经 feature coercion 加进 Pure 的 deferred node 接口（D 区文件）。

### 3.3 dot syntax 现在不启用

- 结构与 component 一律写成普通的常量：`group.sub G H`、`carrier_struct.carrier K`；块里说块自己的结构时照常裸写（`carrier`、`sub H`、`x * y`）。
- dot 写法的设计保留，启用时再做（D 区文件）。

### 3.4 `concept_strict_mode`

- 配置选项 `concept_strict_mode`，默认 `false`。
- flex mode（默认）下，下面几种情形给 warning、照旧收下；strict mode 下报错、拒绝：
  - 不该标 `[concept_extraction]` 的引理标了（B 区文件）。
  - 后来的 theory 里重开的块里，lemma 或 nested concept instance 的名字盖住这个 concept 声明时造出的 fact
    （parent rule、view 的规则、`equality`、header 里用户写的假设；A 区文件）。
  - `rewrites` 等式的前提是合取、其中一支是 concept fact（C 区文件）。
  - header 的一条假设把 concept fact 写在合取里面（D 区文件）。
  - import 了 `Concept` 的 theory 里新写 Isabelle 原有的三种写法：不是 concept 的类型的变量上写 `(structure)`；新声明带 `\<index>` 的 mixfix；
    新写类型里有 `index` 的 `syntax`。这三样在 flex mode 下块外给 warning、块里报错（D 区文件）。
- assumption destruction 探测到循环的提示与撞上限的那一行不随模式变，两种模式下都是 warning：循环是登记的规则合起来的性质，
  在第一条碰到这些规则的 fact 上才看得出，那条声明本身没有错；会循环的规则里最常见的形状，strict mode 已在规则自己的声明处拒绝（B 区文件第 28 节）。
- TAT 与在 TAT 里跑的 AoA 在 strict mode 下工作（第 7 节）。

### 3.5 structure term 写在命题的位置

- 命题的位置上写的项，头是 `concept_instance` 定义出的常量或 view 的 projection 时，读作它的 concept fact：`assumes "group.sub G H"` 读作 `assumes "group (group.sub G H)"`。
  只看头，变量不读（`assumes "K"` 要写 `group K`）。`if subgroup: "sub H"` 带上的条件因此是 `sub H` 的 concept fact。
- 这一步是 D 区读入时的一步（D 区文件 5.10）：头是 trigger shape 的写法（`sub H`、`sub⇘G⇙ H`）与写出长名的（上面的 `group.sub G H`）都这样读
  （`contrib/concept` f8c5da4、0a87675；C 区文件第 12 节）。

### 3.6 concept 假设用户的配置满足的条件（工况）

本节原是 B 区文件第 17 节，作者 2026-12-27 令挪到这里（B 区文件第 17 节留着指向这里）。
【作者 2026-12-27「此外建议把 B 计划中的工况拿出来放在各区共用的顶层计划文件中」】

concept fact engine（搜索与关条件）与 `concept_instance` 假设下面十五条。前九条是用户的配置，条文在所指的各节；这里收在一起，并记下作者 2026-12-27 新定的几处。
改所指的任何一节时这里跟着改。各区的测试都在这些条件之下。
【作者在 concept B1 会话（B1 转述）2026-12-27「非常好，这些都需要最后写到计划/文档里小心维护」；
第 1 至 8 条由 concept B1 收集，连同每条的出处与作者的原话：`concept_B1_mepo_2026-12-20/assumed_conditions/CONDITIONS_2026-12-27.md`】

#### 3.6.1 条件

1. 规则连同它的前提写在 selector-normalized form 上；目标可以照写出来的样子给（B 区文件第 4 节、第 24 节；B 区文件第 16 节第 2 项里作者 2026-12-25 的话与那里的补救）。
   - 判法（作者 2026-12-27 新定）：一条规则只在这种时候算没有写在 selector-normalized form 上：登记它时，变量任意，
     selector Simpset 改写了它的一个项。也就是有一条不带前提的等式（`wr G = tp G`，规则写在 `wr G` 上），
     或一条 `concept _` 前提对每个对象都成立的等式。
     登记时结论在规则自己的前提之下化，每条前提在它前面的前提之下化（`contrib/concept` fd5d00c），所以判的时候也这样：
     等式 `concept (rp x) ⟹ rw x = rv x` 旁边的规则 `concept (rp x) ⟹ concept (rw x) ⟹ concept (ra x)` 登记时第二条前提被改写成 `concept (rv x)`，
     按这个判法不算写在 selector-normalized form 上；两条前提倒过来写（`concept (rw x) ⟹ concept (rp x) ⟹ concept (ra x)`）照写出来的样子存下，是合乎条件的。
   - 规则的项只在某个具体的对象上才变得可以改写（靠关于那个对象的一条 fact，或靠代入）时，规则是合乎条件的，引擎在那里要管用。
     合乎条件的例：等式 `concept (comm_group G) ⟹ center G = G` 旁边的规则 `concept (group G) ⟹ concept (subgroup (center G) G)`；
     只有 `sel (mk S)` 上的等式时写在 `sel X` 上的规则。
   - 操作上的判法：先声明 selector 等式，最后登记规则，看存下的条目是不是规则照写出来的样子。
   - 【作者在 concept B1 会话（B1 转述）2026-12-27「我们压根都不考虑有 rule 不是以 normalized form 去写的」；
     对"写在一条带 `concept _` 前提的 selector 等式左边上的规则"：「可以不把 `concept _` 视作条件 / 所以不算」】
2. 登记做不到的地方，设计已写明：selector Simpset 的一次运行到了步数上限时交回它的输入，所以表里可以有没化完的规则（B 区文件第 4 节）；
   后来加的等式由补全跟上，补全只加不改（B 区文件第 32、33 节）；只有前提被改写的条目不再存一遍，代价是多一些目标，不丢证明。
3. selector 等式经包进来：实例的 `rewrites`，或 `[concept_import_simp]`（B 区文件 5.1、33.6）。
4. 带 `concept _` 前提的 selector 等式是平常的东西，带不带条件由写它的人负责；前提没证出的地方这一处不改写，尽力而为，没有完备性保证
   （类型层文件 8.1、8.2）。
   The entry is then also stored with the condition in front and the rewrite made (B 区文件第 25a 节); so for a premise that is any concept fact, not only `concept _` (the owner 2027-01-02).
5. 条件用用户的 simpset 关，结果像 `by simp` 一样随它变（B 区文件 6.5）。
   用户的 simp 规则互相冲突是用户的问题，这种配置不考虑（作者 2026-12-27 新定）。
   【作者在 concept B1 会话（B1 转述）2026-12-27「那不是用户的问题吗！这种畸形的配置不要来考虑！」；问要不要写进设计：「C 写」】
6. 不排除绕圈的规则；它们带来的是写明的界限（B 区文件第 16 节；本文件 3.4：循环是登记的规则合起来的性质）。
7. 用户的行为合理，不为故意配置出的问题场景设计（本文件 1.5）；Isabelle/ML 层的调用方守约。
8. `[concept_intro!]` 只标在等价上：安全的意思是规则的前提也由结论推得出，登记时不检查（B 区文件 3.4）。
   `!` 标在不是等价的规则上，是用户的配置问题（作者 2026-12-27 新定）。
   【作者在 concept B1 会话（B1 转述）2026-12-27，问这算不算用户的问题：「B 算」】
9. `concept_instance` 的声明不漏写必要的 `if`：值要用到的结构参数本该是某个 concept 的实例时，写 `if K: "'a group"`，不只写 `for K :: "'a group"`。
   漏写了的声明不考虑：比较值只假设声明里写出的条件（C 区文件第 5 节），两种相等的写法可能比不出相同，交给用户证的那条相等因缺这个条件而证不出（类型层文件第 14 节第 21 项）。
   它带来的报错、没化到的地方，以及搜索里因为缺了这个条件（如 `group K`）而证不出的目标，都不算数。
   【作者 2026-12-27「然后把 concept_instance 中用户少写了必要的 if 也列在工况之外」；
   作者在 concept B1 会话（B1 转述）2026-12-27，问搜索里普通的"条件没证出"要不要也归进来：「我认为归进来也不算错，是可以归进来的」】

第 10 至 13 条是关于搜索的假设：设计照它们取舍，不成立的地方按后果写明，不另加机制。

10. 假设越多，搜索只会越快：在一些假设之下撞到上限的目标，假设更少、剩余的上限不更多时也证不出。
    【作者在 concept B4 会话 2026-12-29「可以有一些假设，例如当假设更多的时候，搜索只会更快」】
11. 假设越多，能证的只会更多，不会更少。所以一个目标在一些假设之下失败过，在同样或更少的假设之下就算失败。
    Where it does not hold: a further hypothesis makes a premise of a selector equation hold, a goal is rewritten, and a rule written on the earlier writing no longer meets it.
    Where that premise is a concept fact this no longer happens for what the package has stored: it is stored also with that premise in front and the rewrite made (B 区文件第 25a 节、32.4、33.6);
    beside the rule `concept (group G) ⟹ concept (subgroup (center G) G)` and the equation `concept (comm_group G) ⟹ center G = G`
    the table has `concept (comm_group G) ⟹ concept (group G) ⟹ concept (subgroup G G)`.
    It still happens where the premise of the equation is no concept fact (`P G ⟹ f G = g G` beside a rule written on `f G`), and in the cases that B 区文件第 25a 节 lists as still dependent on the order.
    There a goal that can be proved may be missed; the way out is to state a rule on the rewritten writing too.
    【Replaced by a Fable agent by the owner's delegation, 2027-01-02 (`concept_reasoner_next/order_f1r/fa2/decide2/DECISIONS_fable_2027-01-02.md` section 3); the first sentence is the owner's of 2026-12-29】
12. 撞到上限的搜索，重来一次也不会成功。不成立的情形：第一次证出的中间结果留着，第二次借着它们刚好够。出路是调高上限。
13. 会绕回同一个目标、又各自多加一个假设的规则，对同一个目标不超过 5 条。更多时可能撞到上限；不为它设计，也不拿它量性能。
    【第 11 至 13 条由 concept B4 提议，作者在 concept B4 会话 2026-12-29「全部同意」】

第 14 条是关于用户的 ML 代码的假设，不成立的地方同样只写明后果，不另加机制。

14. 用户交给 simplifier 的 ML 代码（simproc、solver、looper、subgoaler），在证一个条件的途中不并行地起 tactic：
    不在里面调 `auto`、`simp_all` 这类会把几个子目标分给几个线程的东西。
    - 不在此列、照常支持的：用户自己用 `auto` 同时证几个目标；这种代码一个接一个地调 simplifier，失败了换一条路。
    - 不成立的情形：一个 simproc 在里面对两个子目标调 `auto`，两个子目标都要搜索 `concept`。那时数到的目标数随线程的快慢变；
      接近上限时，或者一个子目标问到了正在证的目标时，同一个条件可能这次证出、下次证不出，偶尔有内部的异常冒出来。
    【由 concept B1 提议，作者在 concept B1 会话 2026-12-29「同意」；依据：`concept_B1_mepo_2026-12-20/caught_give_up_decision/DECISION.md` 1.1、1.2】

第 15 条又是关于搜索的假设，与第 13 条说的是同一类规则，不成立的地方同样只写明后果，不另加机制。

15. 会绕回同一个目标的规则各自加的假设，互相不改写：把它们放在一起化简，每一条的写法都不变。
    - 不成立的情形：两条规则各加 `P ∧ (P ⟶ concept (g1 S))` 和 `P ∧ (P ⟶ concept (g2 S))`；化简后一条保持原样，另一条变成 `concept (g_i S)`，
      哪一条变随处而异。又如一条加 `x = y`，另一条加 `concept (f x)`。
    - 后果：失败过的目标在同一组假设之下再来时认不出，要重新搜索，变慢；前一例的规则到 5 条时撞上限，今天证得出的目标会证不出。
    【由 concept B4 提议，作者在 concept B4 会话 2026-12-29「同意」】

#### 3.6.2 怎样用这些条件

- 测试、计量，以及每一个拿来当作收益或代价的证据的例子，都在这些条件之内；之外的例子不算数，也不报告。
  【作者在 concept B1 会话（B1 转述）2026-12-27「concept fact engine 的测试必须在其假设的工况下进行」】
- 遇到一个坏结果，先分清根源：是搜索机制，还是用户的配置。只有前一种要报告、要修。
  【同上「请你分辨一下问题的根源是什么，是我们的搜索机制还是用户的配置就他妈有问题」】
- "移植的库与包的测试里没有见到"不是接受一处损失的理由。
  【同上「"而且没见过"必须特别小心！我们现在手头的实例数据非常有限！大多数有用的情况实际上你都没见过！」】
  B 区文件第 16 节里靠"移植的库与包的测试里没有量到"站住的几处代价因此失去这条依据（第 2 项的第二处在内，正由一个 Fable agent 重新定）；
  【待定】这几处等 concept B1 交来结果再改，在那之前照旧。

## 4. 术语表

每个术语固定一个写法；代码、注释、英文的文档一律用英文的那一个。

### 4.1 concept、值、类型

- **concept**：一元的结构定义（1.1）。
- **concept predicate**：每个 concept 的谓词 `C`，由 `concept` 命令定义。
- **concept fact**：形如 `C t` 的命题，`C` 是 concept predicate 或谓词 `concept`。
- **structure term**：类型是某个 concept 的类型的项；写出它不需要任何 concept fact。
- **concept instance**：concept 的具体实例，不按来历限定：`concept_instance` 定义的、view、上下文里有 concept fact 的 structure term 都是。
- **`concept_instance` 定义出的常量、view 的 projection**：不设术语，就这样直说。
- **parameterized concept instance**：参数表不空的实例；`for` 的变量与 `if x: "类型"` 引入的参数都算，nested concept instance 都算。
- **nested concept instance**：在 concept `C` 的块里（或用 `(in C)`）定义的；常量是 `C.x`，第一个参数是 ambient structure。
- **global concept instance**：在 theory 层定义、不属于任何 concept 的块的。
- **ambient structure**：nested concept instance 所在的那个 concept 的结构 `\<S>`；
  nested concept instance 推出 ambient structure 的 concept fact 的那条 destruction lemma 叫 `C.x.ambient`（`ambient` 是 `if` 子句的保留名）。
- **destruction lemma**：实例的每条条件一条、从 `concept (实例的 structure term)` 推出那条条件的引理，名字是实例名加条件名
  （`group.sub.closed : concept (group.sub ?G ?H) ⟹ …`）；nested concept instance 另有 `C.x.ambient`（C 区文件）。
- **拥有类型的 concept、refinement**：1.3。
- **owner concept**：拥有一个类型的那个 concept。
- **type class `concept`、谓词 `concept`**：每个拥有类型的 concept 的类型都是这个 class 的实例；谓词 `concept` 是它唯一的运算，读 hidden field。
- **hidden field**：把实例成立的条件数据化的那个 `bool` 的分量，存的是实例的 premise list 的合取；premise list 为空时是字面的 `True`。
- **premise list**：一个实例的条件照先后排成的表；nested concept instance 的在这些条件推不出 `C \<S>` 时以 `C \<S>` 打头
  （所以没有条件的 nested concept instance 存的是 `C \<S>`，没有条件的 global concept instance 存的是 `True`）。
- **`C.equality`**：1.3。

### 4.2 header 与 view

- **parent**：只指 major parent，即 header 里第一个不带名字的项；每个 concept 至多一个。**major chain**：沿 major parent 一路往上的那串 concept。
- **parent 边**：major parent，以及形如 `D u` 的 header 假设，`u` 是 `\<S>` 外面套着零个或多个 major chain 上的 projection。
- **field**：concept record 的字段：atomic 的、单个的，通常直接存着（group 的 `carrier`、`mult`、`one`、`inv`）。
  header 里类型是普通类型的带名字的项是带名字的 field（`norm :: "'a ⇒ real"`）；
  view 里没有被 `where` 给出的 field 在这个 concept 里没有名字，叫匿名的 field。
- **view**：一个或多个 field 组合成的 concept record，所以叫视图。header 里类型是 concept 的带名字的项是一个 view（`ord: "'a order" where …`）；
  major parent 那一项给出 major view（refinement 的 major view 就是结构自己，没有 projection 取它）。
  结构 `X` 的 view `q` 指 `C.q X` 这个结构，可以一层层往里（`group.monoid (ring.add R)`）；结构自己也是它自己的一个 view：空路径上的那一个，不经 projection（作者 2026-12-27「算」）。
  header 的 `where` 让两处 view 是同一个结构时，同一个 view 有几种写法。用户可见的文字里不出现。
- **projection**：取出一个 field 或 view 的函数。带名字的 field 的 projection 也叫 selector（`monoid.mult`）；
  view 的 projection 有两种：major view 的 `C.P`（`group.monoid :: 'a group ⇒ 'a monoid`）与 header 里带名字的 view `q` 的 `C.q`（`ordered_group.ord`）。
  用户可见的文字里不出现。
- **component**：用户可见的文字里对 header 里带名字的项的叫法，field 与 view 都算（第 6 节）。
- **由 projection 的定义式读出的等式**：header 的 `where` 把一个 view 整个交给一个 hidden field 字面上是 `True` 的项时，这个 view 本身的、不带条件的等式
  （`concept ('a, 'b) c = G: "'a group" + h: "('a, 'b) group_hom" where GA = G + …` 的 `group_hom.GA (c.h ?S) = c.G ?S`）；
  以及声明时由它们派生补出的等式（类型层文件第 7 节、7.1）。
- 作者 2026-12-27 定了 field、view、projection 的叫法；代码的标识符与注释里的叫法还没有跟着改。
- **selector**：带名字的 field 的 accessor（`monoid.mult`）；view 的 projection 不是 selector（类型层文件）。
- **composite name**：major chain 上两个及以上 projection 连成的一个名字（`group.semigroup`）。
- **mapping**：`where` 里的一条 `路径 = 项`，把一个 view 或 field 等同于那个项；被映射的 view 或 field 不另存。
- **source**：实例的一个 view（实例自己也算）整个取自一个已有的项时，这个项是那个 view 的 source。
- **mark**：用户写出的"把 structure term `K` 按 concept `C` 读"的声明。**implicit structure**：mark 或所在的块给出的、不写下标时可用的结构。

### 4.3 规则与表

- **`concept_fact`**：倒着证 concept fact 的搜索（B 区文件）；以 proof method、simp 的 solver 与 attribute `[[concept_fact "P"]]` 三种入口出现。
- **intro table**：`concept_fact` 的搜索去匹配目标的那张表，里面存的全是 concept intro rule；分 static part（theory 的数据）与 contextual part（证明上下文的数据）。
- **concept intro rule**：结论是 concept fact 的规则，前提可以是零条（表里的一条 concept fact 也是）。
  有四个来历：实例自己的规则；声明 concept 时生成的规则（parent rule、view 的规则、header 假设的规则、`C.q.concept`、item rule）；
  用户用 `[concept_intro]` 登记的规则，以及用 `[concept_extraction]` 登记的 introduction rule about an arbitrary structure；
  activation、补强、补全与导入放进来的。
  另有一种：实例的 `rewrites` 等式的左边是经 major chain 上的 projection 取出的 view 时，声明实例时登记的那条关于 `concept` 的规则（B 区文件 3.6）。
  - 系统在声明时生成的都有名字，`rewrites` 等式登记的那一条除外；每个 concept 通往谓词 `concept` 的那一行是 `concept_entailment` 的行，不在这几种之内，不起名（A 区文件 4.2）；用户的可以没有名字；
    activation、补强、补全得到的不起名；导入的副本不起名，`[concept_export]` 的副本除外（2.3）。
  - 实例的裸名上绑一条 fact：没有前提的实例绑它的规则本身（`int.group : group int.group`）；有前提的实例绑它的 iff 的形式
    （`group.sub : group (group.sub ?G ?H) ⟷ …`），分开前提的那条只在 intro table 里。没有 `.intro`、`.iff`。
- **construction rule**：由 concept predicate 的定义式得到的 intro 方向的规则，不绑名字，只用于证明新实例满足 concept。
- **parent rule**：只指 major parent 的那条，名字是 `C.⟨parent 的 concept 名⟩`（`ordered_group.group`）。
  view `q` 的那条叫"view `q` 的规则"，名字 `C.q`。是 parent 边的 header 假设的规则用假设的名字。不绑 `.axioms`。
- **用 `[concept_intro]` 登记的规则**；`[concept_intro!]` 登记的是安全的（对它自己的结论是当且仅当）。
  标记定这条规则的 leap，所以它影响 `concept_fact` 在几个解里取哪个、在距离与 leap 的上限之内找不找得到解，
  也影响 `concept_instance` 的 stage two 用不用它；对 introduction rule about an arbitrary structure，还决定 stage one 认不认它
  （要写 `!`、并且 concept 距离是 0；user-registered entailment 写不写 `!` 都一样；B 区文件 7.4、第 30 节，C 区文件）。
- **用 `[concept_extraction]` 登记的规则**，按形状分：
  - **普通的 extraction rule**：第一条前提不是 concept fact、又不是 introduction rule about an arbitrary structure 的（`mp`、`bspec`、`sub C G H ⟹ C G`）；拆 fact 时用。
  - **向前用的规则**：第一条前提是 concept fact、又不能后向用的（`pg: group (prod ?G ?H) ⟹ group ?G`）。
- **introduction rule about an arbitrary structure**：结论是裸的结构变量上的 concept fact `D ?S`、并且 concept 前提写在结构本身上
  （某条前提是同一个变量上的 `C ?S`），或都写在从它取出的结构上（`?S` 的 view，或带别的参数的 field 的 projection 作用在 `?S` 上取出的结构，如 `graded.comp ?S i`）的用户规则，不论用哪个 attribute 登记都这样叫；
  恰好是 `C ?S ⟹ D ?S`、对所有类型成立的除外；把构造拆开的（`pg`）不算（B 区文件）。
- **user-registered entailment**：恰好是 `C ?S ⟹ D ?S`、对所有类型成立的引理，用 `[concept_intro]` 或 `[concept_extraction]` 登记；只在 theory 里收。
  - 单说 entailment，只指 concept fact 之间的：定义给出的（refinement 到它的 major parent、同类型的 header 假设、每个 concept 到谓词 `concept`）与 user-registered 的。
    关系之间的蕴含（`normal N G ⟹ subgroup N G`）不是 entailment；extended cong 那边的叫 entailment rule（关系的 entailment 的文件）。
  - 搜索沿两种 entailment 走；xOF 与 `of_concept` 填 concept 前提时也沿两种走，跨类型时还经 major view 的 projection（A 区文件第 8 节）；
    导入读哪些表、怎样分组，与短名一样，只沿 parent 边（lookup chain，2.1），不随 user-registered entailment 走；
    导入判断一条规则要不要做副本时靠搜索，搜索随两种 entailment 走（B 区文件第 30 节）。
- **`concept_entailment`**：concept 声明时写下的、定义给出的 entailment 的表；user-registered entailment 不在里面（B 区文件）。
- **presuppose**：structure term `t` presuppose concept fact `F`：证关于 `t` 的目标时，`F` 算作目标本来带着的要求，不算规则多要的。
- **selector-normalized form**：一个命题或一个项（structure term、值位置上的实参、等式的一边）经 selector Simpset 化简之后的样子（B 区文件第 4 节）；intro table 里的规则按它存，搜索在结构位置上按它比。
- **结构位置**、**值位置**：一条 concept fact 的 structure term 里，类型是 concept 类型的实参位置是结构位置，其余的是值位置（如 `zmod n` 的 `n`）。
  搜索在结构位置上照字面匹配，值位置上的实参按相等比（B 区文件 5.10）。
- **assumption destruction**：一条 concept fact 交给包时做的整件事：拆，然后 activation（2.2）。
  选项与 attribute 的名字里说 concept extraction（`auto_concept_extraction`、`concept_extraction_limit`、`[extract_concepts]`），指的是同一件事。
- **activation**：assumption destruction 的第二段（2.2）。不指给 lemma 造本地的副本，也与 Isabelle 的 locale 把存着的声明再施加一次无关。
- **activation list**：每个 concept 在声明时算好的一个定理的列表，元素形如 `C ?S ⟹ D (…?S…)`，有的另带别的前提（B 区文件第 27 节）；元素叫"activation list 里的一条"。
- **带标记的条、闸**：列表里能由一条声明时登记的规则倒着够到的条带标记；闸决定一次 activation 里它跳不跳过（B 区文件）。
- **item rule**：声明 concept 时由 activation list 里不带标记的条登记成的后向的规则；与某条 header 假设陈述相同的叫 `C.a`，其余合成一个 fact `C.item_rules`。
- **补强**：一条结论为 `C (V u)` 的规则进表（`V` 是零层或几层 major chain 上的 projection，`u` 是按 `D` 声明的实例的 structure term），
  而 `C (V u)` 沿 parent 边给不出 `D u` 时，表里另放一条前提相同、结论为 `D u` 的规则；它何时顶替原规则在 B 区文件。
  例：`P ?H ⟹ monoid (group.monoid (group.sub G ?H))` 进表时成为 `P ?H ⟹ group (group.sub G ?H)`（新规则顶替原规则，B 区文件 3.6）。
- **补全**：给表里已经存下的规则补做一遍，只往表里加，不重做 activation（2.4）。
  **concept 的等式**：由 projection 的定义式读出的等式与映射的 field 的等式。**实例的等式**：source 的等式、selector 在实例上的值、`rewrites` 等式。
- **查找表**：证明上下文里记着已交来的、不是 concept fact 的 fact 的各种样子、供关条件时查的那张表；concept fact 从不进它（B 区文件 6.4）。
- **strict mode、flex mode**：3.4。

### 4.4 名字空间与导入

- **lookup chain**：2.1；feature `default_fact_qualifiers`。
- **块**：`concept C … begin … end`，以及之后的 `context C begin … end` 与 `(in C)`。
- **global form、local form**：theory 里存的 `C ?\<S> ⟹ P ?\<S>`；`\<S>` 固定、开头的 concept 前提已消掉的 `P \<S>`。
- **`global_form`**：Pure 的一个通用的开关：它之下存定理、做定义、做声明的结果照 theory 的 target 的方式存。
  concept 的块与 instance context 里，`definition`、`datatype`、`codatatype`、`primrec`、`datatype_compat`、`copy_bnf` 六个命令走它
  （`record` 在 `localized_record` 做好之后加入）；`fun`、`function`、`inductive`、`typedef` 等不走，存下的定理带 `C ?S`（A 区文件）。
- **导入、import site、副本**：2.3。对已有的 import site 补上新规则叫"保持最新"。**concept 的 notes、note**：导入读的、每个 concept 一组的规则，相当于 stock locale 的 `notes`，其中一项叫一条 note（作者 2026-12-15：不叫"行"）。
  **handler**：一种声明登记给导入的、说"这种声明的副本怎样做"的处理函数。
- **`[concept_export]`**：2.3；没有反面的标记。
- **`of_concept`**：`r[of_concept "P"]` 先用 `concept_fact` 证出 `P`，再照 xOF 的做法用它填 `r` 的第一条 concept 前提。
  每个有自己常量的实例另存定理 `x.of_concept : concept (x…) ⟹ D (x…)`（family 里不定义常量的成员没有）；`of_concept` 也是 `if` 子句的保留名。
- **`use_concept`**：证明里的导入命令，`use_concept K: "D t"`，`K` 是可省的前缀。
- **`rewrites`**：每个实例把 `rewrites` 子句里留下的等式（多余的被忽略，C 区文件）绑成的 fact（`int.group.rewrites`），这些等式都登记为 `simp`；`rewrites` 是实例的名字空间里的保留名。
- **selector simproc、`concept_selector`**：每个 selector 与每个 view 的 projection 各一个 simproc，按参数的头现场合成"它作用在一个结构上等于什么"的等式；
  有字段等式 `x.f` 且 `concept_selector` 不给等式或给的是同一条定理时，交给 Sledgehammer 的名字用 `x.f`，否则用 `[[concept_selector "t"]]`。
  用户还可以写挂在 fact 上的 `h[concept_selector f]`（类型层文件 8.3）。
- **selector Simpset**：类型层维护的内部的 simpset：selector simproc、关 `concept _` 条件的 solver `concept_condition`、各实例的 `rewrites` 等式、
  一组固定的 HOL 规则（51 条，去掉值带来的 `UNIV` 与由此留下的 `True`、`False`；类型层文件 8.1，清单在 E 区文件 6.6）。
  它没有用户可见的名字；用户只经 `[concept_import_simp]` 往里加、从里删规则，固定规则与实例的等式也删得掉（E 区文件 6.6）。
  导入、assumption destruction、`concept_instance` 都只用它。
  notation table 的规范化不用它：只用 concept 的等式（由 projection 的定义式读出的等式与映射的 field 的等式），不用实例的等式，entry 里的实例的 structure term 因此保持写出来的样子（D 区文件 3.1）。
- **family**：`concept_family a` 声明的 qualifier；其下 `concept_instance a: D` 定义 `a.D`（C 区文件）。
  新成员 `a.C` 有可接的成员时，接在 family 里已有的一个成员 `a.P` 上（`a.P` 叫它所接的成员），沿用 `a.P` 的 field；
  `C` 是 refinement、新成员不带条件时，它不定义自己的常量，用 `a.P` 的；带条件的 refinement 成员定义自己的常量（C 区文件）。
- **instance context**：每个 `concept_instance` 证完之后用 `context x begin … end` 打开的上下文，`x` 是实例的名字
  （nested concept instance 的是 `C.x`，family 的成员是 `a.D`），与 concept 的块是同一种命名的 target（C 区文件）。
- **`others`**：`concept_instance` 的 `where` 里的保留名：`others = t` 让别处都没给到的 component 取自 `t`（C 区文件）。

### 4.5 notation

- notation 的术语（overloaded symbol（文中的"符号"即指它）、overloaded name（"名字"）、overloaded syntax constant、overloaded symbol registry、
  overloaded name table、trigger shape、trigger head、trigger payload、implicit form、explicit form、∅ index、production、original constant、
  displace、entry 的类型、static notation table、实例的表、entry、placeholder、deferred node、printing table、`show_concepts`）以 D 区文件为准。
- "concept 的表"只指导入读的那张表（4.4），不指 static notation table。
- fact trigger 是 Sledgehammer 那边的东西（1.5），与 trigger shape、trigger payload 无关。

## 5. 架构

### 5.1 Pure 一侧

- concept 只在 HOL 上做；Pure 只留通用的接口，Pure 不认识 concept。
- Pure 里放的只有：
  - 通用的 `Hooks` functor；concept 在 Pure 里的钩子都是它的实例。
  - `Named_Target` 的通用的扩展点：外部的包登记另一种命名的 target；名字解析先问一个钩子，没人认领再找 locale。
  - 结构 `Concept`：一张表，每个 concept predicate 记着它的 concept；认出 concept 前提；Minilang 依赖的接口；xOF 用的三个钩子；缓存的入口。
  - 用它认出、挪动 concept 前提的 proof method 的改动（B 区文件）。
  - 各区列出的几处通用的导出与钩子（D 区的读入与打印的钩子、局部上下文的那个值、导入用的两处、重新登记定理的标记等）。
  - 一处通用的修正：`Variable.next_bound` 跳过已声明的名字时逐个查，不只跳一个（E 区文件 6.2 的最后一条靠它）。
- concept 自己的机制不改 `locale.ML`；隐藏已有的 locale（A 区文件第 10 节）要改它与相关的几个文件，在 concept 的 Isabelle 树里，只露出 ML 接口，没有 Isar 命令。
- 不改任何 `.thy` 文件（Pure 与 HOL 的 stock 的 theory 都算）；Pure 的新代码作为新的 ML 文件加载。目的：语义数据库里 theory 的键不变。
- Pure 的用户可见的文字不提 concept；例外有两处：D 区文件里没有加载 `Concept` 时读到 mark 的三句；
  调用过 `Locale.hide_all` 的 theory 及它的后代里，`locale`、`experiment`、`statespace` 报的 `Locales are disabled and replaced by the concept command`（A 区文件第 10 节）。

### 5.2 HOL 一侧

- session `Concept`，入口 theory `Concept`。
- `concept`、`concept_instance`、notation 的检查阶段、`concept_fact` 的搜索都在 HOL。
- 文件少、structure 大；文件名与结构名可以随实现调整。xOF 在结构 `Rule_Attributes` 里，以后同类的 attribute 也放那里。
- "类型没定下来"的检查是一个可复用的接口，不依赖类型层（A 区文件）。
- concept 给 HOL 的 `rewrite` 方法打一个补丁，使 trigger payload 的 binder 的名字不破坏它（D 区文件 9.1）；
  这个补丁已提交在 concept 的 Isabelle 树里（`src/HOL/Library/rewrite.ML`，6d05d19）。
  这个补丁在 concept 第一次公开发布之后、作为一个单独的小补丁提给 Isabelle 的开发者；何时提、由谁发，届时由作者下令，在那之前不联系任何人。
  上游收下之前（或不收），concept 的 Isabelle 树一直带着它，每次移植到新的 Isabelle 版本都多合并一个文件。【未签】

### 5.3 feature 与依赖

- feature 叫 `concept`：repository `contrib/concept`，conda 包 `isabelle-concept`，session `Concept`。它在依赖图里完全取代 light_locale。
- 次序：`sledgehammer_fact_trigger` → `default_fact_qualifiers` → `global_form` → `generic_mksimps` → `extended_cong` → `search_visibility` → `concept`
  → `dev_patches`（更下面的 base 见各 feature 的仓库；`localized_record` 现在在 concept 之下）。
  concept 的 base 是 `search_visibility`、`conditional_pat_completeness`、`abbrevs_element`（Isar 的 `abbrevs`，header 的 term binding 用它，A 区文件 2.5）、
  `localized_record`、`bash_process_kill_on_close` 与 `template_rules`（`contrib/concept` 的 `.gitmodules`）；
  `search_visibility` 的表、`find_theorems` 那一边与语义检索那一边都已做出（A 区文件）。
  D 区开写 deferred node 的 node kind 时，再加 `coercion` 作 base。
- session `Concept` 的 `sessions` 是 `Template_Rules` 与 `Performant_Isabelle_ML`（`Concept.thy` 先 import `Template_Rules`）；
  用 `-d` 载入 `contrib/concept` 的树与副本也要 `-d contrib/template_rules`，或登记它（共用树 2026-12-29 起登记了）；
  没有 template_rules 的 Pure 补丁的 Isabelle 载得进这个包，但记录的函数都不起作用（B 区第 40 节）。
- concept 不在系统 simplifier 的 solver slot（extended_cong 给 simplifier 加的、证 condition 用的那张表，不是 simplifier 标准的 solver；关系的 entailment 的文件第 1 节）里登记项。
  块里声明、reflexivity 与 transitivity 的条件是 concept fact 的关系，有它自己的 congruence rule 就为 simp 所用：
  extended_cong 1c0b672 之后，没有一项接受的条件照 cong rule 的条件证（作者 2026-12-14 05:45:06 UTC 在会话 extended cong 里「批准，去掉这个例外」；关系的 entailment 的文件），
  concept 的树自 `Isabelle2026/concept` 2c75bd9 起有这个提交；条件里的 concept fact 由 concept 登记在 simplifier 标准 solver 里的 `concept_fact` 证。
  2026-12-13 令接的那一项（`contrib/concept` d8b1db8）因此去掉
  【作者 2026-12-14 12:53:53 UTC 交 concept B2 自决（「这个交给你自决了，最好 run a Fable agent to double check」）；一个 Fable agent 复核后 concept B2 定】；细则在 B 区文件 6.1。
- concept 的现成 solver `simplifier` 用 extended_cong 的一个入口：`Simplifier.asm_full_simp_premises`，把一个子目标的前提照 `asm_full_simp_tac` 的办法化简一次、
  交出化简之后的上下文（`Isabelle2026/extended_cong` 9878478，concept 的树自 6d8f515 起；包这一侧 `contrib/concept` 7cc0422；B 区文件 6.3）。
- 类型的短名不另设表（D 区文件第 10 节，concept eb5d867）：查找与打印放进 feature `default_fact_qualifiers`（Fable agent 2026-12-23 定）；
  `type_parameter_shadowing` 经 `localized_record` 到 concept。
- concept 用到 `generic_mksimps` 的机制与数化简步数的部分；lookup chain 用 `default_fact_qualifiers`；`global_form` 的六个入口属于 `global_form` 这个 feature。
- session `Concept` 依赖 Performant_Isabelle_ML（`Roundtrip_Syntax`，读得回来的打印，1.5）。

### 5.4 xOF

- attribute 名就叫 `xOF`。`rule_attributes.ML`（结构 `Rule_Attributes`）留在 `contrib/concept`，不复制到 Minilang。
  现在 Minilang 用自己的 `Minilang_Aux.xOF`。按 `CONCEPT_A_MINILANG_PLAN.md` 第 4 节，取得到 5.5 的 record 的 theory 里，Minilang 的 attribute `xOF` 与 `SPECIALIZE` 都改用那里的 `Rule_Attributes.xOF`。
  fact 太多时由 Minilang 报错。填不上时，`SPECIALIZE` 先试证前提，attribute 不试证；最后仍填不上时由 Minilang 报错。
  例外：用不带前提的 concept fact 填 concept 前提，若它的 concept 到不了所需的那个，包的钩子直接报错，`SPECIALIZE` 不再试证。
  取不到的 theory 里与 stock Isabelle 上，两处照旧。
- 像 `OF` 一样按位置用给定的 fact 填规则的前提，`_` 跳过。另外：
  - A fact that as a whole is the premise, its hypotheses included, closes it, and nothing is left: the premise `⋀x. P x ⟹ Q x`
    and the fact `P ?x ⟹ Q ?x`, where `OF` leaves `⋀x. P x ⟹ P x`. The owner, 2027-01-02:
    「xOF 的原则是每次消除确定数目的 premises，就是 arguments 有几个就消除几个」, 「赞同，xOF 加上这一步」.
    - It is judged as the method `fact` closes a goal, but without guessing a function variable, when the conclusions of all facts
      given at plain premises have instantiated the rule: `nat_induct[xOF base step]` is `P ?n`.
    - A fact that is not the premise as a whole, or is it in several ways, fills it as `OF` does.
    - Where a premise closed would leave a concept fact without a way to fill its own, none is closed.
    - A theorem `condition ⟹ P` at the premise `P` is no such fact: its condition stays a premise of the result.
      So `r[xOF th]` and `r[of_concept "P"]` are the same theorem only where `of_concept` leaves no condition.
    - 【`contrib/concept` bfdb90d, concept A】
  - iff 规则 `A ⟷ B ∧ C ∧ D` 当作 `B ⟹ C ⟹ D ⟹ A` 用；`≡` 的定义式同样（所以 `C_def[xOF …]` 顶替不绑的 `C.intro`）。
    加载了 session `Concept` 时位置的个数由 concept 给：实例的 iff 照它的 premise list，`C_def` 照 concept 的声明的条数；把每个合取都拆开只是没有 concept 时的做法。
  - 拆出合取的各支之后，把里面的 `∀`、`⟶` 变成 `⋀`、`⟹`。
  - 填 concept 前提时接受任何推得出它的 concept fact：只走后代填祖先这一个方向，沿定义给出的 entailment 与 user-registered entailment；
    跨类型时沿 major view 的 projection 填（`monoid.assoc[xOF g]`，`g: group G`，填进 `?S := group.monoid G`）；
    前提的谓词是变量（`?C ?G`）时照 `OF` 合一。
  - 填上 concept fact 之后照 E 区做副本的函数改写一次（不做 case 分解）；几条 fact 一起给时，别的先照 `OF` 填，最左边一个 concept 的位置最后填。
    所以只给一条 concept fact 时 `r[xOF th]` 与 `r[of_concept "P"]` 是同一条定理（条件见上）。
- 只想把条件留成子目标时，用 `unfolding`，不靠 xOF。
- 与 concept 有关的几步都经 Pure 的三个钩子；没有登记时照 `OF` 原样做。

### 5.5 Minilang 依赖的稳定的接口

- 下面这些的名字与类型不变：
  - Pure 里的结构名 `Concept`。
  - xOF 用的四个函数：`Concept.is_concept_prop: Proof.context -> term -> bool`；
    `Concept.fill_premise` 与 `Concept.copy_rule`，类型都是 `Concept.fill -> (Concept.fill -> thm -> thm) -> thm -> thm`，
    其中 `type fill = {context: Proof.context, rule: thm, fact: thm, i: int, pos: Position.T}`；`Concept.iff_premise_count: Proof.context -> thm -> int option`。
    `rule` 是交给 xOF 时的那条规则（带着它的名字，别的位置都还没有填）；正在被填的那条规则仍是钩子的 state。
    xOF 设这一格；包里登记在 `Concept.Fill_Premise` 与 `Concept.Copy_Rule` 上的函数用 `...` 匹配这条记录，
    `Copy_Rule` 上的那一个从它读出规则的名字、记下一次使用（E 区的动态导入）。（Isabelle2026/concept 15c18a5 起。）
  - 三个钩子（`Hooks` 的实例）：`Concept.Fill_Premise`、`Concept.Copy_Rule`，arg 是 `fill`、state 是 `thm`；
    `Concept.Iff_Premise_Count`，arg 是 `Proof.context * thm`、state 是 `int option`。没有登记时前两个照 `OF` 填，第三个给 `NONE`。
  - 认出 concept 前提的位置：`Concept.concept_positions: Proof.context -> thm -> int list`；
    规则上记 concept 前提的那一格：`Rule_Cases.concept_get: Proof.context -> thm -> {cases, positions, consumes, own_consumes}`。
  - `cases`、`induct` 挑候选规则的两个函数：
    `Induct.cases_candidates: Proof.context -> thm list -> term option list list -> {rule_fact: thm option, facts: thm list, candidates: thm list}`；
    `Induct.induct_candidates: Proof.context -> Proof.context -> thm list -> term option list list -> thm list list`；两个方法改为调用它们，行为不变。
  - 最后这四个连同 B 区文件第 10 节的实现都在 concept 的 Isabelle 树里（083d286，concept A1 2026-12-17；B 区文件 38.1）。
  - The chained facts as `cases` and `induct` read them, with `_` put in at each concept premise that a fact passes over:
    feature `Rule_Cases.concept_consume_facts: Proof.context -> thm -> thm list -> thm list` (`Concept_Export.concept_consume_facts`, concept tree 91137c7).
    On a rule without concept premises it gives the facts unchanged.
- 交给 Minilang 的一个 ML record，五个字段（`contrib/concept` cd4e734 登记）。登记的与 Minilang 请求的，字段名与类型要完全相同，否则报错：

  ```
  {extract_concepts: Proof.context -> attribute option,
   import_facts: (binding option * Position.T * thm) list -> Proof.context ->
     (string * thm list) list * Proof.context,
   is_concept_fact: theory -> term -> bool,
   xOF:
     {prove_premise: Proof.context -> thm -> term -> thm option,
      too_many: Proof.context -> {rule: thm, premises: int, facts: int} -> string,
      unfilled: Proof.context ->
        {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
         pos: Position.T, current: thm, at: int} -> string} ->
     Proof.context -> (thm * Position.T) option list -> thm -> thm,
   concept_fact_tac: Proof.context -> int -> tactic}
  ```

  - `extract_concepts`：`auto_concept_extraction` 关着时给 attribute `extract_concepts` 的值，标着"不是用户写的"，开着时给 `NONE`（那时 fact 已自动交给包）。
    这样交的算自动交的：用户写的 `[extract_concepts]` 什么都没做时印的 warning（B 区文件 3.5）与局部上下文的那条都不印，碰到循环、碰到上限的 warning 照印。
    给值而不给 `Token.src`：名字分不出这次 note 是用户写的还是 Minilang 加的；不新增名字或语法。
    【Fable agent（会话 concept Minilang）2026-12-22 定；作者 2026-12-22 15:46:40 UTC 在会话 concept B2「让 the Fable agent 决策」。】
  - `import_facts`：`Concept_Import.import_facts`，在上下文里已有、并已经过 `extract_concepts` 的 concept fact 上做 `use_concept` 的导入，它不再对这些 fact 做 `extract_concepts`；
    交回这次绑定的名字与定理（E 区，`contrib/concept` 93e7ae4）。
  - `is_concept_fact`：整条命题是不是 concept fact，用 `Concept_Package.dest_fact` 判。
  - `xOF`：`Rule_Attributes.xOF` 本身，它直接用上面 xOF 的四个函数填 concept 前提；它的 `params` 三项 `prove_premise`、`too_many`、`unfilled` 由 Minilang 给（`contrib/concept` 1ef56be）。
  - `concept_fact_tac`：`Concept_Fact.concept_fact_tac` 的四个参数 `instantiate`、`conditions`、`max_distance`、`warn_goal_limit`
    依次取 `false`、`false`、`NONE`、`false`：不实例化、不留条件，证不完就留下原目标。AoA 的空的 `Have` 与 Minilang 的 `CASE_SPLIT`、`INDUCT` 用它试证。
- 这个 record 由 feature `dynamic_dispatcher` 交出，Minilang 不依赖 session `Concept`：
  - `Concept.thy` 在全部 ML 文件加载之后、最后的一个 ML 块里用 `provide_feature` 登记一次，登记的名字是 `Concept.minilang`。
    这一块由 concept B2 管，各项由各函数所在的区保证；某一项的类型要改时换一个新名字登记，并先通知 Minilang。（concept B2 2026-12-20 定。）
  - Minilang 用 `optional_feature` 声明要的名字与类型，在使用处按当前的 theory 查。查不到时不交 fact、不试证、不导入，xOF 用 Minilang 自己的；
    认出 concept 前提的位置与挑候选规则的那几个函数（本节第一条）不在这个 record 里，不受影响。类型不合在 theory 相遇时报错。
  - `Forward_Use_Rules_Test` 照上面那个 record 的类型逐字请求它，查得到。

### 5.6 与 locale 的关系

- concept 不注册成 locale：
  - 以 concept 为目标的 `interpretation`、`sublocale` 得到 stock 的 `Undefined locale`；有同名的可见的 locale（Main 的 `monoid`、`group`）时，它们作用在那个 locale 上。
  - `print_locales` 看不到 concept。
- concept 不能以 locale 作 parent；locale 也不能以 concept 作 parent、不能导入 concept。
- stock 里问"当前的 target 是 theory 还是 locale"的几处代码把 concept 的块当作两者都不是（与嵌套的 `context` 相同）；其中 `time_fun` 在块里不能用。
- 不提供把已有的 locale 转换成 concept 的命令。已有的 locale 照 locale 用（A 区文件 7.13、10.6）；用 locale 写的库要成为 concept，照 concept 重写。【未签】
  concept 做完之后若要这个命令，它是建在 `concept`、块与 `concept_instance` 之上的单独的一层，另立计划；本设计里没有为它留的东西。
- 隐藏已有的 locale 在 A 区文件第 10 节。

## 6. 用户可见的文案的通用规则

用户可见的文案逐字以批过的为准；拟稿与改稿照下面的规则。

### 6.1 格式

- `⌂` 表示附位置：PIDE 里是红线，批构建里印成行号；不手写行号。`⌂` 标在名字或项的后引号之后，如 `"carrier"⌂`。
- concept 印出的文字（报错、warning、trace 的行、命令结束时的提示信息）每一行行末都不带句号；同一行里两句之间的句号保留
  （如 `… not defined yet. Please move "add" before "ord"`）。成段的说明文字（选项的说明、文档）不在此列；TAT 给 agent 的文字是 TAT 的，不照这一条。
- 单复数照个数算出来，is/are 同样；不写 `(s)`。例：次数是 1 时印 `1 time`。
- 双引号：把句子当一句英文读，名字会被读成普通的单词、或读的人分不清名字或项从哪里到哪里的地方，加双引号；没有这种歧义的地方可加可不加。
  - 值与项一律加（项里可能有空格）；参数名加；句子里的类型加（`the type "?'a" of its operands`）。
  - 已经在引号里的不再加；名字本身不像英文单词的（带点的 `int.group`）不用加；`the monoid part` 里的 concept 名可加可不加。
  - 候选的列表里单独成行的项与类型、mixfix 的标注不加。
- 已批的例句里引号中的名字、项、类型是例子，用的时候填实际的。
- 例句里印出的类型用各 concept 自己的类型构造子的名字（`int group`、`'a order`）；refinement 的名字印出来是展开之后的类型（`'a comm_group` 印成 `'a group`）。

### 6.2 措辞

- 叫用户去做什么的那一句以 "Please" 开头，后面的动词小写，如 `Please annotate "G" with its type`。
  - Not for raising a limit: a limit is there to stop what does not end, not to be raised. What happened comes first, and
    the last line, on its own, is `If you are sure that a larger search is needed, increase the limit by "declare
    [[concept_fact_goal_limit = 20000]]"`; never `(please increase it by …)` (the owner, 2026-12-31 07:05 to 07:07 UTC).
- 对用户，parent 只指第一个不带名字的那一项；header 里带名字的项一律叫 component（复数 components），报错、warning 与打印里都这样说。
- 给 component 写值，说 assign，不说 give（`… but the assigned value …`）。
- 内部的词不进用户可见的文字：view、projection、mapping、field、index、subscript、implicit structure。对用户说 parent、component、structure；带下标的写法说 write the structure。
- concept 的命令自己的语法出错报 `Bad syntax`，并给出正确写法的例子；Isabelle 自己的子语法（mixfix 的标注、sort、attribute 的参数、`(is …)`、`for` 之后的变量表（其中的 `and`、`::` 与 mixfix 在内））内部出的错保留 Isabelle 的报错。
- 不猜用户想用哪个结构或哪个项，只说事实与写法。
- 一段文案里不重复给信息；但可读性先于紧凑，不为短而压得让人看不懂。
- 文案末尾不加"最后用到的规则"一类的句子。
- 拒绝 `[concept_intro]`、`[concept_extraction]` 的规则的文案不印整条规则，写 `your rule`（B 区文件）。

## 7. 与 TAT、AoA 的接口

TAT 是 agent 按 node 写 theory 的工具（`contrib/Theory-Agent-over-Trees`；它的 theory 叫 forest theory，标准库是 `TAT_Std`）；
AoA 是证明 agent，Minilang 是 AoA 的证明语言（`contrib/Isa-Mini`）。TAT 那边要做的、与 concept 有关的事记在 `CONCEPT_TAT_NOTES.md`。

### 7.1 TAT 的 node 与使用说明

- TAT 的 `concept_instance` 的 node 有一格专门写 `(in C)`。
- TAT 的 `concept_instance` 的 node 可以直接带子 node：TAT 把命令与证明拼好，再接这个实例的 instance context（`context 实例名 begin … end`），
  子 node 放在这个块里。
- `concept_instance` 结束时的输出（定义了什么常量、证出了哪条 concept fact；文案在 C 区文件）交给 TAT；TAT 怎样把它化简，做 TAT 时定。
- 使用说明里要有例子说明：只写 `where group = "sub H"` 或 `= "sub H"` 只设置 component，新实例不带 `sub H` 的条件；
  要带条件另写 `if subgroup: "sub H"`，如 `concept_instance (in group) normal: group = "sub N" if subgroup: "sub N" and conj: "…" for N`（C 区文件 3.4、第 15 节）。
- 使用说明里要有例子说明"本结构还满足另一个 concept"用 `assumes cm: "comm_monoid \<S>"` 写：
  它是一条 parent 边，只多一条规则，不生成常量、没有新的 view，声明时不做副本；
  `comm_monoid` 由此进 `cring` 的 lookup chain，它的短名在 `cring` 的块里可用，它的规则随 `cring` 的每次导入一起导入。
  对照的写法 `cm: "'a comm_monoid" where monoid = \<S>` 生成常量 `cring.cm`；这个 view 是 import site，声明时就在它上面导入（`comm_monoid` 的 lemma 因此多一份副本）。
- 给 TAT 的指示：一个 family 的实例尽量定义在 family 所在的 theory 里；concept 晚于 family 定义时，定义在 concept 所在的 theory 里；family 的成员从浅到深声明。
- SKILL 文件里给出用同态表达基于函数的概念的两个例子，照类型层文件里同态那条 major chain 的搭法写。
- agent 的说明里写清命名规则（A 区文件的 R1 至 R5；建议加 `_struct` 后缀）、`where` 的左边用 major chain 上 concept 的名字、
  `concept (no_type_reuse)` 与它的后果（major parent 的一个结构要经一个实例才成为它的结构）。
- agent 的说明里写清已有的库照常能用的两种写法：`lemma (in Group.group) "x ⊗ 𝟭 = x"`，与把结构写出来的 `x ⊗⇘G⇙ 𝟭⇘G⇙ = x`；
  新声明带 `\<index>` 的记号没有替代的写法，改用 concept。
- TAT 不收写在 agent 的项里的 `⟦structure⟧`，让 agent 写成一条说"哪个结构、按哪个 concept"的前提：结构形式的前提
  `{"structure": "G", "concept": "'a group"}` 假设 `group G` 并作标记（`CONCEPT_TAT_NOTES.md`）。7.2 的 notice 给的改法就是把那条前提写成这个形式。

### 7.2 回显与提示

- Lemma 的 node 读入后回显给 agent，回显里打开 `show_concepts`，把隐藏的都印出来：带结构的运算印成带下标的写法；
  每个变量的类型列一遍，类型变量带 sort（如 `n :: 'a::{one,plus,ord}`）。回显里可能出现 `m +⇩∅ n`。
- TAT 与 AoA 各有一个工具，打印一个 node 上的符号列表（内容由 D 区的 ML 函数给出）；AoA 在每个 agent 开始时印一次。
- 每个 Theorem 等 node：项里有 concept predicate `C K`，而某一处 `C` 提供的符号或名字被读成了 Isabelle 在那里自己的读法
  （符号读成系统的运算；名字读成那里的同名常量，如 import 了 HOL-Algebra 时的 `carrier`，或读成自由变量）时，给一条 notice，每个 node 只显示一次，项变了再显示；
  按出现处判断，并且只在那一处按 concept 读在类型上也说得通时提示（符号与名字用 D 区的同一个判断函数）。
  语句因为这样的读法被 Isabelle 的类型错误拒绝时，同一句提示随报错给出。
  库的常量本来就是想要的、而按 concept 读也说得通时，也给这条 notice；每次求值多跑一次判断（名字也算），没有量。【未签】
- 在声明 concept 的 theory 之后的 theory 里，块里证的 lemma 盖住这个 concept 声明时造出的 fact（header 里用户写的假设在内）时，
  strict mode 下报错（3.4；A 区文件）。
- 目标是两个结构相等（两边的类型属于 sort `concept`）时，给 hint：可以引用拥有这个类型的 concept 的 `C.equality`，连同它的陈述。
- 以上提示与 hint 的文案都是 agent 看得见的，由 TAT 那边拟、作者批。

### 7.3 concept fact 在 TAT 与 AoA 里怎样交给包

- `auto_concept_extraction` 默认关。TAT 的 base 在移植之后保留它打开（B 区文件 11.3，作者 2026-12-27 14:04:17「赞同 TAT base 里保留 auto_concept_extraction 打开」）；
  TAT 的 base theory 现在还没有设它。
- Minilang 在每条得到新 fact 的命令之后，把给后续证明用的全部新 fact 合成一批，用 `Concept.minilang` 的 `extract_concepts` 做一次不带名字的 note 交给包，不只交 concept fact。
  证明开头交陈述的假设和外层证明已有的局部 fact（`CONCEPT_A_MINILANG_PLAN.md` 第 2 节；Isa-Mini 05c0050）。
- 不经这些调用、自己也不调 `extract_concepts` 的证明，陈述里的 concept fact 不拆。
- `Define` 的 termination 与完备性的两个 method 不经 Minilang，也不另交 fact：等式的条件是它们的子目标的前提，由 simp 的 mksimps handler 拆；
  证不出时目标交给 AoA（B 区文件第 22 节）。
- assumption destruction 探测到循环、或撞上 `concept_extraction_limit` 时的 warning 在 B 区文件。
  这两条 warning 不交给 agent：TAT 不把 Isabelle 的 warning 通道上的任何东西交给 agent（TAT 的 `COMPILATION.md`），AoA 在证明里同样看不到。
  人在 PIDE 与构建日志里照常看到，要细查时开 `concept_extraction_trace`。
  所以 agent 的规则做出循环、或一条 fact 撞上上限时，agent 得不到一句话：后面几轮的 concept fact 不出声地少了，要它自己写出那条 fact。【未签】
  strict mode 下这两条仍是 warning，不变成报错（3.4）。

### 7.4 登记规则、strict mode、导入

- TAT 不自动登记规则。agent 用 TAT 的 `reasoning_rule`（带 `safe`）标一条引理；TAT 用包的检查认出它是哪一种，
  写成 `concept_intro`（`safe` 时带 `!`）、`concept_extraction`，或 extended cong 的那几个 attribute；
  没有标、而形状上可以作这种规则的引理，TAT 给 agent 一条提示（`CONCEPT_TAT_NOTES.md`）。
- TAT（连同在 TAT 里跑的 AoA）在 strict mode 下工作；怎样打开归 TAT：由 TAT 自己的 `begin_theory` 钩子给每个 forest theory 打开，写出的文件里不加一行。
  【待定：AoA 不经 TAT 单独跑（建在 `Minilang_AoA` 上的 REPL 会话）时怎样打开 strict mode】
- `TAT_Std` import `Concept`；这给不用 concept 的 forest 带来的开销没有量。【未签】
- Minilang 的 `INTERPRET` 与 AoA 的 `Interpret_Locale` 保留，不改名
  （作者 2026-12-17 07:47:34 UTC：「我建议别改名。要改名的话可能是 AoA 那边的工作」；2026-12-20 08:58:10 UTC：「赞同保留现有的 Interpret_Locale」）。
  两者只管 locale，`INTERPRET` 不加 concept 的扩展
  （作者 2026-12-20 08:59:53 UTC 对这一问与下面的两个配置选项一起答：「赞同，照这样写进计划走评审」；取代他 2026-12-17 要 `INTERPRET` 支持 `use_concept` 的话）。
- AoA 的 agent 用 `Have` 得到并导入 concept fact
  （作者 2026-12-20 08:58:10 UTC：「赞同保留现有 Have 的 schema 不动，自动试证、自动提取、自动导入，不新增 Use_Concept operation」；`CONCEPT_A_MINILANG_PLAN.md` 第 3 节）：
  - 命题照写，如 `group (G.sub H)`。目标整条是 concept fact、没有 schematic 项变量、又没有给证明时，试证一次（5.5），证不完就留下原目标。
  - 记下的结果只有一条定理、整条命题是 concept fact、没有前提与 schematic 项变量时，以 `Have` 的名字导入，效果同 `use_concept K: "…"`。
  - 名字：不查冲突，照 Isar 遮蔽，与 `use_concept` 一样（E 区文件第 9 节）：副本按名逐个盖住它重新绑定的名字，没被重新绑定的旧名字照旧可用；
    `Have K` 与 `Interpret_Locale K` 先后都接受，每个名字由后来的那个占。遮蔽只落在这一个证明里
    （`CONCEPT_A_MINILANG_PLAN.md` 3.4；2026-12-23 取代 Fable agent 2026-12-20 定的"名字冲突时整条 `Have` 失败"）。
- AoA 的两个配置选项（作者 2026-12-20 08:59:53 UTC：「赞同，照这样写进计划走评审」）：
  - `AoA_enable_locale` 默认开；关掉时 agent 看到的操作里没有 `Interpret_Locale`。
  - `AoA_auto_use_concept`：当前 theory 取得到 5.5 的 record 时默认开，可以关掉；取不到时设成开也不起作用。
    只管 `Have` 的试证与导入，不管交 fact（7.3）、xOF、`CASE_SPLIT`、`INDUCT` 与 simp。
- `concept_instance` 的一条 `if` 条件是闭命题（不含实例的参数：`for` 的变量、nested 实例的 `\<S>`；也不含类型变量）时，TAT 给一条 notice，不拒绝：
  文案：一条时 ``No parameter occurs in the condition `p`.``，几条时 ``No parameter occurs in the conditions `p` and `q`.``。
  notice 只显示一次，直到 agent 丢失 context；带类型变量、不提参数的条件不给（如 `if f: "finite (UNIV :: 'a set)"`）。
  （作者 2026-12-22 14:47:17 UTC 在会话 TAT ConceptInstance：「可以提醒，用 notice 机制，只显示一次（直到丢失 context）…」；
  文案作者 2026-12-23 04:41:12 UTC 在同一会话批两句：「这两句可以」。）

### 7.5 在 TAT 里禁用已有的 locale

- 用隐藏已有的 locale 的那套接口（A 区文件第 10 节）。

## 8. 与语义检索的接口

- 目标：AoA 的语义检索能找到 concept 的规则，重用同样的语义解释，而不必把上下文里的 fact 全部实例化。
- 已有的副本进搜索：起了名字的，与 concept E 的缓存里的；每份副本带来它的规则，结果是那条规则，
  以 global form 显示、用长名引用，带它自己存着的解释。不为搜索做副本。
  只为显示出来的结果做副本，且只在两种情况下：没有一份合模式类型的已有副本带来这条规则；
  或者模式指向证明里在用的一个结构，而那个结构上没有带来它的副本。
  【作者 2026-12-19 15:55「赞同只是把已经存在的副本纳入搜索」；`contrib/Semantic_Embedding/ai-artifacts/PATTERN_PLACEHOLDER_PLAN.md` 第 1 节第 10 条、7.1–7.3】
- 模式里的 structure term 一个也不换成变量：要结构的那个参数位置上的 structure term，具体的也算，都与定理里的作 unification；
  含模式里绑定的变量的 structure term 照留，它里面的结构作 unification；整条模式本身是 structure term 时照原样匹配，它自己的参数除外。
  没有钩子：concept 的支持在读完之后把结构区分出来。
  例：`group` 的块里写模式 `inv (inv ?x)`，读出 `group.inv \<S> (group.inv \<S> ?x)`，其中的 `\<S>` 与 `group.inv_inv` 的结构作 unification。
  【作者 2026-12-19 15:08「就是 unification 语义而非 pattern matching」；作者 2026-12-22 签收该方案第 3 节（它的第 1 节第 13 条）；方案 3.3、5.7】
- 模式里的常量也读作以它为值的 field，或其值是 λ 项、去掉 λ 之后以它为头的 field：
  在 `any_scope` 为 true 时的实例上，以及两种取值下位置所在结构的 component 上（方案第 1 节第 6、8 条，4.4）。
- 找到之后由 agent 用 xOF（或 `OF`）拿那个结构的 concept fact 填掉规则开头的 concept 前提；短名照旧指 global form，不自动 `of_concept`。
- 导入做出的不起名的副本带着它的规则显示在结果里。
- 被隐藏的名字不出现在结果里；语义检索还不给出命题里提到被隐藏的常量的定理，也不给出 locale 本身；
  此后的解释不解释被隐藏的实体（A 区文件第 10 节；可见性由 feature `search_visibility` 管）。
- 在具体的实例上写的模式找不到的，只剩那里没有副本的规则；其中 `any_scope` 为 true 时，只剩方案 3.2 "What `any_scope` true does not reach"
  的第一张清单里的。随第 3 节一起签收（作者 2026-12-22）。例：`rewrites "dbl zr x = x * 2"` 现在找得到。

## concept 机制全部完成之后要做的

1. 重写、重新组织各区的计划与设计文件；在那之前不挪动任何一节（3.6 例外：作者 2026-12-27 令先挪到本文件，原话在那里）。
   【作者在 concept B1 会话（B1 转述）2026-12-27「建议先别动了，等最后一切收工时再重写重新组织所有各个分区的计划。但这工作要记着别忘了」】
2. 整理最终版的计划：删掉其中的日志，整理，译成英文，上传到 concept 的仓库；在那之前不翻译，已有的中文不动。
   【作者 2026-12-26 13:21:09 UTC「现在先不翻译计划了，但记一下，最后 concept 机制完全完成后，必须整理最终版计划，删除其中的日志，进行整理并翻译成英文，然后上传到 concept 的仓库」】
3. 上传的位置是 concept 仓库的 `docs/`（没有就新建），一份太大时分成几份；整理后由 Opus agent 校对。
   B 区的设计现在已先由 concept B5 起草成几份英文的新文件（`ai-artifacts` 下），原文件不动，不删不提交。
   【作者 2026-12-29 在 B5 会话（B5 转述）「一份会太大的话可以多份，最后放到 concept 仓库的 docs 目录下（无此目录的话要新建）」「整理后要 run Opus agents to proof read」】

## 待定

3. AoA 不经 TAT 单独跑时怎样打开 strict mode（7.4）。
4. （已定，不再开着：AoA 的 `Interpret_Locale` 只管 locale，concept 走 `Have`；schema、配置选项与默认值在 7.4。作者 2026-12-20。）

## 已知、暂未签收的代价

2. `TAT_Std` import `Concept` 给不用 concept 的 forest 带来的开销：没有量（7.4）。
3. 没有把已有的 locale 转换成 concept 的命令（5.6）：用 locale 写的库（HOL-Algebra、AFP 的代数库）要成为 concept 得重写；
   不重写时它们的 lemma 只照 locale 的样子用，不在任何 concept 的 lookup chain 上，也不随导入得到副本；
   在隐藏了 locale 的 theory 里它们只能写全名，检索不给出（A 区文件 10.2、10.3、10.7）。
4. `rewrite` 方法的补丁上游收下之前，concept 的 Isabelle 树带着自己的 `rewrite.ML`，每次移植多合并一个文件（5.2）。
5. TAT 的 notice 也给名字：库的常量本来就是想要的、按 concept 读也说得通时也给；每次求值多跑一次判断，没有量（7.2）。
6. assumption destruction 的循环与上限的 warning 不交给 agent，strict mode 下它们也仍是 warning：后面几轮的 concept fact 不出声地少了，
   agent 要自己写出那条 fact（7.3）。
7. 闭条件的 notice：合理的闭条件每次求值都给；带类型变量、不提参数的条件不给（7.4）。
8. 各区的在各区文件的这一节。
