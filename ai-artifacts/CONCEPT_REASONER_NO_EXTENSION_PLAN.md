# concept：不扩展 record 的设计下的 `concept_reasoner`（B 区）

**本文件的地位**：concept B2 维护；代码归 concept B1。**草稿：没有经过方案评审，没有实现。**
concept 0（对着设计）与 concept B1（对着代码）2026-12-02 各核过一遍，它们的更正都已写入。
起因是作者 2026-12-02 10:43:04 UTC 直接对 concept B1 的一问：「你的方案不需要先修正然后走评审吗？」。
B 区的计划是为带 record extension 的设计写的；取消它的设计（`CONCEPT_NO_EXTENSION_PLAN.md`，下称**设计**，concept 0 维护）2026-12-02 经方案评审通过，
它的第 7 节要各计划由维护会话照改，之后才是代码。本文件就是 B 区的那一次改写；它经方案评审之后，concept B1 才移植 `concept_reasoner.ML`。
本文件只写现行的设计、没有定的问题与作者的决定；一个决定改了，就改这里的那一句。

- **它写什么**：`concept` 不再扩展 record 之后，`concept_reasoner.ML`（表、条目的形式、键、匹配、登记、补强、assumption destruction 的两个阶段）与今天不同的地方。
- **它接着哪几份文件**（都是为带 record extension 的设计写的；本文件没有提到的地方以它们为准，它们各节的去向列在第 14 节）：
  - `CONCEPT_DEFINING_CONTEXT_PLAN.md`（下称 **DC 计划**）：assumption destruction 的两个阶段、激活列表、补强。它的 2.3"视图的 fact 留在激活列表里，带标记"一条本来就是照设计写的，仍是现行的。
  - `CONCEPT_FACT_ENTRY_PLAN.md`（下称**入口计划**）：fact 怎样交给包、theory 层怎样写、向前用的规则。
  - `CONCEPT_DESTRUCTION_ENDING_PLAN.md`（下称**结束计划**）：上限与循环探测。`CONCEPT_FACT_CONDITION_PLAN.md`（下称**条件计划**）：消条件的 solver。
  - `CONCEPT_B_FACT_PLAN.md`（下称 **B 区计划**）：`concept_fact` 的各个入口与文案。
- **它不写什么**，只指过去：搜索（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md`，下称**搜索计划**，concept A1）；
  类型层（`CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md`，下称**类型层计划**，concept A1）；实例（C 区）；导入（E 区）。
- **标记**：**【已定】**作者定的，附原话与时刻（抄自设计第 1 节与 2.3，concept 0 在各会话的转录里核过；本会话的原话在本会话的转录里）；
  **【委托下定】**小组或别的会话在作者的委托之下定的；**【提案】**设计没有写到、或两处说法不同，本文件提出、要评审的；**【实现】**实现层面，concept B1 定。
- **依据**：设计第 0、1 节与 2.3、2.8、2.11、5.13；concept B1 从代码写的底稿 `ai-artifacts/concept_B_plan_rewrite_input_2026-12-02.md`（不提交；
  它逐个函数列了 `contrib/concept` `834a9db` 今天怎样做、设计要什么、哪里没有写清）。下面的代码行号都指 `834a9db` 的 `concept_reasoner.ML`，出自那份底稿，本会话没有逐行核。

## 0. 用词

这些词照设计第 0 节与搜索计划第 0 节：结构项、视图、major 链的视图、带 qualifier 的视图、refinement、节点、隐藏字段、来源、parent 边、形式、
目标写出来的样子、照字面、预设、闸、selector Simpset。下面几条是本文件里要分清的：

- **条目**：intro table 里的一条。**项**：一个 concept 的激活列表里的一条（DC 计划把两样都叫条目；本文件分开叫）。
- **照项本身读**：读一个结构项时不去掉它头上的视图。**在 major 链视图下面读**：先去掉头上那一串 major 链的视图再读
  （类型层的 `below_major_views`，类型层计划第 5 节）。带 qualifier 的视图不去掉。
- **沿 parent 边**：问"一条 concept fact 给不给得出另一条"时的读法，由 `Concept_Package.given_along_parent_edges` 判（搜索计划第 9 节；concept A1 写）。
- **带标记的项**：声明 concept 时登记在视图上的某条规则以它为结论、而且规则的前提有东西给出的项（第 7 节）。标记是那条规则跨过的视图的层数。
- **base 事实**：一条条目 `C t` 带出的 `concept u`，`u` 是 `t` 在 major 链视图下面的项。
- **补强**：条目 `C (V u)` 的 `u` 是实例项时，用实例所声明的 concept `D` 补出 `D u`（DC 计划 2.5）。

## 1. 本质

今天，同一个结构在它的每个祖先类型上各有一种写法，写法之间靠截断转换；`concept_reasoner.ML` 到处在截断下面读结构项，匹配不上时再靠截断转换一次。
取消 record extension 之后，一个结构的 parent 部分只由**视图常量**到达，视图就写在项里（`monoid (group.monoid G)`）。由此有三件事：

1. **项里的视图不去掉**，它自己就是键。只有两处例外，都读"条件记在哪个结构的隐藏字段里"：谓词 `concept` 的形式，与要找实例的几处（第 2 节）。
2. **匹配只照字面**，没有任何等式参与【已定：作者 2026-11-30 03:35:39 UTC「确认三问都不做」，设计 1.9】。
3. 原来靠截断转换得到的东西，改由登记下来的规则与存下来的条目给出：视图的规则，跨 major parent 视图的 header 假设的规则（第 5 节）；
   base 事实与补强（第 6 节）；激活时把形式被 selector Simpset 挪动了的带标记的项存下（第 7 节）。

走一遍的例子。`concept 'a cring = "'a ring" + assumes cm: "comm_monoid 𝒮"`，`ring` 的 major parent 是 `monoid`；实例 `int.monoid`、接在它上面的 `int.ring`。
`cring` 是 refinement，family 里不带条件的 refinement 成员不定义自己的常量，所以整数上的那条 fact 是 `cring int.ring`。
- 声明 `cring`：header 的 `cm` 读进来是 `comm_monoid (ring.monoid 𝒮)`。登记规则 `cring ?S ⟹ comm_monoid (ring.monoid ?S)`，键是 `ring.monoid`。
  `cring` 的激活列表里留着项 `comm_monoid (ring.monoid ?S)`，带标记（它是刚登记的那条规则的结论，规则的前提就是 `cring ?S`）。
- 证明里 `assume "cring R"`：`R` 与那一项里都没有实例常量，闸合上，什么都不做。目标 `comm_monoid (ring.monoid R)` 照字面对上那条规则，接着证 `cring R`。
- 声明整数的 `cring` 成员时激活 `cring int.ring`：那一项实例化、化成形式是 `comm_monoid int.monoid`（selector Simpset 把实例的视图化成来源）；
  规则的结论代在 `int.ring` 上是 `comm_monoid (ring.monoid int.ring)`。两者不同，存下 `comm_monoid int.monoid`。
  之后经 simp 到的目标 `comm_monoid int.monoid` 照字面对上它；不存的话，这个目标的键是 `int.monoid`，碰不到 `ring.monoid` 键下的规则。

## 2. 读一个结构项的三种读法

【已定的设计：设计 2.3 第一条"读结构项的地方三种读法"】`Form` 给两样项，各有名字：照项本身的结构项，与它在 major 链视图下面的项。

| 读法 | 用它的地方 |
|---|---|
| 照项本身 | 键（第 4 节）；匹配（第 4 节）；`[concept_intro]` 拒绝的形状（第 9 节）；`leaf_of` 里"头是 schematic 变量的不进表"；`on_own_variable`（第 8 节） |
| 在 major 链视图下面 | 谓词 `concept` 的形式（第 3 节）；base 事实与补强要的实例（第 6 节）；assumption destruction 的 `parts`、第一阶段判断实例、`changed`／`apart`（第 8 节） |
| 沿 parent 边 | 补强换不换掉原来那条（第 6 节）；跨视图的 header 假设的规则在声明时的标记（第 5 节）；concept 距离与"前提的距离保持"（第 4 节，搜索计划 5.2、5.3）；给带前提的激活条目定安全或不安全的那个"声明时的判断"（旧搜索计划 2.3；还没有写出来，设计第 6 节第 12 项） |

- 经过 concept fact 的循环的判断里结构项的头（第 10 节）照项本身读，不属于第二种【concept 0 2026-12-02 更正了设计里互相矛盾的两句】。

- "一个结构项预设了什么"不属于第二种：它沿项头上每一层视图往下走，带 qualifier 的也在内（搜索计划 5.1；`Concept_Package.presupposed`）。
- 激活列表的项带不带标记也不沿 parent 边读（第 7 节）：它只认 `C ?S` 自己，与列表里说同一个结构项的另一项经 `concept_entailment` 给出的。
  理由【设计 2.3】：带标记的项在激活时可以不存，靠的是它的规则的前提在那个子项的形式上仍够得着；隔着视图的给出在视图化成来源之后不再成立，同一个结构项上的照旧成立。
- **实例从哪里读，只有一种说法**【提案，concept 0 2026-12-02 认可并改了设计 2.3 的那一句】：在条目已化成形式的结构项上用 `below_major_views` 读。
  设计 2.3 原来有两处说法（用类型层的函数去掉视图来读；从条目的 base 事实里读）。
  concept B1 的论证（没有跑过）：条目 `C (V u)` 已在形式里，它的子项也在形式里，所以两种读法得到同一个 `u`；前一种不用先算 base 事实。

## 3. 形式

- **一般的谓词**：β-η、有上限的 selector Simpset、β-η。之后**不再有"剥掉头上的截断"那一步**：视图留在项里，由视图的规则去走【已定的设计：设计 2.11】。
- **谓词 `concept`**：定形式时把结构项头上的 major 链视图去掉，做两次，次序是 β-η、去掉、selector Simpset、β-η、去掉【已定的设计：设计 2.3】。
  每一步用类型层给的定理 `concept (V t) ≡ concept t`（`concept_below_views`），不是在 `concept t` 上跑 selector Simpset；代码的形状与今天 `fixed_form`（159）里的 `strip` 相同。
  前面那一次不能省：否则 selector Simpset 先把 `ring.monoid int.ring` 化成 `int.monoid`，由 `ring int.ring` 就得不到 `concept int.ring`。
- **条目**照旧在进表时化成形式，带着自己的前提（`hold_premises`）；selector Simpset 里针对 `concept _` 的 simproc、`Concept_Type.making_form` 都留着【设计 2.8】。
- **目标**：先照它写出来的样子定键、匹配，"化成形式"是搜索里的一步【已定：作者 2026-12-01 12:50:20 UTC「采用目标也按它写出来的样子查表」，设计 1.20；做法在搜索计划第 4 节】。
  所以 `Form` 另要一个构造：照写出来的样子的形式（只做 β-η，不带等式）。concept A1 同意过；它归哪个函数、叫什么，【实现】concept B1 定。
  `entries_for`、`match_rule` 要能拿目标写出来的样子。
- 谓词 `concept` 的目标，它写出来的样子取在去掉头上的 major 链视图之前（搜索计划 4.9）。

## 4. 键、取条目、匹配、距离

- **键**：照结构项自己的头读，不去掉视图。一个视图上的所有目标共用视图常量这一个键（`monoid (group.monoid G)` 的键是 `group.monoid`）。
  键有三种：结构项的头的常量；头是上下文里的变量时那个变量自己的键；schematic 键。后两种照旧（搜索计划第 2 节第 1 项）。今天 `key_of`（294）在截断下面读，要改。
- **去掉的**【委托下定：concept 0 的小组，作者 2026-12-01 06:36:16 UTC 的委托，设计 5.15】：相连的键与"在 `super` 参数的键下再查一次"
  （`Links`、`linked_keys`、`super_param`，与 `entries_for`（472）里的那两处）。实例记着的来源留着，视图的等式要它。
- **family 的成员按自己的常量定键**，不再共用 family 的名字【委托下定：concept A1，作者 2026-12-02 05:16:46 UTC 在它的会话里「交给你自决」，搜索计划第 2 节】。
- **匹配**：只照字面。`match_rule`（552）里调 `Concept_Type.truncate_eq` 的那一支整个删去，`how` 这个结果（`Converted`、`extra`）随之没有了【已定：设计 1.9、2.11】。
- **concept 距离**：只数目标的项没有预设的那几层【已定：作者 2026-12-01 12:50:20 UTC「同意 把 2026-11-21 07:22 的数法推到视图上」，设计 1.19】。
  `concept_distance`（525）今天只认实例项；改成由 `Concept_Package.presupposed` 与 `given_along_parent_edges` 拼出来，算法在搜索计划 5.2。
  搜索计划第 9 节要它传"也读用户的行"的那个函数；用户的行在代码里还不存在，第一版传只读定义的行的，与 `match_rule` 一样，两处将来一起改【concept B1】。
  搜索里"前提的距离保持"（搜索计划 5.3）在 concept A1 的文件里，不在 `concept_reasoner.ML`。
- 同类型的两个名字（`sub.comm_monoid G H` 与 `sub.monoid G H`）是两个结构，搜索不接；要接由用户按名字取等式，或自己写一条 `[concept_intro]` 规则【设计 2.3、2.11 第 4 项】。

## 5. 登记：视图的规则，与跨 major parent 视图的 header 假设的规则

今天 `add_view_entries`（2583）只登记视图的规则与事实 `concept (C.q ?S)`，后者对每个视图都做。照设计 2.3：

- **规则取自包的各个 `View` 分量**，major parent 的在内（拥有类型的 concept 的 major parent 那条合取是 `View`；refinement 的仍是 `Major`，是 `concept_entailment` 的一行）。
- **事实 `concept (C.q ?S)` 取自类型层的 `views`，跳过没有 qualifier 的那一个**：major parent 的视图沿用整个结构的隐藏字段，没有不带条件的这条事实。
- **另登记跨 major parent 视图的 header 假设的规则**【已定：作者 2026-11-30 09:11:56 UTC「确认第 3 点，赞同进表」，设计 1.11】：
  header 的一条合取恰好是 `D u`、`D` 是 concept、`u` 是 `𝒮` 外面套着一个以上 major 链的视图时，它的蕴含 `C ?S ⟹ D (V ?S)` 作为一条规则进表，记在视图常量名下。
  `u` 就是 `𝒮` 时照今天，是 `concept_entailment` 的一行；说带 qualifier 的视图的假设（`comm_group (X.G 𝒮)`）照旧只进激活列表。
  它只对这种形状取消作者 2026-11-20 15:43 的"header 假设的蕴含不进 intro table"。
- **这条规则的标记是它实际有的那种保证，声明时定**【委托下定：concept 0 的小组，作者 2026-12-01 06:36:16 UTC 的委托；第三种是作者 2026-12-01 12:50:20 UTC
  「同意 concept 还要别的假设时，跨视图的 header 假设那条规则记不安全」，设计 1.18】，用 `given_along_parent_edges` 判：
  - `V` 最里面那个视图预设的 fact 推得出前提（本 concept 拥有类型）：与视图的规则一样，系统标安全，leap 0；
  - 它与规则的结论一起才推得出前提（`cring`、`comm_group`）：与 `[concept_intro!]` 的规则一样，leap `d'`；
  - 推不出（concept 还要别的假设）：不安全，leap `d' + 1`。
  第二种怎样判【concept B1 2026-12-02 从查算法的裁定 `ai-artifacts/concept_no_extension_2026-11-29/algorithm_check_ruling.md` 5.1 读出】：
  `given_along_parent_edges` 只从一条 fact 往前走，答不了"一起推得出前提"；那是关于 `C` 的定义的一问。
  记 `E ?S` 为 `V` 最里面那个视图预设的 fact。判法：`E ?S` 与 `D (V ?S)` 两条 fact 沿 parent 边给得出 `C` 的每一条 header 合取，一直到 `E`，每条合取问一次。
  用包的话说：`C` 与它在 `E` 之下的各个 major parent 的每个分量都是 `Major`、`View` 或 `Edge`，没有 `Plain`，而且各由这两条 fact 之一给出
  （"没有 `Plain`"是推论：两条 fact 沿 parent 边都给不出一条 `Plain` 合取）。
  带着一个由 `where` 给出的带 qualifier 的视图的 refinement，它的 `View` 合取也要由这两条 fact 之一给出；给不出时规则不安全，这是保守的一边
  【concept 0 2026-12-02 核对这句话时添的】。
- **一个函数说出"声明登记在视图上的规则"**（每个视图的规则，与每条跨 major parent 视图的 header 假设的规则，连同它跨的层数）；登记与打标记（第 7 节）都读它。
  钩子里先登记，再算列表；视图的条目经 `add_system_entries`（2564）进表，写 theory 部分的仍只有 `register_theory`（429）这一个函数（入口计划 2.2）。
  要有一个测试钉住：规则先进表之后，算列表的那次遍历自己的 fact 不被表里的规则挡成"不是新的"。
- **三种标记的判断读的是声明那一刻、只含定义的行的表**【提案，concept 0 2026-12-02 认可并写进了设计】：
  传给 `given_along_parent_edges` 的第一个参数是只读定义的行的那一个，用户的行不参与。
  理由【concept A1 2026-12-02】：读用户的行的标记会取决于声明这个 concept 时有哪些行，后来声明的行又改不了它。
  判断时包的数据（`ancestors` 与各分量）已经存好（`Declared` 钩子），这一点【实现】concept B1 对着类型层计划核。

## 6. base 事实与补强（`strengthened`，1227）

- **实例在 major 链视图下面读**：条目 `C (V u)`，`V` 是一串 major 链的视图。`u` 是实例项、实例所声明的 concept 是 `D` 时补出 `D u`。
- **换不换掉原来那条，沿 parent 边判**【已定的设计：设计 2.3】：`D u` 沿 parent 边推得出原来那条的结论 `C (V u)` 时，补出的条目换掉原来那条、沿用它的标记，原来那条不留
  （作者 2026-11-21 07:22 的规矩：补强出来的条目的标记；"原来那条若被它蕴含就不留"）。今天代码判的是 `concept_entailment` 有从 `D` 到 `C` 的行、而且形式里不留截断。
  例：`[concept_intro!]` 的 `P ?H ⟹ monoid (group.monoid (G.sub ?H))` 进表的只有 `P ?H ⟹ group (G.sub ?H)`，仍标 `!`。
- **条目说在 major 链的视图上、视图下面不是实例项时，把 base 事实也放进表**【已定：作者 2026-12-01 06:36:16 UTC「补上」，设计 1.17】：
  条目的结构项是 `V u`（`V` 非空，`u` 不是实例项）时，同时放进 `concept u`，带着条目的前提；带前提的照作者 2026-11-21 07:22 的规矩标不安全；原来那条留着。
  它越过他 2026-11-21 05:09 的「只对实例造的结构补，视图不补」。`u` 是实例项时补强已经给出 `D u`，不必再放。至多两条，与今天相同。
  `concept u` 的头是 schematic 变量时照旧不进表（如每个视图自己的规则，用户的 `Q ?G ⟹ comm_monoid (group.monoid ?G)`；设计 2.11 第 6 项）。
  `u` 的头是带 qualifier 的视图时也不放【concept 0 2026-12-02 添进设计 2.3】：`concept (C.q ?S)` 本来就不带前提地在表里，
  再放的要么是重复的，要么是一条带前提、永远用不上的不安全条目。
- **不带前提的 base 事实沿用条目自己的标记**【提案，concept 0 2026-12-02 认可并写进了设计】。旧搜索计划说不带前提的条目的标记不影响任何东西。
- 给 concept B1 的一处提醒【concept 0 2026-12-02 读代码】：今天 `strengthened` 在 `C = D` 或 `entailment C D` 时把 fact 原样交回。
  新的类型层上 `V` 非空时 `C` 与 `D` 属于不同的类型，那个判断只能在同一个结构项上读；`V` 非空时要看的是 `D u` 沿 parent 边给不给得出 `C (V u)`。
- **base 事实不是激活列表的项**【提案，concept B1 2026-12-02；concept 0 同日认可并写进了设计 2.3】。列表由那次遍历放进表的东西做成，base 事实也是放进去的：
  项 `monoid (group.monoid (Y.g ?S))`（`Y.g` 是普通字段）会带出 `concept (Y.g ?S)` 作为另一项，没有别的项盖住它；
  每次激活都要把它实例化、化成形式，而补强第一项时又会做出它。
  不把它算作项不少结果，concept 0 在三种情形上核过（论证的，没有跑）。记 `u = Y.g t`，在 `Y t` 上激活：
  那一项存在 `V u` 上时，补强再做出 `concept u`；那一项带标记而没有存时，它的规则的前提在同一个结构项上有东西给出，那个前提经到谓词 `concept` 的行给出 `concept u`；
  那一项的视图被挪到来源 `s` 上时，补强做出的是 `concept s`，而挪动它的等式要么带条件 `concept u`（那里证得出），要么因 `u` 的隐藏字段字面上是 `True` 而不带条件（`u` 自己的规则给出它）。
  留着的一个角落：用户的 `rewrites` 等式的左边本身是一个项的 major parent 视图（`group.monoid (f int.x) = foo`），它不带条件 `concept (f int.x)`；
  左边许不许有这样的视图在 E 区计划里没有定。
- 补充激活：今天代码里的注释说"条目与它的伙伴在同一个结构上"，有了视图就不是了（`D u` 在 `C (V u)` 旁边）。
  两张列表给出的东西是按命题比的，两边在化成形式之前给出同一条命题的地方照旧成立。base 事实不引起补充激活：谓词 `concept` 的列表是空的，它计 0。
- 【实现，为了时间；concept B1】`strengthened` 为一条 fact 最多跑五次（`count_fact`、`put_entries`、`status_of`、`entries_of`、`given_by_premise`）。
  `C (V u)` 已在形式里，所以 `concept u` 与伙伴 `D u` 都只用类型层的等式得出，不再跑一次 selector Simpset（论证的，与第 2 节那条提案同一个理由）。

## 7. 激活列表：标记、闸、存下形式被挪动了的项

【已定：concept B2 的小组在作者 2026-11-30 10:19:54 UTC 的委托之下定，作者 13:35:23 UTC「激活口子的裁决：代价批了」「激活口子的方案批准了」；设计 1.15、5.13】
现行的写法是 DC 计划 2.3"视图的 fact 留在激活列表里，带标记"一条，照取消 record extension 之后的设计写的；这里只列要动代码的各点，细节与例子以那里为准。
今天 `declare_activation`（2444）把视图的合取留在列表外，列表是一串定理、没有标记。

- **列表留下声明时那次遍历找到的每一项**，视图的 fact（major parent 的在内）与跨 major parent 视图的 header 假设也在内。
  照旧去掉的两种不变：说 `S` 自己、由 `C` 的祖先给出的；同一个结构项上被后代 concept 的 fact 盖住的。
  算列表的这一次遍历里，激活把它用到的每张列表的每一项都化成形式、放进表，不看标记；这是遍历的一个参数，只在 `declare_activation` 里设，同一个参数也把向前用的规则关掉。
- **打标记**：列表算完之后，只带前提 `C ?S` 的每一项照字面去对"声明登记在视图上的规则"（第 5 节的那一个函数）。
  有这样一条规则以它为结论，并且规则的前提 `E w` 由 `C ?S` 给出（`w` 就是 `?S`，`C` 是 `E` 或蕴含 `E`），或由列表里说 `w` 的另一项经 `concept_entailment` 给出：带标记。
  标记是这条规则跨过的视图的层数；几条规则都合格时取层数最少的。从这一项的结构项上剥掉这么多层视图，得到 `w`，叫**规则的前提说的子项**。
- **闸**：带标记的项，下面两条都成立时不实例化、不化成形式、不存。
  第一条：这一项与被激活的结构项 `t` 里都没有实例常量。
  第二条：`t` 里没有带节点的等式的带 qualifier 的视图（看整个 `t`，不只它的头）【委托下定：concept 0，作者 2026-12-02 03:10:56 UTC「你自决」，设计 5.17】。
- **存下**：带标记的项，其余情形：实例化，化成形式；取规则的前提说的子项 `w` 的形式 `w'`。**这一项的形式与"规则的结论在 `w'` 上实例化"不同时才存**（一次 `aconv`）。
  存下之后它是一条普通的激活结果。`changed`（激活结果的结构项的头有没有被化简改变）不是存不存的判据，它只管哪些激活结果下一轮接着拆。
- **不带标记的项**：照今天（实例化，带着这条 fact 的前提化成形式，补强，表里没有一模一样的就放，安排后续工作）。
- **各处都一样**：声明实例、登记规则、导入副本、证明里的 fact、simp 的本地假设、判断宿主前提。
- **补充激活（`supplement`，2026）里带标记的项同样过闸与比较**【提案，concept 0 2026-12-02 读了 `supplement` 之后认可并写进了设计】。
  `supplement` 今天用"两张列表给出同样的东西就不重复"来筛；先筛，筛过之后剩下的每一项，带标记的照上面的闸与存下，不带标记的照今天。
  被筛掉的一项，结果自己的列表给出同一条命题；它若带标记而没有存，它的规则仍够得着它（`D u` 经视图的规则给出前提）。
- **次序**：正在声明的 concept 的节点的等式要在 `declare_activation` 算列表之前进 selector Simpset，因为列表里存的是形式
  （"`assume "group_hom h"` 时不多做事"靠的就是它）。今天 `concept` 命令的次序给不给得出这一点没有核【设计第 6 节第 11 项】；concept A1 与 concept B1 核。
- **【实现】`activation_list` 的签名**：它给测试与 C 区读；项多了标记之后它给什么，concept B1 与 concept C 定。

**还没有定的**（都不挡第一版移植：第一版照上面已批的写）：
1. **不带标记的项怎样做**：等新的类型层上量到的时间【已定：作者 2026-12-02 08:06:16 UTC 直接对 concept B1：「等新类型层出来用时间定」，原话与它答的那一问在入口计划 3.5】。
   两个候选：每次激活都实例化、化成形式、存下（上面已批的写法）；或声明时登记成一条倒着用的规则（DC 计划 2.2）。第一版写前一个，后一个另做测量用的拷贝。
2. **闸在已批的两条之外要不要再加条件**：在迭代小组手里（`ai-artifacts/concept_less_extraction_iteration_2026-12-02/`，不提交）。
   concept 0 2026-12-02 指出两个角落（论证的）：header 的 `where` 映射的叶子在变量上也改写，只影响不带标记的项若也想过闸时；
   左边只有普通常量的 `rewrites` 等式（`rewrites "units G0 = int_u"`）能让已批的闸在带标记的项上漏掉一条。闸写成一个函数，现在只装已批的两条。
3. **带标记而被闸挡下的项计不计入上限**：现行是计【concept B1 的细则，报过作者，他没有异议；结束计划第 2 节】。迭代小组的候选是"1 加实例化了的项数"；归 concept B1 定，是一个参数。
4. **声明时的遍历里，被补强换掉的项留不留在列表里**：已批的字面是留（"留下那次遍历找到的每一项"），今天的代码是去掉。**第一版照字面：留**（不丢 fact）。
   候选【concept 0 的提案，迭代小组的最终报告采用】：只在类型层为那个实例项在视图够得着的节点上记了来源时才留，别的去掉
   （这样的项都含实例常量，闸从不合上，留着的每一项每次激活都要化成形式）。这一处写成一个函数；候选要走一遍代码再定。
5. **各上限的默认值**（300 与 100）：同第 1 项，等时间。

## 8. assumption destruction 的遍历里读结构项的几处（`traverse`，1673）

- `parts`（1865）、第一阶段判断一个结构项是不是实例项、`changed`／`apart`：在 major 链视图下面读【已定的设计：设计 2.3 第一条】。
- `on_own_variable`（1676）：**照项本身读**【已定的设计：设计 2.11 末条】。结论在 `monoid (group.monoid ?S)` 上的规则，那个节点照常激活；
  结构项的头就是规则自己的变量的节点只放不激活。今天读的是截断下面。
- "结构项的头是 schematic 变量的不进表"：照项本身读。读它的有三处，都调 `schematic_head`：`leaf_of`（1216）、`check_rule`（1308）、
  `destruction_entries` 筛导出的条目（2538）。
- 第一阶段、extraction rule、destruction lemma 的机制不变【已定：作者 2026-11-30 14:29:24 UTC「确认 extraction rule 机制照留，只换掉用 sub C G G' 举的例子」，设计 1.16】。

## 9. `[concept_intro]` 的拒绝（`check_rule`，1297）

- 结论写在视图上的规则可以登记：`… ⟹ monoid (group.monoid ?G)` 的结构项的头是常量 `group.monoid`【设计 2.3、5.11】。它给得出 `comm_monoid (group.monoid G)` 这样的目标，
  给不出 `concept G`（base 事实的头是变量，不进表；设计 2.11 第 6 项）。
- 结构项的头是 schematic 变量的（`… ⟹ comm_group ?G`）照旧拒绝。
- **另拒绝**：结构项在 major 链视图下面是"schematic 变量作用在参数上"的【已定的设计：设计 2.11 末条】。
- **文案没有拟**：新的这一处报错，与已批的报错里带 `group.truncate` 的那个例子（B 区计划 10.1），都要重拟，由作者逐字批。
  拟之前先读文案的规则（`CONCEPT_PLAN_INDEX.md` 第 10 节）。

## 10. 结束：循环探测里结构项的头

结束计划 5.7（经过 concept fact 的循环；设计，没有实现）随 extension 的取消要改两处【concept 0 2026-12-02，它同时更正了设计里互相矛盾的两句】：
- **条件 2**今天写的是"结构项的头是一个既不是实例常量、也不是截断常量的常量"。改成：头照项本身读，既不是实例常量，也不是 major 链的视图常量。
  这个条件为的是补强把那条 fact 原样给回；`C (V u)`（`V` 非空、`u` 不是实例项）上第 6 节会另添 base 事实，所以不能在视图下面读。今天的条件对截断做的是同一件事。
- **条件 1**（化成形式不会改动这一圈里任何一条 concept fact）与"只有上限才结束的"那张清单，要添上在变量上也改写的两种：节点的等式，与 header 的 `where` 映射的叶子。
  清单里"结构项里写着截断"一条没有了。
已经实现的 `forward_loop_detection.ML` 不读 concept fact，不用改。结束计划的其余部分（上限、计数、第八版的探测、文案）不随 extension 的取消而变。

## 11. 声明 `rewrites` 等式时的补全

【已定：作者 2026-12-01 14:40:02 UTC「赞同做"声明时补全"」「接受"证明里临时假设的规则不补"」】设计在入口计划 2.5，没有实现。取消 extension 不改它的做法。
它在"尽量少用 concept extraction"之下是否保留，在迭代小组手里；那个小组到现在的各版都保留它。

## 12. 推导的类型

目标不再带"形式"这个字段，多出一步"形式那个目标 ⟹ 写出来的样子的目标"（搜索计划第 4 节）。
【实现，concept B1 与 concept A1 说定】`Goal {goal, solutions}`，`Solution {rule, premises}`；`goal_thm`、`map_derivation`、测试的打印随之改。
`match_rule` 的结果 `matched` 成为 `{premises, rule, concept_distance}`。

## 13. 只换例子、只是跟着改的

- `bspec`、`mp` 的例子换掉 `sub C G G'`（设计 1.16）：用户为自己的关系声明的规则，如只管域的 `subfield K L`。"规则结论的头可以是规则自己的变量"照留。
- 所有写着 `C_scheme`、`C.truncate`、`more` 的例句。`concept_condition` 的模式改成 `'a::concept ⇒ bool`（类型层计划第 10 节）。
- B 区计划里拿统一规则 `C (P.truncate t) ⟷ C t` 说事的地方：它的位置由视图的规则接替（设计 2.8 第 6 项）。

## 14. 旧文件各节的去向

下面是本会话从设计第 7 节、`ai-artifacts/concept_no_extension_2026-11-29/inventory_plans.md` 与各文件开头的注里读到的；**没有逐句对着旧文件核过**，评审时要核。

| 旧文件的地方 | 去向 |
|---|---|
| DC 计划 2.1 里"拆的时候剥截断""`comm_group (group.truncate G)` 与 `comm_group G` 当作一条命题" | 没有了；读法照本文件第 2、8 节 |
| DC 计划 2.2（激活）与 2.3（激活列表） | 2.3"视图的 fact 留在激活列表里，带标记"一条现行；"列表沿 major parent 闭合"读作沿 major parent 的视图；本文件第 7 节 |
| DC 计划 2.3 的 15:43 第二句（header 假设的蕴含不进 intro table） | 跨 major parent 视图的那一种除外，本文件第 5 节 |
| DC 计划 2.5（补强的四种情形） | 本文件第 6 节：原来的由视图的规则推得回来，不是由 `concept_entailment`；另加"说在 major 链视图上的条目也放 base 事实" |
| DC 计划第 4 节（extraction rule）里的 `sub C G G'` | 只换例子，本文件第 13 节 |
| DC 计划 6.1 | 归 D 区的设计（设计 2.10）；本文件不写 |
| 入口计划 2.2 第一处收窄（"结构项剥掉截断之后"） | 照项本身读，本文件第 8 节 `on_own_variable` |
| 入口计划 3.1（"头是 schematic 变量的不进表"） | 照项本身读，本文件第 8、9 节 |
| 入口计划 3.2 起因的例子（截断的等式的条件） | 例子换成实例的视图的等式的条件；机制不变 |
| B 区计划 7.1 的 precheck 与"判据函数"（`C (P.truncate u') = C u'` 一串） | 没有了；匹配只照字面，本文件第 4 节 |
| B 区计划 7.3（视图的事实） | 本文件第 5、7 节 |
| B 区计划 10.1 里带 `group.truncate` 的文案 | 要重拟报批，本文件第 9 节 |
| 结束计划 5.7 条件 2 | 本文件第 10 节 |
| 条件计划里"截断的等式的 `concept t` 条件可以起一次搜索" | 读作实例的视图的等式与 `rewrites` 等式的条件（设计 2.8）；机制不变 |
| 旧搜索计划（`CONCEPT_FACT_SEARCH_PLAN.md`） | 冻结；由搜索计划接替（它的第 8 节） |

concept B1 2026-12-02 在四份文件里按"截断"、`truncat`、`_scheme` 检索、逐处读过之后添的（行号是那一天的）：

| 旧文件的地方 | 去向 |
|---|---|
| DC 计划第 0 节 81–84（补强的定义，"去掉谓词下面直接套着的截断"） | 本文件第 2、6 节 |
| DC 计划 2.1，172–176（在 `u` 上判头，例 `monoid.truncate (K.sub H)`） | 本文件第 8 节；例子成为 `monoid (group.monoid (K.sub H))` |
| DC 计划 2.1，222–223（集合的键：只差截断的形式算一条） | 键就是形式；`concept (V t)` 与 `concept t` 算一条 |
| DC 计划 2.1，338、342（碰到上限时"剥截断照做"） | 只有谓词 `concept` 去掉视图；其余照旧 |
| DC 计划 547、599–600（拿截断的等式作例子与测试） | 换成实例的视图的等式 |
| DC 计划 652、696、707（变量之下的"字段、视图或截断"） | 字段与视图；设计 2.11 第 5 项 |
| DC 计划 2.3，792–794（比较之前先去掉截断） | 比的是形式；`group (group.truncate S)` 不存在了 |
| DC 计划 2.4，1008（去掉截断之后是变量的不进表） | 照项本身读 |
| DC 计划 2.5，1066–1070（留下来的截断，`weird_group (group.truncate (G.osub H))`） | 本文件第 6 节，沿 parent 边；那个例子没有了 |
| DC 计划 2611（"截断等式带不带条件"） | 实例的视图的等式 |
| 入口计划 454（又一处"剥掉截断之后头是 schematic 变量的不进表"） | 同 3.1 |
| 结束计划 385（能改写结构项的东西的清单） | 截断从清单里去掉；添的见本文件第 10 节 |
| 条件计划 51–53（文件开头的注） | 随上表条件计划的那一行 |

DC 计划里另一些"截断"说的是"被上限截断"（328、772、1277–1303、1481、1883、1934–1971），不动；1629 与第 4A 节的其余各处已由结束计划取代。

## 15. 没有定的，等别处定的

1. 第 7 节"还没有定的"五项。
2. 提案：第 2、5、6、7 节的四处（实例从哪里读；三种标记的判断不读用户的行；不带前提的 base 事实的标记；补充激活里带标记的项）
   与第 6 节"base 事实不是激活列表的项"（concept B1 提的）：concept 0 与 concept B1 2026-12-02 都认可了，concept 0 已写进设计。
   留着的是第 6 节那一条末尾的角落（`rewrites` 等式的左边是一个项的 major parent 视图）。
3. 用户的行（恰好是 `C ?S ⟹ D ?S` 的引理记成"`C` 给出 `D`"，入口计划 3.5）怎样存、它够得着的列表在哪里用：在迭代小组手里。
   定下来之后，"在一个 fact 上用一张列表"这一个函数要能再接上行够得着的列表。
4. 关于关系的引理、副本、`[concept_extraction]` 的检查、simp 的前提只拆一次的缓存：在合并小组手里
   （`ai-artifacts/concept_relation_and_label_joint_2026-12-02/`，不提交）。它定下来之后另写。
5. 第 9 节的文案。
6. 没有核的：`rewrites` 命令还不存在，它的左边许不许只有普通常量读不出来（concept B1 2026-12-02）。

## 16. 代码的状态与次序

- **没有实现。** `contrib/concept` 的 HEAD `834a9db` 是带 record extension 的代码。
- concept B1 的移植草稿 `ai-artifacts/concept_B_prototype/port/`（不提交）只证明第 3、4、5（不含 header 假设的规则）、9、12 节的代码能装载，外加一个很小的冒烟测试；
  新的距离与补强写了、没有跑过测试；它没有经过评审，不作依据。concept B1 2026-12-02 停下了它，等本文件经过评审。
- 移植时查出的今天代码里的一处【concept B1 读代码，没有试过看不看得出】：`base_thm`（261）里 `thm RS … |> of_thm …`，`RS` 的优先级比 `|>` 低，
  化成形式的是规则 `C ?S ⟹ concept ?S`、不是结果；在新设计里 `parts` 拿它去匹配 destruction lemma 的前提时头上会留着视图。移植时改。
- 次序【设计第 7 节】：计划（本文件、搜索计划、类型层计划）先经评审；然后一次协同的改动：类型层（concept A1），`concept_reasoner.ML`（concept B1），搜索（concept A1），用 `C_scheme` 写的测试 theory。
  类型层由 concept A1 写【作者 2026-12-02 07:02:36 UTC 在它的会话里：「类型层由谁你来写」】。

## 17. 测试

concept B1 的表的测试与别的测试今天是用 `C_scheme` 写的，随代码一起改写。新设计要添的用例【concept B1 2026-12-02 列】：
- "先登记视图上的规则，再算列表"这个次序（第 5 节）：规则先进表之后，算列表的遍历自己的 fact 不被挡成"不是新的"。
- 跨 major parent 视图的 header 假设的规则的三种标记，各一个 concept：`ocg`（拥有类型，系统标安全）、`cring`（同 `[concept_intro!]`）、
  再加一条别的假设的（不安全）。
- 第 5 节第二种标记的判法；第 6 节"base 事实不是激活列表的项"（若采纳）。
- `on_own_variable` 在 `monoid (group.monoid ?S)` 上：那个节点照常激活（第 8 节）。
- 激活口子的裁决（`ai-artifacts/concept_view_facts_gap_report_2026-11-30.md`）第 6 节的 19 个测试。
- 正在声明的 concept 的节点的等式先于算列表进 selector Simpset（第 7 节"次序"）。
