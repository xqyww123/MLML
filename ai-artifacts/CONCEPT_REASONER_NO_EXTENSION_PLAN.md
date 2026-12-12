# concept：不扩展 record 的设计下的 `concept_reasoner`（B 区）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_B_REASONING.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

**本文件的地位**：concept B2 维护；代码归 concept B1。**实现已提交（`contrib/concept` `c4596d2`，2026-12-04）；经过了代码评审（第 16 节）。**
状态：concept 0 对着设计、concept B1 对着代码各核过一遍；经过方案评审（2026-12-02，裁定 `ai-artifacts/concept_reasoner_plan_review_2026-12-02/ruling.md`，不提交），
裁决是"改完所列各处即通过，改过的句子复核一遍即可"；所列各处已改，改过的句子由一个 agent 复核过，它指出的各处也已改。
B 区的计划是为带 record extension 的设计写的；取消它的设计（`CONCEPT_NO_EXTENSION_PLAN.md`，下称**设计**，concept 0 维护）2026-12-02 经方案评审通过，
它的第 7 节要各计划由维护会话照改，之后才是代码。本文件就是 B 区的那一次改写；它经方案评审之后，concept B1 才移植 `concept_reasoner.ML`。
本文件只写现行的设计、没有定的问题与作者的决定；一个决定改了，就改这里的那一句。

- **它写什么**：`concept` 不再扩展 record 之后，`concept_reasoner.ML`（表、条目的 selector-normalized form、键、匹配、登记、补强、assumption destruction 的两个阶段）与今天不同的地方。
- **它接着哪几份文件**（都是为带 record extension 的设计写的；本文件没有提到的地方以它们为准，它们各节的去向列在第 14 节）：
  - `CONCEPT_DEFINING_CONTEXT_PLAN.md`（下称 **DC 计划**）：assumption destruction 的两个阶段、激活列表、补强。它的 2.3"视图的 fact 留在激活列表里，带标记"一条本来就是照设计写的，仍是现行的。
  - `CONCEPT_FACT_ENTRY_PLAN.md`（下称**入口计划**）：fact 怎样交给包、theory 层怎样写、向前用的规则。
  - `CONCEPT_DESTRUCTION_ENDING_PLAN.md`（下称**结束计划**）：上限与循环探测。`CONCEPT_FACT_CONDITION_PLAN.md`（下称**条件计划**）：消条件的 solver。
  - `CONCEPT_B_FACT_PLAN.md`（下称 **B 区计划**）：`concept_fact` 的各个入口与文案。
- **它不写什么**，只指过去：搜索（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md`，下称**搜索计划**，concept A1）；
  类型层（`CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md`，下称**类型层计划**，concept A1）；实例（C 区）；导入（E 区）。
- **标记**：**【已定】**作者定的，附原话与时刻（抄自设计第 1 节与 2.3，concept 0 在各会话的转录里核过；本会话的原话在本会话的转录里）；
  **【委托下定】**小组或别的会话在作者的委托之下定的；**【设计 …】**设计里的那一处；**【实现】**实现层面，由写着的那个会话定（没有写的归 concept B1）。
- **依据**：设计第 0、1 节与 2.3、2.8、2.11、5.13；concept B1 从代码写的底稿 `ai-artifacts/concept_B_plan_rewrite_input_2026-12-02.md`（不提交；
  它逐个函数列了 `contrib/concept` `834a9db` 今天怎样做、设计要什么、哪里没有写清）。下面的代码行号都指 `834a9db` 的 `concept_reasoner.ML`，出自那份底稿，本会话没有逐行核。

## 0. 用词

这些词照设计第 0 节与搜索计划第 0 节：结构项、视图、major 链的视图、带 qualifier 的视图、refinement、节点、隐藏字段、来源、parent 边、selector-normalized form（简作 form；此前写作"形式"）、
目标写出来的样子、照字面、预设、闸、selector Simpset。下面几条是本文件里要分清的：

- **条目**：intro table 里的一条。**激活列表里的一条**：一个 concept 的激活列表的一个元素，上下文清楚时简作"这一条""带标记的条"；
  不叫"项"（"项"是 term，如结构项）。DC 计划把两样都叫条目，本文件分开叫。
- **照项本身读**：读一个结构项时不去掉它头上的视图。**在 major 链视图下面读**：先去掉头上那一串 major 链的视图再读
  （类型层的 `below_major_views`，类型层计划第 5 节）。带 qualifier 的视图不去掉。
- **沿 parent 边**：问"一条 concept fact 给不给得出另一条"时的读法，由 `Concept_Package.given_along_parent_edges` 判（搜索计划第 9 节；concept A1 写）。
- **带标记的条**：激活列表里的一条，声明 concept 时登记在视图上的某条规则以它为结论、而且规则的前提有东西给出（第 7 节）。标记是那条规则跨过的视图的层数。
- **base 事实**：一条条目 `C t` 带出的 `concept u`，`u` 是 `t` 在 major 链视图下面的项。
- **补强**：条目 `C (V u)` 的 `u` 是实例项时，用实例所声明的 concept `D` 补出 `D u`（DC 计划 2.5）。

## 1. 本质

今天，同一个结构在它的每个祖先类型上各有一种写法，写法之间靠截断转换；`concept_reasoner.ML` 到处在截断下面读结构项，匹配不上时再靠截断转换一次。
取消 record extension 之后，一个结构的 parent 部分只由**视图常量**到达，视图就写在项里（`monoid (group.monoid G)`）。由此有三件事：

1. **项里的视图不去掉**，它自己就是键。只有两处例外，都读"条件记在哪个结构的隐藏字段里"：谓词 `concept` 的 selector-normalized form，与要找实例的几处（第 2 节）。
2. **匹配只照字面**，没有任何等式参与【已定：作者 2026-11-30 03:35:39 UTC「确认三问都不做」，设计 1.9】。
3. 原来靠截断转换得到的东西，改由登记下来的规则与存下来的条目给出：视图的规则，跨 major parent 视图的 header 假设的规则（第 5 节）；
   base 事实与补强（第 6 节）；激活时把 form 被 selector Simpset 挪动了的带标记的条存下（第 7 节）。

走一遍的例子。`concept 'a cring = "'a ring" + assumes cm: "comm_monoid 𝒮"`，`ring` 的 major parent 是 `monoid`；实例 `int.monoid`、接在它上面的 `int.ring`。
`cring` 是 refinement，family 里不带条件的 refinement 成员不定义自己的常量，所以整数上的那条 fact 是 `cring int.ring`。
- 声明 `cring`：header 的 `cm` 读进来是 `comm_monoid (ring.monoid 𝒮)`。登记规则 `cring ?S ⟹ comm_monoid (ring.monoid ?S)`，键是 `ring.monoid`。
  `cring` 的激活列表里留着 `comm_monoid (ring.monoid ?S)` 这一条，带标记（它是刚登记的那条规则的结论，规则的前提就是 `cring ?S`）。
- 证明里 `assume "cring R"`：`R` 与那一条里都没有实例常量，闸合上，什么都不做。目标 `comm_monoid (ring.monoid R)` 照字面对上那条规则，接着证 `cring R`。
- 声明整数的 `cring` 成员时激活 `cring int.ring`：那一条实例化、化成 form 是 `comm_monoid int.monoid`（selector Simpset 把实例的视图化成来源）；
  规则的结论代在 `int.ring` 上是 `comm_monoid (ring.monoid int.ring)`。两者不同，存下 `comm_monoid int.monoid`。
  之后经 simp 到的目标 `comm_monoid int.monoid` 照字面对上它；不存的话，这个目标的键是 `int.monoid`，碰不到 `ring.monoid` 键下的规则。

## 2. 读一个结构项的三种读法

【已定的设计：设计 2.3 第一条"读结构项的地方三种读法"】`Form` 给两样项，各有名字：照项本身的结构项，与它在 major 链视图下面的项。

| 读法 | 用它的地方 |
|---|---|
| 照项本身 | 键（第 4 节）；匹配（第 4 节）；`[concept_intro]` 拒绝的形状（第 9 节）；"头是 schematic 变量的不进表"的四处（第 6、8 节）；`on_own_variable`（第 8 节） |
| 在 major 链视图下面 | 谓词 `concept` 的 selector-normalized form（第 3 节）；base 事实与补强要的实例（第 6 节）；assumption destruction 的 `parts`、第一阶段判断实例、`changed`／`apart`（第 8 节） |
| 沿 parent 边 | 补强换不换掉原来那条（第 6 节）；跨视图的 header 假设的规则在声明时的标记（第 5 节）；concept 距离与"前提的距离保持"（第 4 节，搜索计划 5.2、5.3）；给带前提的激活条目定安全或不安全的那个"声明时的判断"（旧搜索计划 2.3；已实现，`18b0ccf`，第 15 节第 7 项） |

- 经过 concept fact 的循环的判断里结构项的头（第 10 节）照项本身读，不属于第二种【设计 2.3 第一条末句】。

- "一个结构项预设了什么"不属于第二种：它沿项头上每一层视图往下走，带 qualifier 的也在内（搜索计划 5.1；`Concept_Package.presupposed`）。
- 激活列表里的一条带不带标记也不沿 parent 边读（第 7 节）：它只认 `C ?S` 自己，与列表里说同一个结构项、只带前提 `C ?S` 的另一条经 `concept_entailment` 给出的。
  理由【设计 2.3】：带标记的条在激活时可以不存，靠的是它的规则的前提在那个子项的 form 上仍够得着；隔着视图的给出在视图化成来源之后不再成立，同一个结构项上的照旧成立。
- **实例从哪里读**【设计 2.3】：在条目已化成 form 的结构项上用 `below_major_views` 读，不从条目的 base 事实里读。
  条目 `C (V u)` 已在 form 里，它的子项也在 form 里，所以两种读法得到同一个 `u`（论证的，没有跑过）；这一种不用先算 base 事实。

## 3. selector-normalized form

- **一般的谓词**：β-η、有上限的 selector Simpset、β-η。之后**不再有"剥掉头上的截断"那一步**：视图留在项里，由视图的规则去走【已定的设计：设计 2.11】。
- **谓词 `concept`**：定 selector-normalized form 时把结构项头上的 major 链视图去掉，做两次，次序是 β-η、去掉、selector Simpset、β-η、去掉【已定的设计：设计 2.3】。
  每一步用类型层给的定理 `concept (V t) ≡ concept t`（`concept_below_views`），不是在 `concept t` 上跑 selector Simpset；代码的形状与今天 `fixed_form`（159）里的 `strip` 相同。
  前面那一次不能省：否则 selector Simpset 先把 `ring.monoid int.ring` 化成 `int.monoid`，由 `ring int.ring` 就得不到 `concept int.ring`。
- **条目**照旧在进表时化成 form，带着自己的前提（`hold_premises`）；selector Simpset 里针对 `concept _` 的 simproc、`Concept_Type.making_form` 都留着【设计 2.8】。
- **目标**：先照它写出来的样子定键、匹配，"化成 form"是搜索里的一步【已定：作者 2026-12-01 12:50:20 UTC「采用目标也按它写出来的样子查表」，设计 1.20；做法在搜索计划第 4 节】。
  `entries_for`、`match_rule` 拿目标自己的命题：按写出来的样子定键的目标是它写出来的样子（只做 β-η），form 那个目标是 form（搜索计划 4.3、4.4）。
  `Form.form` 仍只由给出 form 的函数造（B 区计划 7.1"封在一个块里"照旧），按 form 认的地方（搜索计划 4.5、4.6）只接它。
  目标自己的命题怎样表示、叫什么：【实现】concept B1 与 concept A1 定。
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
  entailment 有两种（入口计划 3.5）：concept 的声明写进 `concept_entailment` 的，叫定义给出的 entailment；
  用户用恰好是 `C ?S ⟹ D ?S` 的引理登记的，叫用户登记的 entailment。
  搜索计划第 9 节要它传"也读用户登记的 entailment"的那个函数；用户登记的 entailment 在代码里还不存在，
  第一版传只读定义给出的 entailment 的，与 `match_rule` 一样，两处将来一起改【concept B1】。
  搜索里"前提的距离保持"（搜索计划 5.3）在 concept A1 的文件里，不在 `concept_reasoner.ML`。
- 同类型的两个名字（`sub.comm_monoid G H` 与 `sub.monoid G H`）是两个结构，搜索不接；要接由用户按名字取等式，或自己写一条 `[concept_intro]` 规则【设计 2.3、2.11 第 4 项】。

## 5. 登记：视图的规则，与跨 major parent 视图的 header 假设的规则

今天 `add_view_entries`（2583）只登记视图的规则与事实 `concept (C.q ?S)`，后者对每个视图都做。照设计 2.3：

- **规则取自包的各个 `View` 分量**，major parent 的在内（拥有类型的 concept 的 major parent 那条合取是 `View`；refinement 的仍是 `Major`，是 `concept_entailment` 里的一条 entailment）。
- **事实 `concept (C.q ?S)` 取自类型层的 `views`，跳过没有 qualifier 的那一个**：major parent 的视图沿用整个结构的隐藏字段，没有不带条件的这条事实。
- **另登记跨 major parent 视图的 header 假设的规则**【已定：作者 2026-11-30 09:11:56 UTC「确认第 3 点，赞同进表」，设计 1.11】：
  header 的一条合取恰好是 `D u`、`D` 是 concept、`u` 是 `𝒮` 外面套着一个以上 major 链的视图时，它的蕴含 `C ?S ⟹ D (V ?S)` 作为一条规则进表，记在视图常量名下。
  `u` 就是 `𝒮` 时照今天，是 `concept_entailment` 里的一条 entailment；说带 qualifier 的视图的假设（`comm_group (X.G 𝒮)`）照旧只进激活列表。
  它只对这种形状取消作者 2026-11-20 15:43 的"header 假设的蕴含不进 intro table"。
- **这条规则的标记是它实际有的那种保证，声明时定**【委托下定：concept 0 的小组，作者 2026-12-01 06:36:16 UTC 的委托；第三种是作者 2026-12-01 12:50:20 UTC
  「同意 concept 还要别的假设时，跨视图的 header 假设那条规则记不安全」，设计 1.18】，用 `given_along_parent_edges` 判：
  - `V` 最里面那个视图预设的 fact 推得出前提（本 concept 拥有类型）：与视图的规则一样，系统标安全，leap 0；
  - 它与规则的结论一起才推得出前提（`cring`、`comm_group`）：与 `[concept_intro!]` 的规则一样，leap `d'`；
  - 推不出（concept 还要别的假设）：不安全，leap `d' + 1`。
  第二种怎样判【查算法的裁定 `ai-artifacts/concept_no_extension_2026-11-29/algorithm_check_ruling.md` 5.1】：
  `given_along_parent_edges` 只从一条 fact 往前走，答不了"一起推得出前提"；那是关于 `C` 的定义的一问。
  记 `E ?S` 为 `V` 最里面那个视图预设的 fact。判法：`E ?S` 与 `D (V ?S)` 两条 fact 沿 parent 边给得出 `C` 的每一条 header 合取，一直到 `E`，每条合取问一次。
  用包的话说：从 `C` 沿 `Major` 分量一路走到 `E`；途中每个 concept（`C` 在内，`E` 不在内）的每个 `View` 与 `Edge` 分量各由这两条 fact 之一沿 parent 边给出
  （每个分量调一次 `given_along_parent_edges`）；连起这条链的 `Major` 分量不问，最后一个 `Major E` 由 `E ?S` 给出。
  `Plain` 分量两条 fact 都给不出，有它就是第三种。途中的 refinement 带着由 `where` 给出的带 qualifier 的视图时，它的 `View` 分量同样要给出，给不出就是第三种（保守的一边）。
  例：`cring_ext = "'a cring" + assumes "comm_monoid_ext 𝒮"`（裁定 5.1 点名的第二种）。
- **一个函数说出"声明登记在视图上的规则"**【设计 2.3 xOF 一条；搜索计划第 9 节】：
  - 它给出每个视图的规则（major parent 的在内）与每条跨 major parent 视图的 header 假设的规则，就是包的 `View` 分量与视图串非空的 `Edge` 分量（A 区声明计划 2.2）；
    每条规则带着它的结论的 concept、它的视图串、它跨的层数。
  - `given_along_parent_edges` 走的就是这批规则，所以这个函数在 `concept_package.ML` 里，紧挨着它，只读包的分量与类型层
    （`concept_reasoner.ML` 在 `concept_package.ML` 之后加载，写在 reasoner 一侧的清单它读不到）。
  - 读它的：`given_along_parent_edges`（经它还有本节的标记、第 6 节换不换掉原来那条、concept 距离、xOF），`add_view_entries`，第 7 节的打标记。
    这样"规则的清单只有一份"由构造成立。它要紧，因为第 6 节照那次走的结果去掉原来那条：登记若少放了走的时候算进去的一条规则，就会丢 fact。
  - 【实现】`view_rules: theory -> string -> {rule: thm, concept: string, views: string list} list`，concept A1 写在 `given_along_parent_edges` 旁边
    （与 concept B1 说定，记在搜索计划第 9 节；没有实现）。
- 钩子里先登记，再算列表；视图的条目经 `add_system_entries`（2564）进表，写 theory 部分的仍只有 `register_theory`（429）这一个函数（入口计划 2.2）。
  要有一个测试钉住：规则先进表之后，算列表的那次遍历自己的 fact 不被表里的规则挡成"不是新的"。
- **三种标记的判断读的是声明那一刻、只含定义给出的 entailment 的表**【设计 2.3】：
  传给 `given_along_parent_edges` 的第一个参数是只读定义给出的 entailment 的那一个（入口计划 3.5），用户登记的 entailment 不参与。
  理由：读用户登记的 entailment 的标记会取决于声明这个 concept 时登记了哪些，后来登记的又改不了它。
  包在调 `Declared` 钩子之前已把 `ancestors` 与各分量存好（`concept_package.ML` 的 `define`；A 区声明计划 2.2）；
  要 concept B1 对着类型层计划核的只剩类型层的 `views`。

## 6. base 事实与补强（`strengthened`，1227）

- **实例在 major 链视图下面读**：条目 `C (V u)`，`V` 是一串 major 链的视图。`u` 是实例项、实例所声明的 concept 是 `D` 时补出 `D u`。
- **换不换掉原来那条，沿 parent 边判**（传只读定义给出的 entailment 的那一个，入口计划 3.5）【已定的设计：设计 2.3】：`D u` 沿 parent 边推得出原来那条的结论 `C (V u)` 时，补出的条目换掉原来那条、沿用它的标记，原来那条不留
  （作者 2026-11-21 07:22 的规矩：补强出来的条目的标记；"原来那条若被它蕴含就不留"）。今天代码判的是 `concept_entailment` 有从 `D` 到 `C` 的 entailment、而且 selector-normalized form 里不留截断。
  例：`[concept_intro!]` 的 `P ?H ⟹ monoid (group.monoid (G.sub ?H))` 进表的只有 `P ?H ⟹ group (G.sub ?H)`，仍标 `!`。
- **条目说在 major 链的视图上、视图下面不是实例项时，把 base 事实也放进表**【已定：作者 2026-12-01 06:36:16 UTC「补上」，设计 1.17】：
  条目的结构项是 `V u`（`V` 非空，`u` 不是实例项）时，同时放进 `concept u`，带着条目的前提；带前提的照作者 2026-11-21 07:22 的规矩标不安全；原来那条留着。
  它越过他 2026-11-21 05:09 的「只对实例造的结构补，视图不补」。`u` 是实例项时补强已经给出 `D u`，不必再放。至多两条，与今天相同。
  base 事实只由 `strengthened` 里做它的那一步做出；`u` 的头是 schematic 变量时这一步不做
  （如每个视图自己的规则，用户的 `Q ?G ⟹ comm_monoid (group.monoid ?G)`；设计 2.11 第 6 项）。进表的每条路都经过这一步。
  不这样的话，每条视图的规则 `group ?S ⟹ monoid (group.monoid ?S)` 都会在 schematic 键下放一条 `group ?S ⟹ concept ?S`，每个目标 `concept t` 为每个 concept 各开一支。
  【实现，concept B1】这个判断也可以放在表唯一的写入处 `insert` 里，连 `destruction_entries` 的筛也并进去；那样这条不变式由构造成立。
  `u` 的头是带 qualifier 的视图时也不放【设计 2.3】：`concept (C.q ?S)` 本来就不带前提地在表里，
  再放的要么是重复的，要么是一条带前提、永远用不上的不安全条目。
- **不带前提的 base 事实沿用条目自己的标记**【设计 2.3】。旧搜索计划说不带前提的条目的标记不影响任何东西。
- 今天 `strengthened` 里是两个判断，新的类型层上都由 `given_along_parent_edges` 答：
  `C (V u)` 沿 parent 边给得出 `D u` 时补强不另添条目（只在 `V` 为空时会这样，那时就是今天的 `C = D` 或 `C` 蕴含 `D`）；
  `D u` 沿 parent 边给得出 `C (V u)` 时补强添的条目换掉原来那条，否则两条都留、补强添的那一条记不安全。
- **base 事实不是激活列表里的一条**【设计 2.3】。base 事实也是那次遍历放进表的：
  `monoid (group.monoid (Y.g ?S))` 这一条（`Y.g` 是普通字段）会带出 `concept (Y.g ?S)` 作为另一条，没有别的条盖住它；
  每次激活都要把它实例化、化成 form，而补强前一条时又会做出它。
  去掉的是**照出处**认的：`strengthened` 为另一条条目做出的 base 事实。header 自己陈述的 `concept _`（`assumes "concept (X.f 𝒮)"`）是列表里的一条。
  代码怎样认出处是【实现】concept B1 的事；自然的做法是让 `strengthened` 的每个产出带着它的出处。
  不把它算作列表里的一条不少结果，concept 0 在三种情形上核过（论证的，没有跑）。记 `u = Y.g t`，在 `Y t` 上激活：
  那一条存在 `V u` 上时，补强再做出 `concept u`；那一条带标记而没有存时，它的规则的前提在同一个结构项上有东西给出，那个前提经到谓词 `concept` 的 entailment 给出 `concept u`；
  那一条的视图被挪到来源 `s` 上时，补强做出的是 `concept s`，而挪动它的等式要么带条件 `concept u`（那里证得出），要么因 `u` 的隐藏字段字面上是 `True` 而不带条件（`u` 自己的规则给出它）。
  留着的一个角落：用户的 `rewrites` 等式的左边本身是一个项的 major parent 视图（`group.monoid (f int.x) = foo`），它不带条件 `concept (f int.x)`；
  左边许不许有这样的视图在 E 区计划里没有定。
- 补充激活：今天代码里的注释说"条目与补强添的那一条在同一个结构项上"，有了视图就不是了（`D u` 在 `C (V u)` 旁边）。
  两张列表给出的东西是按命题比的，两边在化成 form 之前给出同一条命题的地方照旧成立。
  base 事实不引起补充激活：`activate` 算 `supplements` 时不收谓词 `concept` 的条目（它的列表是空的）；所以它在它那一条的计数之外不多计。
- 【实现，为了时间；concept B1】`strengthened` 为一条 fact 最多跑五次（`count_fact`、`put_entries`、`status_of`、`entries_of`、`given_by_premise`）。
  `C (V u)` 已在 form 里，所以 `concept u` 与补强添的条目 `D u` 都只用类型层的等式得出，不再跑一次 selector Simpset（论证的，与第 2 节"实例从哪里读"同一个理由）。

## 7. 激活列表：标记、闸、存下 selector-normalized form 被挪动了的条

用词【作者 2026-12-05 14:38:46 UTC 在会话 concept B1 里批的；`CONCEPT_PLAN_INDEX.md` 的术语表】：激活列表的元素叫"激活列表里的一条"，本节里简作"这一条""带标记的条"，不叫"项"。

【已定：concept B2 的小组在作者 2026-11-30 10:19:54 UTC 的委托之下定，作者 13:35:23 UTC「激活口子的裁决：代价批了」「激活口子的方案批准了」；设计 1.15、5.13】
现行的写法是 DC 计划 2.3"视图的 fact 留在激活列表里，带标记"一条，照取消 record extension 之后的设计写的；这里只列要动代码的各点，细节与例子以那里为准。
今天 `declare_activation`（2444）把视图的合取留在列表外，列表是一串定理、没有标记。

- **列表留下声明时那次遍历找到的每一条**，视图的 fact（major parent 的在内）与跨 major parent 视图的 header 假设也在内。
  照旧去掉的两种不变：说 `S` 自己、由 `C` 的祖先给出的；同一个结构项上被后代 concept 的 fact 盖住的。
  算列表的这一次遍历里，激活把它用到的每张列表的每一条都化成 selector-normalized form、放进表，不看标记；这是遍历的一个参数，只在 `declare_activation` 里设，同一个参数也把向前用的规则关掉。
- **打标记**：列表算完之后，只带前提 `C ?S` 的每一条照字面去对"声明登记在视图上的规则"（第 5 节的那一个函数）。
  有这样一条规则以它为结论，并且规则的前提 `E w` 由 `C ?S` 给出（`w` 就是 `?S`，`C` 是 `E` 或蕴含 `E`），
  或由列表里说 `w` 的另一条经 `concept_entailment` 给出，那另一条也得只带前提 `C ?S`：带标记。
  "那另一条也得只带前提 `C ?S`"是收紧【concept 0 与 concept B2 定；方案评审提的。作者没有批这条规则本身：
  concept 0 2026-12-02 在它的会话里从头讲了这条规则、建议加，他 15:58:49 UTC 答「加了有什么代价吗？没有的话为啥要来问我呢？」（本会话在它的转录里核过）；
  两个会话把它读作"没有实在代价的改动由我们自己定"。对他说的代价：这种形状下每次激活多存一条；计入上限的数不变，带标记的条本来就计。
  他 2026-12-03 06:55:21 UTC 在会话 concept B2 里，对"激活列表里'打标记'规则的一处收紧"：「你自决」；concept B2 定：保留这处收紧。
  设计 2.3、5.13 已照改（concept 0）】。
  它改作者 2026-11-30 13:35:23 UTC 批的规则里的这一句，只会多存：
  给出前提的那一条带着别的前提 `Q ?S` 时，带标记的条要靠 `Q` 才推得回来，`Q` 证不出，这条本来不带条件的结论就丢了
  （激活口子的裁决 1.3 的归纳只对只带前提 `C ?S` 的条成立）。
  标记是这条规则跨过的视图的层数；几条规则都合格时取层数最少的。从这一条的结构项上剥掉这么多层视图，得到 `w`，叫**规则的前提说的子项**。
- **闸**（已提交，`contrib/concept` `b4373ba`；代码里是 `fate`）：带标记的条在一次激活里有三种去向。
  - 正在声明一张列表的那次遍历里：化成 form（上面"列表留下"一条的那个参数）。
  - 快的那一步起作用、这一条里没有实例常量：跳过，不实例化、不化成 form、不存（下面"六项的状态"第 2 项）。
  - 其余：闸照预测逐条判（第 2 项）。它看这次激活已为"规则的前提说的子项"记下的 form，问在它之上这一条的视图还会不会被改写；
    答"不会"的跳过，答"可能"的照下面"存下"。这一条或 `t` 里有没有实例常量不再单独起作用。
  作者 2026-11-30 13:35:23 UTC 批的两条条件都换掉了。
  第二条（`t` 里没有带节点的等式的带 qualifier 的视图；concept 0 在委托之下定的，设计 5.17）由预测取代（第 2 项，`9a279bc`）。
  第一条（这一条与 `t` 里都没有实例常量）只剩快的那一步里"这一条本身写着实例常量就不跳过"（第 6 项，作者 2026-12-05 15:04:47 与 16:18:37 UTC）。
- **存下**：带标记的条，闸不跳过时：实例化，化成 form；取规则的前提说的子项 `w` 的 form `w'`。**这一条的 form 与"规则的结论在 `w'` 上实例化"不同时才存**（`aconv`）。
  `w` 在一次激活里记下的 form 可以不止一个：上下文在这次激活里会长，说 `w` 的一条照当时的 form 存下之后，后面的条存下的东西（如 `concept K`）能让 `w` 的 form 变掉。
  那时与每一个记下的 form 都相同才不存，有一个不同就存【更正，2026-12-02：concept B1 的移植的只读核对查出，只比最后记下的那个 form 会丢一条 fact；
  用例 `zz` 在 `ai-artifacts/concept_B_prototype/port/lists/Activation.thy`，本会话读到用例、它的预期输出与移植里的那一处代码；它只会多存】。
  存下之后它是一条普通的激活结果。`changed`（激活结果的结构项的头有没有被化简改变）不是存不存的判据，它只管哪些激活结果下一轮接着拆。
- **不带标记的条**：照今天（实例化，带着这条 fact 的前提化成 form，补强，表里没有一模一样的就放，安排后续工作）。
- **各处都一样**：声明实例、登记规则、导入副本、证明里的 fact、simp 的本地假设、判断宿主前提。
  声明实例的一种调用方：不定义常量的 family 成员（C 区计划 5.1 第 7 步，如 `concept_instance int: comm_monoid`）把它的 fact 同时当规则与定理交过来；
  激活把规则自己的条目留在外面，所以同一条 fact 交两次无妨。它的结构项的头是 family 里另一个成员的实例常量，带标记的条由闸照预测判
  （跑的时候闸还带着已批的第一条条件，那里一律化成 form）
  【concept B1 2026-12-02 在移植上跑过两种形状，用例在 `ai-artifacts/concept_B_prototype/port/lists/Activation.thy`；本会话读到用例在】。
- **补充激活（`supplement`，2026）里带标记的条同样过闸与比较**【设计 2.3】。
  `supplement` 今天用"两张列表给出同样的东西就不重复"来筛；先筛，筛过之后剩下的每一条，带标记的照上面的闸与存下，不带标记的照今天。
  被筛掉的一条，结果自己的列表给出同一条命题；它若带标记而没有存，它的规则仍够得着它（`D u` 经视图的规则给出前提）。
  `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7 原先的设计稿要用一个函数取代这里的比较；那份设计稿已由 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 取代，
  它第 1 节说"今天的代码里已经有同一个形状"（`supplement_items`、`further_work`），作者没有批。
- **次序**：正在声明的 concept 的节点的等式要在 `declare_activation` 算列表之前进 selector Simpset，因为列表里存的是 form
  （"`assume "group_hom h"` 时不多做事"靠的就是它）。concept B1 读了 concept A1 新类型层的草稿（没有跑）：类型层的 `declare` 把节点的等式放进视图的记录，
  包在 `define` 的末尾才调 `Declared`，在那之后；它用 hom 塔上的一个测试钉住（第 17 节）。
- **【实现】`activation_list` 的签名**：它给测试与 C 区读；列表里的条多了标记之后它给什么，concept B1 与 concept C 定。

**六项的状态**：第 1、2、3、5、6 项定了；第 4 项第一版照字面留（已提交），候选的筛没有定：
1. **不带标记的条怎样做：定了，声明时登记成倒着用的规则；怎样做在 `CONCEPT_ITEM_RULES_PLAN.md`（已提交，`contrib/concept` `2131ab4`；它的第 6 节取后向，作者 2026-12-08 09:05:42 UTC）**【作者 2026-12-05 02:39:42 UTC，对"每次激活时存下，还是声明时登记成一条倒着用的规则"：
   「这是非常好的优化！激活本质上是一种前向规则。我们一直在讨论滥用 concept extraction 的问题。而这里的优化不久能减少前向规则吗！我认为一定要做的。
   但具体如何做，你可以先研究（如有必要 run an Opus agent team）单独写成计划，走方案评审，然后实施」；02:41:55 UTC 他把「如有必要」改成「相对建议」】。
   此前【他 2026-12-02 08:06:16 UTC 对 concept B1：「等新类型层出来用时间定」】量到的在入口计划 3.5"那三件量过了"（交 fact 快一倍，搜索走过的目标多到 1.9 倍），
   concept B2 据此建议照旧存下，他定的是做。提交了的代码（`2131ab4` 起）在声明时把这些条登记成 item rule；早先的方向在 DC 计划 2.2。
   次序：研究，单独的计划文件，方案评审，实现。
   带别的前提的条另有计划 `CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md`（作者 2026-12-05 14:18:26 UTC 定作为单独的设计；方案评审过了）。
2. **闸怎样修**（原来的问法是"要不要加第三个条件"）：定了，已提交：`contrib/concept` `9a279bc`（作者 2026-12-05 12:18:06 UTC 在会话 concept B1 里批，
   连同新数法；看过：`ai-artifacts/concept_B_code_review_2026-12-05g/` 至 `…2026-12-05l/`）。
   作者 2026-12-05 01:36:25 UTC，对"把猜改成看（已批的第一条留着，第二条换成预测）；前面加一步快的；现在就做，单独一次改动，带评审，提交前再申请"：
   「这个是你用 Opus agent team 跑出来的结果是吗？若是，则可以」。预测是设计小组的结果，快的那一步是头脑风暴小组的结果；
   不是小组结论的只有一处：已批的第一条条件留着（下面末条），concept B2 在答复里照实告诉了他。concept B1 在提交之后做，条件 2 的那张表归 concept A1。
   做法与量到的【2026-12-04】：
   - 把闸改成一个预测：不实例化、不化成 form，看这次激活已经为"规则的前提说的子项"记下的 form，在它之上视图还会不会被改写；两条已批的条件都换掉。
     小组的定稿与 concept B1 的评判在 `ai-artifacts/concept_gate_repair_design_2026-12-03/`（`final.md`、`judgement_B1.md`）；
     concept B1 做了测量用的拷贝并量了（`ai-artifacts/concept_B_prototype/port/gate/REPORT.md`）：已知的四种丢失都存回来，十二组测试的输出只差修好的两行，
     在变量上不多化一条；一次交 fact 的时间，`grp_hom h` 是今天的约 1.9 倍（0.043 毫秒变 0.073 至 0.076，每一条带标记的约 3 微秒），修好的那一例约 3.3 倍。
   - 在它前面加一步快的【作者 2026-12-04 13:55:19 UTC 问各种方向有没有让 Opus 小组头脑风暴过；补做的一轮的结论，`ai-artifacts/concept_gate_brainstorm_2026-12-04/verdict.md`；
     论证的，没有跑】：列表是声明时在一个变量上算好的，带标记正是因为在那里什么都没挪动；所以被激活的 fact 的结构项的骨架是变量时（变量、普通常量、`F x`），
     带标记的条全部跳过，不逐条查。四个条件：骨架是变量；selector Simpset 里别的规则的左边对不上列表与结构项里的常量；列表里的这一条没有实例常量；
     这个结构项的 form 不随上下文变（挡住攻击找到的一种真的丢失）。
     做出来并量了【concept B1 2026-12-04，`ai-artifacts/concept_B_prototype/port/gate2/REPORT.md`，不提交】。一次交 fact 的时间与已批的闸之比：
     `grp_hom h`（11 条带标记的）预测单独用 1.87，加这一步 1.09；`cring R`（3 条）1.28 对 1.06；`cfn h` 1.20 对 1.04；`ocg K`（2 条）1.17 对 1.08；
     这是第二个条件从一张只做一次的表里查时的数，照 concept A1 现在的函数每次走遍整张表时是 1.5 左右，表要 concept A1 做；不查第二个条件的下限是 1.05。
     带断言的运行：十二组测试里这一步跳过 16017 条，每一条同时老实化一遍，没有一条不该跳，与预测没有一处不一致；闸的 97 行测试里各种做法存下的 fact 相同；
     不带第四个条件时那种丢失确实跑出来了。
   - 快的那一步之后，别的结构项上用什么：数过之后取上面的预测【concept B1 的意见，concept B2 同意】。
     数到的：它的十二组测试（去掉两个循环）里 92.2% 的激活骨架是变量、2.9% 头上是视图、3.0% 头上是实例；一个小库上的六段证明（1074 次激活）里是 68.6%、16.9%、14.4%。
     那六段证明里化成 form 的条数：已批的闸 150，预测 0，预测前面加快的那一步 0，快的那一步之后每条都化 324，不设闸 1693；各种做法证出的目标相同。
     "每条都化成 form"在头上是视图的结构项上是已批的闸的 1.59 倍，不取；"按 concept 与骨架记住"在它起作用的地方预测只有 1.07 倍，不值得为它加全局缓存。
   - 快的那一步值多少【concept B1】：省的时间随列表的长短变，有 11 条带标记的列表上每次交 fact 省 0.059 毫秒，有 2 条的省 0.006 毫秒；
     那六段证明（列表都短）里约 1600 毫秒中的 4 毫秒。
   - 已批的第一条条件（激活列表里的一条与结构项里都没有实例常量）在 `9a279bc` 里照他批过的原样留着；
     它说的两件事后来由作者自己定了，`b4373ba` 起只剩快的那一步里的一半（下面第 6 项）。
     当时量到的：去掉时实例上少化一些条（46 个例子里 69 对 94；`cring int.ring` 是今天的 0.74 倍），各种留法存下的 fact 相同；
     去掉之后向前用的规则在实例上也看不见带标记的条（入口计划 3.5"那三件量过了"末条，concept B1 测的），这一处现在由入口计划 3.5"一次激活里"管。
     收窄的那种折中跑出过毛病，不取。
   早先迭代小组的候选在 `ai-artifacts/concept_less_extraction_iteration_2026-12-02/final_judgement.md`（不提交）。
   已知的两个角落：
   - header 的 `where` 映射的叶子在变量上也改写，而已批的闸看不见它，带标记的条因此被挡下、不存
     【concept B1 2026-12-02 在移植上跑出来的，用例在 `ai-artifacts/concept_B_prototype/port/lists/Activation.thy`；本会话读到用例与它的预期输出】。
     例：`concept 'a cfn = f :: "nat ⇒ 'a ring" + assumes "cring (f 0)"`，`concept zfn = q: "int cfn" where f = "λn. int.ring" + …`。
     fact `cfn (zfn.q z)` 上存下 `cring int.ring`；带标记的 `comm_monoid (ring.monoid (cfn.f ?S 0))`（它的 form 会挪成 `comm_monoid int.monoid`）
     被闸挡下：这一条里没有实例常量，`zfn.q` 下面也没有节点的等式。`where` 把字段映到一整个结构项（`where f = int.ring`）时视图有节点的等式，闸开着，看不出这一处。
   - 左边只有普通常量的 `rewrites` 等式（`rewrites "units G0 = int_u"`）能让已批的闸在带标记的条上漏掉一条【concept 0，论证的】。
   这两个角落说的是已批的那两条条件。闸写成一个函数（`gate`）；`9a279bc` 起它装的是预测，不再是那两条条件。
3. **带标记而被闸挡下的条计不计入上限：定了，不计**【作者 2026-12-05 04:26:44 UTC，对"计数改成'1 加真正化成形式或存下的项数'，两个默认值不动，可以吗？"：
   「赞同计数改成"1 加真正化成形式或存下的项数"，两个默认值不动」】。一条 concept fact 数 1，加上这次激活真正化成 form 或存下的条数；被闸跳过的条不数。
   量到的在入口计划 3.5"那三件量过了"。新数法已提交（`9a279bc`）。默认值后来改了（下面第 5 项）。
4. **声明时的遍历里，被补强换掉的条留不留在列表里**：已批的字面是留（"留下那次遍历找到的每一条"），今天的代码是去掉
   （补强添的那条换掉原来那条时 `strengthened` 只交回添的那条，被换掉的那条到不了放进表的那一步）。**第一版照字面：留**（不丢 fact）。
   怎样留是【实现】concept B1 的事；例如只在声明时设的那个参数也把"换掉"关掉，`strengthened` 走两条都留的那一支。
   候选【concept 0 的提案，迭代小组的最终报告采用】：只在类型层为那个实例项在视图够得着的节点上记了来源时才留，别的去掉
   （这样的条都含实例常量，闸从不合上，留着的每一条每次激活都要化成 form）；它是这一张列表上的一个筛，写成一个函数，要走一遍代码再定。
5. **各上限的默认值：定了，100 与 50**（此前 300 与 100）：作者 2026-12-05 04:26:44 UTC 先定不动；10:13:18 UTC 要量"一个合理的扩散一般是多少步"；
   量过之后 13:49:33 UTC「赞同」`concept_extraction_limit` 降到 100、`concept_extraction_limit_in_nested` 降到 50（结束计划第 4 节，有量到的数）。
   已提交：`contrib/concept` `43ea2bf`（作者 16:18:51 UTC 在会话 concept B1 里批）。
6. **第一条条件留不留：定了，已提交**（`contrib/concept` `b4373ba`；它说的两件事作者都定了，丢失的那一类他逐条接受了）。
   作者 2026-12-05 13:41:07 UTC 在会话 concept B1 里对"留着他 11-30 批的第一条条件"提出异议：
   「你知道整个前向激活机制的主要目的是填充 concept intro rules into the table，我认为"手上的 facts"只是一种可牺牲的附带／而前向激活又已知非常慢」，
   13:44:20 UTC「我建议你还是跟 Opus agent 好好讨论」；concept B1 起了一个小组。
   这条条件的原文「条目与 `t` 里都没有实例常量」说了两件事，`b4373ba` 之前的代码分在两处：
   激活列表里的一条本身写着实例常量就不跳过（`may_pass_over` 里的 `not instance`）；被激活的 fact 的结构项 `t` 里有实例常量时闸什么都不跳过
   （`fate_of` 里的 `with_instance`；快的那一步在它之前问，它起作用的地方照样跳过，`Gate_Stale` 的 `group (Fp gxi.gx)` 就是）。
   `b4373ba` 把 `may_pass_over` 与 `with_instance` 都去掉了。
   **两件都由作者自己定**【作者 2026-12-05 14:51:06 UTC 在会话 concept B1 里：「这两件事我不能交给你自决，你现在表现太差」】。
   两个小组的裁决是给他的材料，不是结论【`ai-artifacts/concept_gate_first_condition_2026-12-05/`，`item_half_ruling.md`、`structure_half_ruling.md`】。
   - **激活列表里的一条本身写着实例常量那一件：定了，快的那一步留着，闸放开**
     【作者 2026-12-05 15:04:47 UTC 在会话 concept B1 里：「第一件事：赞同只对快的那一步留着，对闸放开。你可以做一个原型出来然后跑+测试+评审」】。
     - 做法：快的那一步照旧不跳过这种条；带标记的这种条不再无条件化成 form，快的那一步把它留给闸，闸照预测逐条判，与别的带标记的条一样。
     - 快的那一步为什么留着：去掉时它在 `xi`（Activation.thy:87-89）上丢一条存下的 fact（小组一致）。
     - 原型【concept B1；原型本身不提交，它的改动在 `b4373ba` 里】：`port/concept.gate_inst`，底子是 `43ea2bf`，`fate` 里改三行、`may_pass_over` 去掉；
       报告 `port/gate_inst/REPORT.md`。
       它报的数【concept B1 跑的】：136 例里存下的 fact 与证得出的目标与 `43ea2bf` 相同，只是化成 form 的条变少；十九个 session 通过；
       闸跳过的 77 处逐处老实化一遍核对，没有不该跳的；闸跳过了这种条的交 fact 是 `43ea2bf` 的 0.65 与 0.77 倍，闸拒绝的地方在噪声之内。
       报告自己列的没有覆盖的：闸的注释里说的那个空子现在这种条也碰得到，没有人造出例子；实例的带条件的 `rewrites` 没有测试。
     - 评审过了（`ai-artifacts/concept_B_code_review_2026-12-05o/ruling_A_gate_inst.md`）：照它列的小改动改过之后可以请作者批提交，带一个条件、两个要他答的问题。
       - 条件：评审造出一个例子（裁决第 3 节的 A），那里已提交的代码证得出一个目标而原型证不出。
         它要三样凑在一起：这一条里有一个带来源的实例；用户的一条改写规则，左边含这个实例上面的那个视图；一条规则让来源的条件在列表的头一条存下之后马上成立。
       - **跑过了，确实丢**【concept B1 跑的，`port/gate_inst2/REPORT.md` 第 7 节，测试 `port/gate_inst2/count/Gate_Look.thy`；本会话没有重跑】：
         - 例子 A：已提交的代码存下、证得出那个目标；第一个原型不存、证不出，带断言的拷贝记下一处不该跳的。交 fact 的次序反过来时两份代码结果相同。
         - 例子 C 也丢，而且用不着用户的改写规则：一条 concept fact 在它的条件成立之前就在手上，就够了。
         - 同形的丢失已提交的代码里本来就有，而且用不着实例（例子 A3：带条件的 `rewrites` 挂在普通常量上）。
         - 同一个例子搬到第二个原型上（带来源的实例在被激活的 fact 的结构项里）也丢。所以第二件事有同一个问题。
       - **作者选了接受，闸不收窄**【2026-12-06 02:44:21 UTC 在会话 concept B1 里：「赞同接受」；本会话在它的转录里核过。
         他先问了「接受这个的代价是什么？会导致不稳定吗？」（02:39:50）与两条规则为什么会对同一个项给出不同结果（02:41:20）】。
         闸照两个原型；注释与计划写明这一类例子。
         - 接受的是哪一类（闸的注释里的写法）：在这一条本该化成 form 的上下文里，selector Simpset 把规则的前提说的那个项化成的不是记下的 `u`。
           它要同一个项上的两条改写，其中一条带条件：带条件的在去 `u` 的路上不成立，另一条把它要改写的地方拿走，`u` 里不留痕迹；条件在同一次激活里晚些成立。
         - 用户看到的【concept B1 对他讲的】：那种情形下今天证得出的一个目标证不出，不报原因；把那个条件先交进来，或直接写出要的 fact，就证得出。
           结果是确定的，不会推出不成立的东西；同一个目标随 fact 交进来的先后而成败，这种现象已提交的代码里就有（例子 A3）。
         - 没有取的另一种：闸对提到带来源的实例常量的条、对结构项里有这种常量的 fact 照旧一律化成 form。
           量过（`port/concept.gate_inst3`）：三个丢的例子都存回来；144 个共同的例子里化成 form 的条数，已提交的 286，第一个原型 253，两个原型都上 222，收窄的 245；
           库与几段证明里收窄什么都不少省（那里闸跳过的 74 处都在 `sub`、`quot`、`units` 上，都没有来源）。
       - 向前用的规则（没有提交）在闸跳过的条上不起作用，这种条现在多了（`xs1 S1` 的一条、`int_add.group` 上的几条、`ql` 的三条）；
         结论是关系的向前用的规则在这些条上什么都给不出，那个关系既不在手上也证不出。这与下面第二件事已列的代价是同一种。
         concept B1 告诉作者，它把他 12-05 13:41:07 的话（手上的 facts 是可牺牲的附带）读作也管这一处。作者没有认这个读法：
         他 2026-12-06 03:41:39 UTC 在会话 concept B1 里说「这件事需要你好好讲一下然后认真分析决策」（本会话在它的转录里核过）。
         **定了**【作者 2026-12-06 05:20:48 UTC 在会话 concept B1 里：「好，赞同」；本会话核过】：闸照旧跳过这些条；
         向前用的规则在它们上面的效果靠声明时的补全，补全是向前用的规则的硬要求，两样一起做出来。例子、跑的结果与他的原则在入口计划 3.5"一次激活里"。
         这个口子早于两处改动（2026-11-30 批的闸之下就有），所以第一处、第二处改动在向前用的规则上的代价都由这一条管，不再另算。
         补全之后仍缺的"关系本身不在手上"那一处照作者给的规矩（06:13:28 UTC）：验证的小组判"接成一条"不能证明安全，
         所以激活（快的那一步、闸、item rule）不跳过向前用的规则对得上的条；作者 08:02:45 UTC 确认了（入口计划 3.5"一次激活里"）。
         这一条判断属于向前用的规则，与它一起做出来；`b4373ba` 里没有。
     - 这种条只在 concept 自己的测试里十来个 concept 上有；真的库里有没有，没有数过【作者 14:47:08 UTC：「但你确定你这个测试环境就是未来的实用环境吗？」】。
     - 它与 item rule 计划第 14 节第 2 项连着：这种条有了自己的 item rule 就有标记，闸可以照预测跳过它；那一项此前的测量是在旧的闸上做的。
   - **被激活的 fact 的结构项那一件：定了，去掉**【作者 2026-12-05 16:18:37 UTC 在会话 concept B1 里：「第二件事：赞同去掉」】。
     - 做法：被激活的 fact 的结构项里有实例常量时，闸也照预测逐条判，不再什么都不跳过。
     - 他定之前问过（15:04:47 UTC）：「"去掉"和"留着"哪个会导致前向开销？」；concept B1 答的是留着
       （它的数：六段证明里 `group (sub G H)` 上化成 form 150 条，一条都不存）。
     - 代价（小组的裁决）：后来声明的、结论是关系的向前用的规则，在没有来源的实例上带标记的条上不起作用（变量上今天已经这样）。
     - 原型【concept B1；原型本身不提交，它的改动在 `b4373ba` 里】：`port/concept.gate_inst2`，建在上一个原型之上，单独一份 diff；
       报告 `port/gate_inst2/REPORT.md`。
       它报的数【concept B1 跑的】：23,002 次遍历（计数的测试、十九个 session、几段证明）里每一次存下的条目改前改后相同；
       结构项里有实例常量的 fact 上闸跳过 260 处、总共 1,674 处，逐处带断言核对，除了上面那几个造出来的例子没有不该跳的；
       实例的结构项上交 fact 是改之前的 0.34 至 0.87 倍；六段证明九轮，交 fact 0.969 倍，整段 1.001 倍。
       它与第一件事有同一类丢失（上面"跑过了，确实丢"），作者一并接受了。
   - **提交的代码**【concept B1；`b4373ba`，在 `1109778` 之上，只动 `concept_reasoner.ML`】：两处改动合在一起，就是 `fate` 的三种去向（本节上面"闸"）；
     `may_pass_over` 与 `with_instance` 去掉，其余是注释。报告 `port/gate_final/REPORT.md`；
     评审 `ai-artifacts/concept_B_code_review_2026-12-05o/ruling_A_gate_inst.md`、`ai-artifacts/concept_B_code_review_2026-12-06p/ruling.md`。
     - 在提交的字节上跑的【concept B1 跑的，提交说明里有；本会话没有重跑】：十九个 session 在 `1109778` 上带着改动通过，C 区的测试在内；
       65 份输出 58 份逐字节相同，其余 7 份只差新变量的编号与时间；每一次遍历存下的条目改前改后相同（`e755358` 上 21,254 次，`a15ae59` 上 21,014 次）；
       闸跳过 359 条（改之前 214 条），逐条与老实化成的 form 核对，没有不该跳的；计数的测试 114 项、下面两种情形的例子 10 项核对都通过。
     - 时间【concept B1 在 `e755358` 带着改动量的】：实例的结构项上交一次 fact 是改之前的 0.34 至 0.86 倍；
       变量上、闸拒绝每一条的地方，在两次构建的离散之内相同；六段证明交 fact 0.95 倍，整段不慢。concept B1 对作者照实说了：整体的收益小。
     - 没有跑的：E 区的导入测试。
     - **第二次评审找到的两种丢 fact 的情形**，不在作者 02:44:21 UTC 接受的那一类的写法之内（都不带条件）。两种都在补强添的条目上：
       包不用 selector Simpset 化简这种条目的项；`fdc864b` 的闸从不在它上面预测（它的项头上是实例常量），第二处改动之后闸也在它上面预测。
       一种是化简那条 fact 时撞了 selector Simpset 的步数上限（`concept_selector_simp_step_limit`，默认 150），补强添的条目带着没化简过的项；
       另一种是被上限拦下的工作里的补充激活，隔了一条加进上下文的不带条件的等式之后才接着做，闸的两个问题都看不见那条等式。
     - **跑过了，两种都确实丢**【concept B1 跑的，`port/lookp/REPORT.md`，builds 1556、1557；本会话没有重跑】：
       步数上限设成 2 的例子里，`fdc864b` 存下 `comm_group (ring.add (lwp.ring G1))`、两个目标证得出，改过的代码不存、证不出；
       接着做被拦下的工作的例子里，`fdc864b` 有 `gx (gxi.gx g2)` 等三个目标，改过的代码没有。
       对照：上限照默认、或工作没有被拦下时，两份代码结果相同，那几个目标都证不出；所以少的是 `fdc864b` 只因为工作被打断才有的 fact。
       把同一条 fact 再交一次的那条路不丢，所以第二种只在"接着做被拦下的那一份工作"这一条路上。
     - **作者逐条签了闸的三条代价**【2026-12-06 在会话 concept B1 里，concept B1 带着跑出来的例子一条一条讲给他之后；本会话在它的转录里核过】：
       - 同一个项上两条改写、带条件的那条在激活中途才成立：06:01:57 UTC「这个继续保持接受」（02:44:21 接受过）。
       - selector Simpset 的步数上限截停化简、补强添的条目上的条被跳过：06:05:08 UTC「接受」。
       - 被上限拦下的工作在上下文的 selector Simpset 多了一条等式之后才接着做：06:09:20 UTC「接受」。
       所以闸的注释里那一类的写法是作者的决定：闸的论证假设 `u` 是这个上下文的 selector Simpset 在步数上限之内化成的 form，
       注释点名上面三种不合这个假设的情形；代码没有为它们改。
     - 提交与推送：作者 2026-12-06 07:57:26 UTC 在会话 concept B1 里「1. 批准提交」，08:24:07 UTC「可以推送到 origin」（本会话在它的转录里核过）。
7. **已提交的闸可能丢东西：查过了，不是丢失**。item rule 计划第 5 项的带断言的运行在功能关着时看到 `zfn`、`xpp` 声明处跳过的三条证不出；
   concept B1 在 `9a279bc` 上探过（`port/gateprobe/`，build 1501）：theory 层与证明里都证得出。原因是那次核查在声明的中途跑
   （每写一次 theory 部分就核，视图的规则那一次写在激活列表之前），不是闸的毛病。

## 8. assumption destruction 的遍历里读结构项的几处（`traverse`，1673）

- `parts`（1865）、第一阶段判断一个结构项是不是实例项、`changed`／`apart`：在 major 链视图下面读【已定的设计：设计 2.3 第一条】。
- `on_own_variable`（1676）：**照项本身读**【已定的设计：设计 2.11 末条】。结论在 `monoid (group.monoid ?S)` 上的规则，那个节点照常激活；
  结构项的头就是规则自己的变量的节点只放不激活。今天读的是截断下面。
- "结构项的头是 schematic 变量的不进表"：照项本身读。读它的有四处：今天调 `schematic_head` 的三处，`leaf_of`（1216）、`check_rule`（1308）、
  `destruction_entries` 筛导出的条目（2538）；与 `strengthened` 里做 base 事实的那一步（第 6 节）。
- 第一阶段、extraction rule、destruction lemma 的机制不变【已定：作者 2026-11-30 14:29:24 UTC「确认 extraction rule 机制照留，只换掉用 sub C G G' 举的例子」，设计 1.16】。

## 9. `[concept_intro]` 的拒绝（`check_rule`，1297）

- 结论写在视图上的规则可以登记：`… ⟹ monoid (group.monoid ?G)` 的结构项的头是常量 `group.monoid`【设计 2.3、5.11】。
  用户的 `Q ?G ⟹ comm_monoid (group.monoid ?G)` 给得出 `comm_monoid (group.monoid G)`，给不出 `concept G`（base 事实的头是变量，不进表；设计 2.11 第 6 项）。
- **由此而来、不存的一种情形**【已定：作者 2026-12-02 14:57:07 UTC 在 concept B1 的会话里：「赞同按你建议来」。
  他 14:45:00 UTC 先问「为什么不进表？有什么难处吗？有什么代价吗？」；concept B1 量过之后仍建议不存，他答的是这个建议。本会话在它的转录里核过】：
  规则 `concept ?G ⟹ P ⟹ yg (mk.yg ?G)`，其中 `mk.yg` 是把整个结构 `G` 当作部件 `g` 的值的实例，`yg` 的 header 说 `group g`。
  它带来的两条都不在表里：`concept ?G ⟹ P ⟹ group ?G` 说的是任意结构，照上一条不进表；
  `concept ?G ⟹ P ⟹ monoid (group.monoid ?G)` 是带标记的条，它的规则本该从前一条够得着它，所以也不存。
  于是手上有 `concept K` 与 `P` 时，`yg (mk.yg K)` 证得出，`group K` 与 `monoid (group.monoid K)` 证不出。
  用户的补救：把具体的 `yg (mk.yg K)` 标 `[extract_concepts]`，两条都证得出。
  不存的理由：存第二条，每条这样的规则在 `group.monoid` 的键下多一条不安全的条目，每个 `monoid (group.monoid X)` 的目标都要多试它一次；
  手上只有 `concept X` 时 `concept_fact` 会留下子目标 `P`，而原来它说证不出。声明过的、把整个结构当参数的实例也带来这种条目。
  量到的【concept B1，一个存它的变体，不提交、没有评审，机器不空闲】：一个这样的目标多花约 0.25 至 0.5 毫秒，50 条这样的规则时约 25 毫秒。
  用例与输出在 `ai-artifacts/concept_B_prototype/port/corner/`（`Corner.thy`、`corner.out`，不提交）。theory 里与证明里一样；代码不改。
- 结构项的头是 schematic 变量的（`… ⟹ comm_group ?G`）照旧拒绝。已批的那一句文案不变（入口计划 3.4），它只在结构项本身是变量时印；
  B 区计划 10.1 里带 `group.truncate` 的例子与它的填法随截断没有了，没有东西要重拟。
- **另拒绝**：结构项在 major 链视图下面是"schematic 变量作用在参数上"的【已定的设计：设计 2.11 末条】。只有这一处拒绝是新的，它的文案：
  `A concept_intro rule cannot have a conclusion about a variable applied to a term other than bound variables. The ?f in your "mon (grp.mon (?f ?x))" must not be applied to ?x`
  【已定：作者 2026-12-02 12:09:48 UTC 在 concept B1 的会话里写下这一句，后面说「批准」；例子里 `mon` 是 concept，`grp.mon` 是视图】。
  填法：最后那个参数本身不是变量时加双引号（`must not be applied to "g x"`）【concept B1 随草稿报过，作者批这一句时没有另说】。

## 10. 结束：循环探测里结构项的头

结束计划 5.7（经过 concept fact 的循环；设计，没有实现）随 extension 的取消要改两处【设计 2.3 第一条末句；设计第 7 节】：
- **条件 2**今天写的是"结构项的头是一个既不是实例常量、也不是截断常量的常量"。改成：头照项本身读，既不是实例常量，也不是 major 链的视图常量。
  这个条件为的是补强把那条 fact 原样给回；`C (V u)`（`V` 非空、`u` 不是实例项）上第 6 节会另添 base 事实，所以不能在视图下面读。今天的条件对截断做的是同一件事。
- **条件 1**（化成 selector-normalized form 不会改动这一圈里任何一条 concept fact）与"只有上限才结束的"那张清单，要添上在变量上也改写的两种：节点的等式，与 header 的 `where` 映射的叶子。
  清单里"结构项里写着截断"一条没有了。
已经实现的 `forward_loop_detection.ML` 不读 concept fact，不用改。结束计划的其余部分（上限、计数、第八版的探测、文案）不随 extension 的取消而变。

## 11. 声明 `rewrites` 等式时的补全

【已定：作者 2026-12-01 14:40:02 UTC「赞同做"声明时补全"」「接受"证明里临时假设的规则不补"」】设计在入口计划 2.5。取消 extension 不改它的做法。
在"尽量少用 concept extraction"之下它保留（迭代小组的各版都保留它）。
实现【concept B1 2026-12-03】：已提交（`contrib/concept` `c4596d2`）；入口 `add_rewrite_equations`，状态与跑出来的各处修正见入口计划 2.5。
随之 `register_theory` 成了 `write_theory` 之上的一层，theory 部分的数据（`Static`）是四个字段的记录：
条目（每条带着"由哪些等式补出来"的记录，空就是自己登记的）、记下的等式、补全过的等式、每条条目补出了哪些条目（删除时用）。

## 12. 推导的类型

目标不再带"selector-normalized form"这个字段，多出一步"form 那个目标 ⟹ 写出来的样子的目标"（搜索计划第 4 节）。
【实现，concept B1 与 concept A1 说定】`Goal {goal, solutions}`，`Solution {entry, rule, premises}`，`entry: entry option`
（`NONE` 是不经条目的一步：从 selector-normalized form 那个目标来的一步，或这次调用里证出的 fact；搜索的测试读这个字段）；`goal_thm`、`map_derivation`、测试的打印随之改。
`match_rule` 的结果 `matched` 成为 `{premises, rule, concept_distance}`。

## 13. 只换例子、只是跟着改的

- `bspec`、`mp` 的例子换掉 `sub C G G'`（设计 1.16）：用户为自己的关系声明的规则，如只管域的 `subfield K L`。"规则结论的头可以是规则自己的变量"照留。
- 所有写着 `C_scheme`、`C.truncate`、`more` 的例句。`concept_condition` 的模式改成 `'a::concept ⇒ bool`（类型层计划第 10 节）。
- B 区计划里拿统一规则 `C (P.truncate t) ⟷ C t` 说事的地方：它的位置由视图的规则接替（设计 2.8 第 6 项）。

## 14. 旧文件各节的去向

各旧文件里凡在截断下面读结构项、剥截断、靠截断转换、在 family 的名字下取键的句子，由本文件第 2、3、4、9、12 节接替；下表只列去向不显然的地方。
表里的各行出自设计第 7 节、`ai-artifacts/concept_no_extension_2026-11-29/inventory_plans.md`、各文件开头的注，
与 2026-12-02 在五份旧文件里按"截断"、`truncat`、`_scheme` 的检索（行号是那一天的）；**没有逐句对着旧文件核过**。

| 旧文件的地方 | 去向 |
|---|---|
| DC 计划 2.1 里"拆的时候剥截断"；221–223（集合的键：`comm_group (group.truncate G)` 与 `comm_group G` 算一条） | 读法照本文件第 2、8 节；键仍是 selector-normalized form；谓词 `concept` 的 form 去掉 major 链的视图，所以 `concept (V t)` 与 `concept t` 算一条；截断的例子没有了 |
| DC 计划 2.2（激活）与 2.3（激活列表） | 2.3"视图的 fact 留在激活列表里，带标记"一条现行；"列表沿 major parent 闭合"读作沿 major parent 的视图；本文件第 7 节 |
| DC 计划 2.3 的 15:43 第二句（header 假设的蕴含不进 intro table） | 跨 major parent 视图的那一种除外，本文件第 5 节 |
| DC 计划 2.5（补强的四种情形） | 本文件第 6 节：原来的由视图的规则推得回来，不是由 `concept_entailment`；另加"说在 major 链视图上的条目也放 base 事实" |
| DC 计划第 4 节（extraction rule）里的 `sub C G G'` | 只换例子，本文件第 13 节 |
| DC 计划 6.1 | 归 D 区的设计（设计 2.10）；本文件不写 |
| 入口计划 2.2 第一处收窄（"结构项剥掉截断之后"） | 照项本身读，本文件第 8 节 `on_own_variable` |
| 入口计划 3.1 与 454（"剥掉截断之后头是 schematic 变量的不进表"） | 照项本身读，本文件第 8、9 节 |
| 入口计划 3.2 起因的例子（截断的等式的条件） | 例子换成实例的视图的等式的条件；机制不变 |
| B 区计划 7.1，160–193（语法检查里截断的那一种、"判据函数"、匹配的条件 (a)、转换） | 这四样没有了，匹配只照字面（本文件第 4 节）；给出 form 的函数、"封在一个块里"、"集合按 form 定键"留着，只是没有剥截断那一步（第 3 节）；186–188 的读法见第 2 节 |
| B 区计划 7.1，199–214（剥截断与转换的各步） | 没有了；到 form 的那一步成为一个解法（本文件第 12 节；搜索计划 4.8） |
| B 区计划 7.1，1115–1122（Sledgehammer trigger 取哪些条目与祖先） | 没有定，本文件第 15 节第 6 项 |
| B 区计划 7.3（视图的事实） | 本文件第 5、7 节 |
| B 区计划 7.3 第 (3) 类，1204–1213 与 1293（拒绝延伸到截断之下） | 本文件第 9 节 |
| B 区计划 7.3，1303（留下来的截断让原来那条留着） | 本文件第 6 节 |
| B 区计划 7.3，1325–1331（登记时剥截断；`u` 的键；family 成员的键） | 本文件第 3、4 节 |
| B 区计划 7.3，1333–1338（构造规则） | 不在本文件；A 区声明计划 2.2（108） |
| B 区计划 10.1 里带 `group.truncate` 的文案 | 措辞已由入口计划 3.4 取代；那个例子没有了；那一句不变（本文件第 9 节） |
| B 区计划 10.2，1758（trace 里讲截断的两个原因） | 没有了（搜索计划第 6 节） |
| B 区计划 10.2，1766–1771 | 类型层与 C 区的文案，不在本文件 |
| B 区计划 11.2，1788–1790 与第 11 节 1916–1933 | 作废 |
| 结束计划 5.7 条件 2 | 本文件第 10 节 |
| 条件计划里"截断的等式的 `concept t` 条件可以起一次搜索" | 读作实例的视图的等式与 `rewrites` 等式的条件（设计 2.8）；机制不变 |
| 旧搜索计划（`CONCEPT_FACT_SEARCH_PLAN.md`） | 冻结；由搜索计划接替（它的第 8 节） |
| DC 计划第 0 节 81–84（补强的定义，"去掉谓词下面直接套着的截断"） | 本文件第 2、6 节 |
| DC 计划 2.1，172–176（在 `u` 上判头，例 `monoid.truncate (K.sub H)`） | 本文件第 8 节；例子成为 `monoid (group.monoid (K.sub H))` |
| DC 计划 2.1，338、342，与 B 区计划 7.1 的 158（碰到上限时"剥截断照做"） | 只有谓词 `concept` 去掉视图；其余照旧 |
| DC 计划 547、599–600（拿截断的等式作例子与测试） | 换成实例的视图的等式 |
| DC 计划 652、696、707（变量之下的"字段、视图或截断"） | 字段与视图；设计 2.11 第 5 项 |
| DC 计划 2.3，792–794（比较之前先去掉截断） | 比的是 form；`group (group.truncate S)` 不存在了 |
| DC 计划 2.4，1008（去掉截断之后是变量的不进表） | 照项本身读 |
| DC 计划 2.5，1066–1070（留下来的截断，`weird_group (group.truncate (G.osub H))`） | 本文件第 6 节，沿 parent 边；那个例子没有了 |
| DC 计划 2611（"截断等式带不带条件"） | 实例的视图的等式 |
| 结束计划 385（能改写结构项的东西的清单） | 截断从清单里去掉；添的见本文件第 10 节 |
| 条件计划 51–53（文件开头的注） | 随上表条件计划的那一行 |

DC 计划里另一些"截断"说的是"被上限截断"（328、772、1277–1303、1481、1883、1934–1971），不动；1629 与第 4A 节的其余各处已由结束计划取代。

## 15. 没有定的，等别处定的

1. 第 7 节第 4 项的候选的筛。仍没有定，归 concept B1；第一版的"留"不丢 fact，只是时间。
   取这个候选要丢掉作者 2026-11-30 13:35:23 UTC 批的文字留着的条，是对他批过的设计的偏离，要他批【一个 Opus agent 2026-12-10 核出】。
   候选的理由只剩一部分：`b4373ba` 起含实例常量的带标记的条由闸照预测判，不再每次都化成 form。
2. `rewrites` 等式的左边：命令已有（`concept_instance … rewrites`），计划里还没写它许不许只有普通常量（第 7 节第 2 项的角落），许不许是一个项的 major parent 视图
   （第 6 节"base 事实不是激活列表里的一条"末尾的角落）。归 C 区与 E 区的设计。
   现状【作者 2026-12-10 16:24:22 UTC 交托的 Fable agent 核过，一个 Opus agent 复核；读 `bb9e52d`，没有跑；
   报告与核对在 `ai-artifacts/concept_B2_fable_decisions_2026-12-10/`（`older_open_items.md`，`checks/`），不提交】：
   - 命令今天不限制左边（`concept_instance.ML` 1388-1410 的 `read_rewrites` 判多余的与并着写的 concept fact）。
   - 左边只有普通常量：闸这一边的那种丢失自 `9a279bc` 起存回来了（`port/gate/REPORT.md`，concept B1 2026-12-04 跑的），不用为闸限制它。
   - 左边本身是一个项的 major parent 视图：留着的是第 6 节末的角落（`concept (f int.x)` 得不到；论证的，没有跑）。
     Fable agent 定的是接受，那不算作者的签收；它也不属于他 2026-12-10 16:59:38 UTC 说可以牺牲的那两类（`CONCEPT_AGENT_README.md` 第 3 节）。
     所以没有定：C 区与 E 区设计左边时要把它处理掉，或带着例子报他。
   - 时间上的一处后果【读 `concept_type.ML` 2662-2675】：selector Simpset 里有了一条左边以某个常量或视图为头的等式，
     `may_rewrite_at_head` 对这个类型上以它为头的每个项都答"可能"，闸在这些条上不再跳过。两种左边都如此。
3. 用户登记的 entailment（恰好是 `C ?S ⟹ D ?S` 的引理登记成"`C` entails `D`"）：怎样声明、怎样存、许成圈、哪些读者只读定义给出的 entailment、
   只在每个类型上都成立的才登记、声明实例时用经它们够得着的列表：在入口计划 3.5，哪些是作者定的、哪些是 concept B2 的做法，那里标着。
   声明实例之外的激活也用，每一处一样【作者 2026-12-10 07:52:00 UTC「我认为需要传导。…」，入口计划 3.5 记着这句话的两版】；它是"结论后面还有 concept extraction 要做时不走后向优化"
   那条规矩用在这种引理上（他 09:18:12 UTC「是」，入口计划 3.5 开头）；怎样判断、具体做什么的设计稿在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7，
   作者没有批。没有定的在入口计划 3.5"施工前还开着的"与"迭代小组留下的四件"两条（先带着变量算好与声明得晚时怎样补有了设计稿；证明里拒绝、文案用已有的，作者 2026-12-10 16:16:43 UTC 定了）。
   第一版没有用户登记的 entailment；它做出来时，"在一个 fact 上用一张列表"这一个函数要能再接上经它们够得着的列表里多出的条
   （`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 2、第 3 节，设计稿，作者没有批）。
4. 关于关系的引理、`[concept_extraction]` 的检查、simp 的前提只拆一次的缓存：出自合并小组的最终设计
   （`ai-artifacts/concept_relation_and_label_joint_2026-12-02/joint_final.md`，不提交）。现行的写在入口计划 3.6：
   检查的各条判法（照那份设计，concept B2 有改动，都标在那里）与文案草稿；作者 2026-12-02 定的查出之后怎么办（strict mode 与 flex mode）；
   关系之间的蕴含（`normal ?N ?G ⟹ subgroup ?N ?G` 这样的引理）证条件时是 simplifier 的事，包不为它加表。
   包不另存结论是关系的定理（入口计划 3.6 的同名一段）：那份设计里靠它的各处（`[concept_intro]` 收关系的结论、simproc、补全）都不做。
   concept 自己的 header 假设，包自己给它加一条 simp 规则 `C ?S ⟹ 假设 ≡ True`（作者 2026-12-03 在会话 concept B1 里定，范围与限度在同一段）。
   入口计划 3.6"没有定的"一列现在都定了或合上了。
   **一条 fact 拆过之后不再重拆：simp 的前提的缓存，要做**【作者的要求，2026-12-03 02:11:00 UTC：「已经被拆过的不会登记吗？为何会重复拆？／
   assume h 和 assume g 时不会登记"已经拆过了 h g" 了吗？甚至可以像 concept_fact 引擎那样登记拆了多深等等，于是 using h g 这里本来就不应该再被拆啊」；
   此前他 01:45:54、02:06:27、02:06:45、02:06:53 UTC：「具体数据给我看一下，我本以为这个会很有效的」「这命中率 38 次里 35 次 122 次里 93 次 这不是挺高的吗？」
   「而且时间节约的也不少呀」「为啥不做呢？」】。
   实现的状态【concept B1 2026-12-03】：照下面的终稿做了，已提交（`contrib/concept` `c4596d2`，2026-12-04；那张小表眼下是列表，见下面"眼下的偏离"）；
   缓存的六组测试与它的各套测试都过了；为缓存的测试写的十个变异没有跑（作者 2026-12-03 08:13:07 UTC：「变异检查现在不重要，可以先不跑」）。
   终稿列的测试里有四个不在 `Cache_Test.thy`（2026-12-03 代码评审的 T3-3）："登记随它所在的块结束而没有"与"fact 自己的条目到得了那次运行"
   由代码的形状保证，不另测；"前提不被它自己的条目改写掉"与"合取的每一部分各有自己的计数"只在原型上查过一次，concept B1 在主拷贝里补这两个测试。
   评审没有查出缓存的正确性问题；要改的是注释、两处重复的读取与命名（T3-1、T3-2、T3-4 到 T3-6）。
   - 现状与缺口。拆过的命题是登记的：证明的上下文里有一张"拆过的命题"的表，连同被上限拦下、以后接着做的工作；登记了的再来时跳过。
     缺口是两件事合起来的后果。`auto_concept_extraction` 默认关（入口计划 1.3），`assume`、`have` 时包不拆，所以那时没有登记。
     之后 `using h g by simp` 里 simp 把 `h`、`g` 假设成前提时才拆；这份登记写在这次调用自己的上下文里，而 tactic 只交回定理、改不了证明的上下文，
     调用一结束登记就丢了。下一步 `using h g by auto` 又拆一遍。
   - 不受这个缺口影响的：交给了包的 fact（选项开着、fact 上写了 `[extract_concepts]`、Minilang 的钩子）。
     它们在交的时候拆一遍、登记在证明的上下文里，之后作前提出现时被认出来跳过（量到 0.01 毫秒）。
     AoA 产出的证明要等 Minilang 的钩子做出来才属于这一种；钩子还没有做（条件计划第 8 节第 7 项），在那之前它们与手写的证明一样每步重拆。
   - 做法：simp 里拆一条前提的结果要活得过这次调用，同一条前提再来时取。它是"用到才拆、拆过登记、登记不丢"，与"默认不自动拆"配套。
     手写的证明也要用得上【作者 2026-12-03 02:46:31 UTC：「那为什么手写的证明这里无法用上缓存？」】。
     **设计小组的终稿**（concept B2 2026-12-03 起的小组：三份设计、一份合并稿、三份攻击、裁判；
     `ai-artifacts/concept_extraction_cell_design_2026-12-03/final.md`，不提交）。**头一问作者同意了（下面"作者定的"），它是这一处的设计。**
     终稿是论证的，没有跑；concept B1 的原型照它改过之后来验（下面"验"），对照的模式通过之后才进正式的代码【concept B2 对作者说的】。
     - 本质：选项关着时，一条 fact 进证明的上下文，钩子在它的命题之下留一个 `Lazy`（"登记了，还没拆"），什么都不算。
       第一次有 simp 把这个命题假设成前提时，处理器把它求出来：在 fact 进来时的那个上下文里，做处理器今天对这条前提做的那一份带 mask 的工作，只做一次。
       之后每次 simp 取到的是求过的值，并进自己的上下文，不再拆。
     - 登记：Pure 的 `Indexed_Facts` 的钩子（每个 `assume`、`have`、`obtain` 都经过），选项关着时在包的 `Proof_Data` 里按命题登记
       （命题照 simp 假设它的样子：`Thm.prop_of (Thm.forall_intr_vars th)`，不做 β-η 收缩），
       连同那一刻 theory 的阶段、`concept_extraction_limit_in_nested` 的值、trace 开没开。登记随它所在的块结束而没有；`using h` 再记一次时留着外面的那一份。
     - 值：照 simp 自己拆前提的做法算（`Thm.assume_hyps` 之后 `Simplifier.mksimps_context`）：HOL 的处理器先把合取等拆成几部分，
       每部分各经本包的处理器一次，各有自己的计数，后一部分看得见前一部分的结果。值是这份工作写进上下文部分的条目与"拆过的命题"的记录，
       都带着那条前提的 mask。查找表、claset、被拦下的工作它都不写（处理器今天也不写）。
       "拆了多深"就在记录里：每一部分是拆完了还是被上限拦下，连同上限。
     - 取用：只有处理器取，而且只在这些都成立时：给它的定理恰有一条假设，就是登记的那个命题；theory 的阶段、上限、trace 与登记时相同；
       simplifier 手里还没有假设下来的前提；没有步数或目标数的计数器开着。有一条不成立就照今天拆。
       值并进一次调用的数据时，用一张小表记着"并在哪一份数据上得到哪一份"（`Generation_Cache`，键是 theory 的阶段，数据按指针认），常见的情形是一次查表。
     - 交给了包的 fact（选项开着、`[extract_concepts]`、`extract_concepts`）在交的时候记成"已做"，处理器照今天跳过它。
       搜索不取登记：没有递进来、也没有交给包的 fact，搜索照今天看不见。method `concept_fact` 入口处对目标的前提做的那一遍不变。
     - 不要 Pure 的导出。要 extended_cong 的 `Generation_Cache`，与包里的一处挪动（`Goal_Count` 的异常声明挪到类型层）。
       **眼下的偏离**：concept 的 base 换到 extended_cong 之前，那张小表是一个同步的列表，只留最新的 16 次合并，代码里的注释写明它顶替 `Generation_Cache`；
       换了 base 改回去【作者 2026-12-04 13:19:12 UTC 对"现在换 base 还是以后换"：「现在还不能换到 extended cong，那边还有严重的性能问题」；
       用列表顶上是 concept B2 当时摆给他的另一条路，concept B1 做的；此前报给他的缓存的时间都是用这个列表量的】。
     - 与今天的结果只差一种：fact 进来之后那一步才加的东西，到不了它的拆。即那一步的 `simp add:` 规则（今天定 selector-normalized form 时读调用的 simpset）；
       `using [[…]]` 设的别的选项（上限与 trace 除外：设了这两个的那一步自己照今天拆）；证明里在 fact 进来之后才做的 `declare`、`note`。
     - 管不到的，都照今天拆：method 改写过的前提（靠定义展开的、蕴含式而前件在手上的、结构项被改写的；合取拆开的管得到）；
       `context … begin` 块的假设在块里第一条引理之后（theory 的阶段变了）；上限或 trace 与登记时不同的调用；
       simplifier 手里已有前提时后来的前提；计数器开着的单元里；method `concept_fact` 自己的那一遍；打开 concept 的块。
       method 改写过的前提有多常见【concept B1 2026-12-03 的两次运行，各一次，不提交】：run23 的五个证明块里一条也没有
       （`port/abuse/out/run112_share/`：到拆那一步的 1422 次全是原样递进来的前提；那些块的前提都是原子的，所以这不是对照）；
       对照 run122（照检查标的库）里这样拆一次 0.02 到 0.05 毫秒。
       带一条贵的 fact 的对照（`normal N G` 写成定义、蕴含式而前件在手上、结构项被改写三种；`out/run143_…`、`out/run145_…` 的 `Control2.out`，上限 100）：
       照检查标的库上，改写过的前提拆一次约 0.08 毫秒，终稿管不到的合起来每个证明块不到 1 毫秒；
       引理全标的库上，`normal N G` 拆一次 15 到 21 毫秒，改写过的同样贵（每块 131 到 192 毫秒），终稿在这些前提上什么都省不了，每步每条约 16 毫秒；
       第一版原型的 cell 两种都命中（那些块从 160 到 450 毫秒降到 40 到 80）。
       这种前提在实际的证明里多不多，只有 concept B1 此前读 HOL-Algebra 的估计：没有带 `∧` 或 `⟶` 的假设行，展开定义的 `unfolding` 约十处。
     - 作者定的（终稿 B 节的头一问）：选项关着时，包给每条进证明的 fact 留这样一个登记
       【已定：作者 2026-12-03 05:42:59 UTC，对"它碰你的一句话"一段：「同意此差别」】。
       问他时写明的：它与他 2026-11-30 15:11:51 UTC 对 concept B1 说的
       「…我总觉得我们在本来标准行为可用的时候改变了 Isar 默认行为，不是很好？」与入口计划 1.3 的"钩子什么都不做"不同；
       登记时什么都不拆、哪张表都不变，每条 fact 多花微秒级的工夫；结果与今天只差上面那一种；管不到的各种；另一种形状要改 Pure 两处。
     - 还要他批的一处文字：`concept_extraction_limit_in_nested` 的说明的末段，给他看过的"每次调用重拆"那一句对递进来的 fact 不再成立；
       草稿在终稿 Q2，等原型验过再给他。
       【了结：他 2026-12-03 07:38:36 UTC 把两个选项的说明交 concept B2 自定（须过校对），07:55:39 UTC 批了定稿，定稿里没有这一段（结束计划第 6 节第 3 项）。】
     - 验【终稿 A 节，十二项，各有它的运行】：concept B1 的原型（`port/abuse/make_lazy.py`）与终稿差四处：fact 要经过钩子；键不做 β-η 收缩；
       值要带 mask、按部分算；去掉"接在上一条登记后面"的链与不带 mask 的装入。
       然后跑对照的模式：每次并入时也照今天算一遍，比条目、记录与每个目标的结果；钩子在选项关着时每条 fact 多花多少也在那里量。
       对照的模式跑过一次【concept B1 2026-12-03，照终稿改的拷贝 `port/abuse/concept_lazy2`，`out/run160_lazy2/`，五个证明块、两种库、两种递法，不提交】：
       - 每个目标的结果，今天的做法、终稿、对照三种模式下都相同。
       - 1422 次并入全都与今天的做法逐项相同（run168；并入时丢掉定理连同假设已在那一行里的备选，concept B2 定的）。
         此前不丢时 796 次逐项相同，626 次只差同一个带 mask 的备选多出现一次。丢重复的那一步量不出开销（每块并入合计 0.04 到 1.2 毫秒，两种一样）。
       - 每个证明块的时间，今天对终稿：照检查标的库 21 到 166 毫秒对 19 到 131；引理全标的库 350 到 4229 毫秒对 46 到 172。
       - 钩子的开销，选项关着，每记一条定理（run168，2000 条不含 concept 谓词的定理，七次的中位数）：今天不登记 6.5 到 6.9 微秒；
         照终稿原样登记 36 到 37 微秒，其中造键的 cterm 约 21、键本身约 5.5、"有没有可拆的"那个判断 0.6 到 0.7。
         改两处之后 7.7 到 8.5 微秒，即比今天多 1 到 2 微秒：cterm 挪进 `Lazy` 里造；没有可拆的定理不登记【后一处 concept B2 定，终稿把它留给设计的主人】。
         那个判断与交给包时用的是同一个函数（`with_work`）。
         concept fact 上（run172，`group (F i)` 这样不带 schematic 变量的，那次机器上别的任务在跑）：今天 6.9 到 8.0 微秒，照终稿原样 19.3 到 19.6，
         改两处之后 9.9 到 11.5，即比今天多约 3 微秒。
       - selector Simpset 的运行（run169，`out/run169_sel/`）：五个块的每个目标各经 `selector_simp_tac` 与 `selector_simplify`，每种库 188 个结果，
         三种模式下全相同。原因不是计数器：selector Simpset 里"在给东西定 form"的标志开着，处理器走的是只放前提、不拆的那一支，根本不查登记。
         所以 selector Simpset 的运行碰不到这个设计；concept B1 此前补的那一处顾虑不成立。
       - 终稿 A 节第 8 项的那个真的 Isar 块跑过了【concept B1 2026-12-03，`port/abuse/blocks_lazy2_isar`，`out/run195_isar/`，不提交；
         它的原话存在 `ai-artifacts/concept_extraction_cell_design_2026-12-03/isar_block_run_by_concept_B1.md`】：十三步，每一步在今天的做法、终稿、
         对照三种模式下的记录相同；对照的模式里 10 次并入全与今天的做法相同。终稿的计数：25 次登记，6 次被迫算出，10 次从备忘并入；
         照今天的做法走的：上限或 trace 不同 1 次（`using [[concept_extraction_limit_in_nested = 300]]` 那一步，守卫起了作用），已处理 1，
         simplifier 手里已有前提 1，没有登记 1，另有 4 次照今天拆。时间：算出 1.2 到 1.5 毫秒，钩子 0.2 到 0.3，取用合计 0.02。
         这个块的两处限度：十三步里六步在三种模式下都没有证出（今天就证不出），所以"结果相同"在证得出的步上只有七步；
         Isar 把它记录用的 method 每步调了三次、只有末一次带结果：头两次是 Isabelle 自己为了封闭 method 的源文本在一个假的状态上跑的
         （`Method.method_closure`，`Pure/Isar/method.ML`；`by` 的一步有两处这样调），不在那一步的目标上，所以缓存没有在同一步上被碰两次
         【concept B1 读 Isabelle 的代码查到的】。
         进不进主拷贝等作者答两件：上限不同时从头拆（下面；他 07:33:47 UTC 接受了）与选项说明的末段（他 07:55:39 UTC 批的定稿里没有这一段，了结）。
       concept B1 对着代码读过终稿，没有找到破绽【2026-12-03，读的，没有跑】：`using h g by simp` 里两条前提到处理器时 simplifier 手里都还没有前提；
       两条的值并在一起各出现一次，不重复；HOL 的处理器拆出的每一部分都仍以那条前提为假设。
       它补的一处，终稿没有写：selector Simpset 带着同一个处理器，它的一次运行若假设了那条前提，并进来的值是用证明的 simpset 的 HOL 处理器拆的，
       各部分可能与那次运行今天自己拆出的不同。仍然成立（mask 保证那条前提在场），但不是"今天的那一份工作"；对照的模式要包括这样一次运行。
     时机：不等新类型层、reasoner、搜索的协同提交，在 concept B1 的移植上做；归 concept B1。
   - "接着上次被拦下的地方往下拆"终稿不做【concept B2 的提议；作者 2026-12-03 07:33:47 UTC 在会话 concept B2 里，
     对"缓存：上限变了就从头拆、不接着拆"：「能接受」。给他讲的时候写明了它比他 02:11:00 UTC 说的"登记拆了多深"窄，只在一个证明的两步之间改上限或 trace 时有差别】：今天拆 simp 的前提的调用都不接着做被拦下的工作
     （带 mask 的调用的规矩），终稿不改这一条。上限与登记时不同的调用自己照今天从头拆，结果不存。
     它只在一个证明的两步之间把上限调大时才有差别；那时从头拆是对的，只是多花一遍的时间。
     要更深的结果留下来，把 fact 交给包（`note h [extract_concepts]`，照 `concept_extraction_limit`），之后处理器跳过它。
   - 此前的两种形状，终稿都不取：方案评审的裁决定的 cell（2026-12-02，`ai-artifacts/concept_extraction_cell_review_2026-12-02/ruling.md`，不提交；
     它管得到 method 改写过的前提，但要 Pure 里两处导出与一把手工维护的键，`simp add:` 或换一个选项就不命中）；
     simp 头一回假设一条 fact 时照"交给包"的样子登记（结果是在那次调用的 simpset 里算的，tactic 写不进证明的上下文）。
   - 已知的一处风险：证明里的声明若只改了用户自己的 simproc 读的数据，存下的结果可能是旧的。
     照他 2026-11-28 12:39 UTC 对搜索的缓存说的办（「…如果会变，用户要自己承担不稳定的风险。」）【用在这里是 concept B2 的读法，对他说了】。
   - 量到的【concept B1 的几次运行，都在取消 record extension 的移植上，cpu 时间，不提交，concept B2 读的原始输出；
     目录 `ai-artifacts/concept_B_prototype/port/abuse/out/`：`run23_cell`（缓存关与开的对比，第一版原型，每格两次）、
     `run45_blocks_newest`（不开缓存，三轮）、`run43_E` 与 `run46_E`（照裁决改过的原型，只量裁决点名的几处）】：
     - 手写的证明、每步用 `using` 递 fact：命中率高，与库怎么标无关。`chinese remainder` 一块（40 次，上限 100）：
       每步递它要的 fact 时 38 次里 35 次，每步递全部 fact 时 122 次里 93 次。缓存把拆前提的那一段砍掉约九成，两种库上都是。
     - 引理全标 `[concept_extraction]` 的库上，那一段占全部时间的八成五到九成九：十个证明块、两种上限下，总时间缩到原来的 1/18 到 1/4.5
       （同一块，上限 100：592 到 657 毫秒降到 116 到 131；上限 300：2788 到 3269 降到 368 到 389）。
     - 照检查标的库上，那一段占百分之三到十八：同一块 63 到 67 毫秒降到 54 到 61，其中拆前提的那一段 5.3 到 5.8 降到 0.6 到 0.8；
       有几块的差别在两次运行的波动之内。
     - 一次 method 调用之内几乎没有可省的（一次 `auto` 里面新生出来的前提、method 自己插进目标的库引理、带条件的 `function` 的 `lexicographic_order`）：
       同一条前提在一次调用里出现两次时才命中一次（`run46_E` 的一例：处理器 0.18 毫秒降到 0.11）；
       拆一次 0.07 到 0.15 毫秒，一次 method 调用本身 0.5 到 1.5 毫秒。
     - 一个 concept 的激活列表里有 144 条不带标记时，拆一次 1.1 到 2.0 毫秒，是一次 method 调用的大半；
       同一个目标上换着 method 重试、缓存留着时，5.1 到 6.4 毫秒降到 1.9 到 2.7。144 项都带标记时拆一次 0.05 毫秒。
     - 把 fact 交给包一次的写法（同一块，上限 100）：全标的库 340 到 355 毫秒，其中交的那一次 310 到 324；
       照检查标的库 31 到 53 毫秒，其中交的那一次 0.7 到 1.3。同一块不开缓存、每步递它要的 fact：全标的库 588 到 658 毫秒，照检查标的库 37 到 82。
     - 每次命中都重算一遍来对照的模式没有查出不一致（裁决改过的原型；它的键里没有放这次调用的 simpset 与选项表，测的时候没有设过选项）。
   - 打开 concept 的块（每写一条 `lemma (in C)` 重做的那一遍）：终稿的机制管不到它。每条 `lemma (in C)` 从 theory 起建一个新的上下文，
     块的假设在那里是交给包的，从不"还没拆"，引理之间什么都不留下。没有定；终稿的建议【它的第 7 节】是两种补法都不做
     （theory 层的缓存要一把手工维护的键，省下的是 0.2 毫秒；在声明处把打开的结果存下是一种新的"存下的会过时"，要作者定），
     只从根上去掉 1.36 毫秒的那一种，照下一条 concept B1 的方向。`context C begin … end` 里的引理是不是每条重做，没有查。
     量到的【`out/run43_E`，11 次的中位数】：`group` 0.23 毫秒，`ring_ideal` 0.20，144 项带标记的 0.20，144 项不带标记的 1.36。
     现状【同一个 Fable agent 定，一个 Opus agent 复核数字】：两种补法都不做，留着今天的行为（每条 `lemma (in C)` 约 0.2 毫秒），告诉作者；
     这是留着已有的开销，不是新的代价。1.36 毫秒那一种由 item rule 去掉了【论证的，没有在打开块上重量】：不带标记的条现在有自己的 item rule，
     变量上被快的那一步跳过（证明里交一条 `oct` 的 fact 从 2840.9 降到 311.5 微秒，`CONCEPT_ITEM_RULES_PLAN.md` 第 6 节）。
   - 留下的一个方向【concept B1 提，没有设计】：不带标记的条很多的 concept（假设写在函数字段上的），能不能认出其中"本来就给了的"条、像带标记的条一样过闸。
     item rule 做的就是这件事（上一条）。
5. （了结）闸的第二个条件要的那一问：`has_node_equation` 已实现（`concept_type.ML`，`c4596d2`）；闸的第二个条件后来由预测取代（`9a279bc`）。
6. Sledgehammer trigger 取哪些条目与祖先（B 区计划 7.1，1115–1122，说的是沿 major 链在同一个结构项上试祖先）：trigger 没有实现，concept B1 写它时定。
7. （了结）声明时的判断（旧搜索计划 2.3）：已实现，`18b0ccf`（`stored_safety` 现在就是这个判断）；跨视图的读法见第 2 节。
8. 打标记规则的收紧定了【concept B2 定，作者 2026-12-03 06:55:21 UTC 交它定：「你自决」】（第 7 节"打标记"）：给出规则前提的那另一条也得只带前提 `C ?S`。本文件第 2、7 节、DC 计划 2.3、
   设计 2.3 与 5.13（concept 0）都已照改；concept B1 的移植里也已改，列表测试的预期输出没有变，撤掉收紧的变异被抓到【concept B1 报】。
9. 等新类型层上跑过之后要问作者的一问（合并小组留下的，`joint_final.md` 第 11 节"after R4"）：登记一条规则时，要不要不存"某个前提里有结论没有的变量"的条目
   （`rhom ?R ?S ?f ⟹ group (ring.add ?R)`）。它会改他 2026-11-27 的「登记时全存」（04:06）与入口计划记的 05:05「我建议不丢弃。这样的条目要留着」、
   05:13「赞同"各处都不筛"，因为各处必须一样」。小组的建议：那次运行显示这种条目在它的键上的目标处总是失败才答"是"。
   **跑过了，这一问不用问他，条目照存**【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/item34/Item34.thy`，不提交】：
   `assume "⋀i. i ∈ I ⟹ sbg (F i) K"` 与 extraction rule `sbg H K ⟹ group K` 存下 `?i ∈ I ⟹ group K`；
   手上有 `j ∈ I` 时 `group K` 由 `concept_fact` 与 `simp` 都证出（查找从 fact 实例化变量）；没有时 `concept_fact` 留下子目标 `?i ∈ I`。
   所以这种条目并不总是失败。

## 16. 代码的状态与次序

- **实现已提交**：`contrib/concept` `c4596d2`（2026-12-04，concept B1 提交并推送；作者同日 14:28:48 UTC 批准，入口计划第 5 节"2026-12-04 的落地"）。
  此前的 HEAD 是带 record extension 的代码。
- concept B1 的移植 `ai-artifacts/concept_B_prototype/port/`（不提交）在本文件经过评审之后照它写了 `concept_reasoner.ML`，接在 concept A1 的新类型层的文件上，
  配了测试（`lists/`），看过的输出固定成了预期【concept B1 2026-12-02 报；本会话只读到这个目录、第 9 节那句文案在代码与预期输出里、下面第三项在代码里】。
  它经过了代码评审，裁决是"改完即通过"（`ai-artifacts/concept_B_port_review_2026-12-02/ruling.md`，不提交）；所列的改动都在移植里、不改设计
  【concept B1 2026-12-02 报；本会话只读到裁决的结论一句】。
  2026-12-03 又有四次代码评审（裁决在 `ai-artifacts/concept_B_code_review_2026-12-03b/`、`concept_B_code_review_2026-12-03c/`、`concept_B_code_review_2026-12-03d/`，不提交）；
  最后一次判为所列改动做完即适合提交，改动都做了，各套测试在提交的那份字节上通过【concept B1、concept A1、concept C 各自报的】。
- 移植里在【实现】下作的选择【concept B1 报；随代码评审定】：
  - 头是 schematic 变量的条目在放进表的那一处就挡掉，所以 schematic 键下面没有条目，取条目只查目标自己的键；第 4 节的三种键里，目标仍有 schematic 键，只是它下面是空的。
  - 补强的每个输出带着"它是不是 base 事实"。
  - 代码里的 `site`（一次 assumption destruction 是在哪里做的）添一个值 `Activation_List`：声明 concept 时算激活列表的那次遍历，列表里的条全放，不过闸，不换掉任何一条。
  - 一张列表里的条按结构项的大小排序。
- 移植时查出的今天代码里的一处【concept B1 读代码，没有试过看不看得出】：`base_thm`（261）里 `thm RS … |> of_thm …`，`RS` 的优先级比 `|>` 低，
  化成 selector-normalized form 的是规则 `C ?S ⟹ concept ?S`、不是结果；在新设计里 `parts` 拿它去匹配 destruction lemma 的前提时头上会留着视图。移植时改。
- 次序【设计第 7 节】：计划（本文件、搜索计划、类型层计划）先经评审；然后一次协同的改动：类型层（concept A1），`concept_reasoner.ML`（concept B1），搜索（concept A1），用 `C_scheme` 写的测试 theory。
  类型层由 concept A1 写【作者 2026-12-02 07:02:36 UTC 在它的会话里：「类型层由谁你来写」】。

## 17. 测试

concept B1 的表的测试与别的测试今天是用 `C_scheme` 写的，随代码一起改写。**每个用例附它要抓的变异，变异作用在测试本身上。** 新设计要添的用例：
- "先登记视图上的规则，再算列表"这个次序（第 5 节）：规则先进表之后，算列表的遍历自己的 fact 不被挡成"不是新的"。
- 跨 major parent 视图的 header 假设的规则的三种标记，各一个 concept：`ocg`（拥有类型，系统标安全）、`cring`（同 `[concept_intro!]`）、
  再加一条别的假设的（不安全）；第二种标记的判法另用 `cring` 之上的 `cring_ext`（第 5 节）。
- base 事实，在条目的层面上：带前提的带着前提存、标不安全；不带前提的沿用条目的标记；登记一条视图的规则时 schematic 键下什么都不放（第 6 节）。
  排序上的例子（`P a ∨ Q a`）归搜索计划测。
- base 事实不是激活列表里的一条（第 6 节）：header 自己陈述的 `concept (X.f 𝒮)` 是，`strengthened` 为别的条目做出的不是。
- 补强：改写之后的补强测试（`mon (grp.mon (fam.grp A B))` 上，带与不带 `!`）钉住"沿 parent 边换掉原来那条"。
- 谓词 `concept` 的 selector-normalized form：`concept (ring.monoid int.ring)` 的 form 是 `concept int.ring`；变异"只在 selector Simpset 之后去掉视图"给出的是 `concept int.monoid`。
- 闸的第二个条件：`assume "comm_group (group_hom.GA h)"` 存下被挪动的条，`comm_group (ring.add (X.R s))` 同样；变异是"只读 `t` 的头"。
- 正在声明的 concept 的节点的等式先于算列表进 selector Simpset（第 7 节"次序"）：由 `assume "group_hom h"` 什么都不存看出来。
- `on_own_variable` 在 `monoid (group.monoid ?S)` 上：那个节点照常激活（第 8 节）。
- 第 9 节新的拒绝：测试断言被拒绝，并钉住文案（作者 2026-12-02 12:09:48 UTC 批了，第 9 节）。
- 激活口子的裁决（`ai-artifacts/concept_view_facts_gap_report_2026-11-30.md`）第 6 节的 19 个测试。
