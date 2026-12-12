# concept 设计计划，C 区：实例【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_C_INSTANCE.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

本文件记 C 区的设计：实例的声明（`concept_instance`）、family、命名、用已有实例给出一部分字段。它由冻结的主计划 `CONCEPT_UNARY_PLAN.md` 拆出，节号沿用主计划的，所以在一个文件里不连续；别的节在哪个文件，查 `CONCEPT_PLAN_INDEX.md` 开头的表。

- 本文件照取消 record extension 的设计写（`CONCEPT_NO_EXTENSION_PLAN.md`，下文叫"类型设计"；2026-12-02 经方案评审通过）。
  拥有自己类型的 concept（存新叶子的、没有 major parent 的、写了 `(no_type_reuse)` 的）各有自己的类型，没有 `more` 槽、没有 `_scheme`、没有截断；major parent 经视图到达，视图常量用 parent 的名字（`group.monoid :: 'a group ⇒ 'a monoid`）。
  不拥有类型、与 major parent 共用类型的是 refinement（类型设计第 0 节）。
- 本文件照专题计划 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md`（下文叫"major 链名字计划"）写：`where` 左边用节点 major 链上 concept 的名字指节点里那个 concept 那部分，取代原来的 `super`；命名规则 R1 至 R5；`concept (no_type_reuse)`
  【已定，作者 2026-12-09 在 concept E 的会话里定，14:29:47 UTC 令各区照它改计划，concept C 在它的转录里核过】。
  `P = t` 的词义照类型设计第 0 节（如群的节点上 `monoid = t`）；"路径只沿 major 链走的子句"指路径的每一段都是这样的名字的子句，`P = t` 与 `group.monoid = t` 都是（major 链名字计划第 3 节第 3 条）。
  代码已改用名字（contrib/concept `7c30518`），`super` 不再认，写了报"has no component named "super""；本文件引的 12-09 以前的实测结果是用 `super` 写着测的，换成名字意思不变。
- 每条标 **【已定】**（作者已批，后面引他的原话）或 **【concept C 定】**（作者授权之下由本会话定，后面引授权的原话）。"作者"指项目所有者。时刻都是 UTC。词义以 `CONCEPT_PLAN_INDEX.md` 第 0 节的术语表与类型设计第 0 节为准。
- 标"作者 2026-11-22 06:59 UTC 授权"的各条出自他那天的话：「我的时间不多了，可能得麻烦你进行更多的设计，希望你好好表现。你可以随时 run Opus agent team 来讨论
  1-17 按你建议来，建议单独 run Opus agent team 讨论，讨论后自主决定。我的意思是每个问题开一个 agent team」。
  照它办的每一条都经过一个 Opus 讨论小组，之后由 concept C 定；凡偏离他此前原话的地方，各条里写明，并已报他。
- 文中的"分册"指 `CONCEPT_INSTANCE_CONTEXT_PLAN.md`（实例作为上下文、`if` 子句的展开、结构项作命题），它的第 1、3 节属 C 区，第 2 节属 B 区。"WHERE 计划"指 `CONCEPT_INSTANCE_WHERE_PLAN.md`。
- 本文件只写现行的设计、没有定的问题与作者的决定。怎样走到这里的经过在讨论记录 `ai-artifacts/concept_unary_C_probes/ancestor_constants_discussion_2026-11-21.md`（不提交）；
  2026-12-02 重写之前的全文留在同一目录的 `CONCEPT_C_INSTANCE_PLAN_before_no_extension_2026-12-02.md`（不提交）。
- **parent 与字段两个词**【已定，作者 2026-11-23 10:03 UTC 对 concept A1；全文在公共文件第 0 节表前"parent 与字段（field）两个词的分工"】：
  parent 只指 major parent；header 里带名字的项一律叫字段，其中类型是 concept 的那一种写成"类型是 concept 的字段"。"视图"是内部的词，用户可见的文字里不出现。
  `ordered_group ?S ⟹ order (ordered_group.ord ?S)` 叫字段 ord 的规则【作者 2026-11-23 11:17 UTC 对 concept A1：「赞同叫"字段 ord 的规则"」】；
  parent rule 只指 major parent 的那条，如 `ordered_group ?S ⟹ group (ordered_group.group ?S)`。
- **实现由谁写**【已定，作者 2026-11-21 02:23 UTC 对 concept A1：「批准此分工」】：concept C 写 `concept_instance` 命令的流程，声明时调用 B 区做成函数的激活与"声明时的判断"（5.1）；
  intro table、搜索与 `concept_fact` 归 B 区与 concept A1；类型层归 concept A1。
  命令的代码在 `contrib/concept/concept_instance.ML`；测试在 `contrib/concept/tests/Instance/`（session `Concept_Instance_Test`，构建时加 `-d contrib/concept/tests`）。
- dot 访问（`G.sub H`）原型阶段不启用，设计不变【作者 2026-11-22 07:50 UTC 在 concept D 的会话里：「确认不启用，但让它跑完，通知 agent concept A B C」】。
  本文件里用点号写的例子说的是设计；原型与测试里写成 `group.sub G H`。

---

## 3. parent 模型（本文件只收 3.6，其余在 A 区的文件）

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 351–375 行 -->
### 3.6 实例的类型、体内实例的名字、叠在祖先的实例上建

- **实例的类型就是它所声明的 concept 的类型**（类型设计 2.1）。没有 `more` 槽，所以实例的 `where` 里没有 `more = …` 这一项，宿主的结构项比实例所声明的 concept 多出来的字段不带到实例上。
  `group.sub :: 'a group ⇒ 'a set ⇒ 'a group`：在有序群 `O` 上写 `O.sub H`，读成 `group.sub (ordered_group.group O) H`，结果是一个群，没有序。
  有序群的子结构要有序，就在 `ordered_group` 体内另声明一个实例（本节末条的 `subog`）。
- **`if` 子句与 `for` 子句里的 concept 参数照写的类型读**。`if G: "'a group"` 或 `for G :: "'a group"`：参数是一个群。
  要把一个后代类型的结构项（有序群）交给它，交的是那个结构项的视图 `ordered_group.group O`；读取时由 D 区的那一步补上（类型设计 5.4）。
- **体内实例的名字是宿主 concept 的表里的一个名字；同一个类型上，一个名字只有一个意思**
  【已定。"常量覆盖必须接受"：作者 2026-11-22 09:11 至 09:14 UTC。它在共用一个类型的 concept 之间由"同一个类型上只有一个意思"取代：
  作者 2026-11-27 08:32:51 UTC 对 concept D「确认采纳"同一个 record 类型上，符号与短名必须一致"」，2026-11-30 10:25:35 UTC「或者是改成在同一个 concept 内可覆盖，之外就不能覆盖（此时报错）只能新增？」；
  这两句在 concept D 的会话里，concept C 在它的转录里核过。
  规则写在 D 区文件 `CONCEPT_D_NOTATION_PLAN.md` 6.10、6.16 与 6.3.3，以那里为准，本条只记落在体内实例上的几点】。
  作者 2026-11-22 的话在覆盖的一方拥有自己的类型时照旧成立：「我认为常量覆盖是必须被接受的。至于具体如何接受，你可以 run Opus agent team 去讨论」；
  「先 definition (in comm_monoid) finprod，后 definition (in group) finprod 这是太正常了，必须被接受」；
  「我建议就直接接受常量覆盖的后果，不报错，可以覆盖祖先的，也可以定义后被后代覆盖」。
  对"以前写好的 lemma 一个字没改，重新检查时意思变了，没有任何报错"，他说：「这是自然的」。
  "名字按名字盖"的语义，他 2026-11-22 14:40 UTC 在 concept D 那边：「现在是覆盖语义吗？」「好的，赞同覆盖语义」。
  - 拥有自己类型的 concept 体内的实例名，可以与上面的类型来的名字相同：它盖住那个名字，只对它自己的类型生效，两条声明谁先谁后都一样。
  - refinement（如 comm_group）体内的实例名只能是新的名字：这个名字在它的类型上已有意思时，这条 `concept_instance` 被拒绝。
    例：group 有 `sub` 时，`concept_instance (in comm_group) sub …` 被拒绝。
  - 一个名字在某个结构项上指哪一个，由标记、所在的块与结构项的类型定，不看关于这个结构项的 fact（D 区文件 6.3.8、6.3.9）。
  - **声明体内实例时，命令调 D 区的"声明处的检查"**（D 区文件 6.16）：实例名这条绑定破坏上面的规则时，这条命令报错。报错的文案由 D 区拟，待作者批。
    状态：D 区的 notation 还没装进 session，命令今天不调这个检查（第 1 步与第 7 步写表之前的两处都是），等 D 区接上。
    另一种错照旧：同一个 concept 在同一个 theory 里把同一个名字声明两次（两处是同一个全名，Isabelle 自己拒绝）。
  - **命令在读入声明时、证明之前，调 A 区的三个名字检查**（规则与文案在 A 区文件 2.6、10.1，以那里为准）：
    不是 family 成员的实例（在 concept 里外都算），照写的名字是任何一个 concept 的名字时被拒绝，`(in comm_group) group`、`(in comm_group) monoid` 都是；
    family 成员不查，它写的是 family 的名字【作者 2026-12-06 10:06:03 UTC 对 concept A1「…哪怕 monoid 跟 comm_group 一点关系都没有也不准」，10:12:21 UTC 批文案并问「但这个仅针对于非 family 对吗？」，A1 答是】。
    体内实例的名字是宿主 concept 自己的 component（字段的 accessor、带 qualifier 的视图）、major parent 的视图或合成名时，报 A 区已批的常量重名那一句（`check_constant`）；
    后两种名字都是 concept 名，已先被上一条拦下，所以实际由这一句拦的是自己的 component（例：后来的 theory 里 `(in holder) part`，`part` 是 `holder` 带 qualifier 的视图）
    【作者 2026-12-06 12:27:06 UTC 对 concept A1「同意拦下，批准沿用那句文案」，concept C 在它的转录里核过】。
    体内实例的 fact `C.x` 与 concept 的声明造的 fact 同名时照 A7（`check_fact_name`）：同一个 theory 里，系统起的名字报 A7，用户写的名字（header 假设名）由 Isabelle 在存 fact 时报重复；
    后来的 theory 里 flex mode 报"hides the existing fact"那句 warning，strict mode 报错【作者 2026-12-06 10:00:33 UTC「这个很好，且在 strict 模式下要报错拒绝此命名」，10:12:21 UTC 批文案】。
    这几句话 concept C 在 concept A1 的转录里核过。先查名字是不是 concept 名，再查另两样。
    体内实例叫 `item_rules` 时，`check_fact_name` 报 A 区的保留名那一句，句末是 `a theorem`：每个 concept 都保留 fact 名 `C.item_rules`【Fable agent 受作者 2026-12-09 交托定，`concept_C_core/naming_system_rules_2026-12-09/item_rules_decision.md`】。
  - 不是这条命令自己写下的冲突，声明处与导入处都不拒绝，读到这个名字的地方才报歧义：
    经 major parent、header 的假设、视图、import 带进来的两个意思；theory 合并之后才出现的两个意思。只碰到一个意思的读法不受影响。
  - 被盖住的常量用长名写（`monoid.pow \<S> x n`）。
  - 例：monoid 体内有 `sub`，group 体内再声明 `sub`，接受；群上的 `sub` 是 `group.sub`，要 monoid 的那个写长名 `monoid.sub G H`。
  - 后代需要自己的实例的三种情形。一，结果要是后代的类型：`group.sub` 的结果是群，有序群的子结构要有序就得另有 `ordered_group` 体内的实例。
    二，后代要更多的条件和更强的宿主：假设 monoid 体内有子幺半群的实例，它不带 `inv_closed`，从 `monoid (monoid.sub (group.monoid G) H)` 出发 assumption destruction 拆出的宿主 fact 是 `monoid (group.monoid G)`、得不到 `group G`；ring 同理，还要 H 对加法和取负封闭。
    三，后代加的数据要随 carrier 变：拓扑群的 `opens` 在子群上应是子空间拓扑，照抄宿主的得到的不是拓扑群。
    这三种情形里的后代都拥有自己的类型，所以后代的这个实例可以与祖先的同名，也可以另起名字（`monoid.submonoid`、`group.subgroup`、`ring.subring`）。
  - 同一个 concept 在后来的 theory 里再声明同一个名字，新的取代旧的，连 `definition (in group) inv`（`inv` 是 group 自己的字段）也被接受，此后 `inv` 与 `group.inv` 指新的常量【作者 2026-11-22 12:53 UTC「4. 好」】。
    这说的是沿一条 theory 线。互不相干的两个 theory 各自取代一次时，合并之后两个都活着，用到这个名字时报歧义；之后再声明一次，取代这两个（标记计划 6.1"取代怎样记"）。
  - 常量覆盖只管 `definition` 与体内实例这类常量，不管字段【已定，作者 2026-11-23 12:11 UTC 对 concept A1：「赞同 A 区照旧不许同名」「字段不能放开」】：
    header 的字段照旧不许与继承来的字段、带名字的项同名（A 区 10.1）。
    字段与祖先体内的 `definition`、体内实例同名时不查、不报错，后代的字段盖住它：monoid 体内有 `definition double`，再写 `concept 'a group = "'a monoid" + double :: …` 通过
    【已定，作者 2026-12-01 08:06:44 UTC 对 concept C 的这个读法：「好，按你们建议来吧」】。
    它与上面的规则相合：加了新叶子的 concept 拥有自己的类型，可以盖住上面的类型来的名字。
- **叠在祖先的带参数实例上建：用 `P = t`，"分开写"**【已定，作者 2026-11-16「赞同采用"分开写"」】。例（右边的 `sub H` 要加引号：`where` 各项用空格分隔、不加引号的项只能是单个词；作者 2026-11-17「A9.3 对是的，必须加引号」）：

  ```
  concept_instance (in ordered_group) subog: ordered_group
    where group = "sub H"  ord.le = ord.le
    if subgroup: "sub H" and convex: "…"
    for H
  ```

  - `P = t` **只设置字段**【已定，作者 2026-11-16：「我感觉 `super = sub H` 只是单纯设置字段的语义」；2026-11-30 12:28:17 UTC：「确认 super = t 仍只设置字段，不要这个变体」，类型设计 5.3；
    原话里的 `super` 今天写成 major 链上的名字】：
    结果在 `P` 那个节点上的每个字段取 `t` 的；`P` 那部分以外的叶子照旧逐个写出（2.5）。
    `t` 的类型可以是那个节点的类型，也可以是 major 链上更靠后代的类型，类型层替用户套上视图（类型设计 2.6）。
    例子里的 `sub H` 写在 `ordered_group` 体内，读成 `group.sub (ordered_group.group \<S>) H`，类型正是 group 那个节点的类型 `'a group`。
  - 要带上 `t` 的条件，用户**显式**写一条 `if` 子句 `subgroup: "sub H"`（分册第 3 节：结构项写在命题位置读作 `group (sub H)`）；它照常进隐藏字段、照常被 assumption destruction 一路拆下去。
    新实例的隐藏字段是它自己的前提表里各条的合取（5.2"体内实例的宿主前提"），不沿用 `t` 的。
  - 不加 `extending` 这类子句，不另设 `self`，块自己的结构项就是 `\<S>`【作者 2026-11-16「赞同不另设 self，用 \<S>」】。
  - 新实例的群那一部分与 `t` 之间的等式由类型层给出、在 selector Simpset 里（类型设计 2.5、2.8 第 3 项）：
    `concept (subog H) ⟹ concept (sub H) ⟹ ordered_group.group (subog H) = sub H`（这里省去了宿主参数）。两边各带各的条件，因为 `P = t` 不带 `t` 的条件。
  - 实现上，用户写了 `P = t` 且上下文里有 `P t` 时，`P` 那一个节点的义务自动关掉（5.1 第 4、5 步）。
  - TAT 的使用说明要用例子提醒：只写 `where group = …` 不会带上 `t` 的条件【作者 2026-11-16，`CONCEPT_TAT_NOTES.md` 第 2 条】。
  - 这个例子不能改写成 `where subgroup: "sub H"`：`名字: "t"` 的 `t` 要给出新实例的全部字段，`sub H` 是群，没有序那一层，是类型错误（类型设计 5.9；WHERE 计划第 3 节）。

## 4. 隐藏字段与相等（本文件只收 4.3，其余在 A 区的文件）

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 493–510 行 -->
### 4.3 子结构

```
concept 'a group = … begin
  concept_instance sub: group
    where carrier = H  mult = mult  one = one  inv = inv
    if closed: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H" and one_in: "𝟭 ∈ H" and inv_closed: … and subset: "H ⊆ carrier"
    for H :: "'a set"
    ⟨证明：by … 或 proof … qed⟩
end
```

- `concept_instance` 只交证明目标、不带 `begin`（5.1）。关于子群的 lemma 写在 `context group.sub begin … end` 里，这个块要放在 `concept 'a group` 的块结束之后，concept 的块里不能再开有名字的块。
- 【已定】得到常量 `group.sub :: 'a group ⇒ 'a set ⇒ 'a group`，用法 `G.sub H`；intro rule `group G ⟹ closed ⟹ … ⟹ group (group.sub G H)`（在 intro table 里；`sub` 的条件都不是 concept fact，宿主前提留着，见 5.2"体内实例的宿主前提"）；
  裸名 fact `group.sub` 是它的 iff 形式（5.2）。
- 【已定，作者 2026-11-12】`group (group.sub G H)` 就是"H 是 G 的子群"的写法，不另造 predicate。它比 HOL-Algebra 的 `subgroup H G` 强，含 `group G`；要兼容名字时一行 `definition subgroup H G ≡ group (group.sub G H)`。
  关于子群的 lemma 导出的形式是 `concept (group.sub ?G ?H) ⟹ …`（实例上下文假设的是 `concept (\<S>.sub H)`，分册第 1 节）。
- `normal`、`ideal`、`quotient` 同样是宿主体内的带参数实例【作者 2026-11-12：「很明显 normal 应该是 concept_instance (in group) normal: group where ... for H」】。
- 子结构不跨类型：`group.sub` 只造群。每个要有自己的子结构的 concept 在自己体内声明实例（3.6）。通用关系 `sub C G G'` 随类型设计作废（类型设计 1.2）。

---

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 511–647 行 -->
## 5. 实例

### 5.1 命令

本节讲 C 区的命令。先说 `concept_instance` 是什么，再按它执行的先后讲它做的七步，最后是另外几条命令。每一步的细则在它指到的小节；本节只讲先后，以及各步之间怎样衔接。

- **`concept_instance` 是什么**【已定】：它定义一个实例的常量，证明这个实例满足它的 concept（连同用户写的 `rewrites` 等式），
  证完之后把这条 fact 绑在实例的裸名上（5.6）、把 `rewrites` 等式登记为 simp、登记 dot 访问。
  - 写法是 `concept_instance [(in C)] x: D [= 项] [where …] [rewrites …] [if …] [for …]`，后面接证明（5.2）。
  - `where` 给出的字段值不登记成等式；读字段的等式由 selector simproc 现场合成（5.2）。
  - 实例在 major 链各节点上的 fact（`monoid (ring.monoid int.ring)`）**不**静态绑名字，由 `concept_fact` 按需经视图的规则推出【作者 2026-11-11：不把所有 concept fact 绑进静态 fact 空间】。
  - 导入：不带参数的全局实例在证明结束时自动导入它的 concept 的规则（第 7 步）；带参数的实例不自动导入，由用户写 `import_concept`，体内实例都算带参数的
    【已定，作者 2026-11-22 11:59 UTC 对 concept E：「赞同视图和不带参数的全局实例，声明时自动做，不用再写命令」「赞同带参数的实例不自动，import_concept 只留给它们作显式开关」；
    规则在 E 区文件 `CONCEPT_E_IMPORT_PLAN.md` 5.3"导入处与触发"，以那里为准】。
    "带参数"按参数表判：参数表不空就是带参数的，`if x: "类型"` 引入的参数也算，不看写没写 `for`；体内实例恒算带参数的。
    带条件而不带参数的全局实例（如 `concept_instance f: field … if p: "prime (37::nat)"`）算不带参数的，自动导入；
    例外：带条件、而常量是多态的全局实例算带参数的，即使参数表是空的，不自动导入，用 `import_concept` 打开
    【两句都是 concept E 定的，后一句 2026-12-03，在作者给它的委托之下；E 区文件 5.3"导入处与触发"与"副本怎样做"，以那里为准】。
    判法：隐藏字段不是字面的 `True`（`Concept_Type.concept_holds` 给不出），并且常量的类型里有类型变量。例：`fin: "'a set monoid" … if f: "finite (UNIV :: 'a set)"`。
    原因：它的副本带着前提 `concept (fin :: ?'a set monoid)`，左边对得上任何类型，而这条前提又回到同样的目标上。不带条件的多态实例照旧自动导入，它的副本没有前提。
    它裸名上绑的是 iff，副本里的 concept 前提不能由它消掉：副本带着前提 `concept f`，给出导入处 concept fact 的定理是 `f.of_concept`（E 区文件 5.3"副本怎样做"）。
- **命令只交证明目标，不带 `begin`**【已定，作者 2026-11-18「C1 赞同评审建议」】。
  - `concept_instance` 和 `interpretation` 是同一类命令：自动的部分跑完后把剩下的子目标作为一个目标交给用户，用户用 `by …` 或 `proof … qed` 收尾，什么都不剩时写 `.`。
  - 原因：Isar 里一条命令要么交目标、要么开块。证明结束时回到命令之前的那一层（`Pure/Isar/toplevel.ML` 的 `end_proof`），无处再开块；
    先开块再证，块里还没有实例的 fact、iff、intro rule；concept 的块里更不能再开有名字的块（`begin_main_target` 只接受 theory 层）。
  - 实例上下文在命令结束之后用 `context C.x begin … end` 打开（分册第 1 节）；体内实例写在 concept 的块里时，要等那个块结束之后。
  - **不带 `(in …)` 的 `concept_instance` 不能写在实例上下文之内：报错**【已定，作者 2026-11-23 05:33 UTC：「赞同 报错并指路」；文案他随后定为只有一句，10.1】。
    命令只有两种落脚处：theory 层（得到全局实例），concept 的块里或带 `(in C)`（得到 `C` 的体内实例）。`context group.normal begin concept_instance quotient: … end` 这种写法报错。
    带 `(in …)` 的照 `命令 (in N) …` 已定的意思读：`(in group)` 写在 `context group.normal` 里，是先离开这个上下文、在 group 的块里跑这条命令，得到 group 的体内实例，命令里用不到实例上下文固定的变量；
    `(in group.normal)` 指的是实例上下文，同样报这一句（这两句是 concept C 由已定的规则推出的）。
    用户要的东西写在外面：宿主是外面那个实例的宿主 concept，上下文固定的变量成为 `for`，上下文假设的那条成为一条 `if`
    （`concept_instance (in group) quotient: … if normal: "normal N" for N`，得到 `group.quotient \<S> N`）。报错里不印这个改写。
    没有采用的另一种读法：把实例上下文当宿主，得到 `group.normal.quotient \<S> N`。那是一种新的实例（宿主是另一个实例，不是 concept），它的宿主前提、查找链、notation 与导入都要各区另定规则；同样的结构用上面的写法已经写得出来。现在报错，以后要放开不破坏已有的文本。
  - 关键字的种类原型里取 `thy_goal_defn`（前端的原型）。
- **`命令 (in N) …`，`N` 是实例的名字**【concept C 定，作者 2026-11-22 06:59 UTC 授权；他 13:33 UTC：「支持起来容易吗？容易的话我就赞同」，concept C 答容易】：
  它的意思就是 `context N begin 命令 … end`，`N` 的写法与 `context` 后面的相同（`group.sub`、`int.group`、不定义常量的 `int.comm_monoid`）；`lemma`、`definition`、`declare`、`notation` 等凡是能带 target 的命令都行。
  - `(in N)` 与 `context N begin` 在 Isabelle 里走同一处按名字找上下文的代码，认实例名的那个钩子收到的东西两种写法完全相同，所以 `context N begin` 能用之后它不需要另写代码（读源码的结论，没有运行过）。
    认实例名的钩子由 concept A1 登记一次，来问 C 区登记的函数。
  - 能写的地方与 Isabelle 对 locale 的 `(in L)` 相同：theory 层，以及有名字的块的最外一层；别处是 Isabelle 自己的报错。
  - `N` 是名字不是项，照 theory 层解析：在 group 的块里也写 `group.sub`，不写 `sub`。
  - 在块里用它时，Isabelle 的做法是先离开这个块、在 `N` 里跑完命令、再把块重新打开。重新打开之后，前面的命令只留在块里的数据就没有了：
    例如同一个块里前面定义的 `function`，后面不带参数的 `termination` 会拿到一个说任意结构项的目标，用户要写明是哪个函数。这是证不出的目标，不另报错。
- **命令是 VCG**【作者 2026-11-17「此处我们讨论的只是 VCG」】：它只负责生成证明义务交给用户，不考虑用户证不证得出；自动的部分全部跑完后，才把剩下的子目标一次交给用户。

**`concept_instance` 按先后做的七步。**

- **第 1 步：读入。**
  - 读名字、目标 concept `D`、`for` 变量、各条 `if` 子句、`= 项` 与 `where` 的各条子句（5.2、5.4、WHERE 计划）。`rewrites` 的等式这时不读，到第 3 步才读。
  - 名字在 family 里时，照 5.6"判断的先后"决定这条声明是定义常量、不定义常量、还是报错。
  - 体内实例的名字交给 D 区的"声明处的检查"（3.6"体内实例的名字是宿主 concept 的表里的一个名字"；D 区文件 6.16），它拒绝时在这一步报错，早于第 2 步。
  - 没写类型的参数连同 `where` 的各条一起推断（`inv = "group.inv G"` 给出 `G :: 'a group`）；family 的成员所接的成员只是其中一处用到参数的地方（类型设计 2.7）。
    `D` 只写名字、不写类型参数时，类型参数同样由这一次推断定（`zint: monoid where carrier = "UNIV :: int set" …` 得到 `int monoid`）。
    做法【concept A1 与 concept C 2026-12-02 约定，是两个会话之间的接口；2026-12-03 代码评审之后 concept C 改成下面这一条规则，concept A1 无异议，原型里已照此做并测过】。
    命令为类型做一次读入，分成"必须读得通的"与"可有可无的线索"两部分；类型定下之后才调定义实例的入口，子句由类型层照旧再读一遍，视图由它套，类型不符的报错（A4）也由它出，命令不替任何一项插视图。
    必须读得通的：`D` 的类型参数、各个 `for` 变量、各条 `if`，以及各个值照写的样子（`名字: "t"` 的项总要读；`where` 各条子句的值只在声明里有类型没写明时才读，都写明了时只有类型层读）。
    这一部分读不通，报的就是 Isabelle 自己的类型错误。一个值自己是某个 concept 的类型时，它被约束到"那个 concept 的类型、类型参数另取"。
    可有可无的线索：照下面的先后一条一条加进去，加了之后整个声明还读得通的才留下；被放下的那一条所说的错由类型层来报。
    1. `where` 的各条子句，照书写的先后：它的值是路径所期望的类型（类型层的 `Concept_Type.clause_type: theory -> parent -> (string * Position.T) list -> typ`，其中 `D` 的类型参数可以还是推断参数）。
       这一条不成立、而值是 major 链上更靠后代的 concept 的类型时，换成"值自己的 concept 在那个节点上的类型，就是路径所期望的类型"（`Concept_Type.part_type`）。
       例：`zp: pointed where monoid = zg  pt = "0"`，`zg` 是 `int group`；由 `zg` 的 monoid 那个节点得到 `int pointed`。
       两条子句各自成立、合在一起冲突时，后一条被放下，由类型层照 A4 报那个字段（`carrier = "UNIV :: int set"  mult = "(+) :: nat ⇒ nat ⇒ nat"` 报 `mult`），与类型写明时报的相同。
    2. family 的成员所接的 `a.P`：`a.P` 作用在本成员的各个参数上，类型是所接节点的类型；结构参数外面套的视图由读到这里得到的类型定（`G :: 'a group` 交给要 `'a monoid` 的 `a.P` 时套 `group.monoid`）。
       例：`concept_instance sub: group where inv = "group.inv G" if G: "'a group" for H`，`H` 的类型只能从 `sub.monoid (group.monoid G) H` 得到，是 `'a set`。
       这一条被放下时，由类型层报 10.1"family 里新成员与被沿用的成员类型对不上"那一句；这时本成员写的、路径只沿 major 链走的子句不再判（5.6"判断的先后"4b 之前的那一句）。
       接在成员上的声明里，这样的子句不参与这次读入：它或者什么都没说，或者是错（5.6"新成员自己写的、路径只沿 major 链走的子句给出了本 family 已有的节点"）。
    3. `others = t`（与 `= t`）的项、`名字: "t"` 的项：项是某个 concept 的类型时，`D` 的每个叶子字段与这种结构项上同一条路径的字段各给出一对"应当相同"的类型
       （类型层的 `Concept_Type.others_types: theory -> parent -> typ -> (typ * typ) list`），每一对单独算一条线索。
       它们排在所接的成员之后：成员沿用来的字段 `others` 并不补（WHERE 计划第 2 节第 5、7 项），所以 `t` 的类型与所接的成员不同、而 `t` 实际一个字段也补不上时，声明照样接受，`t` 等于没写。
  - `if K: "类型"` 带来的参数与某个 `for` 变量重名时，报的是 Isabelle 自己的 `Duplicate fixed variable(s)`，不另设文案【concept C 定，2026-12-02】。
  - `名字: "t"` 的 `t` 照用户写的样子读，不给它期望的类型（WHERE 计划第 3 节）。
  - 同一个字段经几条路给到时照 5.4"同一个字段经两条路给到时怎么比"比；字段没给全时报错（10.1）。
  - 体内实例：宿主前提是不是由用户写的条件推得出，在这一步的末尾判断（5.2"体内实例的宿主前提"）。它要先于第 2 步，因为隐藏字段里放不放宿主谓词由它定。
- **第 2 步：定义常量。**
  - 命令调类型层的入口（今天是 `Concept_Type.define_instance`；类型层重写之后以类型层计划为准）。常量叫什么、是哪一类、类型怎样定，见 5.2 与 5.6；family 的成员沿用所接成员那个节点的字段（5.6）。
  - 类型层在定义时交回本次实例自己的那条等式 `concept X = …`（`X` 是本次实例，4.1），第 3 步要用。
  - 新实例各节点的视图等式（节点有来源时"视图等于来源"，类型设计 2.5）从常量定义出来的那一刻起就在 selector Simpset 里：它们在新实例自己的证明义务里就要用。
  - family 里不带任何条件的 refinement 成员不定义常量（5.6"refinement 的成员定义什么"）。这一步对它只登记成员的名字；它在第 3 步、第 4 步（例子里"不定义常量的成员没有 `X`"一条）与第 7 步的不同之处写在各步里。
- **第 3 步：搭证义务的上下文，写出目标**【义务怎么证：已定，作者 2026-11-13】。
  - 上下文里固定 `for` 变量，把宿主的 fact `C \<S>`（体内实例才有）与实例的各条条件作为假设引入。
    条件指各条 `if` 子句，以及 `where 名字: "项"` 带来的那一条，后者排在各条 `if` 的前面（5.6"refinement 的成员定义什么"）。
    这些假设经 assumption destruction 进 intro table（分册第 2 节）。
    它们像 Isar 的 `assume` 引入的 fact 那样可以按命题取到（`by fact`、`‹命题›`），有名字的还可以按名字取【concept C 定，2026-12-02】；
    不定义常量的成员的那条假设 `concept (a.P 参数)`（下面）没有名字，用户在证明里要用它时只能这样取。
    拆它们时照证明里的规则：上限是配置项 `concept_extraction_limit`，默认 100（B 区的默认值，`concept_reasoner.ML` 里这个配置项的说明；作者 2026-11-23 05:27 UTC 起初建议 300），每条 fact 各有一个计数。
    声明实例时做的拆（第 7 步的激活）在 theory 层，同样到这个上限为止【作者 2026-11-29 06:21:29 UTC 对 concept B1，对"theory 层四处是否也用上限"：「按你建议来」】。
    两处撞上限时都出一行 warning，声明处每个声明至多一行；怎样数、文案、谁印，以 B 区 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2、4、7 节为准，命令不另拟文案。
    搜索的目标数上限 `concept_fact_goal_limit` 是另一个上限，碰到它的 warning 见第 5 步。
  - 它和实例上下文不是同一套假设：实例上下文至多假设一条，即 `concept (实例项)`，实例没有任何条件时不假设（分册第 1 节），而这里实例的 fact 正是要证的。
  - 用第 2 步交回的等式加这些假设得到 `concept X`，记进上下文，进 intro table 的上下文部分；这一步总能做成。这条等式不在 selector Simpset 里（4.1）。
  - `rewrites` 的等式在这个上下文里读（5.2）：这时常量已经有了，等式里可以写新实例自己。
  - **多余的 `rewrites` 等式：发 warning 并忽略**【已定的是"发 warning、忽略"与文案，作者 2026-11-30 10:44:45 UTC：「建议 The rewriting "Units int.ring = Units int.monoid" is redundant and thus ignored」「然后不报错，而是报警上述，然后直接忽略」；类型设计 5.12；文案在 10.1】。
    判法（类型设计 2.8、5.12）：等式两边头上那个常量的各个参数都用有上限的 selector Simpset 化过之后，左右两边是同一个项。它在这一步读等式时判，所以被忽略的等式没有证明义务。
    【concept C 定，类型设计 5.12】化参数时用的是本实例的视图等式在第 7 步存下时的那种形式：
    有蕴含交给类型层的来源（family 的成员、`名字: "t"`、体内实例的 `P = \<S>`、给 major 链节点的、实例的某条条件说了它的 concept 的参数，第 7 步）是只带 `concept X` 一个条件的形式（`concept X` 已在上下文里），
    别的来源（其余的 `P = t`、`others = t`、`= t`）是两边各带条件的形式；带 qualifier 的视图由参数给出时仍带 `concept K`（5.4 的 `id_hom`）；
    用的 selector Simpset 是加进本实例自己的 `rewrites` 等式之前的那个。这样判的结果与第 7 步存下的形式一致，一条等式多余与否只看 theory 与这一条等式自己。
    只带一个条件的形式在这一步怎样得到（蕴含要到第 7 步才证出、才交给类型层）【concept A1 与 concept C 2026-12-02 约定，是两个会话之间的接口；类型层计划 `CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md` 6.4 末条】：
    命令在读 `rewrites` 子句之前，把第 7 步要交的各条蕴含的命题交给类型层的一个入口（`Concept_Type.assume_implications: term list -> Proof.context -> Proof.context`）；
    类型层在这个证明上下文里把它们假设成定理，只当作这个实例的"实例成立则来源成立"用。
    这样得到的等式带着这些假设，只用来比较项，不存。交的命题与第 7 步证出、交给类型层的是同一张表，所以这一步假设的正是后来证出的。
    没有采用的另一种：在这个上下文里直接假设 `concept s`。它会把 `s` 自己的视图等式上的 `concept s` 条件也消掉，而第 7 步存下时不消，判多余用的形式就可能与存下的不一样。
    "忽略"的读法（concept 0 的，已向作者说明）：不登记为 simp，不进 `x.rewrites`；每条各发一条 warning，发在那条等式的位置上。用户给被忽略的等式起的名字也不绑【concept C 定】。
    例：family `int` 里 `int.ring` 接在 `int.monoid` 上，用户写 `rewrites "Units int.ring = Units int.monoid"`：左边读成 `monoid.Units (ring.monoid int.ring)`，参数化成 `int.monoid`，两边相同。
  - 命令陈述的命题通常是 `D X`，加上每条留下的 `rewrites` 等式的义务，形状是"实例的 concept fact ⟹ 等式"（5.3）。义务照用户写的样子陈述。义务列表按 aconv 去重【已定，作者 2026-11-14】。
  - **family 的成员所接的 `a.P` 带条件时，多陈述一条"祖先实例成立"**【concept C 定，2026-11-22；作者 16:11 UTC：「请你 run Opus agent team 讨论，然后自主设计决定」】。
    条件准确地说：新成员定义自己的常量，而它所接的 `a.P` 的隐藏字段不是 `True`，即 `a.P` 有 `if` 子句或 `名字: "项"` 带来的条件。
    记 `A` 为"祖先实例成立"，即 `P` 说在来源上的那句话，如 `monoid (sub.monoid (group.monoid G) H)`。这时命令依次陈述：`A ⟹ D X`；`A`；各条 `rewrites` 的义务。
    为什么要把 `A` 列为陈述：证明结束时 Isabelle 只把命令陈述过的命题交回来。`A` 的证明里有用户证的那几条 `a.P` 的条件，从 `D X` 推不回去；不把它列为陈述，第 7 步要交给类型层的那条蕴含就做不出来。
    自动的部分先把这几条陈述拆成各自的子目标（`Goal.conjunction_tac`），先后不变。用户看到的子目标与先后就是第 6 步说的：公理（各带前提 `A`），`a.P` 的条件，`rewrites` 的义务。
    `A` 始终是第一条陈述的 `⟹` 前提，不移进上下文。流程的细节在 5.6"命令怎么用它"。
  - 不定义常量的成员没有 `X`，这一步对它是：假设 `concept (a.P 参数)`（`a.P` 的隐藏字段是 `True` 时没有这条假设），目标是 `D (a.P 参数)` 加 `rewrites` 的义务；
    没有"本次实例自己的等式"，也不引入"祖先实例成立"（它已经在假设里）。规则在 5.6"refinement 的成员定义什么"。
  - 写了 `名字: "t"` 的实例，在进入阶段一之前先把目标里的新实例换成它的来源 `V t`（`V` 是类型层套上的那串 major 链视图，`t` 的类型正是所声明的类型时是空的；WHERE 计划第 3 节）；陈述了 `A` 时，换的是第一条陈述的结论。
    换用的等式在这一步是 `concept X ⟹ concept (V t) ⟹ X = V t`，两个条件都在义务的上下文里消掉：`concept X` 已记进上下文，`concept (V t)` 由假设着的那条 `名字` 条件推出。
    （只带 `concept X` 一个条件的形式要等第 7 步把蕴含交给类型层之后才有。）它只改写 `X` 出现的地方，不经 selector Simpset：`V t` 里面的视图照写的留着，顶上的目标才保住用户写出来的样子，阶段一问"有没有可用的规则"与阶段二都照那个样子去对（类型设计 1.20）。
    这条等式由类型层的一个入口交回（`Concept_Type.whole_equation: Proof.context -> term -> thm option`），family 内外是同一个入口（类型层计划 6.4；family 之外它就是同类型来源的 `X = s`）。
    family 的成员写了 `名字: "t"` 时照样换，来源仍是所接的成员；
    那时这条等式还要用到所接成员那个节点及以下各字段与 `t` 上同名字段相同的那几条定理：这些字段是沿用 `a.P` 的，定义时与 `t` 的比较过（5.4）。
    类型层在自己里面用这些定理证出等式，定理不交出来。写了几条 `名字: "t"` 时用第一条的项。
- **第 4 步：阶段一，照语法把目标拆开。** 这一阶段不用 `concept_fact` 去证义务本身，只有下面"顶上的目标取自同类型的来源"那一处例外。
  - **顶上的目标取自同类型的来源时，先试着由来源关掉它**【已定，作者 2026-12-06 10:17:00 UTC「建议你只改 concept_instance 的证明，而别动 concept_fact tactic」，
    10:18:45 UTC「我的意思是你先 run an Opus agent to verify the plan，若验证通过，我接受」；一个 Opus agent 核对为 SAFE；
    方案与核对在 `concept_C_core/discuss_stage_one_step_2026-12-06/`（不提交）】。
    - 什么时候试：新实例定义自己的常量、不是用 `名字: "t"` 声明的，类型层给出同类型来源的等式 `X = s`（下面"取自来源的那一部分"），并且 `D s` 有可用的规则（`has_applicable_rule ctxt [D X] (D s)` 为真）。
    - 试什么：由 `X = s` 造出 `D s ⟹ D X`（`X = s` 的条件 `concept X` 由上下文的 fact 消，`concept u` 由假设的 `D s` 给出，`u` 是 `s` 去掉 major parent 的视图），
      用它作用在顶上的目标（`D X`，或带着 `A` 的 `A ⟹ D X`）上，再用一次不带条件的 `concept_fact`（`conditions = false`）证 `D s`，必须一次证完。
      `concept_fact` 的代码不改，经它现有的接口调用；`warn_goal_limit` 照作者 2026-11-24 的决定开着，不带条件的搜索不出 warning，到上限时这一步就当没试。
    - 证不出：照下面的做法构造，与没有这一步时完全一样；这一步从不留下子目标，也不打印任何东西。
    - "有可用的规则"就是搜索在 `D s` 上能用的规则，`has_applicable_rule` 读的那一份：挂在 `s` 上的规则（`s` 自己的 fact 与规则、视图的规则等），
      加上用户登记的、关于任意结构的带条件的引理（`C ?S ⟹ … ⟹ D ?S`，intro table 里一个单独的键下的条目，contrib/concept `5ff5163`），哪些算与下面"其他 `obj`"一样（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.1 至 3.3）。
      refinement 的 parent rule（如 `acg ?S ⟹ comm_group ?S`）不算：它不在 intro table 里；
      refinement 只经 `s` 自己身上更强的 concept 的 fact 才算（有 `acg s` 时 `comm_group s` 有可用的规则）。所以没有用 `[concept_intro!]` 登记那种引理时，多数"把已有实例加强成更强的 concept"的声明不试这一步。
    - 结果（原型实测，2026-12-06，测试在 `Core_Test.thy`、`Core_Test2.thy`、`Core_Test_Reasoner.thy`）：
      什么都不留的：`zg3: group = zg`、`zm2: monoid = zg`、`copy: group = G if G: "'a group"`、`zcm: comm_monoid where monoid = m.monoid`、`zcm2: comm_monoid = m.monoid`、
      `cc: monoid = "capped 3"`（来源的规则的条件 `0 ≤ 3` 由化简器证掉）、`cm: monoid = "cond b"`（来源等式带前提 `concept (cond b)`）、体内的 `(in group) same': group = "\<S>"`。
      试了而证不出的：`cc2: monoid = "capq n"`（来源的规则的条件 `qcond n` 证不掉），照旧留 monoid 的五条公理。
      不试的：已声明 `acg` 之后 `zadd3: comm_group = zg`（`comm_group zg` 没有挂在 `zg` 上的规则），照旧留交换律；family 里的 `s: comm_group` 同样不试。
      时间（`concept_C_core/measure_time_2026-12-06/`，不提交；每种 41 次取中位数，有这一步与没有各跑两轮，机器负载约 2.8），"有这一步"与"没有"各两轮：
      `zz: group = zg`（成功）3.3 / 8.7 ms 与 6.6 / 4.3 ms；`zz: monoid = zg`（成功）3.1 / 5.3 ms 与 6.0 / 4.1 ms；`zz: comm_monoid where monoid = m.monoid`（成功）2.5 / 4.0 ms 与 3.2 / 3.1 ms；
      `zz: monoid = "capq n"`（试了而失败）5.0 / 4.6 ms 与 4.4 / 5.3 ms；已声明 `acg` 之后 `zz: comm_group = zg`（不试）6.2 / 6.4 ms 与 3.7 / 4.2 ms；
      `s: comm_group`（不试）23.8 / 24.3 ms 与 22.5 / 23.1 ms；逐个字段给值（不试）4.3 / 4.9 ms 与 4.3 / 4.6 ms。
      同一份代码两轮之间差到 5 ms；两个不试的情形代码完全相同，却在两轮里都慢约 2.4 ms 与 1.2 ms，所以这次测量分辨不出几 ms 的差别。在这个分辨率之内看不出这一步多花时间。
    - 它碰到作者的三句话，都不受影响：2026-11-13「我不赞同"递归之前先试一次 concept_fact"」：这一步试的是来源上的 `D s`，不是新实例自己，一个声明最多一次；
      2026-11-30 03:22:39 UTC 别名「要真的视作不同」：`X = s` 只在这条义务的证明里用，声明之后 simp 照旧不把 `X` 化成 `s`；
      2026-11-30 03:35:39 UTC「确认三问都不做」里"搜索不沿来源走"：这一步是命令做的，从 `s` 到 `X`、只在 `X` 自己的义务里做一次。
    - 一处新的写法差别（实测）：`(in group) same: group where monoid = \<S>  inv = "group.inv \<S>"` 单独写了字段，没有同类型来源，照旧留群的两条公理；`same': group = "\<S>"` 什么都不留。结果跟着写法走。
  - 做法：对目标 `D X` 作用 `D` 的 construction rule（7.3），再用 selector Simpset 改写一次，得到 `D` 自己的公理与若干条 concept 子目标 `P obj`。
    公理经 selector、映射、视图的等式改写成关于给出的字段值的语句。
    construction rule 的前提就是谓词定义的各条合取（类型设计 2.4）：major parent 的写在视图上（`monoid (group.monoid \<S>)`），带 qualifier 的视图的写在视图项上（`order (ordered_group.ord \<S>)`），
    refinement parent 与 header 里同类型的 `assumes "D \<S>"` 是裸的（`group \<S>`）；跨类型的 header 假设写在 major 链的视图上（`cring` 的 `comm_monoid (ring.monoid \<S>)`）：结构项是本次实例 `X` 时照下面"`X` 外面套着一串视图"处理；
    结构项不是 `X` 时（不定义常量的成员，写了 `名字: "t"` 换过之后）照"其他 `obj`"处理。
    第 3 步陈述了"祖先实例成立" `A` 时，阶段一做在第一条陈述 `A ⟹ D X` 的结论上，`A` 是它的前提；第二条陈述 `A` 不经阶段一，直接交阶段二（5.6"命令怎么用它"第 5 步）。
  - 对每条 concept 子目标 `P obj`，看 `obj` 是什么：
    - `obj` 是本次实例 `X` 外面套着一串视图（major 链的视图在内）：改写之后仍是这个形式就再对它作用 `P` 的 construction rule；变成了别的结构项，照下一种处理。
    - 其他 `obj`：按搜索计划有可用的规则就留给阶段二，没有就构造（搜索的入口 `Concept_Search.has_applicable_rule`：照写出来的样子对得上，或化成 selector-normalized form 之后对得上，`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 9 节）。
      intro table 那个单独的键下的引理（结论讲任意结构，`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.1 至 3.3，两种一样）只有用 `[concept_intro!]` 登记的才算可用的规则：
      `match_rule` 对得上、它的 concept 前提没有一条是正在构造的目标（下面一条），不做别的检查
      【作者 2026-12-06 13:34:09 UTC「都接受」（记录里的引理照"有规则可用就不拆"算）；2026-12-07 04:45:34 UTC「好的，赞同只考虑带 ! 的」、04:47:28 UTC「按你建议来」（两种都只认带 `!` 的）；
      别的检查不做，是 Fable agent 受托定的（那份计划 3.2、第 7 节第 22 项；作者 2026-12-09 02:44:34 UTC 交托：「这些问题全部交给一个或多个 Fable agent 去决策。不需要再知会我」）】。
      理由：义务原样留下时，用户拿到的是引理的条件，不是定义的公理；`!` 是用户声明这条规则等价，它留下的条件对他的结构一定成立。
      结论以常量开头的规则不受这一条影响，标没标 `!` 都照旧算。
      例：`fdc: domain ?R ⟹ finite (carrier ?R) ⟹ field ?R` 不是等价的，不带 `!` 登记，另一个结构上的义务 `field u` 照旧拆开。
      `cgI: group ?G ⟹ comm_monoid (group.monoid ?G) ⟹ comm_group ?G` 带 `!` 登记时，另一个结构上的每条义务 `comm_group u` 都原样留给阶段二。
      `declare cringI [concept_intro!]` 之后，义务 `cring u` 原样留给阶段二：阶段二在生效距离 0 上证得出它的两个部分时，用户拿到 `cringI` 的那一条左分配律，证不出时 `cring u` 原样留下；
      结论给出的较弱的 concept 上的义务也算有规则，如 `ring u` 也原样留给阶段二，用 `cringI` 证它要隔一层 concept，留条件的话生效距离不是 0，于是原样留下。
      `cringI` 不带 `!` 登记时照旧拆开。
      这几句都已实测（contrib/concept `2c17fd0`，`tests/Search/Arbitrary_Structure_Test.thy` 末节，经 `concept_instance` 命令）：
      `cring` 的两个部分证得出时只留左分配律（`k1`），证不出时 `cring` 原样留下（`k2`），较弱的 `ring` 原样留下（`k3`），`cgI` 带 `!` 时 `comm_group` 原样留下（`k4`），不带 `!` 时拆开（`kU`）。
      **规则的某条前提是阶段一此刻正在构造的目标时，这条规则不算可用**【concept C 定，2026-12-02，方案评审指出的缺陷；concept A1 同意并给入口：这一处的读法归它，作者 2026-11-20 17:16 UTC 的授权见下】。
      正在构造的目标指顶上的目标，以及从它到这条子目标一路上构造的各个目标。它是搜索里"规则的某条前提就是目标自己时不用这条规则"推到构造的路径上，只比项，不搜索。
      入口是 `has_applicable_rule: Proof.context -> term list -> term -> bool`，中间的参数是正在构造的目标的列表（形状 concept A1 定，随它重写搜索时加）；
      前提与这个列表里一项相同与否照搜索认目标的办法认（按 selector-normalized form）。selector-normalized form 不把 `X` 与它同类型的来源认成一个。
      所以有同类型来源 `s` 时，来源上的同一句话 `D s` 由命令照"其他 `obj`"判【concept C 定，2026-12-02，方案评审第二轮】：
      它自己没有可用的规则时（`has_applicable_rule ctxt [D X] (D s)` 为假），它算正在构造的目标，与 `D X` 一起放进这个列表；
      有可用的规则时不放，前提是 `D s` 的规则照常算可用，阶段二靠那条规则证 `D s`。`s` 指这条声明给出的那个来源，不是视图等式接着化到的更深的来源。
      有规则时先照上面"顶上的目标取自同类型的来源"试一次；证不出才构造 `D X`。
      例：family `int_add` 里只有 `int_add.group`，`concept_instance zg: group = int_add.group`。`group int_add.group` 是它自己的 fact，顶上的目标由它关掉，什么都不留。
      写成 `zg: group where g: "int_add.group"` 时顶上的目标换成 `group int_add.group`，同样什么都不留。`D s` 没有规则的例子是下面"几个例子"里的 `zadd`。
      为什么要它：跨 major parent 视图的 header 假设的规则与 major 链视图的规则都在 intro table 里（类型设计 1.11），它们的前提会是正在构造的目标。
      例：family `int` 里有 `int.ring`、没有 `int.monoid`，写 `concept_instance int: cring`（`cring = ring + assumes cm: "comm_monoid \<S>"`）。目标 `cring int.ring` 构造出 `comm_monoid (ring.monoid int.ring)`；
      它对得上 `cring ?S ⟹ comm_monoid (ring.monoid ?S)`，而这条规则的前提正是顶上的目标，不算；没有别的规则，构造，用户拿到交换律。不加这一条的话它被留给阶段二、失败，用户拿到的是这条 concept 目标。
      它只挡这一种：前提不在构造的路径上而证不出的规则照样算可用，子目标照旧留给阶段二、失败、原样留给用户（第 5 步，作者 2026-11-20 03:53 UTC 定的行为）。
      例：`ring` 的另一个 refinement 也假设了 `comm_monoid \<S>` 时，intro table 里另有一条对得上的规则；同类型来源上的 `D s` 有对得上的规则而证不出时也是这样。
      这是作者定的设计，不另加机制：有可用的规则就交 `concept_fact`，它证不出就把子目标留给用户
      【作者 2026-11-13 01:09:28 UTC「…而一旦有至少一个 intro rule 了，就会去作用 concept_fact. The concept_fact 又会在有多个不可比较的 intro rules 放弃，留给 the goal 给用户。」；
      00:43:07 UTC「若有失败的，则把 the subgoal 留在那里」；2026-12-09 作者重申，不再讨论：「这个是我们最初定下来的东西，你为什么又要拿出来讨论？」】。
      "有可用的规则"的读法是 concept A1 定的【作者 2026-11-20 17:16 UTC 对它：「concept_fact 的算法这边请你进行自主迭代设计，并自主启动评审」】。
      例：义务里出现 `comm_group int_add.group`，family 里有 `int_add.ocg`；`int_add.ocg` 声明时的激活存下了 `comm_group int_add.group`（类型设计 5.13），判为有规则，留给阶段二证掉，不对 `int_add.group` 重新构造。
      item rule 落地之后（contrib/concept 2131ab4）照旧成立（2026-12-09 探针，`concept_C_core/probe_dist0/`，不提交）：`comm_group int_add.group` 有可用的规则，生效距离 0 的 `concept_fact` 证得出，
      `zadd: comm_group where group = int_add.group` 什么都不留。
    - 这样递归到根，根上剩下的是关于 `concept` 的一项。
  - **取自来源的那一部分，怎样不必重证公理**【concept C 定；作者 2026-11-22 10:43 UTC：「这里我交给你去自主设计了」】。
    新实例的某个节点整个取自一个已有的项时，这个项叫那个节点的来源（类型设计第 0 节）；哪些写法给出来源、给出的是哪个项，见 WHERE 计划第 3 节第 2 项"来源"。
    - 来源在比新实例浅的节点上：视图等式 `V X = V' s` 在 selector Simpset 里（第 2 步），阶段一的那一次改写把 `P (V X)` 化成关于来源的语句，照"其他 `obj`"处理。
      这条等式在新实例自己的义务证明里带着两个条件 `concept X` 与 `concept s`（"实例成立则来源成立"的蕴含到第 7 步才交给类型层）；某一边的隐藏字段字面上是 `True` 时那一边没有条件。
      条件照 selector Simpset 里别的条件一样消（5.3）；消不掉时等式不生效，那个节点照构造拆成公理（3.6 的"`P = t` 只设置字段"）。
    - 来源与新实例是同一个类型（带条件的 refinement 成员、refinement 的 concept 上 `P` 与它共用类型的 `P = t`（`comm_group` 上的 `group = t`）、盖住整个结构的 `= t` 与 `others = t`）：等式是 `X = s`。
      它不在 selector Simpset 里：simp 不把整个实例化成它的来源
      【作者 2026-11-30 03:22:39 UTC 对 concept 0：「如果是化简整个实例的话我反对。用户单独定义一个别名往往是有意的，此时不能自动化简而是要真的视作不同」】；`X` 的各个 major 链视图上的等式照上一条在里面。
      带 qualifier 的视图不在 `X = s` 里：类型层照 WHERE 计划第 3 节第 2 项"带 qualifier 的视图也从值上认来源"另认它们的来源（视图等于 `C.q s`，照上一条在 selector Simpset 里，不带条件），不认的照构造拆成公理。
      同一条规则也管 `others = t` 没有盖住整个结构的情形：反环 `rop: ring where mult = "λx y. mult y x"  others = R` 的加法群由 `ring.add R` 关掉。
      `D` 是 refinement 时，construction rule 留下的裸的前提 `P X`（refinement parent，以及 header 里同类型的 `assumes`）没有视图可以挂等式。
      命令在新实例自己的义务证明里把 `X = s` 只用在两处：这些裸的前提，把每一条改写成 `P s`，不用它改写公理，条件消不掉时不改写，`P X` 照下一条构造；
      以及上面"顶上的目标取自同类型的来源"那一步。义务证明之外命令不用这条等式。
      例：family 之外的 `concept_instance zadd: comm_group where group = int_add.group`；family 里带条件的 `sub.comm_monoid` 接 `sub.monoid`（条件只用 `if` 写的那种；写成 `where submonoid: "sub.monoid G H"` 的走第 3 步的替换）；
      `concept 'a field = "'a cring" + assumes dr: "division_ring \<S>"`，`concept_instance q: field = t` 而 `division_ring t` 已知：`division_ring q` 改写成 `division_ring t`，阶段二关掉，除环的公理不用重证。
    - 这两种等式都由类型层给出（今天的入口是 `Concept_Type.source_equation`，类型层重写之后以类型层计划为准）。
  - **化简之后还剩下的、裸的 `P X` 照"`X` 外面套着视图"处理：构造，不查表**【concept C 定，作者 2026-11-22 06:59 UTC 授权】。`X` 是本次实例，外面没有 selector 也没有视图。
    作者 2026-11-13 03:07 UTC 的原话是 "one_or_more_selectors the_defining_instance"，照字面不含空路径；这里把空路径算进去：对本次实例自己先查表，就是作者否决的"递归之前先试一次 concept_fact"。
    这一处读法作者 2026-11-22 10:40 UTC 过目：「你说的"拆成公理"是指作用 the construction rule 吗？若是，则我不反对你的决定」。是：对 `P X` 作用 `P` 的 construction rule。
  - **写了 `名字: "t"` 的实例，换完之后来源站在 `X` 的位置上**【concept C 定，属于作者 2026-11-22 10:43 UTC 交给 concept C 设计的那一块；做法见类型设计 5.9】。
    第 3 步把目标里的新实例换成了 `V t`，目标是 `D (V t)`，里面不再有 `X`。关于它的子目标这样分：
    顶上的目标 `D (V t)` 与此后拆出的关于 `V t` 的各条子目标（`V t` 外面再套着视图的也在内）都照"其他 `obj`"处理：有可用的规则就留给阶段二，没有再构造。
    绕回正在构造的目标的规则由"其他 `obj`"里那一条挡住；`V t` 外面套着视图的子目标不照"`X` 外面套着一串视图"那一条一律构造。
    例：`normal: group where subgroup: "sub N"` 的目标 `group (sub N)` 正是假设 `subgroup`，阶段二关掉，证明只写一个 `.`。
    `concept_instance m: monoid where h: "group.sub G H" for G H` 的目标 `monoid (group.monoid (group.sub G H))` 由视图的规则接到 `group (group.sub G H)`，就是假设 `h`，证明同样只写 `.`。
  - **最底下那一项实际的形状与关法**：拆到底得到的是 `concept (V X)`（`V` 是一串 major 链的视图），逐叶子给的带 qualifier 的视图拆到底是 `concept (C.q X)`。
    它们由 selector Simpset 关掉（5.3，作者 2026-11-17 定）：major 链的视图不动隐藏字段，`concept (V X)` 化成 `concept X`（类型设计 2.8 第 4 项），再由 selector Simpset 的 solver `concept_condition` 证掉。
    `concept X` 是第 3 步记进上下文的 fact，`concept (C.q X)` 是 7.3 第 (2) 类那条不带前提的 fact。用户因此看不到含 `concept` 的子目标。
  - 要保住的一条性质：把新实例的一部分改写成别的结构项 `t` 的等式（整个视图由一个项给出的等式、视图等于来源的等式），`t` 不是已证的实例时都带条件 `concept t`，由同一个针对 `concept _` 的 simproc 查表消掉。
    所以字段取自一个没人知道性质的结构项时（`where ord = some_order`），义务里出现 `order some_order` 当且仅当 `concept some_order` 在上下文里查得到，之后拆到底的那一项同样关得掉；
    查不到时等式不生效，视图项不变，阶段一对 `order (ordered_group.ord X)` 构造，根上的 `concept (ordered_group.ord X)` 由不带前提的 fact 关掉。
    以后新加的"把新实例的一部分换成别的结构项"的等式或步骤都得带这个条件。
    例外：`t` 是带 qualifier 的视图项 `C.q u` 时，`concept t` 字面上是 `True`，等式不带条件、总生效。用户写的 `q = "C.q u"`、由别的来源推出的视图来源、类型层由 `others = u` 认出的视图来源都是这样
    【作者 2026-12-06 13:31:46 UTC「接受」】。所以给一个带条件的实例起别名而不假设那个条件时（`others = zmod_ring n` 而没写 `prime n`），视图那部分成了目标 `monoid (C.q u)`，
    阶段二关不掉或把它化成那个条件，可能证不出，而逐叶子拆出的公理也许证得出；这种情形少见，后果只是证明变难，不另加机制。用户要避开时把这个视图的叶子（与外层共用的在内）都明写出来，类型层就不认它的来源。
    不留子目标的步骤除外：顶上的目标取自同类型的来源那一步的 `concept u` 由它要证的 `D s` 给出，证不出就整步不做。
  - `concept_fact` 在阶段一里出现在两处：selector Simpset 的 solver `concept_condition`；顶上的目标取自同类型的来源时那一次不带条件的调用。下面说前一处。
    它既关最底下那一项，也证带条件的等式的 `concept _` 前提（由 simplifier 的 prover 调到它，5.2"带条件的 selector 等式"、5.3；例见 5.4 的 `id_hom`、5.6）。
  - **selector Simpset 里的 solver 只有 `HOL_basic_ss` 的那两个**（按假设、按自反、按 `True` 关掉子目标）**与只证 `concept _` 的 `concept_condition`**，没有线性算术之类的判定过程：阶段一不证公理。
    用户拿到哪几条义务因此只看声明怎么写，不看某个判定过程证不证得出，每条子目标也不为它多花时间。
    【concept C 2026-12-02 实测后提，concept A1 接受，改在类型层；concept B1 实测它那边的测试结果不变。
    起因：那个 Simpset 是从 Main 的 simpset 清掉规则得到的，Main 的 solver 留在里面，整数加法的结合律、单位元、逆元几条公理在阶段一被线性算术关掉了。】
    例：`zint: monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"` 交给用户的是 monoid 的五条公理，写在给出的值上（`x + y + z = x + (y + z)` 等）。
  - **selector Simpset 的每一次调用有步数上限**（规则在 B 区文件 `CONCEPT_B_FACT_PLAN.md` 7.1，以那里为准；限的是步数，不是时间）。
    阶段一的改写、同类型来源的那条等式、5.6"命令怎么用它"第 4 步的化简，都经那个带上限的入口用。
    上限由配置项 `concept_selector_simp_step_limit` 给，默认 150 步【已定，作者 2026-11-28 04:04:40 UTC：「selector Simpset 的上限要留，但降低到 150」；
    2026-11-29 10:33:12 UTC 定为配置项并命名：「可以。建议命名：concept_fact_conditio_solver_step_limit, concept_selector_simp_step_limit」】；命令不设、不改这个数。
    入口在类型层（今天是 `Concept_Type.selector_simp_tac : Proof.context -> thm list -> int -> tactic` 与 `Concept_Type.selector_rewrite : Proof.context -> cterm -> thm option`）：
    前者化简第 i 个子目标，子目标自己的 `⟹` 前提照 `asm_full_simp_tac` 收进来，定理表是只在这一次调用里加的改写规则，到达上限时子目标原样留下、不失败；后者交回化简的等式，`NONE` 是到达上限。
    到达上限的那一次调用交回它的输入：这一处就当没有改写，照改写之前的样子往下拆，或把子目标原样留下。
    不出 warning【作者 2026-11-22 16:15 UTC 对 concept B：「> 到步数上限时出不出 warning」「建议不出」】。
  - 否决的：先试 `concept_fact` 再构造（作者 2026-11-13 UTC「也就是说，我不赞同“递归之前先试一次 concept_fact”」）；实例自己的规则（如 `group int.group`）以 `= True` 进 simpset（破坏 simpset 语义）。
    顶上的目标取自同类型的来源那一步不在此列：它试的是来源上的 `D s`，不是新实例，作者 2026-12-06 在核对通过的条件下接受。
  - 这一步里"来源"的两种做法与"裸的 `P X` 构造"在原型里实测过（2026-12-03，接上 reasoner 之后；测试在 `contrib/concept/tests/Instance/`），结果都照上面写的：
    同类型来源的等式只改写裸的前提：条件消得掉时改写（`ck: comm_monoid = K if K: "'a monoid"` 只留交换律），
    消不掉时照常构造（`(in group) subcg: cgrp where group = "group.sub \<S> H" for H` 不写条件时留 monoid 的五条、群的两条与交换律；`cgrp = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"`）；
    所接成员带条件时，等式的第二个条件取自 simp 的本地假设（family `s` 里带条件的 `s: comm_group` 与 `s: acg`，都不留 concept 子目标）；
    前提是正在构造的目标的规则不算可用（`zcg: cgrp = zg` 只留交换律）；
    同类型来源上的 `D s` 有规则时不进列表（`zg3: group = zg` 的顶上目标由 `group zg` 关掉，什么都不留）；激活存下的条目经命令用得上（已有 `zcg` 之后 `zcg3: cgrp = zg` 什么都不留）；
    有可用的规则而阶段二证不出时原样留下（另有一个 concept 也假设 `comm_monoid (group.monoid \<S>)` 时，`zcg2: cgrp = zh` 留下 `comm_monoid (group.monoid zh)`）。
    要用到 ring、cring 的那几个例子（`int: group` 之后 `int: comm_group` 而没有 `int.monoid`；`(in cring) csub: cring where r: "sub H"`；family `sub` 里 `sub: cring` 接 `sub.ring`）也测了（2026-12-07，`Core_Test_Reasoner.thy`），都只留交换律：
    测试里 comm_group 写作 `cgrp`，ring、cring 写作 `rgm`、`crgm`；family `ic` 是第一个例子，`rs` 是上面"其他 `obj`"里的 `int: cring`，
    `rs2` 是 family `sub` 那一种（成员带参数与条件，定义自己的常量，来源是所接的成员）；`csub` 的项是体内实例 `rgm.opp \<S>`，它带一条只有 `r` 给得出的条件。
    挡住规则的正在构造的目标：`ic`、`rs`、`csub` 是顶上的目标，`rs2` 是来源上的那句 `D s`（它没有规则）；`ic`、`rs`、`rs2` 先断言那条规则在、只被这个目标挡住。它们放在 `cgrp2` 之前，因为另一个 concept 也假设了同一件事时那条规则算可用，义务原样留下（上面 `zcg2` 那一条）。
- **第 5 步：阶段二，对每个剩下的 concept 子目标分别调 `concept_fact`**【作者 2026-11-20 03:53 UTC 在 concept A1 的会话里：「阶段二对每个残余的 concept subgoal 分别调用 concept_fact，如果某个 subgoal 失败，就把它留在那里不动。」】。
  - **搜索只取生效距离 0 的方案**【作者 2026-12-09 02:23:11 UTC：「然后 concept_instance 这里，首先作用 construction rule，然后对于 concept subgoals 去作用 the concept fact engine with 生效距离 0，就是我们给用户的自动展开，只作用安全的推理规则」】。
    生效距离只数留下条件的那几步，所以留下的条件只来自 leap 为 0 的规则：系统标安全的，与 `[concept_intro!]` 登记的、concept 距离为 0 的；不安全的规则只在它不留条件时用得上。
    只有生效距离大于 0 的方案的子目标原样留下。例（`Core_Test_Reasoner.thy` 的 `zcd`、`zcd2`）：部分上只有一条不安全、带条件 `dcu` 的规则时，`comm_monoid (group.monoid zd)` 原样留下；
    规则带 `!` 时留下它的条件 `dcs`。阶段一问"有没有可用的规则"不看安全与距离，所以前一种子目标交到阶段二、原样留下（第 4 步"其他 `obj`"）。
  - `concept_fact` 要么把这个子目标的 concept 前提全部闭合，要么失败，没有部分进展；失败的子目标原样留下。
  - 成功时留下的是所用规则的条件里 `concept_fact` 自己消不掉的那些（只来自 leap 为 0 的规则，见上一条）。
    `concept_fact` 走一步时先试着用用户的 simplifier 把这一步的条件证掉，手上的 fact 在那一刻当作已知事实；证掉的不再算条件
    （B 区的设计，`CONCEPT_FACT_CONDITION_PLAN.md` 第 1 节与第 5 节；阶段二用的就是 proof method 的那个调用点，步数上限是配置项，默认 400）。
    所以用户拿到哪几条条件，随这一处的 simpset 与上下文里的 fact 而定。
    实测（原型，2026-12-03）：family `s` 里 `s: group` 接带条件的 `s.monoid`，第二条陈述 `monoid (s.monoid (group.monoid G) H)` 由 `s.monoid` 的规则证出；
    它的条件里 `one_in`、`subset` 被义务里同样的假设消掉，`closed`（带 `⋀` 的那一条）留给用户；`t: group` 接条件是 `(0::int) ≤ 1` 的 `t.monoid`，那条条件被化简器证掉。
  - 留下的条件可能带"或"：每个目标留下的是几个距离最小的方案的条件的"或"，个数上限是配置项 `concept_fact_max_solution_number`，默认 10（搜索计划；concept C 没有复核）。
    最小的生效距离是 0 时也取"或"；有不留条件的方案时搜索就此停下、只取它，队列里不留条件的分支优先
    【作者 2026-11-27 03:34 UTC 对 concept B：「赞同 距离 0 也取或，但如果有无条件的 solution 那么可以 early cut，于是在优先队列中，无条件会更优先一点」；搜索归 concept A1】。
    所以义务里距离 0 上也可能出现带"或"的条件。
  - 碰到搜索的目标数上限 `concept_fact_goal_limit`（默认 10000）时出 warning，告诉用户【出 warning：作者 2026-11-24 对 concept B：04:04 UTC「在命令的 warning 里说一句」，
    04:16 UTC「干脆做成 concept_fact 的参数好了，然后 the users' concept_fact tactic 以及 concept_instance 用的都始终开启」。
    上限数的是目标，原先数用户规则的 `concept_fact_user_limit` 完全删除，作者 2026-11-30 02:22:02 UTC 在 concept A1 的会话里：「但如果要取消的话，要完全删除，而非设置了之后报错」；
    选项、默认值与文案在 `CONCEPT_FACT_CACHE_PLAN.md` 9.8，以那里为准】。
    做法：B 区的 tactic 函数带一个参数管这件事，命令调它时始终开着（传 `warn_goal_limit = true`）。它的类型是
    `Concept_Fact.concept_fact_tac : {instantiate: bool, conditions: bool, max_distance: int option, warn_goal_limit: bool} -> Proof.context -> int -> tactic`（`max_distance = NONE` 是不限最大生效距离）；用户的 `by concept_fact` 也始终开着，simp 里的调用与 trigger 关着。
    阶段二传 `instantiate = false`（义务的子目标里没有 schematic 变量）、`conditions = true`（证不掉的条件留作子目标，即上面"成功时留下的"）【concept C 作为调用方定；两个字段是 concept B1 2026-12-03 照作者对"实例化目标里的 schematic 变量"的设计加的】、
    `max_distance = SOME 0`（上面"只取生效距离 0 的方案"）。
    出的是那里已批的两句（`gave up after searching ‹n› goals (increase it by …)` 与 `stopped collecting alternative solutions after searching ‹n› goals, so the proof obligations it outputs may not be the weakest …`），由 B 区的函数出，命令不另拟文案。
    selector Simpset 的一次调用到达步数上限（第 4 步）照旧不出声；拆假设撞上 `concept_extraction_limit` 时的那一行见第 3 步。
- **第 6 步：把剩下的子目标作为一个目标交给用户。**
  - 先后：先是公理，再是祖先实例的 `if` 条件（5.6），最后是 `rewrites` 的义务。它就是第 3 步各条陈述的先后，不另排。
  - 交给用户之前，相同（aconv）的子目标并成一个，用 Isabelle 自己的 `distinct_subgoals_tac`（第 3 步"义务列表按 aconv 去重"用到子目标上；concept C 的读法）。
    例：从头给出的 `cring` 实例，`monoid (ring.monoid X)` 在 `ring X` 之下与 `comm_monoid (ring.monoid X)` 之下各构造一次，幺半群的公理出现两遍，并掉一遍。
- **第 7 步：证明结束的那一刻才做的事。** 这张单子是按有自己常量的实例写的。
  - 先后【concept C 定】：做出并绑定 destruction lemma（`ambient` 在内）与 `of_concept`；把蕴含交给类型层；绑定裸名上的 fact 或 iff；存下 `rewrites` 等式；登记 intro rule 并激活（连同声明时的判断，是同一个调用）；自动导入；打印结束提示。
    原因：激活出的条目是用 selector Simpset 化简之后存下的，自动导入的副本也用它改写。
    这个实例自己的 `rewrites` 等式，以及只带一个条件的视图等式（蕴含交进去之后才有），若晚于激活或导入才进来，存下的条目与副本的 selector-normalized form 以后再也查不到，而且没有任何报错。
    iff 与规则由 `of_concept` 做出，`of_concept` 经 destruction lemma 做出，`P = \<S>` 的蕴含用 `ambient`，存下的 `rewrites` 等式也是用 destruction lemma 做出来的（5.2"体内实例的宿主前提"）。
    绑定裸名上的 fact 与登记 intro rule 在自动导入之前（E 区的要求）。
    绑定裸名上的 fact 或 iff、声明 intro rule 的 classical attribute 都不碰 intro table，放在做出规则之后、自动导入之前的哪里都可以。
  - 这一步做出的东西都绑在、声明在 theory 层，不经宿主 concept 的 target，命令写在宿主的块里时也是
    【concept E 定，依据是作者 2026-11-22 对它的授权，14:30 UTC「这里你可以自主设计，最好跟 Opus agent team 讨论一下看有没有你没想到的问题」、14:38 UTC「交给小组一并设计」；E 区文件 5.3"导入带来什么""保持最新"，以那里为准】。
    指的是裸名上的 fact 或 iff、intro rule 连同它的 classical attribute、destruction lemma、`of_concept`、各条 `rewrites` 等式与 fact `rewrites`。
    原因：一个 concept 的规则定为"它的体内 fact 登记表的条目"，这张表只由 concept 的 target 写。体内实例的 fact 若经 target 记进去，就会随宿主被导入到每个实例上，而定下的是不带。
    体内实例自己的 fact、实例上下文里的 lemma 不随宿主被导入；实例上下文里的 lemma 标 `[concept_export]` 没有效果（同一处）。
    命令写在一个块里时（concept 的块，或 `context begin … end` 之外别的能写它的地方），这些东西所声明的（`[intro!]`/`[intro]`、`[simp]`、用户写在等式上的 attribute、进 selector Simpset）在块的每一层上下文里也各声明一遍，不起名，
    所以块里后面的命令用得上，与 Isabelle 里任何一条在块里绑的 fact 一样（concept 包自己在块里绑 fact 也这样做）。名字仍只绑在 theory 层，这不经宿主的 target，上面的原因不受影响
    【concept C 定，2026-12-03，代码评审指出：此前只声明在 theory 层，块里接着写 `lemma "group (group.same \<S>)" by safe` 证不出，块里第二个实例判 `rewrites` 多余时用的也是旧的 selector Simpset】。
    以后经 B 区、E 区的函数做的几件（存 `rewrites` 等式、`add_instance_entries`、自动导入）里凡是往上下文里声明东西的，同样要在块的每一层做。
  - 绑定裸名上的 fact，声明 intro rule 的 classical attribute（5.2）。intro rule 进 intro table 只经下面"激活"一条里的那一个调用，不另挂 `[concept_intro]`。
    没有前提的实例裸名上绑的就是它的 fact，挂 `[intro!]`；有前提的实例裸名上绑的是 iff，不挂 attribute；实例的 intro rule 另按有没有 `if` 子句声明成 `[intro!]` 或 `[intro]`（5.2）。
  - 绑定 destruction lemma（4.1），前提写成 `concept (实例项)`；另存一条 `of_concept`
    【已定，作者 2026-11-21 03:34 UTC 对 concept B；全文在 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 2.5 节，以那里为准】。
    `group.sub.closed : concept (group.sub ?G ?H) ⟹ …`、`group.sub.ambient : concept (group.sub ?G ?H) ⟹ group ?G`。
    作者：「我认为根本上在于 group.sub.closed 等最初导出时就应该写成 `concept (G.sub H) ⟹ closed 那条条件`」。起因：上下文里只有祖先节点上的 fact（`monoid (group.monoid (G.sub H))`）时，按 group 陈述的 destruction lemma 用不上。
    另存的一条是 `concept (实例项) ⟹ D (实例项)`，`D` 是声明实例时写的 concept（作者同一条消息：「`concept (G.sub H) ⟹ group (G.sub H)` 这种 rules 也可以存起来」）。
    它的名字是实例名加 `of_concept`，如 `group.sub.of_concept : concept (group.sub ?G ?H) ⟹ group (group.sub ?G ?H)`
    【已定，作者 2026-11-21 08:27 UTC 对 concept B：「> 那条定理叫什么」「建议 group.sub.of_concept」】。
    它不进 intro table，只供补强用和用户按名字手动用（作者同一条消息：「实例存着的那条定理按你建议来」）。
    导入也用它：体内实例作导入处时，它就是给出导入处 concept fact 的那条定理；不定义常量的成员用它自己的 fact（E 区文件 5.3"副本怎样做"，作者 2026-11-22 17:05 UTC 对 concept E 采纳）。
    `of_concept` 因此是保留名，`if` 子句不能叫这个名字，命令在声明处报错（保留名是 concept B 的读法，它向作者说过、作者没有异议）；文案作者已批，10.1。
    一个实例的保留名正好是它自己绑的那几个：`ambient`、`of_concept`、`rewrites`（`if` 子句与 `名字: "项"` 的名字三个都不能用，`rewrites` 的等式不能叫 `rewrites`）。
    检查调 A 区导出的 `Concept_Package.check_reserved_name`，句子与 A 区的保留名检查共用一处。
    `implications`、`concept_implications` 不再保留：现在没有任何东西绑这两个名字【concept C 定，2026-12-03；公共文件把这件留给 C 区定】。
    它由命令做出（类型层自己做不出，它没有关于谓词 `D` 的事实）；做出之后命令调 `Concept_Package.add_instance_facts`，把它连同各条 destruction lemma 存在谓词那一层
    【concept A1 定，接口归它；作者 2026-11-24 08:05 UTC 对它：「> 实例的 destruction lemma 与 of_concept 存在哪」「交给你自决了」】。
    接口：`type instance_facts = {destructions: (string * thm) list, of_concept: thm}`；
    `Concept_Package.add_instance_facts : string -> instance_facts -> theory -> theory`，第一个参数是实例常量的全名，命令在证明结束、做出这两样之后调一次，先于把蕴含交给类型层；
    `Concept_Package.instance_facts : theory -> string -> instance_facts option`，不定义常量的成员交回 `NONE`。
    `destructions` 的名字是 `ambient`（体内实例才有）与各条条件的名字，先后是声明的先后、`ambient` 第一；定理与绑在 Facts 名字空间里的是同一条。同一个实例常量只能加一次。
    做法【concept C 定，2026-11-23】：证完的 `D X` 离开义务的上下文时带着各条条件作前提，体内实例还带着 `C ?S`；
    每条前提经陈述它的那条 destruction lemma 换成 `concept (实例项)`，`C ?S` 经 `ambient`。实例的规则与 iff 再由它与隐藏字段的等式做出（5.2"体内实例的宿主前提"）。
    它对每个有自己常量的实例都是 `concept (实例项) ⟹ D (实例项)` 这个形状：实例的隐藏字段是 `True` 时，就是 `D (实例项)` 加上一条恒成立的前提。
    用户手写 `group.sub.closed[xOF s]` 时，`s` 是 `group (G.sub H)` 或祖先节点上的 `monoid (group.monoid (G.sub H))` 都可用（xOF 的填法归 concept A1，类型设计 2.3）。
  - 把蕴含交给类型层（今天的入口是 `Concept_Type.add_implication`；入口与分几次交是 concept A1 定的）。类型层拿到之后，新实例的视图等式才能只带实例一个条件（5.6；类型设计 2.5）。都不给用户添证明义务。
    family 的成员、所接的 `a.P` 的隐藏字段不是 `True` 时：`concept (a.C ?xs) ⟹ concept (来源)`，来源是 `a.P` 作用在成员的参数上、每个结构参数套上它的那串视图，
    如 `concept (sub.group ?G ?H) ⟹ concept (sub.monoid (group.monoid ?G) ?H)`。它从第 3 步陈述的 `A` 做出来：
    证明结束时命令拿到 `A ⟹ D X` 与 `A` 两条定理，先由它们得到 `D X`，第 7 步别的各件用的就是这条 `D X`；
    把 `A` 导出到义务的上下文之外，得到"新成员的各条条件 ⟹ `A`"；
    用做 `of_concept` 的那个函数把各条条件换成一个前提 `concept (a.C ?xs)`（各条条件由 destruction lemma 从它取回）；
    再接上 `concept_entailment` 里 `P ?S ⟹ concept ?S` 那一行。
    新成员自己没有条件时结果照样带着前提 `concept (a.C ?xs)`（它恒成立）：做 `of_concept` 的那个函数总是交回带这一条前提的定理，入口要的也正是恰好带一个前提的定理。
    `a.P` 的隐藏字段是 `True` 时什么都不交：类型层从那个隐藏字段自己就得到来源的 `concept`。
    family 之外写了 `名字: "t"` 的实例：`concept (实例项) ⟹ concept t`，从第一条 `名字` 条件做出来（WHERE 计划第 3 节第 2、3 项；接在 family 的成员上时来源仍是那个成员，交的是上一种）。
    下面两种与上面两种由同一个函数做：从一条在义务的上下文里成立的定理 `Q u` 出发，把前提换成 `concept (实例项)`，再接 `Q ?S ⟹ concept ?S`。
    体内实例写 `P = \<S>` 时：`concept (实例项) ⟹ concept S`【作者 2026-11-21 07:29 UTC 对 concept A1「赞同你的建议」所含的一条】；由 `ambient` 接上"宿主谓词 `?S` ⟹ `concept ?S`"得到。
    类型层陈述来源的条件时写在来源头上的 major 链视图下面，所以来源是 `ordered_group.group \<S>` 时这条蕴含照样对得上（类型设计 2.5）。
    concept A1 2026-11-21 另提了一种："实例成立，则它的某个结构参数成立"，`concept (c ?xs) ⟹ concept ?xᵢ`，按参数位置交；体内实例对宿主总有一条，带参数的全局实例在 `if` 子句说了某个参数的 concept 时有一条。
    concept C 同意由命令来交，是两个会话之间的约定，不是作者的决定。
    命令交的判法【concept C 定，2026-12-02，原型里已照此做并测过】：实例给出的各条（就是有 destruction lemma 的那些：体内实例的宿主谓词，加上用户写的各条条件）里，
    凡是"某个 concept 说在一个参数上"的一条，各交一条，由那一条的 destruction lemma 接上"`Q ?S ⟹ concept ?S`"得到。
    宿主谓词不在实例的前提表里时（用户写的条件推得出它，5.2"体内实例的宿主前提"）照样交：`ambient` 在两种结果下都有，视图等式带的条件因此不随那个判断变。
    宿主谓词（`ambient`）、`if K: "类型"`、明写的 `if g: "group G"` 都是这种；上面"体内实例写 `P = \<S>`"的那一条也在其中，不必再看子句怎么写、来源是什么。
    写了 `名字: "t"` 时另交 `t` 的那一条（上一段），`t` 去掉头上的 major 链视图。
    命令不预先筛：哪一条蕴含说的是实例某个来源的条件，只在类型层收蕴含的那个入口里判，说不到任何来源的那些它不留【concept A1 与 concept C 2026-12-02 约定，是两个会话之间的接口】。
    所以接在 family 的成员上又写了 `名字: "t"` 的实例，`t` 的那一条照样交进去、不起作用，起作用的是说所接成员的那一条。
    例：`concept_instance at_one: "'a pointed" where monoid = K  pt = "monoid.one K" if K: "'a monoid"` 交 `concept (at_one ?K) ⟹ concept ?K`，之后 `concept (at_one K) ⟹ pointed.monoid (at_one K) = K` 只带实例一个条件。
  - **存下 `rewrites` 等式**（5.3）【已定，作者 2026-11-20 对 concept maintain：15:18 UTC「1. 建议直接登记为 simp. 且需要给它们一个 name binding，请起草名字」，16:01 UTC「赞同 int.group.rewrites」】：
    留下的等式一律登记为 simp，不管用户写没写 `[simp]`；
    一个实例留下的 `rewrites` 等式按书写顺序绑成一个 fact，名字是实例名加 `rewrites`，如 `int.group.rewrites`、体内的 `group.sub.rewrites`，单条用 `int.group.rewrites(2)` 引用，数的是留下的。
    第 3 步判为多余的等式不在其中；一个实例的等式全被忽略时不绑这个名字（类型设计 5.12）。
    存下之前只把左边头上那个常量的各个参数用有上限的 selector Simpset 化一遍，头上的应用、右边、前提照写的留着（类型设计 2.8）：
    不这样做，左边里的视图先被"视图等于来源"化掉，等式永远不触发。
    后果：绑在 `int.ring.rewrites` 上的 fact 印出来左边是 `monoid.pow int.monoid x n`，用户写的是 `int.ring` 上的；同一个 family 的两个成员不能给 parent 的同一个常量两种不同的标准形式。
    存下的等式导出成什么样【concept C 定，作者 2026-11-22 06:59 UTC 授权；他 13:33 UTC 说不逐条看：「那我就不看了」】：前面带一条前提 `concept t`，`t` 是实例的结构项（参数都成 schematic；不定义常量的成员是 `a.P ?xs`），用户自己写的前提跟在后面；
    `t` 的隐藏字段是 `True` 时这条前提当场消掉，等式照原样存。判法与视图等式、不定义常量的成员的 fact 相同，都看隐藏字段。
    例：`concept (group.sub ?G ?H) ⟹ 等式`；`int.group` 的没有前提。
    这一条定理同时是绑在名字上的、登记成 simp 的、导入时用的那一条。命令在证明结束时用各条 destruction lemma 从 `concept t` 取回各条假设来造它，只用内核的推理。
    在用户的 simp 里它是一条普通的带条件的规则，条件由 solver `concept_fact` 去证；证不出就不改写，不报错。
    命令加在最前面的 `concept t` 总是单独一条前提，从不与用户写的前提并成合取。
    用户自己把等式的一条前提写成合取、其中一个合取支是 concept fact 时（`"concept u ∧ P x ⟹ 左 = 右"`）：flex mode 报警、等式照写的存下，不拆开；strict mode 报错
    【已定，作者 2026-12-03 08:12:31 UTC：「合取前提要改成 flex 报警、strict 报错」；它改掉他同日 07:36:53 UTC 的「照写的存下、不管它」里"不管它"那一半，
    起因是他 08:07 UTC 在 concept D 的会话里：「我可能之前在 concept C 那里决策了不报警，但我现在想反悔」】。
    查什么：等式写出来的每条前提；它是合取（顶层的 `∧`，嵌套的摊平），某个合取支整个是一个 concept 谓词作用在一个项上，
    谓词 `concept` 与每个声明出来的 concept 的谓词（`group`、`monoid` …）都算【已定，作者 2026-12-03 08:21:22 UTC：「建议 any `concept_predicate _`」；
    另一种取法"只管 `concept t`"没有采用】。所以 `group K ∧ x ∈ carrier K ⟹ …` 也报；合取里没有这种项的（`x ∈ A ∧ y ∈ B ⟹ …`）与分开写的不报。
    量词与蕴含底下的不查【concept C 定，与 D 区对 header 的那一条同一个形状，`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 4.6】。
    这条规则与 concept 的 header 里的假设那一处是同一条【已定，作者 2026-12-03 08:24:19 UTC：「我建议这两处统一（文案不用）」】。
    判定用 A 区导出的函数 `Concept_Package.conjoined_concept_facts`（`contrib/concept` `9618164`），与 D 区共用；命令在读入每条等式之后、判它多余与否之前，对它的每条前提调一次，查出的合取支并成一张表报一次。
    两种模式就是 B 区的选项 `concept_strict_mode`（`CONCEPT_FACT_ENTRY_PLAN.md` 3.6）。文案已批，在 10.1。
    这样的等式在 selector Simpset 里不触发：那里证 `concept _` 这种条件的是一个 solver，只接手整条前提恰好是 `concept u` 的情形
    （作者 2026-12-03 在 concept B2、concept B1 的会话里定的，对这种合取的形状他说「不允许，不支持这种」；B 区的 condition 计划第 8 节第 6 项）。写成两条前提就触发。
    `rewrites` 是关键字：写全名不用引号，只写短名要加引号（`thm "rewrites"`）。
    另两条【已定，作者 2026-11-21 02:17 UTC 对 concept maintain：「赞同用户写的 [simp] 多余但照收」「赞同rewrites 作保留名，用户起同名时报错」】：
    用户写的 `[simp]` 多余但照收，别的 attribute 照常；
    `rewrites` 是实例名字空间里的保留名，用户给等式或 `if` 子句起这个名字时在声明处报错，没写 `rewrites` 子句的实例不绑这个名字。
    两种情形的报错文案都在 E 区文件 10.1（那里记着作者 2026-11-21 02:38 UTC 批的两句）：`if` 子句的情形沿用 A 区 10.1 已批的保留名那一句，等式的情形句末是 `a rewrite equation`。
    "用户给单条等式起的名字照旧绑"是 concept maintain 的读法，作者没有单独说。
    等式存下的同一刻也加进 selector Simpset【已定，作者 2026-11-22 15:17 UTC 对 concept E：「赞同 rewrites 等式放进 selector Simpset」；E 区文件 5.3"selector Simpset"一段的最后一条】。
    加进去只经 `Concept_Reasoner` 的一个函数，命令在这里调它，仍在 `add_instance_entries` 之前
    （`Concept_Reasoner.add_rewrite_equations: {conditioned: bool, equations: thm list} -> Context.generic -> Context.generic`，代码归 concept B1；
    一个实例调一次、交它全部的等式；`conditioned` 说命令有没有把 `concept (实例项)` 留在等式前面；在 theory 上调一次，块的每一层各调一次，块的那几次只进那一层的 selector Simpset；
    原型里已接上并测过，2026-12-03）：
    它把等式放进 selector Simpset、记下这条等式，并把 intro table 的 theory 部分里写在等式左边上的条目在左边处实例化、化成 selector-normalized form（于是写在右边上），与原来不同的存下一次
    【已定，作者 2026-12-01 14:40:02 UTC 对 concept B2：「赞同做"声明时补全"／接受"证明里临时假设的规则不补"」；B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 2.5】。
    例：库里有 `monoid ?M ⟹ group (units ?M)`，实例写了 `rewrites e: "units int.monoid = int_units"`，存下 `monoid int.monoid ⟹ group int_units`，目标 `group int_units` 照字面对得上。
  - **激活**（机制以 B 区的 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 2.4 节与 `CONCEPT_FACT_ENTRY_PLAN.md` 为准）。
    激活列表里不带标记的条在声明 concept 时登记成 item rule（作者 2026-12-05 02:39:42 UTC 在会话 concept B2 里定；contrib/concept 2131ab4 落地）：
    声明实例时的激活跳过有规则打了标记的条，这些条不形成、不存，item rule 在表里替它们（B 区 `CONCEPT_ITEM_RULES_PLAN.md` 第 3 节、第 14 节第 6 项）。命令照旧只调 `add_instance_entries`，命令的代码不变。
    声明时把实例的 fact 交给 assumption destruction，它的最后一步是激活（这件由 B 区的函数做，命令只调它，见下）；激活出的 fact 带着实例的原前提导出到 intro table 的 theory 数据【已定，作者 2026-11-20 16:11 UTC 对 concept B 的这个读法答「确认」】。
    "原前提"指 `x.of_concept` 的那一条前提 `concept (实例项)`，不是 5.2 说的实例的前提表。拆的时候只看结论，这条前提留在定理上（B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 2.2、3.1）。
    声明时用的这个实例上下文从 theory 建起，不嵌在宿主的块里（由 B 区的函数从 theory 建，下面）：嵌在块里的话，导出时会经过块的 `C_axiom`，把 `C ?S` 加回前提【concept C 定，2026-11-23】。
    实例的隐藏字段字面是 `True` 时，这条前提当场消掉，激活出的条目就是不带前提的 fact，如 `int_mod` 的条目不带 `concept (int_mod ?n)`（与分册第 1 节 assumes 一条用同一个判断）。
    导出什么：前提当场消掉时，除了激活出的 fact，还导出这次拆放进 intro table 的全部条目；激活跳过的条不形成，也就不导出（"全部"收窄成这次遍历真正存下的东西，item rule 计划第 14 节第 6 项）。
    前提 `concept (实例项)` 留在定理上时同样全部导出，每条带着这条前提【作者 2026-11-27 04:06 UTC 对 concept B：「1. A：挡，并且登记时全存。可以」，04:07 UTC「接受表的大小」「接受构建时间」「接受存下的东西会过时」；
    用到带条件的实例声明上，作者 2026-12-01 08:06:44 UTC 对 concept C：「这个按照 B2 B1 A 等 agents 的决策来，你照着做就好／我建议走标准的 concept extraction (a.k.a. assumption destruction) 机制」；B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 2.2"导出什么"】。
    带条件的实例因此在表里多留许多条目（item rule 落地之前，讨论小组的模型里一次登记 87 或 141 条）。
    全部导出有两处收窄，声明实例与登记规则、导入副本一样【已定，作者 2026-11-27 06:04:04 UTC 对 concept B discussion：「赞同有 concept 前提的 fact 也处处拆、激活；赞同这两处小改」；B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 2.2"对'全存'的两处收窄"】：
    第一处，这次拆的根放进表的条目不导出。实例的根的条目是它的 `of_concept`，所以它照旧不进表。
    第二处，结构项去掉头上的 major 链视图之后、头是临时上下文固定下来的变量的条目，放进临时上下文的表，但不激活。
    例：声明体内实例 `X.cen` 时拆 `group (X.cen S)` 得到宿主 `X S`，它放进表，不对它算 `X` 的激活列表，那些结果也不存在 `concept (X.cen ?S)` 之下。
    **命令在这里只调 B 区的一个函数**【concept B 与 concept C 2026-11-27 约定，是两个会话之间的接口；作者 2026-11-26 14:39:45 UTC 对 concept B：「赞同这是实现上的问题。建议过一轮 Opus 讨论小组」】：
    `Concept_Reasoner.add_instance_entries : {rule: thm, theorem: thm} -> theory -> theory`（文件 `contrib/concept/concept_reasoner.ML`）。
    `rule` 是由实例的前提表做出的 intro rule（5.2）；`theorem` 是存下的 `x.of_concept`，不论隐藏字段是什么。不定义常量的成员两者都是它自己的 fact。
    它一次做完两件：把 intro rule 写进 intro table 的 theory 部分（`Safe_By_System`，不算用户登记的，规则本身不激活）；激活实例的 fact 并导出，连同下面那条声明时的判断。
    做这件的临时上下文由这个函数自己从 theory 建起（`Concept_Reasoner.fact_context`）：固定定理自己的变量；实例的隐藏字段字面是 `True` 时消掉前提 `concept t`，别的前提不假设、留在定理上。命令不为激活建上下文。
    它在写入之前的 theory 上算，再一次写进去。所以有一种丢失不会发生：没有参数也没有条件的全局实例、不带参数的不定义常量的成员，它们的 fact 与规则是同一条命题，规则先进表会让激活被跳过。命令也不用记着这两件的先后。
    调用的位置：在 `add_instance_facts`、交蕴含、存下 `rewrites` 等式之后，自动导入之前（上面"先后"一条）。
    每种实例只交一条规则，命令也不要它交回什么（结束提示只印常量与裸名上的 fact 或 iff，A 区 2.2）。
    `fact_context` 也导出给命令用：`context x` 打开实例上下文时取它交回的定理，再自己假设剩下的至多一条前提 `concept t`（不经钩子，分册第 1 节），两处就不会走样；
    固定下来的变量名要正好是实例上下文要的（宿主叫 `\<S>`，`for` 变量用原名），这取决于 `of_concept` 里的变量名，原型时核。
    激活做的事：把实例所属 concept 的激活列表（header 里说别的结构项的假设拆出的 concept fact）对这个实例实例化、用 selector Simpset 化简。
    用的不只是实例自己那个 concept 的列表：经用户登记的 entailment（`C ?S ⟹ D ?S` 形状、挂了 `[concept_intro]` 或 `[concept_extraction]` 的 lemma）够得着的 concept 的列表也用
    【声明实例时用：concept B2 2026-12-02 定，在作者的委托之下（05:22:07 UTC「交给你自决。但一定要考虑性能」）】。
    用的是那张列表里多出的条（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 的词），只在结论后面还有 concept extraction 要做的地方
    （作者 2026-12-10 07:52:00 UTC「我认为需要传导。…」、09:18:12 UTC「是」；做法在那份计划第 2、3 节，是 concept B1 的设计稿，在计划评审中，作者没有批）。
    这样的 entailment 声明在实例之后时，对已声明的实例补做【作者 2026-12-10 14:34:29 UTC 在会话 concept B1 里「确认」；怎样补是那份计划第 8 节的设计稿】。
    这几件都以 B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 3.5 为准。
    这都在 B 区的那一个函数里，命令的做法不变。
    作者 2026-11-20 15:52 UTC 对 concept A1 的"theory 数据那部分也要做激活"答：「是的，在定义 concept_instance 时候做」。
    激活出的条目不起名，条目本身留在 intro table【已定，作者 2026-11-21 02:48 UTC 对 concept B：「赞同声明实例时激活出的条目不起名，条目本身留在 intro table」】；用户要用时自己拿 concept 的 `X.q` 和实例的规则拼。
  - 激活出的每条带前提的条目，声明时再做一次判断，定出它在搜索里的标记（搜索计划；依据是作者 2026-11-20 17:14 UTC 对 concept A1 报的六处说「先全部按你建议来吧。我逐步把这边的设计交给你来做好了」）：
    只知道条目结论里的结构项是合法的结构时，能得到条目的全部前提，就记 `Safe_By_System`，与实例自己的规则同样对待；否则记 `Unsafe`。不报错不警告。判断在项上查，不做证明。
    一种条目不进 intro table，也什么都不留：化简后结论的结构项去掉头上的 major 链视图之后是变量的带前提的条目（如 `comm_group ?K ⟹ comm_group ?K`，它是讲任意结构项的规则，与不许用户登记的同类）。
    前提里的变量在化简后的结论里不出现的条目照样进 intro table，如视图被一个已有实例整块填上时的 `P ?a ⟹ lattice int.order`
    【作者 2026-11-27 05:13 UTC 对 concept B：「赞同"各处都不筛"，因为各处必须一样」「可以推翻 前提里的变量在化简后的结论里不出现的那种不进 intro table」；B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 第 5 节】。
    激活与这个判断由 B 区做成函数，命令在这里调用。命令不记、不读搜索用的任何键。
  - extraction rule 声明时的检查不查实例，`concept_instance` 不因 extraction rule 的回环报错，命令不为此加检查
    【作者 2026-11-21 08:23 UTC 对 concept B：「> 三处简化」「接受」；`CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 4 节"声明时的检查"，以那里为准】。
  - printing table 的行不由命令写：`concept_instance` 写体内实例的名字、实例上下文里的 definition 与 `notation` 写它们的条目时，只往表里（concept 的表或实例的表的"各部分"）写条目，
    printing table 的行由表算出（`CONCEPT_D_NOTATION_PLAN.md` 6.8 与 6.10，concept D 自决；C 区照办）。
    写条目之前都先过 D 区的"声明处的检查"（同一个类型上一个名字或符号只有一个意思，实例的表只添 key；`CONCEPT_D_NOTATION_PLAN.md` 6.16）：
    体内实例的名字在第 1 步查；实例上下文里的 definition、abbreviation 与 `notation` 在写下条目的那一刻查（分册第 1 节开头）。
  - **自动导入**，只对不带参数的全局实例做，其中带条件而常量是多态的不做（本节开头"导入"一条）。
    做导入的代码归 E 区，加载在本文件之后（`import_concept` 要读 family 与成员）。所以本文件有一个钩子 `Concept_Instance.Declared`（Isabelle 的 `Hooks`，state 是 `local_theory`），E 区在上面登记【concept C 定，concept E 2026-12-05 提议】。
    命令在这里调它，每个实例声明完都调，不定义常量的成员也调（5.6）；哪些实例自动导入、哪些只记成可以用 `import_concept` 打开，由 E 区判。
    钩子的参数 `{name, binding, theorem}`：`name` 是实例的名字（定义常量的实例是那个常量，不定义常量的成员是 `a.D`）；`binding` 是实例的 fact 所用的 binding，带声明处的位置；
    `theorem` 是给出它的 concept fact 的那条定理：定义常量的实例是 `of_concept`，不定义常量的成员是它的 fact；与交给 `Concept_Reasoner.add_instance_entries` 的 `theorem` 是同一条。concept 与结构项由它的结论读出。
    它排在存下这个实例的 `rewrites` 等式、登记它自己的 fact 之后，否则副本用不上这些等式、concept 前提也消不掉（E 区文件 5.3"导入处与触发"）。
    标了 `[concept_export]` 的 lemma 的副本照字面把原件的声明全挂上，所以这一步可能让 `concept_instance` 报错或让之后的 simp 不停机，这是定下的行为
    【作者 2026-11-22 17:10 UTC 对 concept E：「挂 export 是用户行为，用户需要知道自己在做什么。因此我建议不采纳」，答的是"会报错或不停机的声明对这种副本也不挂"】。
    例：group 里一条 `[concept_export, dest]` 的 lemma，它在某个实例上的副本没有前提，classical reasoner 拒绝这种 `dest` 规则，声明那个实例的命令就报错。
  - 打印结束提示（2.2）。提示里的命题照 Isabelle 平常的样子印：带条件的实例的 iff 印成 `=`（`monoid (capped ?n) = (0 ≤ ?n)`），A 区 2.2 例句里的 `⟷` 是示意；
    与 Main 的常量同名的谓词印成带 theory 名的长名（A 区 2.6 已记）。
  - **family 里不定义常量的成员**（不带任何条件的 refinement 成员，5.6）只做其中几件：绑定它的 fact、登记这条规则、做激活、打印 A 区 2.2 的第三种结束提示
    （先一行 `Defined no new constant: …`，再是 `Proved the concept fact` 与这条 fact）。
    第一行说的理由是共用类型：`Defined no new constant: comm_monoid shares the type of monoid, so the existing int.monoid is used.`
    【已定，作者 2026-12-09 16:47:34 UTC 对 concept C「好的，赞同」。原来的 `… has no components beyond those of monoid …` 在有了 `(no_type_reuse)` 之后理由不全：
    没有多出 component 的 concept 也可能拥有类型、定义自己的常量。A 区 2.2 的例句由 concept A1 跟着改】
    它的 fact 挂 `[intro!]`【concept C 定，2026-12-02】：这种成员没有 `if` 子句（5.2"实例的 intro rule 挂哪个 classical attribute"）；
    fact 带着前提 `concept (a.P ?xs)` 时，这条前提由结论反推得出，与 5.2 的 (c) 类同理。
    不建类型层的记录，不交蕴含，不绑 `of_concept`，没有 destruction lemma，`a.P` 的记录不动（不绑 `of_concept` 与没有 destruction lemma 这两点是与 B 区之间的约定）。
    登记这条规则与做激活是上面"激活"一条里的同一个调用，`rule` 与 `theorem` 都是它的 fact；声明时没有现成的实例上下文，由那个函数临时开一个。
    这种成员可以用 `context` 打开、可以带 `rewrites`（5.6"不定义常量的成员，它的名字能做什么"）；带了 `rewrites` 时还要存下 `rewrites` 等式，存下等式在激活之前。
    **接受的限制**【已定，作者 2026-11-27 04:25:48 UTC 对 concept B：「2. 是的 后来的声明不重做早先 fact 的激活」；B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 2.3】：
    这种成员的 fact 已经在 theory 里时（更早的实例放进去的），声明时不再激活，它自己的 `rewrites` 碰不到已存的条目。
    例：更早的实例已放进 `comm_monoid int.monoid` 与 `group (Units int.monoid)`，之后 `concept_instance int: comm_monoid rewrites e: "Units int.monoid = int_units"`，`group int_units` 不会存下。
    作者 2026-11-28 看过这个例子后：「好的，接受」。
    常见的一种：`int.monoid`、`int.ring`、`int: cring` 之后再声明 `int: comm_monoid rewrites …`。办法：这种成员声明在它那个节点之上的成员之前（B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 2.3）。
    上面"存下 `rewrites` 等式"一条里的补全做出来之后，这个限制对 intro table 不再存在：那条等式存下时，表里已有的 `group (Units int.monoid)` 补存成 `group int_units`；
    对 E 区导入的另几种副本（`simp`、`intro`、`elim`、`dest`、`iff`）照旧（B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 2.5）。
    它不带参数时自动导入与否，随它所接的成员（concept E 定，E 区文件 5.3"导入处与触发"）；它声明完也调上面"自动导入"一条里的钩子。
- **几个例子里各步怎样走。** 例子里 `comm_monoid` 是 `monoid` 加交换律；`comm_group` 是 `group + assumes cm: "comm_monoid \<S>"`，`cring` 是 `ring + assumes cm: "comm_monoid \<S>"`（类型设计 2.3 的写法）。
  - `int: group` 沿用已有 `int.monoid`：`monoid (group.monoid int.group)` 经视图等式变 `monoid int.monoid`，不再是 `X` 套着视图，表里有 `monoid int.monoid`，阶段二一步。
  - refinement 成员 `int: comm_monoid`（不定义常量）：目标是 `comm_monoid int.monoid`，构造一次，前提是裸的 `monoid int.monoid`，表里有，阶段二。
  - 带参数的新值 `group.sub`：一路没有规则，构造到根。
  - 逐叶子给的视图 `order (ordered_group.ord X)`：不变，构造。`where ord = int.order`："整个视图由一个项给出"的等式把它改成 `order int.order`，阶段二。
  - `zadd: comm_group where group = int_add.group`（family `int_add` 里只有 `int_add.group`）：规则留下裸的 `group zadd` 与 `comm_monoid (group.monoid zadd)`。
    前者由同类型来源的等式改写成 `group int_add.group`，表里有，阶段二关掉。后者经视图等式变成 `comm_monoid (group.monoid int_add.group)`；
    对得上的规则 `comm_group ?S ⟹ comm_monoid (group.monoid ?S)` 的前提 `comm_group int_add.group` 是来源上的 `D s`，它自己没有规则，与顶上的目标一起算正在构造的目标，这条规则不算可用，构造：
    `monoid (group.monoid int_add.group)` 由视图的规则与 `group int_add.group` 在阶段二关掉，用户只证交换律。
    family 里另有 `int_add.monoid` 时后者化成 `comm_monoid int_add.monoid`，没有对得上的规则，同样构造、同样只留交换律。
    已经有 `int_add.comm_group` 这条 fact、family 里没有 `int_add.monoid` 时：`D s` 有规则、不进列表，那条规则算可用，阶段二关掉，用户什么都不用证。
    `int_add.comm_group` 与 `int_add.monoid` 都有时后者是 `comm_monoid int_add.monoid`，那条规则对不上它；关掉它的是 `int_add.comm_group` 声明时激活存下的 `comm_monoid int_add.monoid`（类型设计 5.13 例 2 的样子），
    用户同样什么都不用证。这一种与 `int_add.ocg` 的例子一样，等第 7 步"激活"一条定了再核。
  - `(in group) subcg: comm_group where group = "sub H" if comm: … for H`，没有写 `if subgroup: "sub H"`：`concept (group.sub \<S> H)` 证不出，那条等式不生效，`group X` 拆成群的公理；写了就由那条假设关掉。
  - 不定义常量的成员没有 `X`：它的目标构造一次，得到的子目标都是关于别的结构项的，照"其他 `obj`"处理。
  - `int: group` 之后 `int: comm_group`，family 里没有 `int.monoid`：目标 `comm_group int.group` 构造出 `group int.group`（表里有）与 `comm_monoid (group.monoid int.group)`；
    后者对得上的规则 `comm_group ?S ⟹ comm_monoid (group.monoid ?S)` 的前提是顶上的目标，不算可用，构造：`monoid (group.monoid int.group)` 由视图的规则与 `group int.group` 在阶段二关掉，用户只证交换律。
  - `(in cring) csub: cring where r: "sub H" if …`（`sub` 是 ring 的体内实例）：目标换成 `cring (sub H)`，没有可用的规则，构造；`ring (sub H)` 就是假设 `r`；
    `comm_monoid (ring.monoid (sub H))` 对得上的规则前提是顶上的目标，不算，构造；`monoid (ring.monoid (sub H))` 由视图的规则与 `r` 关掉，用户只证交换律，不重证子环的幺半群公理。

**另外几条命令。**

- **`concept_family a`**【已定，作者 2026-11-14】：声明 qualifier `a` 从此是一个 family；之后 `concept_instance a: D` 定义 `a.D` 并有 5.6 的继承规则。没有这条声明的全局 `concept_instance a: D …` 只定义普通常量 `a`。
  family 里 `D` 是 refinement 又不带任何条件时不定义常量，`a.D` 只是 fact 的名字（5.6"refinement 的成员定义什么"）。
  `a` 已经是一个普通全局实例的名字时，这条声明报错，什么都不声明【作者 2026-11-22 10:35 UTC：「先有普通全局实例 x，后写 concept_family x，要报错」；文案在 10.1】。
  "已经是"连同导入进来的 theory 里的算；比的是 concept 的命令记下的实例名，HOL 自己的常量 `int` 不算；合并 theory 时不查。`a` 已经是 family 时再写一次不报错，也不改变什么。
  family 的名字只能是一个不带点的标识符。
  `a` 是任何一个 concept 的名字时，这条声明被拒绝：有 concept `ring` 时，`concept_family ring` 的成员 `ring.monoid` 会与拥有自己类型的 ring 的视图常量 `ring.monoid` 同名
  【作者 2026-12-06 10:46:20 UTC 对 concept A1 的提议「好的，赞同」，concept C 在它的转录里核过；文案在 A 区 10.1，检查由 A 区导出（`check_family_name`），命令在登记 family 之前调】。
- **`print_instances_of_concept <concept>`、`print_instances_of_family <family>`**【已定，作者 2026-11-14】：调试用，后者列出 family 下实际定义过的实例（`int.monoid`、`int.group`），未定义的节点（`int.semigroup`）不存在、不显示。
  输出只印实例的名字，一行一个，没有句子；没有实例时什么都不印（concept C 定，2026-12-02 报过作者）。名字不是 family 时的报错与两条命令的语法错误，文案在 10.1。
  `print_instances_of_family` 连不定义常量的成员一起印（`int.comm_monoid`）：它也是用 `concept_instance` 声明的、有名字的成员，`context int.comm_monoid` 写得出来【concept C 定，2026-12-02】。
- `import_concept`【已定，作者 2026-11-10；2026-11-11、2026-11-22 两次收窄】：纯导入命令。目标是带参数的实例，即参数表不空的全局实例（`if x: "类型"` 引入的参数也算）、带条件而常量是多态的全局实例（本节开头"导入"一条）与体内实例；必须先经 `concept_instance` 定义。
  带 qualifier 的视图在 `concept` 声明时自动导入，不带参数的全局实例在 `concept_instance` 证明结束时自动导入，都不经它；major parent 的视图不是导入处
  【作者 2026-11-11 07:33 UTC：「我认为对于 non-major parents 需要自动 import，在定义 the concept 时做」；2026-11-22 11:59 UTC 对 concept E，原话见本节开头"导入"一条；
  2026-11-30 08:20:48 UTC「赞同 major parent 的视图不算导入处」；E 区文件 5.3"导入处与触发"，以那里为准】。
  "这条命令的目标只剩带参数的实例"是由这几句推出的后果，不是他逐字说的。
  体内实例不论写没写 `for` 都算带参数的（它的结构项带着宿主的变量；concept E 的读法）。
  它只管把一个实例打开成导入处：对已经是导入处的实例再写一次，什么都不做（不带参数的全局实例声明时就已经是导入处）；视图仍然写不出来，命令的参数不放宽。
  concept 后来新增的规则由系统自动补到每个导入处，不靠再写一次这条命令。
  这条命令不能写在证明里，证明里用 `use_concept`。
  这三句以 E 区文件 5.3"导入处与触发""证明里的导入""保持最新"为准（那里标着作者 2026-12-02 定）。接受 `(in C)`。语义见 5.3，命名见 5.6。

### 5.2 `concept_instance` 【已定】

```
concept_instance int: group where carrier = "UNIV"  mult = "(+)"  one = "0"  inv = "uminus"
concept_instance (in group) sub: group where … if … for H :: "'a set"
```

- **子句的先后**【已定：`where … if … for …` 的先后，作者 2026-11-11；加上后来的几种子句之后的整条写法，concept C 定，作者 2026-11-22 06:59 UTC 授权；
  作者 13:33 UTC 对"`rewrites` 子句的位置"答「按你建议来」】：
  `concept_instance [(in C)] x: D [= 项] [where …] [rewrites 等式 and … and 等式] [if 条件 and … and 条件] [for 变量]`，后面接证明。
  每种子句都可以不写，至多写一次，只能照这个先后；`rewrites` 插在 `where` 与 `if` 之间，`= 项` 在最前（WHERE 计划第 2 节第 12 项"`concept_instance x: D = 项`"）。
  - `rewrites` 是自己的一个子句，不是 `where` 里的一项：写了 `名字: "项"` 之后照样可以接 `rewrites`，没有 `where` 也可以单写 `rewrites`。
    它的写法就是 Isabelle 的 `interpretation … rewrites` 那一种，原样沿用：等式用 `and` 连，每条可以带名字与 attribute；Isabelle 自己也要求 `rewrites` 在 `for` 之前。
  - 等式读入的时机：常量定义出来之后，在证义务的那个上下文里读（参数固定，宿主的 fact 与各条条件作为假设），所以等式里可以写新实例自己。
    等式里别的没见过的名字是这组等式的变量，不报错（`where` 的右边遇到这种名字是报错的，两处不同）。
    读等式时，实例的结构项的头常量要取它在那个上下文里的类型，否则多态的实例上等式与它的前提说的不是同一个类型。
    做法是读之前给这个常量加上它此刻的类型作约束（`Proof_Context.add_const_constraint`）；不定义常量的成员约束的是所接成员的常量。
    例：`fin: "'a set monoid" … rewrites "fin_car fin = True" if f: "finite (UNIV :: 'a set)"`，没有参数的类型带着 `'a`；不加约束时等式里的 `fin` 被读成 `'b set monoid`，用 `f` 证不出（原型里测过）。
  - 每条 `if` 子句必须有名字，由语法拦下（A 区 4.1；Bad syntax 的文案在 A 区 10.1）。`if` 子句现在不收 attribute。
- **`if K: "类型"` 的写法**【保留，作者 2026-11-19 在 concept A1 的会话里：「依旧保留 if K: "('a, 'm) group_scheme" 的写法」；他说的时候类型还写成 `_scheme`，现在写 concept 自己的类型】。
  `if K: "'a group"` 展开成 `for K :: "'a group" if K: "group K"`，子句名取变量名（作者 2026-11-11 23:44 UTC「批，糖用变量名作子句名也可以」）。
  - 展开出的条件用哪个 concept，按用户写的类型名认，不展开类型缩写地读：`if K: "'a comm_group"` 得到 `comm_group K`，不是 `group K`，尽管两者是同一个类型（refinement 与 major parent 共用类型）。
    用户自己的 `type_synonym` 不指任何 concept：`if K: "用户自己的类型缩写"` 按"不是 concept 的类型"报错，即使它展开后是某个 concept 的类型（concept C 由"按写的类型名认"推出的，concept A1 2026-11-21 确认；不是作者的话）。
    不展开再认的原因：从展开后的类型只认得出拥有这个类型的 concept，`type_synonym 'a cg = "'a comm_group"` 会被悄悄读成 `group K`，丢掉交换律。
    这种情形的报错另用一句，提示直接写 concept 自己的类型名（作者 2026-11-21「赞同两种情形各用一句」，并给了句式）；类型层给出"这个类型展开后的拥有者是谁"，供报错时点出候选。文案在 10.1。
    写了类型实参的实例目标（`concept_instance x: "int comm_group" …`）同样按写的类型名认；这与 header 里 `+` 项的读法是同一个（A 区）。
  - 它和有名字的子句 `if K: "group K"` 在词法上相同，区分的办法：引号里的字符串先按类型读，读不成再按命题读【已定，作者 2026-11-21 03:00 UTC 对 concept B：「赞同 C13 先按类型读，读不成再按命题读」】。
    读成 concept 的类型，就是引入结构参数的这种写法；读不成类型，就是有名字的命题，报的是命题自己的错。
    读成一个不是 concept 类型的类型时（如 `if x: "nat set"`）报错，不退回去当命题读【已定，作者 2026-11-21「赞同 if x: "nat set" 这种不是 concept 类型的写法报错」】。否则 `nat set` 会被当成关于自由变量的命题悄悄收下。文案见 10.1。
  - 这样引入的参数，在常量的参数里按书写顺序排在 `for` 变量之前；体内实例的宿主仍排第一【已定，作者 2026-11-21「赞同用 if K: "类型" 引入的参数，在常量的参数里排在 for 变量之前；体内实例的宿主仍排第一」】。
    例：`… if G: "'a group" and H: "'b group" for ι` 得常量 `emb G H ι`。
- family 的 qualifier 是命名空间（5.6）：family 里每个 (qualifier, concept) 至多一个常量；不沿 major 链自动建祖先常量【作者 2026-11-14；2026-11-30 09:31:53 UTC 再定不建，5.6】；
  新成员接在已有成员上时，给出的那部分字段值必须与它的相同（不一致报错，文案见 10.1），没给的沿用（5.6 的继承规则）。
  "相同"读作"经 selector Simpset 化简后相同"，比较的规则在 5.4"同一个字段经两条路给到时怎么比"【concept C 定，作者 2026-11-22 06:59 UTC 授权；作者 10:07 UTC 过目后：「1. 接受」】。
  family 里 refinement 的成员不带条件时不定义常量（5.6），"至多一个常量"在它那里是零个。
  `qualifier 命名的是一个结构，不是一个类型`：int 的加法 monoid 和乘法 monoid 要两个 qualifier（`int_add`、`int_mult`）。同一 family 下允许不相关 concept 的实例并存（`int.group` 与 `int.order`）。
  没有声明成 family 的全局 qualifier 只命名一个常量 `x`，再写一次 `x: D'` 是常量重定义（5.6 的表）。
- 常量定义**不**做 simp。"selector 作用在实例上等于什么"的等式（`monoid.carrier (group.monoid int.group) = UNIV`、`order.le (ordered_group.ord int.ordered_group) = (≤)`、`monoid.carrier (group.monoid (group.sub G H)) = H`）
  **不预生成、不挂 `[simp]`、不绑定名字**，由 **selector simproc** 现场合成【已定，作者 2026-11-17「赞同采用"每个 selector 一个 simproc、现场合成，配 Sledgehammer trigger"，取代预生成并挂 [simp] 的字段等式」】。
  这个做法是作者提出的：预生成要 N × M 条定理（N 个实例、每个类型 M 个字段），他提出「我建议，对每个 selector like monoid.mult 注册一个 simproc for `selector instance` 去根据 intance 去自动 in-time 合成 the rewriting rule，并对应地注册 sledgehammer trigger」「这样我们也不需要绑定了」。
  simproc 归类型层；下面记的是用户看得到的行为与作者的决定，机制以类型层计划为准。
  - **是什么**：每个 selector（`monoid.mult`、`order.le`，含视图常量 `C.q` 与 major parent 的视图 `C.P`）注册一个 simproc，模式就是 `selector ?x`
    （字段类型是带 n 个参数的函数类型的 selector 另注册一个带全部参数的模式 `selector ?x ?a1 … ?an`：simplifier 自底向上、按正在访问的子项取 simproc，只有 `selector ?x` 这个模式看不到后面的参数），
    挂在系统的 simpset 里，也装进 selector Simpset（5.3；"两处都挂"是 concept C 的推断：它取代的字段等式原先同时在这两处，向作者说的只是"在 simpset 里注册"）。simproc 看参数的头：
    - 是 `concept_instance` 命令定义出的常量（含带参数实例 `group.sub G H`），且这个字段的值在 `where` 里给出：按给出的值合成，`group.inv int.group = uminus`。
      整个视图用一个项给出时同理（selector 是视图常量），`ordered_group.ord int.ordered_group = int.order`，见 5.4。
    - 是实例的视图，那个节点有来源：等于来源（类型设计 2.5、2.8 第 3 项），`group.monoid int.group = int.monoid`；带什么条件见下面"带条件的 selector 等式"。
    - 是视图常量作用在别的项上（`P.f (C.q X)`）：被映射的字段给映射等式（3.3）；没被映射的叶子，`X` 是变量时不动，`X` 是实例时接上面两条给出值。
    - 其他的头不动，不做任何内核操作。

    谓词 `concept` **不在其列**【已定，作者 2026-11-17「赞同不包括」】：`concept t` 的等式按 4.1 只留在实例的 ML 记录里、不进任何 simpset。
    理由：包括的话 `simp` 会把 `concept (group.sub G H)` 无条件展开成 `if` 条件的合取，和已否决的"实例的 iff 挂 `[simp]`"（4.1）效果相同。
    用户要 `concept t` 时靠 `concept_fact`（7.1）：对象是变量或全局实例时沿规则证完；对象是带 qualifier 的视图项时用 7.3 第 (2) 类那条不带前提的 fact `concept (C.q ?c)`，无条件证完；
    对象是带参数的实例 `group.sub G H` 而上下文里没有 `group (group.sub G H)` 时，`apply concept_fact` 用实例的 intro rule，concept 前提递归去证，各条不是 concept fact 的条件留作子目标；作为 simproc 时它要么全证掉、要么不动，不会把目标展开。
  - **右边含模式匹配 λ 的字段**【作者 2026-11-10 收窄】：原形（`mul (prod \<S> H) = (λ(x1, x2) (y1, y2). …)`）不给，否则会把目标里的 `x *⇘P⇙ y` 展成 case 汤；
    simproc 只在参数写成显式元组时给分解归约形式 `mul (prod \<S> H) (x1, x2) (y1, y2) = (x1 * y1, x2 *⇘H⇙ y2)`（类型层的 `select_applied`），其余情形不动。
    导入做副本时与用户的 simp 里一样，显式元组由这个 simproc 化开，导入自己不做 case 分解（E 区文件 5.3"改写里的 case 分解：不做"，作者 2026-12-12 03:48:09 UTC 对 concept E「方案一」）。原始等式只作定义等式保留，不进 simp。
  - **缓存**：合成结果按 (selector, 实例) 缓存在该实例的 ML 记录里，用 `Unsynchronized.weak_ref`，GC 时失效、不进 heap【作者 2026-11-17「其实 Unsynchronized.weak_ref 也很好呀，在 GC 时失效不是很好吗？」】。
    - 每个 simp 调用里每个 selector 应用都会先查一次表；作者接受，并允许「积极地 shortcut」。
    - 带参数的实例缓存的是参数为 schematic 变量的那一条，用时实例化；各种等式挂在哪条记录上、key 是什么，见下面规矩 (2)。
    - 命中率与合成的耗时在原型里实测；命中率太低而合成又不便宜时改回普通引用、挂在实例记录上（实现层面）。
    - **缓存的三条规矩**（实现层面；类型层计划以这里为准）：
      - (1) 缓存的定理只由定义式、accessor 定理、视图的定义经内核推理得到，不在用户的 simp 上下文里改写出来；命中后用时 transfer 到当前 theory。
        怎样做到：合成是在以后某次 `simp` 里才发生的，那时手里没有记录当初那个阶段的 theory，而存下的定理按惯例是 trim 过的，内核的 match、instantiate 拒绝 trim 过的证书。
        所以命中时先查缓存的定理能不能 transfer 到当前 theory（`Context.subthy_id`）；能就用；不能就在当前上下文里重新合成，新定理所在的 theory 是旧的子 theory 时才替换缓存。
        否则在兄弟 theory 或同一 theory 的后续阶段里用到缓存，`simp` 会因 "not a super theory" 中止。合成放在 `Synchronized.var` 的加锁区之外做，否则从同一张表取两段拼接时会死锁，而且所有 `simp` 线程会在这条记录上排队。
      - (2) 放在哪、key 是什么：selector 作用在实例上，放实例记录，key 是 selector；经视图读实例，放实例记录，key 是（selector，视图常量的链）；变量上的映射等式，放 concept 的记录，key 是（selector，视图常量）。只缓存不依赖上下文的结果。
      - (3) 表是 `Synchronized.var` 装弱引用。
      - 一次填充是一个受限的单元；到达步数上限或失败的填充什么都不存，下一次访问重做（B 区文件 7.1；细节归类型层）。
    - 测试：两个兄弟 theory、两个处在不同阶段的并行证明，各自对同一实例 `simp` 同一 selector，都成功。
  - **用户没法点名用这些等式，只能写 `simp`**【作者 2026-11-17「接受用户没法点名用这些等式，只能写 simp」】。
    - Sledgehammer 由一个 fact trigger 得到它们，名字表达式是 attribute `concept_selector`，**一律用写项的形式** `[[concept_selector "<项>"]]`，不挂在 fact 上，也不两种混用
      【作者 2026-12-10 11:03:36 UTC 对 concept A1「赞同甲」（甲即"一律写项"；它取代 11-17 批的 `int.group[concept_selector monoid.mult]`，那种写法对视图项、未起名的假设写不出）；细节归 concept A1（A 区文件 3.5）】。
      例：`[[concept_selector "group.inv int.group"]]`，读回的是 `group.inv int.group = uminus`。
      trigger 照 `concept_fact` 的先例用 `Roundtrip_Syntax` 印这个项，attribute 读 `[[…]]` 里的项时先用它的读法，所以交出去的名字一定读回原来那条等式；读不回来的候选不交（concept A1 照作者同一条批准改，contrib/concept `edf6f72`；包里的规则见 `CONCEPT_AGENT_README.md` 第 5 节）。
      实测（2026-12-09，`tests/Instance/Core_Test.thy`）：MePo 从 trigger 拿到的正是这个名字，`metis` 用它重放得出，不用它重放不出。
    - `concept_selector f` 作用在任何一条 concept fact `C t` 上：结构项 `t` 从它所作用的那条 fact 里读，带前提的实例的 iff 也算（它的左边是 `C t`）。
      视图项不需要新语法，用视图的 concept fact，即已有名字的字段的规则 `C.q`：`ordered_group.ord[OF int.og, concept_selector order.le]`、`group_hom.G[OF h, concept_selector monoid.carrier]`。
      这样拼出的表达式能原样重放：`metis group.monoid[OF zg, concept_selector monoid.carrier]` 证得出 `monoid.carrier (group.monoid zg) = UNIV`（2026-12-09，同一测试文件）。
    - **第二种写法 `[[concept_selector "<项>"]]`：把项直接写进去**【已定，作者 2026-11-21 03:27 UTC 对 concept A1：「赞同新增"把项写进去"这种写法」；细节在 A 区文件 3.5，由 concept A1 维护】。
      它返回 selector Simpset 的 simproc 在这个项上给出的那条等式，右边再由 selector Simpset 化简下去，不另外假设什么，`concept _` 前提照留；simproc 什么都不给时报错。写法与 `[[concept_fact "P"]]` 同一种。
      所以要化简几步才读到值的字段也是一条等式（WHERE 文件第 3 节第 5 项；作者 2026-12-10 13:24:00 UTC 对 concept A1「批准 两件都批」，contrib/concept `0229924`）。
      它管没有现成 fact 可挂的等式：隔着视图读字段 `[[concept_selector "monoid.mult (group.monoid int.group)"]]`，实例的视图等于来源 `[[concept_selector "group.monoid int.group"]]`。
      作用在 fact 上的写法 `h[concept_selector f]` 的意思就是 `[[concept_selector "f t"]]`，`t` 从 `h` 里读；`f` 与 `t` 类型对不上时，用户看到的是 Isabelle 自己的类型错误。
      `h` 里读不出结构项时报两行的 `Not a concept fact: …`（文案在 A 区 10.1）。
      把成员本身写成项，得到同一类型的两个成员之间的等式：`[[concept_selector "sub.comm_monoid G H"]]` 给出
      `concept (sub.comm_monoid ?G ?H) ⟹ sub.comm_monoid ?G ?H = sub.monoid ?G ?H`（5.6"refinement 的成员定义什么"）。`concept_instance` 命令不为这条等式绑 fact 名
      【这几点是 concept A1 定的，作者 2026-11-22 07:04 UTC 交给它：「按你建议来，建议单独 run Opus agent team 讨论，讨论后自主决定」；全文在 A 区文件 3.5 与 10.1，以那里为准】。
    - **trigger 的范围**【已定，作者 2026-11-17「赞同 R6 附带的放宽」】：除了"selector 和实例常量同时出现"，视图常量作用在任何结构项上时也触发，包括块里的 `\<S>`，
      例如 `ordered_group.ord[OF ordered_group_axiom, concept_selector order.carrier]` 给出 `order.carrier (ordered_group.ord \<S>) = monoid.carrier (group.monoid (ordered_group.group \<S>))`（右边印出来时 major 链的视图隐藏）；Sledgehammer 于是在 `simp` 本来就有映射等式的地方也拿得到它们。
      凡是走 simproc 的等式都必须有对应的 fact trigger（A 区文件 3.5）。
  - **带条件的 selector 等式**。绝大多数 selector 等式是从定义直接算出来的，没有条件。带条件的有这几种，条件都形如 `concept _`（条件为什么只可能是 `concept _`，见 5.3 开头的原则）：
    整个带 qualifier 的视图由参数或依赖参数的项给出时的整体等式，如 `concept K ⟹ group_hom.G (id_hom K) = K`（5.4）；
    实例的视图等于来源的等式，两边隐藏字段不都是字面上的 `True` 时（5.6；类型设计 2.5）；
    整个视图由一个带条件的项 `K` 给出时，节点的等式从这个视图下面化到的各节点的来源里，从 `K` 到那个节点的那串视图都是 major 链的视图的那些（hom 的层级；类型设计 2.5、2.8）。
    那串视图里有带 qualifier 的视图的来源不在其中：等式两边的隐藏字段都是字面上的 `True`，没有条件（类型层计划 6.5，以那里为准）。
    （同一类型的两个成员之间的等式也带 `concept _` 前提，但它只由 attribute `concept_selector` 给出，simp 不拿它当改写规则（5.6），所以不算带条件的 selector 等式。）
    simproc 可以返回带前提的等式：作者指出「simproc 是可以返回 conditional rewriting 的，也可以把 the condition 的 discharge 交给 the simplifier」；
    返回的定理经 `mk_procrule`（`src/Pure/raw_simplifier.ML`）用 `decomp_simp` 拆出前提，之后和普通条件改写规则走同一条路，前提由 simplifier 的 prover 去证。
    做法是作者提的"尽力"（「这个优化只是尽力，如果能消掉就消掉了，消不掉就留下返回 conditional rewriting」）。
    **selector simproc 里不调 `concept_fact` 的搜索**【concept B 定；作者 2026-11-22 13:07 UTC 把这件事留给它定：
    「这个必须我来定吗？我是想留给你去自主定，如有需要可以 run Opus agent team 来专题讨论」；它放宽作者 2026-11-17 批的"simproc 自己先证条件"那一步，再加回这类优化是新的决定】：
    - 它返回的等式上，只有类型层由声明推出的定理消得掉的前提才被消掉。现在有两种（是例子，不是封闭的清单）：结构项的隐藏字段是 `True`；前提由等式的另一条前提经类型层存着的蕴含推出。
      它从不查它所在的证明上下文里的 concept fact（intro table 与 simp 的本地假设）。
    - 其余的前提都留在返回的等式上，由 simplifier 的 prover 去证，与任何条件改写规则一样。
      在用户的 `simp`、`auto` 里，证 `concept _` 前提的是 theory 的 simpset 里的 solver `concept_fact`，它跑完整的搜索；用户自己有一条左边匹配 `concept t` 的规则时，那条规则先改写前提。
      在 selector Simpset 里，证它的是那里的 solver `concept_condition`（5.3）：它跑不留条件的搜索，搜索用到的规则自己的条件由 simplifier 在它的步数之内证；证不出时这个前提不关，那条等式就不用。它不改写任何东西
      【作者 2026-11-27 03:20 UTC 对 concept B：「赞同允许条件，不另设 0 的限制」；B 区文件 `CONCEPT_FACT_ENTRY_PLAN.md` 3.2】。
      C 区靠它消 `concept _` 条件的几处（5.1 第 4 步，5.6"命令怎么用它"第 4 步）都不靠它拒绝带条件的推导：结论不变，只在 simplifier 证得出所留条件时多消掉一些。
      两处的搜索看到的，都是前提被当时生效的 simpset 改写之后的样子。
    - selector Simpset 只经 `Simplifier` 的 conversion 与 tactic 使用（`Simplifier.rewrite`、`simp_tac`、`asm_full_simplify` 之类），它们的 prover 会去证前提。
      不用 `Raw_Simplifier.rewrite0`、`Raw_Simplifier.rewrite0_rule`：它们的 prover 只拿已有的前提去消，带条件的等式在那里用不上。

    simproc 内部从不调用户的 simp；用到的化简只有 selector Simpset 的。条件消不掉时这一处不改写，项保持原样；能否消掉取决于上下文里有没有相应的 concept fact，没有完备性保证。
    条件只以目标里尚未引入的 `⟹` 前提或 simp 的本地假设存在时，`concept_fact` 也看得到它们（作者 2026-11-17：「能看到。这些代码正在实现中」；机制是会话 `generic mksimps` 做的通用 mksimps，simplifier 收前提时把形如 `C t` 的登记进 intro table，7.1）。
  - `concept_instance` 里写的 `rewrites` 等式不受影响，照旧登记为 simp（5.1）。
- intro rule 由 `concept_instance` 给出，存在 intro table 里。
  - **实例的裸名上绑一条 fact**【已定，作者 2026-11-11 定裸名；2026-11-16 定绑的内容】：
    没有前提的实例绑 intro rule 本身，如全局 family 实例 `x.D : D (x.D)`（`D` 是 refinement 又不带条件时是 `x.D : D (x.P)`，`P` 是拥有这个类型的 concept；
    `x.P` 的隐藏字段不是 `True` 时是 `x.D : concept (x.P ?xs) ⟹ D (x.P ?xs)`，是 `True` 时没有这条前提，5.6）；
    有前提的实例（体内实例、全局带 `if` 的实例）绑它的 **iff 形式**（4.1），体内 `C.x : D (C.x ?S ?a) ⟷ C ?S ∧ ⟨各条 if 子句⟩`，无 family 的全局带参数实例 `x` 同理。
    体内实例的 iff 里 `C ?S` 那一项只在用户写的条件推不出它时有（下面"体内实例的宿主前提"）。
    分开前提的规则 `C ?S ⟹ if 前提 ⟹ D (C.x ?S a)` **只存在于 intro table 里，没有名字**【作者 2026-11-16】；它另按有没有 `if` 子句声明成 `[intro]` 或 `[intro!]`（下面"实例的 intro rule 挂哪个 classical attribute"）。
  - **体内实例的宿主前提：用户写的条件已经推得出它时，不写进规则**【方向与判断的办法已定：作者 2026-11-21 12:25 UTC 提出，2026-11-22 05:24 UTC 定办法；判为推得出之后改什么，concept C 定，见本条"判为推得出之后改什么"】。
    作者：「如果 group \<S> 已经在例如 group (\<S>.sub H) 中被蕴含了，是不是我们可以合并掉 group \<S>？我认为 concept_instance 的自动化设施需要有一个确定性的关于此的推理」；对算法的要求是「确定性且 efficient」。
    例：`concept_instance (in group) normal: group where subgroup: "sub N" if conj: … for N`。照上面的形状，规则是 `group ?G ⟹ group (group.sub ?G ?N) ⟹ conj ⟹ group (group.normal ?G ?N)`；第一个前提由第二个推得出（`group.sub.ambient`）。
    - 判断的办法：先把用户写的条件（各条 `if`，以及 `where 名字: "项"` 带的那一条）交给 assumption destruction 连同激活拆开，这时上下文里还没有宿主的 fact（作者「赞同先拆用户写的条件，再把宿主的 fact 放进上下文」）；
      然后对 `C \<S>` 跑 `concept_fact`，证得出就判为推得出（作者「建议要跑 concept_fact 的搜索，所以基本上是完整的 assumption destruction + activation + concept_fact」）。
      它依赖不靠深度与广度上限的 assumption destruction（B 区的停机设计，`CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 4A 节）；新的拆解要能对一组假设单独跑一遍（作者：「对」）。
      只沿 `ambient` lemma 走的判断办法作者认为太弱（「我感觉太弱了」），没有采用。
    - 判断用的上下文从 theory 另建：固定 `\<S>` 与 `for` 变量，只假设用户写的条件。宿主的块里的假设（宿主的 fact，header 的各条假设拆出来的东西）不在里面，否则判断恒为"推得出"。
      所以判断看得到的是 theory 里存下的内容（激活列表、导出的条目、`[concept_intro]` 登记、导入副本），加上它自己拆用户的条件放进去的条目。
      它多出的成本是把用户写的条件再拆一遍、再做一次搜索。
    - 代价【作者 2026-12-12 09:16:45 UTC 在会话 B3 里签收：「第 6, 8, 9, 10 条签收」，第 6 条是它】：判断按声明那一刻 theory 里已有的内容做，所以同一段声明在不同 theory 里可能一个带宿主谓词、一个不带。
      两种都推得出 `C ?G`：`ambient` 在两种下都有，名字与内容不变。差别只在 iff 里多不多这一项、`xOF` 填前提时多不多一个位置；声明之后不再变。
    - 用户写的每条条件照写的先后各作为一次拆，由 `Thm.assume` 交进去，不经 `note_thmss`；然后对 `C \<S>` 跑从不展开带条件规则的那个搜索
      （与 selector Simpset 的 solver `concept_condition` 是同一个不留条件的搜索，B 区为它留着那个入口；`CONCEPT_DEFINING_CONTEXT_PLAN.md` 4A.3，concept B 照授权定，写进计划是作者 2026-11-22 17:14 UTC 准的：「可以把停机方案写进计划」）。
    - 这几次拆的上限固定为 50【已定，作者 2026-11-23。先对 concept A1 定为 30：11:56 UTC「建议仅在此处，固定 the 宽度 limit 为 30，这样对于用户（默认 300）会更加安全」，12:11 UTC「定」；
      14:35 UTC 对 concept B 改成 50：「那里的 limit 我原本说的是 30，现在也建议调整到 50」】。
      数的东西与 `concept_extraction_limit` 相同，每条条件各自算；它不可配置；到了就停，不报错、不出 warning（怎样数归 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 4A.3）。
      被上限拦下的后果只是 `C \<S>` 证不出、判为推不出，宿主前提照旧留着。上限是固定的常数，所以判断的结论不随配置项 `concept_extraction_limit` 变。
    - 用户写的几条条件共用判断的这一个临时上下文【concept B 定；`CONCEPT_DEFINING_CONTEXT_PLAN.md` 4A.3"判断宿主前提的上限"】：
      被上限拦下的工作照平常的规矩记在这个上下文里，后一条条件碰到表项时接着做前一条条件被拦下的工作，用它自己的计数；判断结束，这个上下文连同记着的东西一起丢。
      碰到上限时，判断的结论仍可能随用户书写条件的先后变；方向都是留着宿主前提。
    - 判断由 B 区的一个函数做，命令只调它（B 区的设计，作者没有逐条看过）：
      `Concept_Fact.host_premise : theory -> {host: term, conditions: term list} -> thm option`，证得出交回 `SOME (w₁ ⟹ … ⟹ wₙ ⟹ C ?S)`，否则 `NONE`。
      判断里对 selector Simpset 的每次调用限的是步数、不是时间（B 区文件 7.1），所以同一份输入、同一个 theory 内容判出来的结论每次相同，不随机器与负载变。
      `simp_depth_limit` 不在这些调用里固定【作者 2026-11-22 15:29 UTC 对 concept B：「> selector Simpset 的 depth」「那我觉得不用做了，别过度设计」】：判断的结论只在用户把它设成 0 或极小的值时才会变。
    - **判为推得出之后改什么**【concept C 定，2026-11-23；作者 07:56 UTC：「赞同开一个 Opus 讨论小组核查后定」；偏离作者此前原话的三处列在下面，作者 11:56 UTC 都接受了】：
      - 实例的前提表：用户写的各条条件，照书写的先后（`名字: "项"` 带的在前，然后各条 `if`）；判为推不出时最前面加宿主谓词 `C \<S>`，判为推得出时不加。
        它不是 simplifier 的前提表（B 区 7.1、E 区 5.3 里说的"前提表"是那一个）；本文件说到这张表都写"实例的前提表"或"这张表"。
        用户写的条件从不删、不换序，即使其中一条是多余的。
        这张表不是激活出的条目所带的东西：那些条目带的是 `concept (实例项)` 一条前提（5.1 第 7 步"激活"）。
      - 隐藏字段、裸名上的 iff、intro table 里的规则都照这张表造，不照别的。隐藏字段存表里各条的合取，只有一条时就是那一条；
        iff 是 `D (C.x ?S ?a) ⟷ ⟨那个合取⟩`；规则是 `⟨表里各条⟩ ⟹ D (C.x ?S ?a)`；xOF 的位置就是表里各条，照先后。
        用户写的某条条件本身是合取时，xOF 照存下的这张表拆，位置才对得上（已告 concept A1）。
      - 表存在哪里、怎么取【concept C 与 concept A1 2026-11-23 约定，是两个会话之间的接口】：存在类型层的实例记录里。
        命令把表交给类型层定义实例的入口（参数 `premises: term list`），每一项是表里的一条，已经写成隐藏字段里的样子，用实例的参数表示。
        类型层照它拼出隐藏字段的值（空表是 `True`，一条就是那一条，几条是右结合的合取 `e₁ ∧ (e₂ ∧ … ∧ eₙ)`）并把表原样存下；查实例交回的记录里有 `premises: term list`，另有拼好的 `constraint: term`。
        xOF 遇到 `D (c args) ⟷ R`、`c` 查得到时，取表的条数 n，沿 `R` 的右脊正好拆 n - 1 次，某一条本身是合取时不被拆开；n 是 0 或 1 时不拆；查不到的照原来的办法。
        唯一的一条是字面的 `True`（`if c: "True"`）时拼出来仍是 `True`，照旧算没有条件，不另设检查。
      - 判断做在 5.1 第 1 步的末尾、第 2 步之前，因为隐藏字段是定义实例的输入。
        判为推得出时判断交回一条定理 `w₁ ⟹ … ⟹ wₙ ⟹ C ?S`，`w₁ … wₙ` 是用户写的全部条件，照表里的先后；推导没用到的条件是一条空前提，所以这条定理的陈述只由声明决定。
      - destruction lemma 在两种结果下名字与陈述都相同：`C.x.ambient : concept (C.x ?S ?a) ⟹ C ?S`，加上用户写的每条条件一条。命令声明它们的先后是 `ambient` 第一，然后是用户写的各条条件，照表里的先后。
        `C \<S>` 在表里时 `ambient` 是隐藏字段等式的一个投影；不在表里时，先由隐藏字段等式取出用户写的各条条件，再接判断交回的那条定理。判断交回的定理只用在这一处。
      - 各条定理怎样做出：证完的 `D X` 照普通的办法离开义务的上下文，带着 `C ?S` 与用户写的各条条件作前提；
        5.1 第 7 步做 `of_concept` 的那个函数把每条前提经陈述它的那条 destruction lemma 换成 `concept X`（`C ?S` 经 `ambient`），得到 `of_concept`；
        规则与 iff 再由 `of_concept` 与隐藏字段等式做出，所以它们的前提正是存下的那张表。判断的结果只经 `ambient` 进来，不另写一个专门去掉宿主前提的导出函数。
      - 不变的：常量、它的类型与参数（宿主仍排第一）；证义务的上下文（照旧假设 `C \<S>` 与用户写的条件）与证明义务；实例上下文；`of_concept` 的陈述；导入副本；存下的 `rewrites` 等式的前提；
        视图等式带的条件（体内实例的隐藏字段从不是 `True`：没有条件时存宿主谓词，有条件时至少存一条用户写的条件）；classical attribute 照旧按有没有用户写的条件定。
        没有条件时判断总是推不出：判断用的上下文里什么都没有假设，而没有规则能对一个变量下结论。
      - 不存标记，不加提示，不加检查。结束提示印的 iff 与 `thm C.x` 显示是哪一种结果。
      - 例 `normal`（`where subgroup: "sub N" if conj: … for N`，判为推得出）：表是 [subgroup, conj]；隐藏字段 `concept (group.normal G N) = (group (group.sub G N) ∧ (∀x h. …))`；
        iff `group.normal : group (group.normal ?G ?N) ⟷ group (group.sub ?G ?N) ∧ (∀x h. …)`；规则 `group (group.sub ?G ?N) ⟹ (⋀x h. …) ⟹ group (group.normal ?G ?N)`；
        `group.normal.ambient : concept (group.normal ?G ?N) ⟹ group ?G` 照旧；手写时是 `group.normal[xOF s c]`。
        `sub` 的条件都不是 concept fact，判为推不出，规则带宿主前提。
      - 用户自己写了宿主的 fact（`if g: "group \<S>" and p: "…"`）：判为推得出，表是 [g, p]，iff 的右边是 `group ?S ∧ ⟨p 的内容⟩`。`C.x.ambient` 与 `C.x.g` 陈述相同，两条全局的 destruction lemma 都在。
        实例上下文里两个名字都不绑（assumption destruction 不绑任何名字，分册第 1 节 assumes 一条"拆出的部分不起名"）。
        `ambient` 排第一只管拆的次序：先到的那条走第一阶段，后到的因为陈述相同被跳过（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.1"去重"）。
      - 判断不是逻辑蕴含，它是那个从不展开带条件规则的搜索：两条条件合起来才推得出宿主、宿主只在视图之下，这类情形判为推不出，宿主前提照旧留着。
      - 结果随声明处 theory 的内容而定，定下之后不变：之后登记的规则与 theory 合并都不改变已声明的实例。
        同一段声明在内容不同的 theory 里可以得到不同的 iff、规则与 xOF 位置，两种都正确；照另一种形状手写的 `C.x[xOF …]` 得到普通的报错。
      - 没有采用的两种。只改规则与 iff、隐藏字段照旧存宿主谓词：用户看到的完全相同，但要维护两张表，"iff 的右边就是隐藏字段存的内容"（A 区 4.1）会变假；判断的结果还要进到规则与 iff 里。
        只有 intro table 里的规则去掉宿主前提、iff 与隐藏字段不动：保住了 iff 的原样，但规则的名字是对裸名做 xOF、求值后要正好是这条规则，这时对不上；`thm C.x` 还印着 `C ?S` 而搜索用的规则没有它。
      - 偏离作者此前原话的三处【作者已接受：concept A1 把这三处连同例子 `normal` 原样报他，他 2026-11-23 11:56 UTC 答「1. 接受」「2. 接受」「3. 接受」】：
        iff 的右边在判为推得出时没有宿主那一项（A 区 4.1，作者 2026-11-16 确认的是"宿主前提加各条 `if` 子句"）；
        体内实例隐含的 `if "C \<S>"`（A 区 2.5，2026-11-10）变成有条件的，隐藏字段里也不存；
        xOF 少一个位置。
      - 原型里实测过的（2026-12-03，接上 reasoner 之后；测试同 5.1 第 4 步末条）：
        `名字: "t"` 带的条件推得出宿主（`(in group) part: group where subgroup: "group.sub \<S> H" if extra: "H ≠ {}"`：iff 的右边没有 `group G`，`group.part.ambient` 照旧在）；
        用户自己写了宿主的 fact（`(in group) own … if g: "group \<S>"`：表只有 `g`，`ambient` 与 `g` 两条 destruction lemma 都在）；条件都不是 concept fact 时表里有宿主（`group.sub`）；
        判为推得出时照样交宿主的那条蕴含（`at_sub: "'a pointed" where monoid = "\<S>" … if s: "group (group.sub \<S> H)"`）。块内与 `(in C)` 两种写法都测了。
        声明时的实例上下文从 theory 建起、导出的条目只带 `concept (实例项)`：2026-12-09 实测（`Core_Test_Reasoner.thy` 里带条件的 `(in monoid) mwp`），`rewrites` 补全的条目的前提正好是 `concept (monoid.mwp ?S)` 与那条规则的前提，没有宿主。
        item rule 落地之后，这类实例的激活本身不往表里存条目（探针里带条件的 `(in group) gs` 在表里只有它自己的规则），看得到的只剩补全的条目。
  - 用户要引入 `D (C.x S a)` 时有三种写法：`proof concept_fact`；`C.x[xOF …]`（第 9 节）；`unfolding C.x`。
    `proof concept_fact` 用实例的 intro rule：规则里的 concept 前提全部由它闭合，不是 concept fact 的条件留成子目标。
    concept 前提指宿主前提（它在规则里时），以及用户写的条件里本身是 concept fact 的，如 `subgroup: "sub N"` 带的 `group (group.sub G N)`。
    有一条 concept 前提闭合不了时它失败，不留部分进展，这时用后两种写法。
  - 常量名和 fact 名是两个名字空间，`thm int.group` 读作"int.group 是群"；和导入副本 `int.group.assoc` 并存。
  - 体内实例在祖先节点上的 fact（`monoid (group.monoid (group.sub ?G ?H))`）**不**静态绑定，由 `concept_fact` 推。没有 `.intro` 名，也不另绑 `.iff`（日常只用 destruction lemma，4.1）。
  - 除了 5.2 到这里为止说到的常量和 fact，命令不定义别的常量、不绑定别的 fact。
  - **原子的 intro rule 声明为 `[intro!]`，不挂 `[simp]`**【已定，作者 2026-11-10 提出 `[simp, intro!]`，11-11 去掉 `[simp]`】：全局不带参数实例的裸名 fact（`int.group`）是原子 fact，`intro!` 安全、免费；
    带前提的实例裸名上的 iff **不挂任何 attribute**【已定，作者 2026-11-16「不挂 [simp]，iff 不挂任何 attribute」】。
  - **实例的 intro rule 挂哪个 classical attribute，按有没有 `if` 子句分**【已定，作者 2026-11-18】：不带 `if` 子句的挂 `[intro!]`，带 `if` 子句的挂 `[intro]`。逐类：
    - (a) 全局不带参数的实例，`group int.group`，`[intro!]`（就是上面那条原子 fact）；
    - (b) 全局带参数、不带 `if` 的实例，例如 `concept_instance int_mod: ring … for n` 的 `ring (int_mod ?n)`，含变量但没有前提，`[intro!]`（作者「赞同全局带参数、不带 if 的实例（例如 ring (int_mod ?n)），含变量但没有前提，挂 [intro!]」）；
    - (c) 体内不带 `if` 的实例，规则只有宿主前提，`C ?S ⟹ D (C.x ?S ?a)`，`[intro!]`（作者「确认你上一条消息里那张界线表。但建议 体内不带 if 的实例，只有宿主前提，也算有前提，挂 [intro!]」；它的结论经 `ambient`（4.1）反推出唯一的前提，用了不丢失可证性）；
    - (d) 带 `if` 的实例，体内的 `C ?S ⟹ ⟨各条 if⟩ ⟹ D (C.x ?S ?a)`（`C ?S` 只在用户写的条件推不出它时有）与全局的 `⟨各条 if⟩ ⟹ D (x ?a)`，都是分开前提、只在 intro table 里、没有名字的规则，
      挂 `[intro]`（作者「我认为挂还是要挂的，但可以有条件的只挂 `[intro]` 无条件的挂 `[intro!]`」）。
    - 依据（Isabelle2026 源码，路径相对 `contrib/Isabelle2026/src`；探针 `ai-artifacts/concept_unary_C_probes/Intro_Priority_Probe.thy`，在 stock HOL 上，不含 concept，不提交）：
      classical reasoner 先按类别排，safe rule（`[intro!]`）整类先于普通 rule（`[intro]`），一条 safe rule 用上后不回头换别的规则（`Provers/classical.ML:581-595`、`:645-650`）；
      `blast` 也先试 safe rule，用上的那条没有实例化目标里的未知量时不回头换别的规则，实例化了未知量时回溯后还会换（`Provers/blast.ML:936-1005`）；
      同一类内部按会产生的新子目标个数从少到多，个数相同时后声明的先试（`Pure/bires.ML:86-102`、`:204-207`，`classical.ML:268-269`）；`[intro! n]` 里的数字不影响这个顺序。
      实测：一条带两条前提的 `[intro!]` 规则抢在一条不带前提的 `[intro]` 规则之前，`auto` 留下它拆出的子目标、`blast` 失败；两条都是 `[intro!]` 时前提少的先用，即使前提多的那条声明在后；
      两条都是 `[intro]`、前提少的那条走不通时，`auto`、`blast` 都回溯到另一条证完。这一组不论先试哪条都会成功，所以它实测到的是会回溯；`[intro]` 之间"前提少的先试"是读源码的结论。
      所以带 `if` 的规则若挂 `[intro!]`，会堵死用户另写的、条件更容易而不能反推的普通规则，而它没有名字，用户无法用 `del:` 局部去掉；挂 `[intro]` 没有这个问题。
    - **接受的后果**：
      - (1) 带 `if` 的规则只在 `auto` 的搜索阶段用，那个阶段要么把目标完全证掉、要么不留任何进展（`Provers/clasimp.ML:147-159`；实测：前提证不出时 `apply auto` 失败、目标原样），
        所以 `auto` 不会把 `if` 条件拆给用户看，要看就写 `apply concept_fact`（规则里的 concept 前提闭合得了时；否则见上面"三种写法"）；
      - (2) 普通 rule 用合一而不是匹配（safe 步骤用 `Bires.bimatch_from_nets_tac`，普通步骤用 `Bires.biresolve_from_nets_tac`，读源码的结论），目标的结构项是未知量（如 `group ?X`）时会被实例化成实例项去试，可回溯，和 2.3 里原子 fact 在非 safe 阶段的行为同类；
      - (3) 体内不带 `if` 的规则挂了 `[intro!]`，用户另写的、结论相同的普通 `[intro]` 规则要到 safe 阶段之后才有机会，那时目标已变成等价的宿主 fact `C S`，那条规则已经对不上它；
        实测（规则 `Q3 n ⟹ V n` 挂 `[intro!]`，`Q1 n ⟹ V n` 挂 `[intro]`）：`auto` 把 `Q1 5 ⟹ V 5` 变成 `Q1 5 ⟹ Q3 5` 就停下，没有证掉，而 `[intro]` 那条规则本来一步可证。
        对应到 concept（推断，concept 上未测）：用户有 `[intro]` 规则 `P ?S ⟹ D (C.x ?S ?a)` 时，`auto` 在目标 `P G ⟹ D (C.x G a)` 上留下 `P G ⟹ C G`，要证完得显式点名那条规则；
      - (4) `safe`、`clarify` 只用 `[intro!]` 的那些，`blast`、`fast` 与 `auto` 的搜索阶段两种都用；
        `clarify` 用三种 safe rule：不带前提的，恰好产生一个子目标的，产生两个子目标而其中一个当场关掉的（`classical.ML:601-623`），(a)(b)(c) 三类都在其中；
        实测：`clarify` 把 `V 5` 变成 `Q3 5`，`safe`、`blast` 证完 `V 0`；
        视图的规则仍不进 classical reasoner，`monoid (group.monoid (group.sub G H))` 照旧靠 `concept_fact`（2.3）。
    - **和 solver `concept_fact` 的先后**（作者问「auto 中会先调用我们的 simproc，之后再这些 intro rules 是吗？」，是；它现在是 solver，不是 simproc）：`auto` 最先对所有目标跑 simp，各条 `if` 条件都能由 simp 证掉时目标在那里就证完，这些规则不出场；
      simp 证不出目标有两种原因：某条 `if` 条件要靠 simp 之外的推理，或者 `concept_fact` 推不出规则里的 concept 前提（宿主前提，或用户写的 concept 条件）；这些规则补的就是这一部分。
      `auto` 的搜索阶段先试 `blast`（不跑 simp，拆出的 concept 前提只能靠 `⟹` 左边的前提、`[intro!]` 的 fact 和这些规则自己证）。
      `blast` 不成再试一种深度搜索：先把 safe 步骤走完，之后每个普通步骤先试 simp，回溯时再试普通规则（`addss` 是 `addbefore`，即 `simp APPEND' 普通步骤`，`clasimp.ML:50-53`、`:136-141`）；simp 那一支里 solver `concept_fact` 能经视图的规则证这些 concept 前提。
      直接写 `blast`、`fast` 时从头到尾不跑 simp，只有这些规则与 `[intro!]` 的 fact 可用。
  - simp 一侧统一由 solver `concept_fact` 经 intro rule 加条件改写推出（7.1）。
- 隐藏字段不拆分【已定，作者 2026-11-11】：它的用途是让 `group (group.sub G H)` 推出每条 `if`。它存实例的前提表里各条的合取（本节"判为推得出之后改什么"）；表空时（全局不带条件的实例）是 `True`。
  在祖先的带参数实例上接着建时用 `P = t` "分开写"（3.6）：新实例的隐藏字段是它自己的前提表的合取、不沿用 `t` 的，所以一个字段够。
- `concept_instance x: concept` 不再有：没有共同的 base 类型，`concept` 不是一个有类型的 concept（类型设计 2.1）。
- 一条命令只定义一个常量【作者 2026-11-14 废链常量，5.6】。family 里 refinement 的成员不带条件时一个也不定义（5.6，作者 2026-11-21）。
- **体内一个名字只对应一个实例，体内没有 family**【已定，作者 2026-11-18「确认」】。
  作者 2026-11-07 的原话：「实际上 nested concept instance 是不支持一个 qualifier name 下的多个 instance 定义的」，说的是体内实例和全局实例在命名上的差别。
  全局的 family 里一个 qualifier 下可以有多个实例（`int.monoid`、`int.group`、`int.ring`）；体内 `concept_instance (in group) sub: group …` 的常量是 `group.sub`，`G.sub H` 必须指唯一一个项，
  所以在同一个 theory 里再写 `concept_instance (in group) sub: monoid …` 是错的：同一个 concept 把同一个全名 `group.sub` 声明了两次，Isabelle 自己拒绝（3.6"体内实例的名字是宿主 concept 的表里的一个名字"；D 区 6.10）。
  与别的 concept 的名字重合时照 3.6 的那一条：拥有自己类型的后代可以沿用上面的类型来的实例名，盖住它；refinement 只能用新的名字，否则这条声明被拒绝；
  同一个 concept 在后来的 theory 里再声明同一个名字，新的取代旧的。
  随之而来的三件事都另有写法：拥有自己类型的后代要自己的实例时可以沿用祖先的实例名，也可以另起名字（3.6）；体内实例之间没有自动的继承，要在祖先的带参数实例上接着建，用 `where P = t` 加显式的 `if` 子句（3.6）；带参数的实例要成一座塔，只能用全局的 family（5.6）。
- **全局实例可以只有条件、没有参数**【concept C 定，作者 2026-11-22 06:59 UTC 授权；他 13:33 UTC 对这一条在内的十二条答「那我就不看了」】。例：`concept_instance f: field … if p: "prime (37::nat)"`。
  它是上面的 (d) 类、参数表为空：隐藏字段是各条条件的合取（不是 `True`）；裸名上绑 iff `D x ⟷ 条件的合取`；intro rule 是 `条件 ⟹ D x`，挂 `[intro]`；每条条件一条 destruction lemma，没有 `ambient`；有 `of_concept`；
  实例上下文 `context x` 不固定变量，假设 `concept x`，lemma 导出成 `concept x ⟹ …`；接在它上面的不定义常量的成员的 fact 带前提 `concept x`（5.6）。
  "有没有参数"按参数表判，不按写没写 `for`：`if K: "'a group"` 引入了参数 K，不是这种情形。
  条件里出现不是参数的自由变量时不另设检查：内核本来就拒绝那个定义。这种实例给不给 code equation 归 A 区。
- 全局带参数的 `concept_instance sub: group where … for G H` 合法，但不是推荐写法；推荐 `concept_instance (in group) sub: …`【已定，作者 2026-11-10】。
  它的常量按 5.6 的全局规则取名：没有声明 `concept_family sub` 时叫 `sub`，声明之后叫 `sub.group`【作者 2026-11-18「确认」】。
  计划里写着 `sub.group`、`sub.monoid` 的例子都以已声明 `concept_family sub` 为前提。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 729–811 行 -->
### 5.4 用已有的项给出一个视图或 major parent 那一部分 【已定】

- **`where ord = int.order`：整个带 qualifier 的视图由一个项给出。** 类型层抽出视图的叶子，检查被映射的节点一致（比较的规则见下面"同一个字段经两条路给到时怎么比"），
  并给出整体等式 `ordered_group.ord int.ordered_group = int.order`；义务 `order (ordered_group.ord X)` 经它由已登记的 fact 关掉。给任意项 `g` 时同样。
  这些等式不登记成 `[simp]`、不起名，由 selector simproc 给出（5.2）【已定，作者 2026-11-17】；对用户仍然是写 `simp` 就得到。
  - 项的类型可以是视图的类型，也可以是 major 链上更靠后代的类型，类型层替用户套上视图：`ord = g`（`g` 是格）读成 `ord = lattice.order g`
    【concept 0 定，作者 2026-12-01 15:20:44 UTC 委托：「这个交给你自决了，如有需要可以 run Opus agent 讨论一下」；类型设计 2.6、5.16】。没有这样一串视图时是普通的类型错误。
  - **给出的是没有前提的全局实例**（最常见）。`concept_instance int: ordered_group where carrier = "UNIV"  mult = "(+)"  one = "0"  inv = "uminus"  ord = int.order`
    得到 `ordered_group.ord int.ordered_group = int.order`，没有条件：视图常量 `ordered_group.ord` 是一个 selector，参数是实例常量，值在 `where` 里给出，把等号两边按定义展开对比即得。
  - **给出的是一个参数，或依赖参数的项**。例：任意一个群 `K` 到它自己的恒等同态，`concept_instance id_hom: group_hom where G = K  H = K  ι = "λx. x" if K: "group K" for K :: "'a group"`，得到的是带条件的等式

    ```
    concept K ⟹ group_hom.G (id_hom K) = K
    concept K ⟹ group_hom.H (id_hom K) = K
    ```

    **条件是 `concept K`，不是 `group K`**【已定，作者 2026-11-17「1. 赞同」】。条件的来由：逐个字段比较等号两边，carrier、mult、one、inv 按 `where G = K` 用 selector 从 `K` 读出，两边相同；
    隐藏字段左边固定是 `True`（带 qualifier 的视图重建出来的值不存自己的隐藏字段，7.3 第 (2) 类），右边是 `concept K`。两个值相等当且仅当每个字段相等，所以 `concept K` 是充要条件。
    `group K` 能推出它，反过来不行。`int.order` 是证明过的序，它的隐藏字段为真是由定义直接算出来的，所以上一种情形没有条件。
    **带条件是对的，保留**【作者 2026-11-17「我认为有 conceptual conditions 并不坏，因为它们就应该这样被用」，否决"这种情形只给逐字段的等式，使 selector 改写永远没有条件"】。条件怎么消见 5.2"带条件的 selector 等式"。
    这条带条件的等式在定义实例时证一次、存进实例的 ML 记录（不进 simpset、不起名），simproc 用时取出。
  - 这个视图下面的节点有节点的等式时（hom 的层级，类型设计 2.8 第 2 项），节点的等式从这个视图下面化到的每一个节点，类型层各记一条来源，是给出的那个项下面对应的节点（类型设计 2.5）。
    例：`X: group_hom where GA = K` 时，`MA (monoid_hom X)` 的来源是 `group.monoid K`。
    这些来源的等式带什么条件照类型层计划 6.5：从 `K` 到那个节点的那串视图都是 major 链的视图时（上面这个例子的各层都是），给出的项带条件，等式就带它的条件；
    那串视图里有带 qualifier 的视图时两边的隐藏字段都是字面上的 `True`，等式不带条件，如 `ee.od (ee.of G H) = ordered_group.ord G`。
- **`where P = t`**（`P` 是节点 major 链上一个 concept 的名字）：`P` 那个节点的每个字段取 `t` 的，只设置字段，不带 `t` 的条件（3.6；A 区 3.5）。`t` 可以是那个节点的类型，也可以是更靠后代的类型，如 `group = \<S>`、`group = "sub H"`
  【已定，作者 2026-11-21 03:35 UTC 对 concept A1：「赞同不管，super = t 照旧」；2026-11-30 12:28:17 UTC：「确认 super = t 仍只设置字段，不要这个变体」；原话里的 `super` 今天写成名字】。
  - `P` 是直接的 major parent 时，意思与原来的 `super = t` 相同；是更远的祖先时连着走几步：`int: ordered_group where monoid = int_mult.monoid` 与 `where group.monoid = int_mult.monoid` 同义，都取代原来的 `super.super = …`。
  - 经 refinement 才到得了的那一层两个名字都认：`X = "'a comm_monoid" + …` 的节点上 `comm_monoid = t` 与 `monoid = t` 指同一部分。
  - 没有 major parent 的 concept 的节点上没有这样的名字；写 `super`、而节点上没有叫 `super` 的字段时是"没有这个 component"那一句（10.1）。出处：major 链名字计划第 3 节【已定，作者 2026-12-09 11:08:51 UTC「2. 确认」、11:24:23 UTC「赞同 where 左边也认更远祖先的名字」】。
- **同一个字段经两条路给到时怎么比**【concept C 定，作者 2026-11-22 06:59 UTC 授权】。只管 `concept_instance`；concept 的 header 里的 `where` 照类型层计划不变。
  - 本质：一个叶子字段不论经几条路得到几个值，把这些值拿来比较，都相同就接受，有不同就报错。
    两条子句直接给同一个字段也是这样【已定，作者 2026-11-22 09:21 UTC「3. 值相同就放过」】。
  - 各种子句怎样给值：
    - `f = v` 直接给它那个叶子，不管路径怎么写。`carrier`、`ord.carrier`（ordered_group 把它映射到 `carrier`）、`group.carrier` 说的是同一个叶子。
    - 整个节点 `q = t` 直接给这个节点自己存的每个叶子，值是在 `t` 上读出的那个叶子（如 `order.le int.order`）。
      节点里被某个 concept 的 header 映射到别的字段上的叶子（`ord.carrier` 之于 `carrier`）不存在节点里；对它，这条子句是"经映射"给了那个字段一个值。
    - `P = t` 直接给它所指那个节点的每个叶子；`名字: "t"` 直接给每个叶子。
    - family 里新成员所接的 `a.P` 给那个节点及以下每个叶子它存着的值（沿用来的值）。
    - `others = t`（或短写 `= t`）只补上面各种方式都没给到的叶子：凡是别处有来源的叶子，`others` 让步，`t` 上的那个字段不用、不比较。
      所以它补的值不与别的值相遇，`others` 从不参与比较。
      它一个叶子都没补上时也不报错，等于没写【已定，作者 2026-11-22 13:38 UTC：「others 指的是未被描述的其他，对吗？所以但凡别处有来源 others 这里就让步对吗？
      然后我建议 others 如果实际赋值为空，也直接不报错，就当什么都没发生？」；WHERE 计划第 2 节第 5 项"`others = t` 管哪些字段"】。
      例：family `int` 里 `concept_instance int: comm_group = int.group` 接受；写成 `= int_mult.group` 也接受，字段照旧全取自 `int.group`，那个项没有起作用，用户在证明里看到目标说的是 `int.group`。
  - 不看值就拒绝的：
    - 子句给到了 header 用项定死的叶子，直接给或经整个节点给都算：报错（作者 2026-11-18 的裁定，A 区 10.1）。这一项最先查，这种叶子从不比较。
    - `名字: "t"` 与任何 `… = …` 同写；第二个 `others`（WHERE 计划第 2 节第 6 项"几种写法能否同用"）。这两种是作者对写法定的限制，与值无关，不在"值相同就放过"之内。
    - family 里这条命令自己写的、路径只沿 major 链走的子句与沿用来的值之间不比较，归 5.6"判断的先后"4b 的检查。
  - 其余凡是一个叶子有两个及以上的值，每个值都与"存下的值"比较；两条子句直接给同一个叶子、同一条路径写了两次、节点与它自己存的字段各给一次，都在内
    【作者 2026-11-22 12:31 UTC 对"值相同就放过"推到这几种的读法：「11. 可以」】。隐藏字段不比较。
  - `others` 从不比较的一个后果：`int: ring where others = int_mult.monoid  add = int_add.group` 两边 carrier 不同时不报错，只是认不出 monoid 那个节点整个取自 `int_mult.monoid`，monoid 的公理留给用户。
  - 比较在类型层定义实例的入口里做，结果有三种：相同、不同、到达上限比不出来。
  - 比较时到达 selector Simpset 的步数上限（B 区文件 7.1）不算"不同"，是第三种结果：报错说这两个值比不出来，不报"值不一致"的那两句
    【concept B 2026-11-22 定；文案作者 2026-11-23 02:52 UTC 已批，在 10.1"同一个字段的两个值比不出来"】。
    报错里要印经节点读出或由 `P = t` 取来的值时，读它的那一次调用若到达上限，就照写的样子印。
    一个字段有三个及以上的值、有的比出了不同、有的比不出来时，报"值不一致"的那一句，只列比出不同的那几个值；"比不出来"只在这个字段没有任何一对比出不同时才报（concept C 定）。
  - 存下的值（定义里用的那个）依次取：沿用来的值；路径只沿 major 链走的子句给的值；别的直接给的值里书写在先的那个；经映射来的第一个值，照书写的先后；`others` 的值。
    沿用来的排第一，新成员的视图等于来源的那条等式才是按定义成立的；`P = t` 排在别的直接给的值前面是同一个道理，它那个节点的来源等式也要按定义成立；
    直接给的排在经映射来的前面，用户写的字段一步就读回原样。
    几条路径只沿 major 链走的子句值相同时，记作来源的是沿 major 链走的步数最少的那条（走到的 concept 离节点自己的 concept 最近，它管的节点最多），与书写的先后无关；
    步数相同（走到同一个 concept，如 `monoid = t` 与 `group.monoid = t`）时取先写的，另一条只拿来比较。从一个 concept 到它的 major parent 算一步，那个 concept 是 refinement 时也算。
    例：`ordered_group` 的节点上 `group = int.group` 先于 `monoid = int.monoid`；`X = "'a comm_monoid" + …` 的节点上 `comm_monoid = t` 先于 `monoid = u`。
    `P = t` 排在别的直接给的值前面、值相同时取沿 major 链走的步数最少的那条，这两点是 concept A1 提的，它说已就此问作者；concept C 赞同并照此写，作者另有说法时照他的。
    数步数、不数段数是 major 链名字计划第 3 节第 3 条定的，与原来按 `super` 的段数数结果相同（那份计划已过方案评审，作者 2026-12-09 14:29:47 UTC 令各区照它改计划）。
  - "相同"的含义：两个值都取类型检查之后的、在实例最终类型上的形式；只用 selector Simpset 化简，不用 theory 的 simpset，不用任何证明方法；
    上下文是类型层定义这个常量时的上下文，参数（含宿主）固定，什么都不假设。先比 aconv；不同就把两边各自化简、做 beta-eta 之后再比 aconv，类型也算在内。
    值是带模式匹配的 λ 的字段（5.2），隔着两个结构读出来也要比成相同：selector simproc 平时不给这种字段原来的等式，这次比较里要用上（类型层的要求）。
    2026-12-09 实测成立：`ordered_group` 实例上 `group = pgc` 带来的 `mult` 与再写一次的同一个 λ 比成相同；写得不同时报值不一致（`tests/Instance/Core_Test_View_Source.thy` 末节）。
  - 相同：接受。计划许诺的等式这时都要证得出：本节的整体等式、5.6 与 3.6 的"视图等于来源"的等式；只靠展开定义证不到时，类型层用比较得到的那条定理。
  - 不同：报错。不把相等变成证明义务，也不警告了事。HOL 里相等、而 selector Simpset 化不成同一个项的两个值也算不同（`UNIV` 对 `{x. True}`，10.1 的例句就是这一对）。
    用户的出路：把值写成印出来的那个样子，或删掉多余的那条子句。
  - 时机：5.6"判断的先后"第 4 步里类型检查之后；family 之外同样跑这一步，只是没有沿用来的值。
  - 同一个比较函数另有两处用：family 里不定义常量的成员"写了的字段要与 `a.P` 的一致"；WHERE 计划第 3 节认来源时（`others` 至少补上一个字段时才认，见那里）。
  - 例（2026-12-09 实测，都照下面写的；测试在 `tests/Instance/Core_Test_View_Source.thy` 末节，`int`、`int.order` 等换了名字，`ring` 是 major parent 为乘法幺半群的 `ringm`）：
    - `int: ordered_group where carrier = "UNIV" … ord = int.order`：`carrier` 直接得到 `UNIV`，经 `ord` 的映射得到 `order.carrier int.order`，后者化简成 `UNIV`，接受。存下的是 `UNIV`。
    - `carrier = "UNIV" … ord.carrier = "UNIV"`：两条都直接给叶子 `carrier`，值相同，接受。写成 `ord.carrier = "{x. True}"` 就报值不一致。
    - `ord = int.order  ord.le = "(≤)"`：`le` 是 `ord` 自己存的叶子，两条都直接给它；`order.le int.order` 化简成 `(≤)`，接受。
    - `ord = int.order  ord.carrier = "UNIV"`：比较，接受；它与第一个例子是同一回事。
    - family `int` 里已有 `int.monoid`，再写 `int: ring where add = int_add.group …`：沿用来的 `UNIV` 与 `int_add.group` 的 carrier 比较，接受。
    - `int: ring where others = int_mult.monoid  add = int_add.group`（family 之外）：carrier 已经由 `add` 经映射给到，`others` 只补 mult 与 one，不发生比较。
  - 没有采用的：凡重叠一律报 `specified twice`（5.4 的例子与 family 里的例子都写不出来）；
    用 theory 的 simpset 或证明方法来比（能不能定义一个常量就要看当时有哪些 `[simp]`）；不一致时变成证明义务（存下的值要在知道相等之前选定，family 里用户的值本来就被丢掉）。
  - 类型层要做的：实例里的重复检查只数直接给的；逐叶子收集值；存下的值的先后；共用的比较函数；报错要的位置与"哪个 concept 声明了这个映射"；
    比较得到的定理存进实例的记录，展开定义证不到的等式用它，写了 `名字: "t"` 的成员的 `concept X ⟹ X = V t` 也要用它；不定义常量的成员走同一个入口。
    `名字: "t"` 在入口里要有自己的一种形式（每个叶子都直接取自 `t`），不能当成 `others = t` 交进去（WHERE 计划第 3 节）。

### 5.6 命名与 family 【已定，作者 2026-11-10 定两套命名；2026-11-14 加 family、废链常量、改导入名】

三种实例，三种名字：

| | concept C 体内 `concept_instance x: D … for a: A`（含 `(in C)`） | 全局、`x` **未**声明为 family | 全局、`concept_family x` 之后 |
|---|---|---|---|
| 常量 | 一个：`C.x :: C ⇒ A ⇒ D`；header 的带 qualifier 的视图 `q` 同样是 `C.q` | 普通常量 `x`，有无参数一样 | `x.D :: D`，**不**自动建祖先常量 |
| dot 访问 | `c.x` 表示 `C.x c`，经 dot_syntax 的字段登记表 | 不需要 | 不需要 |
| intro rule（即 concept fact） | 裸名 `C.x`，唯一的名字；祖先节点上的 fact 不静态绑定（`concept_fact` 推） | 裸名 `x`，destruction lemma `x.closed` | 裸名 `x.D` |
| 实例上下文 | `context C.x` | `context x` | `context x.D` |
| 继承（一致性检查、视图等于来源的等式、沿用字段） | 无 | 无；再写一次 `x: D'` 就是常量重定义，报 stock 的错 | 有，见下 |
| 有名字的导入副本的名字（只有标了 `[concept_export]` 的 lemma 的副本有名字；见下面"导入副本的名字"） | `C.x.E.fact`，`E` 是声明该 fact 的 concept、可省略（`ring.add.monoid.assoc` 可写 `add.assoc`） | `x.E.fact`，同左 | `x.D.E.fact`（`int.group.monoid.assoc` 可写 `int.group.assoc`） |

- 全局实例没有 `ambient`：它是宿主前提的 destruction lemma（4.1），全局实例没有宿主【作者 2026-11-18「赞同删去 x.ambient」】。
- **一条命令只定义一个常量，不建祖先的常量**【已定，作者 2026-11-14 废链常量；2026-11-21 08:37 UTC：「正式撤回定义成员时顺带定义祖先的常量」；
  2026-11-30 09:31:53 UTC 对"family 里是否给每个有类型的 concept 都建一个实例"：「好的，赞同你的建议。只要不建中间祖先 `group.monoid int.group` 的表达就是唯一的对吗？」，类型设计 5.14】：
  `concept_instance int: group` 只定义 `int.group`，不顺手建 `int.monoid`、`int.semigroup`（常量总量随层数乘实例数增长；每个成员在 B 区生成的东西按祖先的个数成倍增加）。
  `monoid (group.monoid int.group)` 由 `concept_fact` 从实例自己的规则 `int.group : group int.group` 经视图的规则一步得到，不需要任何常量。
  没有 `int.monoid` 时，`int.group` 的幺半群部分只有 `group.monoid int.group` 这一个写法；用户自己先声明了 `int.monoid` 的话，simp 把前一个化成 `int.monoid`，标准形式仍只有一个。
- **family 是一座相容的塔**【已定，作者 2026-11-14】：同一 family 下的实例说的是同一个结构，共用的节点上字段必须一致；int 的乘法塔是 `int`（`int.monoid`、`int.ring`…），加法塔另起 family `int_add`（`int_add.group`…），
  `int.ring` 的加法视图可以 `where add = int_add.group`（5.4）。视图的义务 `comm_group (ring.add int.ring)` 由 fact `int_add.comm_group` 关掉（不带条件的 refinement 成员不定义常量，它只是 fact 的名字，见下）。
- **节点、覆盖、接在哪里**。成员的类型就是它所声明的 concept 的类型。一个成员**覆盖**它的类型的 major 链上的每个节点：`int.group` 覆盖 group 与 monoid 两个节点。
  新成员 `a.C` **接在**哪个节点上：
  `C` 是 refinement（不拥有类型、与 major parent 共用类型的 concept，如 comm_monoid；不写 `(no_type_reuse)` 时就是只加假设的，或带 qualifier 的视图的叶子全被给出的）时，是它的类型自己的那个节点，不论这个节点有没有成员；
  `C` 拥有自己的类型时，是沿 major 链从它的 major parent 那个节点往下、第一个已被 family `a` 的成员覆盖的节点；没有这样的节点时 `a.C` 不接在任何节点上，不受下面各条限制。
  记所接的节点为 L，拥有 L 的类型的 concept 为 `P`。
  只经带 qualifier 的视图相关的两个成员之间没有这种关系：`int.order` 与 `int.ordered_group` 的关系只来自 `where ord = int.order`，不走这里的继承；类型没有公共节点的两个成员（`int.order` 与 `int.ring`）互不相干。
- **common base 必须有自己的常量**【已定，作者 2026-11-21 08:37 UTC 对 concept C 列的整条规则答「赞同」；各部分的原话见下】。
  例子里的名字只表示形状，不追究 int 上这些结构是否真的成立。
  - 规则：`a.C` 所接的节点 L 必须有自己的常量，即成员 `a.P`（它的类型正是 L 的类型）；没有就报错。`a.C` 接在 `a.P` 上，L 及以下各节点沿用 `a.P` 的字段。
  - **判断的先后**【已定，作者 2026-11-21 10:40 UTC「按你建议来」】。定义 `a.C` 时依次判断，先中的先报；每句文案对应其中一步。文案都在 10.1。
    1. `a.C` 已经声明过（常量，或不带条件的 refinement 成员绑的 fact）：报重复声明。查的是类型层"成员的名字 ↦ 成员"那张表，导入进来的成员也算（下面"theory 合并时同样检查"）。
    2. `C` 拥有自己的类型，而它自己的那个节点已被本 family 的成员覆盖：报"不得插入祖先"那一句。
    3. 找 `a.C` 所接的节点 L。不接在任何节点上：接受。
    4. L 有自己的常量 `a.P`：沿用 `a.P`。这一步里有四项检查，依次做，先不过的先报，都过了才接受（编号 4c 不用，别的文件说的 4b、4d、4e 指这里的）：
       4a. 参数表与 `a.P` 的相同：名字相同、先后相同（"继承规则"；文案在 10.1"family 里新成员的参数表与被沿用的成员的不同"）。只看名字，由命令查。
       4b. 这条命令自己写的、路径只沿 major 链走的子句（如 `monoid = t`、`group.monoid = t`）给出的节点里只要有一个是 L 或在 L 以下，给的就必须正是路径所指那个节点自己的常量（作用在本成员自己的参数上），那时与不写相同；否则报错（下面"新成员自己写的、路径只沿 major 链走的子句给出了本 family 已有的节点"）。
       4d. 类型：接在 `a.P` 上就是隐含的 `P = a.P 参数`，`a.P` 作用在成员的参数上（每个结构参数套上它的那串视图）这个项要通得过类型检查，类型是节点 L 的类型（下面"类型"一条；文案 10.1）。参数的类型由这一项管。
       4e. 每个有两个及以上的值的叶子字段，各个值相同（5.4"同一个字段经两条路给到时怎么比"；文案 10.1"字段值不一致"）。
       这四项的先后是 concept C 排的（作者 2026-11-22 06:37 UTC 说这类改动「不需要跟我讨论」）。参数表排在 4b 之前：否则 `… where monoid = "sub.monoid G H" … for G K` 会先报 4b 的错，而用户写的明明是 `sub.monoid`。
       新成员没写类型的参数连同 `where` 的各条一起推断（5.1 第 1 步），在读子句时做，晚于 4a、早于 4b；没有类型满足时就在那里报 10.1 类型那一句，后面几项不再查。
       类型都写明了的声明也一样：与 `a.P` 对不上时报类型那一句，不先判 4b（`sub: "'a pointed" where monoid = "sub.monoid G H" … for H :: "'a list"` 报的是类型，不是 4b 的那一句）。
    5. L 还没有任何成员（只有 refinement 的成员会走到这一步）：报"family 里还没有 `a.P`"那一句。
    6. L 是别的成员用路径只沿 major 链走的子句从别处拿来的：报 10.1"那个节点是另一个成员用路径只沿 major 链走的子句从别处拿来的"那两行。
       只算那个成员的声明里路径只沿 major 链走的子句（如 `monoid = t`、`group.monoid = t`），路径所指的节点是 L 或在 L 之上；文案里印的是那条子句照写的样子。
       L 是那个成员经 `others = t`、`= t` 或 `名字: "t"` 得来的不算，走第 7 步：那时先定义 `a.P` 就够了，原来的声明不必改（它的值与 `a.P` 的照 5.4 比）。
    7. 其余，即 L 只被更深的成员覆盖：报"common base"那一句；refinement 的成员与拥有自己类型的成员用同一个句式。
    第 5 至 7 步不看这条命令自己写没写这样的子句：先让用户把 `a.P` 补上，4b 的错留到 `a.P` 有了之后再报（作者 2026-11-21 11:01 UTC 批文案时一并批的先后）。
  - 作者的说法：「相当于这条链只能在有了被定义常量的点上分叉」（2026-11-21 07:54 UTC）；「我想不只是只加假设的成员，还包括分叉对吗？在一个 common base 上两条岔路分别引入了不同的结构，对吗？」（08:04 UTC，concept C 答是）。
  - 三种情形都报错：
    - 分叉【作者 08:04 UTC「赞同第三种情形也报错」】：已有 `int.group`、没有 `int.monoid`，再写 `concept_instance int: ring …`。ring 的 major parent 是 monoid，monoid 那个节点只被更深的 `int.group` 覆盖。
      要把 `int.monoid` 定义在 `int.group` 之前，作 `int.group` 与 `int.ring` 的 common base。
    - refinement 的成员，带条件【作者 07:27 UTC「赞同问题一的报错」】：`concept_instance sub: comm_monoid … if …`，family 里没有 `sub.monoid`。
    - refinement 的成员，不带条件【作者 08:19 UTC「赞同不带 if 的只加假设的成员也报错」；是他提的，07:54 UTC「我建议我们统一规则，简单一点，此时也报错」】：`concept_instance int: comm_monoid …`，family 里没有 `int.monoid`。
  - 后两种情形各有两种状况，文案不同（10.1）：那个节点还没有任何成员时，用户当场补上 `a.P` 的定义即可；那个节点只被更深的成员覆盖时，`a.P` 要定义在那个成员之前，因为事后补不进去（下面"不得插入祖先"）；新成员写在 `a.P` 之后的哪里都可以。
  - 只沿一条链往上长、没有别的成员来接时不受限制：family 里什么都没有时写 `concept_instance int: group`，不必先有 `int.monoid`。
  - **路径只沿 major 链走的子句给出的节点上不能接**【已定，作者 2026-11-21 08:04 UTC「赞同 super 给出的层上也不能分叉」；原话里的 `super` 今天写成名字】。
    例：`concept_instance int: ring where monoid = int_mult.monoid …`。family `int` 的 monoid 那个节点取自另一个 family 的 `int_mult.monoid`，family `int` 里不会有 `int.monoid`（A 区 3.5：这样的子句给出的节点不在本 family 下定义实例）。之后写 `concept_instance int: group …` 报错。
    出路有两条：先定义 `int.monoid`，再定义不写 `monoid = int_mult.monoid` 的 `int.ring`，它的 monoid 那部分自动沿用 `int.monoid`；或者把这个群放进 monoid 所在的 family，`concept_instance int_mult: group`。文案只说前一条（10.1）。
    标准的写法遇不到它：int 的乘法结构在 family `int` 里，`int.ring` 自动沿用 `int.monoid`。
  - **新成员自己写的、路径只沿 major 链走的子句给出了本 family 已有的节点**【已定，作者 2026-11-21 10:40 UTC「赞同报错」，文案 11:01 UTC「批准」】：一个节点只能有一个来源，报错。
    例：已有 `int.monoid`，再写 `concept_instance int: ring where monoid = int_mult.monoid …`。文案说 monoid 那部分必须是 `int.monoid`（10.1）。
    规则按新成员所接的节点说【已定，作者 2026-11-22 06:37 UTC「按你建议来」】：新成员接在 `a.P` 上时，L 及以下各节点全部来自 `a.P`。
    它写的、路径只沿 major 链走的子句给出的节点里只要有一个是 L 或在 L 以下，给的就必须正是路径所指那个节点自己的常量；否则报错，文案点名的恒是 L 与 `a.P`。路径所指的那个节点没有自己的常量时（下面两个例子）因此总是报错。
    例：family 里只有 `int.semigroup`，写 `int: ring where monoid = int_mult.monoid`。这条子句给的 monoid 部分连带着 semigroup 那个节点，而 `int.ring` 接在 `int.semigroup` 上：报"semigroup 部分必须是 `int.semigroup`"。
    例：family 里只有 `int.group`，写 `int: ordered_group where monoid = int_mult.monoid`。它接在 `int.group` 上：报"group 部分必须是 `int.group`"；不说"必须是 `int.monoid`"，那个常量不存在。
    这样的子句给出的节点都没有被本 family 覆盖时照常接受，如空的 family 里的 `monoid = int_mult.monoid`。
    给的正是那个节点自己的常量时放行，与不写这条子句完全相同【已定，作者 2026-11-21 10:40 UTC 问「为什么算错？何理由？」，concept C 答没有站得住的理由并撤回，作者 11:01 UTC「好」】：如 `monoid = int.monoid`；带参数时是那个常量作用在本成员自己的参数上。
    判"给的正是它"比的是项照写的样子，在类型检查之前，不先化简【concept C 定，2026-12-02；此前写的是"比类型检查之后的项"，那是 concept A1 2026-11-21 的意见，不是作者的决定】：
    头是那个常量，各个参数依次是本成员的参数；参数外面写不写 major 链的视图都算（`sub.monoid G H` 与 `sub.monoid (group.monoid G) H`，`G` 是群）。
    为什么不等类型检查之后再比：那样类型的错会被报成这一项的错，句末"must be"后面正是用户写的那一项
    （`sub: "'a pointed" where monoid = "sub.monoid G H" … for H :: "'a list"` 会报 `… must be "sub.monoid G H"`）；而且读得通读不通要看这个 theory 开没开 coercion。
    类型对不上因此不归这一项，由"类型"那一条报（"判断的先后"4b 之前的那一句）。读不成项的照 Isabelle 自己的报错：`P = int.comm_monoid` 的右边是未定义的常量（下面"不定义常量的成员，它的名字能做什么"）。
    放行时命令把这条子句去掉再调类型层的入口，来源照普通成员由 family 的表定；它可能比这条子句所指的节点深（已有 `int.monoid`、`int.group`，`int: ordered_group where monoid = int.monoid` 的来源是 `int.group`）。
  - 由此：family 里被沿用的成员恒是 L 自己的常量 `a.P`，是真正的祖先的实例（`P` 在 `C` 的 major 链上，或就是拥有 `C` 的类型的 concept）。
    它也正是覆盖 L 的成员里最先定义的那个：`a.P` 若不是最先的，就是在更深的成员之后补进来的，"不得插入祖先"不允许。
    "被沿用的成员不是祖先"在 family 里不出现，只剩 `where` 里路径只沿 major 链走的子句一条来路（3.6）。
- **refinement 的成员定义什么**。写了 `(no_type_reuse)` 的 concept 拥有类型、不是 refinement：family 里以它声明的成员照拥有类型的 concept 定义自己的常量（如 `int.topology`），不走本条（major 链名字计划第 5 节第 3 条）。
  - 不带条件的不定义常量【已定，作者 2026-11-21 08:37 UTC「赞同」，整条规则里的一点】：`concept_instance int: comm_monoid` 证明并绑定 fact `int.comm_monoid : comm_monoid int.monoid`。`int.comm_monoid` 是这条 fact 的名字，不是项。
    `where` 里可以不写字段；写了的要与 `int.monoid` 的一致。
    `where 名字: "项"` 带来的条件与 `if` 一样算数【已定，作者 2026-11-22 06:37 UTC「赞同」】：只由它带条件的 refinement 成员（`sub: comm_monoid where s: "sub.monoid G H" for G H`）也定义自己的常量，那条条件存在它的隐藏字段里。
    本文件里说"带条件""不带条件"的地方都算上这一条，5.2 按有没有 `if` 分的 classical attribute 也是。
    列出各条 `if` 的那些形状里也算上这一条：隐藏字段的合取、裸名上的 iff、intro rule 的前提、义务的证明上下文里引入的假设（5.1、5.2）。
    它排在各条 `if` 的前面，照书写的先后【已定，作者 2026-11-22 07:06 UTC「25. 赞同你的建议」；WHERE 计划第 2 节第 4 项"`名字: "项"`"】。
  - 一条命令定义的常量恒以命令里写的 concept 命名：没有 `int.monoid` 时 `int: comm_monoid` 不定义一个叫 `int.monoid` 的常量，报错（作者定）。
  - 不带条件、带参数时【已定，作者 2026-11-21 10:40 UTC「赞同你的建议」；13:05 UTC 对"照旧不定义常量"答「对」】：义务在 `a.P` 自己的条件之下证，fact 带着前提 `concept (a.P 参数)`。
    例：已有带条件的 `frac.ring D`，`concept_instance frac: field for D` 绑定 `frac.field : concept (frac.ring ?D) ⟹ field (frac.ring ?D)`。
    这条前提带不带，按 `a.P` 的隐藏字段判，不按有没有参数判【concept C 定；作者 2026-11-22 13:33 UTC 对这一条在内的十二条答「那我就不看了」】：
    `a.P` 的隐藏字段不是 `True` 时带，是 `True` 时不带（全局不带条件的 `comm_monoid int.monoid`；带参数而不带条件的 `int_mod.ring n` 也不带）。这与视图等式带什么条件的判法相同（下面"继承规则"）。
    这种成员不另绑 `of_concept`（它的 fact 自己就是那个形状），也不生成 destruction lemma（与 B 区之间的约定，不是作者的决定）。
  - 不定义常量的成员，它的名字能做什么【concept C 定，作者 2026-11-22 06:59 UTC 授权】。
    `a.D` 是一个实例的名字，它指的结构项是 `a.P 参数`；它从来不是项。要结构项的地方（`where` 各条子句的右边、命题里）写 `int.comm_monoid` 就是未定义的常量，不另拟报错，不加缩写；用户写 `int.monoid`。
    `context a.D` 可以写：固定这个成员自己的 `for` 变量；它的 fact 带前提 `concept (a.P 参数)` 时假设这条前提、绑上 `D (a.P 参数)`，不带前提时把 fact 直接交给 assumption destruction（同 `context int.group`）。
    里面定义与证出的东西以 `a.D` 为前缀（`int.comm_monoid.foo`）；lemma 导出时带的正是这条 fact 的前提。声明时的激活就在这个上下文里做，5.1 说的"临时开一个上下文"就是它。
    `a.D` 是一个导入处：导入的是 `D` 那条链，副本做在结构项 `a.P 参数` 上，有名字的副本叫 `a.D.E.fact`（E 区文件 5.3"导入处与触发"）。
    带参数的成员由用户写 `import_concept a.D`。不带参数的成员在声明时自动导入与否，随它所接的成员（concept E 定，E 区文件 5.3"导入处与触发"）。
    `import_concept` 对已经是导入处的成员再写一次什么都不做，不报错；concept 后来新增的规则由系统自动补（E 区文件 5.3"保持最新"）。
    `rewrites` 子句可以带，与别的实例一样：义务是"`a.D` 的 fact ⟹ 等式"，绑成 `a.D.rewrites`。
    导入时用哪些 `rewrites` 等式：selector Simpset 里的全部，凡是左边对得上的都用，副本做出来的那一刻有哪些就用哪些
    【已定，作者 2026-11-22 15:17 UTC 对 concept E：「赞同 rewrites 等式放进 selector Simpset」；E 区文件 5.3"用哪些 `rewrites` 等式"】。
    所以同一个结构项上两个实例（`int.comm_monoid` 与 `int.monoid`）各自的等式不必分开挑。
    带参数时 notation 怎样读 `⇘frac.ring D⇙`，归 D 区。
    `context a.D` 的查找链在 B 区【concept B 2026-11-22 13:09 UTC 定；作者 13:07 UTC 把它留给 concept B 定：「这些我也相信你能自己解决好，如有需要可以 run Opus agent team 来专题讨论」】：
    `context int.comm_monoid` 的查找链是 `[int.comm_monoid, int.monoid, comm_monoid, monoid, …]`，这个成员自己的 qualifier 在前，后面是结构项头上是同一个常量（所接的 `a.P` 与同样接在 `a.P` 上的成员）、concept 是它祖先的那些成员，
    最后是所声明 concept 的查找链。有自己常量的成员与不在 family 里的全局实例是自己的 qualifier 再接 concept 的查找链（作者 2026-11-12 07:47:03 UTC 对 concept D；实例上下文计划第 1 节"名字"一条）。
    不比较结构项，成员写在 `a.P` 的不同类型上时也算（作者 2026-12-05 07:44:37 UTC 定；细节与后果在分册第 1 节"family 里不定义常量的成员"一条）。
  - 带条件的定义自己的常量【已定，作者 2026-11-21 11:38 UTC：「sub.monoid 跟 sub.comm_monoid 不能是同一个常量」】。
    `sub.comm_monoid G H` 的字段沿用 `sub.monoid G H` 的，各条条件存在它自己的隐藏字段里，所以从 `comm_monoid (sub.comm_monoid G H)` 反推得出每条条件。
    两个常量是同一个类型，它们之间的等式是 `concept (sub.comm_monoid ?G ?H) ⟹ sub.comm_monoid ?G ?H = sub.monoid ?G ?H`（命令交了蕴含之后只带这一个条件；作者 11:38 UTC 写的那条两边对调）。
    simp 不拿它当改写规则，`concept_fact` 的搜索也不沿它走
    【作者 2026-11-30 03:22:39 UTC：别名是有意的，「此时不能自动化简而是要真的视作不同」；03:35:39 UTC「确认三问都不做」，类型设计 5.7】。
    用户要它时写 `[[concept_selector "sub.comm_monoid G H"]]`，命令不绑 fact 名（5.2"第二种写法"）；`sub.comm_monoid G H` 的各个视图照常化成来源的视图。
    用户不想要新常量时自己写一条 lemma 挂 `[concept_intro]`，作者 2026-11-21 11:38 UTC：「应该自己去写 `comm_monoid G ==> monoid (sub.monoid G H) ==> comm_monoid (sub.monoid G H)`」。
    它同样要求 `sub.monoid` 先存在：已有 `sub.group`、没有 `sub.monoid` 时照报 common base 的错【作者 13:05 UTC「按你建议来吧」】。
    写法的例子，用 `where 名字: "项"`（WHERE 计划）：`concept_instance sub: comm_monoid where submonoid: "sub.monoid G H" if G: "'a comm_monoid" for H :: "'a set"`。
    它的 intro rule 是 `monoid (sub.monoid ?G ?H) ⟹ comm_monoid ?G ⟹ comm_monoid (sub.comm_monoid ?G ?H)`；前提按书写的先后排，`where` 的在前。
- **顺序只受依赖的限制**【已定，作者 2026-11-21 08:04 UTC：「我认为重点还是受到依赖图的限制，int.ring 不依赖 int.comm_monoid，所以两者间没有先后限制，但之后的 int.comm_ring 必须在 int.ring 之后」；08:19 UTC「赞同"依赖"的读法」】。
  - "依赖"的读法：一个成员依赖的是它的数据所在的那个常量，即它所接的 `a.P`。`int.comm_ring` 依赖 `int.ring`。
  - 只提供 fact 的 parent 不要求先存在：comm_ring 的另一个 parent 是 comm_monoid，`int.comm_ring` 不要求 `int.comm_monoid` 先存在。有它，交换律的义务由 `concept_fact` 关掉；没有，用户在这条命令里自己证。
  - 例：已有 `int.monoid` 与 `int.ring`，再写 `concept_instance int: comm_monoid`，可以；写在 `int.ring` 之前也可以。
  - family 里对顺序的限制因此只有两条：成员在它所接的常量之后；不得插入祖先（下面）。
- **theory 合并时同样检查**【已定，作者 2026-11-21 08:37 UTC：「> 两个 theory 合并时也会撞上这条规则」「赞同。请拟文案」；文案 2026-11-22 05:24 UTC 定稿，10.1】。
  - 例：theory A 定义 `int.group`，theory B 定义 `int.ring`，都没有 `int.monoid`。各自合法；被第三个 theory 一起导入时 monoid 那个节点有了分叉而没有常量，报错，拒绝合并。
  - 查的是 family 的每个节点由哪个常量提供，两边不一致就报错。三种冲突用同一句文案：两边各有一个更深的成员；两边各自定义了 `int.monoid`；一边有 `int.monoid`、另一边的 `int.group` 没有接在它上面。
  - 一处冲突指某个 family 的某一部分：互相不一致的那些成员共用的最深的节点，不是每个节点报一处【已定，作者 2026-11-21 10:40 UTC「赞同你的建议」】。文案里的 `the monoid part` 说的就是这个节点。
    被一起导入的 theory 可以不止两个，Isabelle 把它们一次合并；同一处冲突下面每个有分歧的 theory 各占一行，第一行与最后一行列出全部牵涉到的 theory【已定，作者 2026-11-22 06:37 UTC「按你建议来」】。
    例：semigroup 在 monoid 下面还有一个节点，theory A 有 `int.group`、theory B 有 `int.ring`，两边在两个节点上都不一致，只报 monoid 那一处；补上 `int.monoid` 两个节点都解决，叫用户补 `int.semigroup` 则既不需要也不够。
    怎样把各节点的不一致归成一处一处的：一个节点一个节点地算。对每个节点，取在它上面互相不一致的那些成员，求它们共用的最深的节点；算出的结果相同的合成一处。
    三个 theory 的例子：theory A 有 `int.group`，theory B 有 `int.ring`，theory C 只有 `int.semigroup`。
    monoid 节点上不一致的是 `int.group` 与 `int.ring`，共用的最深节点是 monoid；semigroup 节点上不一致的是三个成员，共用的最深节点是 semigroup。
    所以报两处：monoid 部分（A、B 各一行），semigroup 部分（A、B、C 各一行）。只报 semigroup 一处的话，用户补了 `int.semigroup` 之后还会在 monoid 上再撞一次。
  - 多处冲突合并成一条报错，列表给出【已定，作者 2026-11-21 11:01 UTC；列表的结构 13:05 UTC「批准」】。
    每一行写出那个成员定义在哪个 theory，它不一定是被合并的那个 theory，可能是它的祖先（作者 13:11 UTC）；定稿的写法是作者 15:36 UTC 给的 `"A" uses nat.monoid⌂ defined in "Nat_A"`，2026-11-22 05:24 UTC「批准合并报错文案」。文案在 10.1。
  - 文案里的 `"A"`、`"B"` 是正在被一起导入、互相冲突的那些 theory（两个或更多）。合并函数拿得到它们：Isabelle2026 的 `Theory_Data'` 的 `merge: (theory * T) list -> T`（`Pure/context.ML`，读源码的结论）。
  - 这张"节点 ↦ 常量"的表在类型层，检查就是它的合并函数；表里每个条目带着成员定义所在的 theory。成员按常量的全名区分，所以两个 theory 各自定义的 `nat.monoid` 算冲突；
    几处冲突按 family 的名字排，同一个 family 里离根远的节点在前。
  - **不占任何节点的成员也要查：每个成员的名字只指一个成员**【concept C 定，作者 2026-11-22 06:59 UTC 授权】。
    "节点 ↦ 常量"的表看不见两种成员：带条件的 refinement 成员（有常量，不提供节点）、不带条件的 refinement 成员（只绑一条 fact）。
    两个 theory 各自定义一个 `sub.comm_monoid`，被第三个 theory 一起导入时，Isabelle 自己不报错：两个常量的全名不同（`A.sub.comm_monoid` 与 `B.sub.comm_monoid`），写 `sub.comm_monoid` 悄悄取其中一个。
    同一个原因，"判断的先后"第 1 步（重复声明）对导入进来的同名成员也查不到：后一个 theory 再定义一次，新常量悄悄盖住旧的。
    做法：类型层在 family 的 theory 数据里再放一张表"成员的名字 ↦ 成员"，每个成员都登记，不论它提供不提供节点、有没有常量。
    键是写下的名字（family 的名字加 concept 的 base name），由类型层自己拼。
    条目记着成员的 family、concept 的全名、它自己的常量或（不定义常量时）它所接的成员的常量、位置、定义所在的 theory。
    两个条目是同一个成员：都有自己的常量且常量相同，或都不定义常量且定义在同一个 theory。
    条目另记着这个成员的声明里路径只沿 major 链走的子句，连同照写的路径与项；"判断的先后"第 6 步据此选句子，经 `others = t`、`名字: "t"` 得来的节点走第 7 步，不用记
    【concept A1 与 concept C 2026-12-02 约定，2026-12-09 定了接口；类型层的来源记录不带文字，文字放在这张表里】。
    第 1 步查这张表，所以看得见导入进来的成员，后一个 theory 再声明一次是报错【作者 2026-11-22 12:53 UTC：「2. 报"已经定义过"是报错对吗？若是，赞同报错」】；文案是 10.1 已批的"重复声明"那一句。
    合并时的规则与节点合成一句：每个 family 里，两个及以上 theory 都有的每个节点、每个成员名，在这几个 theory 里必须指同一个成员。
    名字的冲突与节点的冲突在同一条报错里列出（它们在同一份 theory 数据里；分在两份数据里的话 Isabelle 只会报先失败的那一份）。
    名字的冲突按名字的字母序，排在节点的冲突之后【作者 2026-12-10 08:37:51 UTC「可以，按字母序写进计划」】。
    一处名字冲突若已经被某一处节点冲突完整地列出，并且那几个成员的类型都正是那个节点的类型，就不再单列：两个 theory 各自定义的 `nat.monoid` 仍只报 monoid 那一处。
    不带条件的 refinement 成员重复（两个 theory 各自在共用的 `int.monoid` 上写了 `concept_instance int: comm_monoid`）也算冲突
    【已定，作者 2026-11-22 09:19 UTC：「fact 本身可以放过，但 concept_instance int: comm_monoid 定义不能」】。
    concept C 的读法：一条 fact 被证两次本身没有问题（如两边各写一条挂 `[concept_intro]` 的 lemma），不查；重复的是 `concept_instance` 这条声明，成员只能声明一次，所以照报【作者 2026-11-22 12:31 UTC 对这个读法：「10. 没错」】。代价是两个库要有一方改掉才能一起导入。
    family 按写下的 qualifier 认（`sub` 在每个 theory 里是同一个字符串），两处各自写的 `concept_family sub` 在合并时算同一个 family【作者 2026-11-22 12:53 UTC「3. 赞同」】。
    5.2 的"每个 (qualifier, concept) 至多一个常量"由此成为"每个名字 `a.C` 至多指一个成员"，定义时与合并时都成立。
    `concept_family x` 的检查只在声明时做、合并时不查；导入进来的实例也算；`x` 已是 family 时再写一次不报错；HOL 自己的常量不算【作者 2026-11-22 对这四点：「12. 可以」】。
- **继承规则**【已定，作者 2026-11-14；原子情形 2026-11-10 已有】：`a.C` 接在 `a.P` 上时要满足什么、得到什么。
  - 接在成员上，就是 major 链上节点 L 的字段整个取自 `a.P`：隐含的 `P = a.P 参数`，其中每个结构参数套上从它的类型到 `a.P` 要的类型的那串视图，`sub.group G H` 的来源是 `sub.monoid (group.monoid G) H`（类型设计 2.7）。这一步由类型层做。
  - **参数表相同**【作者 2026-11-22 09:21 UTC 对"名字、先后都必须相同，也不许多出参数"答「4. 赞同」】。成员的参数表指它的常量的参数表，先后照 5.2：用 `if x: "类型"` 引入的在前，`for` 的在后，各照书写的先后；参数是怎样引入的不论。
    不定义常量的成员同样有参数表（就是它的 `for`）。新成员的参数表必须与 `a.P` 的名字相同、先后相同，个数自然相同；没有例外。
    于是按位置配对与按名字配对是一回事，family 里一条链上的成员参数表都相同。
    不许多出参数：`sub.group G H K1` 与 `sub.group G H K2` 会共用同一个 monoid 部分，违反"qualifier 命名的是一个结构"；要这样的实例就放在 family 之外，用 `where monoid = "sub.monoid G H"`。
    例：`sub.monoid` 是 `… for G H`。`… for G K`、`… for H G`、多一个或少一个参数，都报参数表那一句。
    `a.P` 写的是 `if G: "'a monoid" for H`，新成员写 `if G: "group G" for G :: "'a group" and H`：两张表都是 G、H，通过。
    `a.P` 写的是 `if G: "monoid G" for H and G :: …`（表是 H、G），新成员写 `if G: "…" for H`（表是 G、H）：报错。
  - **类型**【作者 2026-11-21「赞同把"类型必须相同"明确写成一条规则」；2026-11-30 08:30:41 UTC 他问「为什么还需要有这个规则？」：它不再单列，就是那条隐含的 `P = a.P 参数` 的普通类型检查，类型设计 2.7、5.9】。
    多态的 `a.P` 接一个写在具体类型上的新成员是通过的（`sub.monoid` 在 `'a` 上，新成员 `sub: group … for G :: "int group" and H :: "int set"`）；反过来 `a.P` 只在 int 上、新成员明写 `'a`，对不上。
    有的对不上不属于任何单个参数：`G :: "int group"` 与 `H :: "nat set"` 各自都能由 `a.P` 的参数实例化得到，合起来不能。
    留着的两点（作者 2026-11-21 定的，与类型无关）：接在哪个成员上，先按 concept 与 family 定，不看类型；定了之后类型对不上就报错，不换一个类型对得上的成员来接，同一个节点也不能有两份值。
    "成员覆盖一个节点"按节点的 concept 判，不看类型实参：节点在两边都有、只是类型实参不同时，算已被覆盖，然后由本条报错【作者 2026-11-21 对 concept C 报的"请你看的三处"答「批准」】。
    报错用专门的文案，不直接抛类型错误（那条隐含的 `P = …` 不是用户写的，类型错误会说到他没写过的项）；文案在 10.1。
    两行印的是实际拿来比的类型：`a.P` 的类型，与"`a.P` 作用在新成员的参数上"时各个参数实际交进去的类型。第二行不印新成员自己的参数类型：
    新成员的结构参数是后代的类型、交给 `a.P` 时套着视图，照印的话那一格在没有错的时候也与第一行不同，用户分不出哪一处是错。
    对不上的情形：元素类型不同（已有 `z.monoid` 在 int 上，新写的 `z: ring` 在 nat 上）；不是结构项的参数类型不同（`sub.monoid` 的 `H :: 'a set`，新写的 `for H :: "'a list"`）；
    结构参数的类型到不了 `a.P` 要的类型（`a.P` 的 `G` 是群，新成员的 `G` 只是幺半群）。
  - **参数的 concept 不查**【已定，作者 2026-11-22 09:23 UTC】。命令不比两边对参数说的 concept。作者：「这纯粹是过度设计」；对"错误要到证明里才暴露"，他说：「这一点问题都没有」。
    `a.P` 对参数的条件照样会到用户面前：作为"祖先实例成立"那条义务里的条件，或不定义常量的成员的前提 `concept (a.P 参数)`；
    新成员的条件推不出它时，用户在证明里看到一条证不出的目标（如手里只有 `group G` 而要证 `comm_monoid G`）。
  - 字段：`a.C` 在 L 及以下各节点的字段与 `a.P` 的一致（两个值怎么比见 5.4），没给的沿用。隐藏字段不比较，它存的是各自的条件合取。
    由此得到的不变式：family 的成员所覆盖的每个节点只有一份字段值。"family 是一座相容的塔"里的"共用的节点上字段必须一致"由这一次检查保证。
    例一：已有 `int.monoid`（`mult = "(+)"`）与 `int.group`，再写 `concept_instance int: ring where … mult = "(*)" …`。ring 接在 monoid 那个节点上，`(*)` 对 `int.monoid` 的 `(+)`，报 10.1 的"字段值不一致"。
    例二：已有 `int.monoid` 与 `int.group`，再写 `concept_instance int: ring …`，没有写 monoid 那个节点的字段。这几个字段沿用 `int.monoid` 的，monoid 的义务由 `monoid int.monoid` 关掉。
  - **新成员的视图等于来源**（类型设计 2.5）：`group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`。它由 selector simproc 现场合成，装进 selector Simpset 与系统的 simpset
    【作者 2026-11-30 02:24:52 UTC「赞同 simp 把"实例的视图"化成它的来源」】，配 Sledgehammer 的 fact trigger，不绑到 Facts 名字空间。两边是同一个类型，所以它在任何常量下面都能用。
    不带条件的 refinement 成员没有自己的常量，只做字段的核对，没有等式。带条件的 refinement 成员与 `a.P` 同一个类型，等式是 `X = a.P 参数`，见上面"refinement 的成员定义什么"。
    它带什么条件，看的是隐藏字段，不是有没有 `if` 子句：等式两边各带一个条件 `concept _`，某一边的隐藏字段字面上是 `True` 时这个条件当场消掉。
    隐藏字段是 `True` 的只有全局不带条件的实例和带 qualifier 的视图重建出来的值；体内实例没有条件也带着宿主前提，所以它那一边的条件消不掉。
    两边都不带条件时等式无条件：`group.monoid int.group = int.monoid`。
    类型层存着"实例成立，则它的来源成立"这条蕴含时，只带实例那一个条件
    【作者 2026-11-21 07:22 UTC 在 concept A1 的会话里问「为什么必须要两个？一个不好吗？最强的是怎样的？」，07:29 UTC「赞同你的建议」】：
    family 里是 `concept (sub.group G H) ⟹ group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`。
    family 里的来源恒是祖先，命令都证过"祖先实例成立"，蕴含都交得进来（5.1 第 3 步与第 7 步），所以 family 里的视图等式都只带一个条件；实例的隐藏字段是 `True` 时连这一个也没有。
    蕴含是命令在证明结束时才交给类型层的，所以下面"命令怎么用它"的流程里用的是带两个条件的等式【已定，作者 2026-11-17】：

    ```
    concept (sub.group G H) ⟹ concept (sub.monoid (group.monoid G) H) ⟹ group.monoid (sub.group G H) = sub.monoid (group.monoid G) H
    ```

    两个条件为什么都要：每个实例的隐藏字段存的是它自己的条件合取（`sub.group` 的含 `group G` 与 `inv_closed`，`sub.monoid` 的没有），major 链的视图不动隐藏字段，所以等号两边的隐藏字段不同
    （反例：G 是整数加法群、H 是非负整数，右边为真、左边为假）。无条件的等式证不出来。
    没有这条蕴含的照旧两边各带各的条件：路径只沿 major 链走的子句而 `t` 不是宿主，如 3.6 的 `subog`（`group = "sub H"`）。
  - **命令怎么用它**（作者 2026-11-17 提出，做法经讨论定下；concept C 2026-11-22 定为保持这个流程，作者 06:59 UTC 授权）。命令是 VCG，全部自动跑完后才把剩下的子目标一次交给用户。
    下面的 `sub` 是一个 family：`concept_family sub`，`concept_instance sub: monoid … for G H`，`concept_instance sub: group … for G H`。记来源 `s` 为 `sub.monoid (group.monoid G) H`。
    1. 证明上下文里固定 `for` 变量、把 `sub.group` 的各条条件作为假设引入（5.1 第 3 步）。
    2. 由实例自己的隐藏字段等式加这些假设得到 `concept (sub.group G H)`，这一步总能做成；它**记进上下文**，不插进子目标的前提【作者 2026-11-17「赞同记进上下文」】。
    3. 命令陈述两条命题：第一条是 `monoid s ⟹ group (sub.group G H)`，第二条是"祖先实例成立"本身，`monoid s`。
       "祖先实例成立"还没证，只能留作第一条的 `⟹` 前提；**不用 focus 把它移进上下文**【作者 2026-11-17「不建议用 focus，因为对 schematic variables 的支持不好」】。
    4. 第一条：套 group 的 construction rule，得 `monoid (group.monoid (sub.group G H))` 与 group 的公理；用 selector Simpset 化简，前提 `monoid s` 成为 simp 的本地假设。
       视图等式的两个条件都由 selector Simpset 的 solver `concept_condition`（5.3）消掉：第一个 `concept (sub.group G H)` 是第 2 步记进上下文的 fact；
       第二个 `concept s` 由那条本地假设推出，`concept_fact` 看得到 simp 的本地假设【作者 2026-11-17「能看到。这些代码正在实现中」，机制是会话 `generic mksimps` 做的通用 mksimps，concept 的 handler 要在 selector Simpset 里也生效，5.3】。
       这条前提是 selector Simpset 这一次化简自己收进来的，在它的 `Simplifier.prems_of` 里，所以 generic mksimps 要求上下文登记配的 mask（`simproc_can_use_thm`，那份计划 4.4）判它可用；
       这一步因此用收前提的化简方式（`asm_full_simp_tac` 一类），经 selector Simpset 带步数上限的入口里收前提的那一种（到达上限时这个子目标原样留下）。
       等式用上后目标成为 `monoid s`，即那条前提本身。
    5. 第二条：`concept_fact` 套 `sub.monoid` 的 intro rule，`monoid (group.monoid G)` 由上下文里的 `group G` 证掉，其余关于 H 的条件里 `concept_fact` 自己消不掉的留下（5.1 第 5 步）。

    交给用户的先是 group 自己的公理，再是 `sub.monoid` 那几条关于 H 的条件里留下的；公理的子目标前面带着前提 `monoid s`，它是真的事实，留着无妨。
    第二条不带这条前提，不会被它自己关掉。它证出的定理在证明结束时用来做交给类型层的蕴含（5.1 第 7 步）。
    作者提过先用 destruct 规则把前提换成 `concept s` 的优化；原前提还要用来关最后的目标，得两条都留，作者定「还是别用这个优化了。就照旧好了」。
    用户要证的只是祖先实例的条件，不必重证公理（作者选的做法；"带条件的不给等式、改证祖先那个节点的公理"没有采用）。
    带条件的 refinement 成员（类型与 `a.P` 相同）条件只用 `if` 写时走同一个流程，第 4 步里起作用的是 5.1 第 4 步"取自来源的那一部分"的同类型那一种：把 `monoid (sub.comm_monoid G H)` 改写成 `monoid (sub.monoid G H)`。
    写成 `where submonoid: "sub.monoid G H"` 的那种在 5.1 第 3 步就把新成员换成了来源，不经这一步。
    这种成员有同类型的来源：`D s`（`comm_monoid (sub.monoid G H)`）已经证得出时，顶上的目标先由 5.1 第 4 步"顶上的目标取自同类型的来源"那一步关掉，不走第 4 步；证不出才走。
    第 4 步这条链（simp 收进 `A`，`concept_fact` 看得到它）在原型里实测起作用（2026-12-06），由测试 `s: group`、`s: comm_group`、`t: group` 各只留 3 条盯着；讨论小组主张的替代做法没有采用（11.5）。
  - `where` 里路径只沿 major 链走的子句（如 `group = t`）给出的节点上的同类等式照同样处理：带什么条件看两边的隐藏字段，以及类型层存没存"实例成立则来源成立"的蕴含。上下文里有那个节点的 concept 在 `t` 上的 fact（`group t`）时那个节点的义务才由它关掉，否则照 5.1 第 4、5 步（3.6）。
  - 类型层给命令用的（今天的入口与名字，重写之后以类型层计划为准）：定义实例之前的两个查询，"拥有这个 concept 的类型的那个节点、连同它的条目"与"从那个节点起往祖先一侧第一个有条目的节点"，
    条目带着成员常量的全名与"类型是不是正是这个节点的类型"；命令据此照"判断的先后"决定定义常量、不定义常量还是报错，报错由命令出，类型对不上时由入口报。
    定义实例的入口收成员的名字与"定义不定义常量"：不定义时把 `where` 给的字段与 `a.P` 的核对后交回 `a.P` 的记录，theory 里只登记成员的名字。
- **不得插入祖先**【已定，作者 2026-11-14；2026-11-21 07:54 UTC 再定：「维持"不得插入祖先"加一条 TAT 提示」】：新成员自己的那个节点不得已被本 family 的成员覆盖【按节点的说法，作者 2026-11-21 10:40 UTC「按你建议来」】。
  例：`int.semigroup`、`int.group` 已有再定 `int.monoid` 报错，只有 `int.group` 时定 `int.monoid` 同样报错。不可比的分支照常可加（`int.order`）。带不带参数都一样：已有 `sub.group` 再定 `sub.monoid` 同样报错。文案见 10.1"在 family 里插入祖先"。
  refinement 没有自己的节点，不受本条限制，只受"common base 必须有自己的常量"管（已有 `int.monoid`、`int.ring`、`int.comm_ring`，再写 `int: comm_monoid` 可以）。
  文案只点名提供那个节点的那一个成员，恒为单数【已定，作者 2026-11-21 10:40 UTC「按你建议来」】：每个节点只有一个成员在提供它，别的成员都是从它那里沿用的。
  理由：每个实例所沿用的成员与它的视图等式在定义那一刻定下后不变。事后补的成员若接手提供那个节点，会改变 `group.monoid (sub.group G H)` 化简的结果，类型层的表与 theory 合并的检查也要跟着变复杂；作者定为维持。
  后果是先写了深的成员，比它浅的成员就再也补不进这个 family；别人的库里只有深成员时只能另起 family。给 TAT 的指示里要说明 family 从浅到深声明（`CONCEPT_TAT_NOTES.md` 第 13 条）。
- **导入副本的名字**【已定，作者 2026-11-14；哪些副本有名字、短名归谁，以 E 区文件 `CONCEPT_E_IMPORT_PLAN.md` 5.3 为准】：
  有名字的副本的 binding 是 `int.group.E.fact`，`E` 是声明该 fact 的 concept，用 `Binding.qualify false` 加成**可省略**的一节，`int.group` 必写；`context int.group` 里经查找链写 `assoc` 即得。
  同一导入处两个 concept 同名的 fact（group 和 monoid 都有 `foo`）时，短名归最具体的那个、祖先的只能写全 `int.group.monoid.foo`——和 `context group` 里短名指 group 的、`monoid.foo` 才是祖先的，同一规则。
  体内导入同理 `ring.add.monoid.assoc`，视图 qualifier `add` 必写（否则 `ring.assoc` 会撞上乘法的 `assoc`）。两个 binding 的做法作者否决（Sledgehammer 多名字）。
  `ord.order.le_refl` 这种来源 concept 与视图自己的 concept 同名的全名看着重复，但那一节可省略、用户和 Sledgehammer 看到的都是 `ord.le_refl`，不做特例。
  - 只有标了 `[concept_export]` 的 lemma 的副本有名字，其余副本不起名【作者 2026-11-22 11:30 UTC 对 concept E：「name binding 只有标记为 `[export]` 时才会」；17:10 UTC 改名：「此外建议把 `[export]` 重命名为 `[concept_export]`」】。
  - **`E` 那一节取"这条规则登记在哪个 concept 名下"**【concept C 2026-11-23 定；作者 05:36 UTC 对这一处：「你可以自决」】：
    系统存一条规则时照它的第一条前提把它归到某个 concept 名下（E 区的做法），导入时就是经这份登记找到它的；`E` 取这个 concept。
    平常的 lemma 在 group 的块里证，名字前缀是 `group`，第一条前提也是 `group ?S`，两种取法相同。不同的是两种少见的写法：
    在 group 的块里给 monoid 的定理起别名（`lemmas bar [concept_export] = monoid.assoc`）：它的前提是 `monoid ?S`，登记在 monoid 名下，对纯幺半群实例也适用。
    副本叫 `int.monoid.monoid.bar`、`int.group.monoid.bar`，短名 `int.monoid.bar`、`int.group.bar`。代价：副本的全名（`…monoid.bar`）对不上原来的名字 `group.bar`；短名不受影响。
    theory 层证的 lemma，后来在 group 的块里 `declare gl [concept_export]`：它的前提是 `group ?G`，登记在 group 名下，副本叫 `int.group.group.gl`，短名 `int.group.gl`。
    这样 `E` 对每条规则都有定义，而且总在导入处的查找链里。
  - 两条有名字的副本重名时，短名归声明该 fact 的 concept 在 `context D` 查名字的顺序里排得最前的那条副本，与副本到达的先后无关
    【concept E 定，依据是作者 2026-11-22 11:15 UTC 对它的授权「对每个问题都 run an Opus agent team 去讨论，尽可能自主设计自主决定，若有真的定不下来的再来问我」；E 区文件 5.3】。
- **实例自己的 fact 永远占有它的短名，导入副本让开**【concept C 定，作者 2026-11-22 06:59 UTC 授权；它使上一条的"`E` 可省略"变成有条件的，是对 2026-11-14 那一条的偏离，作者 2026-11-22 12:53 UTC：「1. 按你建议来」】。
  - 要解决的事：副本 `X.E.n` 的 `E` 可省，所以也叫 `X.n`；实例自己的 fact 也在 `X.` 下面。同名时后登记的赢，而副本总是后登记的。
    例：体内实例 `sub` 有 `if` 子句 `inv_closed`，group 自己也有一条标了 `[concept_export]` 的 lemma `inv_closed`。`import_concept sub` 之后 `group.sub.inv_closed` 指的是副本，
    子句的 destruction lemma 在这个 theory 里连全名都叫不出来（theory 那一节也是可省的），Sledgehammer 印出来的名字读回去同样是副本。
  - 规则：实例 `X` 有一条自己的 fact 叫 `X.n` 时，`X.n` 指的就是它，不论谁先登记。
    "自己的 fact"指 `X` 之下凡不是导入副本的 fact：各条 destruction lemma（含 `ambient`、`if K: "类型"` 与 `where 名字: "t"` 得到的名字）、`of_concept`、`rewrites` 与各条等式的名字、
    在 `context X` 里得到的一切（lemma、`_def`、别的包生成的 fact）。激活出的条目不起名，不参与。
  - 做法（E 区，一个函数管所有绑副本的地方）：绑一条副本之前，查它不写 `E` 时会占的名字；这个名字已经指着一条不是"本处副本"的 fact 时，这条副本的 `E` 设成必写，它只叫 `X.E.n`。否则照旧可省。
    为了分得清"是不是本处的副本"，导入处的登记表要列出这一处的每条副本，视图处的副本也在内。
    副本的名字里 `E` 以下各节照原 fact 的写法保留，连同哪几节必写；不能从全名重新拼（那样每一节都成了可省的，内层导入处定下的"必写"在外层就丢了）。
  - 反过来的先后（先有副本，后在 `context X` 里证出一条同名的 lemma）不用另做什么：最新登记的胜，短名归这条 lemma，副本仍可写成 `X.E.n`。只有实例上下文里的 fact 会晚于副本出现。
  - 不给任何提示。
  - 管不到的一种：两个互不导入的 theory 一个绑副本、一个在实例上下文里证同名 lemma，被第三个 theory 合并时短名归谁随导入的先后；这时两条 fact 都还叫得出来（带 theory 名或带 `E`）。
  - 实测（concept E 2026-11-22 在 stock Isabelle2026 的 HOL 会话里跑的，探针 `ai-artifacts/concept_E_probes/Copy_Name_Probe.thy`，不提交；concept C 没有重跑）。
    先绑自己的 fact `A.x.foo`、后绑 `E` 可省的副本：`A.x.foo` 与带 theory 名的写法都读成副本，自己的那条在这个 theory 里没有任何写法叫得出。
    先绑自己的、后绑 `E` 必写的副本：`A.x.foo` 是自己的那条；副本叫 `A.x.E.foo`。
    先绑 `E` 可省的副本、后绑自己的：`A.x.foo` 是自己的那条（印出来带 theory 名，读回去仍是它）；副本印成 `A.x.E.foo`。
    名字有好几节的副本 `N.G.sub.G2.ic`：`N` 必写、其余各节可省时，`N.ic` 读得出；各节全可省（用 `Binding.qualified_name` 从全名重新拼）时只有 `ic` 读得出，`N.ic` 读不出。所以不能从全名重新拼。
    两个互不导入的 theory 合并（2026-12-09 实测，探针 `concept_C_core/probe_unmeasured_2026-12-09/` 的 `Probe_M*`，不提交）：一个绑副本 `zgm.foo`、一个在 `context zgm` 里证同名的 lemma，
    合并的 theory 里 `zgm.foo` 指 imports 里写在后面的那个 theory 的那条；两条都还叫得出：副本是 `zgm.group.foo` 或带 theory 名的 `Probe_M1.zgm.foo`，lemma 是 `Probe_M2.zgm.foo`。
- 体内其余声明照旧以 concept 名作前缀（作者原案 `A.name`）：体内 definition `monoid.double`。
- 实例上的派生结构不生成常量：`int.ring.add` 是项 `ring.add int.ring`，`int.group.sub H` 是 dot 形式、解析成 `group.sub int.group H`。
- 作者知道并接受的小不对称：体内 D 自己的 fact 叫 `C.x`，祖先节点上的由 `concept_fact` 推、不绑名。

---

## 10. 用户可见文案（本文件只收 C 区的）

### 10.1 已定

对所有文案都适用的规则（句末不带句号、句子里的名字加双引号等）在 `CONCEPT_PLAN_INDEX.md` 第 10 节与 `CONCEPT_AGENT_README.md` 第 1 节。
`concept_instance` 的 "Bad syntax" 例句、`where` 右边类型不符（A4）、假设重名（A11）、保留名 `ambient` 等 header 与实例共用的文案在 A 区文件第 10 节；保留名 `rewrites` 的两句在 E 区文件 10.1。
`if` 的命题写不成 HOL 公式（`PROP P`、`OFCLASS(…)`）时，用 A 区 2.6 给 header 假设的那一句，一字不改：`The assumption "a"⌂ is not a formula of HOL: "…"`（实例的 `if` 子句在已批的文案里也叫 assumption；concept C 2026-12-02 的读法）。
文案里的 `⌂` 是位置标记。引号里的名字、项、类型是例子，用的时候填实际的。
面向用户的文字里，计划中文说的"字段"一律叫 `component`，不叫 `field`（A 区文件第 10 节开头的用词规则，作者 2026-12-06）。
本节各句已照改，只换了这一个词：C 区自己的 7 句作者 2026-12-06 03:47:06 UTC「批准改词的 7 句」；引 A 区的句子随 A 区。引作者原话的地方保留原文。

**叫用户去做什么的那句以 "Please" 开头**（公共文件第 10 节；规则是作者 2026-12-05 在会话 concept D 里定的）：本节这种句子都已照此改写
【已定，作者 2026-12-05 05:23:50 UTC 对 concept C 列的改法「批准」】；以 `You must define …` 开头的几种不是祈使句，照 concept C 的建议不改（同一句批准）。
`Check your type declarations` 那一句由类型层印，改在类型层的代码里。

**文案里的名字与项加双引号**【已定。作者 2026-11-22 15:15 UTC 在 concept D 的会话里：「meet，magma 这些都要加双引号（一般地对所有文案都要这样）」，公共文件第 10 节。
作者 2026-11-23 02:39 UTC 对 concept C 列的五条读法：「1. 哪些算名字你可以自决」「2. 不要，但加了也可以，无妨」「3. 要」
「4. 值与项也要加，任何 Isabelle term 都要加，因为中间可能会有空格」「本来就在引号里的当然不用加，这里请你自主思考」「5. 你可以自决」。
作者 02:52 UTC 又更正：「让我更正一下，没有断句歧义的地方不需要加引号。」；对句子里的名字（`the field "carrier" of "int.ring"`）说「这里都可以」，对单独成行的"路径 = 值"里的值说「这里不用加引号」】
所以引号的用处是让人看得出一个名字或一个项从哪里到哪里：会有断句歧义的地方必须加，没有歧义的地方可加可不加。本节的文案照下面五点写：
- 嵌在句子里的名字加：concept 名、字段名与路径、实例名、family 名、theory 名、参数名、保留字 `others`；位置标记 `⌂` 写在后引号的后面（哪些算名字是 concept C 定的，参数名是作者定的）。
- 嵌在句子里的值与项加（作者：项里可能有空格）。一段文案里只用一种引号（concept C 定）。
- "the monoid part" 这种说法里的 concept 名不加（作者：不要，加了也无妨）。
- 已经在引号里的不再加：类型；照抄用户写的子句，如 `"monoid = int_mult.monoid"`、`submonoid: "sub.monoid G H"`。
- 单独成行的"名字 :: 类型"与"路径 = 值"：`::` 与 `=` 的左边不加；右边的类型照 Isabelle 的习惯在引号里，右边的值不加（一行到底，没有断句歧义；作者 02:52 UTC「这里不用加引号」）。
  单独成行、但本身是一句话的行照句子处理（concept C 定）。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1594–1599 行 -->
**字段值不一致**，措辞逐字【已定】。多个字段不一致时每个字段一行，每行都是这一句
【已定，作者 2026-11-22 07:02 UTC：「18-21 我大概看了没有太大问题。你可以启动 Opus agent reader 没有异议我就批准了」；reader 对这一条无异议】。
各行照字段在 concept 里的先后排，与"实例没给全字段"那一句列字段的次序相同（实现上的约定，concept C 定）。

```
The component "carrier" of "int.group" has been defined as "UNIV", but here you specified a different value "{x. True}"
```

这一句用于有沿用来的值的字段，每个字段一行，一字不改；一个字段有几个不同的值时印书写在先的那一个。
`has been defined as` 后面那个沿用来的值：selector Simpset 改了它（不只是 beta、eta 化）时印化简之后的样子，否则照成员存着的样子印；化简到达上限时也照存着的样子印（实现约定，concept C 与 concept A1）。
例：成员是用 `ord = int.order` 定义的，印的是 `"(≤)"`，不是 `"order.le int.order"`；成员存着 `{x. 0 ≤ x}` 时印 `"{x. 0 ≤ x}"`，不是 eta 化之后的 `"Collect ((≤) 0)"`。
照原样印只对有打印翻译的写法起作用（如 `{x. …}`）；没有打印翻译的 λ 由 Isabelle 的打印器自己缩写，`f (λx. 0 ≤ x)` 总是印成 `f ((≤) 0)`。
值不是由写在这个字段自己路径上的子句给的时，后面加一行说它从哪里来【已定，作者 2026-11-22 12:25 UTC「5. 批准」】。行里的第二句只在值是经映射来的时候印：

```
The component "carrier" of "int.ring" has been defined as "UNIV", but here you specified a different value "{x. x ≠ 0}"
The value comes from "add"⌂. The concept "ring" itself specifies "add.carrier" as "carrier"
```

节点自己存着这个叶子时（`ord = t` 给的 `ord.le`）只有第一句：`The value comes from "ord"⌂`；来自 `名字: "t"` 时是 `The value comes from "submonoid"⌂`。
子句写在通到同一个叶子的另一条路径上时也算"不是写在字段自己的路径上"，这一行照印；路径经过 header 的映射时带第二句，不经过时（`ordered_group` 实例上的 `group.carrier = v`）只有第一句。
一条路径经过不止一个 header 的映射才到这个字段时，第二句每个映射印一遍，由内到外，各以 `. ` 接在前一句后面【已定，作者 2026-11-24 08:11 UTC 对 concept A1 看了下面这个例子后：「可以」】。
例：`concept 'a pair = a :: 'a + b :: 'a`，`concept 'a dd = x :: 'a + v: "'a pair" where a = x  b = x`，`concept 'a ee = y :: 'a + w: "'a dd" where x = y`；
family `sbe` 里已有成员 `sbe.ee`，它的 `y = 1`，再定义这个成员时写 `w.v = sbp.pair`，而 `sbp.pair` 的 `a` 是 5：

```
The component "y" of "sbe.ee" has been defined as "1", but here you specified a different value "5"
The value comes from "w.v"⌂. The concept "dd" itself specifies "v.a" as "x". The concept "ee" itself specifies "w.x" as "y"
```

只经过一个映射时与下面的例子逐字相同：

```
The component "carrier" of "int.ordered_group" has been defined as "UNIV", but here you specified a different value "{x. True}"
The value comes from "ord.carrier"⌂. The concept "ordered_group" itself specifies "ord.carrier" as "carrier"
```

`of` 后面印的是正在定义的新成员（这个字段在新成员里的值已由 family 定下）；作者 12:25 UTC 批的例句里它就是新成员 `int.ring`。

**同一个字段的几个值不一致，而这个字段没有沿用来的值**（5.4"同一个字段经两条路给到时怎么比"）【已定，文案是作者 2026-11-22 12:20 UTC 给的；各行带位置标记是他 12:26 UTC「4. 好」】。
用哪一句按字段分，不按"在不在 family 里"分：这个字段有沿用来的值，用上面那一句；没有（family 之外，或 family 里新成员自己那几个节点的字段），用这一段。
一条命令里两种都有时，一个字段一段，各字段照它们在 concept 里的先后排。来自结构项的值照上面"字段值不一致"那一句的规则印（selector Simpset 改了它时印化简之后的样子），用户写的值照原样印。
作者对 concept C 的草稿说：「这里需要明确地写出写错的字段，然后 heading 要更直接一点」，并给出下面四行（他的原稿各行不带 `⌂`）：

```
The same component "carrier" of "int.ordered_group" is given different values
  carrier⌂ = {x. True}
  ord.carrier⌂ = UNIV
The specifications must be identical in term
```

各行的标记指向用户写的那条子句；第二行的指向用户写的 `ord = int.order`。每一行是"通到这个字段的那条路径 = 值"。
值是经整个节点带来的时候（用户写的是 `ord = int.order`），路径写到节点里的那个叶子（`ord.carrier`），值是在那个项上读出的值，照同一条规则印；用户直接写的值照原样印。
一个节点经两个被映射的叶子给到同一个字段时：`The same component "x" of "id.dd" is given different values`，两行是 `v.a = 1` 与 `v.b = 2`。
两条子句直接给同一个字段而值不同时（`carrier = "UNIV"  carrier = "{x. True}"`）两行的路径相同。
值来自 `名字: "t"` 时，那一行写字段自己的路径，标记指向那条 `名字: "t"` 子句，值是在 `t` 上读出的值，照同一条规则印；两条 `名字: "t"` 给出不同的值时两行的路径相同。
（`名字: "t"` 直接给每个叶子，名字不是路径，没有别的路径可写；concept C 与 concept A1 2026-12-02 的读法。）
比的是化简之后的项，`{x. True}` 与 `UNIV` 在 HOL 里相等，照样算不同；末行说的就是这一点。
例子里 `int.ordered_group` 是 family 的成员，接不到任何已有的节点上；family 之外印的是常量的名字 `int`。

**同一个字段的两个值比不出来**（5.4：比较时 selector Simpset 的一次调用到达步数上限）。它不是"值不一致"：系统没有比出结果
【已定，作者 2026-11-23 02:52 UTC 对 concept C 重拟的稿子：「可以，但不需要最后一句"Simplifying them did..." 直接删掉就好」，对两行里的值：「这里不用加引号」】：

```
Cannot tell whether the two values of the component "carrier" of "int.ring" are the same
  carrier⌂ = UNIV
  add.carrier⌂ = monoid.carrier int_add.group
```

各行的写法同上一段。经节点读出的值照写的样子印，它正是化简不出来的那个。
值有三个及以上时首行写 `the values`，不写 `the two values`【已定，作者 2026-11-24 08:05 UTC 对 concept A1：「好，但这个是何时显示？」；变体是 concept C 拟的，单复数照个数算】。
存下的值是 family 沿用来的那个时，它没有子句、没有位置：那一行写字段自己的路径、不带 `⌂`，值照成员存着的样子印【已定，作者 2026-11-24 08:06 UTC 对 concept A1：「好」】。
这时两行在用户眼里路径相同，分不出哪一行不是自己写的；作者批的时候这一点一并写给了他，所以不加字。
一条命令里一个字段比不出来、另一个字段的值不同时，合成一条报错，各占一段。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1800–1839 行 -->
**实例的 `where` 左边路径找不到字段**【已定，作者 2026-11-18「批准第二句」】。路径第一段就找不到（`concept_instance int: group where foo = …`）：

```
The concept "group" has no component named "foo"⌂
Its components are "carrier", "mult", "one", "inv"; its base is named "monoid"
```

第二行的列法与半句同 A 区的 A3：列法照 component 的个数有三种（另两种是 `Its component is "carrier"; its base is named "carrier_struct"` 与 `It has no components; its base is named "foo"`），
末尾都接 `; its base is named "…"`，有 major parent 时才带这半句
【半句：作者 2026-12-09 12:09:00 UTC「第一句文案批准」，三种写法见 major 链名字计划第 7 节；它取代原来的 `"super" stands for its monoid part`】。
路径第一段写 `super`、而这个 concept 没有叫 `super` 的字段时也报这一句。路径进到某个视图里才找不到（`concept_instance int: ordered_group where ord.foo = …`）时用 A3 的原句，`of concept` 后面是实例所属的 concept，冒号后面是那个结构在这个实例里的实际类型
【作者 2026-11-18「赞同你的建议」；句首说字段的那个词是作者 2026-11-23 11:06 UTC 对 concept A1 批的（「批准 #2」），2026-12-06 起是 `The component`（A 区文件第 10 节开头的用词规则）】：

```
The component ord: "int order" of concept "ordered_group" has no component named "foo"⌂
Its components are "carrier", "le"
```

这一句由类型层印，实例的 `where` 带路径时也用它。
路径在一个普通字段的下面还往下写时（`where carrier.x = …`），余下的路径整个当作找不到的名字印：`The concept "group" has no component named "carrier.x"⌂`，第二行照旧。
（句子不变；类型层的读法，concept A1 2026-12-02 报，concept C 同意。）

**`others` 右边用了没有定义的名字、有类型没定下来**：用 A 区 10.1 的原句（A5 的第二句与"needs a type annotation"两句），句中字段的位置写 `"others"`，`⌂` 指向 `others` 那条子句，短写 `= t` 时指向 `=` 后面的项。
如 `The assignment of the component "others"⌂ uses undefined constant "foo"`。
（句子不变；`others` 是保留的字段名，已批的 `The component "others" of "int.ring" is specified twice⌂` 就这样称呼它；类型层的读法，concept A1 2026-12-02 报，concept C 同意。）
作者 2026-12-02 10:52:32 UTC 对这一段与上一段"路径在一个普通字段的下面还往下写"：「2. 好」。

**`名字: "t"` 的项用了没有定义的名字、有类型没定下来**【已定，作者 2026-12-02 10:52:32 UTC 对 concept C 拟的三句：「1. 按你建议来」】。
子句的名字不是字段，所以不套 A 区那两句的主语，改为称呼这条子句本身，写法照"`名字: "t"` 与别的子句同写"那一句（`submonoid: "sub.monoid G H"⌂`）；后半句与 A 区的原句相同。`⌂` 指向这条子句。
例：`concept_instance (in group) normal: group where subgroup: "sub foo"`，`foo` 没有定义。

```
subgroup: "sub foo"⌂ uses undefined constant "foo"
```

```
subgroup: "sub (f {})"⌂ needs a type annotation on the term "{}"
```

```
subgroup: "sub (f {} [])"⌂ needs type annotations on the terms "{}", "[]"
```

这三句由类型层印。

**实例没给全字段**【已定，作者 2026-11-18「可以了」】。体内实例（2.5：未给的字段一律报错）、不在 family 里的全局实例、family 里没有成员可沿用的字段，都报这一句。
清单放在句末，一行一个字段，带这个实例的实际类型，行的格式同 2.2 `concept_instance` 结束提示里常量那一行；视图里的字段印路径（`ord.le`）。单复数按个数算。

```
These components of "int.group"⌂ are not specified:
  mult :: "int ⇒ int ⇒ int"
  one :: "int"
```

```
This component of "int.group"⌂ is not specified:
  mult :: "int ⇒ int ⇒ int"
```

**`where` 给了 header 定死的字段**（`og2` 的 header 定死了 `ord.carrier`，实例又给它，直接或经整个节点）【已定，A 区文件 10.1：作者 2026-12-06 02:18:13 UTC 对 concept A1「2. 赞同你的建议」，第 2 点建议的就是实例里保留 `of`、不合成（concept C 在 A1 的转录里核过）；句子由类型层印】：

```
The component "ord.carrier"⌂ of "int.group" is already specified by "og2" itself as "UNIV"; it cannot be specified again
```

**`where` 里写了两个 `others`**（`= 项` 之后又在 `where` 里写 `others = …` 也算）【已定，文案是作者 2026-11-22 12:25 UTC 给的】：

```
The component "others" of "int.ring" is specified twice⌂
```

**`名字: "t"` 与别的子句同写**（规则是作者 2026-11-22 07:06 UTC 定的，WHERE 计划第 2 节第 6 项"几种写法能否同用"）
【已定，作者 2026-11-22 12:46 UTC「批准第 7 条」；句中的 `specifies` 是他 2026-11-23 07:58 UTC「5. 点头」改的，原为 `gives`】。例：`where submonoid: "sub.monoid G H"  carrier = "H"`。

```
Cannot specify "carrier"⌂ because submonoid: "sub.monoid G H"⌂ already specifies every component of "sub.comm_monoid"
```

多写了几条时把它们都列在前面，两条用 and 连，三条及以上写成 `"carrier"⌂, "mult"⌂ and "one"⌂`：`Cannot specify "carrier"⌂ and "mult"⌂ because …`。

**`concept_family` 与两条 print 命令的语法错误，以及 `print_instances_of_family x` 而 `x` 没有声明为 family**
【已定，作者 2026-12-02 05:33:22 UTC 对下面四段：「全部批准」】。
前三段的格式是 A 区文件 10.1 的"Bad syntax 加一行正确写法的例子"，`⌂` 指向解析失败的那个词；第四段的 `⌂` 指向命令里的那个名字（`Unknown concept "…"⌂` 与它同一个样子，见本节末尾"`D` 不是 concept"）。

```
Bad syntax⌂. The correct syntax of concept_family is:
  concept_family int
```

```
Bad syntax⌂. The correct syntax of print_instances_of_concept is:
  print_instances_of_concept group
```

```
Bad syntax⌂. The correct syntax of print_instances_of_family is:
  print_instances_of_family int
```

```
Unknown family "int"⌂
```

**`concept_family x`，而 `x` 已经是一个普通全局实例的名字**（5.6；规则是作者 2026-11-22 10:35 UTC 定的）【已定，作者 2026-11-22 12:25 UTC「8. 批准」】。
第一个 `⌂` 是 `concept_family` 里的名字，第二个是那个实例的定义处。那个实例在当前 theory 里时：

```
Cannot declare the family "int"⌂ because "int"⌂ is already an instance of "group"
Please declare the family before that instance, and the instance will be named "int.group". Or use another name for the family
```

那个实例是导入进来的（用户改不了它的先后）时，第二行是 `Please use another name for the family`，首行末尾加上它定义所在的 theory：`… is already an instance of "group", defined in "Int_Group"`。
有两个及以上这样的实例时（来自不同的 theory，个数照算）：

```
Cannot declare the family "int"⌂ because 2 instances are already named "int":
  "int"⌂ defined in "Int_A" as an instance of "group"
  "int"⌂ defined in "Int_B" as an instance of "ring"
Please use another name for the family
```

**`concept_instance` 写在实例上下文之内**（5.1）
【已定，作者 2026-11-23 05:36 UTC：「直接说 "concept_instance⌂ cannot be used inside the context of the instance "group.normal"" 就够了，不需要第二句」】：

```
concept_instance⌂ cannot be used inside the context of the instance "group.normal"
```

**`concept_instance` 写在 locale、class 或不带名字的 context 里**（5.1"命令只有两种落脚处"）【已定，作者 2026-12-02 11:41:44 UTC 对 concept C 拟的四句：「全都批」】。
句式照上一句，同样各只有一句。不带名字的 context 指 `context begin … end`、`context fixes … assumes … begin`、`context includes … begin`，写在 theory 层或 concept 的块里都算。
第四句用于别的包做的目标，叫不出名字的。

```
concept_instance⌂ cannot be used inside the locale "foo"
```

```
concept_instance⌂ cannot be used inside the class "foo"
```

```
concept_instance⌂ cannot be used inside an unnamed context
```

```
concept_instance⌂ cannot be used in this context
```

判断写在哪里的函数 `Concept_Instance.host_of` 导出给 E 区的 `import_concept` 用，句首的命令名是它的参数【concept C 与 concept E 2026-12-06 商定】；`import_concept` 用这几句时的文案由 E 区报作者批（E 区文件），实例上下文里的情形 E 区在调它之前自己处理。

**在 family 里插入祖先**（5.6"不得插入祖先"）【已定，作者 2026-11-18；只点名提供那个节点的那一个成员、恒为单数，作者 2026-11-21 10:40 UTC「按你建议来」】。
它只用于新实例的 concept 拥有自己类型的情形，如 `int.group` 之后写 `int: monoid`。refinement 的成员与分叉另有文案，见下面"common base 没有自己的常量"。

```
Cannot define "int.monoid"⌂ because "int.group" has already provided "monoid"
```

**重复声明**：`a.C` 已经声明过（5.6"判断的先后"第 1 步）【已定，作者 2026-11-21 11:01 UTC「批准」】。

```
Cannot define "int.group"⌂ because it has already been defined
```

**common base 没有自己的常量**（5.6）【已定，作者 2026-11-21】。三句，作者 08:37 UTC「批准三句文案」。

refinement 的成员，拥有它类型的那个节点还没有任何成员【作者 07:54 UTC「好的，批准这两句文案」里的第一句】：

```
Cannot define "sub.comm_monoid"⌂ because the family "sub" has no "sub.monoid" yet. Please define "sub.monoid" first
```

refinement 的成员，那个节点只被更深的成员覆盖【作者 08:19 UTC「赞同建议二」，与分叉用相同的句式】：

```
Cannot define "sub.comm_monoid"⌂. You must define "sub.monoid" before "sub.group" to serve as the common base of "sub.comm_monoid" and "sub.group"
```

分叉【句式是作者 08:04 UTC 给的；`the common base of` 是他 08:19 UTC「赞同」的改法】：

```
Cannot define "int.ring"⌂. You must define "int.monoid" before "int.group" to serve as the common base of "int.ring" and "int.group"
```

后两句里 `before` 后面写的是提供那个节点的成员，即覆盖它的成员里最先定义的那个，只有一个。

**那个节点是另一个成员用路径只沿 major 链走的子句从别处拿来的**（5.6"路径只沿 major 链走的子句给出的节点上不能接"）【已定，作者 2026-11-21 09:32 UTC「批准了」；文字是作者改定的】。
作者对前几稿的要求：「用户看了你这个报错根本不知道要怎么办啊，不可操作啊」。作者定稿的第一行末尾有一个句号，照"每行行末不带句号"的规则去掉了，已报作者。
第二行引号里是用户在 `int.ring` 的声明里写的那一项，照原样印出；所以改用名字之后句子不用改（major 链名字计划第 3 节）。本段与下一段的例句里那一项照名字的写法写。

```
Cannot define "int.group"⌂ because "int.ring"⌂ takes its monoid part from "int_mult.monoid", but the monoid part must be "int.monoid" so that "int.group" can share it
You must define "int.monoid" first, and then define "int.ring" without "monoid = int_mult.monoid": "int.ring" will then take its monoid part from "int.monoid"
```

**新成员自己写的、路径只沿 major 链走的子句给出了本 family 已有的节点**（5.6 同名的一条）【已定，作者 2026-11-21 11:01 UTC「批准」；句子是作者 10:40 UTC 给的：
「请直接说问题所在。Cannot define int.ring⌂ with "super = int_mult.monoid". The monoid part of int.ring must be int.monoid 不就好了吗」】。
它只在新成员所接的那个节点有自己的常量时报；那个节点只被更深的成员提供时先报上面 common base 的那一句。引号里是用户写的那一项，照原样印出。
第二句点名的恒是新成员所接的那个节点与它自己的常量【已定，作者 2026-11-22 06:37 UTC「按你建议来」】。下面三句依次是：已有 `int.monoid`；family 里只有 `int.semigroup`；family 里只有 `int.group`。

```
Cannot define "int.ring"⌂ with "monoid = int_mult.monoid". The monoid part of "int.ring" must be "int.monoid"
```

```
Cannot define "int.ring"⌂ with "monoid = int_mult.monoid". The semigroup part of "int.ring" must be "int.semigroup"
```

```
Cannot define "int.ordered_group"⌂ with "monoid = int_mult.monoid". The group part of "int.ordered_group" must be "int.group"
```

带参数的 family 里，`must be` 后面是带着参数的项，整个在一对引号里：`… must be "sub.monoid G H"`。

**theory 合并时 family 的某个节点在两边由不同的常量提供**（5.6"theory 合并时同样检查"）【已定，作者 2026-11-22 05:24 UTC「批准合并报错文案」】。
`"A"`、`"B"` 是正在被一起导入、互相冲突的那些 theory；`defined in` 后面是那个成员定义所在的 theory，可能是 `"A"` 的祖先（句式 `"A" uses nat.monoid⌂ defined in "Nat_A"` 是作者 2026-11-21 15:36 UTC 给的）。
同一句管三种冲突，只是 `uses` 后面的成员不同：两边各有一个更深的成员；两边各自定义了 `nat.monoid`；一边有 `int.monoid`、另一边的 `int.group` 没有接在它上面。
作者对压成"每处冲突一行"的版本：「你这优化的人类根本看不懂了。求你别过度！可读性是基础要求！」
文案里的 `the monoid part of the family "nat"` 指 family 的那个节点（5.6）。

只有一处冲突时：

```
Cannot merge theories "A" and "B": they disagree on the monoid part of the family "nat"
  "A" uses "nat.monoid"⌂ defined in "Nat_A"
  "B" uses "nat.monoid"⌂ defined in "Nat_B"
You must define "nat.monoid" in a theory that both "A" and "B" import, to serve as the common base
```

有两处及以上时，第一行只报个数，每处一个条目，最后一行是固定的一句：

```
Cannot merge theories "A" and "B": they disagree on 2 parts of families
  the monoid part of the family "int" (common base: "int.monoid")
    "A" uses "int.group"⌂ defined in "A"
    "B" uses "int.ring"⌂ defined in "Ring_Base"
  the monoid part of the family "nat" (common base: "nat.monoid")
    "A" uses "nat.monoid"⌂ defined in "Nat_A"
    "B" uses "nat.monoid"⌂ defined in "Nat_B"
You must define each common base in a theory that both "A" and "B" import
```

牵涉到三个及以上的 theory 时【已定，作者 2026-11-22 06:37 UTC「按你建议来」】：
一处冲突下面每个有分歧的 theory 一行；第一行与最后一行列出全部牵涉到的 theory，两个写成 `"A" and "B"`，三个及以上写成 `"A", "B" and "C"`；最后一行的 `both` 相应换成 `all`。
多处冲突都在同一个 family 时，第一行写 `2 parts of the family "int"`，不写 `2 parts of families`。

```
Cannot merge theories "A", "B" and "C": they disagree on the monoid part of the family "int"
  "A" uses "int.group"⌂ defined in "A"
  "B" uses "int.ring"⌂ defined in "Ring_Base"
  "C" uses "int.monoid"⌂ defined in "C"
You must define "int.monoid" in a theory that "A", "B" and "C" all import, to serve as the common base
```

**两个 theory 各自定义了同名的成员、而它不提供任何节点**（5.6"不占任何节点的成员也要查"）【已定，作者 2026-11-22 12:25 UTC「9. 批准」】。只有这一处冲突时：

```
Cannot merge theories "A" and "B": they disagree on "sub.comm_monoid"
  "A" uses "sub.comm_monoid"⌂ defined in "A"
  "B" uses "sub.comm_monoid"⌂ defined in "B"
You must define "sub.comm_monoid" only once, in a theory that both "A" and "B" import
```

它与节点的冲突或别的名字冲突同时出现时合成一条【已定，作者 2026-11-23 07:58 UTC「4. 批准」；他看的是首行、末行与"中间每处一段，写法与已批的两句相同"】。
首行只报个数；每处一段，段首是那一部分或那个名字，段内各行与单独出现时的相同；末行是固定的一句：

```
Cannot merge theories "A" and "B": they disagree on 2 parts of families and 2 names
  the monoid part of the family "int" (common base: "int.monoid")
    "A" uses "int.group"⌂ defined in "A"
    "B" uses "int.ring"⌂ defined in "Ring_Base"
  the monoid part of the family "nat" (common base: "nat.monoid")
    "A" uses "nat.monoid"⌂ defined in "Nat_A"
    "B" uses "nat.monoid"⌂ defined in "Nat_B"
  "sub.comm_group"
    "A" uses "sub.comm_group"⌂ defined in "A"
    "B" uses "sub.comm_group"⌂ defined in "B"
  "sub.comm_monoid"
    "A" uses "sub.comm_monoid"⌂ defined in "A"
    "B" uses "sub.comm_monoid"⌂ defined in "B"
You must define each common base, and each name only once, in a theory that both "A" and "B" import
```

照这一句算出的三种变体【已定，作者 2026-11-23 08:02 UTC「批准」；concept C 拟】：
个数为一时首行里写 `1 part of a family`、`1 name`，如 `they disagree on 1 part of a family and 2 names`；
两处及以上的节点冲突都在同一个 family 时照上面多处冲突的写法，如 `they disagree on 2 parts of the family "int" and 1 name`；
只有名字冲突、两个及以上时，首行是 `they disagree on 2 names`，末行是 `You must define each name only once, in a theory that both "A" and "B" import`。

**`if` 子句起名 `of_concept`**（5.1，保留名）【已定，作者 2026-11-21 09:10 UTC「批准of_concept 保留名的文案」；句式照 A 区 10.1 已批的 `ambient` 那一句】：

```
The name "of_concept" is reserved and cannot be used as the name of an assumption
```

**family 里新成员的参数表与被沿用的成员的不同**（5.6"判断的先后"4a）【已定，作者 2026-11-22 12:20 UTC「2. 批准」】。三种，按 `a.P` 的参数个数分；每一行自己算单复数：

```
Cannot define "sub.group"⌂: it must take its monoid part from "sub.monoid", so it must have the same parameters in the same order
  "sub.monoid" has the parameters "G", "H"
  "sub.group" has the parameters "G", "K"
```

```
Cannot define "frac.field"⌂: it must take its ring part from "frac.ring", so it must have the same parameter
  "frac.ring" has the parameter "D"
  "frac.field" has the parameter "E"
```

```
Cannot define "int.group"⌂: it must take its monoid part from "int.monoid", so it must have no parameters
  "int.monoid" has no parameters
  "int.group" has the parameter "n"
```

这一句后面不加提示【已定，作者 2026-11-22 12:26 UTC「3. 按你建议来」】。

**family 里新成员与被沿用的成员类型对不上**（5.6"继承规则"里"类型"一条）【已定，作者 2026-12-02。首行是他给的，10:04:14 UTC：「Cannot define "z.ring"⌂: its monoid part must equal z.monoid, but:」；
整段连同下面两种情形 10:09:21 UTC：「好，可以定稿了」。末行是他 2026-11-21 定的：「建议改为"请检查你的类型 declarations"」，英文是 concept C 照这句话译的】。
它取代他 2026-11-21 批的那一句（`… its hom part must have the type of "x.hom", which the family "x" already has`）；对那一句他 2026-12-02 10:02:39 UTC：「根本看不懂你想说什么」。
首行说新成员的那一部分必须等于所接的成员，`must equal` 后面是那个成员的名字；下面两行把两边的类型摆在一起，各是"名字 :: 类型"。

成员不带参数时，两行各印一个类型：被沿用的成员的类型，与新成员在所接节点上的类型。
例：已有整数上的 `z.monoid`，再写 `concept_instance z: "nat ring" …`：

```
Cannot define "z.ring"⌂: its monoid part must equal z.monoid, but:
  z.monoid :: "int monoid"
  the monoid part of z.ring :: "nat monoid"
Please check your type declarations
```

成员带参数时，第一行印被沿用的成员作为函数的类型，第二行印新成员交给它的各个参数的类型（结构参数是套上视图之后的类型）与新成员在所接节点上的类型，所以两行只在真正对不上的地方不同。
结构参数到不了 `a.P` 要的类型时（没有那串视图，如 `a.P` 的 `G` 是群、新成员的 `G` 只是幺半群），那一格印参数自己的类型。
例：`sub: monoid … for G :: "'a monoid" and H :: "'a set"` 之后写 `sub: group … for G :: "'a group" and H :: "'a list"`：

```
Cannot define "sub.group"⌂: its monoid part must equal sub.monoid, but:
  sub.monoid :: "'a monoid ⇒ 'a set ⇒ 'a monoid"
  the monoid part of sub.group :: "'a monoid ⇒ 'a list ⇒ 'a monoid"
Please check your type declarations
```

**不再列的一个变体**【concept C 2026-12-02 照方案评审的建议拿掉；作者 2026-12-10 03:58:18 UTC「同意，维持拿掉」】：被沿用的成员的类型比所接的节点深时，第一行与那个成员的一行写成 `the L part of Y` 的那个变体
（作者 2026-11-21 对 concept C 报的"请你看的三处"答「批准」，2026-11-22 06:53 UTC 在 concept A1 的会话里「2. 按你建议来吧」）。
经命令到不了它：common base 的规则先报错。只有 ML 层的调用者让一个更深的成员去提供浅的节点时才会走到，而 ML 层的调用方是可信的，不为他们另设文案。

**`if x: "类型"` 里的类型不是 concept 的类型，也不是某个 concept 类型的缩写**（5.2，如 `if x: "nat set"`）【已定，作者 2026-11-21，逐字：
「应该是 `x: "nat set"⌂ is not a valid assumption. If you meant to declare a variable, write: for x :: "nat set"` 直接 if 开头太奇怪了」】。

```
x: "nat set"⌂ is not a valid assumption. If you meant to declare a variable, write: for x :: "nat set"
```

**类型是用户自己的类型缩写、展开后是某个 concept 的类型**（5.2；例 `type_synonym 'a cg = "'a comm_group"`，`if K: "'a cg"`）
【已定，作者 2026-11-21「赞同两种情形各用一句」；2026-11-22 12:20 UTC 看了全文，答「1. 批准」】。
句式的方向是作者 2026-11-21 给的：「建议第二种情形要说的具体一点 "K: "'a cg" seems to refer to a concept but no concept is named "cg". Please write the type name of the concept ..." 大概这样」。

```
K: "'a cg"⌂ seems to refer to a concept, but no concept is named "cg". Please write the type name of the concept you mean, such as "'a group"
```

句末那个类型是用户写的类型把缩写展开之后的那个类型，类型层给出拥有它的 concept（这里是 group）；用户指的若是同类型的另一个 concept（如 comm_group），系统无从知道，所以写成 "such as"。

**随类型设计不再有的文案**（类型设计 1.2）：family 的成员写了 `more = …` 的那一句（`Cannot assign the field "more"⌂ to int.group, …`，作者 2026-11-23 给的），实例里已经没有 `more`。

**多余的 `rewrites` 等式的 warning**（5.1 第 3 步）【已定，文案是作者 2026-11-30 10:44:45 UTC 给的：「建议 The rewriting "Units int.ring = Units int.monoid" is redundant and thus ignored」；
带位置标记的写法他 2026-12-03 06:56:12 UTC：「批准 多余 rewrites 的 warning。位置标记你自决」，标记放在后引号之后是 concept C 定的，照本节开头的规矩】。
引号里是用户写的那条等式，照他写的样子；每条被忽略的等式各发一条，发在那条等式的位置上。
要有标记的原因：一条 warning 要指到命令里的某一处，文字里就得带位置标记，否则它挂在整条命令上。

```
The rewriting "Units int.ring = Units int.monoid"⌂ is redundant and thus ignored
```

**`concept_instance x: D` 的 `D`、`print_instances_of_concept D` 的 `D` 不是 concept**
【concept C 定，2026-12-03；作者同日 06:56:12 UTC 对"印什么"：「你自决」。此前印的是类型层的 `Unknown concept "x"`，不带位置，没有报批过】。三种情形：

名字根本不是类型（打错字）：Isabelle 自己的报错，命令不另拟。`D` 写成带引号的类型时（`"'a grup"`）本来就是这一句，只写名字时与它一致。

```
Undefined type name: "grup"⌂
```

是类型，但不是任何 concept 的类型（`nat`、`"nat set"`）。照已批的 `Unknown family "int"⌂` 的样子，引号里是用户写的那个类型，`⌂` 指向它：

```
Unknown concept "nat set"⌂
```

用户自己的类型缩写，展开后是某个 concept 的类型（`type_synonym 'a cg = "'a group"`，写 `e: "int cg"`）：系统分不出指的是 group 还是与它同类型的 comm_group。
用的是 `if` 子句已批的那一句（上面"类型是用户自己的类型缩写"），句首换成这条声明里写的"名字: 类型"；只写缩写的名字时（`e: cg`）句末的例子也只写名字（`such as "group"`）。
`print_instances_of_concept` 没有这一种：缩写的名字在那里报上一句 `Unknown concept "cg"⌂`。
这条命令收的是类型的名字，不是类型：带参数的类型（`"nat set"`）在它那里属于第一种，报 `Undefined type name: "nat set"⌂`。

```
e: "int cg"⌂ seems to refer to a concept, but no concept is named "cg". Please write the type name of the concept you mean, such as "int group"
```

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1965–1968 行 -->
**`rewrites` 等式的一条前提是合取、里面有 concept 谓词作用在一个项上的合取支**（规则在 5.1 第 7 步"存下 `rewrites` 等式"）
【已定，作者 2026-12-03 08:24:19 UTC 对 concept C 拟的两句：「但你的文案是可以的。批准」；同一条消息里：「我建议这两处统一（文案不用）」，
"两处"指这里与 concept 的 header 里的假设（D 区），规则统一，文案各拟各的】。
两种模式是同一句话，只差一个词：flex mode 的 warning 写 `should not have`，strict mode 的报错写 `cannot have`，与 B 区已批的那几句同一个句式。
第一个引号里是用户写的那条等式，照他写的样子，`⌂` 指向它；后面引号里是查出的合取支，查出不止一条时用复数。

```
The rewriting "group K ∧ x ∈ carrier K ⟹ f (sub K) x = g x"⌂ should not have the concept fact "group K" inside a conjunction. Please write it as a premise of its own
```

```
The rewriting "group K ∧ concept (sub.monoid K H) ∧ x ∈ H ⟹ f (sub.group K H) x = g x"⌂ should not have the concept facts "group K" and "concept (sub.monoid K H)" inside a conjunction. Please write each as a premise of its own
```

**实例上下文里不能用 `global_interpretation` 与 `sublocale`**（分册第 1 节）【已定，作者 2026-12-05 05:16:38 UTC「批准这三处文案」】。
照 concept 的块里 A 区已批的那两句写，只换了"在哪里"与"不是 locale 的是什么"；报错由实例上下文那个 target 的操作表给出，出现在 interpretation 的证明结束、登记的时候，不改 locale 一侧的代码。引号里是实例照用户写的样子。

```
global_interpretation cannot be used in the context of the instance "group.sub"
Please use interpretation instead, whose facts last until the end of this context, or write global_interpretation outside the context of the instance
```

```
sublocale cannot be used in the context of the instance "group.sub": an instance is not a locale
Please use interpretation instead, whose facts last until the end of this context
```

**Isabelle 打印实例上下文时的头一行**（如 `print_context`）【已定，同上】：`instance` 加实例名，后面照 Isabelle 的格式列固定的变量，有假设时列那条假设、不带名字（绑在 `<末段>_axiom` 上的是由它推出的另一条命题），没有假设时不列。

```
instance group.sub
  fixes \<S> :: "'a group" and H :: "'a set"
  assumes "concept (group.sub \<S> H)"
```

### 10.2 待提

现在没有待提的文案。

不设文案的：带参数的实例成环（作者 2026-11-18「赞同」：`where` 与 `if` 子句写下时本实例的常量还不存在，只能提到在它之前定义的实例，不可能成环）。

## 11. 待定问题（本文件只收 C 区的）

### 11.2 还开着的

- 体内实例的 `where` 右边与 `if` 里写宿主字段的短名字（4.3 的例子 `mult = mult`、`x * y`、`H ⊆ carrier`）靠 D 区在块里的读取。
  类型层只认参数里的自由变量：短名字没有被读成宿主的字段时，报的是 A5 的 `uses undefined constant`。D 区接上之前，原型里要写全（`monoid.mult (group.monoid \<S>)`）。
- **声明里的标记**。规则是 concept D 2026-12-03 定的，在标记计划 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 3.5 的 `concept_instance` 一组，以那里为准；
  `where` 子句的值与 `rewrites` 等式里写的注解 `t ⟦structure: C K⟧` 不报错，只管它注解的项 `t`（作者 2026-12-03 对 concept D 定，标记计划 3.4；分册第 4 节记着原话）；
  它由 D 区在读那个项时读完去掉，命令不为它做任何事。命令这一侧已写在 `read_spec` 里，用的是 D 区在 Pure 里的函数：
  - 语法：`for G :: T (structure)`（`Proof_Context.take_structure_vars`）；`if` 子句后面一个可有可无的 `(structure)`（`Parse.propp` 外套 `Scan.permissive`，读不成或带 `(is …)` 时退回 `Parse.prop`）。
    括号里别的东西，`(is …)` 在内，留到命令末尾，报 10.1 的 Bad syntax，位置在那个括号；跟在 `(structure)` 后面时位置在 `(structure)`。括号 `(structure "K" :: "T")` 不用命令做什么。
  - 类型写法的 `if G: "'a C" (structure)` 的标记照写出来的类型名取 concept，与它的条件 `C G` 相同（refinement 的类型是缩写，不展开）。
  - 第 1 步里各项的先后照标记计划 4.1：参数上的标记（类型写法的 `if` 在前，然后 `for` 变量），`名字: "t"` 的项，各条 `if`，各个值。
  - 第 1 步最后那一次读入用 `Syntax.check_terms_marks`，交回的标记 `add_marks` 再 `merge_marks` 放进 context，然后才调类型层。
    之后的每一次读入都在由它延伸出的 context 上做：类型层拿到的就是这个 context，证义务的 context 由它 transfer 得到，`rewrites` 在证义务的 context 里读。
  - 单独读一个值来定它自己的 concept 时，也带着参数上与 `if` 里的标记；那些 `if` 单独读不通时只带参数上的，错由最后那一次读入报。
  - 测试在开发 session `ai-artifacts/concept_C_core/marks_dev/`（只读地链到 D 区的原型，不提交）；D 区的文件提交之后移进 `tests/Instance`。
- **D 区接上之后，第 1 步的线索怎样试**【做法 concept C 2026-12-03 定，等 D 区接上时做、实测；问题是 concept D 的小组提出的，concept C 对着原型核过，成立】。
  第 1 步的规则是"必须读得通的部分先要读得通，线索一条一条加、加了还读得通的才留"（5.1 第 1 步）。它默认读不通只有一种原因：类型相抵。
  D 区接上之后多一种：一个符号有几个候选、类型还定不下来，D 区在读入的最后报"类型未定"。这不是相抵，而正是要靠线索来定的情形。
  例：`concept_instance (in group) sub: group where carrier = H  mult = mult … if closed: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H" … for H`，`H` 没写类型。
  必须读得通的部分里 `x * y` 有群的乘法与 Isabelle 的 `times` 两个候选，`H` 的类型要靠 `carrier = H` 那条线索才知道，所以这一部分单独读就报"类型未定"；
  于是每一条线索试的时候都读不通、都被放下，最后报的是"类型未定"，而这条声明本来读得出。把 `H` 的类型写明就没有这个问题。
  - 做法：试每条线索的那些读入，改调 D 区的检查函数（`CONCEPT_D_NOTATION_PLAN.md` 6.7 的 E1 (d)，concept D 应这一条的需要加的；名字待定）：
    它收一批项，只答"类型对不对得上"，不交回读出来的项；命令不再自己 `can (Syntax.check_terms ctxt) …`（今天 `concept_instance.ML` 第 1 步里那一处）。
    算作对不上的：类型相抵、"没有候选对得上"、stage −200 当场的报错；算作对得上的："类型未定"与分不开的歧义。最后那一次读入照常，还未定的由 D 区在用户写的符号上报。
    这种试读里，类型推断之后的 check stage 不跑；别的 kind 有没定的 node 排在前面时（如点号写法开了以后），这条线索算对不上。"哪些线索留下"的规则不变。
    上面的例子里 `carrier = H`、`mult = mult` 两条线索因此都留下，最后一次读入时 `H :: 'a set`，`x * y` 是群的乘法。
  - 今天的原型里没有 D 区，这个问题不出现，也测不了。
- **实例上下文里定义的常量的短名与 mixfix**：照分册第 1 节写进实例自己的表，那张表归 D 区，还没有。在它接上之前，实例上下文里 `definition foo (infixl "⊚" 70) …` 只得到长名 `group.sub.foo`，mixfix 不起作用，也不报 warning
  【concept C 定，2026-12-05：缺口由 D 区补上，不为它另拟文案；concept A1 的 target 通知定义出常量的那个钩子将来带上"是谁的块"，D 区的实例表接在那里】。
- 导入之后在 `context group.sub` 里写 `group.closed`，得到的是 `group.sub` 的那条副本，不是 group 的一般 lemma；分册第 1 节写着"group 的那条要写 `group.closed`"（作者 2026-11-12 确认）。
  这是副本命名的后果；查找链里的 qualifier 带不带 theory 名各文件说法不一。归 B 区与 E 区核对（E 区文件 11.5 记着同一件）。

### 11.5 已了结、留一句备查的

- `(in X)` 写在块里时照 Isabelle 原来的做法：先离开这个块、跑完命令、再把块重新打开（5.1"`命令 (in N) …`"）。
  要不要改它，是"在块里打开另一个有名字的 context"那个功能的问题之一（`NAMED_CONTEXT_IN_BLOCK_PLAN.md` 第 11 节 M4）；
  那个功能初版不做（作者 2026-11-22，那份计划开头），并且长期搁置【作者 2026-12-10 03:51:16 UTC 对 concept C：「嵌套 contexts 我们近期不会做，可以先长期搁置」】；
  这一问随它搁置，不用定。那个功能重新启动、又改了 `(in X)` 的话，5.1 里"数据没有了"那一句随之变。

- 激活列表里不带标记的条改为 item rule（作者 2026-12-05 02:39:42 UTC 在会话 concept B2 里定），contrib/concept 2131ab4 落地；5.1 第 7 步"激活"一条已照它改写，命令的代码不变。
  item rule 用得上的义务在第一阶段原样留给第二阶段（item rule 计划第 14 节第 7 项，作者 2026-12-05 16:18:14 UTC 批了）。
  5.1 第 4 步要重核的几个例子 2026-12-09 用探针核过（`concept_C_core/probe_dist0/`，不提交），都照那里写的：
  `int_add.ocg` 之后 `comm_group int_add.group` 有可用的规则、由 `concept_fact` 证出；family 里有 `int_b.monoid` 与 `int_b.comm_group` 时 `zb: comm_group where group = int_b.group` 与别名的别名 `zb2: comm_group where group = zb` 什么都不留。
  `D s` 证不出而子目标化到更深的来源上的情形不另加机制：子目标有可用的规则就交阶段二，证不出原样留下（5.1 第 4 步"其他 `obj`"，作者 2026-12-09 重申）。
- `concept_selector` 交给 Sledgehammer 的等式要先自己消掉 `concept K` 这类条件（5.2"用户没法点名用这些等式"）：A 区文件已写，在它 11.2 的"B 区文件 11.2 里要 A 区跟着改或一起定的"一条下，由 concept A1 维护。
- 带 qualifier 的视图由 `others = t`、`= t` 逐叶子补上、不认来源的问题：ring 的测量（`concept_C_core/measure_ring_2026-12-06/`，不提交）显示不止 `D t` 证不出时才有，
  只改一个字段的变体（反环）也要重证整个视图；作者 2026-12-06 定由类型层从值上认（WHERE 计划第 3 节第 2 项"带 qualifier 的视图也从值上认来源"，5.1 第 4 步）。
- `private concept_instance …` 与 `qualified concept_instance …` 在哪里都报错，没有"不起作用、也不报错"的地方，命令不为它们做任何事（concept C 2026-12-06 实测）。
  theory 顶层、concept 的块（与 Isabelle 自己的 locale 块一样）都没有 local scope，Isabelle 自己报 `Missing local scope -- cannot restrict name space accesses`；
  不带名字的 context 有 scope，而命令在那里不许写（10.1），写在 concept 块里嵌套的不带名字的 context 里也一样。测试在 `contrib/concept/tests/Instance/Core_Test3.thy` 末节。
- 讨论小组 2026-11-22 主张的"阶段一在每个节点上试着由来源关掉它"没有采用。作者当时说「好的，但你要记下来，之后要认真考虑一下」；
  2026-12-06 原型实测之后（三个 Opus agent 讨论，材料 `concept_C_core/discuss_stage_one_step_2026-12-06/`，不提交）：顶上目标以外的节点，现在的流程已经先改写成关于来源的话、再由阶段二关掉，再加一步是重复；
  它担心的那条链（5.6"命令怎么用它"第 4 步）实测起作用。差别只在顶上的目标，那里加了 5.1 第 4 步"顶上的目标取自同类型的来源"那一步。
  另一种更小的做法（把等式的条件 `concept s` 写成 `A`）也不需要。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2262–2262 行 -->
- 作者 2026-11-12 一条被重写的消息里的两个语法设想（`for G :: group` 取代糖、实例项作 parent）：都不再待议。
  "`for G :: group` 取代糖"算放弃【作者 2026-11-22 06:59 UTC「1-17 按你建议来」，清单第 17 条；`if K: "类型"` 的写法 2026-11-19 已定保留】。
  "实例项作 parent"（`concept X = C + a: "G.sub H" for G :: group`）在他 04:46 UTC 的那一版里；他 05:21 UTC 自己把那条消息换成了另一种写法：
  实例项写在 header 的 `assumes` 里（`concept X = group + H :: "'a set" assumes "group (G.sub H)"`），并提出 `+ 名字 :: 类型`，这就是现行的 header 语法（A 区）。
  被换掉的消息不算决议，所以这个设想算放弃（concept C 的读法；两版原文在转录 `f5beceb2-9619-4f63-a018-de3b65273f48.jsonl` 里，2026-12-02 核到并报作者）。
