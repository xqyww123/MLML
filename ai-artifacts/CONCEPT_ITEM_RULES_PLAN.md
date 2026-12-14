# concept：把激活列表里不带标记的条登记成 item rule（单独的计划）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_B_REASONING.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

由会话 concept B2 写、维护；代码归 concept B1（`concept_reasoner.ML`、`concept_fact.ML`），搜索一侧归 concept A1（`concept_search.ML`、`concept_type.ML`）。
本文件只写现行的设计、没有定的、作者的决定；经过与讨论在下面列的目录里，不在这里。

**来历与材料**（都不提交）：
- 设计小组：`ai-artifacts/concept_items_as_rules_design_2026-12-05/`（任务书 `brief.md`，三份设计与各自的攻击，编者的定稿 `final.md`）。
- concept B1 的评判 `judgement_B1.md`（接受，带四处改动）；concept A1 对搜索一侧的评判 `judgement_A1.md`（接受，改几处文字与做法）。本文件都已照改。
- 方案评审：`ai-artifacts/concept_item_rules_plan_review_2026-12-05/`（`ruling.md`：照改之后可以实施）。它列给作者的几处在第 14 节；
  列给本文件作者的几处，作者 2026-12-05 06:46:41 UTC 交 concept B2 自定（「你跟 an Opus agent (team) 再讨论一下，然后我交给你自决了。
  能用实际测量说话当然是好的」）。第 6 节的那一处交了一个小组（第 6 节）；另外九处 concept B2 照评审改了，没有经小组讨论；
  一个 Opus agent 复看了这九处（同一目录的 `second_look_nine_fixes.md`），它查出的不一致已照改。
- 量与探针：`ai-artifacts/concept_B_prototype/port/forward2/REPORT.md`（交 fact 与整段证明的时间）、`port/items_goals_probe/REPORT.md`（多出的目标是什么）；
  concept B1 与 concept A1 的答复 `concept_B1_answers.md`、`concept_A1_answer_on_the_search.md`，都在设计小组的目录里。

## 0. 用词

只用已有的词；下面几个是设计小组定稿里定义的，照原文的英文写：
- **激活列表、激活列表里的一条、带标记的、不带标记的、闸、预测、快的那一步**：照 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节与 `CONCEPT_PLAN_INDEX.md` 的术语表。
  一句话：声明 concept `C` 时，包算好"`C ?S` 带出哪些 fact"的一张列表，它的每一条是一条定理 `C ?S ⟹ D (u ?S)`；
  一条 `C t` 交给包时，包把列表代进 `t`、化成 selector-normalized form、存进表，这叫激活。
  列表里有已登记的规则推得回来的那些条是带标记的，闸在激活时跳过它们；其余是不带标记的，每次激活都化成 selector-normalized form、存下。
- **用词的规矩**：激活列表的元素叫"激活列表里的一条"，不叫"项"；`C t` 里的 `t` 叫"结构项"，不单说"结构"
  【作者 2026-12-05 14:38:46 UTC 在会话 concept B1 里批的】。本文件里上下文清楚时简作"这一条""带标记的条"。"项"只用来说 term 与编了号的要点（"第 2 项"）。
  **selector-normalized form**（简作 form；此前写作"形式"）、**化成 selector-normalized form** 照术语表：一个命题的 selector-normalized form 是 selector Simpset 化简它之后的命题。
- **item rule**：激活列表里一条的定理 `C ?S ⟹ D (u ?S)`，在声明 `C` 时登记进 intro table 的 theory 部分，当作倒着用的规则。
- **fact in hand**：intro table 里一条不带前提的条目（上下文部分里它的 mask 成立时，或在 theory 部分里）。
- **discharge at the match**：搜索用一条规则时，它的一条 concept 前提若由一条 fact in hand 沿 parent 边给出，就在匹配这条规则时当场用那条 fact 的定理闭合，
  不作为目标提出（第 5 节）。
- 搜索的词（leap、生效距离、concept 距离、不留条件的方案）照 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 0 节；
  叶子（leaf，record 里的一项数据）照 `CONCEPT_PLAN_INDEX.md` 的术语表。

## 1. 本质与作者的决定

**本质**：激活列表里不带标记的一条只取决于 concept，不取决于交进来的 fact `C t` 里的 `t`；把它在声明 concept 时登记成一条倒着用的规则，激活时就不必每次化成 selector-normalized form、存下。
只带前提 `C ?S`、能写成规则的每一条都由一条声明时登记的倒着用的规则够得着（视图的规则、header 规则或 item rule），"带标记"只剩一种定义，闸是唯一的判断；
写不成规则或不该写成规则的几类（第 2 节）照今天。

**作者的决定**【2026-12-05 02:39:42 UTC，在会话 concept B2 里，对"激活列表里不带标记的那些条：每次激活时存下，还是声明时登记成一条倒着用的规则"：
「这是非常好的优化！激活本质上是一种前向规则。我们一直在讨论滥用 concept extraction 的问题。而这里的优化不久能减少前向规则吗！我认为一定要做的。
但具体如何做，你可以先研究（相对建议 run an Opus agent team）单独写成计划，走方案评审，然后实施」；
括号里是他 02:41:55 UTC 改过的说法，原话是「如有必要 run an Opus agent team」】。
- 做不做已定；怎样做是本文件。次序：本文件，方案评审，再实现。
- 此前量到的（`port/forward2/REPORT.md`，测量用的拷贝，item rule 登记成不安全的、搜索不改）：交 fact 快一倍（六段证明合计 4.3 变 2.1 毫秒），
  搜索提出的目标多到 1.9 倍（403 变 758），fact 在上下文里的整段证明慢 5% 到 6%。
- 多出的目标是什么（跑过，`port/items_goals_probe/REPORT.md`）：全是 item rule 的前提 `C t`，在一次搜索里每用一条以它为前提的规则就提出一次；
  证明不重复（内核的表里有），重复的是计数、化成 form 与算键。换成系统标安全的标记一个都不少。
- 所以本设计的第一个目标是让搜索不把省下的时间花回去：第 5 节的 discharge at the match 让这些前提不再作为目标提出。

## 2. 激活列表里哪些条有 item rule

激活列表里的一条有自己的 item rule，当且仅当下面四个条件都成立（提到实例常量的条也一样，第 14 节第 2 项）：
1. 没有一条在声明时登记的规则给它打标记（第 4 节的定义）。
2. 它只有一个前提 `C ?S`（`concept_reasoner.ML` 的 `direct`）。
3. 它的 concept 不是谓词 `concept`。
4. 结构项 `u` 的头不是 schematic 变量，且 `?S` 出现在 `u` 里。

逐类：
- 部分：`comm_group (twin.a ?S)`、`field (dec.d0 ?S)` 有；`twin` 2 条，`quint` 5 条，`dec` 10 条。
- 带下标的 leaf 上的条（leaf 对每个下标给出一个结构项，如 `graded.comp ?S ?i`；不是术语表里的 family）：`comm_group (graded.comp ?S ?i)` 有。
- 部分上的普通函数：`group (f (twin.a ?S))` 有，键是 `f`。
- 加强继承来的部分的 refinement（如 `ordered_ring ?S ⟹ ordered_group (ring.add ?S)`）有，键是那个部分的视图（代价见第 12 节）。
- 后代的条、嵌套部分的条（`twinr` 的 `comm_group (twin.a ?S)`，`quad` 的 `field (dec.d0 (quad.p ?S))`）没有自己的：`twin`、`dec` 的 item rule 给它们打标记。
- 结构项的头是 schematic 变量的：没有（表不收这种键，今天也不存）。
- 结构项里没有 `?S` 的（如 `zfn ?S ⟹ cring int.ring`）：没有，每次激活照今天存下。
- 谓词 `concept` 的：没有（闸从不跳过这种条，规则省不了什么）。
- 里面有实例常量的：有，与别的条一样登记成 item rule【作者 2026-12-06 03:14:41 UTC 定的方向，第 14 节第 2 项】。
- 带别的前提的：本计划里没有，照今天；把它们也纳入的设计在 `CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md`（第 14 节第 3 项）。

## 3. item rule

- **陈述**：列表导出的那一条的定理，如 `twin ?S ⟹ comm_group (twin.a ?S)`。
- **名字**：系统生成的 concept intro rule 都要有名字【作者 2026-12-09 02:20:41 UTC 在会话 concept C 里：「所有系统生成的 concept intro rules 必须有 name binding」；
  它取代 2026-12-02 03:30:19 UTC 的「不需要」；怎样取名他 02:54:45 UTC 交给 Fable agent 定（「这个交给 a Fable agent 去决策，之后不用知会我」）；concept B2 核过那个会话的转录】。
  作者自己另定的两件【会话 concept C 的转录，concept B2 核过】：条目不存名字（2026-11-26 定，2026-12-09 02:24:18 UTC 答"派生的条目是否要记住来源的名字"：「不必要」）；
  补强出来的不起名字（02:22:13 UTC「好」）。
  Fable agent 定下的【`ai-artifacts/concept_C_core/naming_system_rules_2026-12-09/item_rules_decision.md`，不提交】：
  - 与 header 假设存下的 fact `C.a`（或 `C.a(i)`，照它的 attribute 之后）陈述相同的 item rule（`rule_prop` 相等，aconv）用那个名字。
  - 其余的合成一条 fact `C.item_rules`，照激活列表的次序（`C.item_rules(1)`、…）；没有其余的就不绑。不带 attribute，登记不变；
    不经 block 的 notes 绑，导入的钩子不复制它。`context C` 里 `item_rules` 读作 `C.item_rules`。
  - 例：`twin` 的 header 假设是 `ta`、`tb` 时什么都不绑；是 `ab: "comm_group a ∧ comm_group b"` 时 `twin.item_rules(1)` 是 `twin ?S ⟹ comm_group (twin.a ?S)`、`(2)` 是 `b` 的那一条。
  - 每个 concept 里 `item_rules` 都是保留的名字，不论这条 fact 在不在（文案在第 11 节）。
  - 做法：concept A1 在 `concept_package.ML` 做三处检查与一个绑 fact 的入口；concept B1 在 `concept_reasoner.ML` 的 Declared 钩子里，`register_item_rules` 之后分出其余的、经那个入口绑。
- **存在哪里**：intro table 的 theory 部分，键是 `u` 的头（`twin.a`、`dec.d0`、`graded.comp`、`f`）。
- **谁写**：`declare_activation` 自己，在算完列表与标记之后，经一次 `register_theory`。所以"这一条由自己的 item rule 打标记"与"这条规则在表里"在同一步里写下。
- **登记什么：只登记规则本身，不拆它的结论**
  【作者 2026-12-05 14:52:34 UTC：「不啊，你现在是在 concept extraction 中拆的，不是在 concept intro rule 的注册中拆的，不冲突啊」】。
  - 条目是规则经 `own_entries` 补强后的样子，连同它的 base 事实条目；不调 `activation_entries`，`rule_entries` 不改。
  - 这不动作者 2026-11-27 定的"`[concept_intro]` 规则登记时也拆"：那一条说的是用户写的规则；item rule 出自声明 concept 时的 concept extraction，拆已经在那里做过。
  - 不拆不丢东西【跑过，`port/b2inst/REPORT_rule_only.md`；材料是整组测试与测量用的库】：拆 item rule 一共只多给 14 条条目，
    不拆时每一条照样证得出，`C t` 交给了包与只是在手上两种情形都核了；测量的 2121 次调用、整组测试、存下的条目互证，拆与不拆结果相同。
    这 14 条里只有 2 条是同一张列表里的条；5 条是表本来就不收的 `C ?S ⟹ concept ?S`；4 条是实例项的各部分；2 条视图的规则已经给了；
    1 条被同一个结构项上更强的一条盖住。所以"拆出的都是列表里别的条"这句话不成立，成立的是"拆出的每一条不拆也够得着"。
  - 不提实例常量的 item rule，拆开什么都不多给：登记时结构项是固定的 `S`，快的那一步把它们的列表整个跳过。
  - 此前在测量用的拷贝里拆过，看到两样副作用，都由拆而来：提到实例常量的那一条的各部分挂在很宽的键上
    （`ufield ?S ⟹ monoid (ring.monoid ?S)`，`port/b2inst/REPORT.md` 5.4）；拆出的条目可以不提 `?S`（`kd ?S ⟹ rg (kk (hh ta))`，`port/b2mark/REPORT.md` 第 2 条发现）。
- **来源**：`Given`（拆开时给出的那一种），`[concept_intro del]` 删不掉它；对陈述它的定理写 `del` 时照今天报 `Not a declared concept_intro rule:`。
  理由：标记在声明时定下、以后不改；标记所靠的规则若能被删，闸会接着跳过再也没有规则够得着的条。
  视图的规则、跨 major parent 视图的 header 规则今天的来源是 `Rule`，可以删，同样的毛病今天就有：一并改成 `Given`，作者 2026-12-05 12:28:18 UTC 批了（第 14 节第 4 项）。
  每个带名字的视图（component）登记的 fact `concept (C.q ?S)`（`add_view_entries`，出自类型层的 `concept_eq`）也一并是 `Given`，
  作者 2026-12-08 14:19:23 UTC 接受了（第 14 节第 4 项）。
- **安全标记**：照声明时的判断【作者 2026-11-20 批；搜索计划 5.4】：`u S` 沿视图预设的 fact 沿 parent 边给出 `C S` 时系统标安全，否则不安全；
  算法与 `safety_on_views` 的第一种判断相同（`Concept_Package.presupposed`、`gives_along_parent_edges`）。
  所以 `twin.a`、`dec.di` 上的是系统标安全的，`graded.comp`、`f (…)` 上的是不安全的。
  - 代价：视图上的条，这一步不留条件、前提的距离保持，leap 用不上。leaf 与函数上的条，只在前提要作为目标提出、下面又有留条件的一步时多 1（fact 带前提时）。
- **位置**：与这个 concept 的视图的规则相同，是 concept 声明的位置（`Name_Space.the_entry_pos (Sign.const_space thy) name`）【concept B1 的评判 1.4；
  "The following rules may loop" 那几行要靠它印 `⌂`，作者 2026-12-05 04:37:41 UTC 在会话 concept A1 里批了那几行，位置由 concept A1 定】。
- **补全**：与别的 theory 条目一样补全，补不补、在哪些等式处补、补出来的拆不拆，以 `CONCEPT_COMPLETION_PLAN.md` 为准（作者 2026-12-12 07:00:09 签了它的代价）：
  `rewrites` 等式之外，节点的等式与映射的叶子的等式也喂进补全，实例的来源等式过了那份计划第 5 节的门槛再喂；补出来的只存它自己的条目、不拆开。
  补全不取代实例上被挪动的条在激活时的存下（补全只加、不重做激活）：补全带着前提 `C c`，激活存下的被挪动的条不带。

## 4. 标记与闸：一个定义

- **定义**：激活列表里只带前提 `C ?S` 的一条带标记，当且仅当两个条件都成立：
  - 有一条声明时登记的规则字面上以它为结论：视图的规则、跨 major parent 视图的 header 规则，或任一个 concept 的 item rule；
  - 这条规则的前提 `E w` 由 `C ?S`、或由列表里另一条只带前提 `C ?S` 的，经 `concept_entailment` 给出。
  它是 reasoner 计划第 7 节已定的打标记规则（连同那处收紧），只多了"item rule 也算"【第 14 节第 5 项：作者没有意见，他要的验证通过了】。
- **读别的 concept 的 item rule**：`concluded` 对 `C` 与列表里每一条只带前提 `C ?S` 的条的 concept `X`，读 `X` 及其各祖先的 item rule（从它们的激活列表里取）。
  所以 `twinr` 的条由 `twin` 的 item rule 打标记（前提由 `twinr ?S` 给出），`quad` 的 `field (dec.d0 (quad.p ?S))` 由 `dec` 的打标记
  （前提由列表里 `dec (quad.p ?S)` 那一条给出）。
- **记录**：标记记 `{over, premise, by_item_rule}`，列表里的每一条多一个 `own: bool`（它自己的 item rule 登记了），
  与一个 `parts`（这一条的规则拆出的几部分，`rule_parts` 的结果，声明时算一次；读时的展开与跳过的那条路都读它，第 6 节"随后向定的三件事"第 3 件）。
  - `over` 是这条规则在它前提的结构项上搭出的结构项，存成抽象：视图的标记是 `λx. V x`，`graded` 的是 `λx. graded.comp x ?i`。
    用 `Concept_Type.app` 套上（它照要套的 term 的类型匹配抽象的定义域类型）。
    `app` 的约定要守两条【concept A1 的评判第 7 节；方案评审 R2: I-5】：
    `over` 存的时候类型变量是 `TFree`，项变量（如 `?i`）仍是 schematic：在 header 的上下文里搭，或在导出的规则 `zero_var_indexes` 之后用 `Logic.unvarify_types_global`
    （不用 `Logic.unvarify_global`：它把 `?i` 也变成固定变量，之后 `app over u` 永远不等于化成 selector-normalized form 之后的结构项）；
    套之前把 `over` 里的项变量与要套的项里的分开（`Logic.incr_indexes`，按那个项的 `maxidx + 1`），否则两个不同的 `?i` 会并成一个，只比较到变量名为止时也一样。
    给出前提的那一条带着别的前提时，要按它的整个命题抬，不只按那个项：`CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md` 4.2。
    `Concept_Type.app` 今天不在类型层的签名里，要导出：这是 concept A1 的文件的一处改动。
  - 几条规则都合格时取 `over` 里常量层数最少的那条（"视图最少"的推广）。
- **闸照已定的，实质不变**（reasoner 计划第 7 节"闸"与"六项的状态"第 2、第 6 项；已提交，`contrib/concept` `9a279bc` 与 `b4373ba`）：
  - 快的那一步：结构项的骨架是变量、由它做出的东西不随上下文变、别的条目不在里面时，跳过列表里每一条带标记、没有实例常量、不是 `concept` 的。
    它的论证对 item rule 打的标记同样成立（列表是在变量上算的；一条自己的 item rule 就是这一条）【论证的】。所以 `twin h`、`dec D`、`graded Gr` 上每一条都跳过，leaf 上的也跳过。
  - 预测：在给出前提的那一条已记下的 form `u` 上，`app over u` 里 `u` 之外每个有常量头的子项（含旁边的参数，洞出现几次各看）都问 `may_rewrite_at_head`，
    都答否才跳过；只沿一串视图走不够（提交了的 `quiet` 就是一串，要改）。leaf 答"可能"，所以骨架不是变量时 leaf 上的条化成 form。
  - 已批的第一条条件（激活列表里的一条与 `t` 里都没有实例常量）说了两件事，作者都定了，已提交（`b4373ba`；reasoner 计划第 7 节第 6 项）：
    "激活列表里的一条本身写着实例常量就不跳过"只对快的那一步留着、对闸放开（2026-12-05 15:04:47 UTC）；说 `t` 的那一件去掉（16:18:37 UTC）。
    所以快的那一步不跳过的带标记的条，不论它或 `t` 里有没有实例常量，都由闸照预测判。
    两处都会在造出来的例子里丢一条 fact，他逐条接受了，闸不收窄（2026-12-06 02:44:21、06:01:57、06:05:08、06:09:20 UTC）。
    闸放开之后，标记来自 item rule 时 `over` 里可以有实例常量。预测在那里怎样问，原型的评审答了
    【`ai-artifacts/concept_B_code_review_2026-12-05o/ruling_A_gate_inst.md` C4；论证的】：
    `u` 之外，下面说的"走遍 `over`"就够，`may_rewrite_at_head` 在带来源的实例上面的视图处答"可能"，对任何条目不论它带什么前提也答"可能"；
    `may_depend_on_context` 只用来问 `u`；`u` 里面的实例常量碰到的是闸的注释里说的那个空子（reasoner 计划第 7 节第 6 项）。
  - 化成 form 的条，只在它的结构项与 `app over u` 不同时存下（变量名不计）；提交了的 `below`、`reached` 是剥视图比的，要改成与 `app over u` 比，
    给出前提的那一条没有记录时与列表里这一条自己比。
- **两条要守的条件**【只读的验证，`ai-artifacts/concept_item_rules_plan_review_2026-12-05/item5_marks_by_item_rules_read_check.md`；论证的】：
  上面预测要走遍整个 `over`；每条 item rule 登记进表的条目要字面上以 `D (app over ?S)` 为结论（变量名不计），登记时用断言核。
  `mark_of` 比较也照"变量名不计"；别的 concept 的 item rule 从激活列表里读，不从表里读（表里还有结论是 `concept` 的 base 事实条目）。
  标记来自 item rule 时 base 事实 `concept u` 由登记 item rule 时放进的 base 事实条目给出，reasoner 计划第 6 节约 166-168 行那句论证要补这一句。
- **次序**：闸的修法先落地（已提交，`9a279bc`），本设计在它上面做。修之前的闸会在 `cfn (zfn.q z)` 上跳过 `cfn` 的 item rule 打标记的条，丢 `cring int.ring`【论证的】。

## 5. discharge at the match（搜索一侧，归 concept A1，它评判过：接受）

- **在哪里**：`concept_search.ML` 的 `rule_steps` 开头，对每条匹配上的规则，在 `runs` 算变量集合之前，把匹配结果换成去掉被闭合的前提的样子。
  之后读前提列表的各处（`step`，以及 `runs` 里今天读 `#premises matched` 的那一处）都读这份去掉之后的列表，`closed`、`stopped`、`at_value` 用的序号才对得上【concept A1】。
  `match_rule`、`has_applicable_rule`、`concept_instance`、内核、`goal_thm` 不动。
  （concept 前提都写在视图上的引理照普通规则用，搜索与 `has_applicable_rule` 不在那种引理上另判"各部分在手上"：`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.2、3.3。）
- **哪些前提**：concept 前提里恰是 `Trueprop (E w)` 的：自己不带 `⋀`、`⟹`，没有 schematic 变量。
- **什么时候闭合**：一条 fact in hand 沿 parent 边给出这个前提 `C' t'` 时：
  - 读 `t'` 与 `t'` 头上各层视图之下的项 `w`（与 `given_along_parent_edges` 读的相同）；
  - 每个 `w`，取键 `key_of w` 上不带前提的条目，照 `entries_for` 的合并与 mask 读，但不经 `entries_for` 本身（它把这个键上的每条条目都 transfer、排序），
    而是从它里面分出一个只读"一个键上不带前提的条目"的读法，不排序（这个读法归 concept B1，搜索调它）；闭合在几乎每一步上都试、多半找不到，所以从一开始就用这个读法；
  - `match_rule` 把这条条目对上它自己的 concept 在 `w` 上，得到 `X w`；调它的上下文关掉 `Concept_Type.trace`（每次搜索做一个这样的上下文），
    否则每次对不上都印一行关于一个搜索从没提出的目标的"does not apply to …"【方案评审 R1: I-2】；
  - `X w` 要沿 parent 边给出 `C' t'`，走的是 `keeps` 读的那条受限的路（`given_along_parent_edges`，只走路上的项），不是不受限的 `along_parent_edges`：
    让 `Concept_Package.given_along_parent_edges`（`concept_package.ML`，`walk` 在那里；`concept_reasoner.ML` 里另有一个同名函数，不是它）
    有一个同胞函数，交回 concept 连同走过的步，今天的函数是它的一个 map，不另写一条走法【方案评审 R2: I-4】。
    字面相同的前提不另走一条路：`X = C'`、`w` 就是 `t'` 时这次走只有一层，走到的第一个就是前提本身，零步【concept A1】。
- **怎样闭合**：前提的定理是 `by_steps` 作用在那条条目的定理上；规则换成去掉这条前提的样子，经 `discharge_prems`（`implies_elim`，其余前提照原次序，带 schematic 变量也行）。
- **与今天的搜索等价**【论证的】：被闭合的前提是一个由不留条件、生效距离 0 的一步就能关上的目标；这样的解在每个距离上都用，旁边不记别的。
  所以各解的生效距离与条件不变。被闭合的前提不再作为目标提出，闭合它的那几步也就不再算进分支用过的规则数（队列的第三个键）；
  所以推导、以及生效距离与带条件规则的个数都相同的几个解里哪个先到，可以变，在任何生效距离上都可以。用户要证的几个条件的先后随之变；
  `concept_fact_max_solution_number` 截断收集时，收进的是哪几个也随之变（第 11 节第 3 项）。这在搜索计划 4.3「次序要稳定」之内：
  并列时可以任意取一个，但选取必须稳定【concept A1 的代码评审 `ai-artifacts/concept_discharge_code_review_2026-12-05/ruling.md` B1】。
- **管得到的**：字面的 fact；refinement（`twinr T` 给出 `twin T`）；嵌套的部分（`quad Q` 沿视图 `p` 给出 `dec (quad.p Q)`）；打开之后的带量词的 fact（`twin (F ?i)`）；
  theory 里不带前提的 fact。**管不到的**：带前提的 fact；只经一条假设（`Plain` 的分量）或只经一条 item rule 才得到的前提；
  目标外面包着的 `⋀`、`⟹` 在那个目标处临时假设下来的前提（它们不在搜索的上下文的表里，所以照今天作为目标提出）【concept A1】。
  只经另一条 item rule 才得到的前提（如 `foo (comm_group.x (twin.a T))` 的前提 `comm_group (twin.a T)`）照今天作为目标提出，每条带着它的步各提一次；
  沿 item rule 递归地闭合是一个待定的选项（第 15 节）。
- 不取 `Taken` 目标记录：它仍是内核的一个子目标，要多一次出队与展开，旁边的分支可能先跑、先把真正的目标提出来。
- **一个目标的各步里，当场关上目标的步排在前面**（不提出目标、条件都闭合的步；比"不留子目标"窄，宽的那种划分会改带条件的并列解的次序）
  【concept A1 的实现规矩，它在第 13 节第 2 步里做：`steps` 末尾、`through_form` 之前一次稳定的划分；代码评审之后照代码写】：
  这样省下的目标不靠 `entries_for` 按 `Thm.thm_ord` 排出的次序；只改一个目标的几个无条件解里哪个先找到，推导与 trace 可以不同，条件、生效距离、用户要证的不变。
  "只搜一次"做进去时（`5d6c744`），这一条由 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.4 的四段次序取代（那里"一个目标的各步的次序"一条写了理由）；
  那份计划的 3.2 做进去时再改成：有一步当场证完目标时只留这一步（它的 3.2 第 2 步，concept A1 2026-12-10 采纳）。
- **它改的计数**：`concept_fact_goal_limit` 的定义不变，仍数一次调用提出的目标；被闭合的前提不再提出，所以同样的证明数到的少，"gave up after searching N goals"来得晚，
  测试里钉的计数要改，今天的搜索也一样【第 14 节第 1 项，作者 2026-12-05 11:30:19 UTC 批了】。
- **距离上限**（`concept_search.ML` 765，`cc6eb7e`）：内核不在 `steps + dist` 到了上限处推带目标前提的步，不带目标前提的步照推；闭合之后的步正是这种，与今天存下的条目给的步相同。
  所以搜索不会更深；在上限边上能找到今天被截掉的解，只多不少；默认上限 100 时罕见【concept A1 读代码】。它归在第 14 节第 1 项里，不另问。

## 6. 实例化目标的 schematic variables

- **问题**：今天存下的条（如 `comm_group (twin.a T)`）是上下文的 concept fact，所以目标 `comm_group ?G` 得到 `?G := twin.a T`；这些条不再存下，这个实例化就没了。
- **取后向：目标来时展开**【作者 2026-12-08 09:05:42 UTC：「好的赞取后向」。他的理由（08:54:03 UTC）：
  「前向的话，在即便不需要这些规则的地方，每次激活一个 concept fact 还是要对其前向展开，我是担心这种前向展开会造成不必要的浪费」】。
  两种做法都做出来、量过（第 13 节第 3、4 步；小组 `ai-artifacts/concept_item_rules_instantiation_team_2026-12-05/` 的 `verdict.md`；
  给作者的表 `ai-artifacts/concept_B_item_rules_step4_2026-12-08/owner_tables.md`）。
  随后向而来的三件事他在同一条消息里交 concept B2 自定（「交给你自决了」）；定下的在本节"随后向定的三件事"。
  - **不取的：前向，放进上下文的 concept fact**：激活跳过有 item rule 的一条时，把它的命题放进上下文的 concept fact，定理等第一次用到时才造。
    不取的理由是作者上面那一句：每次激活、每一条这样的条一次代入、一次插入，用不到这些值的证明也照付。
    量到的：交一条 fact 比什么都不补多花 1.2 微秒（`twin`，2 条）到 261.5 微秒（`oct`，80 条）；
    二十个测试会话里跳过 46,090 条、放进去 46,040 条，被目标读到的 0 条。
    它的好处：候选与次序与今天完全相同，读很多条的目标上不比今天慢。拷贝留在 `port/concept.items_I4`，不提交。
  - **做法**（小组修过的样子）：激活跳过列表里的条时什么都不做。读第三个来源（上下文的 concept fact）时，
    `context_facts` 收一条 fact `D t`，条件是目标的 concept `C` 在 `concepts_given D` 里，
    或在 `D` 的列表里标记来自 item rule 的那些条（`by_item_rule`，本 concept 的与别的 concept 的，如 `twinr` 的条由 `twin` 的 item rule 打标记）
    能到的 concept 的集合里（这个集合与每个 (`D`, `C`) 的条的清单在声明 `D` 时算好、随激活列表存着；entailment 只在声明时写，所以不会过时）。
    对收进来的每条 fact（新的在前、mask 成立），在"激活可能跳过过列表里的条"的地方
    （这个判断定义一次，激活与展开共用：`may_pass_over`，就是"这一条有标记"。`b4373ba` 起，声明之外每条有标记的条都可能被跳过：
    快的那一步不收带实例常量的条，但之后由闸定，闸可以跳过它【concept B1 2026-12-07 照提交了的闸写的，在第 3 步的评审里看】。
    展开只取 item rule 打标记的条（别的 concept 的 item rule 打的也算）；视图规则打标记的条今天也被跳过、今天也不是候选，不展开。
    小组写的"`t` 的骨架是变量，或 `t` 里没有实例常量"是旧的闸上的；照新的定义多出来要展开的是 `t` 里有实例常量、骨架不是变量的 fact，
    旧的闸在那里每条都化成 form，用不着展开），把这些条里 concept 能到 `C` 的在 fact 的 form 的结构项上实例化，
    照列表的反序放在这条 fact 之前；已经有可用的行的命题不重复给；每一条的定理在 `could_unify` 之后才造。
    fact 自己的那次沿 parent 边的走只在 `C` 在 `concepts_given D` 里时走。
    化成 form、规则够得着而不存的有 item rule 的条，激活照今天用 `add_context_fact` 带着 form 放进去（只在化成 form 的那条路上）。
    与今天的差别（小组列的，都很少见）：同一次遍历的一轮里几条 fact 的次序；
    挪动过的条在少数形状下多给一个没挪动的写法；theory 里已有的 fact 在证明里陈述了，也给出列表里的条（今天不给；`Items_T2.thy` 的 17c 钉住）；
    补强给的 base 事实（见下）。
    "一轮里几条 fact 的次序"跑出来的一例【concept B1 第 3 步的测试 `Items_E2.thy` 第 (2) 例，钉住了】：同一条 fact 的两条里，
    一条化成 form 而到得了（激活时放进去，在这条 fact 之后到达），另一条由展开给（在这条 fact 的位置上），展开先给前一条，今天先给后一条。
    `twin (hw3 c)` 上展开给 `twin.a`、`twin.b`，`9ca7614` 给 `twin.b`、`twin.a`。
    小组列的另一处，"`twin T` 之后又陈述 `comm_group (twin.a T)` 时新的在前"，现在不是差别：陈述的那一行在陈述的部分、排在拆解出的之前，
    同一个键的拆解出的行跳过（下面"次序上多了一条作者的规矩"，`1a28c07`）。两种陈述的次序下，展开与 `9ca7614` 给的都是
    `comm_group (twin.a T)` 在前、`comm_group (twin.b T)` 在后【`Items_T2.thy` 的 M6 第 2 例；concept B2 2026-12-07 读过三份的输出】。
    "theory 里已有的 fact 也算来源"是向已批的规矩靠拢（实例化 schematic variables 的设计 3.4、3.5）。
    这几处差别列在第 11 节第 12 项。
  - 不取的：每次激活记一条记录、用时展开：它会丢候选【方案评审】。
- **上下文的 concept fact 的结构改了**（修"同一个 form 只留先进来的写法"；已提交，`contrib/concept` `65fe4ed`）：一行只给一个定理，
  键是（form 的命题，这一行给的定理的命题）。上面写的两处对着它重读过了【评审 `ai-artifacts/concept_B_code_review_2026-12-06q/ruling.md` 第 6 节要的；
  concept B1 2026-12-07 做第 3 步时读的，在第 3 步的评审里看】：
  - `merge_context_rows` 的比较：行仍是定理，照旧用 `Thm.eq_thm`。
  - "已经有可用的行的命题不重复给"：只查键（`P`，`P`）。化成 form 而不存的条由激活只带着 form `F` 归档（键（`F`，`F`）），查得到；
    归档时不带它没挪动过的写法 `W`（调 `add_context_fact` 时定理一项传 `NONE`，与今天存下的条一样）。带着 `W` 归档的话，`W` 与 `F` 不同时
    （它的前提的条挪动过）多出一行（`F`，`W`），`W` 给两次
    【第 3 步的代码评审 `ai-artifacts/concept_B_item4_code_review_2026-12-07/ruling_forward_and_side_by_side.md` 的 I1；concept B1 改，补"前提的条挪动过"的测试】。
    查不到的是键（`F`，`P`）的行：一条照写出来的样子 `P` 陈述、form 是 `F` 的 fact。那时同一个候选可能给两次；是重复，不丢东西。
    不为它加按第二项查的索引【concept B2 2026-12-07 定：少见的情形不加机制；这个重复列进报告、用一条测试钉住】。
- **次序上多了一条作者的规矩：拆解出的一律排在用户直接陈述的之后**【作者 2026-12-06 在会话 concept B1 里，11:06:44 UTC：
  「对于 concept extraction 拆解出来的，原始的更优先，而拆解出的次优先……可以说，统一地，拆解出的一定比用户直接提及的次优先」；
  12:11:37 UTC 定了做（先由一个 Opus agent 核过）、对子目标的前提拆出来的也一律；本会话在它的转录里核过】。
  激活列表里的条是拆解出的，所以展开给出的条都排在所有陈述的 fact 之后；上面"照列表的反序放在这条 fact 之前"与"新的在前"两句在拆解出的那一部分之内读。
  提交了的代码读的次序【concept B1 2026-12-07 读 `9ca7614` 的 `context_facts` 与 `add_context_fact`】：
  - 先读陈述的行，按到达的先后，新的在前；再读拆解出的行，同样新的在前。一个键的陈述的行可用时，它拆解出的行跳过。
  - 激活存下的条在它的 fact 之后到达、照列表的次序，所以给出时是列表的反序，排在这条 fact 自己拆解出的行之前；
    fact 是陈述的时，它自己的行在陈述的那一部分，这些条在拆解出的那一部分里排在这条 fact 到达的位置。
  - 展开把一条 fact 的条照列表的反序放在这条 fact 最新的一行（陈述的或拆解出的）的位置上，就是今天存下的条到达的位置。
  已提交（concept B1，`contrib/concept` `1a28c07`，接在那项修复之后：一个键下放陈述的与拆解出的两行，
  `concept_fact.ML` 里上下文的 concept fact 分成两个来源、陈述的在前）；第 13 节第 3 步照它做。
- **base 事实不给**：补强给出的 base 事实（`has_base_fact`；罕见：major 视图之下头上是常量而不是视图的结构项），展开不给（前向的做法也不给）。
  **不补，"与今天相同"不含它们**【concept B2 2026-12-07 定：少见的情形不加机制；2026-12-08 随第 4 步的数报了作者】。
  丢的只是它作为 `concept ?x` 这种带变量的目标的一个候选值；`concept u` 本身仍由搜索证出（登记 item rule 时放进了它的 base 事实条目，第 3 节）。
  数过的【concept B1 2026-12-07，拷贝 `port/concept.items_E5_bf`，日志 `port/items_bf/base_facts.log`；concept B2 没有自己核】：
  二十个测试会话里碰到 33 次，都在 `Concept_Lists` 里，那一条总是 `monoid (group.monoid u)`；例子的库（`port/owpf/bench2/lib`）里一次没有。
- 放进上下文的 concept fact 不算"存下"，不进第 7 节的计数。
- **只有不带别的前提的条参与实例化**【作者 2026-12-06 03:09:48 UTC 接受；`CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md` 5.4 与第 7 节第 4 项】。
  今天带前提的定理本来就不进上下文的 concept fact（`add_context_fact`），所以候选与今天相同。
  它收窄声明时算好、随列表存着的那个 concept 的集合。
- **随后向定的三件事**【作者 2026-12-08 09:05:42 UTC 交 concept B2 自定；concept B2 同日定】：
  1. **接着做的后续工作带出的条目归档**：一项被拦下的"激活结果的后续工作"接着做时，激活补强添给那个结果的条目（别的 concept 里的）；
     激活之前把这条条目作为拆解出的上下文的 concept fact 归档，一处调用
     【第 3 步的代码评审 `ai-artifacts/concept_B_item4_code_review_2026-12-07/ruling_common_and_backward.md` 的 E3 给的修法】。
     这样"激活所作用的每条条目都是上下文的 concept fact"由做法本身保证，展开才够得着它的列表里被跳过的条。
     不归档就丢值，实测过【concept B1 第 4 步，`port/step4/e3/tests/E3_Observe.thy`】：
     同一段证明，`9ca7614` 给出值 `comm_group (gfun2 (ki.kk cG))`，不归档的展开什么都不给；直接陈述那条登记的 fact 也丢
     （补充的 concept 的实例 fact 声明在那条 fact 的 concept 之后时，那条 fact 的列表里没有这些条）。
     二十个测试会话里这条路走到 4 次（`Table_4` 1 次、`Table_5` 3 次，那里有 6 条的值，没有目标要它们）；例子的库里 0 次。
     副作用：这条条目自己在这条路上成了候选，`9ca7614` 里不是；列在第 11 节第 12 项。
     做法【concept B1 2026-12-08，拷贝 `port/concept.items_E7`，报告 `ai-artifacts/concept_B_item_rules_backward_2026-12-08/test_report_E7.md`】：
     归档放在 `further_work` 里每次补充激活之前（声明之外），不只在接着做的那条路上；平常的路上那条条目已经是一行，这次调用不多归档
     （二十个测试会话的输出与不归档的拷贝相同）。变异"不归档"在值、候选、副作用的 12 条检查上失败。
  2. **与今天不同的候选照收，不为它们加机制**：上面"与今天的差别"几处与第 1 件的副作用都少见，每处一条测试钉住（第 13 节测试 6）。
     M6 的十一例里量到的【concept B1 第 4 步，REPORT.md 第 9 节】：多给一个没挪动的写法 4 例，
     其中 1 例排到了第一个（`twin T` 之后陈述 `hold2 (hinst2 T)`：`twin.b (hold2.h (hinst2 T))` 在 `twin.b T` 之前）；
     theory 里已有的 fact 多给出值 2 例；`9ca7614` 里证得出的 lemma 没有一条证不出。
  3. **读的代价查清了，改了一处**【concept B1 2026-12-08，本机 CSLCW2U，报告 `ai-artifacts/concept_B_item_rules_backward_2026-12-08/read_cost_diagnosis.md`】：
     没改之前，目标要读很多条时展开比 `9ca7614` 慢 4% 到 21%（每次读都重新展开；`oct` 上每次调用约多 0.09 毫秒）。
     - 时间在哪里：展开（读拆解出的那一部分）的时间里，87% 到 94% 在每一条的重算上（`rule_on` 与 `canonical`），对 `by_concept` 的遍历与排序只占 4% 到 10%；
       比前向多出来的几乎全在这重算里，另有每次调用约 3 微秒造第一个候选的定理。
     - 改法（concept B2 定：随第 3、4 步提交；拷贝 `port/concept.items_E7_f1`）：每一条在声明时存下 `parts`（第 4 节"记录"），读时不再从规则重算。
       值与次序逐字节不变；展开便宜 42% 到 46%；对前向的做法没有一块再越过小组定的门槛
       （`oct` 一块 151.5 对 138.9 毫秒，比值 1.080（0.999–1.276）；交 50 条 `dec` 740.5 对 687.7 毫秒，1.076）。声明的时间不变。
     - 每次读里最大的一项不在展开里：调用方沿 parent 边的走与排序（`concept_fact.ML` 的 `given_on`），每个候选约 5.7 到 6 微秒，
       后向（改前、改后）与前向三者相同；`9ca7614` 的这一项没有单独量。
     - 改后对 `9ca7614`【concept B1 2026-12-08，同一个 heap，表 `port/b1diag/out/tables_r1.md`】：读的各块比值的中位数 1.06 到 1.12，
       最小值都低于 1.00，没有一块越过门槛（`oct` 一块 152.7 对 137.1 毫秒；交 50 条 `dec` 740.3 对 686.6 毫秒）；
       单次操作里只有"10 条 `dec` 上读 `field`"一项越过（1.126（1.047–1.174））。交 fact 快 5.8 到 9 倍（`dec` 47.0 对 274.4 微秒，`oct` 311.5 对 2840.9 微秒）。
     - 重复在哪里（作者 2026-12-08 问的"三层"在这里的对应）：一次搜索之内没有读；一次调用之内没有重复；
       同一个上下文上的各次调用之间，400 次读里 398 次重复。前提 chained 进来时每次调用的数据是新的，按身份比的键不会命中。
       所以要再省，只能跨调用：把展开做成行里晚算的一部分（每行交 fact 时多一个没算的 thunk，40 到 100 纳秒），
       这改上下文的 concept fact 的结构，没有做。
       作者 2026-12-08 12:44:16 UTC（对"现在不加，先看沿 parent 边的走能省多少"）：
       「其实我直觉这是不错的点子，但你可以先继续。但要记得最后测一下加上会能改进整体性能吗」。
       次序：先做"沿 parent 边的走"的筛（第 3、4 步提交之后单独一步、单独量）；最后在一份拷贝里把这一项做出来，
       量整体（交 fact 而不读的证明与读的证明都量，对改之后的后向与对 `9ca7614`），数报作者，由他定加不加。
     - **"沿 parent 边的走"的筛做了**【concept B1 2026-12-09/10，拷贝 `port/concept.fcache2_753664f`；评审 `ai-artifacts/concept_B_given_on_filter_review_2026-12-09/`】：
       - 走只进给得出目标 concept 的 concept（只看名字），`given_on` 与 reasoner 的"这条 fact 在 `u` 上给不给 `D`"都用它；先只留目标上的条，再排序、去重。
       - 每个 concept 给得出的 concept 的集合在声明时经 `ancestor_names` 与 `under_views` 求出、存下，查是一次表查找；边只在声明时写，之后不变。
       - 值、次序、步数与 `753664f` 逐字节相同：包测试与 run_all8 的输出相同；新旧都算的检查拷贝约 290 万次 `given_on`、1184 万次集合的查都相同。
         新测试 `tests/Item_Rules/Walk_Filter_Test.thy`（2423 条；往一个存下的集合里多加一个 concept 的变异让它失败）。
         提交落在 A 区的 `7c30518` 之上：同一份改动原样套上去又核了一遍，结果同样相同（拷贝 `port/concept.fcache3_7c30518`）。
       - 量的【本机 CSLCW2U，造的 b1diag 几块，同一个 heap，8 轮中位数，对 `753664f`；量的是评审前的 `concept.fcache_753664f`；照改之后再量，与它没有量得出的差别，`port/filter/tables_c7.md`】：交 50 条 `dec` 再读 731.3 → 219.7 毫秒（0.302）；`oct` 153.2 → 70.0（0.445）；
         `dec D` 49.0 → 38.5（0.765）；单次读 `ring` 166.1 → 27.4 微秒（0.166）；`given_on` 每个候选 5.7 → 0.9 微秒。交 fact、声明一个库的时间不变。
       - 评审裁定结果相同、形状照改了六处（裁决 `ruling.md` 第 2 节），复查过（concept B2）。
       - **已提交并推送**：`contrib/concept` `4286013`（在 `5d6c744` 上，在它上面又核了一遍）【作者 2026-12-10 02:19:17 UTC 在会话 concept B1 里「批准」，提交与新测试文件；
         concept B2 核过那个会话的转录】。

## 7. 计数

- 照作者今天定的【2026-12-05 04:26:44 UTC：「赞同计数改成"1 加真正化成形式或存下的项数"，两个默认值不动」；结束计划第 2 节；
  默认值 13:49:33 UTC 改成 100 与 50，结束计划第 4 节】：
  一条 concept fact 数 1，加这次激活真正化成 selector-normalized form 或存下的条数；跳过的条不数。
- 有了 item rule，变量上的 `dec D` 数 1（今天数 41）；测量用的很宽的 concept `quadrel`、`octrel` 数得少得多，今天被上限拦下的几例在新数法下可能不再被拦下【论证的】。
- 新数法是 concept B1 的一次单独的改动，排在闸之后；本设计的测量在它之后做，用的是新数法。

## 8. 向前用的规则

- 提交了的代码里什么都不变：extraction rule 不能以 concept fact 为前提，只在关系节点上用。
- 向前用的引理（没有提交，入口计划 3.5）：向前用的规则对得上的条激活不跳过（下面，作者 2026-12-06 08:02:45 UTC 确认）；其余被跳过的条不做向前的工作。
  登记 item rule 时不拆它的结论（第 3 节），所以这些引理在被跳过的条上的 concept fact 产物没有地方做出来；此前的设计靠登记时拆开做一次、带变量。
  关系的产物不在手上，与带标记的条相同。作者给了定它的规矩（接成一条的向前用的规则经 Opus 小组证明安全就接受，否则闸不跳过这样的条，
  2026-12-06 06:13:28 UTC）；小组判不能证明安全，所以激活不跳过向前用的规则对得上的条，作者 08:02:45 UTC 确认了（入口计划 3.5"一次激活里"）。
  **item rule 的条也在内**：作者确认的那句照字面管到激活跳过一条的每个地方；裁判的写法点了 item rule 的名（裁决 2.5）；
  入口计划 3.5 记的也是"快的那一步、闸、item rule 都不跳过这样的条"。
  concept B1 在测量用的拷贝里打开 item rule 跑裁判的例子（它注明用的是哪个开关：关掉闸的那个开关不关 item rule 的跳过）；代价出来时报作者。
  **这些 concept fact 产物要有**【作者 2026-12-06 05:20:48 UTC 在会话 concept B1 里「好，赞同」：闸照旧跳过，声明时的补全是向前用的规则的硬要求，
  两样一起做出来；他的原则，04:52:37 UTC：「功能是要有的」；入口计划 3.5"一次激活里"】。item rule 是声明时登记的 concept intro rule，所以同一条要求管到它：
  向前用的引理对得上一条 item rule 的结论时，它的 concept fact 产物要在声明时做成规则存下
  （引理声明在 concept 之后时由补全做，在之前时在登记 item rule 时做）。怎样做照 `CONCEPT_COMPLETION_PLAN.md` 第 1 节第 1 条：向前作用的规则与已存的规则同在一个 theory 时补一次，补出来的不拆开。
  `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md`（设计稿，作者没有批）第 12 节说：对记录里的引理与用户登记的 entailment，
  这一要求由它的第 3、4 节在激活时做到，不在声明时做成规则；这一要求只剩向前用的规则。

## 9. 每条 fact 进来的路

假设（在上下文里，或登记后由 simp 拆）、simp 收的前提（带 mask）、`using`、`concept_fact` 目标的前提、声明的实例（结构项里有实例常量；`b4373ba` 起带标记的条在那里也由闸照预测判，答"可能"的化成 selector-normalized form、挪动了的存下）、
登记的规则与导入的副本（theory 层）、判断宿主前提（`Host_Premise`）、补充激活：都经 `traverse` → `activate` → 闸，所以一条存不存只在一处判。
selector Simpset 里收着的前提（`put_premise`）照今天只放不激活。

## 10. 合并、表的大小、删除、缓存

- **合并**：列表（`Activation`）与规则（`Static`）出自同一步声明；共同祖先的条目是同一份对象，合并时跳过。
- **表的大小**：每个自己的 item rule 一条条目；后代与嵌套的部分不加。测量用的库上 47 变 66（2 + 5 + 10 + 1 + 1）；`quad`、`oct` 加 0。
- **删除**：`[concept_intro del]` 删不掉 item rule（第 3 节）。
- **缓存**：simp 前提的缓存里的行变少；搜索的 `proved`、`served` 不变；闸的按 concept 的常量表里已有 leaf 的常量。
- 声明时的遍历不变：它把列表里的每一条都化成 selector-normalized form、放进去；`declaring` 时不跳过。
- item rule 不会在以后的声明里挡掉什么：规则里是 schematic 的 `?S`，遍历里的 fact 是固定的 `S`，命题不同。

## 11. 用户看得到的变化

文字：只有保留名字 `item_rules` 的三句（第 3 节"名字"一条）。前两句是已批的句子填进这个名字；第三句另把名词换成 "a theorem"，是新填的，
Fable agent 受作者 2026-12-09 02:54:45 UTC 的委托定（与 `CONCEPT_A_DECLARATION_PLAN.md` 那一处的说法相同）：
- header 假设：`The name "item_rules" is reserved and cannot be used as the name of an assumption`
- 类型是 concept 的 component：`You cannot name a component as "item_rules"⌂ as it is reserved for a fact of the concept "twin"`
- concept 里的 block lemma 或实例：`The name "item_rules" is reserved and cannot be used as the name of a theorem`

行为上的变化，每条单独可定（第 14 节列出要作者定的）：
1. 数到的目标变少（第 5 节），所以"放弃"来得晚；数到的激活计数变少（第 7 节）。
2. trace 与推导里出现 item rule；被闭合的前提不再是目标。
3. 并列的方案的先后可以变。
4. fact 带前提时，生效距离照两步各自的 leap 相加（第 14 节第 10 项，作者 2026-12-06 批了数法）：
   - 距离：leaf 与函数上的条，不安全的 fact 之下多 1（`H ⟹ graded T`：1 变 2），后代的 fact 再多它的 concept 距离；部分上本 concept 的 fact 不变，
     后代的 fact 多它的 concept 距离；有两种变小（目标的 concept 在这一条与视图之间 2 变 1；`[concept_intro!]` 的规则给出的部分 1 变 0）。
     `concept_fact (distance: 1)` 在上面的例子上现在失败，`(distance: 2)` 证出。
   - 并列的解：隔得近的单独胜出（另有 `Hq ⟹ comm_group (graded.comp T j)` 时，今天给 `Hq ∨ H`，之后只给 `Hq`；
     实例自己的条件 `Pn m` 对 `H` 也一样）。距离 0 上并列的解用"或"连起来（`Qz n ∨ Pm n`）：
     这是作者 2026-11-27 03:34 UTC 定的规矩（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 11 节），归 concept A1 核对。
   - 目标：每一步前提没有在匹配时闭合的 item rule 多 1 个；嵌套的形状每层 1 个（部分的 leaf：1 变 4）；
     留条件的目标在它被提出的每个距离上各解一次；"放弃"来得早，钉住的计数要改。
   - **默认上限下丢的目标**（作者接受了，第 15 节）：照这个数法到了默认上限 20 的目标，不写 `distance:` 证不出，写了仍证得出。
     跑出来的丢失里今天的距离最小是 10；形状是 leaf 上的条之下套 4 层以上带条件的构造，或一条规则有 3 至 7 个前提都是同一个结构的条、那个结构的 fact 带前提。
5. 写成没挪动样子的实例上的条（`comm_group (twin.a (pair G K))`），`twin (pair G K)` 不在手上时多 1 个目标（今天 2 个，之后 3 个）【concept B1 的评判第 3 节第 3 项】。
6. `concept_instance` 第一阶段：一条义务有规则用得上时原样留给第二阶段（`concept_instance.ML` 约 917-924）；item rule 让 `comm_group (twin.a w)` 这类义务有规则用得上，
   第二阶段证不出 `twin w` 时，用户拿到的是这条原样的目标，而不是 `comm_group` 的各条公理。这是作者 2026-11-20 03:53 UTC 定的做法用到更多规则上
   （`CONCEPT_C_INSTANCE_PLAN.md` 约 257 行）【方案评审 R1: I-3、R2: I-6；作者接受了：第 14 节第 7 项】。
7. `C t` 证得出、但从没交给包时，目标证得出了（今天证不出）。
8. `activation_list` 打印的标记换了样子。
9. 声明 concept 时多登记若干条条目。登记 item rule 时不拆它的结论（第 3 节），所以不多一次遍历，也不多印循环或撞上限的 warning。
10. 删掉一条登记过的规则，它的 fact 激活时被跳过的条也跟着证不出：`lemma t0 [concept_intro]: "twin T0"` 之后 `declare t0 [concept_intro del]`，
    今天 `comm_group (twin.a T0)` 仍证得出（登记时存下了），之后证不出（登记时被跳过、没有存下，item rule 的前提 `twin T0` 已删）。
    带标记的条今天已经这样（入口计划"给出的东西只指激活真正存下的条目"）【方案评审 R2: I-2；作者 2026-12-05 13:49:33 UTC 确认了：第 14 节第 6 项】。
11. 前提只经另一条 item rule 才得到的目标（第 5 节"管不到的"）：目标多 1 个，并且每条带着那个前提的步各提一次【方案评审 R2: I-3】。
12. 实例化目标的 schematic variables（取后向，第 6 节）：候选与今天有第 6 节"与今天的差别"列的几处（都很少见），
    加上"随后向定的三件事"第 1 件的副作用（接着做的后续工作带出的那条条目自己成了候选）。
    2026-12-08 连同第 4 步 M6 的数报了作者；收不收他交 concept B2 自定，concept B2 定照收（第 6 节）。

## 12. 代价（数）与要量的

- **每交一条 fact**：变量的骨架上，快的那一步把整张列表一次跳过（0.004 至 0.007 毫秒），不化成 selector-normalized form；
  头上是视图的结构项上每层一次 `may_rewrite_at_head`，leaf 上化成 form；实例上 `b4373ba` 起同样由闸照预测判，化成 form 的少存没挪动的条。
  第 6 节的做法（后向）在这上面另加：跳过的那条路上什么都不加；
  化成 form、规则够得着的有 item rule 的条，每条一次 `add_context_fact`（那一条本来就化成了 form）。
  代价挪到读第三个来源（上下文的 concept fact）时：每条收进来的 fact 一次查声明时存的集合、一次 `dest_head` 与实例常量的检查、一次类型匹配；
  每一条相关的一次代入、一次查找；之后是今天存下的条也会走的那几次沿 parent 边的走（小组 `verdict.md` 2.1）。
  六段证明：化成 form 的条 34 变 0、存下的 34 变 0；交 fact 这一步六块合计 1.7 变 0.6 毫秒（第 4 步量的，后向）。
- **每个目标**：每条匹配上的规则、每个能闭合的前提，最多（1 + `t'` 头上视图的层数）个结构项上读不带前提的条目，每条一次 `match_rule`；
  对上了再一次沿 parent 边的走（在 `t'` 自己上只有一层）【concept A1 的代码评审 B2】。
  每闭合一个前提省一次提出目标（约 60 微秒，从测量用的拷贝的数推的）。
- **六段证明的目标数**：至多 403（今天 403，测量用的拷贝 758），可能更少（视图规则的前提若在手上也被闭合）【论证的】。
  这句与下面"整段证明"那句只对这六段证明说；前提只经另一条 item rule 才得到的目标（第 11 节第 11 项）不在其内。
- **每次声明 concept**：每条自己的 item rule 一次补强、对记下的等式补全一遍；登记时不拆它的结论（第 3 节），没有 theory 层的遍历。
- **整段证明**：在这六段证明上预计今天的 1.00 倍或更快，fact 是每个目标的前提时 0.90 倍或更快【论证的，没有跑】。
  闭合的代价是未知数，第 13 节第 2 步量它。
- **第 13 节第 2 步量出的闭合的代价都报作者**，不设死门槛（作者 2026-12-05 11:12:05 UTC）。代价明显时，先把两种省时的办法也做出来量，一并报他【方案评审第 5 节】：
  - 每次搜索记住闭合过的结果：键是前提的命题；结果只取决于搜索的上下文，不改计数；探针里同一个前提一次搜索提了 1 到 3 次。
  - 只闭合字面相同的前提。
- **要量的**（在新数法与闸之上；concept B1）：六段证明与 `twin`、`quint`、`dec`、`graded` 的块，交 fact、整段、目标数；
  一个加强继承来的部分的 refinement（测量用的库里没有）；一段前提经另一条 item rule 才得到的证明；声明的时间；
  今天被上限拦下的 `quadrel`、`octrel` 等几例在新数法与 item rule 之下还拦不拦（测试钉住）；每个数相对今天的增减，都报作者。
- **第 4 步量到的**【concept B1 2026-12-08，本机 CSLCW2U，`ai-artifacts/concept_B_item_rules_step4_2026-12-08/`：给作者的表 `owner_tables.md`，全文 REPORT.md】：
  - 小组的六块里，`graded` 与 `ring-graded`（它们的 item rule 带 unsafe 标记）搜索的目标比今天多（20 变 44、17 变 56），只登记 item rule、什么都不补的对照也一样；
    "至多与今天一样"在这两块上不成立，在 `twin`、`quint`、`dec` 上成立。
  - 有 item rule 之后，没有一例被上限拦下；今天只有 `octrel` 在嵌套的写法下被拦。
  - 声明 concept 的时间在各份拷贝之间的差不超出构建之间约 ±10% 的波动。
  - 后向对今天（`9ca7614`）：交一条 fact 27.4 至 288.9 微秒对 74.0 至 2808.5 微秒（`twin` 至 `oct`）；不读的整段证明持平或更快；
    读很多条的目标上慢 4% 到 21%（比值的中位数 1.04 至 1.21；越过小组定的门槛的只有交 50 条 `dec` 的一块）。
    每读一次、每展开一条 0.93 至 1.64 微秒。二十个测试会话里没有一个目标读（实例化的测试之外）。

## 13. 施工的次序与测试

次序（每一步一次评审，作者批了再提交）：
0. 前提：闸与新数法（`9a279bc`）、规则位置那次改动（`6da5d8d`）都已提交（2026-12-05）。
1. concept B1：从 `entries_for` 里分出"一个键上不带前提的条目"的读法（不排序），导出 `discharge_prems`。
2. concept A1：discharge at the match 与"不留子目标的步在前"；类型层导出 `Concept_Type.app`；`concept_package.ML` 加 `given_along_parent_edges` 的同胞函数（第 5 节）。
   单独量：目标数之外量整组测试与 concept B1 的六段证明的时间，有闭合与没有闭合各一遍（闭合在每一步都试，它自己的代价要量出来）；它对今天的搜索也省目标。
   **第 1、第 2 步已提交**：`contrib/concept` `fdc864b`（2026-12-05；作者 16:28:36 UTC 在会话 concept A1 里「批准两次提交」，其中一次是它）。
   看过：第 2 步 `ai-artifacts/concept_discharge_code_review_2026-12-05/`；第 1 步 `ai-artifacts/concept_B_code_review_2026-12-05o/ruling_B_step1.md`
   （代码不用改；它要的三条测试 concept B1 加了，四个变异各在该失败的那一条上失败）。
3. concept B1：一个定义的标记、item rule，第 6 节的两种做法都做出来（小组 `verdict.md` 第 3 节的拷贝 I 与 E）。
   其中不改行为的重构（标记换成新的记录）先单独做，核对整组测试的输出与改之前逐字节相同
   （`activation_list` 打印的标记除外，第 11 节第 8 项），再加改行为的部分。
4. 量（第 12 节）；第 6 节照小组 `verdict.md` 第 3 节量 R、N、I、E 四份拷贝。量完了，作者定了取后向（第 6 节）。
   第 3 步与第 4 步一次提交，提交里只有后向的做法，连同第 6 节"随后向定的三件事"第 1 件的归档与第 3 件的那处改法（`parts`）。
   **已提交并推送**：`contrib/concept` `2131ab4`（在 `c519bdd` 上；`origin/main` 就是它）：
   `concept_reasoner.ML`、`concept_fact.ML`，最后一次代码评审第 3 节全部照改（`ai-artifacts/concept_B_item4_final_review_2026-12-08/verdict.md`），
   加 concept A1 同意的测试里一个记号的改动。在提交的字节上：五个包的测试 session 通过，`items_tests3` 逐字节相同，丢值那一例的测试通过【concept B1 2026-12-09 报】。
   测试不在这次代码的提交里，紧接着另作一次只有测试的提交，照 A 区（`contrib/concept` `8f74f86`）与 C 区的做法
   【作者 2026-12-08 14:32:11 UTC 在会话 concept B1 里「这个你可以自决」，concept B1 定；concept B2 核过它转录里的这一句，没有核问的原文；
   他 2026-12-07 07:47:07 的规矩是测试跟代码一起提交】：
   `contrib/concept/tests` 下一个 B 区的 session；M6（并行下值不变，测试 6）单独一个 session、改成不靠测量的开关；
   本节的测试与丢值那一例的断言测试连同它们的 fixture；测量用的东西去掉；每个新文件列出来请作者逐个批。
   **测试的提交已提交并推送**：`contrib/concept` `753664f`（在 `154ae65` 上）：`tests/Item_Rules/`（session `Concept_Item_Rules_Test`，14 个 theory）、
   `tests/Item_Values/Items_M6.thy`（session `Concept_Item_Values_Test`），`tests/ROOT` 加这两个 session【concept B1 2026-12-09 报，构建 2635、2634 都过】。

测试（每条写明它要抓到的变异；设计小组定稿第 5 节那份测试表已过时，以这里为准）：
1. 登记：每个 concept 登记了哪些 item rule；`entry_sources` 只有 `given`、没有 `Rule`；位置是 concept 声明处；安全标记是声明时的判断给的
   （`twin.a` 上系统标安全，`graded.comp` 上不安全）。变异：来源写成 `Rule`、位置取 `Position.none`。
   表里没有拆 item rule 的结论得来的条目（第 3 节；每条 item rule 只有它经 `own_entries` 补强后的条目与它的 base 事实条目；
   提实例常量的条，补强添的那条条目也在其中，如 `uf3 ?S ⟹ group (units (ring.monoid ?S))`）。变异：登记时也调 `activation_entries`。
2. 第 2 节逐类：部分、带下标的 leaf、函数、refinement 有；后代、嵌套、schematic 头、没有 `?S`、`concept`、带别的前提的没有；带实例常量的照第 14 节第 2 项定下的。
   变异：去掉各条件中任一条。
3. 别的 concept 的 item rule 打的标记：`twinr`、`quad` 的条带标记、自己不登记。变异：`concluded` 不读别的 concept 的 item rule。
4. 交 fact 时跳过、化成 selector-normalized form、存下各是哪些条：变量、视图在头上、实例（`twin (pair G K)`）、header `where`（`cfn (zfn.q z)`）、带下标的 leaf、`rewrites`；
   不在骨架是变量的地方的、带下标的 leaf 上的条（`over` 带 `?i` 的那一种）；两层带下标的 leaf（记下的 form `u` 自己带与 `over` 里同名的 schematic 变量）。
   变异：`over` 用 `Logic.unvarify_global`；套之前不重新编号。后一种分两处【concept B1 第 3 步的变异 e_m13、e_m13r、e_m13a，都抓到了】：
   去掉 `apply_over` 里的，在声明处就由测试 1 抓到（嵌套的那条不再由 `graded` 的 item rule 打标记，自己登记了一条）；
   只去掉激活处的（`reached`、`above`），由两层带下标的 leaf 那一例抓到。
5. 证得出的目标：与今天相同，第 11 节列的变化之外；第 11 节的每一条变化各有一条测试钉住它的新样子。
6. 实例化目标的 schematic variables（第 6 节定下的那种做法）：候选与次序与今天相同，第 6 节列的差别之外，每条差别各一条测试钉住它的新样子；
   小组 `verdict.md` 第 3 节 M6 的第 1 至 11 例；手上的 fact 正反两种交错次序各一遍；`comm_monoid ?M`；
   带 mask 的 simp 前提，合并过的 simp 前提缓存；没有实例常量的结构项上、给出前提的那一条被挪动的情形；实例上化成 form、规则够得着而不存的条。
   接着做的后续工作带出的条目上的值（第 6 节"随后向定的三件事"第 1 件；`E3_Observe.thy` 的那一例）。变异：不归档。
   并行下不变【作者 2026-12-08 问的；读代码是不变的，展开只读上下文的行与声明时存的列表】：M6 各例的值在单线程与多线程的构建下输出逐字节相同。
   跑过【concept B1 2026-12-08，`port/concept.items_E7`】：1 线程对 4 线程（开着并行证明）逐字节相同。
   留下的测试里 M6 单独一个 session `Concept_Item_Values_Test`（ROOT 里 `threads = 4`），不用测量的开关：各例顺序跑一遍、并发跑一遍，都与钉住的值比【concept B1 2026-12-09】。
7. discharge at the match：字面、refinement、嵌套、带量词的 fact、theory 里的 fact 闭合；带前提的 fact、目标外面临时假设下来的前提、只经 item rule 才得到的前提不闭合；
   trace 开着时不印搜索没提出的目标。变异：不查 mask。
   走不受限的路给出的 concept 与步数相同、只是慢，输出抓不到它：钉住一个走过的节点数，或在第 2 步的计时里用手上有 `quad`、`oct` fact 的证明看出来。
8. 计数照新数法：`dec D` 数 1；`quadrel`、`octrel` 拦不拦照量到的钉住。
9. 删除：`[concept_intro del]` 对陈述 item rule 的定理（如 `twin.ta`）报 `Not a declared concept_intro rule:`、什么都不删；
   `t0 [concept_intro]` 之后 `del t0`（第 11 节第 10 项）；照第 14 节第 4 项（作者批了），删视图规则的命题同样报这一句、`mon (grp.mon G)` 由 `grp G` 照样证得出。
   陈述一条带名字的视图登记的 fact `concept (C.q ?S)` 再 `del` 它：报同一句，它照样证得出（第 14 节第 4 项，作者 2026-12-08 接受）。
10. `concept_instance` 第一阶段：C 区实例的各套测试上，比较第二阶段留下的义务与今天的。
11. 前提经另一条 item rule 才得到的一段证明（第 12 节）。
12. 带断言的运行：十二组测试里每跳过一条就老实化一遍核对，覆盖 item rule 打的标记，用新数法再跑一遍。
13. 合并（第 10 节）：theory 的菱形里 `twin.a` 上只有一条条目，`sources_agree` 成立。
    没有看得出的变异：合并时跳过共同祖先的条目只省工作，不改结果【concept B1 2026-12-09，构建 2625、2626】。
    theory 那一部分的条目只有不带 mask 的规则（mask 只在 proof 的上下文里有），一条条目与自己 join，规则、安全标记、equations、来源都不变。
14. 补全（第 3 节）：item rule 在 `rewrites` 等式处补全，两种声明次序各一遍。变异：item rule 不进补全。
15. 别的类型上的激活（`nat twin`）用 `app`（第 4 节）。变异：用 `betapply`。
16. 预测走遍 `over`：列表里 `group (f c (twin.a 𝒮))` 那一条与洞出现两次的一条，在 concept 之后对 `c` 声明 `rewrites`，在骨架不是变量的结构项上激活。
    变异：只沿一串视图走。
    钉一个被挪动的条上的目标（如 `group (f3 n1 (twin.a X))`）：只核"`concept_fact` 证得出"抓不到这个变异，因为搜索也照写出来的样子试（带断言的运行）。
17. 闸走的路（不只骨架是变量的）：`twinr (pp.x P)`、`dec (quad.p Q)`、`quad (oct.u O)`、`where` 之下的部分、后代的实例、带前提的 fact、
    `⋀i. twin (F i)`、带 mask 的 simp 前提、theory 层带与不带前提的 `[concept_intro]`；列表里每一条跳过或化成 form 而不存的，按标记来自视图规则、
    自己的 item rule、别的 concept 的 item rule 分开，核两件：form 等于 `app over u`，`concept_fact` 证得出它。
18. 标记：自己的规则不以 `C` 的列表里别的条为结论；`twinr`、`quad`、`oct`、嵌套的 `graded`、`graded` 的 refinement 有标记、不登记规则；
    带 `where` 的后代照挪动的样子登记自己的；主链视图在普通字段上的条被跳过之后 `concept (Y.g t)` 仍证得出。

## 14. 要作者定的（偏离已批的规矩；每项可单独定）

1. **discharge at the match**【已批：作者 2026-12-05 11:30:19 UTC 在会话 concept A1 里「所以我要批的是这个大方向本身是吗？若是，我批准」，concept A1 答是】：
   搜索计划 4.1 要求每条 concept 前提都闭合，这一点不变；今天每条都作为目标提出、再由搜索闭合，这里一部分在匹配时就闭合、不作为目标提出。
   `concept_fact_goal_limit` 数的目标变少（今天的搜索也一样），
   测试里钉的计数要改；不留子目标的步不受距离上限管。不做它，本设计过不了时间这一条。
2. **激活列表里提到实例常量的条**（如测量时造的 `ufield` 的 `comm_group (units (ring.monoid ?S))`，`units` 是实例常量）：此前提议不登记、照今天每次存下。
   concept B2 2026-12-05 收回这个提议：作者 11:37:44 UTC 指出，"规则让搜索变慢"那条理由只看了规则在搜索里的代价，
   没看前向存下对用不到这些条的证明的代价（他 06:03 批评过同样的偏）。现在知道的：
   - 当时闸的第一条条件让这类条每次激活都化成 selector-normalized form，所以登记成规则省下的只是存下，以及存下时补强添的条目（实例给出的 `group (units …)`）
     与它触发的补充激活（`group` 的列表在 `units …` 上）；这些今天都是前向的工作【读代码，`strengthen`、`store`】。
     这条条件对闸放开之后（`b4373ba`），这类条有了自己的 item rule 就有标记，化成 form 也可以省下（下面"现在的状态"）。
   - 规则挂在构造常量上，关于 `units …` 的目标都会试它，前提多半不成立【论证的，没有量】。
   - 不存下之后，搜索能不能拿到今天由补强添的条目与补充激活给出的东西，当时没有核查（2026-12-07 核查过了，本项末条）。
   作者 11:41:02 UTC：「我的意思是第二件你要公允地测试」。所以这一项公允地量过之后由作者定：
   - 第 13 节第 3 步两种都做出来：照今天存下（连同补强添的条目与补充激活），与登记成 item rule。之前请一个 Opus 小组核查上面第三条，
     核出搜索拿不到的，先补上或列明，否则两种比的不是同一样东西。
   - 第 4 步三类证明各量交 fact、整段时间与目标数：交了这类 fact、却用不到这些条的（如关于 field 而不碰 `units` 的证明）；
     目标关于 `units …`、却用不到这条规则的；用得到这些条的。材料是十九个 session、C 区实例的各套测试、六段证明。
   - 两种证得出的目标逐条比对。数字连同 concept B2 的建议报作者。
   - **量过一次，量的是登记时拆开结论的做法**
     【2026-12-05，Opus agent，`ai-artifacts/concept_B_prototype/port/b2inst/REPORT.md`；底子是 `count8`；材料除两条外都是造的】：
     - 两种证得出的目标完全相同；照今天存下时补充激活一次都没发生（补强要添的那条 fact 已是同一张列表里靠前的一条）。
     - 登记成规则省得很少：交 fact 0.96 至 1.0 倍，只有补强添了条目的一例 0.20 变 0.14 毫秒。
     - 登记成规则多出目标：整体多 30%；用得到这些条的证明慢 11% 至 21%；用不到的在噪声之内（0.99 至 1.03 倍）。多出的主要来自登记时把规则拆开，
       实例项的各部分（如 `ufield ?S ⟹ monoid (ring.monoid ?S)`）进表，挂在 `ring.monoid` 这样的键上，在每个这样的目标上试、前提多半不成立。
       多出的 519 个前提目标里 185 个（36%）就在手上，匹配时闭合（第 5 节）关得掉；其余 334 个报告归到拆出来的条目上。
     - concept 自己的测试里这类条只有两条（`Activation.xi`、`xs1`）；concept 还没有真的库用上，测试的材料代表不了将来的用法
       【作者 2026-12-05 14:47:08 UTC 在会话 concept B1 里：「但你确定你这个测试环境就是未来的实用环境吗？」】。
     - 闸的第一条条件里"激活列表里的一条本身写着实例常量就不跳过"那一件，作者定了：快的那一步留着，闸放开
       （2026-12-05 15:04:47 UTC，reasoner 计划第 7 节第 6 项；已提交，`b4373ba`）。在放开的闸之下，这类条有了自己的 item rule 就有标记，
       闸可以照预测跳过它，不化成 form；照今天存下的话它没有标记，每次照旧化成 form、存下。
       这次与下面那次测量都是在旧的闸上做的（两种做法化成 form 的条数相同），量不出这一处。
   - **作者的看法**：作者 2026-12-05 14:45:23 UTC「我认为统一跟我们今天一直在讨论的跳过激活走反向规则的优化一起用上会挺好？你觉得呢？」；
     concept B2 赞同，收回"照今天存下"的建议。作者 14:52:44 UTC「准许一个 Opus agent 构建，照"只登记规则本身"重量一遍」。
   - **在"登记时不拆"之下重量过了**【2026-12-05，同一个 Opus agent，`port/b2inst/REPORT_rule_only.md`；两次构建、十六轮里最小的时间；
     同一套材料，除两条外都是造的；匹配时闭合（第 5 节）没有做进拷贝】。比的是这类条登记成 item rule 与照今天存下，两边的 item rule 都不拆：
     - 证得出的目标完全相同（2121 次调用；整组测试 64 个输出文件逐个相同；存下的条目两边互证）。
     - 交 fact：0.965 倍，在噪声之内（噪声到 ±5%）；只有补强添了条目的一例看得出，0.21 变 0.15 毫秒。化成 form 的条数两边相同（闸的第一条条件）。
     - 用不到这些条的证明：目标数相同（433 对 433；六段缓存的证明 432 对 432；六段 item 的证明 758 对 758），时间 0.99 至 1.00 倍，在噪声之内。
     - 目标关于实例的构造、用不到这些规则的证明（造的）：目标 104 变 128，多的 24 个是规则的前提不成立的试（如普通的 ring `R` 上试 `ufield R`）；
       时间 0.99 至 1.04 倍，在噪声的边上。
     - **用得到这些条的证明：目标 79 变 223，时间慢 10% 至 20%**（三种交 fact 的办法下 1.10、1.12、1.20 倍），在噪声之上。
       多出的 85 个规则前提的目标里 57 个就在手上，匹配时闭合关得掉；按每个多出的目标约 31 微秒估，至少去掉多出的 4.5 毫秒里的 1.8 毫秒，
       连同这 57 个目标下面再提出的目标【估的，没有跑】。其余 28 个不在手上。
     - 不拆本身的效果：登记成规则时的目标从 2353 降到 1974；那些挂在 `ring.monoid` 等键上的失败的试没有了（`ideal` 101 变 69，`dec` 202 变 166）。
       对不提实例常量的 item rule，拆与不拆的目标数逐段相同、时间在噪声之内。
     - 今天（一条 item rule 都没有）与有 item rule 的各种做法，只在六段 item 的证明上不同：目标 403 对 758，这几段交 fact 1.50 对 0.47 毫秒。
   - **现在的状态**：方向定了，统一登记成倒着用的规则【作者 2026-12-06 03:14:41 UTC：「就是走后向作用的规则是吗？若是，则赞同」；是】。
     重量的数字照样报他；数字与这个方向相反时他可以改。重量在两样东西之上做：
     匹配时闭合（已提交，`fdc864b`）；放开的闸（已提交，`b4373ba`），那里登记成规则才省得下化成 form。
     **构建准许了**【作者 2026-12-06 03:13:48 UTC「同意」，答的是"准许在闸的候选提交之后，由一个 Opus agent 构建、把这一项重量一遍吗？"】：
     只这一次测量、只那一个 agent。闸已提交；这次测量做完了（下面"在放开的闸上重量"两条），数报了作者，等他看。
     **计时在 cslh19 上做，标准要统一**【作者 2026-12-06 09:17:23 UTC，答的是"这个 agent 的计时构建也可以放到 cslh19 上吗"：
     「可以，但要统一标准，因为 cslh19 的 CPU 更快」】：互相比的数都在 cslh19 上、同样的条件下量；不拿两台机器上的绝对时间相比，
     也不与此前报告里的数（在本机量的）直接比，要比就在 cslh19 上把基准重量一遍；每张表写明是哪台机器。
     带别的前提又提到实例常量的条跟着这一项走（那份计划第 7 节第 3 项）。
   - **在放开的闸上重量，不计时的一段**【2026-12-06，那一个 Opus agent，`ai-artifacts/concept_B_prototype/port/b2gate/REPORT_leg1.md`；
     item rule 搬到 `df92fc0` 上，登记时不拆；本机，只有计数；材料除 `xi`、`xs1` 两条外仍是造的】。
     比三种：一条 item rule 都没有；提实例常量的条照今天存下、别的条登记成 item rule；全都登记成 item rule。
     - 没有丢东西：2121 次调用，三种证得出的是同样的 1596 次；一种存下的 258 条条目另一种都证得出。
     - 带断言的运行：靠 item rule 的标记跳过的 45,415 处，化一遍 form 都等于 `app over u`，其中 154 处的 `over` 里有实例常量；
       `concept_fact` 证不出的只有一处，一条 item rule 都没有时也证不出。
     - 闸放开之后省下的化成 form（交 fact 一次的那种办法，42 次激活）：提实例常量的条化成 form 25、25、18 条，存下 17、17、0 条，
       补强添的条目 3、3、0 条；全都登记时闸照预测跳过 7 条。作 simp 的前提每次都拆时：化成 form 427、427、310 条。
     - 库里本来就有的两条（`xi`、`xs1`）闸不跳过（一条的结构项是带下标的叶子，一条是实例 `group.sub`），在那里省下的只有存下。
     - 用得到这些条的证明（造的）：目标 62、62、82（旧的闸上、没有匹配时闭合时是 79 变 223）；
       这类规则的 73 个 concept 前提里 55 个在匹配时闭合，18 个作为目标提出，其中没有一个就在手上。
     - 目标关于实例的构造、用不到这些规则的证明（造的）：目标 41、41、43。
     - 一处没有查明的：`Table_7` 随机检验的不变式（到上限停下的 fact 在两倍上限下接着做，与新的上下文在两倍上限下做的结果相同）
       在有 item rule 的两种之下 5 个种子都不成立（接着做的多 2 条条目，不少），一条 item rule 都没有时成立；
       与提实例常量的条无关，原因没有查明。
   - **在放开的闸上重量，计时的一段**【2026-12-06，同一个 agent，`port/b2gate/REPORT_leg2.md`；都在 cslh19 上，同一份代码两次构建，
     三种在一个进程里轮流跑，各 8 轮取最小，没有丢掉的轮；不与本机的数、也不与此前报告的数相比】。
     同一种在两次构建之间的差：按类合计 ±1.5% 之内（交 fact 的合计 ±5%），单段 ±4% 之内；下面说"看得出"的，两次构建都在这之外。
     比的是全都登记成 item rule 与提实例常量的条照今天存下：
     - 用得到这些条的证明（造的）：慢。三种交 fact 的办法（报告里的 "handed over" 交一次、"premises, chained" 作前提每次都拆、
       "entered, chained"）下 1.15、1.04、1.05 倍。各段不同：一段三种办法下都是 1.20 倍；
       另一段交一次时 1.08 倍，另两种办法下反而是 0.89、0.88 倍，因为不再每次化成 form、做补强的条目。
     - 交了这类 fact、用不到这些条的证明（造的）：fact 作前提每次都拆时快，0.977 倍（其中两段 0.905、0.961）；别的办法下相同。
     - 目标关于实例的构造、用不到这些规则的证明（造的），六段缓存的证明，六段 item 的证明：相同，在噪声之内。
     - 二十九段合计：0.997、1.008、1.006 倍，在噪声之内或在边上。
     - 交 fact 本身：0.958 倍；省在闸照预测跳过这类条的两个 concept 上（如 0.189 变 0.070 毫秒），闸不跳过的那些段不变。
     一条 item rule 都没有与有 item rule（不提实例常量的条，两种里相同）：六段 item 的证明，fact 作前提每次都拆时 0.87 倍，
     交 fact 一次时 1.03 倍；这几段交 fact 本身 0.30 倍；别的都在噪声之内。
   - **上面"没有核查"的那一条核查过了**【2026-12-07，一个只读的 Opus 小组：两份独立的分析、一个裁判，没有跑任何东西；
     `ai-artifacts/concept_item_rules_instance_items_check_2026-12-07/`（`brief.md`、`analyst_1.md`、`analyst_2.md`、`ruling.md`）；代码读的是 `9ca7614` 与测量的拷贝】。
     裁判的结论：今天由补强与补充激活存下的每一条命题，搜索都还到得了（item rule、补强添的那条条目自己的 item rule、实例自己的规则、`C t` 在匹配时闭合），
     不留条件的目标生效距离仍是 0，多 1 至 3 个目标。量过的材料显不出下面任何一条。真的差别五处：
     - `concept_instance` 第一阶段：关于实例项的义务原样留下而不拆。item rule 挂在实例常量的键上，`ufield ?S ⟹ comm_group (units (ring.monoid ?S))`
       对每个环 `R` 的 `units (ring.monoid R)` 都对得上，前提 `ufield R` 多半不成立；第二阶段证不出，用户拿到原样的 concept 目标而不是公理。
       字面上在第 7 项他批的范围里，但比他批的时候看的例子（`comm_group (twin.a w)`）宽得多；第 7 项照原来的设计定了（作者 2026-12-09 02:16:55 UTC）。
     - 给目标的 schematic variables 找值：测量的拷贝里丢了（两种做法都没做进去）；第 6 节的两种做法都补得上，base 事实除外（第 6 节已写）。
       第 13 节测试第 6 条加一例提实例常量的条（`assumes "ufield R" shows "group (units ?M)"`）。
       这一例跑过了【concept B1 2026-12-07，`port/items_probes`】：没有 item rule 时找到 `?M := ring.monoid R`；拷贝 N（两种做法都没做）找不到；
       E5（后向的做法）与 I3（前向的做法）都找到同一个值。
     - **记在这种条名下的被拦下的工作，后来的激活经过这一条时不接着做**：被跳过的、或化成 form 而发现已经到得了的条不进 `store`，所以不"碰到"条目；
       theory 里存下的工作（`9ca7614`）也只从"碰到"处收。视图规则打标记的条今天就有这个缺口，只是那里实例项上不带标记的那一条总被存下、碰得到；
       实例项上的条有了自己的 item rule 之后缺口才真的出现。没有哪条已批的代价盖着它，它偏离他批的"后来的 fact 碰到条目时接着做"。做法在下面。
       钉住它的测试跑过了【concept B1 2026-12-07，`port/items_meet`，证明里的与 theory 存下的各一条】：E5 上两条都过；
       N（没有下面的做法）上两条都失败；没有 item rule 时两条都过。
       做法【concept B2 2026-12-07 定：这是把他批的机制补齐，不是新的规矩；concept B1 对着代码评判过，同意，照此做；随第 3 步评审；
       这个缺口告诉了作者（2026-12-07 03:57:22 UTC），下面"预测不准"那一处后果也告诉了他（04:02:52 UTC）】：
       激活经过一条它跳过的、或化成 form 而发现已经到得了的条时，也照"碰到条目"办，把记在那条条目名下的被拦下的工作（上下文里的与 theory 存下的）接着做。
       只在上下文里有被拦下的工作、或 theory 里存着工作时才做这一步，两样都空时不花钱。要查的命题：快的那一步跳过的，是这一条在 `t` 上的实例；
       闸跳过的，是 `X (app over u)`；化成 form 的，是化出来的结果；各连同补强会添的那条条目。
       这样不变式是"激活碰到它到达的每一条条目，不论存不存"，视图规则打标记的条上今天的缺口也合上。
       被跳过的条要化成 form 才查得到它的条目与补强会添的条目，这次化成 form 不计数、不成为节点（计数因此不随别处有没有被拦下的工作而变）。
       化成 form 之前先筛一遍【concept B2 要的；concept B1 做进了第 3 步的拷贝】：
       记着工作的那些条目的键存成一个集合（theory 存下的工作在名字变的地方维护它，上下文的每次激活晚算一次）；
       被跳过的或已经到得了的一条，它的结构项的键、或它在 major parent 的视图之下的项的键在集合里，才化成 form、才碰到。
       结构项取现成的：闸跳过的是激活已经算好的 `app over u`，快的那一步跳过的是这一条在 fact 的结构项上的实例，已经到得了的是它的 form。
       不筛的话，一个存着一份工作的库会让每个 import 它的证明里的每次激活把跳过的条都化一遍，闸省下的全还回去。
       - 跟着闸已签的代价走的一处：闸的预测不准的那几种情形（作者签过的三种，reasoner 计划第 7 节）里，预测的键也可能不准，这次"碰到"就跟着没有。
         那里这一条本来就已经丢了，认不出是不是那种情形，所以也没法退回去化成 form。
         这是一条功能上的代价，作者没有签（第 15 节）：concept B2 2026-12-07 把它算作签过的情形里多出的一个后果，那不是他的签收
         【他 2026-12-06 05:51:28 UTC：「每条代价都必须我亲自签收」】。
         丢的具体是什么【一个 Opus agent 2026-12-10 对着 `bb9e52d` 核的，读代码，没有跑；没有人造出过例子】：
         激活碰到被跳过的条，是碰补强给出的每一条条目，其中有视图之下的实例项上的那一条（`concept_reasoner.ML` 3761、2853、1960-2001）；
         筛只比预测的项的头与它在视图之下的头（3753-3760）。预测只在视图之下的项上不准时（他签的几种就是这样），
         记在那一条条目名下的被上限拦下的工作这次碰不到，头上的常量相同也一样。
         那份工作留着，那条命题自己再交进来时接着做。导入的库里存着的被拦下的工作也在其内，那里的 warning 是在库里印的，用户没有见过。
       不这样做的话，它是一条要作者签的代价："记在一条被激活跳过的条名下的工作，只在那条命题自己再交进来时才接着做"。
     - 带前提的 fact：每层不安全的 item rule 多一个 leap（实例项只预设实例自己的 concept，所以这种 item rule 都不安全）；在第 10 项他签的数法之内。
       核默认上限的那次（第 15 节）材料里没有这种链。
     - 声明被上限拦下的一种很窄的形状（激活的结果就在实例项本身上、它的 concept 与实例的 concept 互不给出、再往下的工作在声明处被拦下、
       实例的 concept 有带别的前提的条）：今天证明里的激活会补出那些条，之后不会。交给入口计划 3.3 第 4 项的第二阶段作一条要求。
     裁判列的要跑才能定的六项在它的报告"What only a run could settle"一节，交 concept B1 在第 3 步的拷贝上跑。
3. **带别的前提的条不登记 item rule**：同样偏离。换来：已定的打标记规则与快的那一步照已定的成立；生效距离不变。
   代价没有量过：这类条每次激活照样化成 form、存下，用不到它们的证明也付。作者 2026-12-05 11:44:26 UTC 同意先公允地量（「可以，交给那个 agent 一并量」）：
   这类条有多少、存它们花多少、搜索用不用得到，与第 2 项同一个 agent 量（`ai-artifacts/concept_B_prototype/port/b2inst/REPORT.md`）。
   量出又多又贵，就设计把它们纳入（扩展标记的定义、重新论证、评审）；又少又便宜，照今天。数字报作者定。
   **量过了**（同一份报告的第二部分）：24 条、13 个 concept，全在测试 session 里，例子库、六段证明、C 区的测试里一条都没有。
   出现的地方很贵：化成 form 与存下占交 fact 的 81% 至 88%；用不到它们的证明，fact 交一次时慢 3% 至 4%，作 simp 的前提每次都拆时慢 40% 至 72%；
   证不出的目标上慢到 2.2 倍（存下的条目每次都试，倒着用的规则也一样会试）。用得到它们的证明，每次都用上。
   例子库与各套测试里一条都没有，只说明那里没写这种 concept；concept 还没有真的库用上。HOL-Algebra（`Free_Abelian_Groups.thy:135`）
   与 AFP（`Finitely_Generated_Abelian_Groups/DirProds.thy:138`）里有 `⋀i. i ∈ I ⟹ group (G i)` 这样的族，写成 concept 就有这种条（只粗查了一种写法）。
   **定了：作为一项单独的设计把它们也纳入 item rule，走方案评审**【作者 2026-12-05 14:18:26 UTC「可以，单独设计，走方案评审」】：
   多出来的前提带在规则上，扩展"带标记"的定义并重新论证闸，快的那一步也看多出来的前提里的常量，讲清生效距离；Opus 小组设计与攻击，
   单独的计划文件，方案评审，做出来公允地量（用得到与用不到的证明都量）。在那之前照今天存下。
   设计小组：`ai-artifacts/concept_item_rules_further_premises_design_2026-12-05/`。
   计划：`CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md`，照小组的定稿写成；方案评审之后，它第 7 节列的几处报作者。
4. **视图的规则与跨 major parent 视图的 header 规则也用来源 `Given`，`[concept_intro del]` 删不掉**
   【已批：作者 2026-12-05 12:28:18 UTC「赞同」，对"视图的规则也改成删不掉"】：
   item rule 本身不在这一问里：它用 `Given`，因为它就是把 `C ?S` 拆开给出的东西（入口计划"删得精确"里 `Given` 的意思），也正保持今天的行为
   （对 `twin.ta` 写 `del` 今天就报 `Not a declared concept_intro rule:`、什么都不删）。
   问的是另两种：它们今天可以删，删了之后闸仍跳过它们打标记的条、再也没有规则够得着【concept B1 的评判 1.2，读代码与论证，没有跑】。
   concept B2 建议一并改成 `Given`，对陈述它们的定理写 `del` 时报那一句；答"不"的话，只有这两种可以删，今天的毛病留着。
   **带名字的视图登记的 fact `concept (C.q ?S)` 也算在内**【作者 2026-12-08 14:19:23 UTC 在会话 concept B1 里「接受」，
   答的是「带名字的 component 的 `concept (C.q ?S)` fact 也会变得删不掉，你接受吗？」；concept B2 在它的转录里核过】：
   第 3、4 步的提交让 `add_view_entries` 登记的这些 fact 也用来源 `Given`
   （第 3、4 步最后一次代码评审 `ai-artifacts/concept_B_item4_final_review_2026-12-08/verdict.md` 第 4 节第 1 问查出的；他 12-05 批的只点了视图的规则与 header 规则）。
   用户陈述这样一条 fact 再写 `[concept_intro del]`，得到 `Not a declared concept_intro rule:`，它照样证得出（今天是被删掉）。
   这偏离入口计划"包登记的规则（实例的、视图的、导入的副本）照今天仍可以用 `[concept_intro del]` 删"那一句，只对这些 fact；第 13 节测试 9 加一行钉住。
5. **"带标记"也算 item rule（本 concept 的与别的 concept 的）**：已定的打标记规则多一种规则。换来：一个定义，`twinr`、`quad`、`oct` 不登记规则。
   作者 2026-12-05 12:30:15 UTC：「这个我没意见，但你 run an Opus agent 验证一下」。一个 Opus agent 读代码论证过：没有找到丢失，
   两条要守的条件写进了第 4 节。带断言的运行（作者 12:36:46 UTC 准许构建）也通过了，**定了**
   【`ai-artifacts/concept_B_prototype/port/b2mark/REPORT.md`；在 `9a279bc` 上加 item rule 与本项的标记，套件与例子库】：
   只靠 item rule 打标记而被跳过的条，化一遍 form 都等于 `app over u`（约 4,800 处），`concept_fact` 都证得出
   （唯一的一处失败，关掉这个功能时今天的搜索也证不出）；
   别的 concept 的 item rule 打的标记约 2,000 处；四种声明次序下 219 条的标记相同；六段证明的 543 次调用，开与关这个功能结果相同。
   第 4 节的两条条件：去掉"走遍 `over`"时化 form 的核对错 28 处、被挪动的条上的目标丢了 12 次，所以必须；登记的条目都以 `D (app over ?S)` 为结论。
6. **作者此前的两句话对激活列表里的条不再成立**
   【已确认：作者 2026-12-05 13:49:33 UTC「为什么不再成立？是因为我们的新的对 concept extraction 的各种优化是吗？若是，我接受」；
   是的，两处都出自本计划这个优化（列表里不带标记的条登记成 item rule）与闸】：
   - 2026-11-20 15:42:51 UTC 的第二句（原话在会话 concept B 的转录里，今在 concept B1 的转录）「concept assumption 的蕴含本身 `concept_predicate S ==> an_assumption_in_the_concept` 不再放入 the intro table 中」：
     item rule 正是这种蕴含，放进表里。
   - 2026-11-27 04:06「A：挡，并且登记时全存。可以」：说的是一条规则进 theory 时把拆开的结果全部导出、存下（入口计划第 2 节"导出什么"）。
     现在登记时的遍历也过闸，跳过的条不导出；删掉那条规则后，这些条跟着证不出（第 11 节第 10 项的 `t0` 例子）。带标记的条今天已经这样。
     这一句对列表里的条收窄成"登记时导出这次遍历真正存下的东西"。
   - 带别的前提的条登记成的规则也照这两句办【作者 2026-12-06 03:09:48 UTC「赞同三件都接受」；那份计划第 7 节第 4 项】。
7. **`concept_instance` 第一阶段把 item rule 用得上的义务原样留给第二阶段**（第 11 节第 6 项）【已批：作者 2026-12-05 16:18:14 UTC「第 7 件接受」】：
   第二阶段证不出时用户拿到原样的目标，而不是展开的公理。这是作者 2026-11-20 03:53 UTC 定的做法用到更多规则上。
   不把 item rule 算作可用的规则的话，`C t` 证得出的情形反而变坏：激活不再存下那一条，又不许用规则，义务会被拆成公理让用户手证。
   第 3 步在 C 区的实例上逐条比较留下的义务，有实际的实例变了就报告作者。
   **管到的比他批的时候看的宽，照原来的设计不改**【作者 2026-12-09 02:16:55 UTC 在会话 concept C 里：「…首先作用 construction rule，
   然后对于 concept subgoals 去作用 the concept fact engine。这个是我们最初定下来的东西，你为什么又要拿出来讨论？」；concept B2 核过那个会话的转录】。
   依据是他 2026-11-13 01:09:28 UTC 的决定：「…而一旦有至少一个 intro rule 了，就会去作用 concept_fact. The concept_fact 又会在有多个不可比较的 intro rules 放弃，
   留给 the goal 给用户。」下面 `ucg` 整条留下是这条决定要的结果，不是缺陷；两条补救都不取（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 7 节第 24 项同此）。
   第二阶段对 concept 子目标以生效距离 0 跑 `concept_fact`、只用安全的推理规则【作者 2026-12-09 02:23:11 UTC 在会话 concept C 里，concept B2 核过那个会话的转录】。
   - 例：`concept_instance (in field) ucg: comm_group where group = "units (ring.monoid 𝒮)"`。没有 item rule 时用户只剩单位元集合上的交换律；
     有 item rule 时用户拿到原样的 `comm_monoid (group.monoid (units (ring.monoid 𝒮)))`【concept B1 2026-12-07 的探针跑过】。C 区的测试里没有带这种条的 concept。
   - 让它原样留下的有两个原因，各自单独都够【2026-12-08 的分析与裁判读代码、读探针输出，`ai-artifacts/concept_instance_stage_one_rules_2026-12-08/ruling.md` 1.1；concept C 同意】：
     - 顶上的目标取自 source，第一阶段先问 `has_applicable_rule ctxt [dx] ds`（`ds = comm_group (units (ring.monoid 𝒮))`，`concept_instance.ML` 1078）。
       有 item rule 时 `ufield` 的 item rule 让它答"有"，`close_by` 关不上（`ufield 𝒮` 证不出），于是 `construct [dx] D`：`ds` 不在正在构造的目标里。
       这样 `comm_group` 的 header 规则 `comm_group ?G ⟹ comm_monoid (group.monoid ?G)` 的前提不再算成环，这条规则也算可用。
     - `mfield` 自己的 item rule `mfield ?𝒮 ⟹ comm_monoid (group.monoid (units (ring.monoid ?𝒮)))` 在这条义务上也答"有"；`mfield 𝒮` 在 `field` 之下证不出。
     - 所以第二阶段证不出这条义务；`9ca7614` 上 `ds` 在正在构造的目标里、header 规则成环、又没有 item rule，答"没有"，义务被拆开。
   - 不取的两条补救：只在手上的 fact 给出规则的前提时才算可用；或者证不出的子目标再拆开。两条各收窄他定过的一处。
   - 探针与第一条补救的三种设置的记录移到了 `ai-artifacts/concept_item_rules_history/section14_item7_probe_2026-12-07.md`（不提交）。
   带别的前提的条登记成的规则也算可用的规则【作者 2026-12-06 03:09:48 UTC「赞同三件都接受」；那份计划第 7 节第 4 项】。

可取可舍的选项（第 8、第 9 项 concept B2 建议不取；第 10 项作者否了，见那一项）：
8. 所有 item rule 都系统标安全：带前提的 fact 上 leaf 与函数的条保持今天的生效距离；偏离 2026-11-20 批的声明时的判断。
9. concept A1 的"一次搜索一张表，同一命题只提一次"：去掉 fact 带前提时剩下的多出的目标；但把目标上限的定义改成"提出的不同的目标"，
   已批文字里的数的意思与每个钉住的计数都变，而闭合之后剩下的这一点没有量出要紧。concept A1 也建议现在不取，留作以后带测量的选项。
10. 闸只在不带前提的 fact 上跳过 item rule 打标记的条（带前提的 fact 上这些条照今天化成 form、存下，那里保持今天的目标与 leap）：**作者否了**
    【2026-12-06 08:46:49 UTC 在会话 concept B2 里，答的是 concept B2"fact 带前提时，这些条照今天存下"的建议：
    「我们还是要努力优化 concept extraction 的性能问题的！功能和性能两者都要！所以你必须深思，必须找到同时维护了性能与功能的好决策」；
    08:51:33 UTC：「不一定结果要与今天一致，今天的缺陷你可以修，今天的一些不合理的规则你可以放宽」】。
    - 所以带前提的 fact 上这些条同样不向前存。第 11 节第 4 项的那几处变化要另找办法：功能要在，搜索里花的时间要低；
      距离要照作者对生效距离的定义是对的，不必等于今天的。
    - 今天的数本身出自一个替代的标记【读代码，`contrib/concept` `df92fc0`；concept B1 核过】：激活存下的这一条自己的条目，
      不带前提的标系统安全，带前提的一律标不安全（`put_safety` 1551、`stored_safety` 3692；后者的注释说它替声明时的判断站位，那个判断没有写）。
      它不看这一条出自哪条 fact（实例自己的规则、`[concept_intro!]` 的规则也一样），也不看它落在部分上还是 leaf 上。
      补强添在旁边的那条条目另算：证明里总是不安全（1603），声明时照导出的定理有没有前提（3698-3719）。
    - **怎样做，定了数法**【作者 2026-12-06 10:53:41 UTC「赞同小组的数法」，答的是"带标记的条在带前提的 fact 上也只经 item rule 到达，
      生效距离照两步各自的 leap 相加（例子里 1 变 2），连同对已批文字的两处偏离，可以吗"】。
      设计出自一个 Opus 小组（三份独立的设计、各一份攻击、一个裁判；作者 08:58:19 UTC 准它在 cslh19 上构建、跑），
      任务书、各份报告与定稿 `final.md` 在 `ai-artifacts/concept_item_rules_premised_facts_design_2026-12-06/`；下面各条的数都是它在 cslh19 上跑出来的。
      - **做法**：item rule 打标记的条只经那条 item rule 到达，给出它前提的条目带不带前提都一样。激活只看标记，不看条目有没有前提：
        这样的条不化成 form、不存。搜索的代码不改。
      - **数法**：生效距离是 item rule 那一步与条目那一步各照已批的 leap 规则记的和。item rule 的标记是声明时的判断：
        结论的结构项沿它的视图往下预设了一条给得出规则前提的 fact 时系统标安全（部分上的条），否则不安全（leaf、函数、加强继承来的部分的 refinement）。
        item rule 这一步自己不留条件、不记数；条目留下的条件在顶层目标上记：部分上 `e + s`，leaf 与函数上 `c + 1 + e + s`
        （`c`：这一条的 concept 到目标的 concept 距离；`e`：条目的 concept 到规则前提的 concept 距离；`s`：条目不安全时 1，系统标安全的条目整项是 0）。
      - **例**：`H ⟹ graded T`，目标 `comm_group (graded.comp T i)`：item rule 不安全，`graded T` 在距离 1 上提出，条目留下 `H` 记 2；今天 1、一个目标，之后 2、两个目标。
        数变的几种：后代的 fact `H ⟹ gradedr T` 在 leaf 上 1 变 3；部分上本 concept 的 fact 1 不变，后代的 fact `H ⟹ twinr U` 1 变 2；
        目标的 concept 在这一条与视图之间时 2 变 1；`[concept_intro!]` 的规则给出的部分 1 变 0。全表（33 行）在 `final.md` 第 3 节。
      - **理由**：`H` 与目标之间隔着的每一层各记一次，就是作者 2026-11-20 07:20 的公式一步一步用；今天的数自相矛盾
        （同一条 `H ⟹ twinr U` 证 `twin U` 记 2、证由它才得到的 `comm_group (twin.a U)` 记 1）；视图规则打标记的条今天已经是两步数的。
      - **挪动过的条**（selector Simpset 把这一条的项改写成标记它的规则够不着的写法，所以仍要存）：条目带前提时，
        存成标记它的规则（item rule，或登记在 view 上的规则；concept B2 2026-12-13 定，设计第 26 节）在那个项上的实例
        （`graded (mkm c) ⟹ comm_group (Fm c ?i)`），不带着条目的前提存（今天存 `H ⟹ comm_group (Fm c ?i)`）；条目不带前提时照今天。
        这样挪动过的与没挪动的数法相同，同一条目交两次只存一条。标记是不安全。
        要不要改成带着条目的前提存（与标准做法逐字相同），作者交 concept B1 量过之后自决，两边必须一致
        【作者 2026-12-11 09:15:38 UTC 在会话 concept B1 里，答的是 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 里引理那一边的同一问：
        「我可以接受甲，但最好 run an Opus agent 量一下乙 / 但无论如何，必须跟 item rule 那边统一，就是说，如果乙真的更好的话，
        要量一下 item rule 那边的乙是否也会更好，要把 item rule 那边也改成乙 / 这个问题就交给你自决了」；
        甲是本条的存法，乙是带着前提存。两边的乙都由一个 Opus agent 量过（`concept_B_prototype/port/ewc_opt/REPORT_storage_form.md`）；
        concept B1 读了之后两边都定了甲，记在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md`（"两边统一"），本条照甲不改】。
        量到的（item rule 这一边）：甲每交一次 fact 是乙的 1.05 至 1.16 倍，用到挪动过的条的一次搜索多约 45 微秒（1.17 至 1.23 倍）；
        甲给出设计上的距离（挪动过的 leaf 1 变 2，后代的 fact 1 变 3），丢掉一个更近的对手（`H ∨ Pn m` 变成 `Pn m`）；
        两种存法各有对方证不出的目标；九个测试 session 在六种设置下输出都相同。
      - **对已批文字的两处偏离**（concept B2 读作随上面那句一并批了，问的时候两处都摆在他面前）：
        "没通过声明时的判断的激活条目，leap 是 `d' + 1`"（搜索计划 4.2 的表）只剩挪动过的条还落在这一行（存下时标记是不安全），
        别的激活条目不再有这种情形；
        "`!` 只管规则自己"在上面 1 变 0 的那一种上也随之变；
        搜索计划 2.1"登记的规则激活出的条带着规则原来的前提"对挪动过的条改成上一条的存法。两处都在 concept A1 的文件里，已告诉它。
      - **用户看得到的变化**：第 11 节第 4 项；作者 2026-12-06 12:20:31 UTC 接受了默认上限下的丢失、并列的解会变、目标变多三件（第 15 节）。
      - **时间**（cslh19，同一次构建里轮流跑）：交带前提的 fact 是今天的 0.29 至 0.68 倍；用到这种条的一次搜索，leaf 上约 1.05 倍、部分上 0.96 倍，
        交一次 fact 再调三次合计 0.89 倍；挪动过的条的存法在原型里让交 fact 慢 2% 至 3%（原型查一张表，做进去时把规则带在标记上）。
        一种形状明显变慢：一条规则由某个结构的条推出这个结构自己的 concept、而那个结构的 fact 带前提时，
        证不出的搜索 3.7 至 5.5 倍、证得出的约 1.6 倍（搜索在每个更远的距离上重新进入同一个目标）。
      - **代码**（concept B1；`final.md` 第 6 节）：激活的 `one` 里，带前提的条目上、带标记的条从标记它的规则在它前提的项上的实例做出来，
        不拿条目去消解；每个标记都带着它的规则；`put_safety`、`stored_safety` 的注释随之改。原型 `runs/judge/code`（不含嵌套的标记）。

## 15. 没有定的

- 第 6 节的做法定了：取后向（作者 2026-12-08）。第 6 节"随后向定的三件事"第 1 件的归档与第 3 件的那处改法随第 3、4 步提交并推送了（第 13 节第 4 步，`2131ab4`）。
- 向前用的引理在被跳过的条上的 concept fact 产物（第 8 节）：登记 item rule 时不拆它的结论之后，这些产物没有地方做出来。
  要不要已经定了：要（作者 2026-12-06，第 8 节）。没有定的是怎样做：登记 item rule 时与补全时各在哪里做、带着变量存成什么、代价多少。
  这个功能没有提交（入口计划 3.5）；到做它的时候与 concept B1 的补全一起设计，代价和收益报作者。
  `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md`（设计稿，作者没有批）第 12 节说：对记录里的引理与用户登记的 entailment，
  这一要求由它的第 3、4 节在激活时做到，不在声明时做成规则；这一要求只剩向前用的规则。
- 闸的预测不准时，记在被跳过的条名下的工作跟着碰不到（第 14 节第 2 项"碰到"那一处）：一条功能上的代价，作者没有签，要告诉他。
  它要先有被上限拦下的工作，看来属于他 2026-12-10 16:59:38 UTC 在会话 concept B1 里说可以牺牲的那一类
  （「可以牺牲的：step limit 的边缘情况可自动推倒的，schematic variables 的实例化顺序/结果等」；归到这一类是 concept B2 的读法）。
  他交托的 Fable agent（2026-12-10 16:24:22 UTC「这些问题你 run Fable agents 去决策好了」）定的是接受，那不算他的签收；
  它讲的"头上的常量相同时不丢"不对（第 14 节第 2 项里核过的那一段）。
  报告与核对在 `ai-artifacts/concept_B2_fable_decisions_2026-12-10/`（`older_open_items.md`，`checks/`），不提交。
- 第 14 节第 2 项末"声明被上限拦下的一种很窄的形状"那一处（今天证明里的激活会补出那些条，之后不会）：此前没有列进签了的或没签的；
  同样要先撞上限，同一类，一起告诉他。它已交给入口计划 3.3 第 4 项的第二阶段作一条要求。
- 第 6 节的做法里"激活可能跳过过列表里的条的地方"：照 `b4373ba` 的闸重写了（第 6 节，concept B1 2026-12-07）。
  多出来的展开的代价（每个目标、每条这样的 fact：把 `t` 代进每条够得着目标的 concept 的条一次，加一次 `could_unify`）第 4 步量了（第 12 节）；
  小组 `verdict.md` 2.1 的代价论证写在旧的闸上，不再照它读。
- 第 14 节各项的状态：
  - 第 1 项作者批了（2026-12-05 11:30:19 UTC）；第 4 项作者批了（12:28:18 UTC）；第 5 项作者没意见、验证通过了；第 6 项作者确认了（13:49:33 UTC）。
  - 第 2 项：方向定了，统一登记成倒着用的规则（作者 2026-12-06 03:14:41 UTC）；放开的闸已提交（`b4373ba`），在它上面再量的那一次
    （构建他 03:13:48 UTC 准了）量完了（计数在本机，计时在 cslh19）；数报了他，与这个方向相反时他可以改，等他看。
  - 第 2 项的测量里 `Table_7` 的不变式在有 item rule 时不成立（那一项"在放开的闸上重量"一条）：原因查明了【concept B1 2026-12-07，试过】。
    一步开始前读的估计数（结束计划第 2 节"一步开始前看的是计数加一个估计数"）把每条交给闸定的条都算作要化成 form；有了 item rule，
    交给闸、又被闸跳过的条多得多，估计数常常远高于激活真正数的。新的上下文在两倍上限下因此拒掉上限本来容得下的步，接着做的那一遍在别的时刻做了它们，所以多两条。
    把带 item rule 标记、交给闸定的条在估计里一律算作跳过，300 个随机的例子都成立；但那样估计数会低于真正化成 form 的条数，
    2026-12-05 定要保住的那个界限（超出上限至多是最后一步的产物连同它们的列表）就不成立了（那时试过的拷贝 `lb1` 是同一种做法）。
    取的做法【concept B2 2026-12-07 要的两条：估计数不低于真正数的，尽量不提前停；写法是 concept B1 的，做在拷贝 `port/concept.items_E5` 里】：
    闸对一条的决定，凡是这一条的前提一路都是被跳过的条、一直到 fact 的，在估计时就定下来：那里前提的记录就是 `app over` 作用在 fact 的结构 form 上，
    不必化成 form 就有；闸不跳过的才算作要化成 form。激活时沿用定好的决定，闸对每一条仍只跑一次。
    前提是一条要化成 form 的条的，估计时定不了，照旧算作要化成 form，激活时在真的记录上跑闸。
    这样估计数从不低于真正化成 form 的条数，2026-12-05 的界限成立；偏高的只剩"前提要化成 form、闸后来又跳过了"的条。视图规则打标记的条同样办。
    闸不跳过一条的三种情形（concept B1 读的）：前提的记录可能随上下文变；`over` 里的常量在它的类型上是 selector Simpset 某条规则的头
    （leaf、用户声明了 `rewrites` 的函数常量）；`over` 的某层视图作用在带来源或带节点的项上。
    结果【concept B1 2026-12-07 报的，concept B2 没有自己核】：这个做法下 `Table_7` 的 300 个随机的例子，要判的不变式都成立。
    改过的测试里有三处最小上限随之变小，每一处 concept B1 都按步推出来、写在检查旁的注释里：估计里不再数"闸已定为跳过"的条。
    `Table_5` 的 `least_r0` 从 7 到 3；`Table_16` 第 (1) 处从 3 到 2；`Table_16` 117 行那一处现在是 5（估计照旧数时是 7，没有 item rule 时是 8）。
  - 第 3 项定了，单独设计（14:18:26 UTC）。第 7 项作者接受了（16:18:14 UTC）。
  - 第 8、第 9 项是可取可舍的选项；第 8 项设计小组的裁判也不取（它会让实例的 `if` 条件单独落在距离 0 上，而那个项没有这个条件也合法），
    第 9 项现在不取，留给 concept A1 作以后带测量的选项。
    第 10 项作者否了（2026-12-06 08:46:49 UTC）；取代它的做法与数法他批了（10:53:41 UTC，那一项）。
- **默认上限下丢的目标**（第 11 节第 4 项末条）：**作者接受了**【2026-12-06 12:20:31 UTC「接受。但我想确认在原本距离为 10-20 的但新的距离计算下
  会超标的这些例子是否都是计算量很大的，应该被及时阻止的例子？」；看过下面比对的结果之后】。
  - 他那一问的回答：**不是**，这些例子的计算量都很小【量的，小组的测试 `runs/attack_2`、`attack_3` 的输出】。丢掉的那些，今天提出 4 至 8 个目标就证出；
    照新数法在上限处停下之前提出 6 至 58 个目标，离目标上限 10000 很远。它们被拦下是因为生效距离这个和到了 20，不是因为工作量：
    和是每一步留条件的规则各记一次加起来的，一条规则有 k 个前提、都落到同一个条件 `H` 上时就是 k 份
    （搜索计划 4.3"已知的限制"：这个上限"也会剪掉不绕圈的正当推导，而且不出声"，例是六层一层套一层的构造 21；不出声是他 11-20 定的）。
    他听了这个回答之后维持接受，默认上限仍是 20【2026-12-06 12:37:54 UTC：「好的赞同你的建议，但建议 run an Opus agent 去查一下默认上限20真的还够吗」；
    建议是"仍然接受，默认上限不动"】。
  - **那个核查做完了**【一个只读的 Opus agent，没有跑任何东西；`ai-artifacts/concept_default_distance_limit_check_2026-12-06/report.md`；
    concept B2 对着代码与搜索计划核过它的三处依据】。结论：照读代码与手算，平常的用法 20 够；真的库里会不会出现撞上限的调用，没有真的库说不准。
    - 为什么平常够【读代码】：只有关不掉的条件才记数，solver 关得掉的不记（内核 `apply` 里的 `conditional`）；实例自己的规则是系统标安全的，套多少层都是 0；
      证明里旁的条件多半在上下文里，生效距离在 0 到 4 左右。现有的材料里带条件的结果：0 有 291 次、1 有 38 次、2 有 9 次、3 有 8 次、9 有 1 次。
    - 上限只在一个推导里同时留着好几个关不掉的条件、又套得深时才碰到。照真实的库里的形状手算，离 20 最近的【论证的】：
      四层域扩张写成一个嵌套的项、每层的极大理想条件都留着：16，今天与之后相同（五层 25）；
      一条证出强一层的 concept 的规则连用三次：9（现有测试里的那一次），四次 16；
      一条规则有 3 个前提、都是同一个结构的 leaf 上的条，那个结构由一个带条件的构造做出、底下是一条带前提的 fact：今天 15，之后 21。最后这一种是新数法新剪掉的。
    - 和涨得最快的地方【论证的】：不安全、留条件的步一层套一层时按 k(k+1)/2 涨（leap 是 1 时六层被剪，leap 是 2 时五层）；
      一条规则有 k 个 concept 前提时底下的全部乘 k，哪怕 k 个前提落到同一个条件上。
    - 调大默认值【读代码与小组的输出】：证得出的搜索不多花（队列里最便宜的一支超过第一个解的距离就停）；证不出、又绕圈的搜索，提出的目标大致随上限线性地涨
      （20 时 22 至 58 个）；换来的深度很少（上限 40 只让这种链从 5 层到 8 层）。库可以自己 `declare [[concept_fact_max_leaps = N]]`。
    - 上限的用处照搜索计划 4.3 是"让搜索早点收手"，保证会停的是深度上限 100；所以剪掉一个很轻的搜索是净损失，而且开着 trace 也不出声【读代码：两处剪枝什么都不做】。
      **开着 trace 时加一句**【作者 2026-12-06 12:58:00 UTC「trace 加一句可以」，答的是"只在开着 trace 时加一句：搜索失败、又有分支被这个上限剪掉时，
      说出被剪掉的最小距离；平时仍然不出声"】：它只在开着 trace 时改他 11-20 定的"不用告诉用户"。改动在 concept A1 的搜索代码里，已告诉它。
      **文案批了**【作者 2026-12-06 13:00:35 UTC「批准文案」】，concept A1 做了（`contrib/concept` `5c7f952`）；带条件的搜索没有找到解、又有分支被距离上限剪掉时印（目标、搜到的最大距离、被剪掉的分支里最小的距离都印实际的）：
      `concept_fact: the goal "comm_group (graded.comp T i)" has no solution up to distance 19. The nearest branch cut by this limit is at distance 21 (please try "concept_fact (distance: 21)")`
    - 没有请他准构建：手算的各行等 item rule 做进去时钉成测试；agent 列的四项可跑的在它的报告第 6 节。
  在十九个 session、C 区的测试、六段证明与例子库上逐个目标比对（每个变了的距离、条件、证得出与否，每个在默认上限下丢的目标）是他签之前看的。
  **比对做完了**【量第 14 节第 2 项的那个 Opus agent，作者 2026-12-06 11:00:47 UTC 准它为此在本机构建；`ai-artifacts/concept_B_prototype/port/b2gate/REPORT_leg3.md`；
  今天（一条 item rule 都没有）对照批了的做法（全都登记成 item rule，加上挪动过的条的存法）；只比结果、不计时；concept B2 对着调用的日志核过各类结果的个数与距离】：
  - **现有的材料几乎用不到这个决定。** 十九个 session、C 区的实例测试、二十九段证明连同库，共 3,258 次最外层的搜索：
    没有一次的结果是"经 item rule 到达一条、而规则的前提由一条留下条件的条目证出"，也没有一次读到挪动过的条的新存法。
    带真条件、又给 item rule 的前提的条目只有 17 条（12 条登记的规则、5 条证明里的 fact），全在单元测试里；例子库与六段证明里一条都没有。
    所以"现有的材料里没有丢"说明不了多少，证据是造出来的例子。
  - 现有的材料里：没有一次调用因为距离丢掉，没有一次的生效距离变了，留下的条件没有变（两次只是一个恒真的条件写法不同）；
    丢的 3 次都是第 11 节第 10 项（删掉登记过的规则，作者接受过的），把上限放到 101 也证不出，与距离无关；
    只有提出的目标数变了的 125 次，合计 4,390 变 4,654；撞目标上限的 4 次两边是同样的调用。
    证出的结果的生效距离：非 bench 的 981 次里 925 次是 0，最大是 9（一次，一串带条件的规则，不经 item rule）；bench 全是 0。
  - 造出来的例子（小组的测试在本机重跑，各行与小组的输出相同）：默认上限下丢的目标，今天的距离是 10、12、14、15、15、15、15、18、18，
    最小的是 10（一条规则有 5 个前提、都是同一个结构的 leaf 上的条，fact 是后代 concept 的：10 变 20）；写明更大的 `distance:` 都证得出。
  - 丢的时候没有提示【读代码，`contrib/concept` `9618164` 的 `concept_search.ML` 766：到了上限的那一支直接放下】：
    `concept_fact` 照证不出的目标失败，不说"写 `distance:` 试试"；今天到了上限的目标也是这样。
  - 顺带跑的：simp 拿着带前提的前提（`⋀i. i ∈ I ⟹ graded (G i)`、`H ⟹ graded T`、`H ⟹ twin U`）时，8 个目标两边都证出、距离都是 0，目标数 11 变 21；
    那种明显变慢的形状（一条规则由某个结构的条推出这个结构自己的 concept）在现有的 164 条登记的带前提的规则里没有（只查了 `[concept_intro]` 的规则）；
    挪动过的嵌套的条在带前提的条目上一次都没有出现（现有的材料与小组的测试里都没有）。
  小组的裁判建议接受，条件是比对里没有丢的目标、或只有他看过的几个；丢得多时的两条路是调大默认的 `concept_fact_max_leaps`（证不出的搜索会更长）或改回数法。
- 第 14 节第 10 项的设计里还只是论证、没有跑的：挪动过的嵌套的条（标记的前提是另一条）怎样存（至今没有一处出现）；
  带别的前提的条的那几种情形（那份计划 5.2 第 2 至第 5 种）；距离上限 100 与目标上限 10000 两头；挪动过的条的存法做进去之后交 fact 的代价。
  simp 的前提那一种只跑了一个小例子（上一条）。交 concept A1 评判的四问（要不要在留条件解出之后重新进入同一个目标、距离 0 上的并列、
  同一命题只提一次、沿 item rule 递归地闭合）它等量过之后答。
- 功能上的代价里作者签了的【2026-12-06 12:20:31 UTC，各答「接受」】：
  - 新数法之下并列的解会变，隔得近的单独胜出（第 11 节第 4 项"并列的解"一条；例：今天给 `Hq ∨ H`，之后只给 `Hq`）。
  - 目标变多：每一步前提没有在匹配时闭合的 item rule 多提 1 个目标，"放弃"来得早（第 11 节第 4 项"目标"一条，第 5 项与第 11 项也是这一种；
    现有的材料上合计 4,390 变 4,654）。
- 功能上的代价，作者还没有签收的：第 11 节第 3 项（并列的解的先后可以变，item rule 带来的那一份；问他的是"哪些解并列"，没有单问先后）、
  那份计划 5.3 第 8、9 项。现状【Fable agent 2026-12-10 受托核定，一个 Opus agent 复核；报告同上】，都是要告诉他的，不是新的损失：
  - 并列的解的先后（第 11 节第 3 项，那份计划 5.3 第 9 项）在他定过的规矩之内：2026-11-19 13:23:21 UTC，会话 concept A（今 concept A1）：
    「有多个最短方案时，你可以任意取一个，但此选取必须是稳定的…」【在转录里核过】。选取仍是稳定的【读 `bb9e52d`】：
    一个键下的条目按 `Thm.thm_ord` 排（`concept_reasoner.ML` 1209-1216），匹配时的 discharge 走按命题排好的缓存（1180-1207），不随合并的次序变。
    变的三样都仍取自并列的解：哪一个在前；留给用户的几个条件的先后；`concept_fact_max_solution_number` 截断时收进哪几个。
    它也在他 2026-12-10 16:59:38 说可以牺牲的"实例化顺序/结果等"之内。"只搜一次"带来的先后已照同一条规矩办过
    （`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 6 节第 18 项、第 7 节第 25 项）。
  - 那份计划 5.3 第 8 项（多提 1 个目标）属于他 2026-12-06 12:20:31 UTC 签的"目标变多"那一类，但那一项当时没有算在内
    （concept B2 12:37:54 告诉过他）：带目标的一步在 `concept_fact_max_search_distance` 上被截，目标上限也来得早一点；
    只在上限边上少东西，同上面"可以牺牲的"第一类。
  - 那份计划第 7 节第 9 项不在这里：它不属于那两类，不接受，要设计掉（见那份计划）。
- 快的那一步对 item rule 打的标记成立，是论证的（带断言的运行只跑过视图的标记）；测试里的带断言的运行要覆盖它。
- 导入（E 区）留给 concept E 的三件（副本也少导出被跳过的条；映射过的视图上的 item rule；后向时副本要不要带着声明时存的集合）：
  concept E 2026-12-10 都查过，导入的代码不用改，副本不用带那个集合；item rule 不是导入的表里的行，导入不复制它
  【concept E 读 `4286013` 并在 cslh19 上跑探针；不是作者的决定；`CONCEPT_E_IMPORT_PLAN.md` 1330-1341 行一带】。
- `concept_instance` 第一阶段对实际的实例改变多少（第 14 节第 7 项）：C 区的 232 段与 E5 相同；`ucg` 这种例子整条留下，照作者原来的设计不改。
- 沿 item rule 递归地闭合前提（第 5 节"管不到的"）：它照闸自己的归纳走，前提的结构项是结论的结构项的真子项，所以会停；没有量。
  第 3 步加了一段这样的证明；这一类的代价量出来报作者，要省它时，作为一个选项交 concept A1 评判、再报作者。
