# concept：把激活列表里不带标记的条登记成 item rule（单独的计划）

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
  列表里有已登记的规则推得回来的那些条是带标记的，闸在激活时跳过它们；其余是不带标记的，今天每次激活都化成 selector-normalized form、存下。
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

激活列表里的一条有自己的 item rule，当且仅当下面五个条件都成立（第 5 个要不要，量过之后定）：
1. 没有一条在声明时登记的规则给它打标记（第 4 节的定义）。
2. 它只有一个前提 `C ?S`（`concept_reasoner.ML` 的 `direct`）。
3. 它的 concept 不是谓词 `concept`。
4. 结构项 `u` 的头不是 schematic 变量，且 `?S` 出现在 `u` 里。
5. 它里面没有实例常量（`mentions_instance`）【这个条件：两种都做出来、公允地量过之后由作者定，第 14 节第 2 项】。

逐类：
- 部分：`comm_group (twin.a ?S)`、`field (dec.d0 ?S)` 有；`twin` 2 条，`quint` 5 条，`dec` 10 条。
- 带下标的 leaf 上的条（leaf 对每个下标给出一个结构项，如 `graded.comp ?S ?i`；不是术语表里的 family）：`comm_group (graded.comp ?S ?i)` 有。
- 部分上的普通函数：`group (f (twin.a ?S))` 有，键是 `f`。
- 加强继承来的部分的 refinement（如 `ordered_ring ?S ⟹ ordered_group (ring.add ?S)`）有，键是那个部分的视图（代价见第 12 节）。
- 后代的条、嵌套部分的条（`twinr` 的 `comm_group (twin.a ?S)`，`quad` 的 `field (dec.d0 (quad.p ?S))`）没有自己的：`twin`、`dec` 的 item rule 给它们打标记。
- 结构项的头是 schematic 变量的：没有（表不收这种键，今天也不存）。
- 结构项里没有 `?S` 的（如 `zfn ?S ⟹ cring int.ring`）：没有，每次激活照今天存下。
- 谓词 `concept` 的：没有（闸从不跳过这种条，规则省不了什么）。
- 里面有实例常量的：登记成 item rule，与照今天存下，两种都做出来、公允地量过之后由作者定（第 14 节第 2 项）。
- 带别的前提的：本计划里没有，照今天；把它们也纳入的设计在 `CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md`（第 14 节第 3 项）。

## 3. item rule

- **陈述**：列表导出的那一条的定理，如 `twin ?S ⟹ comm_group (twin.a ?S)`。不起名字【作者 2026-12-02 03:30:19 UTC：「不需要」】。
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
- **安全标记**：照声明时的判断【作者 2026-11-20 批；搜索计划 5.4】：`u S` 沿视图预设的 fact 沿 parent 边给出 `C S` 时系统标安全，否则不安全；
  算法与 `safety_on_views` 的第一种判断相同（`Concept_Package.presupposed`、`gives_along_parent_edges`）。
  所以 `twin.a`、`dec.di` 上的是系统标安全的，`graded.comp`、`f (…)` 上的是不安全的。
  - 代价：视图上的条，这一步不留条件、前提的距离保持，leap 用不上。leaf 与函数上的条，只在前提要作为目标提出、下面又有留条件的一步时多 1（fact 带前提时）。
- **位置**：与这个 concept 的视图的规则相同，是 concept 声明的位置（`Name_Space.the_entry_pos (Sign.const_space thy) name`）【concept B1 的评判 1.4；
  "The following rules may loop" 那几行要靠它印 `⌂`，作者 2026-12-05 04:37:41 UTC 在会话 concept A1 里批了那几行，位置由 concept A1 定】。
- **补全**：在 `rewrites` 等式处与别的 theory 条目一样补全（入口计划 2.5）。
  补全不取代实例上被挪动的条的存下：视图的来源、节点的等式、映射的 leaf 也会挪动它们，而这些都不是 `rewrites` 等式；补全带着前提 `C c`，存下的被挪动的条不带。

## 4. 标记与闸：一个定义

- **定义**：激活列表里只带前提 `C ?S` 的一条带标记，当且仅当两个条件都成立：
  - 有一条声明时登记的规则字面上以它为结论：视图的规则、跨 major parent 视图的 header 规则，或任一个 concept 的 item rule；
  - 这条规则的前提 `E w` 由 `C ?S`、或由列表里另一条只带前提 `C ?S` 的，经 `concept_entailment` 给出。
  它是 reasoner 计划第 7 节已定的打标记规则（连同那处收紧），只多了"item rule 也算"【偏离，要作者定：第 14 节第 5 项】。
- **读别的 concept 的 item rule**：`concluded` 对 `C` 与列表里每一条只带前提 `C ?S` 的条的 concept `X`，读 `X` 及其各祖先的 item rule（从它们的激活列表里取）。
  所以 `twinr` 的条由 `twin` 的 item rule 打标记（前提由 `twinr ?S` 给出），`quad` 的 `field (dec.d0 (quad.p ?S))` 由 `dec` 的打标记
  （前提由列表里 `dec (quad.p ?S)` 那一条给出）。
- **记录**：标记记 `{over, premise, by_item_rule}`，列表里的每一条多一个 `own: bool`（它自己的 item rule 登记了）。
  - `over` 是这条规则在它前提的结构项上搭出的结构项，存成抽象：视图的标记是 `λx. V x`，`graded` 的是 `λx. graded.comp x ?i`。
    用 `Concept_Type.app` 套上（它照要套的 term 的类型匹配抽象的定义域类型）。
    `app` 的约定要守两条【concept A1 的评判第 7 节；方案评审 R2: I-5】：
    `over` 存的时候类型变量是 `TFree`，项变量（如 `?i`）仍是 schematic：在 header 的上下文里搭，或在导出的规则 `zero_var_indexes` 之后用 `Logic.unvarify_types_global`
    （不用 `Logic.unvarify_global`：它把 `?i` 也变成固定变量，之后 `app over u` 永远不等于化成 selector-normalized form 之后的结构项）；
    套之前把 `over` 里的项变量与要套的项里的分开（`Logic.incr_indexes`，按那个项的 `maxidx + 1`），否则两个不同的 `?i` 会并成一个，只比较到变量名为止时也一样。
    给出前提的那一条带着别的前提时，要按它的整个命题抬，不只按那个项：`CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md` 4.2。
    `Concept_Type.app` 今天不在类型层的签名里，要导出：这是 concept A1 的文件的一处改动。
  - 几条规则都合格时取 `over` 里常量层数最少的那条（"视图最少"的推广）。
- **闸照已定的，实质不变**（reasoner 计划第 7 节"还没有定的"第 2 项；已提交，`contrib/concept` `9a279bc`）：
  - 快的那一步：结构项的骨架是变量、由它做出的东西不随上下文变、别的条目不在里面时，跳过列表里每一条带标记、没有实例常量、不是 `concept` 的。
    它的论证对 item rule 打的标记同样成立（列表是在变量上算的；一条自己的 item rule 就是这一条）【论证的】。所以 `twin h`、`dec D`、`graded Gr` 上每一条都跳过，leaf 上的也跳过。
  - 预测：在给出前提的那一条已记下的 form `u` 上，`app over u` 里 `u` 之外每个有常量头的子项（含旁边的参数，洞出现几次各看）都问 `may_rewrite_at_head`，
    都答否才跳过；只沿一串视图走不够（提交了的 `quiet` 就是一串，要改）。leaf 答"可能"，所以骨架不是变量时 leaf 上的条化成 form。
  - 已批的第一条条件（激活列表里的一条与 `t` 里都没有实例常量）说了两件事，都由作者自己定（reasoner 计划第 7 节第 6 项）：
    "激活列表里的一条本身写着实例常量就不跳过"他定了只对快的那一步留着、对闸放开（15:04:47 UTC）；
    说 `t` 的那一件他定了去掉（16:18:37 UTC）。两处都会在造出来的例子里丢一条 fact，他接受了，闸不收窄（2026-12-06 02:44:21 UTC「赞同接受」）。
    最终候选 `port/concept.gate_final` 在第二次评审；提交之后本条照改。
    放开之后，标记来自 item rule 时 `over` 里可以有实例常量。预测在那里怎样问，原型的评审答了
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
- **它改的计数**：`concept_fact_goal_limit` 的定义不变，仍数一次调用提出的目标；被闭合的前提不再提出，所以同样的证明数到的少，"gave up after searching N goals"来得晚，
  测试里钉的计数要改，今天的搜索也一样【第 14 节第 1 项，作者 2026-12-05 11:30:19 UTC 批了】。
- **距离上限**（`concept_search.ML` 765，`cc6eb7e`）：内核不在 `steps + dist` 到了上限处推带目标前提的步，不带目标前提的步照推；闭合之后的步正是这种，与今天存下的条目给的步相同。
  所以搜索不会更深；在上限边上能找到今天被截掉的解，只多不少；默认上限 100 时罕见【concept A1 读代码】。它归在第 14 节第 1 项里，不另问。

## 6. 实例化目标的 schematic variables

- **问题**：今天存下的条（如 `comm_group (twin.a T)`）是上下文的 concept fact，所以目标 `comm_group ?G` 得到 `?G := twin.a T`；这些条不再存下，这个实例化就没了。
- **暂定后向，量过之后定**：两种做法，经一个 Opus 小组讨论、量过之后定【作者 2026-12-05 06:46:41 UTC 交 concept B2 自定，"能用实际测量说话当然是好的"；
  小组 `ai-artifacts/concept_item_rules_instantiation_team_2026-12-05/`（两份分析、各一份攻击、`verdict.md`）】。照"一般情况下后向优先，前向要有充分的理由"（入口计划 3.5），
  小组推荐后向（下面第二种，照它修过的样子）；concept B2 暂定取它。第 13 节第 3 步把两种都做出来，第 4 步照小组写的测量量两种；
  量到的数连同 concept B2 的建议报作者，由他定（他 2026-12-05 11:12:05 UTC 定不设死门槛：「无论如何最后都是要报告我让我决策的」）；两种差不多时建议后向。
  测量的写法（四份拷贝 R、N、I、E，六组 M1 至 M6，判定的门槛）在小组 `verdict.md` 第 3、4 节。
  - **前向，放进上下文的 concept fact**（方案评审的裁判建议，concept B1 同意）：激活跳过有 item rule 的一条时，照今天存下的条到达的地方，
    用 `add_context_fact` 把它放进上下文的 concept fact：快的那一步跳过的，命题是这一条在 `t` 上的实例；预测跳过的，在记下的 selector-normalized form `u` 上取 `X (app over u)`；
    化成 form 的带它的 form；定理都等第一次用到时才造。收进来、mask、次序、第一次到达、simp 前提的缓存，都由今天的代码管，
    候选与次序与今天相同（base 事实除外，见下）。
    代价：每次激活、每一条这样的一次代入、一次插入，正落在快的那一步省下的那条路上（concept B1 提醒：第 4 步量交 fact 对测量用的拷贝的 2.1 毫秒）；
    `add_context_fact` 多一个定理晚造的变体，`concept_fact.ML` 先读命题、`could_unify` 之后才取定理；
    `merge_context_rows` 今天用 `Thm.eq_thm` 比较，定理晚造时改按（命题，假设）比较：同一命题在不同 mask 下的几种写法带的假设不同，
    只按命题比会把它们并成一条，留下的那条的 mask 以后不成立、丢掉的那条成立时，fact 就丢了（小组 `verdict.md` 第 3 节的拷贝 I）。
  - **后向，目标来时展开**（小组修过的样子，暂定取它）：激活跳过列表里的条时什么都不做。读第三个来源（上下文的 concept fact）时，
    `context_facts` 收一条 fact `D t`，条件是目标的 concept `C` 在 `concepts_given D` 里，
    或在 `D` 的列表里标记来自 item rule 的那些条（`by_item_rule`，本 concept 的与别的 concept 的，如 `twinr` 的条由 `twin` 的 item rule 打标记）
    能到的 concept 的集合里（这个集合与每个 (`D`, `C`) 的条的清单在声明 `D` 时算好、随激活列表存着；entailment 只在声明时写，所以不会过时）。
    对收进来的每条 fact（新的在前、mask 成立），在"激活可能跳过过列表里的条"的地方
    （`t` 的骨架是变量，或 `t` 里没有实例常量；这个判断定义一次，激活与展开共用），把这些条里 concept 能到 `C` 的在 fact 的 form 的结构项上实例化，
    照列表的反序放在这条 fact 之前；已经有可用的行的命题不重复给；每一条的定理在 `could_unify` 之后才造。
    fact 自己的那次沿 parent 边的走只在 `C` 在 `concepts_given D` 里时走。
    化成 form、规则够得着而不存的有 item rule 的条，激活照今天用 `add_context_fact` 带着 form 放进去（只在化成 form 的那条路上）。
    与今天的差别（小组列的，都很少见）：同一次遍历的一轮里几条 fact 的次序；`twin T` 之后又陈述 `comm_group (twin.a T)` 时新的在前；
    挪动过的条在少数形状下多给一个没挪动的写法；theory 里已有的 fact 交给包时也给出列表里的条（今天不给）；补强给的 base 事实（见下）。
    其中"新的在前"与"theory 里已有的 fact 也算来源"是向已批的规矩靠拢（实例化 schematic variables 的设计 3.4、3.5）。
    这几处差别列在第 11 节第 12 项。
  - 不取的：每次激活记一条记录、用时展开：它会丢候选【方案评审】。
- **两种做法共有的一处**：补强给出的 base 事实（`has_base_fact`；罕见：major 视图之下头上是常量而不是视图的结构项），照上面写的两种做法都丢。
  要么补上，要么把"与今天相同"收窄成不含它们（小组 `verdict.md` 第 5 节）；concept B2 做第 3 步时定，有没有库里的 concept 碰到它也在那时查。
- 放进上下文的 concept fact 不算"存下"，不进第 7 节的计数。
- **只有不带别的前提的条参与实例化**【作者 2026-12-06 03:09:48 UTC 接受；`CONCEPT_ITEM_RULES_FURTHER_PREMISES_PLAN.md` 5.4 与第 7 节第 4 项】，两种做法都适用。
  今天带前提的定理本来就不进上下文的 concept fact（`add_context_fact`），所以候选与今天相同。
  后向的做法里，它收窄声明时算好、随列表存着的那个 concept 的集合；前向的做法里，定理晚造的那个变体先读命题，要在代入之前跳过这些条。

## 7. 计数

- 照作者今天定的【2026-12-05 04:26:44 UTC：「赞同计数改成"1 加真正化成形式或存下的项数"，两个默认值不动」；结束计划第 2 节；
  默认值 13:49:33 UTC 改成 100 与 50，结束计划第 4 节】：
  一条 concept fact 数 1，加这次激活真正化成 selector-normalized form 或存下的条数；跳过的条不数。
- 有了 item rule，变量上的 `dec D` 数 1（今天数 41）；测量用的很宽的 concept `quadrel`、`octrel` 数得少得多，今天被上限拦下的几例在新数法下可能不再被拦下【论证的】。
- 新数法是 concept B1 的一次单独的改动，排在闸之后；本设计的测量在它之后做，用的是新数法。

## 8. 向前用的规则

- 提交了的代码里什么都不变：extraction rule 不能以 concept fact 为前提，只在关系节点上用。
- 向前用的引理（没有提交，入口计划 3.5）：被跳过的条不做向前的工作，与带标记的条已定的做法相同（入口计划 3.5，concept B1 定不为向前用的规则放松闸）。
  登记 item rule 时不拆它的结论（第 3 节），所以这些引理在被跳过的条上的 concept fact 产物没有地方做出来；此前的设计靠登记时拆开做一次、带变量。
  关系的产物不在手上，与带标记的条相同。
  **这些 concept fact 产物要有**【作者 2026-12-06 05:20:48 UTC 在会话 concept B1 里「好，赞同」：闸照旧跳过，声明时的补全是向前用的规则的硬要求，
  两样一起做出来；他的原则，04:52:37 UTC：「功能是要有的」；入口计划 3.5"一次激活里"】。item rule 是声明时登记的 concept intro rule，所以同一条要求管到它：
  向前用的引理对得上一条 item rule 的结论时，它的 concept fact 产物要在声明时做成规则存下
  （引理声明在 concept 之后时由补全做，在之前时在登记 item rule 时做）。怎样做没有设计，与 concept B1 的补全一起设计：第 15 节。

## 9. 每条 fact 进来的路

假设（在上下文里，或登记后由 simp 拆）、simp 收的前提（带 mask）、`using`、`concept_fact` 目标的前提、声明的实例（结构项里有实例常量，所以列表里的条都化成 selector-normalized form、挪动了的存下）、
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

没有新的文字。行为上的变化，每条单独可定（第 14 节列出要作者定的）：
1. 数到的目标变少（第 5 节），所以"放弃"来得晚；数到的激活计数变少（第 7 节）。
2. trace 与推导里出现 item rule；被闭合的前提不再是目标。
3. 并列的方案的先后可以变。
4. fact 带前提时：目标多（每条以前提为前提的步一个）；leaf 与函数上的条多 1 个 leap；后代的带前提的 fact 上多 concept 距离。
5. 写成没挪动样子的实例上的条（`comm_group (twin.a (pair G K))`），`twin (pair G K)` 不在手上时多 1 个目标（今天 2 个，之后 3 个）【concept B1 的评判第 3 节第 3 项】。
6. `concept_instance` 第一阶段：一条义务有规则用得上时原样留给第二阶段（`concept_instance.ML` 约 917-924）；item rule 让 `comm_group (twin.a w)` 这类义务有规则用得上，
   第二阶段证不出 `twin w` 时，用户拿到的是这条原样的目标，而不是 `comm_group` 的各条公理。这是作者 2026-11-20 03:53 UTC 定的做法用到更多规则上
   （`CONCEPT_C_INSTANCE_PLAN.md` 约 257 行）【方案评审 R1: I-3、R2: I-6；作者接受了：第 14 节第 7 项】。
7. `C t` 证得出、但从没交给包时，目标证得出了（今天证不出）。
8. `activation_list` 打印的标记换了样子。
9. 声明 concept 时多登记若干条条目。登记 item rule 时不拆它的结论（第 3 节），所以不多一次遍历，也不多印循环或撞上限的 warning。
10. 删掉一条登记过的规则，它的 fact 激活时被跳过的条也跟着证不出：`lemma t0 [concept_intro]: "twin T0"` 之后 `declare t0 [concept_intro del]`，
    今天 `comm_group (twin.a T0)` 仍证得出（登记时存下了），之后证不出（登记时被跳过、没有存下，item rule 的前提 `twin T0` 已删）。
    带标记的条今天已经这样（入口计划"给出的东西只指激活真正存下的条目"）【方案评审 R2: I-2；要作者定：第 14 节第 6 项】。
11. 前提只经另一条 item rule 才得到的目标（第 5 节"管不到的"）：目标多 1 个，并且每条带着那个前提的步各提一次【方案评审 R2: I-3】。
12. 实例化目标的 schematic variables：取后向（第 6 节暂定的）时，候选与今天有第 6 节列的几处差别（都很少见）；取前向时只差 base 事实那一处。
    它们作为情况报给作者，连同第 13 节第 4 步量到的 M6 的数；只在 M6 里有实际的证明因此变了时，才作为要他定的一项【小组 `verdict.md` 第 4 节】。

## 12. 代价（数）与要量的

- **每交一条 fact**：变量的骨架上，快的那一步把整张列表一次跳过（0.004 至 0.007 毫秒），不化成 selector-normalized form；
  头上是视图的结构项上每层一次 `may_rewrite_at_head`，leaf 上化成 form；实例上照今天，少存没挪动的条。
  第 6 节的两种做法在这上面另加：
  - 前向：被跳过的有 item rule 的条，每条一次代入、一次插入。
  - 后向：跳过的那条路上什么都不加；化成 form、规则够得着的有 item rule 的条，每条一次 `add_context_fact`（那一条本来就化成了 form）。
    代价挪到读第三个来源（上下文的 concept fact）时：每条收进来的 fact 一次查声明时存的集合、一次 `dest_head` 与实例常量的检查、一次类型匹配；
    每一条相关的一次代入、一次查找；之后是今天存下的条也会走的那几次沿 parent 边的走（小组 `verdict.md` 2.1）。
  六段证明：化成 form 的条 34 变 0、存下的 34 变 0；交 fact 约 4.3 变 2.1 毫秒是测量用的拷贝的数（那里不往上下文里放），第 6 节的做法定了之后重量。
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
4. 量（第 12 节）；第 6 节照小组 `verdict.md` 第 3 节量 R、N、I、E 四份拷贝。量到的数连同建议报作者，由他定第 6 节与第 15 节的选项。
   第 3 步与第 4 步一次提交，提交里只有定下的那种做法。

测试（每条写明它要抓到的变异；设计小组定稿第 5 节那份测试表已过时，以这里为准）：
1. 登记：每个 concept 登记了哪些 item rule；`entry_sources` 只有 `given`、没有 `Rule`；位置是 concept 声明处；安全标记是声明时的判断给的
   （`twin.a` 上系统标安全，`graded.comp` 上不安全）。变异：来源写成 `Rule`、位置取 `Position.none`。
   表里没有拆 item rule 的结论得来的条目（第 3 节；每条 item rule 只有它自己的条目与它的 base 事实条目）。变异：登记时也调 `activation_entries`。
2. 第 2 节逐类：部分、带下标的 leaf、函数、refinement 有；后代、嵌套、schematic 头、没有 `?S`、`concept`、带别的前提的没有；带实例常量的照第 14 节第 2 项定下的。
   变异：去掉各条件中任一条。
3. 别的 concept 的 item rule 打的标记：`twinr`、`quad` 的条带标记、自己不登记。变异：`concluded` 不读别的 concept 的 item rule。
4. 交 fact 时跳过、化成 selector-normalized form、存下各是哪些条：变量、视图在头上、实例（`twin (pair G K)`）、header `where`（`cfn (zfn.q z)`）、带下标的 leaf、`rewrites`；
   不在骨架是变量的地方的、带下标的 leaf 上的条（`over` 带 `?i` 的那一种）；两层带下标的 leaf（记下的 form `u` 自己带与 `over` 里同名的 schematic 变量）。
   变异：`over` 用 `Logic.unvarify_global`、套之前不重新编号（后者只在两层带下标的 leaf 上看得出）。
5. 证得出的目标：与今天相同，第 11 节列的变化之外；第 11 节的每一条变化各有一条测试钉住它的新样子。
6. 实例化目标的 schematic variables（第 6 节定下的那种做法）：候选与次序与今天相同，第 6 节列的差别之外，每条差别各一条测试钉住它的新样子；
   小组 `verdict.md` 第 3 节 M6 的第 1 至 11 例；手上的 fact 正反两种交错次序各一遍；`comm_monoid ?M`；
   带 mask 的 simp 前提，合并过的 simp 前提缓存；没有实例常量的结构项上、给出前提的那一条被挪动的情形；实例上化成 form、规则够得着而不存的条。
7. discharge at the match：字面、refinement、嵌套、带量词的 fact、theory 里的 fact 闭合；带前提的 fact、目标外面临时假设下来的前提、只经 item rule 才得到的前提不闭合；
   trace 开着时不印搜索没提出的目标。变异：不查 mask。
   走不受限的路给出的 concept 与步数相同、只是慢，输出抓不到它：钉住一个走过的节点数，或在第 2 步的计时里用手上有 `quad`、`oct` fact 的证明看出来。
8. 计数照新数法：`dec D` 数 1；`quadrel`、`octrel` 拦不拦照量到的钉住。
9. 删除：`[concept_intro del]` 对陈述 item rule 的定理（如 `twin.ta`）报 `Not a declared concept_intro rule:`、什么都不删；
   `t0 [concept_intro]` 之后 `del t0`（第 11 节第 10 项）；照第 14 节第 4 项（作者批了），删视图规则的命题同样报这一句、`mon (grp.mon G)` 由 `grp G` 照样证得出。
10. `concept_instance` 第一阶段：C 区实例的各套测试上，比较第二阶段留下的义务与今天的。
11. 前提经另一条 item rule 才得到的一段证明（第 12 节）。
12. 带断言的运行：十二组测试里每跳过一条就老实化一遍核对，覆盖 item rule 打的标记，用新数法再跑一遍。
13. 合并（第 10 节）：theory 的菱形里 `twin.a` 上只有一条条目，`sources_agree` 成立。变异：合并时不跳过共同祖先的条目。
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
   - 闸的第一条条件让这类条每次激活都化成 selector-normalized form，所以登记成规则省下的是存下，以及存下时补强添的条目（实例给出的 `group (units …)`）
     与它触发的补充激活（`group` 的列表在 `units …` 上）；这些今天都是前向的工作【读代码，`strengthen`、`store`】。
   - 规则挂在构造常量上，关于 `units …` 的目标都会试它，前提多半不成立【论证的，没有量】。
   - 不存下之后，搜索能不能拿到今天由补强添的条目与补充激活给出的东西，没有核查。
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
       （2026-12-05 15:04:47 UTC，reasoner 计划第 7 节第 6 项；原型在评审，没有提交）。在放开的闸之下，这类条有了自己的 item rule 就有标记，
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
     匹配时闭合（已提交，`fdc864b`）；放开的闸（作者 2026-12-06 02:44:21 UTC 接受，候选 `port/concept.gate_final` 在评审），那里登记成规则才省得下化成 form。
     **构建准许了**【作者 2026-12-06 03:13:48 UTC「同意」，答的是"准许在闸的候选提交之后，由一个 Opus agent 构建、把这一项重量一遍吗？"】：
     只这一次测量、只那一个 agent，在闸的候选提交之后做。带别的前提又提到实例常量的条跟着这一项走（那份计划第 7 节第 3 项）。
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
   带别的前提的条登记成的规则也算可用的规则【作者 2026-12-06 03:09:48 UTC「赞同三件都接受」；那份计划第 7 节第 4 项】。

可取可舍的选项（concept B2 都建议不取）：
8. 所有 item rule 都系统标安全：带前提的 fact 上 leaf 与函数的条保持今天的生效距离；偏离 2026-11-20 批的声明时的判断。
9. concept A1 的"一次搜索一张表，同一命题只提一次"：去掉 fact 带前提时剩下的多出的目标；但把目标上限的定义改成"提出的不同的目标"，
   已批文字里的数的意思与每个钉住的计数都变，而闭合之后剩下的这一点没有量出要紧。concept A1 也建议现在不取，留作以后带测量的选项。
10. 闸只在不带前提的 fact 上跳过 item rule 打标记的条：那里保持今天的目标与 leap，代价是多做向前的工作、`fate_of` 里快的那一步之前多一个条件。
    不取的理由与第 9 项相同：它为一个没有量出要紧的剩余加机制，而且是往前向挪（入口计划 3.5 的原则）。

## 15. 没有定的

- 第 6 节的做法：暂定后向；第 13 节第 4 步照小组的测量量过两种之后，带着数与建议报作者定。base 事实那一处，concept B2 做第 3 步时定（第 6 节）。
- 向前用的引理在被跳过的条上的 concept fact 产物（第 8 节）：登记 item rule 时不拆它的结论之后，这些产物没有地方做出来。
  要不要已经定了：要（作者 2026-12-06，第 8 节）。没有定的是怎样做：登记 item rule 时与补全时各在哪里做、带着变量存成什么、代价多少。
  这个功能没有提交（入口计划 3.5）；到做它的时候与 concept B1 的补全一起设计，代价和收益报作者。
- 第 14 节各项的状态：
  - 第 1 项作者批了（2026-12-05 11:30:19 UTC）；第 4 项作者批了（12:28:18 UTC）；第 5 项作者没意见、验证通过了；第 6 项作者确认了（13:49:33 UTC）。
  - 第 2 项：作者倾向统一登记成 item rule（14:45:23 UTC）；在"登记时不拆"（第 3 节，定了）之下重量过了，数字报了作者，等他定。
  - 第 3 项定了，单独设计（14:18:26 UTC）。第 7 项作者接受了（16:18:14 UTC）。
  - 第 8 至 10 项是可取可舍的选项，不偏离已批的规矩；concept B2 建议不取，量出要紧时再提。
- 快的那一步对 item rule 打的标记成立，是论证的（带断言的运行只跑过视图的标记）；测试里的带断言的运行要覆盖它。
- 导入（E 区）：`CONCEPT_E_IMPORT_PLAN.md` 约 600 行在等 B 区定激活怎样做。本计划定了之后告诉 concept E 三件事：
  item rule 之下导入的副本也少导出被跳过的条；映射过的视图上的 item rule（设计小组定稿 7.7）；
  第 6 节取后向时，导入的副本要不要带着声明时存的那个集合（小组 `verdict.md` 第 5 节，没有查过）。
- `concept_instance` 第一阶段对实际的实例改变多少（第 14 节第 7 项）：第 3 步比较之后才知道。
- 沿 item rule 递归地闭合前提（第 5 节"管不到的"）：它照闸自己的归纳走，前提的结构项是结论的结构项的真子项，所以会停；没有量。
  第 3 步加了一段这样的证明；这一类的代价量出来报作者，要省它时，作为一个选项交 concept A1 评判、再报作者。
