# concept：激活列表里不带标记的项登记成 item rule（单独的计划）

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
- **激活列表、带标记的项、不带标记的项、闸、预测、快的那一步**：照 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节。
  一句话：声明 concept `C` 时，包算好"`C ?S` 带出哪些 fact"的一张列表；一条 `C t` 交给包时，包把列表代进 `t`、化成形式、存进表，这叫激活。
  列表里有已登记的规则推得回来的项是带标记的，闸在激活时跳过它们；其余是不带标记的，今天每次激活都化成形式、存下。
- **item rule**：一个项的定理 `C ?S ⟹ D (u ?S)`，在声明 `C` 时登记进 intro table 的 theory 部分，当作倒着用的规则。
- **fact in hand**：intro table 里一条不带前提的条目（上下文部分里它的 mask 成立时，或在 theory 部分里）。
- **discharge at the match**：搜索用一条规则时，它的一条 concept 前提若由一条 fact in hand 沿 parent 边给出，就在匹配这条规则时当场用那条 fact 的定理闭合，
  不作为目标提出（第 5 节）。
- 搜索的词（leap、生效距离、concept 距离、不留条件的方案）照 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 0 节；
  叶子（leaf，record 里的一项数据）照 `CONCEPT_PLAN_INDEX.md` 的术语表。

## 1. 本质与作者的决定

**本质**：一个不带标记的项只取决于 concept，不取决于交进来的 fact `C t` 里的 `t`；把它在声明 concept 时登记成一条倒着用的规则，激活时就不必每次化成形式、存下。
只带前提 `C ?S`、能写成规则的每个项都由一条声明时登记的倒着用的规则够得着（视图的规则、header 规则或 item rule），"带标记"只剩一种定义，闸是唯一的判断；
写不成规则或不该写成规则的几类项（第 2 节）照今天。

**作者的决定**【2026-12-05 02:39:42 UTC，在会话 concept B2 里，对"不带标记的项：每次激活时存下，还是声明时登记成一条倒着用的规则"：
「这是非常好的优化！激活本质上是一种前向规则。我们一直在讨论滥用 concept extraction 的问题。而这里的优化不久能减少前向规则吗！我认为一定要做的。
但具体如何做，你可以先研究（相对建议 run an Opus agent team）单独写成计划，走方案评审，然后实施」；
括号里是他 02:41:55 UTC 改过的说法，原话是「如有必要 run an Opus agent team」】。
- 做不做已定；怎样做是本文件。次序：本文件，方案评审，再实现。
- 此前量到的（`port/forward2/REPORT.md`，测量用的拷贝，item rule 登记成不安全的、搜索不改）：交 fact 快一倍（六段证明合计 4.3 变 2.1 毫秒），
  搜索提出的目标多到 1.9 倍（403 变 758），fact 在上下文里的整段证明慢 5% 到 6%。
- 多出的目标是什么（跑过，`port/items_goals_probe/REPORT.md`）：全是 item rule 的前提 `C t`，在一次搜索里每用一条以它为前提的规则就提出一次；
  证明不重复（内核的表里有），重复的是计数、化成形式与算键。换成系统标安全的标记一个都不少。
- 所以本设计的第一个目标是让搜索不把省下的时间花回去：第 5 节的 discharge at the match 让这些前提不再作为目标提出。

## 2. 哪些项有 item rule

一个项有自己的 item rule，当且仅当五条都成立：
1. 没有一条在声明时登记的规则给它打标记（第 4 节的定义）。
2. 它只有一个前提 `C ?S`（`concept_reasoner.ML` 的 `direct`）。
3. 它的 concept 不是谓词 `concept`。
4. 结构项 `u` 的头不是 schematic 变量，且 `?S` 出现在 `u` 里。
5. 项里没有实例常量（`mentions_instance`）。

逐类：
- 部分：`comm_group (twin.a ?S)`、`field (dec.d0 ?S)` 有；`twin` 2 条，`quint` 5 条，`dec` 10 条。
- named leaf 上的 family：`comm_group (graded.comp ?S ?i)` 有。
- 部分上的普通函数：`group (f (twin.a ?S))` 有，键是 `f`。
- 加强继承来的部分的 refinement（如 `ordered_ring ?S ⟹ ordered_group (ring.add ?S)`）有，键是那个部分的视图（代价见第 12 节）。
- 后代的项、嵌套部分的项（`twinr` 的 `comm_group (twin.a ?S)`，`quad` 的 `field (dec.d0 (quad.p ?S))`）没有自己的：`twin`、`dec` 的 item rule 给它们打标记。
- 结构项的头是 schematic 变量的：没有（表不收这种键，今天也不存）。
- 结构项里没有 `?S` 的（如 `zfn ?S ⟹ cring int.ring`）：没有，每次激活照今天存下。
- 谓词 `concept` 的：没有（闸从不跳过这种项，规则省不了什么）。
- 项里有实例常量的：没有，照今天每次激活化成形式、存下【偏离，要作者定：第 14 节第 2 项】。
- 带别的前提的：没有，照今天【偏离，要作者定：第 14 节第 3 项】。

## 3. item rule

- **陈述**：列表导出的那个项的定理，如 `twin ?S ⟹ comm_group (twin.a ?S)`。不起名字【作者 2026-12-02 03:30:19 UTC：「不需要」】。
- **存在哪里**：intro table 的 theory 部分，键是 `u` 的头（`twin.a`、`dec.d0`、`graded.comp`、`f`）。
- **谁写**：`declare_activation` 自己，在算完列表与标记之后，经一次 `register_theory`。所以"这一项由自己的 item rule 打标记"与"这条规则在表里"在同一步里写下。
  - 条目来自 `rule_entries`，它多一个参数：规则自己那几条条目的来源。今天的调用者都传 `Rule (rule_prop th)`。
  - 这几条条目是规则经 `own_entries` 补强后的样子，加上把规则拆开给出的（`activation_entries`）。
- **来源**：`Given`（拆开时给出的那一种），`[concept_intro del]` 删不掉它；对陈述它的定理写 `del` 时照今天报 `Not a declared concept_intro rule:`。
  理由：标记在声明时定下、以后不改；标记所靠的规则若能被删，闸会接着跳过再也没有规则够得着的项。
  视图的规则、跨 major parent 视图的 header 规则今天的来源是 `Rule`，可以删，同样的毛病今天就有：要不要一并改成 `Given`，要作者定（第 14 节第 4 项）。
- **安全标记**：照声明时的判断【作者 2026-11-20 批；搜索计划 5.4】：`u S` 沿视图预设的 fact 沿 parent 边给出 `C S` 时系统标安全，否则不安全；
  算法与 `safety_on_views` 的第一种判断相同（`Concept_Package.presupposed`、`gives_along_parent_edges`）。
  所以 `twin.a`、`dec.di` 上的是系统标安全的，`graded.comp`、`f (…)` 上的是不安全的。
  - 代价：视图上的项，这一步不留条件、前提的距离保持，leap 用不上。leaf 与函数上的项，只在前提要作为目标提出、下面又有留条件的一步时多 1（fact 带前提时）。
- **位置**：与这个 concept 的视图的规则相同，是 concept 声明的位置（`Name_Space.the_entry_pos (Sign.const_space thy) name`）【concept B1 的评判 1.4；
  "The following rules may loop" 那几行要靠它印 `⌂`，作者 2026-12-05 04:37:41 UTC 在会话 concept A1 里批了那几行，位置由 concept A1 定】。
- **补全**：在 `rewrites` 等式处与别的 theory 条目一样补全（入口计划 2.5）。
  补全不取代实例上被挪动的项的存下：视图的来源、节点的等式、映射的 leaf 挪动项都不是 `rewrites` 等式；补全带着前提 `C c`，存下的被挪动的项不带。

## 4. 标记与闸：一个定义

- **定义**：一个只带前提 `C ?S` 的项带标记，当且仅当两条都成立：
  - 有一条声明时登记的规则字面上以它为结论：视图的规则、跨 major parent 视图的 header 规则，或任一个 concept 的 item rule；
  - 这条规则的前提 `E w` 由 `C ?S`、或由列表里另一个只带前提 `C ?S` 的项，经 `concept_entailment` 给出。
  它是 reasoner 计划第 7 节已定的打标记规则（连同那处收紧），只多了"item rule 也算"【偏离，要作者定：第 14 节第 5 项】。
- **读别的 concept 的 item rule**：`concluded` 对 `C` 与每个直接项的 concept `X`，读 `X` 及其各祖先的 item rule（从它们的激活列表里取）。
  所以 `twinr` 的项由 `twin` 的 item rule 打标记（前提由 `twinr ?S` 给出），`quad` 的 `field (dec.d0 (quad.p ?S))` 由 `dec` 的打标记（前提由项 `dec (quad.p ?S)` 给出）。
- **记录**：标记记 `{over, premise, by_item_rule}`，项多一个 `own: bool`（它自己的 item rule 登记了）。
  - `over` 是这条规则在它前提的项上搭出的结构项，存成抽象：视图的标记是 `λx. V x`，`graded` 的是 `λx. graded.comp x ?i`。用 `Concept_Type.app` 套上（它照项的类型匹配抽象的定义域类型）。
    `app` 的约定要守两条【concept A1 的评判第 7 节；方案评审 R2: I-5】：
    `over` 存的时候类型变量是 `TFree`，项变量（如 `?i`）仍是 schematic：在 header 的上下文里搭，或在导出的规则 `zero_var_indexes` 之后用 `Logic.unvarify_types_global`
    （不用 `Logic.unvarify_global`：它把 `?i` 也变成固定变量，之后 `app over u` 永远不等于化成形式的项）；
    套之前把 `over` 里的项变量与要套的项里的分开（`Logic.incr_indexes`，按那个项的 `maxidx + 1`），否则两个不同的 `?i` 会并成一个，只比较到变量名为止时也一样。
    `Concept_Type.app` 今天不在类型层的签名里，要导出：这是 concept A1 的文件的一处改动。
  - 几条规则都合格时取 `over` 里常量层数最少的那条（"视图最少"的推广）。
- **闸照已定的，实质不变**（reasoner 计划第 7 节"还没有定的"第 2 项；concept B1 在做，还没有提交）：
  - 快的那一步：结构项的骨架是变量、由它做出的东西不随上下文变、别的条目不在里面时，跳过每个带标记、没有实例常量、不是 `concept` 的项。
    它的论证对 item rule 打的标记同样成立（列表是在变量上算的；项自己的 item rule 就是这一项）【论证的】。所以 `twin h`、`dec D`、`graded Gr` 上每一项都跳过，leaf 也跳过。
  - 预测：在前提的项已记下的形式 `u` 上，沿 `over` 搭出的有常量头的各层问 `may_rewrite_at_head`，都答否才跳过；leaf 答"可能"，所以骨架不是变量时 leaf 上的项化成形式。
  - 已批的第一条条件照留：项与 `t` 里都没有实例常量。
  - 化成形式的项，只在它的结构项与 `app over u` 不同时存下（变量名不计）。
- **次序**：闸的修法先落地，本设计在它上面做。今天提交了的闸会在 `cfn (zfn.q z)` 上跳过 `cfn` 的 item rule 打标记的项，丢 `cring int.ring`【论证的】。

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
    有一个同胞函数，交回 concept 连同走过的步，今天的函数是它的一个 map，不另写一条走法【方案评审 R2: I-4】；先试字面相同（零步）。
- **怎样闭合**：前提的定理是 `by_steps` 作用在那条条目的定理上；规则换成去掉这条前提的样子，经 `discharge_prems`（`implies_elim`，其余前提照原次序，带 schematic 变量也行）。
- **与今天的搜索等价**【论证的】：被闭合的前提是一个由不留条件、生效距离 0 的一步就能关上的目标；这样的解在每个距离上都用，旁边不记别的。
  所以各解的生效距离与条件不变；推导、以及生效距离 0 的解里哪个先到，可以变。
- **管得到的**：字面的 fact；refinement（`twinr T` 给出 `twin T`）；嵌套的部分（`quad Q` 沿视图 `p` 给出 `dec (quad.p Q)`）；打开之后的带量词的 fact（`twin (F ?i)`）；
  theory 里不带前提的 fact。**管不到的**：带前提的 fact；只经一条假设（`Plain` 的分量）或只经一条 item rule 才得到的前提；
  目标外面包着的 `⋀`、`⟹` 在那个目标处临时假设下来的前提（它们不在搜索的上下文的表里，所以照今天作为目标提出）【concept A1】。
  只经另一条 item rule 才得到的前提（如 `foo (comm_group.x (twin.a T))` 的前提 `comm_group (twin.a T)`）照今天作为目标提出，每条带着它的步各提一次；
  沿 item rule 递归地闭合是一个待定的选项（第 15 节）。
- 不取 `Taken` 目标记录：它仍是内核的一个子目标，要多一次出队与展开，旁边的分支可能先跑、先把真正的目标提出来。
- **一个目标的各步里，不留子目标的步排在前面**【concept A1 的实现规矩，它在第 13 节第 2 步里做：`steps` 末尾、`through_form` 之前一次稳定的划分】：
  这样省下的目标不靠 `entries_for` 按 `Thm.thm_ord` 排出的次序；只改一个目标的几个无条件解里哪个先找到，推导与 trace 可以不同，条件、生效距离、用户要证的不变。
- **它改的计数**：`concept_fact_goal_limit` 的定义不变，仍数一次调用提出的目标；被闭合的前提不再提出，所以同样的证明数到的少，"gave up after searching N goals"来得晚，
  测试里钉的计数要改，今天的搜索也一样【偏离，要作者定：第 14 节第 1 项】。
- **距离上限**（`concept_search.ML` 765，`cc6eb7e`）：内核不在 `steps + dist` 到了上限处推带目标前提的步，不带目标前提的步照推；闭合之后的步正是这种，与今天存下的条目给的步相同。
  所以搜索不会更深；在上限边上能找到今天被截掉的解，只多不少；默认上限 100 时罕见【concept A1 读代码】。它归在第 14 节第 1 项里，不另问。

## 6. 实例化目标的 schematic variables

- **问题**：今天存下的项（如 `comm_group (twin.a T)`）是上下文的 concept fact，所以目标 `comm_group ?G` 得到 `?G := twin.a T`；项不再存下，这个实例化就没了。
- **暂定后向，量过之后定**：两种做法，经一个 Opus 小组讨论、量过之后由 concept B2 定【作者 2026-12-05 06:46:41 UTC 交它自定，"能用实际测量说话当然是好的"；
  小组 `ai-artifacts/concept_item_rules_instantiation_team_2026-12-05/`（两份分析、各一份攻击、`verdict.md`）】。照"一般情况下后向优先，前向要有充分的理由"（入口计划 3.5），
  小组推荐后向（下面第二种，照它修过的样子）；concept B2 暂定取它。第 13 节第 3 步把两种都做出来，第 4 步照小组写的测量量两种；
  量出来后向在自然的 fact 上的整段证明超过 5% 线、而前向不超过时才改取前向；两种差不多时取后向。
  测量的写法（四份拷贝 R、N、I、E，六组 M1 至 M6，判定的门槛）在小组 `verdict.md` 第 3、4 节。
  - **前向，放进上下文的 concept fact**（方案评审的裁判建议，concept B1 同意）：激活跳过一个有 item rule 的项时，照今天存下的项到达的地方，
    用 `add_context_fact` 把它放进上下文的 concept fact：快的那一步跳过的项，命题是项在 `t` 上的实例；预测跳过的项，在记下的形式 `u` 上取 `X (app over u)`；
    化成形式的项带它的形式；定理都等第一次用到时才造。收进来、mask、次序、第一次到达、simp 前提的缓存，都由今天的代码管，
    候选与次序与今天相同（base 事实除外，见下）。
    代价：每次激活、每个这样的项一次代入、一次插入，正落在快的那一步省下的那条路上（concept B1 提醒：第 4 步量交 fact 对测量用的拷贝的 2.1 毫秒）；
    `add_context_fact` 多一个定理晚造的变体，`concept_fact.ML` 先读命题、`could_unify` 之后才取定理；
    `merge_context_rows` 今天用 `Thm.eq_thm` 比较，定理晚造时改按（命题，假设）比较：同一命题在不同 mask 下的几种写法带的假设不同，
    只按命题比会把它们并成一条，留下的那条的 mask 以后不成立、丢掉的那条成立时，fact 就丢了（小组 `verdict.md` 第 3 节的拷贝 I）。
  - **后向，目标来时展开**（小组修过的样子，暂定取它）：激活跳过项时什么都不做。读第三个来源（上下文的 concept fact）时，`context_facts` 收一条 fact `D t`，
    条件是目标的 concept `C` 在 `concepts_given D` 里，或在 `D` 的列表里标记来自 item rule 的项（`by_item_rule`，本 concept 的与别的 concept 的，
    如 `twinr` 的项由 `twin` 的 item rule 打标记）能到的 concept 的集合里（这个集合与每个 (`D`, `C`) 的项的清单在声明 `D` 时算好、
    随激活列表存着；entailment 只在声明时写，所以不会过时）。对收进来的每条 fact（新的在前、mask 成立），在"激活可能跳过过项"的地方
    （`t` 的骨架是变量，或 `t` 里没有实例常量；这个判断定义一次，激活与展开共用），把这些项里 concept 能到 `C` 的在 fact 的形式的结构项上实例化，
    照列表的反序放在这条 fact 之前；已经有可用的行的命题不重复给；每项的定理在 `could_unify` 之后才造。fact 自己的那次沿 parent 边的走只在 `C` 在 `concepts_given D` 里时走。
    化成形式、规则够得着而不存的 item rule 项，激活照今天用 `add_context_fact` 带着形式放进去（只在化成形式的那条路上）。
    与今天的差别（小组列的，都很少见）：同一次遍历的一轮里几条 fact 的次序；`twin T` 之后又陈述 `comm_group (twin.a T)` 时新的在前；
    挪动过的项在少数形状下多给一个没挪动的写法；theory 里已有的 fact 交给包时也给出项（今天不给）；补强给的 base 事实（见下）。
    其中"新的在前"与"theory 里已有的 fact 也算来源"是向已批的规矩靠拢（实例化 schematic variables 的设计 3.4、3.5）。
    这几处差别列在第 11 节第 12 项。
  - 不取的：每次激活记一条记录、用时展开：它会丢候选【方案评审】。
- **两种做法共有的一处**：补强给出的 base 事实（`has_base_fact`；罕见：major 视图之下头上是常量而不是视图的结构项），照上面写的两种做法都丢。
  要么补上，要么把"与今天相同"收窄成不含它们（小组 `verdict.md` 第 5 节）；concept B2 做第 3 步时定，有没有库里的 concept 碰到它也在那时查。
- 放进上下文的 concept fact 不算"存下"，不进第 7 节的计数。

## 7. 计数

- 照作者今天定的【2026-12-05 04:26:44 UTC：「赞同计数改成"1 加真正化成形式或存下的项数"，两个默认值不动」；结束计划第 2 节】：
  一条 concept fact 数 1，加这次激活真正化成形式或存下的项数；跳过的项不数。
- 有了 item rule，变量上的 `dec D` 数 1（今天数 41）；测量用的宽结构 `quadrel`、`octrel` 数得少得多，今天被上限拦下的几例在新数法下可能不再被拦下【论证的】。
- 新数法是 concept B1 的一次单独的改动，排在闸之后；本设计的测量在它之后做，用的是新数法。

## 8. 向前用的规则

- 提交了的代码里什么都不变：extraction rule 不能以 concept fact 为前提，只在关系节点上用。
- 向前用的引理（没有提交，入口计划 3.5）：被跳过的项不做向前的工作，与带标记的项已定的做法相同（入口计划 3.5，concept B1 定不为向前用的规则放松闸）。
  它们的 concept fact 产物在登记 item rule 时做一次、带变量（登记时把规则拆开，向前用的规则开着）；关系的产物不在手上，与带标记的项相同。
  声明得晚的引理经 theory 部分的补全够得着 item rule（作者 2026-12-02「那就补」）【论证的】。

## 9. 每条 fact 进来的路

假设（在上下文里，或登记后由 simp 拆）、simp 收的前提（带 mask）、`using`、`concept_fact` 目标的前提、声明的实例（项里有实例常量，所以项都化成形式、挪动了的存下）、
登记的规则与导入的副本（theory 层）、判断宿主前提（`Host_Premise`）、补充激活：都经 `traverse` → `activate` → 闸，所以一项存不存只在一处判。
selector Simpset 里收着的前提（`put_premise`）照今天只放不激活。

## 10. 合并、表的大小、删除、缓存

- **合并**：列表（`Activation`）与规则（`Static`）出自同一步声明；共同祖先的条目是同一份对象，合并时跳过。
- **表的大小**：每个自己的 item rule 一条条目；后代与嵌套的部分不加。测量用的库上 47 变 66（2 + 5 + 10 + 1 + 1）；`quad`、`oct` 加 0。
- **删除**：`[concept_intro del]` 删不掉 item rule（第 3 节）。
- **缓存**：simp 前提的缓存里的行变少；搜索的 `proved`、`served` 不变；闸的按 concept 的常量表里已有 leaf 的常量。
- 声明时的遍历不变：它把每一项都化成形式、放进去；`declaring` 时不跳过。
- item rule 不会在以后的声明里挡掉什么：规则里是 schematic 的 `?S`，遍历里的 fact 是固定的 `S`，命题不同。

## 11. 用户看得到的变化

没有新的文字。行为上的变化，每条单独可定（第 14 节列出要作者定的）：
1. 数到的目标变少（第 5 节），所以"放弃"来得晚；数到的激活计数变少（第 7 节）。
2. trace 与推导里出现 item rule；被闭合的前提不再是目标。
3. 并列的方案的先后可以变。
4. fact 带前提时：目标多（每条以前提为前提的步一个）；leaf 与函数上的项多 1 个 leap；后代的带前提的 fact 上多 concept 距离。
5. 写成没挪动样子的实例上的项（`comm_group (twin.a (pair G K))`），`twin (pair G K)` 不在手上时多 1 个目标（今天 2 个，之后 3 个）【concept B1 的评判第 3 节第 3 项】。
6. `concept_instance` 第一阶段：一条义务有规则用得上时原样留给第二阶段（`concept_instance.ML` 约 917-924）；item rule 让 `comm_group (twin.a w)` 这类义务有规则用得上，
   第二阶段证不出 `twin w` 时，用户拿到的是这条原样的目标，而不是 `comm_group` 的各条公理。这是作者 2026-11-20 03:53 UTC 定的做法用到更多规则上
   （`CONCEPT_C_INSTANCE_PLAN.md` 约 257 行）【方案评审 R1: I-3、R2: I-6；要作者定：第 14 节第 7 项】。
7. `C t` 证得出、但从没交给包时，目标证得出了（今天证不出）。
8. `activation_list` 打印的标记换了样子。
9. 声明 concept 时多登记若干条条目；登记时 item rule 被拆开，那次遍历也可能印循环或撞上限的 warning，与视图的规则今天一样
   （`destruction_entries` 在 `init_global` 的上下文里报）。同一个循环会不会由列表的遍历与每条 item rule 的遍历各报一次，第 3 步核；会的话视图规则与 item rule 一起定一条规矩。
10. 删掉一条登记过的规则，它的 fact 激活时被跳过的项也跟着证不出：`lemma t0 [concept_intro]: "twin T0"` 之后 `declare t0 [concept_intro del]`，
    今天 `comm_group (twin.a T0)` 仍证得出（登记时存下了），之后证不出（登记时被跳过、没有存下，item rule 的前提 `twin T0` 已删）。
    带标记的项今天已经这样（入口计划"给出的东西只指激活真正存下的条目"）【方案评审 R2: I-2；要作者定：第 14 节第 6 项】。
11. 前提只经另一条 item rule 才得到的目标（第 5 节"管不到的"）：目标多 1 个，并且每条带着那个前提的步各提一次【方案评审 R2: I-3】。
12. 实例化目标的 schematic variables：取后向（第 6 节暂定的）时，候选与今天有第 6 节列的几处差别（都很少见）；取前向时只差 base 事实那一处。
    它们作为情况报给作者，连同第 13 节第 4 步量到的 M6 的数；只在 M6 里有实际的证明因此变了时，才作为要他定的一项【小组 `verdict.md` 第 4 节】。

## 12. 代价（数）与要量的

- **每交一条 fact**：变量的骨架上，快的那一步把整张列表一次跳过（0.004 至 0.007 毫秒），不化成形式；
  头上是视图的项上每层一次 `may_rewrite_at_head`，leaf 上化成形式；实例上照今天，少存没挪动的项。
  第 6 节的两种做法在这上面另加：
  - 前向：每个被跳过的有 item rule 的项一次代入、一次插入。
  - 后向：跳过项的那条路上什么都不加；化成形式、规则够得着的 item rule 项每项一次 `add_context_fact`（那一项本来就化成了形式）。
    代价挪到读第三个来源（上下文的 concept fact）时：每条收进来的 fact 一次查声明时存的集合、一次 `dest_head` 与实例常量的检查、一次类型匹配；
    每个相关的项一次代入、一次查找；之后是今天存下的项也会走的那几次沿 parent 边的走（小组 `verdict.md` 2.1）。
  六段证明：化成形式的项 34 变 0、存下的 34 变 0；交 fact 约 4.3 变 2.1 毫秒是测量用的拷贝的数（那里不往上下文里放），第 6 节的做法定了之后重量。
- **每个目标**：每条匹配上的规则、每个能闭合的前提，一次字面的查找；查不到时最多（1 + `t'` 头上视图的层数）个项上读不带前提的条目，每条一次 `match_rule`、一次沿 parent 边的走。
  每闭合一个前提省一次提出目标（约 60 微秒，从测量用的拷贝的数推的）。
- **六段证明的目标数**：至多 403（今天 403，测量用的拷贝 758），可能更少（视图规则的前提若在手上也被闭合）【论证的】。
  这句与下面"整段证明"那句只对这六段证明说；前提只经另一条 item rule 才得到的目标（第 11 节第 11 项）不在其内。
- **每次声明 concept**：每条自己的 item rule 一次补强、一次 theory 层的遍历、对记下的等式补全一遍。
- **整段证明**：在这六段证明上预计今天的 1.00 倍或更快，fact 是每个目标的前提时 0.90 倍或更快【论证的，没有跑】。
  闭合的代价是未知数，第 13 节第 2 步量它。
- **第 13 节第 2 步量出来超过 5% 线时**（5% 出自作者 2026-12-03 08:44:08 UTC 对两种补全修法的话；是否作一般的门槛，2026-12-05 问了他）：
  - 先试每次搜索记住闭合过的结果：键是前提的命题；结果只取决于搜索的上下文，不改计数；探针里同一个前提一次搜索提了 1 到 3 次。
  - 再试只闭合字面相同的前提。
  - 还不行就带着数回到方案评审与作者【方案评审第 5 节】。
- **要量的**（在新数法与闸之上；concept B1）：六段证明与 `twin`、`quint`、`dec`、`graded` 的块，交 fact、整段、目标数；
  一个加强继承来的部分的 refinement（测量用的库里没有）；一段前提经另一条 item rule 才得到的证明；声明的时间；
  今天被上限拦下的 `quadrel`、`octrel` 等几例在新数法与 item rule 之下还拦不拦（测试钉住）；过不过 5% 线。

## 13. 施工的次序与测试

次序（每一步一次评审，作者批了再提交）：
0. 前提：闸、新数法（都是 concept B1 在做）与规则位置那次改动（已提交，`6da5d8d`）都已落地。
1. concept B1：从 `entries_for` 里分出"一个键上不带前提的条目"的读法（不排序），导出 `discharge_prems`。
2. concept A1：discharge at the match 与"不留子目标的步在前"；类型层导出 `Concept_Type.app`；`concept_package.ML` 加 `given_along_parent_edges` 的同胞函数（第 5 节）。
   单独量：目标数之外量整组测试与 concept B1 的六段证明的时间，有闭合与没有闭合各一遍（闭合在每一步都试，它自己的代价要量出来）；它对今天的搜索也省目标。
3. concept B1：一个定义的标记、item rule，第 6 节的两种做法都做出来（小组 `verdict.md` 第 3 节的拷贝 I 与 E）。
   其中不改行为的重构（`rule_entries` 多一个来源参数、标记换成新的记录）先单独做，核对整组测试的输出与改之前逐字节相同
   （`activation_list` 打印的标记除外，第 11 节第 8 项），再加改行为的部分。
4. 量（第 12 节）；第 6 节照小组 `verdict.md` 第 3 节量 R、N、I、E 四份拷贝。量完照数定第 6 节与第 15 节的选项。
   第 3 步与第 4 步一次提交，提交里只有定下的那种做法。

测试（每条写明它要抓到的变异；设计小组定稿第 5 节那份测试表已过时，以这里为准）：
1. 登记：每个 concept 登记了哪些 item rule；`entry_sources` 只有 `given`、没有 `Rule`；位置是 concept 声明处；安全标记是声明时的判断给的
   （`twin.a` 上系统标安全，`graded.comp` 上不安全）。变异：来源写成 `Rule`、位置取 `Position.none`。
2. 第 2 节逐类：部分、family、函数、refinement 有；后代、嵌套、schematic 头、没有 `?S`、`concept`、带实例常量、带别的前提的没有。变异：去掉五条件中任一条。
3. 别的 concept 的 item rule 打的标记：`twinr`、`quad` 的项带标记、自己不登记。变异：`concluded` 不读别的 concept 的 item rule。
4. 交 fact 时跳过、化成形式、存下各是哪些项：变量、视图在头上、实例（`twin (pair G K)`）、header `where`（`cfn (zfn.q z)`）、family、`rewrites`；
   不在骨架是变量的地方的 family 项（`over` 带 `?i` 的那一种）；一个 family 的 family（记下的形式 `u` 自己带与 `over` 里同名的 schematic 变量）。
   变异：`over` 用 `Logic.unvarify_global`、套之前不重新编号（后者只在 family 的 family 上看得出）。
5. 证得出的目标：与今天相同，第 11 节列的变化之外；第 11 节的每一条变化各有一条测试钉住它的新样子。
6. 实例化目标的 schematic variables（第 6 节定下的那种做法）：候选与次序与今天相同，第 6 节列的差别之外，每条差别各一条测试钉住它的新样子；
   小组 `verdict.md` 第 3 节 M6 的第 1 至 11 例；手上的 fact 正反两种交错次序各一遍；`comm_monoid ?M`；
   带 mask 的 simp 前提，合并过的 simp 前提缓存；没有实例常量的项上前提的项被挪动的情形；实例上化成形式、规则够得着而不存的项。
7. discharge at the match：字面、refinement、嵌套、带量词的 fact、theory 里的 fact 闭合；带前提的 fact、目标外面临时假设下来的前提、只经 item rule 才得到的前提不闭合；
   trace 开着时不印搜索没提出的目标。变异：不查 mask。
   走不受限的路给出的 concept 与步数相同、只是慢，输出抓不到它：钉住一个走过的节点数，或在第 2 步的计时里用手上有 `quad`、`oct` fact 的证明看出来。
8. 计数照新数法：`dec D` 数 1；`quadrel`、`octrel` 拦不拦照量到的钉住。
9. 删除：`[concept_intro del]` 对陈述 item rule 的定理（如 `twin.ta`）报 `Not a declared concept_intro rule:`、什么都不删；
   `t0 [concept_intro]` 之后 `del t0`（第 11 节第 10 项）；第 14 节第 4 项定了一并改的话，删视图规则的命题同样报这一句、`mon (grp.mon G)` 由 `grp G` 照样证得出。
10. `concept_instance` 第一阶段：C 区实例的各套测试上，比较第二阶段留下的义务与今天的。
11. 前提经另一条 item rule 才得到的一段证明（第 12 节）。
12. 带断言的运行：十二组测试里每跳过一项就老实化一遍核对，覆盖 item rule 打的标记，用新数法再跑一遍。
13. 合并（第 10 节）：theory 的菱形里 `twin.a` 上只有一条条目，`sources_agree` 成立。变异：合并时不跳过共同祖先的条目。
14. 补全（第 3 节）：item rule 在 `rewrites` 等式处补全，两种声明次序各一遍。变异：item rule 不进补全。
15. 别的类型上的激活（`nat twin`）用 `app`（第 4 节）。变异：用 `betapply`。

## 14. 要作者定的（偏离已批的规矩；每项可单独定）

1. **discharge at the match**：搜索计划说每个 concept 前提都作为目标提出（4.1）；这里在匹配时闭合。`concept_fact_goal_limit` 数的目标变少（今天的搜索也一样），
   测试里钉的计数要改；不留子目标的步不受距离上限管。不做它，本设计过不了时间这一条。
2. **项里有实例常量的不登记 item rule**：偏离"不带标记的项登记成规则"。换来：不在构造常量上挂规则；伙伴与补充激活照今天。
3. **带别的前提的项不登记 item rule**：同样偏离。换来：已定的打标记规则与快的那一步照已定的成立；生效距离不变。
4. **视图的规则与跨 major parent 视图的 header 规则也用来源 `Given`，`[concept_intro del]` 删不掉**：
   item rule 本身不在这一问里：它用 `Given`，因为它就是把 `C ?S` 拆开给出的东西（入口计划"删得精确"里 `Given` 的意思），也正保持今天的行为
   （对 `twin.ta` 写 `del` 今天就报 `Not a declared concept_intro rule:`、什么都不删）。
   问的是另两种：它们今天可以删，删了之后闸仍跳过它们打标记的项、再也没有规则够得着【concept B1 的评判 1.2，读代码与论证，没有跑】。
   concept B2 建议一并改成 `Given`，对陈述它们的定理写 `del` 时报那一句；答"不"的话，只有这两种可以删，今天的毛病留着。
5. **"带标记"也算 item rule（本 concept 的与别的 concept 的）**：已定的打标记规则多一种规则。换来：一个定义，`twinr`、`quad`、`oct` 不登记规则。
6. **作者此前的两句话对项不再成立，请确认**：
   - 2026-11-20 15:43 的第二句「concept assumption 的蕴含本身 `concept_predicate S ==> an_assumption_in_the_concept` 不再放入 the intro table 中」：
     item rule 正是这种蕴含，放进表里。
   - 2026-11-27 04:06「A：挡，并且登记时全存。可以」：说的是一条规则进 theory 时把拆开的结果全部导出、存下（入口计划第 2 节"导出什么"）。
     现在登记时的遍历也过闸，跳过的项不导出；删掉那条规则后，这些项跟着证不出（第 11 节第 10 项的 `t0` 例子）。带标记的项今天已经这样。
     这一句对项收窄成"登记时导出这次遍历真正存下的东西"。
7. **`concept_instance` 第一阶段把 item rule 用得上的义务原样留给第二阶段**（第 11 节第 6 项）：第二阶段证不出时用户拿到原样的目标，而不是展开的公理。
   这是作者 2026-11-20 03:53 UTC 定的做法用到更多规则上。concept B2 建议接受；第 3 步在 C 区的实例上比较，有实际的实例变了就报告。

可取可舍的选项（concept B2 都建议不取）：
8. 所有 item rule 都系统标安全：带前提的 fact 上 leaf 与函数的项保持今天的生效距离；偏离 2026-11-20 批的声明时的判断。
9. concept A1 的"一次搜索一张表，同一命题只提一次"：去掉 fact 带前提时剩下的多出的目标；但把目标上限的定义改成"提出的不同的目标"，
   已批文字里的数的意思与每个钉住的计数都变，而闭合之后剩下的这一点没有量出要紧。concept A1 也建议现在不取，留作以后带测量的选项。
10. 闸只在不带前提的 fact 上跳过 item rule 打标记的项：那里保持今天的目标与 leap，代价是多做向前的工作、闸里多一个条件。
    不取的理由与第 9 项相同：它为一个没有量出要紧的剩余加机制，而且是往前向挪（入口计划 3.5 的原则）。

## 15. 没有定的

- 第 6 节的做法：暂定后向；第 13 节第 4 步照小组的测量量过两种之后由 concept B2 定。base 事实那一处，concept B2 做第 3 步时定（第 6 节）。
- 第 14 节第 1 至 7 项等作者定。第 8 至 10 项是可取可舍的选项，不偏离已批的规矩；concept B2 建议不取，量出要紧时再提。
- 快的那一步对 item rule 打的标记成立，是论证的（带断言的运行只跑过视图的标记）；测试里的带断言的运行要覆盖它。
- 导入（E 区）：`CONCEPT_E_IMPORT_PLAN.md` 约 600 行在等 B 区定激活怎样做。本计划定了之后告诉 concept E 三件事：
  item rule 之下导入的副本也少导出被跳过的项；映射过的视图上的 item rule（设计小组定稿 7.7）；
  第 6 节取后向时，导入的副本要不要带着声明时存的那个集合（小组 `verdict.md` 第 5 节，没有查过）。
- `concept_instance` 第一阶段对实际的实例改变多少（第 14 节第 7 项）：第 3 步比较之后才知道。
- 沿 item rule 递归地闭合前提（第 5 节"管不到的"）：它照闸自己的归纳走，前提的项是结论的项的真子项，所以会停；没有量。
  第 3 步加了一段这样的证明；量出这一类超过 5% 时，作为一个选项交 concept A1 评判、再报作者。
