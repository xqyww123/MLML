# concept fact 的纯缓存，与 `with_concept_cache`（方案，第六版）

**本文件的地位**：会话 concept fact cache 写的方案。Pure 的那一部分在 concept 的树里（4.11）；搜索里的缓存已提交（`contrib/concept` `6d8054d`，2026-12-08，concept A1 写的，测试见 8.1）；调用方的包装也已提交（第 6 节，测试见 8.3）。方案里定下要做的都做完了（第 12 节）。

- 第六版，写于 2026-11-30 09:54。时刻一律是 UTC。它把第五版的改动（原先单列的第 13 节）并进了正文，并对着搜索那一侧新提交的代码逐项重核了 4.2。
  **这一版的简短核对找出一处漏洞：参数的名字（4.14）。** 它在此前各版里就有。修法 2026-12-01 定了，随缓存一起实现了（`6d8054d`）。
- 经过：第一版（把已证事实的表开到一次 `simp` 外面共用）2026-11-28 评审未通过，之后作者改了方向；第二版（纯缓存）同日评审（Workflow `wf_7d85b4d7-86a`）认定方向成立、但有漏洞；
  第三版 2026-11-29 复审（`wf_75408938-1ee`）：设计成立，剩下的是局部的修改，裁定"改完之后可以进入实现，不必再做一次完整的评审，只需简短核对改过的段落"；第四版照复审改过并做了那次简短核对；
  第五版（2026-11-29）写进作者当天定的三条（重放也带缓存；在 simp 的入口改 Isabelle 源码；一张表、把 simpset 放进键里），也经过一次简短核对。
  各版与各次评审的明细在 `ai-artifacts/with_concept_cache_review/`（不提交）；评审的每条意见怎样了结见第 11 节。
  2026-12-02 对着 `834a9db` 重核，找出两处漏洞：键的第 7 项那份清单还不足以定下条目（4.3，2026-12-07 做法全定了）；给 schematic 变量起的名字（4.14 末，2026-12-07 做法定了）。
  2026-12-07 对着 `9ca7614` 重核（新的类型层与搜索），找出的几处都在本文件里定了做法（11.4）；搜索里别处起的名字与 schematic 变量的名字合成一件（4.14 末），作者 2026-12-07 定了做法。
- 所依据的代码：`contrib/concept` 的 `69a99c5`（搜索 `concept_search.ML`、类型层 `concept_type.ML`、`concept_reasoner.ML`、`concept_fact.ML`）。
  4.2 是对着 `c82988f` 逐项核的；其后的提交各核过它们改了什么并照改了：
  到 `834a9db` 的各次（规则留下的变量取值；现成的 solver 加强；拆前提有上限、认出循环；`concept_instance`），2026-12-02 由一个只读的 Opus agent 核，要紧的几处本会话自己读过，没有运行；
  `7230937`（没有步数上限的消条件数在哪里），
  `40f3dd0`（concept B1 的一批：结构 `Concept_Intro_Table` 改名 `Concept_Reasoner`、文件改名 `concept_reasoner.ML`；选项 `auto_concept_extraction` 默认关；simproc `concept_fact` 进了 theory 的 simpset；`hold_premises`）；
  到 `9ca7614` 的各次（`68389cc` 去掉 `uncounted`；`c4596d2` 不扩展 record 的类型层，连同 reasoner 与搜索；其后搜索的 `cc6eb7e`、`7111672`、`fdc864b`、`5c7f952`，reasoner 的 `9ca7614` 等），2026-12-07 由一个只读的 Opus agent 核，要紧的几处本会话自己读过，没有运行；
  其后的 `b1d64f2`（`tidy` 的走法，只改做定理的那一步）与 `7328b05`（concept E 的 `concept_import.ML`），本会话 2026-12-07 读过，都不改变一次搜索读什么（11.4 末）；
  其后到 `6d8054d` 的各次（起名 `7f2ed29`；trace 的 `245290c`、`26f978c`；C、D、E 区的几批；缓存本身 `6d8054d`），2026-12-08 由一个只读的 Opus agent 核，缓存的要紧几处本会话自己读过，没有运行（11.5）；
  其后到 `69a99c5` 的各次（item rules `2131ab4`、`69a99c5`；L1 `41d86db`；`6ddbc4f`、`150e013` 等），2026-12-09 由一个只读的 Opus agent 核，没有运行（11.6）；
  concept 的 Isabelle patch 的树 `contrib/concept/worktrees/Isabelle2026-concept`（`src/…` 的路径都在这棵树里）：本方案在那里的改动到 `394ade4`（`clasimp.ML` 的入口，4.10）；
  其后 concept A1 把它的 base 换成 extended_cong（`64ba2a0`，2026-12-11），由一个只读的 Opus agent 核，要紧的几处本会话自己读过，没有运行（11.7）；
  `contrib/Isa-Mini` 的 `4b7e655`、`contrib/auto_sledgehammer` 的 `ecc0b91`（调用方的包装，第 6 节；`fastforce` 分支对存下的文本求值是 auto_sledgehammer `7e9ad4c` 起的，6.2）。
  按函数名说位置，不按行号。
- **缓存排在搜索那一侧另外两批改动之后才实现**（第 9 节）："规则留下的变量取什么值"，与取消 record extension 的重写。两批都已提交；每一批提交之后本会话对着新代码重核 4.2。
  `c82988f` 那一批（设计在 `CONCEPT_FACT_CACHE_PLAN.md` 第 9 节）带来的、本文件用到的：
  - 一个目标按它的形式连同它那里成立的假设来认；一个条件交给 solver 时是一个子目标，带着它周围的参数与成立的假设。
  - 调用的参数 `closing` 是 `{solver: Simplifier.solver, bound: int option}`；solver 有身份，用 `Simplifier.eq_solver` 比。
  - 入口假设下来的前提（证明目标的前提）放在搜索自己的槽 `Premises` 里（`Concept_Search.with_premises`），不放进 simplifier 手里的前提。
  - 消条件在它那次搜索的层里跑，途中可以起嵌套的搜索；嵌套的搜索起点已经到了 `concept_fact_max_search_distance` 的，不调内核，直接以"没有方案"结束。
  - `concept_fact_user_limit` 取消。一次调用的工作量由目标数的上限管：计数器 `Goal_Count`，与化简步数的计数器 `Simp_Steps` 是同一个 functor `Bounded_Count` 的两个实例。
  - 内核的钩子 `solved` 留着，供一次搜索之内的共用（`served`）。
- 每条标 **【已定】**（作者已批，附原话与时刻）或 **【实现】**（实现层面，本会话定，交评审检验）。
- 分工：设计由本会话主导（作者 2026-11-28 11:02 对 concept A1：「把主导权交给它」）；`concept_search.ML` 里的实现由 concept A1 做；`concept_reasoner.ML`、`concept_fact.ML` 里的几处（第 7 节）由 concept B1 做；Pure 的钩子、Minilang、auto_sledgehammer 由本会话做。
- 现有的"一次调用之内的表"写在 `CONCEPT_FACT_CACHE_PLAN.md` 第 3 节（concept A1 维护；下称缓存计划）。本方案取代它的 3.1–3.11；它的第 4 节（碰到外面正在解的目标时）与第 9 节不动。

## 1. 本质

**把每一次搜索连同它的答案和花费记下来；以后再有一模一样的搜索，直接交回答案、照付花费。**

- "一模一样"指：在那里重新搜索一遍，做的事和当初完全相同。
- 所以有没有这层缓存，每次搜索的结果都一样，只是更快。这样的缓存叫**纯缓存**（作者的用语）。
- 结果不随缓存而变，所以并行的任务可以共用它，找证明与重放证明自然一致。

例：目标里 `carrier (center G)` 出现五处，每处都要证 `grp G`，simplifier 手里的前提相同。
第一处搜索证出，记下结果与花了 40 步化简；后四处一启动搜索就命中，各付 40 步，不再搜索。每一处剩下的步数与没有缓存时完全一样。

## 2. 名词

缓存计划第 1 节的名词照用（最外面的搜索、嵌套的搜索、不留条件、形式、selector Simpset、正在解的目标）。本文件另用：

- **一次搜索**：搜索的过程启动一次（`Concept_Search.run` 被调一次）。它有一个要证的目标。最外面的与嵌套的都算。
- **搜索内部的子目标**：一次搜索用规则把它的目标拆出来、自己解掉的那些目标。它们不是另一次搜索。
- **一次调用**：最外面的一次搜索，连同它里面起的所有嵌套的搜索。
- **simplifier 手里的前提**：`Simplifier.prems_of ctxt` 给出的那些定理，新假设的排在前面。化简到不同的位置、不同的子目标时各不相同。
  其中**假设了自己的**（`Simplifier.assumed_prems`：定理的假设里有它自己的命题）是化简时假设下来的；其余是别人用 `Simplifier.add_prems` 放进去的已证事实。
- **成立的假设**（搜索那一侧的用语，英文 hypotheses in force）：一个目标或一个条件所在的位置上可以当作成立的命题。
  一次搜索的顶层目标那里成立的假设叫它的**局部前提**（代码 `local_prem_thms`）：槽 `Premises` 里的前提，接上 simplifier 手里假设了自己的前提，重复的只留第一次。
- **这次调用的 simpset**：最外面的搜索进门时 context 里的 simpset；最外面的搜索是由 selector Simpset 的一次运行起的话，指第一次这样的运行换下来的那个（`Concept_Type.replaced_simpset`）。代码里这两种情形合成一个函数 `Concept_Type.contextual_simpset`。它就是用户的 `simp` 运行到那个位置时的 simpset。消条件用的 simpset 由它做成（`call_simpset`）。
- **这次 simp 调用进来时的 simpset**：用户层面的一次 simp 调用开始的那一刻 context 里的 simpset，也就是调用方给的那一个值，还没有被这次运行加进任何前提（4.13）。
- **这次调用怎样消条件**：最外面的搜索的参数 `closing`，即用哪个 solver、每次消条件的化简步数上限多少。由最外面的搜索定一次，整次调用共用；嵌套的搜索不用自己的。
- **context 一层的东西**：theory 的数据（包括用户登记的 entailment，`CONCEPT_FACT_ENTRY_PLAN.md` 3.5；concept 的激活清单与 item rules，只在 concept 声明时登记）、context 的假设、intro table 里由 context 的事实得来的部分、concept B1 的查找表、各个选项，以及本包登记在 context 里的别的数据（selector Simpset、同余规则的登记等，只在声明时变）。用户登记的 simp 规则不在其内：它们由键管（4.3 第 6 项）。
- **花费**：一次搜索在别人也在读的计数器上数掉的量。两种：化简步数（`Simp_Steps`），目标数（`Goal_Count`）。
- **表**：存放各次搜索记录的那张表。
- **被包装的调用**：`with_concept_cache f ctxt x` 里 `f` 的那一次运行。
- **simp 的入口**：`src/Pure/simplifier.ML` 里用户层面的 simp 都经过的两个函数（4.13）。

## 3. 作者定的

1. **单独给 concept fact 做缓存，形状** 【已定，2026-11-27 08:42】：
   「Proof Data 中放一个 Unsynchronized.ref/Synchronized.var option，默认为 NONE。
   然后提供一个函数 `with_concept_cache: (Proof.context -> 'a -> 'b * Proof.context) -> Proof.context -> 'a -> 'b * Proof.context` 在其 context 中设置此 ref/var 并在退出时删除。
   …用以包装 Minilang 中的 SIMP 以及 auto_sledgehammer 中的 fast_force 等」
2. **要纯缓存** 【已定，2026-11-28】：
   10:42「我们是否能有一个性质：无论是否有缓存, the concept_fact tactic 的结果总是一样的？」
   10:58「如果我们把缓存本身所支付的代价计费等也记录下来，实现缓存真的是无副作用的纯缓存呢？…而且如果实现了的话，并行就都不是问题了，对吗？」
3. **前提由使用者保证** 【已定，2026-11-28 12:39】：
   「我们的缓存机制作为 precondition 假设在场的假设与当时登记的规则在缓存期间不变。如果会变，用户要自己承担不稳定的风险。」
   13:07 对"前提分两层：context 一层由使用者保证；simplifier 临时假设的前提留在键里"：「赞同」。
4. **auto_sledgehammer 按分支包** 【已定，2026-11-28 13:07】：「赞同 auto_sledgehammer 按分支包，不整体包」。
5. **已有的表并进新的缓存** 【已定，2026-11-28 13:07】：「赞同已有的那张表并进新的纯缓存」。
   2026-11-29 06:17 在知道 4.12 的后果（极少数结果会与今天不同）之后：「确认"已有的表并进纯缓存"」。
6. **尽量现在就扩到嵌套的搜索** 【已定，2026-11-28 12:39】：「我们能扩展缓存尽量现在就扩展」。
7. **`with_concept_cache` 放进 concept 的 patch 的 `src/Pure/concept.ML`** 【已定，2026-11-28 13:17】：「交给你自决，但我赞同」。本会话定：放。
8. **现在就做** 【已定，2026-11-28 13:17】：对"重写计划、送评审，通过后交 concept A1 实现"：「好」。
9. **兼容没有 concept 的 Isabelle 用试编译 ML** 【已定，2026-11-27 06:22、07:09】。
10. **消条件只算在它自己的 400 步上** 【已定，2026-11-28 14:33，在 concept A1 的会话里】：「赞成放宽」。已实现（`Concept_Type.closing_rewrite` 先去掉所有计数器，再开自己的上限）。
    它说的是有步数上限的消条件。没有步数上限的消条件此后改为数在它所在处的计数器上（4.2 第 9 项；作者 2026-11-30 10:15:12 对 concept B1：「这个你跟 Opus agent team 讨论一下最好的方法。然后我交给你自决了」；
    那份裁定指出这与本条当初说的一个后果不同，由 concept B1 向作者说明）。
11. **Minilang 除 `SIMP` 外另三处也包** 【已定，2026-11-29 06:17】。
12. **计划文件提交** 【已定，2026-11-29 06:17】。
13. 范围是一次 tactic 调用，退出即丢：由第 1、3 条得出（作者 2026-11-28 12:39 指出前提里的东西每个 proof statement 之后都会变；13:08 问"到了作用域的出口就被丢弃了是吗"，答是）。
14. **auto_sledgehammer 里 `fast_force` 的三个入口都包** 【已定，2026-11-29 08:16】：「建议都包，存下的时限本身已经有几倍的况量了是吗？是几倍？delta 是多少？」
    本会话查了答他（数字在 6.2），并照他的建议定为都包。此前本会话的提案是只包不存时间的那一个入口。
15. **复审的其余各条改法交本会话定** 【已定，2026-11-29 08:16】：「不需要跟我讨论的我交给你」。
16. **重放也要带缓存** 【已定，2026-11-29 10:08】：「重放要也带缓存」。11:48 确认它的意思是：auto_sledgehammer 重新执行存下的证明文本时，concept fact 的缓存在那次执行里也起作用（「1. 是」）。
17. **在 simp 的入口点改 Isabelle 源码** 【已定，2026-11-29 11:54】：「建议改 Isabelle 源码在 simp 的入口点去做」。
18. **一张表，把"哪一套规则"放进键里** 【已定，2026-11-29 11:58】：「赞同一张表，把"哪一套规则"放进键里，这个"哪一套规则"就是 simpset 是吗？然后通过 pointer_eq 或者别的技术来比较是吗？」
    本会话答：是，就是这次 simp 调用进来时 context 里的那个 simpset 的值，用 `pointer_eq` 比。
    这取代了他 11:54 同时提的"大小两级缓存"（大的只存证得出的、套大范围；小的只存证不出的、套在 simp 入口）；理由见 4.13。
19. **"按分支包"作废，表套在 auto_sledgehammer 整体上** 【已定，2026-11-29 12:16】：「确认，"按分支包"作废，表套在整体上」。它取代上面第 4 条。
20. **缓存排在哪一步实现，交本会话定；重建那棵树的命令到时向他要** 【2026-11-30 08:49】：「1. 你自决 2. 到时候来问我要」。
    问的是：1. concept A1 打算把缓存排在"工作量上限"那一批、"规则留下的变量取什么值"、取消 record extension 的重写之后，这与第 8 条的"现在就做"不同；2. 带上 Pure 的改动重建 concept 私有树的命令。
    本会话定：照 concept A1 的次序，缓存排在重写之后（第 9 节）。
    2026-11-30 09:19，对"Pure 的改动搭 concept A1 当天的那次重建：先放进那棵树不提交，构建与它的测试都通过后由本会话提交、推送，构建不过就撤出"：「同意，搭这次重建」。已照做（4.11）。
21. **auto_sledgehammer 里"只用一次"的规则（`Looping_Simp`）带来的例外：接受** 【已定，2026-12-02 12:30 UTC】：「确认"接受这处例外，写明，不改代码"」。
    它是第 2 条"有没有缓存，结果总是一样"的一处例外，写在 4.9 与 4.13。
    同日 15:48 UTC，问 Minilang 的 agent 化简（`Agent/agent.ML`，也用 `thms_to_once_simprocs`，缓存也包住它）是否同样接受：「2. 接受」。
22. **simp 的前提列表的次序可以改统一** 【2026-12-03 UTC】：02:29:18「我的意思是如果是 Isabelle 内部实现不是很合理，我们是可以改的」；
    02:30:05（听了"把次序改统一：每批倒过来放，列表就严格地新的在前"与它的风险之后）：「把次序改统一我是可以接受的」。本会话定取它（4.13）。

## 4. 设计

### 4.1 单位：一整次搜索 【实现；由第 3 节第 2、5、6 条得出】

- **进门时查**：`run` 照旧先做两件不搜索的事，然后定下键就查表，别的事都在这之后（最外面的搜索为了定键，要先填 simpset 的槽，4.3 第 6 项）。命中就交回记下的结果、付记下的花费，这次搜索不做了。
  - 两件事：目标不是 concept 事实，交回 `Not_Concept_Goal`；context 里放着搜索的计数器（`Search_Counter`，`with_search_counter`，concept E 用来问"做一次形式要不要起搜索"），计数器加一、抛 `Search_Needed`。
  - 查表必须在第二件之后（concept A1 2026-12-07 提醒）：在前面的话，一次命中会把"这里要起一次搜索"藏起来，计数器不加，concept E 就会以为不用搜索。排在后面，放着计数器的 context 里从不查表、也不记，命中不用为它做什么。
- **出门时记**：`run` 正常交回结果时，把这次搜索记进表。
- **搜索内部的子目标不进表，也不查表**。一次搜索之内，内核自己那张"已解出的目标"的表照旧。
- 最外面的搜索与嵌套的搜索用同一张表、同一套规矩。

为什么不能以子目标为单位：一次搜索是一个有头有尾的计算，它花了多少是定义清楚的。
内部的一个子目标是和别的子目标按优先队列交错着解的，中途还共用内核的表；它没有一个清楚的"单独解它要花多少"，照付就付不准。

**一次消条件现在不进表**（concept B2 2026-12-08 定，作者 11:23:15 把这件交它裁定：「这个我交给你去自由裁定了」）。
- 途中没起搜索的一次消条件也是有头有尾、花费清楚的计算，能做成第二种记录：键是"位置"（键里除 `max_leaps`、`unconditional` 外的各项）加上子目标与成立的假设的个数；只记没起过搜索的、外面的步数计数器没到上限的；没有步数上限的照付步数。
- 不做的理由：量出来不同搜索之间重复的消条件，多半是同一个 `auto` 里不同 simp 调用重复做的一模一样的整次搜索，那是表的范围的事（4.10），不是这种记录的事；真实的材料上也省不出什么。
- 重开的条件：在能开的最大范围下，数出"它的搜索没有从表里取到、消条件却能取到"的次数。真做时只在本来就要证条件的地方查（`close_subgoal` 真跑的那一半），不在匹配处查：在匹配处用别的搜索的结果丢掉一步做不成纯缓存。

### 4.2 一次搜索从它所在的位置读什么 【实现；对着 `c82988f` 逐项核过；其后到 `834a9db` 的改动 2026-12-02、到 `9ca7614` 的改动 2026-12-07、到 `6d8054d` 的改动 2026-12-08、到 `69a99c5` 的改动 2026-12-09、concept 的树换 base 为 extended_cong（`64ba2a0`）2026-12-11 核过并写进下面各项】

除了目标和 context 一层的东西，一次搜索还读下面这些。4.3–4.7 逐项管住它们。

1. **它自己的参数** `max_leaps`、`unconditional`。
2. **这次调用怎样消条件**：最外面的搜索的参数 `closing`（用哪个 solver、每次消条件的化简步数上限）。它由最外面的搜索定一次、放在 `Around` 里；嵌套的搜索不读自己的 `closing`。
   同在 `Around` 里、同样由最外面的搜索定一次的还有四样：这次调用的 simpset 里的前提（`call_prems`，第 5 项）；每次消条件的目标数上限（`closing_goals`，读自选项，第 11 项）；
   规则留下的变量要不要取值（`instantiate`，读自选项 `concept_fact_instantiate_rule_variables`，第 11 项）；
   这次调用的 simpset（`simpset`，由 `call_simpset` 做，第一次要用时才做）：这次调用的 simpset（第 5 项）的 closing simpset。只有这一份；由手上的事实做的改写规则 `c4596d2` 起没有了。
   手上的事实（查找表）只经两处进到消条件：查事实的 solver；HOL 的 unsafe solver 在消条件里拿 `prems_of` 加上查找表作它的前提（`with_facts_in_hand`）。
   每次消条件由那个 context 的 solver 清单重新组一次 solver（`with_final_solver`），subgoaler 换成 `asm_simp_tac`，这次调用的 simpset 自己的 subgoaler 不读。
   `Around` 里另有全次调用共用的 `counted`（第 12 项），与外面各层搜索的账（`books`，4.4）。
3. **局部前提与 simplifier 手里的前提**。
   - 局部前提（`local_prem_thms`）是这次搜索的顶层目标那里成立的假设：消条件时作为子目标的前提交给 solver，现成的 solver 按次序读它们；证出的定理以它们为假设。
     它由两处得来：槽 `Premises`，与 simplifier 手里假设了自己的前提（`Simplifier.assumed_prems`），按命题去重。搜索结尾再消一次条件时（`close_literal`、`prems_in_form`，`7111672`）也读它们。
   - simplifier 手里全部的前提（`Simplifier.prems_of`），连同次序：selector Simpset 的每次运行带着它们（`put_as_selector_simpset` 把它们原样加给 selector Simpset；`put_selector_simpset` 与 `selector_simplify` 都经它）。
4. **每条前提是怎样进 intro table 的**。一次化简假设一条前提时，concept B1 的 mksimps handler（`simp_handler`）在 `Concept_Type.making_form` 为真的地方只登记（`put_premise`）；
   为假的地方，这条前提有登记过的工作（`registered_work`）就把那份工作并进来（`merge_work`，下面第三段），否则把它完整地拆进 intro table（`destruct_assms`，经 `with_premise`）。
   handler 除了 intro table，还写这个 context 的 concept 事实（`Context_Facts`）；消条件里 `concept_fact` 那个 solver 给结论里的 schematic 变量找值时读它（`instantiations`，经 `context_facts`；`2131ab4` 起还读 theory 的激活清单，按 item rules 展开事实的项，展开的定理在取用处惰性地造，不跨搜索共用）。写它的就是 handler 的这几条路，所以下面说 intro table 的话对它同样成立。
   `making_form` 在本包"给东西定形式"的地方为真：selector Simpset 的一次运行里，与 `closing_rewrite` 里。消条件不设它，沿用进来时的值。它只会由假变真，不会变回去（从 theory 新造的 context 除外）。
   所以用户的 simp 假设的前提被拆开，从 proof method、attribute、用户的 simp 起的搜索的消条件假设的前提也被拆开；selector Simpset 的运行里（连同它里面的消条件）假设的前提只登记。
   一条前提拆开过没有，是 intro table 自己的状态，由那以后派生出的每个 context 继承；simplifier 手里的前提的清单却会重造：
   每次消条件换上这次调用的 simpset（`solver_context_of`），清单回到最外面的搜索那里的样子，此后假设的前提改由子目标带进来、被那次消条件的化简再假设一遍。
   所以"哪条前提拆开过"从清单与进门时的 `making_form` 推不出来，要问 intro table。两个例子（concept A1、concept B1 2026-11-30 核对代码后给的）：
   一条前提可以在 `making_form` 为假时被一次消条件拆开，之后那次消条件里面给一个目标定形式，`making_form` 才变真；
   `hold_premises`（`concept_reasoner.ML`）在把一条带前提的事实化成它的形式时，不论 `making_form` 是什么都只登记那些前提。
   两种待遇留下的东西不同（只登记：这条 concept 事实自己的条目；拆开：另加它的激活清单、实例项的条件、extraction rule 给出的东西），所以搜索的结果与花费都可以不同。
   item rules（`2131ab4`）之后：一个项若有 item rule 够得着，拆开时不再留下条目，而是在 `Context_Facts` 里记一条派生的 concept 事实；搜索经 item rule 从这条事实自己的条目反向证它，而这个条目只登记也有。
   所以对这样的项，两种待遇的条目相同，只差 `Context_Facts` 里派生的那几行（与取值时候选的先后）；没有 item rule 的项、实例项的条件、extraction rule 给出的东西照旧条目不同。键的第 7 项仍要分开两种待遇。
   一条前提的待遇在它的 context 活着的期间不会变（concept B1 核过）。处理的先后也留下痕迹：两条前提都给出同一个命题时，条目归先处理的那一条（4.3 第 7 项）。
   **并进来**（`c4596d2` 起）：一条事实在选项 `auto_concept_extraction` 关着、没有计数器开着的地方进来时，留下一个登记（`Premise_Registrations`），它的值是 handler 对这条前提的工作，在事实进来的那个 context 里、第一次要用时做一次（`work_of_premise`）。
   handler 只在这些条件都成立时并：拿到的定理只有一个假设、就是登记过的那条；没有 `Simp_Steps` 也没有 `Goal_Count` 的计数器开着（`outside_work`）；simplifier 手里没有前提；
   设定与进来时相同（`settings_of`：theory 的身份、`concept_extraction_limit_in_nested`、`concept_extraction_trace`）。
   并进来的工作是在进来的那个 context 里做的，此后的声明与这次运行的别的选项到不了它，所以留下的条目可以与在这里拆开的不同。于是待遇有三种：拆开、只登记、并进来（4.3 第 7 项）。
   一次搜索里面总有目标数的计数器开着，所以搜索里面从不并；会并的是搜索外面、用户的 simp 假设前提的时候，那些前提正是最外面的搜索的键里的。
5. **这次调用的 simpset**（`Concept_Type.contextual_simpset`，名词见第 2 节；第 2 项的那份 simpset 由它做成）：它的规则、simproc；solver 的两张清单不取它的，取这次 simp 调用进来时的那个 simpset 的（`call_simpset` 用 `put_solvers`，4.13）；
   它里面的前提（`call_prems`）：它全部的 `prems_of`，不只是假设下来的，也有用 `Simplifier.add_prems` 放进去的已证事实。
   最外面的搜索若在 selector Simpset 的一次运行里起，这是被换下的那个 simpset 的前提，那次运行此后假设的不在其内（它们在搜索所在处的 `prems_of` 里，键的第 3 项）。
   假设下来的那些同时是消条件用的 simpset 里的改写规则；全部都是消条件时 solver 读的前提。
6. **起点** `start_dist`、`start_steps`：嵌套的搜索从引起它的那个目标的距离与规则数接着数，规则数再加一；最外面的搜索从 `(0, 0)` 开始。起点在四处起作用：
   深度的判断 `steps + dist >= max_search_distance`（只对有子目标的一步）；带条件的一步的生效距离 `eff' = eff + dist + leap`，它决定排队的次序、哪个方案算第一个、结果的距离；`eff' >= max_leaps` 的判断；
   嵌套的搜索进门时的判断：起点已经到了 `max_search_distance`，就不调内核、直接以"没有方案"结束。
7. **外面各层正在解的目标**（`levels`）。一次搜索给一个目标定了形式之后，若这个形式是外面某一层正在解的，就把它放下（`tell` 里的 `ASIDE`）。
   这一条对它里面的嵌套搜索同样成立：里面的搜索拿到的是包括外面各层在内的全部层，它也会因为更外面的某一层而放下目标；
   它若是不要条件的搜索，放下了照样可以正常交回一个结果。所以"一次搜索有没有受外层影响"必须把它里面的搜索碰到的也算上。
   其余的途径都由此而来：里面抛出来的 `GIVE_UP`；消条件里起的搜索放弃时，条件所属的那次搜索记下的指向外层的记号（`closing_marks`）；结尾的 `unless_untold`。
8. **目标数的计数器**（`Goal_Count`）。一个目标第一次被告诉内核时数一个（`tell` 里的 `Goal_Count.step`），数在 context 里每一个开着的计数器上。
   给规则留下的变量取值时另有两处也数在它上面：每个带取值的步数一个；为取值而跑的 solver 每给一个解数一个。规矩与告诉一个目标时相同。下面说的"目标数"包括这两处。
   - 最外面的搜索进门时丢掉 context 里已有的计数器，开这次调用的那一个（上限是选项 `concept_fact_goal_limit`）；每次消条件再开一个自己的（上限 `closing_goals`）。
   - 哪个计数器数到了上限，就拒绝那个目标（抛 `STOP`），此后它开着的期间一直拒绝。被拒的那一个也数上一次，所以到了上限的计数器的读数是上限加一。数掉的不放回。
   - 一次搜索在两处读它们：被拒时；结束时看开着的计数器里有没有到了上限的（`out_of_goals`）。
     嵌套的搜索这时不交回值、抛 `STOP`（`unless_stopped`）；最外面的搜索交回已有的方案（收集被打断，`cut_short`）或以"被停下"失败（`Stopped`）。
   - 一次消条件自己的计数器到了上限：那次消条件不给结果，条件留着，搜索接着走。这是那次搜索内部的事，由它自己的参数与选项定下。
   所以进门时已经开着的计数器，对一次交回了值的嵌套搜索只有一种影响：它们没有拒绝过它的任何一个目标。
9. **开着的化简步数计数器**（`Simp_Steps`）。它们只通过"数到上限就抛 `EXCEEDED`"起作用。
   一次消条件的步数数在哪里，看这次调用的 `closing` 有没有步数上限（它在键里）：
   - 有上限的：只数在它自己新开的那个计数器上，外面的计数器（连同 meter）都不数它（第 3 节第 10 条）。
   - 没有上限的：它不开计数器、也不拿掉任何计数器，它的步数数在它所在处开着的每个计数器上
     （`contrib/concept` `7230937`；concept B1 2026-11-30 的裁定 `ai-artifacts/concept_step_bound_discussion_2026-11-30/ruling.md`，作者 10:15:12 交它自决）。
     本包自己的调用处都给了上限；没有上限的是 simp 里的 solver `concept_fact` 起的搜索（`Concept_Search.simplifier NONE`，`concept_fact.ML`）。
   目标数的计数器不论哪种都留着。
   现成的 solver 里"查手上的事实"的那一步（`concept_fact lookup`）把定理化成 HHF 的那次改写，在它自己新开的计数器上单独跑（`rewriting_alone`，`limited_alone`，上限是命题大小的平方，到不了），
   不数在任何开着的计数器上，`closing` 没有步数上限时也一样。
   外面的步数计数器到没到上限，现在也会被读：给变量取值的运行每得一个解就看一次（`has_room`）。`closing` 没有步数上限时，这包括外面开着的计数器。管住它的规矩在 4.5（"不记"的第二条）。
10. **名字**。一次搜索打开规则前提里的 `⋀` 时，给每个绑定变量起一个新名字的自由变量（`open_premise`）。
    这些自由变量出现在目标的形式里，而"是不是外面正在解的"是按形式逐字比的（第 7 项）。所以名字不只是印出来的样子：里外两次搜索给同一个绑定变量起了同一个名字，才认得出是同一个目标。
    context 的名字表（`Variable.names_of`）随位置而变：simplifier 每进一个 λ，就往表里登记这个绑定变量名字的一个变体（`Variable.dest_abs_cterm`）。
    所以起名不读它（4.14，`6d8054d` 起在代码里）：名字只避开目标与键里各项（`key_terms`：三份前提、`call_prems`、清单每一项的命题、假设与前提）里的自由变量，取 `Name.variant (Name.internal x0)`；于是名字只取决于键与这次搜索自己走的路。
    仍随位置而变、不在键里的起名有两处（4.14 末）：本包固定变量时读的 bound 计数器与类型变量的计数器 `Fixed_Types`（`Variable.focus_params`，`bound_focus`），由那里的论证管住（名字处处一齐平移、次序不变）；
    查事实的 solver 里 `schematic_premises` 的 `Variable.focus_cterm` 取名字表，但那些名字在同一个子目标上就被消掉，不进化简。
    （此前各版写的是"只影响推导里参数的名字"，是错的；第六版的简短核对找出的。）
11. **选项**（context 一层）：`concept_fact_max_search_distance`、`concept_fact_max_solution_number`，每次搜索读；`concept_fact_goal_limit`、`concept_fact_condition_solver_goal_limit`，最外面的搜索读一次；
    `concept_fact_instantiate_rule_variables`，最外面的搜索读一次（第 2 项）；`concept_selector_simp_step_limit`，selector Simpset 的每次运行读；
    `concept_extraction_limit_in_nested`，simp 假设前提时 handler 读；`concept_fact_trace`、`concept_extraction_trace`；
    `concept_fact_solver_in_simp`，消条件里 solver `concept_fact` 读。
    每次消条件的化简步数上限不在其内：本包的调用处从选项 `concept_fact_condition_solver_step_limit` 读出来填进 `closing`，它是参数，在键里（4.3 第 4 项）。
    随位置而变的内部选项：`concept_making_form`（第 4 项、键的第 7 项）；`concept_pattern_values` 只由实例命令里的 `value_conv` 设（只有 `define_instance` 用它），一张表不会跨过它。
    `concept_fact_max_leaps` 由 `with_conditions` 读进参数 `max_leaps`，经键的第 1 项管住。`concept_fact_cache` 只给测试用来关掉缓存，不改变结果。
12. **这次调用最后数的是哪条路**（`Around` 的 `counted`，`cc6eb7e`）：全次调用共用的一个引用。告诉一个目标、带取值的一步、`made` 各把自己的路（`way`，一列条目，自己的在前、进门时的 `start_way` 在后）写进去。
    最外面的搜索被目标数的上限停下时，把它交回（`run` 结果里的 `way`），`concept_fact` 的警告与失败的话里"可能循环的规则"由它得出（`may_loop`）；别的时候交回空的。
    嵌套的搜索会改它，而且有一处数目标却不写它：为取值而跑的 solver 每给一个解数一个（`run_for_values`），这时它留着那次运行里面最后告诉的目标的路，运行里没有告诉目标时，是那次运行开始时自己写的路。
    所以一次命中若不改它，最外面那次被停下时说的"可能循环的规则"可以与没有缓存时不同。管住它的做法在 4.4、4.6。
13. **匹配处由手上的事实关掉的 concept 前提**（`discharging`，`fdc864b`）：匹配到的规则有一条不带变量的 concept 事实作前提、手上的事实沿 parent 边给得出它时，在匹配处关掉，不作为目标告诉。
    它读这次搜索自己的 context 里不带前提的条目（`Intro.entries_without_premises`：theory 的部分，与按这里的 `assumed_prems` 算掩码的 context 部分）与 theory 的数据（`below_views` 等）。
    item rules 够得着的项不再是 context 部分里不带前提的条目（第 4 项），所以不在匹配处关掉，而作为目标告诉、经 item rule 证出；读的东西不变。
    这些由键的第 3、7 项与 context 一层定下；不读这次调用的 simpset。

另有三件不是"读"，但要交代：

- **类型层给 selector 的值不起搜索**：selector 的 simproc 要的等式由 `Concept_Type.stored_value` 给，存在类型层的表里；没存的由 `value_equation` 在只有 theory 的 context 里做，只做内核推理，不走化简、不起搜索（`c4596d2` 起；2026-12-07 读代码核过）。
  所以它存没存下，不影响外面那次搜索的结果、步数与目标数。selector Simpset 的运行里由 solver 起的搜索照旧有，它们是普通的搜索，经 `run`。
- **消条件的途中起的搜索**：消条件在它那次搜索的层里跑，交给 solver 的 context 带着 `Around`。途中起的搜索（多半由这次调用的 simpset 里的 solver `concept_fact` 起）因此是普通的嵌套搜索，经 `run`：
  它们读外面各层，它们的目标数在外面各个开着的计数器上，它们碰到的东西照样记进外面各层的账（4.4），下面的规矩原样适用。
  那次消条件有步数上限时，它们的化简步数数在它自己的上限上，不数在外面的步数计数器上；没有上限时数在外面开着的计数器上（第 9 项、4.7）。
  solver 或用户的 simproc 把这种搜索抛出的 `STOP` 或 `GIVE_UP` 吞掉，不影响本方案：停没停是从计数器读的（第 8 项）；那次搜索碰过哪些形式，在它放弃之前已经记在外面各层的账上。
- **消条件的结果的记录**（`simplified`，`datatype memo`）：每次搜索自己有一份，只活在这次搜索里，记的是这次搜索自己各次消条件的结果。它不是从位置读来的东西。
  它的"没有给定理"的一种（`Open {at, bound}`）：途中没起过搜索的，在这次搜索里处处取用；起过的，只在情形（距离、规则数、正在解的条目）相同处取用（`41d86db`，4.12）。原先还要求"一次调用之内的表"是同一张，那张表随 4.12 去掉了。

### 4.3 键 【实现】

一条记录的键是七样，全部相同才算同一个问题：

1. 这次搜索的 `max_leaps` 与 `unconditional`；
2. 目标，照交给搜索的原样（按 `aconv` 比，可以带 schematic 变量；不做推广，不按化简后的形式认）；
3. 这次搜索进门时的前提，三份，都作为命题的**列表**比，要求逐项相同、次序相同：
   槽 `Premises` 里的；simplifier 手里全部的（`Simplifier.prems_of`）；simplifier 手里假设了自己的（`Simplifier.assumed_prems`）；
4. 这次调用的 `closing`：solver 用 `Simplifier.eq_solver` 比，步数上限比数值；
5. 这次调用的 simpset 里的前提，作为命题的列表比，要求相同；
6. 这次 simp 调用进来时的 simpset，按是不是同一个值比（`pointer_eq`；4.13）；
7. 这次搜索进门时的 `Concept_Type.making_form`，以及这个 context 一路上处理过的前提的清单（handler 处理的，与 `put_premise` 登记的，`hold_premises` 也经它）：每条的命题与处理的方式（拆开、只登记、并进来），照处理的先后，作为列表比。

- 第 4、5 项由最外面的搜索进门时算一次，放在 `Around` 里，嵌套的搜索从那里读。
- 第 6 项读 Pure 里的槽（`Concept.call_simpset`）。不在任何 simp 调用里起的最外面的搜索（proof method、attribute）进门时槽是空的：它先把槽填上（填的是这个 context 的 simpset，与 4.13 相同），再定键、查表。
  这与 `Concept_Type.contextual_simpset` 给的总是同一个值：只有 `put_as_selector_simpset` 写 `Replaced_Simpset`，而它在同一步里填槽（缓存代码的评审 2026-12-08 指出两处说法不一）。
- 第 3 项要三份的原因：局部前提由第一、三份得出（4.2 第 3 项）；selector Simpset 的运行带着第二份的全部；
  第二份里一条已证的事实与一条假设了自己的前提可以是同一个命题，只有后者是成立的假设，所以单比第二份不够。
- 第 3 项按列表比而不按集合比，是因为现成的 solver 按次序读子目标的前提；次序不同只是少命中。
- 第 5 项不论用哪个 solver 都比：这些前提都是消条件时 solver 读的，假设下来的那些又是消条件用的 simpset 里的改写规则（4.2 第 5 项）；而它们是这次 simp 调用进来之后才加的，第 6 项管不到。
- 第 6 项管住这次调用的 simpset 里其余的一切：用户登记的规则、simproc、同余规则、solver（4.13）。
- 第 7 项管住 4.2 第 4 项：那份清单说已有的前提留下了哪些条目；`making_form` 说这次搜索自己的消条件将要假设的前提会得到哪种待遇。
  清单由 concept B1 的文件给出（`Concept_Reasoner.handled_premises`，`6d8054d`）：handler 拆开一条定理时、`put_premise` 登记一条时（`hold_premises` 也经它）、`merge_work` 并进一份工作时，各经 `deal_with` 把一项记在表旁边，照先后排着；每一项的内容见下面"漏洞"一条的修法。
    `hold_premises` 登记的只活在不带表跑的那次转换里（4.11），不会让同一张表里的两次搜索分不开。
  - 为什么要分"拆开""只登记""并进来"：三种留下的条目可以不同（4.2 第 4 项）。
    "并进来"是 2026-12-07 重核时加的（`c4596d2` 带来的第三条路）。没能构造出键相同、只差在这一处而结果不同的两次搜索（键的第 5 项多半先不同），但记下实际走的那条路不费事，键也就照实。
  - 为什么没处理过的前提不在清单里也要紧（第六版的简短核对指出）：有两处不经 handler 就把前提交给 simplifier，现成的 solver `rewriting_tac` 与 `Concept_Type.closing_rewrite`，都用 `Simplifier.add_prems`。
    这样的前提在表里没有条目，而经过 handler 的同一条前提可以有。清单里有没有它，正好分得出。
    `rewriting_tac` 新带进来的只有成立的假设（`given` 给了 simpset 时它另把 `prems_of` 放回去，那些在这个 context 里已有各自的待遇）。
    成立的假设是 concept 前提 `⋀xs. H1 ⟹ … ⟹ C t` 里的 `Hi`，按 `is_concept_premise` 它们既不是 concept 事实、也不以 concept 事实为结论；
    所以由它造成的"没处理过"，只在 extraction rule 拆得开的命题上略过了 handler 本来有的工作，例如 `Concept.thy` 里经 `mp`、`bspec` 打开的蕴含与有界量词（concept A1 2026-12-08；8.1 第 5 条第二例照此造）。
    这样的命题只登记时也不留条目（`put_premise` 对不是 concept 事实的前提什么也不做），所以与"只登记"的比，清单把两者分开只是少命中；与"拆开"的比，条目真的不同。
  - 为什么要照先后（concept B1 2026-11-30 核对代码后答的）：两条前提都能给出同一个命题 E 时，先处理的那一条占住 E，后处理的不再登记；
    于是条目的命题相同，条目的定理所依赖的假设不同。某次拆开被 `concept_extraction_limit_in_nested`（默认 50）截断时，连条目本身都可以因先后而不同。
    原先据此说"带掩码的条目是这份清单（连同先后）与不带掩码的那部分表的函数，所以清单相同，条目连同掩码就相同"。**这不对，见下一条。**
  - **漏洞，已照下面的修法实现**（`6d8054d`；2026-12-02 对着 `834a9db` 重核时找出；早就有，不是新提交带来的；读代码得出）：
    处理一条前提时，还读当时有哪些更早的前提是成立的：带掩码的条目只在那时可用，定形式时带着 simplifier 手里的前提。
    而 simp 的 asm_full 方式先处理一个蕴含式的全部前提、再把它们放进 simpset；逐条的方式每处理一条就先放进去。所以清单同是 [P1, P2]，P2 可以在 P1 成立或不成立的情形下处理，留下的条目可以不同。
    修法（本会话提的，concept B1 2026-12-02 读代码核过并补了三点，没有运行）。清单的每一项是：
    - handler 拿到的那条定理的命题（可以是一条前提的一部分：HOL 拆联结词的 handler 先跑），**连同它的假设**：掩码由定理的假设造出，从前提 `A ∧ B` 得的 `A` 与从前提 `A` 得的 `A` 可用的地方不同；
    - 处理的方式（拆开、只登记、并进来）；
    - 处理它时 simplifier 手里的前提：handler 拿到的 context 的 `Simplifier.prems_of`（不是 `assumed_prems`：定形式读的是前者），按列表比，要照次序（后加的规则先试）。
    那时的 simpset 里有哪些规则、先后如何，由进来时的 simpset（键的第 6 项）与这份列表定下：前提列表的次序改统一之后，它就是规则加入次序的反序（4.13）。
  - 同类而更少见的一处（concept B1 读代码后说会发生，举不出例子；做法已定）：handler 的工作里可以起搜索（定形式时 selector Simpset 里带条件的等式）。
    这次 simp 若在某次搜索的工作里（一次消条件，或 selector Simpset 的一次运行，例如给一个目标定形式时），那些是嵌套的搜索，给出什么可以取决于那里的深度与外面正在解的目标，条目也就跟着不同。
    让它们作为最外面的搜索来跑不行：目标数的计数与"外面正在解"的判断正是让"消条件、simp、前提、形式、条件、消条件"这条链停下来的东西（concept B1）。
    做法：handler 拿到的 context 里有 `Around`（这次 simp 在某次搜索的工作里，同上），而且它的工作里真起过搜索时，这一项带上一个新的编号，于是它和别的项都不相等，只是不命中，不用为它另记账。
    用户自己的 simp 里，handler 起的搜索是最外面的，不带编号（concept B1 2026-12-02 同意，范围是它定的）。
    怎样知道起过搜索（concept A1 2026-12-07 定）：`concept_type.ML` 里一个单独的 `Proof_Data`（handler 在 `concept_reasoner.ML`，比 `concept_search.ML` 先装载，看不见那里的 `Search_Counter`）。
    `noting_searches f ctxt` 用一个新的记号跑 `f`，交回结果连同"有没有起过搜索"；`run` 进门时、查表之前就设它，因为一次命中代表一次本来会起的搜索。concept E 的 `Search_Counter` 照旧：那个拦下搜索，这个只记下。
    要数的是：搜索的工作里的 handler 调用有多少、其中起过搜索的有多少；后者占得多，就改为记账。
    **数过了，不改**（concept A1 2026-12-08，`ai-artifacts/concept_A_prototype/handler_count/`）：材料是 `concept_cache_measure` 的 9 个目标（照现在的视图改写过）各 5 种方法、simp 里带与不带 solver（90 次运行），加上包里的三个测试 session。
    搜索的工作里的 handler 调用 55 次，没有一次起了搜索；那里的嵌套搜索 121 次，键里没有一项带编号。只有缓存自己为这种情形造的测试里有（32 次 handler 调用；35552 次嵌套搜索里的 8 次）。
    两点保留：样本小（那 90 次运行里根本没有嵌套搜索）；concept B1 举的可能多见的一种（条件自己是蕴含式、前提是 `subgroup K G` 这样的事实，激活时碰到有来源的实例项）多半不在这批材料里。
    有那样的材料时再数一次（concept B1 同意）。那时若占得多，"改为记账"还没有设计，是设计上的改动，报作者定。
  - **为什么不直接比"表是不是同一个值"**（`pointer_eq`，不用清单，也就没有上面这些漏洞）：命中可能少到三分之一。
    用 2026-12-01 的测量数据算：能答的 171 次里，此前那次之后没有 handler 动过、或手里没有前提，因而表多半还是同一个值的，是 55 次。这是粗略的下限，别的 116 次里还有多少是同一个值，数据看不出。
  - 比整份清单，不只比这次搜索的局部前提里的那些：简单，而且准；清单里有一条对这次搜索不成立的前提时，只是少命中。
- **context 一层的东西不进键** 【已定，第 3 节第 3 条】：context 的假设、intro table 里由 context 的事实得来的部分、查找表、各个选项，extended_cong 在 simpset 之外登记的三样（4.13 末）。
  消条件里 HOL 的 unsafe solver 拿到的查找表（`with_facts_in_hand`）也属于这一层：查找表只由 `extract_concepts` 与 `hold_premises` 那次转换写（后者表已拿掉，4.11）。

为什么前提要"相同"而不是"包含"：多一条前提，就多出条目与规则，搜索走的路和花费都可能不同。
实测（`ai-artifacts/concept_cache_measure/`，2026-11-28）：45 次 tactic 运行里的 450 次搜索，"此前在更少的前提下证出过"的只有 6 次（1%）。

### 4.4 一条记录里有什么 【实现】

- **结果**：`run` 交回的值，原样，连同它给测试看的两个数（`keys`、`goals`）与 `way`（4.2 第 12 项；只有被停下的最外面的搜索不是空的）。各种都记：不留条件证出、带条件、找不到方案；
  最外面的搜索被目标数的上限停下时交回的也记（已有的方案连同"收集被打断"，或"被停下"的失败）。
  （实测里，与此前某次完全相同的搜索，那次失败的占 29%，那次证出的占 9%：失败必须记。这是 2026-11-28 用替身 simproc 量的；2026-12-01 用真的 simproc `concept_fact` 重量，次数相同，见第 9 节。）
- **化简步数**，一个数：这次搜索期间在它进门时开着的步数计数器上数了多少。量法见 4.7。
- **目标数**，一个数：这次搜索连同它里面的搜索一共告诉了多少个目标，也就是它在进门时开着的目标数计数器上数了多少（`searched` 今天已经算出的 `goals`）。
  数掉的目标不放回，所以一个数就够。被拒的那一个也数在内：被自己那次调用的上限停下的最外面的搜索，这个数是上限加一。
- **起点与探到多深**：这次搜索起点的 `start_steps + start_dist`；以及这次搜索里每一次深度判断处的 `steps + dist` 的最大值减去起点。深度判断有两处：
  有子目标的一步走到 `steps + dist >= max_search_distance`，不论判断让不让它走；进门时的那一次，这时 `steps + dist` 取这次搜索自己的起点。
  进门的那一次每次搜索都记（嵌套的搜索在那里真的有一个判断；最外面的搜索从 0 起，记了也无妨）。所以"探到多深"从不小于 0，一条一步深度判断都没走到的记录也有定义。
- **有没有碰过带条件的一步**：指有一步走到了 `eff' >= max_leaps` 的判断，不论判断让不让它走。因为搜索不要条件而被直接跳过的步不算。碰过的话再记起点的 `start_dist`。
- **碰过的形式**：这次搜索里每个给了形式的目标的形式的命题，在看它是不是外面正在解的之前就记下，作为一个集合。
  记形式的命题，是因为今天的 `tell` 正是拿它去同外面各层正在解的目标相比；搜索改了比法，这里跟着改（第 9 节第 4 步）。
- **最后写进 `counted` 的路**（4.2 第 12 项）：这次搜索连同它里面的搜索最后写进去的那条路，去掉末尾进门时的 `start_way` 那一段；这次搜索什么也没写的（进门处就结束的），记"没有"。
  做法（concept A1 实现的）：账里有一项"写过 `counted` 没有"；写过的，记 `counted` 此时的值去掉末尾 `start_way` 的那一段，没写过的记"没有"。

"探到多深"、"碰过带条件的一步"、"碰过的形式"、"写过 `counted` 没有"这四样是**这次搜索连同它里面所有嵌套搜索**合起来的。做法是**边走边往外写**：

- 每次搜索有一本账（探到的最深处、有没有碰过带条件的一步、碰过的形式、写过 `counted` 没有），都用绝对的数记。
- **记一笔是一个函数**：它拿一本账，把它并进这次搜索自己的账，和它外面每一层搜索的账。外面各层的账经 `Around` 传下来。
  - 搜索途中发生一件事（给一个目标定了形式；到了一次深度判断或 `max_leaps` 的判断），就是用只有这一项的一本账调这个函数。
  - 命中一条记录，就是把那条记录的账平移到取用处之后调这个函数：深度加上取用处的 `start_steps + start_dist`。
  - 所以一次命中不可能只并一部分。
- 里面的搜索不论怎样结束（正常交回、`GIVE_UP` 被外面接住或被 solver 吞掉、包着它的单元到了步数上限、被目标数的上限停下），它碰到的东西都已经在外面各层的账上。
- 账不随任何放回而放回。（`Concept_Type.restoring`、`with_restoring` 只为"一次调用之内的表"而设，随 4.12 去掉。）
- **记一笔的花费只随这一笔的大小，不随积累的账的大小**：每告诉一个目标都记一笔，一次搜索要记上千笔，而积累的"碰过的形式"可以很大、项又很深。
  `Table.merge` 是把第二张表逐项加进第一张（`table.ML` 的 `join`），所以并"碰过的形式"时积累的那张放在前面、这一笔放在后面。
  写反了花费就是目标数的平方：concept A1 2026-12-08 验证时找到过一处写反的（`join_books`），`Goal_Bound_Test` 里一次 1000 个目标的搜索带缓存要 20 秒，没有缓存的 `26f978c` 是 3 秒；换过次序后是 3.3 秒。
- 化简步数与目标数不用另外记账：它们数在 context 里开着的计数器上，外面每一层搜索量自己的步数与目标数用的正是这些计数器（4.7）；命中时付的数也数在上面。

### 4.5 什么时候能记、什么时候能取 【实现】

**一条记录能记在哪里、能取在哪里，问的是同一句话：这个位置对这次搜索有什么影响。** 位置的影响有两样，各有一条判断：

- **外面正在解的目标。不相干**：这次搜索碰过的形式里，没有一个是这个位置外面各层正在解的。
  不成立，说明这次搜索（或它里面的某次搜索）因为外层放下过目标，它的结果取决于外面当时正在解什么。
- **起点有多深。放得下**：这个位置的 `start_steps + start_dist` 加上"探到多深"，小于 `max_search_distance`。
  不成立，说明有一步被深度上限拦下了，或这次搜索自己、或它里面的某次搜索因为起点太深而直接结束了；它的结果取决于起点有多深，此外不取决于键与别的核对管不住的东西。

**记**：搜索自己所在的位置"不相干"才记。"放得下"不成立的也记，连同它的起点（4.4）。

**取**：取用处的位置"不相干"；并且，记下时"放得下"的记录，取用处也要"放得下"；记下时"放不下"的记录，只在起点（`start_steps + start_dist`）与记下时相同的地方取。

- 记"放不下"的搜索有什么用：消条件在搜索的层里跑之后，同一层的两个条件会在同一个起点问同一个目标，第二次因此命中。
  那种嵌套搜索的个数随深度成倍增长的规则集（8.1 第 8 条的例子），真正做的搜索变成随深度线性增长。
- 查表在进门的深度判断之前。起点已经到了上限的取用处：能取的只有在同一个起点记下的记录，它们记的正是在那里的结果（多半是在进门处就以"没有方案"结束）。

此外，下面这些搜索不记：

- 以异常结束的：`GIVE_UP`、`STOP`、`EXCEEDED`、中断、错误。
- 正常交回结果、但这时进门时开着的步数计数器里有到了上限的（`Simp_Steps.room` 问进门时的 context，答的是负数）。
  `closing` 没有步数上限时，消条件的步数数在外面的计数器上；solver 若把外面计数器抛的 `EXCEEDED` 吞掉，搜索仍能交回一个值，而这个值取决于外面还余多少步。
  目标数不用这一条：嵌套的搜索那时抛 `STOP`（`unless_stopped`）。
- `concept_fact_trace` 或 `concept_extraction_trace` 开着时：不查也不记。这样带 trace 的一次调用印出的东西是完整的，不用为"从缓存取的"另写文案。
  `contrib/concept` 的 `26f978c` 起，`searched` 与 `run` 在结果与计数之外多交回"找不到方案时要说的话"，只在 trace 开着、没找到方案时有内容；所以记录不存它，命中时交回什么也不说的那一份。

**被目标数的上限停下的搜索不用另设规矩**。嵌套的搜索被停下时不交回值（4.2 第 8 项），所以不记。
交回了值而被停过的只有最外面的搜索，停它的是它自己那次调用的计数器，它的记录的目标数是上限加一（4.4）。
嵌套的取用处都付不起它（4.6 第 3 条）：取用处所在的那次调用，计数器的上限相同（选项属于 context 一层），而且已经数过目标，余下的不到上限加一。在那里真的搜索不会交回这个值。
最外面的取用处可以取它：同样的键、同样的上限、同样从 0 数起，重新搜索会在同一处被停下、交回同一个值。被上限停下的搜索正是最贵的一种，值得记。
（不能按 `run` 交回的 `cut_short` 来判断"被停过"：那个值是过滤过的，距离为 0 或只要一个方案时被停下的搜索交回的是 `cut_short = false`。）

### 4.6 取的时候还要核对什么、付什么 【实现】

进门时，键相同的记录里，取第一条同时满足下面各条的：

1. 不相干，深度对得上（4.5 的"取"）。
2. **距离对得上**：那条碰过带条件的一步的话，取用处的 `start_dist` 要与它记的相同。没碰过的不看。
3. **付得起目标数**（取用处是嵌套的搜索时）：`Goal_Count.room` 问取用处的 context，答的数不小于那条的目标数。这一条的意思正是"在这里重新搜索，不会有一个目标被拒"。
   取用处是最外面的搜索时不核对、也不付：它的目标数在它自己新开的计数器上，context 里已有的计数器它不用（`run` 让这次调用的计数器顶替它们）。
   键相同的记录若是最外面的搜索记的，两处的上限相同（选项属于 context 一层），重新搜索会数出同样的数、停在同样的地方；若是嵌套的搜索记的，它没有被拒过，目标数不到上限，从 0 数起更不会被拒。4. **付得起化简步数**：`Simp_Steps.room` 问取用处的 context，答的是 `NONE`，或不小于那条的步数。最外面的与嵌套的取用处都核对。

都满足：嵌套的取用处用 `Goal_Count.charge` 付那条的目标数；`Simp_Steps.charge` 付那条的步数；把那条的账平移之后记一笔（4.4）；
嵌套的取用处，那条记了"最后写进 `counted` 的路"的，把 `counted` 设成那条路接上取用处的 `start_way`，记的是"没有"的不动它（最外面的取用处不搜索，也就没有这次调用的 `counted`）；交回记下的结果，连同记下的 `keys`、`goals` 与 `way`；结果里不属于目标的 schematic 变量换上新的编号（4.9）。

**有一条不满足就不取，照没有这条记录那样真的搜索一遍。**

- 这样，碰到上限的情形总是由真的计算去碰，停在哪里都与没有缓存时相同，不用去模仿。
- 能取的情形里，重新搜索一遍会走完全相同的路、数完全相同的数、不碰任何上限，所以交回记下的结果、付记下的数，与重新搜索没有差别。

### 4.7 化简步数与目标数怎样量 【实现；函数都在 `src/Pure/simp_steps.ML` 的 functor `Bounded_Count` 里，`Simp_Steps` 与 `Goal_Count` 是它的两个实例】

化简步数：

- 搜索进门时在自己的 context 上开一个 meter（只在真的搜索时开：有表、trace 关着、没有命中）：`Simp_Steps.meter ctxt0` 交回一个带着新计数器的 context 和一个读数的函数。meter 没有上限，从不拒绝。
- 这次搜索此后都在那个 context 上做。它起的 selector Simpset 的运行、里面的嵌套搜索，每一步都数在这个 meter 上，不论那次运行怎样结束。
- meter 只在 `run` 里面开，也就是目标数的计数器已经开着的地方（最外面的搜索开在 `counting_alone` 之内），不开在别的代码外面：
  meter 也算一个开着的计数器，handler 见到开着的计数器就不并登记过的工作、改为拆开（4.2 第 4 项的 `outside_work`）。开在 `run` 里面不改变什么，因为那里本来就有目标数的计数器开着。
- 有步数上限的消条件不数在上面（它在自己新开的计数器上单独跑，外面的计数器连同 meter 都不带进去）。这正对：这种消条件的步数别人读不到，命中时不用付。
  它途中起的嵌套搜索（4.2 末）在那次消条件的 context 里开它自己的 meter；那次搜索命中一条记录时，`room` 问的、`charge` 付的都是那次消条件自己的上限。
- 没有步数上限的消条件数在它所在处开着的计数器上（4.2 第 9 项），所以也数在这次搜索的 meter 上：记录里的步数包括它们，命中时照付，与真的搜索数的相同。
- 出门时读数，就是记录里的步数。量的不是"最里面那个计数器涨了多少"：没有计数器开着的地方（用户的 `simp` 直接起的最外面的搜索）那样量出来是 0。
- 命中时：`Simp_Steps.room` 问付不付得起（它答的是 `charge` 不抛 `EXCEEDED` 能收下的最大步数，忽略 meter），付得起才 `Simp_Steps.charge`。外面各层搜索的 meter 就在取用处开着的计数器里，付的时候自然数上。
- 约束（`generic_mksimps` 的评审加的）：带着 meter 的 context 上不得 fork 出去做化简，计数器是不带同步的引用。一次搜索内部没有并行，meter 是每次搜索在自己的任务里开的。

目标数：

- 不用另开 meter。每次搜索进门时 context 里总有开着的目标数计数器（至少是这次调用的那一个），一个目标数在每一个开着的计数器上，
  所以"最里面那个开着的计数器，出门时的读数减进门时的"就是这次搜索连同它里面的搜索告诉的目标数。`searched` 今天已经这样算出 `goals`。
- 与步数不同，消条件里告诉的目标照样数在外面的计数器上（`solver_context_of` 不去掉目标数的计数器），所以记录里的目标数包括这次搜索自己的消条件里告诉的。
- 命中时（嵌套的取用处）：`Goal_Count.room` 问付不付得起，付得起才 `Goal_Count.charge`。付了之后外面各层的读数与真的搜索一遍相同。
- 为什么先问、付不起就真的搜索，而不是直接 `charge` 让它在付到一半时抛 `STOP`：真的搜索在被拒之后、把 `STOP` 交出去之前，还可能花化简步数（内核交回已有的东西，条件被读），
  这些步数数在外面开着的步数计数器上。直接抛 `STOP` 就少了这些步数。付不起就真的搜索，停在哪里、留下什么都由真的计算决定，不用论证。

### 4.8 推导里惰性的值 【`run` 不求它们：由作者 2026-11-30 03:35:39 的决定得出】

- `run` 交回的推导里，每个解法的 `rule` 是惰性的值，建定理时（`tidy`、`prove`，经 `Intro.derivation_terms`）才求。别的都是现成的值。
- 缓存只关心一件事：求一个 `rule` 会不会花化简步数、会不会起搜索。会的话，同一个推导被第二个人拿去建定理时这些值已经求过，"命中之后建定理"就比"重新搜索再建定理"花得少，账不平。
- 作者 2026-11-30 03:35:39 UTC 定（在会话 concept 0 里，`CONCEPT_NO_EXTENSION_PLAN.md` 第 1 节第 9 条）：`concept_fact` 的搜索里不按等式接，`match_rule` 里经 `Concept_Type.truncate_eq` 的那一支整个删去。
  同日 08:54:02 又定（同一文件第 1 节第 11 条）：搜索把 major parent 当作普通的视图。于是匹配只剩"照写出来的样子"一种，只做代入与 resolution（那份文件的 2.3、2.11）；
  沿 major 链往上的每一层是搜索的又一个目标，像别的目标一样给形式、数步数、记进这次搜索的账（4.4），缓存不用为它另设什么。
- 所以那一支删去之后，求一个 `rule` 只做内核推理（代入、resolution），不动任何化简步数的计数器，也到不了 `run`。谁先求、求几次都不影响花费。
  **`run` 不在交回之前求这些值；原先计划的函数 `force_rules` 不做。**
- 那一支今天（`40f3dd0`）还在代码里，求经它匹配的规则会花化简步数。缓存排在重写之后实现（第 9 节），那时它已经删去，所以缓存不为它设任何规矩。
- 重写加的那一步（形式与写法不同的目标通到"形式那个目标"，4.12）用的等式在告诉目标时就已算好，不是惰性的值（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 4.4）。
- **命中之后重造定理：量过了，不做**。调用方每次仍从推导重造定理（`prove` 每次新做一个 `tidy`）。在记录旁留一个晚造的定理可以省下这笔，
  但造定理读取用处的 context（`Concept_Type.fixing` 固定变量），留下的定理能不能在别处交回要另行论证。原定"先量命中时 `prove` 占多少，占得多再定"（B 区设计小组 2026-12-07 `final_judge.md` 2.3 第 6 项）。
  concept B2 2026-12-09 量的（cslh19，单线程，移植的 HOL-Algebra 202 次方法调用，缓存 `6d8054d`；`ai-artifacts/concept_B_prototype/port/b2lazy/REPORT_prove_at_cache_hits.md`）：
  命中 278 次，其后的 `prove` 共 5.69 毫秒（每次约 21 微秒，计时器自己的花费算在内，是上限），占有命中的 56 次调用（共 168.04 毫秒）的 3.4%，占全部 202 次（3156.3 毫秒）的 0.18%；`prove` 里不起搜索。
  所以不在记录旁留定理。

### 4.9 "结果一样"的确切含义 【实现】

在前提（第 3 节第 3 条）成立时：

- 交回的值相同：同样的方案、同样的条件、同样的定理。
- 花费相同：各个开着的目标数计数器与化简步数计数器上数掉的量相同。所以一次调用碰不碰到目标数的上限、在哪里碰到，有没有缓存都一样；缓存只省时间。

例外：

- **参数的名字**：今天的代码里是一处漏洞，不只是印出来的名字不同（4.14）。4.14 的修法做了之后，键相同、走的路相同的两次搜索给参数起的名字相同，这一条不是例外。
- **规则留下的变量的编号**（第六版的简短核对指出）：命中时换新的编号，所以这一条不是例外。
  一条规则匹配之后留下的 schematic 变量，编号取自全局的 `serial ()`（`match_rule` 里的 `fresh_index`）；为变量取值的运行给出的解里，留下的与新带来的变量也取这样的编号（`solutions` 里的 `Intro.fresh_index`），它们进到取的值、前提与消掉条件的定理里。
  真的搜索每次给新的编号；命中若交回记录里的编号，同一条记录命中两次，两处的结果共用同一批变量。今天的入口碰巧看不出（`prove_subgoal` 重新编号，selector Simpset 与消条件拿到的结果里没有这种变量），但这条性质要靠构造成立，不靠清点今天的入口：
  concept A1 提过省掉换编号，作者 2026-12-07 13:06:30 UTC（会话 concept A1）问「这不就打破了缓存机制的不变量了吗？会导致缓存机制在并行下不稳定，对吗？有办法修复吗？」，A1 随即撤回（并行的任务共用一张表）。
  做法（concept A1 2026-12-07 实现，整个 `Concept_Cache_Work` 通过，8.1 第 18 条、8.2 的变异照预期）：
  - 记录多一项，惰性：搜索找到的东西里不属于目标的 schematic 变量与类型变量的编号，按先后。从手头的项读（目标、wrapper 的假设、条件、消掉条件的定理、顶层的 `closed`），不造惰性的值；第一次命中时才算，从没被取的记录不花这份力。
  - 命中时这份清单是空的，结果原样交回；否则每个旧编号按先后换一个 `Intro.fresh_index` 给的新编号，用 `Intro.map_derivation` 映射结果：项直接换，定理用 `Thm.instantiate`；惰性的定理（一步的规则、selector Simpset 的等式）用 `Lazy.map`，命中时一个也不造（4.8），造出来时才带上同一张对照表给的新编号。
  - 目标自己的变量不换（从 ML 调的搜索，顶层目标可以带变量）。
  "规则留下的变量取什么值"那一批不改变这一条（concept A1 2026-11-30）：得了值的变量从那一步里消失；仍留着的沿用 `match_rule` 给的编号，它也在那个子目标的形式里，
  所以带着这种变量的子目标每次运行各不相同，命中只会发生在它上面的那次搜索，换编号换的就是那条记录的结果里还留着的。
- **simpset 里规则的先后**：键的第 5 项按列表比这次调用的 simpset 里的前提，但同一列前提可以分几批假设进去，由它们做出的规则在 simpset 里的先后可以不同（4.13）。先后不同时，一次消条件先试哪条规则可以不同。
  **这是 concept 那棵树 `7718fa9` 之前的情形；次序改统一（第 3 节第 22 条、4.13）之后，这一条不再是例外。**
  例子（2026-12-03 在 concept 那棵树的 HOL heap 上跑过，只用普通 HOL，不涉及搜索）：Q1 是 `∀x. p x ⟶ f x = g x`，Q2 是 `∀x. q x ⟶ f x = h x`，`p a`、`q a` 成立；
  `Q1 ⟹ Q2 ⟹ R (f a)` 化成 `R (g a)`，`Q2 ⟹ (Q1 ⟶ R (f a))` 化成 `R (h a)`，两处在 `R` 那里的 `prems_of` 都是 `[Q1, Q2]`。
  在 `7718fa9` 的 heap 上，两处化出的照旧是 `R (g a)` 与 `R (h a)`，`prems_of` 分别是 `[Q2, Q1]` 与 `[Q1, Q2]`。
- **auto_sledgehammer 的 fastforce 分支与 Minilang 的 agent 化简里"只用一次"的规则**（4.13 末；作者定为接受，第 3 节第 21 条）：一次消条件可以把这一次用掉；命中跳过那次消条件，这一次就留给了用户的 simp，于是结果可以不同。
- **包外的工具自己起的名字**（4.14 末；作者 2026-12-07 接受为例外）：搜索里跑的包外代码（例如 `lin_arith` 的 `variant_fixes`）从 context 的名字表取名，随位置变，本包管不到；
  只有这样的工具的结论依赖它自己起的名字时，键相同的两处才会不同。
- **时间**。有缓存更快，原先超时的可能不再超时。连带的一处：auto_sledgehammer 把"搜索花了多久"存下来当以后重放的时限，见 6.2。

### 4.10 表、槽、范围 【形状出自第 3 节第 1 条；表套在哪里由第 3 节第 16–19 条得出；其余是实现】

放在 `concept_search.ML` 里：

```ML
structure Cache = Proof_Data
(
  type T = record list Termtab.table Synchronized.var option;
  fun init _ = NONE;
);
```

- 键里的目标作 `Termtab` 的键，其余六样在记录里比。
- `Synchronized.var`：纯缓存不改变结果，所以所有任务共用一张表。两个任务同时没命中、各搜索一遍、各记一条，没有冲突。
- 交给 selector Simpset 与 solver 的 context（`inside`）带着表，嵌套的搜索由此拿到同一张。
- 这次搜索自己的 context 带不带表都一样：没有搜索从那里起。实现时不特意去掉。

**一张表可以套在哪里**：任何一段"context 的假设、事实、选项不变"的执行外面，不管里面换不换 simp 规则（规则由键的第 6 项管）。表在四种地方开：

1. **`with_concept_cache`**（4.11）：调用方包住一段执行。总是新开一张空表，退出时把槽放回进来之前的样子。
2. **simp 的入口**（4.13）：有表开着就用它；没有，就为这一次 simp 调用开一张。
   一次 simp tactic 的各轮（looper 之后的再化简、`simp_all` 的各个子目标）在同一张表里。入口交回的是 tactic 或定理，不交回 context，所以没有"放回槽"这一步。
3. **最外面的搜索进门时**（`run`）：槽里有表就用；没有就新建一张，只活在这一次调用里。不在任何 simp 调用里起的搜索（proof method、attribute、ML 调用）靠这一条，范围与今天"一次调用之内"相同。
4. **一次 tactic 调用的入口**（`Concept.tactic_entry`，4.11）：没有表才新开一张，不填 simpset 的槽（每次 simp 调用、每次最外面的搜索照旧填自己的）。用在两处：
   - `clasimp.ML` 的六个入口（`clarsimp`、`auto`、`force`、`fastforce`、`slowsimp`、`bestsimp`；concept 的树 `394ade4`，作者签的，见下面"没有人包的 `auto`"一段）。
   - `concept_fact` 的方法与 attribute（`concept_fact_tac`、`prove_subgoal` 里的 `with_assumed_cache`，`contrib/concept` `6ddbc4f`，concept B1 2026-12-09；concept B2 2026-12-08 定，作者交它裁定）：子目标有前提时照旧不带表（4.11），没有时用 `tactic_entry`。
     一次方法调用可以起两次最外面的搜索：主搜索，与它外面给目标定形式时起的。后者经 selector Simpset 的 solver `concept_condition`（`concept_fact.ML`，用 `solve_fact_tac` 证基础 concept 的条件，那是一次搜索；本会话读代码核过）：
     `general_tac` 里 `instantiations` 的 `through_form` 给目标定形式（`Form.of_goal`、`selector_conv`）时，目标带 schematic 变量、照原样不能不留条件地证出、它的形式要用一条带基础 concept 条件的 selector 规则，就会起，重做主搜索里做过的一次搜索。
     concept B1 造的这种目标上，改之前一次调用做 3 次搜索，改之后 2 次，与外面包一张表时相同（`tests/Reasoner/Call_Table_Test.thy`，session `Concept_Reasoner_Test`，在改之前的代码上失败）。concept B2 量过的材料里没有这样的目标。

由此：

- 没有人包的地方（重放存下的方法文本的每一步、用户手写的 `by simp`、AoA 的证明存储的重放）每次 simp 调用之内也共用。
- 没有人包的 `auto`、`fastforce` 等：`clasimp.ML` 的入口（第 4 种）给整次调用一张表，它们里面的各次 simp 调用共用。
  改之前是每次 simp 入口一张：`auto` 的每个 wrapper 每次应用都新造它的 simp tactic（`clasimp.ML` 47–53），深度搜索每一步都重新入 simp，失败的消条件按入 simp 的次数重复（同一份 final_judge.md 2.3 第 7 项）。
  "一次 simp 入口"是 `simp_tac ctxt` 求值的那一下：`ALLGOALS (simp_tac ctxt)` 只入一次；`fastforce` 在 `fast_tac ctxt` 求值时就造好每一步的 tactic，整个调用也只入一次（8.3）。
  **作者签了**（2026-12-08 14:18:17 UTC，在会话 concept B2 里：「我签，可以改」；原话本会话核过）。**改了，构建测过（8.3），作者批准后提交为 concept 的树的 `394ade4`**（分支 `Isabelle2026/concept`，连同其下 concept D 的 `cfc7197` 经作者许可推送了）：
  Pure 的 `concept.ML` 加 `Concept.tactic_entry`（没有表才新开一张，不记 simpset；`simp_entry` 改由它做开表的那一半），`src/Provers/clasimp.ML` 的 `clarsimp_tac`、`mk_auto_tac`、`force_tac`、`fast_force_tac`、`slow_simp_tac`、`best_simp_tac` 进门调它。
  于是没有人包的 `auto` 这类调用一次一张表，这是上面"表在四种地方开"的第 4 种（与 simp 的入口同一类）。测试在 8.3 的 `Callers_Concept` 第 2 例。量的数与理由：
  **量过了，两份材料的结论不同，concept B2 2026-12-08 带给作者定**：
  - 真实的材料（`ai-artifacts/concept_B_prototype/port/b2nat/REPORT_cache_scope.md`；真的缓存 `6d8054d`，cslh19 两次构建各 8 轮）：移植的 HOL-Algebra 里，起 concept 搜索的没有人包的 `auto`/`fastforce`/`clarsimp` 调用 16 次、最外面的搜索 90 次；
    一张表套整次调用比每次 simp 调用一张，多命中 0 次，时间 1827.2 对 1831.6 毫秒，在两次构建之间的波动以内，结果处处相同。那批材料里这类调用多半只调一次 simp，重复的问题前提各不相同。
  - 构造的材料（`ai-artifacts/concept_B_prototype/port/b2lazy/REPORT_known_k5.md` 第 5、6 节；替身缓存、旧的基，按键比）：一个 `auto` 在不同 simp 调用里重复一模一样的搜索的几组，时间省 17% 到 28%（例如 135.4 → 112.3 毫秒）；别的组在 ±0.7% 以内。
  - 理由（B2 的，本会话同意）：作者定的范围是一次 tactic 调用（第 3 节第 13 条），没有人包的 `auto` 却是每次 simp 调用一张表；入口"没有表才新开"让实现合上这个范围，与 `Concept.simp_entry` 对 simp 做的一样。改动是 `clasimp.ML` 几个入口各一行，加 Pure 里一个导出的函数，HOL 要重建。
  - 只帮得上没有人包的调用（人写的 `by auto` 等及其重放）；Minilang 的四处与 auto_sledgehammer 都已整体包着（6.1、6.2）。
- 本包拿掉表的那几段（4.11）里面：selector Simpset 的每次运行、每次消条件都是一次 simp 入口，每次最外面的搜索也各开一张，于是各自有一张只活在那一次里的表。
  这没有问题：那样一段之内 intro table 只经 handler 变，而那由键里的前提与第 7 项管着。
- 一张表活着的期间 context 一层的东西变了（前提被违反）的后果，见第 5 节。

### 4.11 Pure 里的函数，与本包拿掉表的地方 【已定放在 Pure，第 3 节第 7、17 条；Pure 的部分已在 concept 的树里；其余是实现】

为什么要放进 patch：`Minilang.thy` 只 import `HOL.List` 与 `Auto_Sledgehammer`，`Auto_Sledgehammer.thy` 只 import `HOL.Sledgehammer` 与 `Performant_Isabelle_HOL.SSymb`，都不 import theory `Concept`。
试编译是在装载它们的那一刻做的，那一刻看得见的只有 Isabelle 自己的 heap 里的东西。

**Pure 的这一部分已经在那棵树里**：concept 私有树的提交 `45e26d2`（2026-11-30，分支 `Isabelle2026/concept`），在 concept A1 的合并 `a79674e`（带进 functor `Bounded_Count`）之上。
它与那次合并一起构建过：Pure、HOL、concept A1 的测试 session `Concept_Search_Work` 都通过；HOL 用了 0:06:14（cpu 0:11:53），改动之前在 `c1ed659` 上两次是 0:06:23 与 0:07:21，看不出变慢。
三个文件都属于 concept 的 patch（钩子用的 `src/Pure/hooks.ML` 本来就是 concept 的 patch 带进来的，基础 feature `generic_mksimps` 没有它）。

`src/Pure/concept.ML` 里（先例是同一个文件里的 `Instantiation_Rewrite`）：

```ML
val call_simpset: Proof.context -> Raw_Simplifier.simpset option
val note_call_simpset: Raw_Simplifier.simpset -> Proof.context -> Proof.context
datatype cache_slot = New_Table | Table_If_None | No_Table
structure Cache_Slot: HOOKS
  where type arg = cache_slot
  and type state = Proof.context * (Proof.context -> Proof.context)
val with_concept_cache: (Proof.context -> 'a -> 'b * Proof.context) ->
  Proof.context -> 'a -> 'b * Proof.context
val without_concept_cache: (Proof.context -> 'a -> 'b * Proof.context) ->
  Proof.context -> 'a -> 'b * Proof.context
val simp_entry: Proof.context -> Proof.context
```

- `call_simpset`、`note_call_simpset`：这次 simp 调用进来时的 simpset 的槽，空着才记（4.13）。
- 钩子 `Cache_Slot`：session `Concept` 对一个 context 里表的槽做三件事之一（新开一张空表；没有表才新开；拿掉），并给出把槽放回原样的函数。
- `with_concept_cache`（`New_Table`）、`without_concept_cache`（`No_Table`）：类型都是作者给的那一个，都把交回的 context 的槽放回进来之前的样子。
  进来之前没有表，放回就是删除；外面已经有表（嵌套），外面那张原样回来。纯函数式，没有"关闭"的动作；`f` 以异常结束时没有东西要收拾。
- `simp_entry`：没有登记钩子时原样交回 context；否则记下 simpset（空着才记），再按 `Table_If_None` 过一遍钩子。
- `tactic_entry: Proof.context -> Proof.context`（2026-12-08 加，作者签的 `clasimp.ML` 改动用它，4.10；concept 的树的 `394ade4`）：只按 `Table_If_None` 过一遍钩子，不记 simpset；`simp_entry` 开表的那一半就是它。
- theory 没有 import `Concept` 时没有钩子，这些函数什么也不做。

`src/Pure/simplifier.ML`：两个入口 `generic_simp_tac` 与局部的 `simp` 进门第一行 `val ctxt = Concept.simp_entry ctxt0`。

`src/Pure/raw_simplifier.ML`：`put_solvers: solver list * solver list -> Proof.context -> Proof.context`，放在 `set_solvers` 旁边，把 unsafe solver 与 solver 两张清单照给的设上（4.13 用）。`SIMPLIFIER` 的签名 `include RAW_SIMPLIFIER`，所以它也是 `Simplifier.put_solvers`。

做过的检查：构建之前，`concept.ML` 新增的部分在 isabelle-mcp 里原样拷进一个 theory 做了类型检查与行为的探针（`with_concept_cache_review/probe/Probe_Cache_Slot2.thy`，不提交）：
挂上钩子后，入口记下 simpset 并开一张表；里面换了规则再进一次入口，表与记下的值都不变；被包装的调用里入口用开着的那张；`without_concept_cache` 里没有表，那里的入口各开各的；出来之后槽与进来之前一样。
构建之后，在新的 heap 上核过（`isabelle ML_process -l HOL`）：各函数的类型如上；没有登记钩子时 `simp_entry` 不记 simpset，`with_concept_cache` 只是调用被包的函数。

`concept_search.ML` 里挂的钩子（concept A1 写的，`6d8054d`，与下面相同）：

```ML
val _ =
  Theory.setup (Context.theory_map (Concept.Cache_Slot.add 0 (fn what => fn (ctxt, put_back) =>
    let fun new () = SOME (Synchronized.var "concept_cache" Termtab.empty) in
      (case what of
        Concept.New_Table => (Cache.put (new ()) ctxt, Cache.put (Cache.get ctxt) o put_back)
      | Concept.Table_If_None =>
          (if is_some (Cache.get ctxt) then ctxt else Cache.put (new ()) ctxt, put_back)
      | Concept.No_Table => (Cache.put NONE ctxt, Cache.put (Cache.get ctxt) o put_back))
    end)));
```

搜索那一侧调 Pure 的两处（`6d8054d`）：

- 记下这次 simp 调用进来时的 simpset（`Concept.note_call_simpset`）：`put_as_selector_simpset` 在换上 selector Simpset 之前；最外面的搜索进门时经 `Concept.simp_entry`，像一次 simp 调用那样（4.13）。
- `call_simpset` 造这次调用的 simpset 时，用 `put_solvers` 把记下的那个 simpset 的两张 solver 清单放上去（4.13）；每次消条件的 `with_final_solver` 再从这两张清单组 solver。

**谁换了 context 的假设、事实或选项，谁新开一张表，或者把表拿掉。** 这是第 3 节第 3 条的前提落到调用方身上的规矩。simp 规则不在其内：换了规则，键的第 6 项自己就对不上。
在一次 tactic 调用之内、表开着的时候，本包自己会在几处一边改 intro table 一边起搜索，这几处要把表拿掉：

- `concept_reasoner.ML` 的 `with_premise`（mksimps handler `simp_handler` 的三支里，拆开与只登记两支经过它；并进来的那一支不经过，也不用拿掉表，见下面"本包别的改 context 的地方"里"登记过的工作"一条）：它先把前提加进 simplifier，再把这条前提拆进或登记进 intro table；途中会起搜索，那时 intro table 是半成品，键的第 7 项的清单里这一条记没记上也还不一定。
- `concept_fact.ML` 里把 `with_assumed` 交出去的两个入口：attribute 那条路的 `prove_subgoal`，与证明方法的 `concept_fact_tac`（`c4596d2` 起方法走 `general_tac`，不再经 `prove_subgoal`）。
  `with_assumed` 把子目标的前提直接假设下来，不加掩码地拆进 intro table（`Intro.destruct_assms`），再经 `Concept_Search.with_premises` 交给搜索；
  这期间起的搜索可以用到带着这些前提的条目，而它留在 intro table 里的东西，与 `simp_handler` 对同样的前提会留下的不一样。
  两个入口共用一个小函数（concept B1 2026-12-07 代码评审后改的）：子目标有前提时，从函数入口起整段不带表跑（入口之后、拆前提之前固定 schematic 变量、focus 那几步不起搜索）；没有前提时不包。
  没有前提时不拿掉表是对的（`6ddbc4f` 起那里用 `Concept.tactic_entry` 给整次调用一张表，4.10 第 4 种）：`with_assumed []` 只改被上限停下的工作，搜索不读它（对着 `69a99c5` 又核过：handler 的每次运行先把它清空）；包了的话，8.1 第 11 条"被包装的调用里方法最外面的搜索查共用的表"就什么也测不到。
- `concept_reasoner.ML` 的 `hold_premises`（concept B1 2026-11-29 指出的；`40f3dd0` 起在代码里），由 `Form.of_thm` 在给一条带前提的事实定形式的那次转换里调。
  它把这条事实自己的前提当作成立：前提里的 concept 事实登记成条目（`put_premise`），前提加进 simplifier 手里的前提，再进查找表（`enter_lookup`）；
  进查找表时每条前提还要化出它另外的形式（`further_forms`：selector Simpset 一次，消条件用的 simpset 一次），这两次化简里也可以起搜索，那时查找表是半成品。
  那次转换里起的搜索用的就是这样一个 context，转换完就丢。事实有前提时，它的结论的整段转换（`Form.of_thm` 里的 `conclusion`）不带表跑；
  不从 `hold_premises` 起包，因为它交回的 context 那次转换还要接着用（concept B1 2026-12-07）。

这几处把那一段包进 `Concept.without_concept_cache`（所以这个函数要放在 Pure：`concept_reasoner.ML` 比 `concept_search.ML` 先装载，看不见槽）。
统一的规矩：有前提时整段不带表跑；没有前提时不包（`with_premise` 处理的总是一条前提）。
  出处：concept B1 2026-12-07 代码评审的裁判把"范围比原文略宽、没有前提时不包"列为要作者定的一点（建议批准）；作者 2026-12-07 08:31:30 UTC 让 concept B1 自决不需要讨论的问题，concept B1 据本节末尾给新加的地方的规矩（intro table 不变就不拿掉表）与 8.1 第 11 条定了，当即告诉了作者。
`with_premise` 的函数体没有 context 以外的参数，包的时候给它一个 `unit` 参数；它交回的是写好了条目的 context，槽被放回成调用者的那张表。`prove_subgoal` 与方法里的 context 不往外交，只取结果。
那一段里面，每次 simp 调用、每次最外面的搜索各开各的表（4.10）；它们不进外面共用的那张。拿掉表放在这几个函数自己里面，不放在它们的各个调用处。

本包别的改 context 的地方不用管，理由有两种：

- 把 context 的事实或规则放进 intro table 与查找表的几条路：只在证明文本记事实、登记规则时，或调用方明着调一个 ML 函数时发生，而表开着的时候前提已经不许这样做。这几条路是：
  - attribute `concept_intro`（在证明里它自己先把表拿掉，`150e013`，6.2；所以即使在一张表开着时用，也不违反前提）；
  - 按命题建了索引的事实上的钩子。作者 2026-11-30 15:16:15 对 concept B1 定：选项 `auto_concept_extraction` 默认关，钩子留着，只在选项开着时动作；
  - 选项关着时由用户或工具明着做：attribute `[extract_concepts]`（在证明里同样先拿掉表，`150e013`），与 ML 函数 `extract_concepts: thm list -> Proof.context -> Proof.context`（取代 `concept_extract`；作者 15:32:05 对 concept B1：「就这么定」）。
    Minilang 在选项关着时经它自己的钩子调这个函数（作者说由 concept B1 的一个 fork 去做）。它发生在一条事实进来的时候，在 6.1 包着的各次 tactic 调用之间，不在它们里面。
    以后若有地方在一张表开着的期间调它，适用上面那条规矩：新开一张表，或把表拿掉。
  搜索读的东西不因这些决定而变（还是那张 intro table 与查找表），变的只是事实什么时候进去；键不变。
- 在从 theory 新造的 context 里做的（一个 concept 的激活清单、声明时的条目、`host_premise`、concept E 造规则的副本：`concept_import.ML` 的 `prepare_parts`）：那里槽本来就是 `NONE`，外面的表到不了那里；那里的 simp 调用与最外面的搜索各开各的。
  concept E 在证明里的几条路也不在一次 tactic 调用之内改 context：`r[of_concept "P"]` 只造一条新定理（证 `P` 是在那里的一次普通的搜索），`use_concept` 是证明命令，`concept_import_simp` 只在 theory 层起作用。
- 登记过的工作（`work_of_premise`，4.2 第 4 项）在事实进来的那个 context 里做，那个 context 的槽是事实进来时的样子。它做的是 handler 的拆开，经 `with_premise`，表在那里拿掉（上面的第一处），所以里面起的搜索不进外面的表，不用另管。

给以后新加的地方的规矩（concept B1 的 simproc、消条件的新做法都适用）：一次 tactic 调用之内，交给搜索的 context 里的 intro table 若与"键加上 context 一层的东西"所定下的不一样，就把表拿掉，而且拿掉的动作放在改 context 的那个函数里面。

### 4.12 `concept_search.ML` 里去掉什么，以及后果 【已定去掉，第 3 节第 5 条】

- 去掉：`Around` 里的 `proved`、类型 `proved`；`tell` 里查那张表的一段，与它的结果里的 `outside`；`key_term` 里"是不是从表里取的"那一位；规则 `Outside`；
  `solved` 里往那张表写的那一半；最外面的搜索登记的那个 `Concept_Type.restoring`（它放回的只有这张表）。`restoring`、`with_restoring` 没有别的用处，一起去掉（concept A1 2026-12-07）。
- 消条件的结果的记录（`datatype memo`）里，`Open` 的字段 `proved` 与取用时比表的那一句（`pointer_eq`）：那张表没有了。
  那张表去掉之后，一次搜索之内一次消条件读的东西里，会变的只剩计数器还余多少，而这一点今天的记录也不看，有没有缓存都一样。
  **`Open` 怎样取用**（`contrib/concept` `41d86db`，concept A1 2026-12-08 提交；concept B2 定的，作者交它裁定）：`Open {at, bound}`，`at` 是情形（距离、规则数、正在解的条目）的 option。
  途中没起过搜索的那次消条件记 `at = NONE`，在这次搜索里那个子目标再出现的地方都取用；起过搜索的照旧只在情形相同处取用。
  "起没起过搜索"取自 `Concept_Type.searches_started`（handler 用的 `noting_searches` 是它在 context 上的一例）；它的记号在 `run` 进门时设，在搜索的计数器、查表与深度判断之前，所以从表里取到的搜索也算起过。
  它对缓存仍是纯的：备忘每次搜索各有一份、从空的开始。它改的是一次搜索本身的结果：带状态的规则与时间上限下，一次"证不出"在这次搜索里一直算数（作者 11:55:55「接受」）。
  读的那一半是 `memo_at`（`at_of` 给写与读算同一个情形）；"one search" 在匹配处读的就是它，只读这次搜索自己的备忘，不读缓存的表。
  （这个理由是第六版的简短核对给的；本会话原先写的理由"纯缓存不改变嵌套搜索的结果"说的不是同一件事。）concept A1 2026-12-07 读 `close_subgoal` 核过，照此定。
- `Intro.Solution` 的 `entry: entry option`：缓存不读它，也不要求它必有。今天给 `NONE` 的只有 `Outside` 那一种解法（`served` 给目标的是已解出的那个键的编号，内核直接用那一条的解法，不造没有 `entry` 的规则；concept A1 2026-11-29 确认）。
  但取消 record extension 的重写要加一种没有条目的步：形式与写法不同的目标通到"形式那个目标"的那一步（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 4.4、4.8，concept A1 的草稿，还没有评审）。
  定了（concept A1 2026-12-07）：`entry` 留作 `entry option`。去掉 `Outside` 之后给 `NONE` 的只有那一步（`rule_from_form` 的规则 `Theorem`），concept B1 的文件不用为此改。
- 留着：缓存计划第 4 节的全部（`ASIDE`、`WAIT`、`GIVE_UP`、记号、`unless_untold`、`closing_marks`）；`levels`、这次调用怎样消条件、目标数的计数器与 `unless_stopped`；内核自己的表；消条件的结果的记录；
  内核给问题的钩子 `solved` 的另一半，即一次搜索之内的共用（`served`）。
- 缓存计划 3.11（把表里的事实推广回 schematic 变量）与讨论 `wf_9f76c845-0d8`（改用 `Item_Net` 加单向匹配来查）不做：实例的搜索与原来那次不是同一个计算，取它不是纯缓存。

**后果：不只是少了共用，极少数结果会与今天不同** 【作者 2026-11-29 06:17 知道后确认】：

- 今天从那张表里取一条事实是不受限制的：`tell` 先查表、后看这个形式是不是外面正在解的；取来的一步没有前提、距离为 0。所以它不被放下，不受深度上限管，不花化简步数，它的子目标也不数进目标数。
- 改了之后，别的搜索证出的事实，一次搜索把它当作自己内部的子目标碰到时，要自己用规则推出来。这就可能被深度上限拦住、花掉步数与目标数、或者因为外面正在解而放下。
- 于是极少数 `concept_fact` 的结果会变：证出变成证不出，或带的条件不同。要碰到，得有规则绕圈或接近某个上限。
- 实测的 450 次搜索里没有嵌套的搜索，也没有一次从表里取，所以没有一例受影响；但那批目标很简单，这个数不说明真实使用时的比例。
- 另一项明知放弃的：在更少的前提下证出的不再供更多前提处取（实测 1%）。

### 4.13 键的第 6 项：这次 simp 调用进来时的 simpset 【已定，第 3 节第 17、18 条；做法是实现】

**本质**：每次 simp 调用进来的那一刻，记下它带着的那个 simpset；搜索把它作为键的一项。规则不同的两次搜索因此永远对不上同一条记录。

- **为什么只有入口认得出**：simp 运行途中，context 里的 simpset 一直在换（每假设一条前提就多几条规则，每深入一层深度加一）。进来的那一刻它还是调用方给的那一个值。
- **入口在哪里**（与 concept A1 2026-11-29 12:10 核对后定的）：`src/Pure/simplifier.ML` 里的两个函数，用户层面的 simp 都经过它们：
  `generic_simp_tac`（`simp_tac`、`asm_full_simp_tac`、`safe_asm_full_simp_tac` 等全部 simp tactic）与 `simp`（`simplify`、`rewrite` 各种变体，即 `simp_thm`、`simp_cterm`）。进来时 context 里的 simpset 就是调用方给的。
  不放在更底层的 `Raw_Simplifier.rewrite_cterm`：它也是 `rewrite_rule`、`fold_rule`、`norm_hhf`、每一次 `unfold` 的入口，次数极多；而且一次 simp tactic 会循环调它好几轮，在那里开表就成了一轮一张。
  `simplifier.ML` 在 `concept.ML` 之后装载，可以直接调 `Concept` 里的函数，别的路径上没有任何开销。
- **记的规矩是"先到的算数"**：槽空着才记。于是用户的 simp 里面再起的化简（本包的 selector Simpset 的运行、消条件，它们的 simpset 深度是 0，看上去也像最外层）不会把用户的那个值换掉。
- **怎样比**：`pointer_eq`，即是不是同一个值。Isabelle 合并 simpset 时也这样比（`merge_ss`）。
  是同一个值，规则必然相同；内容相同而不是同一个值，当作不同，只是少命中，不会取错。
- **什么时候是同一个值**：`auto`、`fastforce` 内部多次调 simp，用的是同一个 context，是同一个值；`simp add: foo` 每执行一次造一个新的 simpset，不是；auto_sledgehammer 各分支各自加了规则，各是各的。
- **槽在三处被填**，都是"空着才填"（`Concept.note_call_simpset`）：
  - 用户层面的 simp 的入口（上面两个函数，`Concept.simp_entry`）：进来时 context 里的 simpset。
  - 搜索不在任何 simp 调用里起的（proof method、attribute、ML 调用）：最外面的搜索进门时、给第一个目标定形式之前，填 context 里的 simpset。
  - selector Simpset 的运行不在任何 simp 与搜索里起的（类型层自己用 `selector_conv`）：`put_selector_simpset`（`concept_type.ML`）在换上 selector Simpset 之前，把被换下的那个填进去。
    不这样的话，那里起的搜索会把 selector Simpset 当成这次 simp 调用进来时的 simpset，而它消条件用的是被换下的那个（`replaced_simpset`）。
- **记下的值，加上第 5 项，连同本节末 context 一层登记的三样，定下消条件看到的规则的集合**（concept A1 在 `raw_simplifier.ML` 里核对过；extended_cong 合并之后 2026-12-11 重核，11.7）：
  simp 运行途中，simpset 里会变的只有：规则与前提（每假设一条前提，由 `mksimps` 做出它的规则加进去）、深度、solver 的清单。
  同余规则、simproc、`mk_rews`、looper 从不变；extended_cong 放进 simpset 的扩展同余规则与条件 solver 的槽也不变（只有声明写它们）。simproc、solver、looper、subgoaler 拿到的 context 是个值，交不回去。
  - **solver 的清单会变**，是 Pure 自己做的：解一条带条件的规则的条件、或一条同余规则的前提时，subgoaler 在 `set_solvers` 过的 context 上再起一次化简（`solve_all_tac`）。
    经 `simp_thm`、`simp_cterm` 进来的（`simplify`、`rewrite` 各种变体，Minilang 的 `full_rewrite`、`simp_conv`），里外两层的 unsafe solver 次序正好相反；
    而消条件用的 simpset 取自搜索所在处运行中的 simpset，连同它的 solver。所以在主化简里起的搜索与在 subgoaler 里起的搜索，消条件时试 solver 的次序可以不同，结果也就可以不同。
    处理（concept A1 2026-11-29 12:40 定的，取代"把两张 solver 清单也放进键"）：消条件用的 simpset 的 solver 清单不取搜索所在处的，取记下的那个值的（`call_simpset` 里用 `put_solvers`，4.11）。
    理由：一次消条件应当像用户自己对那个子目标写的一次化简；subgoaler 为它自己那一层换上的 solver 清单是那一层的手段，不该带进来。
  - 说"规则的集合"而不说"规则"，是因为同一列前提可以由不同的先后假设出来，规则在网里的先后会不同。
    原因在 `add_rrules`（`raw_simplifier.ML`，simp 把一批前提放进 simpset 的唯一一处）：规则照这一批的次序一条条插入，前提却整批放到 `prems` 的前面，批内次序不变。
    所以不同批之间新的在前，同一批之内照目标里的次序；列表说不出规则加入的先后，也分不出批。
    **改法**（第 3 节第 22 条）：`add_rrules` 放进 `prems` 时把这一批倒过来：`add_prems (rev (map_filter I asms))`。列表于是严格地新的在前，恰好是规则加入次序的反序。
    - 规则的先后不变，所以 simp 优先取哪条规则不变。变的是 `prems_of` 的次序：HOL 的 solver、`lin_arith`、几个 simproc 按它逐条试前提，现有的证明可能有的会断，也会与没有这个 patch 的 Isabelle 不同。
    - 局部前提（`local_prem_thms`）读 `assumed_prems`，次序跟着变：concept A1 的测试里带几条假设前提的期望要重新得出，它等 diff 有了再查代码里有没有依赖方向的地方。
      concept B1 2026-12-03 读代码答：它的代码不依赖 `prems_of` 的次序，只依赖 handler 被调的次序，而那个次序不变；这一行进了树，它把自己的测试全部跑一遍。
    - **做了**（concept 那棵树的 `7718fa9`，2026-12-03）：HOL 构建通过，一个证明也没断；concept A1 的搜索与类型层、concept B1 的九套测试照旧通过，期望一条没动。
      4.9 的例子在新的 heap 上：两处的 `prems_of` 不再相同（`[Q2, Q1]` 与 `[Q1, Q2]`），simp 的结果与改之前一样。别的库没有查。
      原先备下的退路（下面这条）因此不用：断得多到不值得的话，改用不改任何行为的做法：`prems` 的次序不动，simpset 里在它旁边记下每批的条数，放进键里。
      concept A1 2026-12-03 读代码核过，是严格的，要记在 `add_prems` 里（唯一写 `prems` 的地方），另带一位"这一批有没有带规则"；它自己倾向于这一种。
    - 两种做法都管不到的一处：工具用 `add_prems` 放进来的前提不带规则（`lin_arith`、`measurable`、`old_recdef` 等），单看列表分不出它和带规则的同一个命题。
      这些调用大多在 simp 调用之前，那时它们已在进来时的 simpset 里；在 simp 运行中途这样做的，归第 3 节第 3 条的前提。
    - 只动一处，不加数据，不用把前提重新做一遍规则，也不用在 `simp_handler` 里加标记。此前考虑过、由此不取的：重新做一遍规则（改了消条件时的先后，还要一个标记）；让 handler 记处理的次序。
  - 另一扇门是 mksimps handler 交回的 context。concept B1 2026-11-29 12:15 确认：本包的 handler 的每条路径交回的 context，simpset 都是交给它的那同一个值
    （`with_premise` 末尾把进来时的 simpset 放回；`hold_premises` 的 context 只活在定一个形式的那次转换里），它改的只是本包自己的数据；最后一步是 simpset 自己的 `mk`，与没有 handler 时相同。
- **仍要靠前提、要用文字写明的两种情形**：
  - 在一次 simp 运行里面，某个工具带着另一套**规则**再调 simp，而这套规则里仍有本包的 simproc（例如一个 simproc 或 looper 对运行中的 context 做 `addsimps` 之后调 `simp_tac`）。
    槽里是外面那一次的值，里面起的搜索看到的却是里面的规则。Pure、Provers、HOL/Tools 里没有这样的调用；换上一个不相干的 simpset（如 `HOL_basic_ss`）的不受影响，那里起不了搜索。
  - simpset 里有**自己带状态的 simproc**。这样的 simpset 的行为不由它的值决定。已知的一例就在本方案的调用点上：auto_sledgehammer 的 `fastforce` 分支的文本用方法 `once_simprocs` 给 fastforce 装上 `Looping_Simp` 的"只用一次"的 simproc（每次求值新造一份，auto_sledgehammer `7e9ad4c`），
    一次求值里它们共用一个记"用过没有"的引用；消条件用的 simpset 里也带着它们。一次消条件可以把"只用一次"的规则用掉；命中一条记录就跳过了那次消条件，那条规则就还留给用户的 simp。于是有没有缓存，结果可以不同。
    这是消条件与带状态的 simproc 之间本来就有的相互影响（没有缓存时，消条件同样会抢在用户的 simp 之前把规则用掉），缓存只是让它显出来。
    Minilang 的 agent 化简（`Agent/agent.ML`，经 `SIMPLIFY_GOAL_AND_PREMISES`，6.1 第 2 处）用同样的 simproc，同样会这样。
    作者定：两处都接受这处例外，不改代码（第 3 节第 21 条）。
- **仍然靠前提的**（第 3 节第 3 条）：context 的假设、intro table 里由 context 的事实得来的部分、查找表、各个选项。这些在一次 tactic 调用里本来就不变。
  simpset 里的 simp 规则不再靠前提："谁换了 simp 规则谁新开一张表"由键自动做到。
- **extended_cong 在 simpset 之外登记的三样，也靠前提**（2026-12-11 重核得出，11.7）：它们改变 simp 由前提做出的规则与关系那几步，却不改变 simpset 这个值，所以键的第 6 项管不到。
  - 关系的登记：由前提做规则时读它，登记过的关系的命题另做成关系的规则。
  - 声明为 `[sym]` 的规则（`Calculation.get_sym_rules`）：由前提做规则时，用它把前提倒过来。
  - `[cong entailment]` 的规则（`Cong_Entailment.Data`）：它们决定关系那几步怎样走、选哪条扩展的同余规则。
  这三样都只由声明写，一次 tactic 调用里不会变，与 context 的事实同属一层。

**为什么不用"大小两级缓存"**（作者 2026-11-29 11:54 的提议：大的只存证得出的、套大范围，小的只存证不出的、套在 simp 入口；他 11:58 同意换成上面的做法）：

- 它的出发点是对的：证出的事实换了规则仍是定理，证不出的结论换了规则就可能过时。
- 但失败的重复绝大部分发生在多次 simp 调用之间：实测里"与此前某次一模一样、那次失败了"的搜索，单跑 `simp`（恰好一次 simp 调用）2 次，`clarsimp` 7、`force` 14、`auto` 20、`fastforce` 88。
  失败只存在"一次 simp 调用"里的话，这些基本取不到，而它们是实测里最大的一类（占全部搜索的 29%）。
- 大缓存跨着规则不同的地方共用证出的事实，结果会取决于谁先跑到（并行的分支），首次运行与重放会不一致。
- 把规则的身份放进键里，两个目的都达到：证出的在大范围共用；证不出的不会用到规则不同的地方；失败的重复在多次 simp 调用之间也命中。

### 4.14 参数的名字 【漏洞属实，concept A1 2026-11-30 核过；修法属实现，concept A1 2026-12-01 定；随缓存一起实现了，`6d8054d`】

**参数**：搜索打开规则前提里的 `⋀x.` 时，替绑定变量 `x` 的那个自由变量（`open_premise` 起名）。

- **今天的代码**：一次搜索有一张只增不减的名字表（`searched` 里的 `names`），每个参数取规则里那个绑定变量的名字在这张表之外的第一个变体。
  这张表的起点是搜索所在处 context 的名字表，加上目标与局部前提里的名字；context 的名字表随位置变（4.2 第 10 项）。
- **例子**（第六版的简短核对给的）：一次 `auto`、一个 simpset 值、两个没有前提的子目标。
  第一个子目标里，在一个名字 `x` 已经被占的位置，嵌套的搜索 S 证 `C' s`，把规则 `(⋀x. D (h x s)) ⟹ C' s` 的前提打开成 `xa`，碰过形式 `D (h xa s)`，正常交回，记下。
  第二个子目标里，外面的搜索 O 把同一个绑定变量打开成 `x`，`D (h x s)` 正在解；S 在它下面起，键相同。真的搜索会把参数叫 `x`，碰到 O 正在解的那个形式，把目标放下。
  记录里的形式是 `D (h xa s)`，在这里不是外面正在解的，"不相干"成立，于是取了；交回的是"没有东西正在解"时的结果，与真的搜索不同。
- **只在缓存这一侧补不够**（比如比形式时不看记录里参数的名字）：名字还决定一次搜索内部里外两层之间的相认；换一张名字表，哪个参数与哪个参数同名可以不同（规则的绑定变量一个叫 `x`、一个叫 `xa` 时）。
  名字还进到化简里：simplifier 排项的次序读自由变量的名字，所以名字不同，目标的形式可以不只差一个改名。
- **要达到的**：一次搜索起的名字只取决于它的键与它自己走的路。
  这就够了：一条记录只在"这次搜索碰过的形式没有一个是外面正在解的、深度与花费都对得上"的地方取（4.5、4.6），在那里真的搜索走的路与记下的那次相同，于是照同样的先后打开同样的绑定变量，起出同样的名字，碰到的形式逐字相同。
- **修法**（本会话 2026-12-01 读代码之后提的，concept A1 同日采纳；改在搜索里、它的文件 `concept_search.ML`，与缓存要的代码一起写）：
  - 一次搜索一张只增不减的名字表，照旧。所以一次搜索之内参数互不同名，照旧（concept A1 的计划 3.9 写明的性质；下面"为什么不按位置起名"里的几处靠它）。
  - 表的起点不再读 context 的名字表（`Variable.names_of ctxt`），改成键里那些项的自由变量的名字：
    目标；局部前提；simplifier 手里全部的前提（`Simplifier.prems_of`）；这次调用的 simpset 里的前提；handler 处理过的前提的命题（键的第 2、3、5、7 项）。
    第 7 项也要算上：由一条处理过的前提得来的 intro table 条目，在 simplifier 手里的清单重造之后还在（4.2 第 4 项）。
  - `open_premise` 起名时不再用规则里绑定变量的名字，取一个专用形状的内部名字在这张表之外的第一个变体。
    要专用的形状，是因为 context 里不在上面那些项里的自由变量仍能到达搜索的项：这次调用的 simpset 里的规则、`extract_concepts` 放进 intro table 的事实、查找表、规则留下的变量取到的值。
  - 规则里绑定变量的名字照旧留在 wrapper 里，加回 `⋀` 时用它（`Concept_Reasoner.under`）。所以给用户的条件、定理、trace 都与今天相同。
  - 这样一次搜索起的名字只取决于它的键与它走的路。
- **为什么不按位置起名**（concept A1 2026-11-30 先提的是这一种：从顶层目标数下来第 k 个打开的参数用为 k 定好的名字；2026-12-01 放弃）：
  它让一次搜索之内不同分支上的参数同名，而下面几处靠"互不同名"。都是本会话读代码得出的，没有运行。
  concept A1 对第一处读过代码、认为结论成立，说这一处就足以不按位置起名；对第三处同意；第二处它没有评。
  - `Concept_Reasoner.goal_thm`：一个条目的各步只在头一个进这个键的目标那里做一次，条目里层的 wrapper 的名字从那个目标的参数个数数起。
    另一个目标经相同的键项或经 `served` 得到同一个键、而它站在更多参数之下时，它外面那层 wrapper 的参数与条目里层的参数同名；
    外层的假设还没有解除，里层就对这个名字做全称（`Thm.forall_intr`），抛 `THM`。
    候选例子：`grp (gprod J K)` 在顶层要一次，在 `⋀i. i ∈ I ⟹ grp (gprod J K)` 之下又要一次。
  - `tidy` 与内核整理条件的 `clean_conj`：按字面认"外面已经成立的条件"，里层一条读起来相同、说的却是另一个参数的条件会被删掉；随后建定理失败（不会证出错的定理）。
  - `same_wrapper` 按字面比参数：两条并排的 `⋀x. P x ⟹ …` 会成为同一个 wrapper。逻辑上对，但改了方案个数的数法，从而改了 `concept_fact_max_solution_number` 在哪里截断；这种行为上的改动要单独定，不随改名进来。
  - `stands_under` 两种起名都没有问题。
- **认出"外面正在解的目标"，与这处漏洞是两件事**：外层的参数只要在里层搜索的局部前提里看得见（那层 wrapper 带假设时，假设在消条件时被假设下来，就是这样），里层给同一个绑定变量起的就是另一个变体，
  哪一种起名都认不出这是外面正在解的，要等深度上限；今天也是这样。外层的参数看不见时，从同一个顶层目标起的里层搜索走同样的路，起出同样的名字，认得出。
  要认得更全，得把形式连同参数抽象之后再比，与起名无关。concept A1：记下了，不在这一批里，不承诺做。缓存只要求比法是键与外面正在解的形式的函数，两种都满足。
- **另一种可行的修法，没有取**（本会话 2026-11-30 提的）：`names` 的起点取"缓存的那张表打开时 context 的名字表（存在表旁边），加上目标与局部前提里的自由变量"，参数仍用规则里的名字。
  concept A1 核过它不会重名：一次搜索的项里能出现的自由变量，要么是表打开时 context 里就有的，要么随目标或此后假设的前提进来，要么是这次搜索自己的参数；
  simplifier 给绑定变量的内部名字在结果离开 simplifier 之前就被重新抽象，此外只经目标到达搜索。它比定下的那一种多一份状态。
- 修法的代码写进去之前，第 5 节的性质对"规则的前提带 `⋀` 的搜索"不成立。它与缓存的代码一起写（第 9 节）。
- **同类的另一件：搜索里别处起的名字**（做法 2026-12-07 定了，见本条末；2026-12-02 起陆续找出，早就有；concept A1 2026-12-07 让 Opus agent 通读、自己核过要点，报告 `ai-artifacts/concept_cache_names_study_2026-12-07/report.md`；读代码得出，没有运行）。
  simplifier 排项的次序读自由变量的名字，所以下面这些名字随位置变时，用到可交换一类的规则，键相同的两处可以化出不同的结果。上面的修法管不到它们。
  - 本包把项里的 schematic 变量固定成自由变量、名字取自 context 的名字表的地方（`Concept_Type.fix_schematics`、`fix_schematics_except`、`fixing`），都在 selector 的 simpset 或消条件的 simplifier 读这些名字时跑：
    `run_solver`、`run_for_values`（规则留下的变量）；`selector_equation`（`concept_search.ML` 1063）；`Form.of_goal`（`concept_reasoner.ML` 249，由 `tell` 进来，只在目标带 schematic 变量时）；
    `Form.of_thm`（`concept_reasoner.ML` 314，消条件的 simplifier 假设一条前提时经 handler 进来；`Variable.gen_all` 之后前提外层的参数都是 schematic 变量，所以不必有规则留下的变量）。
  - 聚焦子目标的地方：`FOCUS_PREMS`（concept B1 的 `concept_fact.ML` 的 `unconditional_tac`；`concept_search.ML` 的 `rewriting_tac`）给子目标的参数起的是 context 的计数器给的名字（`Name.bound`，形如 `:NNN`），不取名字表；
    取名字表的是整个证明状态的类型变量与前提里的 schematic 变量。`subgoal_context`（`concept_fact.ML`）直接调 `Variable.focus_cterm`：取名字表，除非它的 context 来自一次 FOCUS。
    查事实的 solver 里的 `schematic_premises` 也取名字表，但那里的名字在同一个子目标上就被消掉，不进化简，不碍事。
  - 计数器给的名字（simplifier 自己进绑定变量时起的就是这种）在两处只差一个整体的平移。`term_ord` 用 `string_ord` 比名字，在它之下这些名字彼此保持先后，并总排在别的名字（常量也在内）前面；
    先比长度的几种排序（`fast_string_ord`、`Termtab`、`Thm.thm_ord`；`entries_for` 按 `thm_ord` 排，所以不只是表的内部）只在两处的计数器同在 1000 以下（或同在以上）时不变。
    还要一处的计数器高于它读到的每个 `:` 开头的名字：这是 Pure 自己的规矩，本包里没有哪条路破坏它（concept 的 Opus 小组 2026-12-07 的裁定，见下）。
  - 先前的提议"专用的内部名字，只对所固定的那些项取变体，只改 `fix_schematics_except`"不安全：`Form.of_goal` 固定的只是目标，selector 的 simpset 却带着 simplifier 的前提跑；
    外面一次固定起的专用名字不在目标里时可以被再取一次，按名字解冻（`Thm.instantiate_frees`）随之失败，或把另一个变量变成 schematic（concept A1 2026-12-07）。
  - **做法定了**（作者 2026-12-07 14:56:51 UTC，会话 concept A1：「按你建议来吧，交给你自决了」，答的是 A1 14:53:14 逐条带建议报的五点；
    此前 14:53:53 作者问「你直接用 structure Variable.import 不行吗？非要自己造轮子吗？」，A1 答：今天的代码用的正是 `Variable.import_inst`，名字取自名字表，问题由此而来；项变量改用的 `Variable.focus_params` 也是 Pure 现成的，要自己写的只有类型变量的计数器与 `FOCUS_PREMS` 前的辅助函数）。
    依据是作者让一个 Opus 小组（三个分析、各一个核对、一个裁判）复核的裁定，`ai-artifacts/concept_cache_names_design_2026-12-07/judge.md`。
    - 项变量：`fix_schematics_except` 经 `Variable.focus_params` 在 `bound_focus` 下固定（`bound_fixes`），名字是计数器给的，带原名作印出来用的别名。Pure 的计数器不进键；性质靠上面计数器那一条的论证与它的两个前提。
      记录里的形式带着起名那处的名字：嵌套搜索的目标含这种名字、两处的计数器不同时不命中；只少命中，不会错命中。
      没有把计数器放进键：同一个事实在 `∀` 内外各要一次、嵌套在固定了不同个数变量的两处条件的求解里，这两种典型情形会不再共用记录。
    - 类型变量：本包自己的计数器（`Concept_Type` 里的 `Fixed_Types`，`Proof_Data`，随 context 继承、从不清零），名字是 `'` 接 `Name.bound n`，像 `Variable.invent_types` 那样声明。Pure 没有给类型用的计数器；作者提的"自己的计数器"只用在这里。
    - 固定的变量（`subgoal_context` 的参数也是）排在所有常量与名字前面（今天的 `y__` 排在大写开头的名字后面）：用户看得见的一处改变，作者接受。
    - 不做"这次搜索不记"的标记，剩下的来源都去掉：`Concept_Type.FOCUS_PREMS` 先用 `fix_schematics_except` 固定 `gen_focus` 要导入的（状态的 schematic 类型变量、子目标前提里的 schematic 变量），把 maxidx 提回原状态的，调 `Subgoal.FOCUS_PREMS`，再解冻每个结果状态；没有可固定的就直接调 `Subgoal.FOCUS_PREMS`。
      `rewriting_tac` 与 concept B1 的 `unconditional_tac` 改调它；concept B1 的 `subgoal_context` 在 `focus_cterm` 外面设 `bound_focus`；attribute 交回的定理里参数按原名绑定（`lift_to_subgoal` 里 `fold_rev Thm.forall_intr_name params`，否则印成 `:000`）。concept B1 2026-12-07 同意它文件里的这三处。
    - 本包之外的代码在一次运行里从名字表取的名字（例如 `lin_arith` 的 `variant_fixes`）是 4.9 的一处例外。`schematic_premises` 取的名字不进化简，照旧。
    - 代码提交为 `contrib/concept` 的 `7f2ed29`（三个文件；作者 2026-12-07 16:02:36 UTC 批准提交；随 `26f978c` 推送）；本会话读过，与上面相符。测试还在 concept A1 的工作副本里（`names_work`、`cache_work`），见 8.1 第 22 条、8.2。
    - 没有取的：当作例外接受；有名字取自名字表的搜索不记（只管得住今天的几处，还白丢记录）；一次搜索一张名字表（要经 context data 送到大约八处）；先前"专用的内部名字，只对所固定的那些项取变体"（不安全，见上）。

## 5. 稳定性

**性质**：在 4.9 的含义下，有没有缓存，每次搜索的结果与花费都相同。
它要靠 4.14 的修法：今天的代码没有管住参数的名字（4.2 第 10 项），下面的论证对规则的前提带 `⋀` 的搜索要在那处修法写进去之后才成立。
键的第 7 项的清单（4.3）与参数的名字（4.14）随缓存实现了（`contrib/concept` `6d8054d`）；4.14 末的名字（搜索里固定 schematic 变量、聚焦子目标时起的）在 `7f2ed29`。

**论证**：

- 一条记录只在"位置对这次搜索的影响与记下它的地方相同"的地方取（4.5、4.6）。在这样的两个位置之间，一次搜索读的东西（4.2 的十三项）要么相同，要么只差一个不改变任何判断的平移：
  键的第 1、4 项管住 4.2 的第 1、2 项，键的第 3 项管住第 3 项，键的第 7 项管住第 4 项，键的第 5、6 项管住第 5 项；
  深度的那条判断与"距离对得上"管住第 6 项；"不相干"管住第 7 项；付得起才取、取了照付，管住第 8、9 项
  （第 8 项在最外面的取用处不靠核对，靠"两边的计数器都是自己新开的、上限相同"，4.6 第 3 条）；第 10 项由 4.14 的修法管住：起名只读键里的项与这次搜索自己走的路；第 11 项属于 context 一层，靠前提。
- 账是边走边往外写的（4.4），所以"这次搜索碰过什么"包括它里面每一次搜索碰过的，不论那些搜索怎样结束。
- 记录里的搜索若又取了别的记录，那些取用同样是照付、照并账的；按搜索的嵌套层数归纳。
- 不能取时走的就是没有缓存的那条路。

**并行**：一次搜索得到什么与表里此刻有没有某一条无关，所以与别的任务的快慢无关。线程数是 1 还是更多没有差别。

**前提被违反时**（context 一层的东西在一张表活着的期间变了）：可能取到在另一个 context 下得到的答案，后果由调用方承担（第 3 节第 3 条）。
本方案选的调用点都守着前提（第 6 节）；本包自己改 context 的几处把表拿掉（4.11）。simpset 里的规则不在前提之内，由键管；仍要靠前提的两种与规则有关的情形，与 extended_cong 在 simpset 之外登记的三样，写在 4.13。

## 6. 调用方

### 6.0 兼容没有这个 patch 的 Isabelle 【实现；办法出自第 3 节第 9 条】

Minilang import auto_sledgehammer，所以适配只做一份，放在 auto_sledgehammer 里，Minilang 直接用。

- `Auto_Sledgehammer.thy` 在装载 `sledgehammer_solver.ML` 之前，先用一段 ML 声明后备的结构（不新增文件）：

  ```ML
  structure Auto_Sledgehammer_Concept_Hooks =
  struct
    fun with_concept_cache f = f;
  end;
  ```

- 再用另一段 ML 试编译（两段分开：同一段里先声明、再试编译，块尾才登记的那个声明可能盖掉试编译的）：

  ```ML
  ML ‹
  val _ =
    ML_Context.eval_source ML_Compiler.flags
      (Input.string
        "structure Auto_Sledgehammer_Concept_Hooks = \
        \struct val with_concept_cache = Concept.with_concept_cache end")
    handle ERROR _ => ()
  ›
  ```

- 用的是 `ML_Context.eval_source`，不是先例（`Isa-Mini/Minilang.thy` 的 `probe`）用的 `eval_source_in`：前者把新的声明写进当前命令的 context，后面的 ML 文件看得见；后者写进一个随后丢掉的 context，只适合往引用里赋值。
- 探针（2026-11-28，共享树上的 HOL，交互方式，`with_concept_cache_review/probe/Probe_Poly_Struct.thy`）：重新声明之后，后面的 ML 块用到的是新的那个，并且能在两个不同的类型上用；
  试编译失败时原来的结构原样留着，没有任何输出。批量构建里也是这样（见下面"做了"那一条）。
- 没有 patch，或 `Concept` 结构里没有这个函数（light_locale 的 patch 也有一个 `src/Pure/concept.ML`）：试编译失败，行为与今天完全相同。
- 调用处不直接用它，用 `Phi_Sledgehammer_Solver.with_concept_cache: (Proof.context -> 'a -> 'b) -> Proof.context -> 'a -> 'b`（`sledgehammer_solver.ML`，导出给 Minilang）：
  被包的函数拿到带着表的 context；交回的 context 不要（每一处都不往外交 context），所以类型比作者给的那个简单。
- **做了**（2026-12-08，auto_sledgehammer `ecc0b91`、Isa-Mini `4b7e655`，已推送；concept 的树上的测试见 8.3）：在共享树上（没有 concept 的 patch）用 isabelle-mcp 从源码装载 Minilang 与 `Minilang_AoA`：试编译失败、没有输出（交互方式），包装恒等（断言 `with_concept_cache (fn _ => fn x => x + 1) ctxt 1 = 2`），`SIMP`、`fast_mepo` 照常证出。
- 批量构建也看了（2026-12-09，共享树，作者下令）：Auto_Sledgehammer 构建通过。
  这个 theory 存在会话数据库里的全部消息（`isabelle build_log -v`）中，试编译那一段（`Auto_Sledgehammer.thy` 第 56–63 行）一条也没有；
  第 49 行的后备结构照常打出它的签名；20 条警告都出自 `library` 下的旧代码，没有一条出自 `ecc0b91`。
- AoA 现在跑的树 `contrib/Isabelle2026` 上没有 concept 的 patch；concept 进入那棵树之前，这层包装在 AoA 里不起作用。

### 6.1 Minilang 【已定，第 3 节第 1、11 条】

都在 `library/proof.ML`，经 `Phi_Sledgehammer_Solver.with_concept_cache`（6.0）。每一处是一次 tactic 调用、用一个 context，守着前提。**四处都写了**（Isa-Mini `4b7e655`，2026-12-08）。
其中第 3、4 处各只是一次 simp 调用，simp 的入口（4.10）本来就为它开一张表，包与不包一样；照第 3 节第 11 条照包。

1. `SIMP'` 的两次尝试，各包一次：先 `Clasimp.auto_tac ctxt`；超时后退到 `Clasimp.clarsimp_tac (Smart_Split.add_smart_split ctxt) 1`。
   - 第二次换了规则（加了 split）：两次的 simpset 不是同一个值，键的第 6 项对不上，各包一次与合包一次没有差别；照旧各包一次。
   - 包的是"造 tactic 加上取它的第一个结果"：tactic 是用闭包里的 `ctxt` 造的，表要在造 tactic 之前放进 `ctxt`。
   - `raw_apply` 交回的状态里的 context 来自 `CONTEXT_TACTIC`，它原样传回不带表的那个，所以表不会留在证明状态里。
2. `SIMPLIFY_GOAL_AND_PREMISES'` 里的 `do_clarsimp`。
3. `high_auto_mode` 下对新目标的 `Simplifier.full_rewrite`。
4. `COMPUTE` 用的 `simp_conv`。

不包的：经 `raw_apply` 应用的任意 Isar 方法、function 的 pattern completeness 与 termination、`Agent/preprocess.ML` 的预处理。
它们靠 simp 的入口（4.10）：里面每次 simp 调用各有一张表。

Minilang 自己把事实拆进 intro table 的那一步（选项 `auto_concept_extraction` 关着时，经它自己的钩子调 `extract_concepts`，4.11）不在上面四处里面：它在一条事实进来时做，之后的 tactic 调用拿到的是已经拆好的 context。
那一步由 concept B1 的一个 fork 写，也会动 Minilang 的文件；两边动手前互相告知改哪里。

### 6.2 auto_sledgehammer 【已定：表套在一次调用的整体上、重放也带缓存，第 3 节第 16、19 条；包在哪几个入口是实现】

在 `library/sledgehammer_solver.ML`。

- **包在它的入口上，一次调用一张表**：`auto` 与 `all_auto`；`fast_mepo_tac`；Minilang agent 的 FactInTime（`Isa-Mini/Agent/agent.ML`）。
  **写了**（auto_sledgehammer `ecc0b91`、FactInTime 在 Isa-Mini `4b7e655`，2026-12-08）：原来的三个函数改名 `auto_in`、`all_auto_in`、`fast_mepo_tac_in`，同名的新函数是包着它们的；FactInTime 把重放与搜索一起包在一张表里。
  一次调用里面的各个分支（它们由 `Par_List.get_some` 同时跑）、成功后的核对、命中证明存储时的重放，都在这张表里。
  `auto` 与 `all_auto` 交回的是一个 future（`options -> Proof.context -> thm -> (… * string) future * thm`）：干活的代码在 future 里，用的是包装交给它的那个带着表的 context，
  所以包住"造出 future"的那一下就够，表随那个 context 活到 future 做完。实现时确认 future 里面用的确实是那个 context。
- 各分支用不同的规则不要紧：规则由键的第 6 项管。并行的分支共用一张表也不要紧：纯缓存不改变结果。
  简短核对（2026-11-29）查过：各分支、核对、重放之间，除 simpset 外没有搜索会读到的差别。带状态的 simproc 那一种情形见 4.13。
- **重放与首次运行各自带着缓存，但通常不互相取对方的记录**：`fastforce` 分支的首次运行就是对它的文本求值一次（auto_sledgehammer `7e9ad4c`），核对与重放再各求值一次；
  文本里带 `simp:` 之类的修饰时，每次求值造出一个新的 simpset 值，键的第 6 项对不上。
  各自之内的重复都命中，所以两者做的事一样多、耗时接近，这正是第 3 节第 16 条要的。
- **时限的余量**：`fast_mepo_tac` 与 FactInTime 把 `run_mepo_and_render` 交回的时间存下来，当作以后重放这段证明的时限。
  时限的算法（`library/cache_file.ML` 的 `replay_limits_with`）：CPU 时限 = 1.5 × 记录的 CPU 时间 + 余量，余量在证明存储自己重放时是 1 秒、在 agent 里重放（含 FactInTime）时是 3 秒；墙钟时限 = 2 × 记录的墙钟时间 + 3 秒。
  超过任何一个：这次重放作废，改为重新搜索，结果不变。证明存储随后用新搜索到的结果换掉那条记录；agent 在重放模式下只是退回去搜索，不换记录。
  重放自己也带缓存之后，这个余量基本不成问题。剩下的一种偏差：首次运行的时间是在"表里已有并行的别的分支留下的记录"的情形下量的，以后单独重放时没有那些记录；
  文本不带修饰（如 `(insert …, simp)`）时两边的 simpset 可以是同一个值，这种偏差才出现，量出来的时间会比以后的重放短一点。
- `run_mepo_and_render` 的说明文字里"交回的时间是对文本求值的时间、与重放量的一样"要加一句：它是带着表量的。
- **还没有定，写这几处时定**（本会话 2026-12-07 看到；读代码得出，没有运行）：用户给 auto_sledgehammer 的事实带着 attribute 时，文本里照原样带着它们（`restore_ref'`），每次核对与重放都在这张表开着时再求一次。
  会改 concept 数据的 attribute（`extract_concepts`、`concept_intro`）于是在表开着的时候改了 context，违反第 3 节第 3 条的前提。做法（例如带着这类 attribute 时不包，或这类 attribute 在 proof context 里把表拿掉）写调用方时定。
  改搜索读的选项的 attribute（如 `[[concept_fact_goal_limit = n]]`）同属此类（concept A1 2026-12-07 写缓存时指出）：最外面的取用处不核对目标数（4.6 第 3 条），靠的正是一张表里上限不变；别的选项（`concept_fact_max_search_distance`、`concept_fact_max_solution_number` 等）也一样。
  所以选项不进键（第 3 节第 3 条），由同一条调用方的做法一起管。
  **做法**（本会话 2026-12-08 定，照 4.11 末给新加的地方的规矩）：
  - 改 concept 数据的 attribute（`extract_concepts`、`concept_intro`）在它交回的 context 里把表拿掉（经 Pure 的钩子 `Concept.Cache_Slot` 的 `No_Table`，不放回）。拿掉之后，那个 context 里每次 simp 调用、每次最外面的搜索各开各的表（4.10），纯。
    这样不论谁包（auto_sledgehammer、Minilang、用户自己的 `with_concept_cache`），带着这类 attribute 的文本都对。
    **做了**：`contrib/concept` `150e013`（concept B1 2026-12-09，已推送）。在 proof context 里，`concept_intro`（`register_rule`）与 `extract_concepts`（`extract_declaration`）先调 `take_table_out`（`Cache_Slot` 的 `No_Table`，不放回）。
    测试 `tests/Reasoner/Attribute_Table_Test.thy`（session `Concept_Reasoner_Test`）：一张包着的表里，同一目标的两次搜索做 1 次；中间用了这两个 attribute 之一，就做 2 次。在改之前的代码上失败。
  - 改搜索读的选项的 attribute（`[[concept_fact_goal_limit = n]]` 等）是 Isabelle 自己的 config attribute，拿不掉表；归第 3 节第 3 条的前提：表开着的时候不改这些选项，改了由用户承担。在事实清单里写这种东西极少见。
  - 只改规则的 attribute（`of`、`OF`、`THEN`、`symmetric` 等）不改 context，不用管；改 simpset 的（`simp`、`cong`）由键的第 6 项管。
- AoA 的证明存储在别处的重放、普通的 Isar 证明：没有人包，靠 simp 的入口，每次 simp 调用一张表（4.10）。

## 7. 改动清单

| 文件 | 改什么 | 谁做 |
| --- | --- | --- |
| `src/Pure/concept.ML`、`simplifier.ML`、`raw_simplifier.ML`（concept 的 patch 的树） | 钩子 `Cache_Slot`、`with_concept_cache`、`without_concept_cache`、simp 的入口、`put_solvers`（4.11） | 做了：本会话，那棵树的 `45e26d2`，随 concept A1 2026-11-30 的重建构建 |
| `src/Pure/raw_simplifier.ML`（同一棵树） | `add_rrules` 把一批前提倒过来放进 `prems`（4.13） | 做了：本会话，那棵树的 `7718fa9`（作者 2026-12-03 08:47:43 UTC 批了构建与提交）；Pure、HOL 构建通过，concept A1、concept B1 的各套测试在上面照旧通过 |
| `contrib/concept/concept_search.ML` | 键、记录、账、记与取、量步数与目标数、表（4.3–4.7、4.10）；挂钩子、最外面的搜索进门时填 simpset 的槽、`call_simpset` 里放 solver 清单（4.11、4.13）；查表排在搜索计数器之后（4.1）；命中时设 `counted`（4.4、4.6）；去掉旧表（4.12）；参数起名：名字表的起点与 `open_premise` 用的名字（4.14）；命中时给留下的变量换编号（4.9）；`rewriting_tac` 改调 `Concept_Type.FOCUS_PREMS`（4.14 末，做了：`7f2ed29`） | concept A1 |
| `contrib/concept/concept_type.ML` | `put_selector_simpset` 填 simpset 的槽（4.13）；起名（4.14 末）：`fix_schematics_except` 经 `focus_params` 在 `bound_focus` 下固定，类型变量的计数器 `Fixed_Types`，`FOCUS_PREMS` | concept A1；起名做了：`7f2ed29` |
| `contrib/concept/concept_reasoner.ML` | `with_premise` 里拿掉表，事实有前提时 `Form.of_thm` 的结论转换整段拿掉（4.11）；处理过的前提的清单：handler、`put_premise` 与 `merge_work` 里记，一个函数交出（4.3 第 7 项）；handler 的工作里起没起过搜索，用 `noting_searches`（4.3 第 7 项） | concept B1 |
| `contrib/concept/concept_fact.ML` | `prove_subgoal` 与方法的 `concept_fact_tac` 在子目标有前提时拿掉表，共用一个小函数（4.11）；起名（4.14 末）：`unconditional_tac` 改调 `Concept_Type.FOCUS_PREMS`，`subgoal_context` 设 `bound_focus`，`lift_to_subgoal` 按原名绑定参数 | 起名的三处做了：`7f2ed29`（concept A1 写，concept B1 同意）；其余 concept B1 |
| concept A1 的测试与变异 | 第 8 节 | concept A1（本会话给清单） |
| `contrib/auto_sledgehammer/library/concept_hooks.ML`（新）、`Auto_Sledgehammer.thy`、`library/sledgehammer_solver.ML` | 6.0、6.2 | 本会话 |
| `contrib/Isa-Mini/library/proof.ML`、`Agent/agent.ML`（FactInTime） | 6.1、6.2 | 本会话 |

functor `Bounded_Count` 的 `meter`、`room`、`charge`、`count`（`Simp_Steps` 与 `Goal_Count` 两个实例都有），`Simplifier.eq_solver`、`Simplifier.assumed_prems`，都已经在那棵树里。缓存只用这四个。
`uncounted` 已经从 `Bounded_Count` 的签名里去掉（那棵树的 `5109447`，2026-12-03），换成两个"单独跑"的有界运行 `limited_alone`、`counting_alone`：交给函数的 context 里只有新开的那一个计数器，meter 也拿掉了。`inherit` 改成只加不减。缓存不用这些。
  消条件的步数照旧不进外面的 meter（第 3 节第 10 条）：`Concept_Type.closing_rewrite` 与搜索里有上限的消条件现在都用 `limited_alone` 开自己的上限（`contrib/concept` 的 `68389cc` 起），效果与原先"先 `uncounted` 再 `limited`"相同；查事实的 solver 那一步也改用了它。

## 8. 测试与变异

### 8.1 搜索这一侧（concept A1 的测试 theory；一个计数器只给一个测试 theory 用，两个 theory 的证明是同时跑的）

测试里起带条件的嵌套搜索用现有的替身过程（`Search_Nested_Test.thy` 的 `probing` 等，它们从 selector Simpset 里调带条件的搜索）。
这个替身 simproc 对 selector Simpset 碰到的每个 `grp _`、`cgrp _`、`mon _` 都起搜索，会把这样的前提证成 `True` 消掉；要一条留着的前提，用别的 concept（第 5 条为此新建了 `cc5`）。

造法：键按同一个值比这次调用的 simpset（4.13），而 `Simplifier.add_prems` 造出另一个 simpset；所以测试里凡加前提的，先像 simp 的入口那样记下这次调用的 simpset，否则同样假设的两次也不命中（concept A1 2026-12-07）。
只在 theory 层跑的目标在那里全是"没有方案"，只测得到一种结果；要几种结果的（第 1、2、14 条）放在证明里（例如 `grp G` 是 concept 事实的证明里）。

测试的位置：随缓存一起提交进 `contrib/concept/tests/Search`，session `Concept_Search_Test`（A 区的 27 个搜索测试 theory，六个缓存测试在其中，连同 `search_vectors.txt`；concept A1 说作者同意了搬进包里；新文件逐个等他批准）。
提交之前在 `ai-artifacts/concept_A_prototype/cache_merge_tests`，session `Concept_Cache_Merge`；缓存的代码在 `contrib/concept` `26f978c` 之上的副本 `ai-artifacts/concept_A_prototype/cache_merge`。
进度（concept A1）：
各条都写了、通过（concept A1 2026-12-08）；`contrib/concept/tests` 的三个 session 与起名的测试也通过，import 测试的输出与改动前相同。
做法：步数上限、目标数上限、消条件的目标数上限、深度上限各从 0 扫到够用，每个值上带缓存与不带缓存交回的结果与各计数器的读数逐项相同；再数真做的搜索（`count_made_for_tests`），核对该取的取了、不该取的真做了。

1. **总的对拍**：现有的全部搜索用例，带缓存与不带缓存各跑一遍，逐个比较结果、`search_with_counts` 交回的目标数与各计数器的读数，必须相同。不带缓存的那一遍用一个只在测试里有的开关关掉查与记。
2. 同一个目标、同样的前提问两次：第二次命中（用缓存计划 3.8 的记号数：命中时一个目标也不重新给形式）。三种结果各一例：证出、带条件、找不到方案。
3. 前提：
   - 多一条或少一条：不命中。同样的几条前提、次序不同：不命中。
   - 同样的命题，一处在槽 `Premises` 里、一处是 simplifier 假设的：不命中。
   - 同样的命题，一处是 simplifier 假设了自己的前提、一处是用 `Simplifier.add_prems` 放进去的已证事实：不命中。
   - 键的第 1 项（放在这一条的测试里）：同一个目标，`max_leaps` 不同（`max_distance` 为 0 与不限），两者结果不同：不命中。
   - 造法：不同的那条前提不能是要问的 concept 事实本身，否则 simp 在起搜索之前就用它把那个条件化成 True，一处根本不搜索，什么也测不到；让它只在一处的蕴含之下，两个方向各测一次（B 区设计小组 2026-12-07 final_judge.md 2.5 的 T2）。
4. 怎样消条件：一次被包装的调用里，两次最外面的搜索用不同的 solver（一次不消条件，一次用现成的 solver），走到同一个里面的目标，第二次必须自己证。
   这一例也抓 8.2 的变异"键里放的是这次搜索自己的 `closing`"：两处里面那次搜索自己的 `closing` 相同，变异之后第二次里面那次错命中，4 次搜索只做了 3 次（concept A1 2026-12-08 实跑）。
   嵌套的搜索自己的 `closing` 不同而最外面那次的相同：命中。这一例不造测试，由读代码说明：键里是这次调用的 `closing`，嵌套的搜索自己的不进键；
   要造两个以不同 `closing` 作用于同一个条件的过程得改 theory 数据（concept A1 2026-12-07 定，本会话同意）。
5. 这次调用的 simpset 里的前提，与键的第 7 项：
   - simplifier 手里全部的前提单独不同（键的第 3 项的第二份）：对最外面的搜索，它总与这次调用的 simpset 里的前提一起变，所以在 selector Simpset 的运行里造：运行里多一条已证的事实 `TrueI`，不命中。
   - 两次最外面的搜索，自己的前提相同，但一次的某条前提是用户的 simplifier 假设的、另一次是 selector Simpset 的运行假设的：不命中。（用一个替身 simproc 加一条 selector 的同余规则来造，不只靠 `add_prems`。）
   - `making_form`：同一个目标、都没有前提，一次从 selector Simpset 的运行里起、一次从用户的 simp 起：不命中。
     不命中的只是这两次搜索本身；它们里面定形式时起的搜索两边都在 `making_form` 为真的地方，照样命中。
   - 处理过的前提的清单：同一个目标、同样的前提、`making_form` 都为真，前提 P1 在一处是拆开的、在另一处只登记：不命中。
     两处照 4.2 第 4 项的例子造：一处是 `making_form` 为假的一次消条件假设了 P1，再在它里面给一个目标定形式时问；另一处是 selector Simpset 的运行自己假设了 P1 之后问。
     P1 取一条拆开时会多出条目的 concept 事实，使两处的结果或目标数真的不同。
     再一例：P1 在一处只登记，在另一处没有经过 handler（用 `rewriting_and_lookup` 的消条件带进来的）：不命中。
     造法：P1 要是一条不经 handler 而 handler 又有工作可做的命题。`rewriting_tac` 新带进来的只有成立的假设，而它们从不是 concept 事实（4.3 第 7 项），所以 P1 取 extraction rule 拆得开的命题。
     concept A1 的例子：`xin K`，加 extraction rule `xin K ⟹ cc5 K`；一处是 `rewriting_and_lookup` 的消条件把它作为成立的假设带进来（清单为空），一处是 selector Simpset 在 `imp_cong` 下假设它（只登记），两处的 `prems_of` 都是 `[xin K]`。
     （起初用的规则前提 `cc5 K ⟹ grp (n5 G K)` 不行：它的假设是 concept 事实，这条前提就不算 concept 前提，整条作为条件，没有成立的假设。）
     再一例：两条前提 P1、P2 都能给出同一个命题，两处的前提与方式都相同，只是处理的先后相反：不命中；先后相同：命中。
   - 清单里带新编号的一项（4.3 第 7 项）：消条件里 handler 的工作起了搜索，同样的问题问两次，两次都真做（缓存代码的评审 2026-12-08 补的）。
6. 步数：
   - 记录由一次没有任何计数器开着的最外面的搜索产生（像用户的 `simp` 里一个替身 simproc 起的那样：不要条件，`max_leaps` 为 1，用现成的 solver），在一个有界的单元里被一次嵌套的搜索取；单元的读数与真的搜索一遍相同。
   - 剩下的步数不够付时不取、真的搜索，单元照没有缓存时那样停下。
   - 有步数上限的消条件：它的步数不在记录的步数里；它途中起的搜索命中时，付在那次消条件自己的上限上。
   - 没有步数上限的消条件（4.2 第 9 项）：它的步数在记录的步数里，命中时照付；包着这次搜索的有界单元的读数与真的搜索一遍相同。
7. 目标数：
   - 嵌套的搜索命中时，外面各个目标数计数器的读数与真的搜索相同；余下的不够付时不取、真的搜索，整次调用照没有缓存时那样被上限停下。
   - 记录里的目标数包括这次搜索自己的消条件里告诉的目标，与它里面的搜索告诉的。一个没有交回结果的单元里的命中，付掉的目标不放回（与真的搜索相同）。
   - 消条件里起的搜索命中时，付在那次消条件自己的计数器与外面各个计数器上；那次消条件余下的不够付时不取，它照没有缓存时那样"到了上限"，条件留着。
   - 三层（最外面 O > 中间 M > 里面 S）：S 取一条记录；M 照记，M 的目标数里有 S 付的那些；之后在余下的目标数恰好比 M 的目标数少一的地方问 M 的那条记录，不得取。
   - 被自己那次调用的上限停下的最外面的搜索，三例：交回已有的方案并说"收集被打断"的；以"被停下"失败的；交回的值上看不出被停过的（距离为 0，或只要一个方案）。
     之后一次键相同的嵌套搜索不得取那条记录，那次调用照没有缓存时那样走；而再起一次键相同的最外面的搜索，命中（按记号数），交回同一个值与同样的 `goals`。
8. 深度：
   - 记下时放得下的记录：在更深的起点处，放得下就取，放不下不取。
   - 记下时放不下的记录，三种来由各一例（被深度上限拦过一步；拦下的那一步在它里面的嵌套搜索里；它里面的嵌套搜索因为起点已到上限而直接结束）：同一个起点命中，起点差一不命中。
     （造第三种时，起了那次嵌套搜索的那个目标自己不能先被它那一步的深度判断拦下。）
   - 第 6 条的那条记录（一步深度判断都没走到的），由一次起点已到上限的嵌套搜索来问：不得取，那次搜索照没有缓存时那样以"没有方案"结束。
   - 三层（O > M > S）：S 取一条记录，M 照记；之后在一个"只有 S 平移后的深度放不下"的起点处问 M 的那条记录，不得取。
   - 里面的搜索在外层里只被问一次（断言替身只跑一次）：它的深度判断照样进外层的账（缓存代码的评审 2026-12-08 补的）。
   - 嵌套搜索的个数随深度成倍增长的规则集（concept A1 2026-11-29 实测的那一个：两条规则 `pp (pf X) ⟹ m (pc X)`、`pq (pf X) ⟹ m (pc X)`，两条 simp 规则 `m (pc Y) ⟹ pp Y`、`m (pc Y) ⟹ pq Y`，目标 `m (pc a)`）：
     真正做的搜索的个数随深度上限线性增长；结果与目标数的读数同没有缓存时一样。
     （concept A1 2026-12-08 量的：深度上限 1–9，真做的搜索是 2、3、…、10 次；不带缓存时替身 simproc 被调的次数从 6 涨到 3066。）
9. 距离：碰过带条件的一步的记录，只在 `start_dist` 相同处取。像证条件的过程今天那样起的不要条件的搜索，目标有一条带条件的规则：它不算碰过，在另一个 `start_dist` 处照取。
   经过一次命中：一次搜索 M 自己的规则不留条件，但它里面经命中取到的记录碰过带条件的一步，M 也算碰过，在另一个 `start_dist` 处不得取。
   concept A1 的例子：先单独问带条件的 `cgrp (lp G)`；再由 `qq3_grp` 的条件起 `grp (mm G)`，它唯一的规则 `mm_grp` 不留条件（一个过程搜索 `cgrp (lp G)` 之后关上 `uok G`），`cgrp (lp G)` 由记录给出；
   之后在 `qq4_grp` 之下、距离 1 处问同一个 `grp (mm G)`，必须重新做。造这一例时 M 自己不能有留条件的步，否则它本来就碰过，测不出命中时并的账。
10. 外面正在解的目标（下面"不记"的各例都用记号数来验：之后在形式 F 不是外面正在解的地方、用同样的键再问一次，必须重新给目标定形式）：
    - 记录碰过的形式是取用处外面正在解的：不取。
    - **里面的搜索因为最外面那层而放下一个目标、自己照样正常交回：包着它的那次搜索不记。**
    - **里面的搜索以放弃结束**：O > M > I，I 是从 M 的 `tell` 里起的；I 放下一个形式 F 是 O 正在解的目标，带着 O 的记号以 `GIVE_UP` 结束；M 把自己的那个目标放下，经另一条规则找到不留条件的解法、正常交回。M 不记。
    - **里面的搜索所在的单元到了步数上限**：同上，但 I 放下 F 之后，包着 I 的那个 selector 单元到了 150 步、交回"没有结果"；M 照常往下走、正常交回。M 不记。
    - **里面的搜索的放弃被一个 solver 吞掉**：I 在 M 的一次消条件里起，放下一个 O 正在解的形式、以 `GIVE_UP` 结束，solver 接住它、当作没证出；M 正常交回。M 不记。
    - 里面的搜索只因为紧挨着它的那一层而放下目标：那一层照记，记录能命中。
    - 三层的一例（最外面 > 中间 > 里面，里面命中一条记录）：那条记录的账并进了中间与最外面两层。
    - 缓存计划第 4 节的用例（`ASIDE`、`WAIT`、`GIVE_UP`、记号）结果不变。
11. 键的第 6 项与 simp 的入口：
    - 同一个目标、同样的前提，在两个内容相同而不是同一个值的 simpset 下各问一次：不命中。一次被包装的 `auto` 内部两次 simp 调用问同一个目标：命中。
      `simp add:` 多一条能消掉条件的规则时与不加时各问一次：不命中，结果不同。
    - solver 的清单：经 `simp_cterm` 进来的一次化简里，主化简里起的搜索与解一条规则的条件时（subgoaler 里）起的搜索，目标与前提相同：消条件试 solver 的次序相同（都是记下的那个 simpset 的），结果相同，命中。
      这一例抓不住"消条件用搜索所在处的 solver 清单"：subgoaler 只换安全的 solver，消条件用的是不安全的那些。抓它的一例：用户的 simpset 自带一个 solver，搜索从 selector Simpset 的运行里起，条件必须由那个 solver 关上。
    - simp 的入口：没有人包时，一次 simp 调用之内同一个问题只搜索一次，两次 simp 调用之间不共用；嵌在 simp 里面的化简（selector Simpset 的运行、消条件）不另开表、不改记下的 simpset。
    - 不在任何 simp 调用里起的最外面的搜索（proof method）：没有人包时它的表只活在这一次调用里。
      一次被包装的调用里，两次这样的搜索在两个不是同一个值的 simpset 下问同一个目标：不命中（查表之前槽已经填上）。
12. `with_concept_cache`：里面两次最外面的搜索共用；交回的 context 里没有表；嵌套时里面是一张新表、退出后外面那张原样回来（"没有 import `Concept` 时是恒等"挪到 8.3，由本会话测）。`without_concept_cache`：里面每次 simp 调用、每次最外面的搜索各用各的表；退出后外面那张原样回来。
13. 本包改 context 的几处：一次被包装的调用里，方法 `concept_fact` 靠子目标的前提 `A` 证出一条，之后在没有 `A` 的地方问同一个目标，不命中；`prove_subgoal` 与方法 `concept_fact` 拆子目标前提的途中起的搜索不进外面的表（子目标有前提时）；`with_premise` 一次拆前提的途中对同一个目标起的两次搜索不进外面的表：同在一次 selector Simpset 的运行里的，第二次命中（那次运行是一次 simp 入口，开了自己的表，4.10），不同的运行之间各做各的；
    `hold_premises` 的那次转换里起的搜索不进外面的表；它把一条前提放进查找表时（`further_forms`）起的搜索也不进。
    两次转换之间本来就因键而分开（`hold_premises` 加了前提的 simpset 每次是新的值），所以"不拿掉表"只在一次转换之内看得出：一次转换里的每次搜索都真做（concept A1 的例子：4 次问，4 次真做）。
14. 并行：几个任务同时问同一批目标，结果与读数每次相同（反复跑）。
15. `concept_fact_trace` 开着：不查不记，印出的东西与今天相同；`concept_extraction_trace` 开着时同样。
16. 缓存计划里钉着"一次调用之内的表"的用例（`calls`、`ticks` 的数，从表里取的子树）照新的行为重算。**其中结局变了的（证出与否、带的条件），重新钉住之前先报告作者。**
    结局变了的只有 `Closing_Level_Test` 的两例，都在深度上限 2 处由"证出"变成"没有方案"（4.12 的后果）："倒过来的合取"，与备忘里"自己证出了新事实的那次关条件"。照新行为钉住【作者 2026-12-07「按你建议来」】。
    其余的只差调用次数、`ticks`、最少的目标数上限或推导的样子；开、关缓存两边的结果与最少上限处处相同（concept A1 2026-12-07 对拍）。
17. 参数的名字（4.14）：4.14 的那个例子，第二处不得取第一处的记录的错误结果，结果与没有缓存时相同；
    同一个键在两处问，一处 context 的名字表里 `x` 已被 simplifier 占了、一处没有：搜索给参数起的名字相同，命中；
    一次搜索之内参数互不同名：4.14 里 `gprod` 的那个例子（一个目标在顶层要一次、在一层带假设的 `⋀` 之下又要一次）证得出，定理建得成；
    规则里绑定变量的名字与 context 里一个固定的变量同名、那个变量经一条 simpset 里的规则进到条件里：不相混；给用户的条件里仍是规则写的名字。
18. 规则留下的变量的编号（4.9）：一条带留下的变量的记录命中两次，两处交回的结果里这些变量的编号不同；为变量取值的运行带来的变量同样。
19. 外面的步数计数器到了上限（4.5）：`closing` 没有步数上限，它的 solver 吞掉外面计数器抛的 `EXCEEDED`，搜索仍交回一个值：不记，之后余下足够步数时同样的键重新搜索。
    外面的计数器用 `Simp_Steps.counting` 开：`limited` 在自己的计数器到了上限时丢掉函数交回的值，看不见"计数器到了上限、搜索仍交回一个值"。
20. 处理前提的方式不同（4.3 第 7 项，修法定下之后）：同样两条前提，一处由 asm_full 一起处理，一处逐条处理，第二条要靠第一条给出的条目才拆得出某条 concept 事实：两处互不命中。
21. 规则的先后（4.13）：4.9 的那个例子里的两处，`prems_of` 不再相同；把它放进搜索的条件里，两处互不命中，各自与没有缓存时相同；同一个例子在同一种假设方式下再问一次：命中。
    在这棵树上两处的消条件改写得一样（concept A1 的例子里都把 `fx 0` 化成 `hx 0`），所以两处的结果碰巧相同；互不命中由真做的搜索的个数验。
22. 搜索里固定变量起的名字（4.14 末；concept A1 2026-12-07 写了，在工作副本里，通过）：
    项变量、类型变量各在名字表与计数器都不同的两个 context 里固定，次序相同；`FOCUS_PREMS` 在名字表不同的两个 context 里前提逐字相同、状态原样回来、tactic 留下的变量不与前提的变量相撞（`names_work/names_test/Names_Test.thy`）；
    裁定里的例子：规则 `nR (b + a) ⟹ cgrp (nk G a)` 留下 `?b`（`concept_fact_instantiate_rule_variables = false`），simp 加交换律，同一个条件在顶层与 `∀b` 之下各要一次：带缓存与不带缓存结果相同，第二处命中（`cache_work/Fixed_Names_Test.thy`）。

### 8.2 变异（每个单独装上，测试必须失败）

结果（concept A1 2026-12-08，缓存代码的评审之后重构过的代码上）：每次只装一个，在 `ai-artifacts/concept_A_prototype/cache_merge_mut`（session `Concept_Cache_Merge_Mut`）上构建，构建失败才算抓到；
58 个里抓到 56 个（那里的 `results_run4.txt`，与后补两个的 `results_run5_j_leaps_taken.txt`、`results_run8_t_hit_unconditional.txt`；第四轮之后的改动不改变行为，那 54 个没有重跑）。没抓到的两个：`FOCUS_PREMS` 不把 maxidx 提回（抓它的测试在另一个 session，见本节末）；清单每一项的假设（分不开，见"键的第 7 项的清单"一条）。
早先几轮没抓到、补了 8.1 的用例之后抓到的：键里少 `max_leaps`（第 3 条）、少 simplifier 手里全部的前提（第 5 条）、消条件用搜索所在处的 solver 清单（第 11 条）、`hold_premises` 的那次转换不拿掉表（第 13 条），以及下面标出的几个。
另有两个更难抓的变体，也抓到：参数的名字表从"context 的名字表加上键里的名字"起；记录里的目标数只数这次搜索自己告诉的（只用于核对与付）。与别的重复的一个（`g_own2`）去掉了。
没做的标在各项后面。缓存代码的评审（`ai-artifacts/concept_cache_review_2026-12-08/ruling.md`）补的四个也在下面。

- 键：少比一样，各一个（`max_leaps`、`unconditional`；槽 `Premises` 里的前提；simplifier 手里的前提；假设了自己的前提；这次调用的 `closing`；这次调用的 simpset 里的前提；simpset 的身份；`making_form`；处理过的前提的清单）；
  清单里不记处理的方式；清单里不记只登记的前提；清单按集合比（不看先后）；最外面的搜索先查表后填 simpset 的槽；参数的名字表从搜索所在处 context 的名字表起（4.14）；参数的名字按位置定（4.14；照读代码的结论，`gprod` 的例子抓它）；命中时不给留下的变量换编号；
  键里放的是这次搜索自己的 `closing`；第 5 项放的是最外面的搜索的前提而不是这次调用的 simpset 里的前提；前提按包含比；前提按集合比（不看次序）。
  "少比 `unconditional`"由第 3 条抓到（1 次真做，而不是 2 次）。两边问同一个目标时，键与取时的核对里没有别处分开两者（缓存代码的评审 2026-12-08 逐项核过），这一项是唯一分开它们的。
  （第一轮没抓到它是测试的错：那一例实际问了两个不同的目标，表按目标查，两次搜索走不到比键那一步。）
- 键的第 7 项的清单，每一项各少比一样：handler 处理它时 simplifier 手里的前提（第 20 条抓到）；它的假设；4.3 第 7 项为起过搜索的那一项带上的新编号（第 5 条最后一例抓到）。另有：`run` 进门不设"有没有起过搜索"的记号（`note_search`；同一例抓到）。
  这四个是评审补的。带新编号的那一项原有的测试从来造不出来（替身 simproc 不进消条件），所以加了第 5 条的最后一例。
  同类的另一个："从表里取到的搜索不设那个记号"（记号设在查表之后）。`41d86db`（4.12）之前没有测试抓它；之后由 `Search_Cache_Nested_Test` 第 6 例、`Search_Cache_Depth_Test` 第 8 例抓到（concept A1 2026-12-08）。
  **只比假设的那一个没抓到，也造不出抓它的测试**：两项只差假设时，simplifier 手里的前提也跟着不同，键的第 3 项先把两处分开。同"并进来"一样记下，不算缺测试。
  （simpset "按内容相同而不是按同一个值比"不算变异：它没有现成的比法，而且只会多命中正确的记录。）
- 记：不记失败的结果；记了以异常结束的搜索；记了外面的步数计数器已到上限时交回的结果；只看这次搜索自己放下的目标（不看它里面的搜索放下的）；只看这次搜索自己被深度拦下的一步；嵌套的搜索进门时的深度判断不记进账；
  账只在里面的搜索正常交回时才并。（原先还有"`Concept_Type.restoring` 把账放回到那个单元开始之前"：`restoring` 随 4.12 去掉了。）
  "只看这次搜索自己被深度拦下的一步"由第 8 条的最后一例抓到（深度上限 8 处）。
  （早先没抓到：第 8 条三层的那一例里，里面的搜索在同一次外层搜索里被问了第二次、取到自己的记录，命中时整份深度照样并进外层的账，所以看不出；于是加了里面的搜索只被问一次的那一例。）
- 取：不核对深度；记下时放不下的记录在别的起点也取；不核对距离；不核对不相干；不付步数；不付目标数；最外面的取用处也核对目标数（少命中，由第 7 条末的记号数抓）；步数或目标数付不起时照样取；
  命中时不并账；命中时写记录的深度而不按取用处的起点平移。
- 步数量成"最里面那个开着的计数器涨了多少，没有计数器时是 0"。目标数只数这次搜索自己告诉的，不含它里面的搜索与它的消条件里告诉的。
- "碰过带条件的一步"在看搜索要不要条件之前就记上了（少命中，由第 9 条的记号数抓）。
  装在 `taken` 里、丢掉之前（一步带着不成立的条件就记上），由第 9 条抓到。（早先装在内核那一支，`judged` 的 `Kernel.Leaps`，那里不改变任何行为：不要条件的搜索在 `taken` 就丢掉了那一步。）
- 命中时并进去的账不带"碰过带条件的一步"（平移后的账里这一项是假）：由第 9 条"经过一次命中"那一例抓到（复审的读者提的）。
- simp 的入口与 simpset 的槽：消条件用搜索所在处的 solver 清单；嵌在里面的化简改写了记下的 simpset；simp 入口有表开着仍新开一张；`put_selector_simpset` 不填槽。
  **没做："嵌在里面的化简改写了记下的 simpset"**：要改 Pure（槽只在空着时记）。构建之前的探针核过这一点（4.11："里面换了规则再进一次入口，表与记下的值都不变"）。
- 槽：`with_concept_cache` 退出时不放回；嵌套时沿用外面的表；`prove_subgoal` 或方法的 `concept_fact_tac` 只在它的搜索外面拿掉表（没有从拆前提起）；`with_premise` 不拿掉表；`hold_premises` 的那次转换不拿掉表。
  "只在它的搜索外面拿掉表"没有照原样做，用"整个不拿掉"代替，抓到了。
- trace 开着时照样取。
- 起名（4.14 末）：固定变量换回名字表起名（`Variable.import_inst`）：8.1 第 22 条的三项各自失败，裁定里的例子带不带缓存结果不同；`Concept_Type.FOCUS_PREMS` 不把 maxidx 提回：第 22 条的最后一项失败。
  后者在 `Concept_Cache_Merge_Mut` 里没抓到：抓它的 `Names_Test` 在 `names_work`，不在这个 session；提交起名（`7f2ed29`）之前在那里抓到过。

### 8.3 调用方这一侧

进度（2026-12-08）：第一条在共享树上做了（6.0 末）。其余写成 session `Concept_Cache_Callers_Test`（`ai-artifacts/concept_cache_callers_2026-12-08/`，不提交；Minilang 一系在那里从源码装载，concept 的树上没有它们的 heap），
测试 concept 在测试 theory 里自己声明，不依赖 concept A1 的测试 session（装载它会往包里写 `.out` 文件）。计数写进 `callers_concept.out`。
**在 concept 的树上通过了**（作者让本会话跑，2026-12-08 14:24 起；Pure、HOL 带 `clasimp.ML` 的改动重建，HOL 的证明全过；concept 包的五个测试 session 也全过）：
- 没有 import `Concept`：包装恒等，`SIMP`、`fast_mepo` 照常证出，试编译在这棵树上成功。
- 有 `Concept`：两次分开的 simp 调用，不包时 2 次搜索，包了 1 次；`Concept.tactic_entry` 之下也是 1 次（`clasimp.ML` 各入口做的正是这个）；
  `auto`（证得出与证不出各一例）、`fastforce`、`fast_mepo` 包与不包、带与不带缓存交回的状态相同，搜索数相同或更少。
- 一个写测试时才弄清的事实：simp 的入口在 `simp_tac ctxt` 求值的那一下（`generic_simp_tac` 与 `simp` 的 `let`）。所以 `ALLGOALS (asm_full_simp_tac ctxt)` 是一次入口、各子目标共用一张表；
  `fastforce` 在 `fast_tac ctxt` 求值时就造好了它每一步的 tactic（连同 simp 的包装），整个调用也只入一次。`clasimp.ML` 改动之前就会每步各开一张表的，是 `auto` 的深度搜索（`nodup_depth_tac` 每一步重套包装）与 `clarsimp`、`force` 里分开的几次 simp；
  测试从 `clasimp.ML` 外面够不着 `nodup_depth_tac`，所以改动前后的差别没有在这里量，量的是 concept B2 的那份（4.10）。
- 首次运行与重放（2026-12-09 加的第 4 例）：`run_mepo_and_render` 找到的文本 `(insert g assms, fastforce del: disjCI insertCI intro: disjCI insertCI)` 不带 `simp:` 修饰；
  首次运行与 `replay_mepo_proof` 的重放分开各做 1 次搜索，包在同一次调用里一共 1 次：重放取到首次运行的记录（6.2 那句由此证实）。

- 没有 patch 的 Isabelle 上：`Auto_Sledgehammer` 与 Minilang 照常装载，适配就是恒等，现有的测试结果不变。
- 有 patch 而没有 import `Concept` 时（从 8.1 第 12 条挪来，concept A1 的测试 session 都 import `Concept`）：`with_concept_cache` 与 `without_concept_cache` 是恒等，被包的调用结果不变。
- 有 patch 并 import 了 `Concept` 时：一个带 concept 的目标上跑 `SIMP`，带包装与不带包装结果相同，带包装时搜索的次数更少。
  用户的 simp 里起搜索的是 concept B1 的 simproc `concept_fact`（`40f3dd0` 起在 theory 的 simpset 里；一个 simproc 管所有 concept，模式是 HOL 的每个命题，不是 concept 事实的当场拒绝；它的消条件没有自己的步数上限）。
- auto_sledgehammer：在同一个带 concept 的目标上调 `fast_mepo_tac`（包着的入口），与直接调它里面的 `run_mepo_and_render`（没有包，只有每次 simp 调用各自的表）比：证出的状态相同，前者真正做的搜索更少。
  不拿 `auto` 的整体来比次数：它用 `Par_List.get_some` 同时跑各个分支、有一个成功就取消其余的，次数随时机变；对 `auto` 只验结果相同。
  一次调用里，核对重放之内同一个问题只搜索一次；文本不带修饰时，核对重放取得到首次搜索的记录（6.2）。
  变异"入口没有包"：没有做。`fast_mepo_tac` 一次调用只求值一次文本（只在存下的证明重放失败、退回搜索时才有第二次），`auto` 的核对与重放要跑 sledgehammer；
  所以入口包与不包，在能在测试里造的情形上数不出差别。包的机制本身由第 1、4 例验住。
- Minilang 能在 concept 那棵树上装载：查过了，`Concept_Cache_Callers_Test` 在那里从源码装载 Minilang 一系，通过（2026-12-08）。

## 9. 分工、次序、构建

- 次序（作者交本会话定，第 3 节第 20 条；本会话照 concept A1 2026-11-30 提的定）：
  1. （做了，2026-11-30 09:20–09:28。）concept 的那棵树重建了一次，带上"`simp_steps.ML` 改成 functor"（generic_mksimps 的改动，concept A1 做的；`Simp_Steps` 的名字与类型不变）与本会话的 Pure 改动（4.11）。
     那棵树当时在 `45e26d2`，2026-12-03 起在 `7718fa9`（前提的次序，4.13）；4.11 列的那些函数从 `45e26d2` 的 heap 起就有，没有登记钩子时什么也不做。
  2. （做了，2026-11-30。）concept A1 提交了"一次调用的工作量上限"那一批（连同消条件在搜索的层里跑、成立的假设等）：`contrib/concept` 的 `c82988f`。
     本会话对着它重核了 4.2，把第五版的改动并进了正文，把函数名与它对齐（本版）。
  3. （做了：`contrib/concept` 的 `68505d2`，其后 `e9f068f` 加强了现成的 solver；本会话 2026-12-02 重核了 4.2。）concept A1 做"规则留下的变量取什么值"（作者 2026-11-30 08:16 交给它的 14 条决定）。它给搜索加的一个选项 `concept_fact_instantiate_rule_variables` 只有用户设，归第 3 节第 3 条的前提，键不变。
  4. （做了：`contrib/concept` 的 `c4596d2` 起，其后搜索又有几次提交；本会话 2026-12-07 对着 `9ca7614` 重核了 4.2。）取消 record extension 的重写（`CONCEPT_NO_EXTENSION_PLAN.md`，2026-12-02 经方案评审通过）。`match_rule` 里经 `truncate_eq` 的那一支在这一步删去（4.8）。
     搜索还要动一处读法：concept B2 的 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.2、3.3 要搜索在 `steps`、`rule_steps`、`has_applicable_rule` 里读用户登记的 record 引理（concept A1 2026-12-07：等那份计划过第二轮评审再写，写完给 hash）。那时再核 4.2。
     这一步还会改搜索认目标的办法（作者 2026-12-01 12:50:20 UTC 在会话 concept 0 里：「采用目标也按它写出来的样子查表」）：
     一个目标照它写出来的样子定键、匹配；它的形式与写法不同时，多一步系统的规则，前提是"写成形式的那个目标"，那是另一个目标。
     对本方案：键的第 2 项本来就是照写法比的，不用改，一种写法失败只记在那一种写法名下。
     "碰过的形式"（4.4）与"不相干"（4.5）记的、比的，必须就是搜索拿去同外面正在解的目标相比的那个东西。
     照 concept A1 的草稿 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md`（2026-12-02，还没有评审）4.6，那仍是形式的命题：一层为每个正在解的目标留下它的形式（形式那个目标的形式就是它自己），`tell` 拿被告诉的目标的形式去比；
     只有一次搜索之内的键改成目标自己的命题。所以这两处不用改；代码写成后对着重写后的 `tell` 再核一次。
     那一步是内核的一步：写法与形式不同的目标多告诉一个目标、多走一步深度。记录的目标数与"探到多深"照实量，自然跟着变；缓存的测试写在重写之后的代码上，所以本方案没有已经钉住、因此要改的数。
  5. concept A1 在重写之后的代码上实现缓存（`concept_search.ML` 与测试），concept B1 改它的几处（第 7 节）。
     **做完了**：提交为 `contrib/concept` `6d8054d`（2026-12-08，作者批准，已推送；测试搬进 `tests/Search`，8.1）。
     经过：8.1 的测试全部通过；缓存代码的评审（`ai-artifacts/concept_cache_review_2026-12-08/ruling.md`）没有一处给出错的结果或计数，小处 concept A1 改完（验证时另修好一处变慢，4.4 末）；
     只看改动的简短复审（`.../rereview/`）说可以提交；变异 58 个抓到 56 个（8.2）；4.3 第 7 项数过了，不改。本会话对着它重核了 4.2（11.5）。
  6. 本会话做 auto_sledgehammer 与 Minilang，与第 5 步一起做。它在技术上只依赖第 1 步（没有登记表时包装是恒等），但提前做没有好处：
     看效果的测试（8.3）要等第 5 步；这两个仓库的源码别的会话随时在用，改了而又测不出效果是白担风险；
     Minilang 那边 concept B1 的一个 fork 正要加它自己调 `extract_concepts` 的那一步（6.1），等它改完再动同一批文件。
  第 3、4 步每提交一次，concept A1 把 hash 给本会话，本会话对着新代码重核 4.2（那一节现在是对着 `c82988f` 逐项核的；其后的 `7230937` 只改了消条件的步数数在哪里，已照改）。
- 为什么缓存排在重写之后：重写牵动每个分区，别的会话都在等它；缓存只省时间，而一次调用之内的共用今天仍由已有的那张表提供。
  缓存写在重写之前的话，它的测试 theory 要跟着重写一遍，还要多写 4.8 的那条过渡规矩；两件事也不宜同时做：重写要改类型层两千多行（那份文件第 4 节的估计），其间 session Concept 未必构建得过，缓存就无从测试。
  本会话原先留了一句：重写迟迟不开始、而 simproc `concept_fact` 已经提交（用户的 simp 从那时起才起搜索）的话，重新考虑把缓存提前。
  2026-12-01 这个 simproc 提交了（`40f3dd0`），重写的设计还没有原型、作者也还没有整体批准。重新考虑的结果：**次序暂时不变**。
  - 理由：还没有哪个库在用 concept（库的移植排在重写之后），现在没有人被搜索的速度拖住；上面说的两条代价都还在。（当时还有一条理由：4.14 的漏洞没有修法；2026-12-01 修法定了，随缓存的代码一起写，这一条不再是理由。）
  - 用真的 simproc 重做了 2026-11-28 的测量（2026-12-01；`ai-artifacts/concept_cache_measure/`，session Concept 在 `40f3dd0` 的一份拷贝加计数，不提交）。
    作数的是 15:15 在 cslh19 上的那一次（作者 15:01、15:06 在会话 concept B2 里批准的；同一次也量了 concept extraction 的时间）。
    同样的 9 个目标、5 种方法，45 次 tactic 运行，带 simproc 与去掉它（`simproc del: concept_fact`）各一遍：
    - 带 simproc 时一共起 450 次最外面的搜索，没有嵌套的搜索；**搜索占 tactic 时间的 23%**（23 毫秒之于 101 毫秒）。
      一次失败的搜索约 0.02 毫秒，一次证出的 0.05 到 0.1 毫秒。
    - 照本文件的键（处理过的前提的清单除外，它还不在代码里），其中 171 次（38%）有先前做完的同键搜索：那次证出的 40 次、失败的 131 次，
      合搜索时间的一半（12 毫秒），即 tactic 时间的 12% 上下。
      次数与替身那次相同。按方法：`simp` 53 次里 8 次，`clarsimp` 59 里 14，`force` 86 里 23，`auto` 92 里 29，`fastforce` 160 里 97。
    - 键里放不放 simpset 的身份，命中的次数一样（171）：这些运行里各次 simp 调用进来时的 simpset 都是同一个值。
    - 45 次运行里 38 次的结局因 simproc 而不同（去掉它时一个也证不出），所以"带与不带各花多少时间"（101 之于 96 毫秒）比的不是同一件事。
    - 先假设 400 个不相干的群并拆进表，再跑同样的 45 次：搜索的时间不变（24.6 毫秒）。表的大小在这里不影响一次搜索花多久。
    - 每次搜索很小（450 次一共告诉 692 个目标），整套运行一百毫秒：这个规模上缓存省下的绝对时间很少。
    - **更正**：本会话此前报过"搜索占 tactic 时间 45%"（2026-11-28，替身 simproc）与"48%"（2026-12-01 13:59 本机那一次）。
      那两个数把计数代码自己在搜索里面花的时间（给事件排版、写文件）也算了进去；把它挪到计时区间之外后是 23%。次数（450、171、40、131）不受影响。
  - 所以结论不变，理由比先前更强。会改变它的事：真实的库里搜索变大（嵌套的搜索、带条件的等式出现）而占掉的时间明显更高，或 concept B1、concept A1 的测试因 simproc 明显变慢；
    或更多的工作挪到目标处的搜索上。
  - 2026-12-02 concept B2 转来"尽量少用 concept extraction"小组的结果与作者的答复（16:21:29 UTC 2026-12-01：「赞同 2 批准；1 和 3 方向上同意，但 1 等量出来的数字再最终定」，原话核过）：
    其中第 3 条让搜索在目标处读用户登记的 entailment，于是更多的工作落在搜索上，缓存更有用。
    **次序仍不变**：重写已经开始（concept A1 的类型层已过代码评审），缓存必须写在重写之后的搜索上，提前无从写起。变的是重写一完就接着做，不再往后放；新的类型层与搜索上要重新量一次搜索占多少时间。
  - 2026-12-08 在提交了的缓存上量过一次（concept B2，同上那份报告；移植的 HOL-Algebra，181 次方法调用，cslh19 两次构建各 8 轮）：最外面的搜索 522 次，缓存答 278 次；
    181 次调用一共 3189.2 毫秒，不带缓存 3207.3 毫秒（×0.994）。这批材料上搜索小，缓存省下的时间也小。
  - Zone B 另外设计过的一个缓存（每个证明里把 simp 假设的前提只拆一次），concept B1 量过之后决定不做（2026-12-02）。它与本缓存无关，键的第 7 项的清单照旧。
  - 通用模块 `Generation_Cache`（`GENERAL_CACHE_MODULE_PLAN.md`）不适用：它按"键与依赖相同"取结果，管过期；本缓存的表只活一次 tactic 调用，取用还要核对深度、外面正在解的目标与余下的花费。那份文件第 7 节第 4 条也这样说。
- 每一次 `isabelle build` 都要作者的命令或点名那棵树的授权。本会话没有长期的授权：迄今的几次（2026-11-28 11:14、2026-12-01 13:58、15:01 与 15:06）各只管当时那一次测量。
- `CONCEPT_FACT_CACHE_PLAN.md` 仍由 concept A1 维护；它照本方案改写第 3 节。

## 10. 已知的限制

- 只认写法相同的目标；写法不同而化简后相同的两次搜索各算各的。
- 前提不同的两处不共用；实测里"同一个目标、此前在更多的前提下失败过"占 23%，这一类不靠缓存，要靠 simproc 不去问（已告诉 concept B1）。
- simpset 内容相同而不是同一个值的两处不共用（4.13）；重放与首次运行因此通常不互相取对方的记录（6.2）。
- 4.5 列的那些搜索不记，每次真的做；本包改 context 的几处（4.11）里起的搜索，只在那里面的一次 simp 调用或一次最外面的搜索之内共用。
- 极少数结果与今天不同（4.12）。
- 两次被包装的调用之间不共用（第 3 节第 13 条）。
- 普通的 Isar 方法没有包装：靠 simp 的入口，每次 simp 调用一张表；没有人包的 `auto`、`fastforce` 的多次 simp 调用之间不共用（4.10）。
- 两种情形仍靠前提、缓存管不住：simpset 里自己带状态的 simproc；在一次 simp 运行里面带着另一套规则再调 simp 的工具（4.13）。
- 时间上限、auto_sledgehammer 与 Minilang 里"只用一次"的规则，不在性质之内（4.9）。规则留下的变量的编号命中时换新的，不是例外。
- 参数的名字（4.14）与键的第 7 项的清单（4.3）随缓存实现了（`6d8054d`）；搜索里固定 schematic 变量、聚焦子目标时起的名字（4.14 末）在 `7f2ed29`。这几处不再是限制。
- 本包之外的工具在一次运行里从 context 的名字表取的名字（例如 `lin_arith`），是 4.9 的一处例外。

## 11. 各次评审与核对的意见怎样了结

### 11.1 第二版的评审（`wf_7d85b4d7-86a`，2026-11-28）

- C1（里面的搜索因外层放下的目标、被深度拦下的一步没有传到外面）：记与取用同一个判断；账边走边往外写（4.4、4.5）。
- C2（键没有管住消条件读的东西与 intro table 的 context 部分；本包改 context 时起的搜索进了共用的表）：键的第 4、5 项（4.3）；两处拿掉表（4.11）。"是否在 selector Simpset 里"不再是键的一项。
- C3（嵌套的搜索用的是外面的 `closing`）：键里放这次调用的 `closing`（4.3 第 4 项）。
- C4（两个步数的拆法与核对）：作者把规矩放宽了（第 3 节第 10 条），只有一个步数（4.4、4.7）。
- C5（"建定理只求第一个成立的解法的规则"是错的）：当时照实改了。现在求一个规则不再花步数（经截断转换的那一支删去），`run` 不求它们，这一条没有对象了（4.8）。
- C6（带着表量的时间成了不带表的重放的时限）：作者定三个入口都包，时限的余量写明（第 3 节第 14 条，6.2）。
- C7（去掉旧表会改变极少数结果）：写明（4.12），作者确认（第 3 节第 5 条）。
- C8、C10：驳回。C10 连带的一句（"搜索自己的 context 不带表"的理由是借来的）：改成照实说（4.10）。
- C9（几个变异没有能抓住它的测试）：8.1 第 4、5、6、7、8、10 条，8.2。
- C11（"没有要作者定的"与提案矛盾）：各项都已由作者定（第 3 节第 10–15 条）；还等他的一件写在文件头与 6.2 末。
- C12（"碰过带条件的一步"不准；起点起作用的地方说少了）：4.2 第 5 项、4.4。

### 11.2 第三版的复审（`wf_75408938-1ee`，2026-11-29）

- D1（没有一个测试让里面的搜索以异常结束）：8.1 第 10 条加两例（以放弃结束；所在的单元到了步数上限）；8.2 加变异"`restoring` 把账也放回"。
- D2（被上限停下的最外面的搜索会被记下、被嵌套的搜索取走）：最高点把被拒的那一次算进去（4.4）；4.5 那一项去掉，改成一段说明；8.1 第 7 条、8.2。
  与裁判建议不同的一处：用户规则的次数仍只对嵌套的取用处核对，这样被上限停下的搜索可以被同样的最外面的搜索取到（4.6 第 3 条写了理由）。
- D3（两种写错的实现没有测试）："记一笔"是一个函数、命中也走它（4.4）；8.1 第 6、7、8 条；8.2 加三个变异。
- D4（带包装的内核函数藏得不严；一个变异编译不过；一个测试够不到变体）：作者定三个入口都包之后不再有"带包装的变体"，包装就在 `run_mepo_and_render` 里（6.2）；8.3 改成直接调它来比。
- D5（"两个入口不包"没有经作者批准）：作者定都包（第 3 节第 14 条）。
- D6（"两处"没说范围，也没说别处为什么不用管）：4.11 补了范围、两种理由、给新地方的规矩。
- D7：驳回。4.2 第 4 项加了半句把语境点明。
- D8（去掉 `Outside` 之后 `entry option` 与 `Told` 的 `outside` 没有人用）：4.12、第 7 节。（`entry` 的样子 2026-12-02 改成交给写代码的会话定：重写要加一种没有条目的步。）
- D9（放回槽的函数叫 `closing`，与"消条件"撞名）：改叫 `put_back`（4.11）。

上面两小节里的条目编号（"8.1 第 n 条"）与"用户规则的次数""最高点"等说法是当时那一版的；用户规则的上限后来取消了，对应的设计现在是目标数（4.4–4.7、8.1 第 7 条）。

### 11.3 第五版的简短核对（一个 Opus agent，2026-11-29 12:30 前后）与第六版的重核（2026-11-30）

- 第五版的核对：两个入口盖住了用户层面全部的 simp，绕过它们的调用用的都不是带本包 simproc 的 simpset；套 auto_sledgehammer 整体时，各分支、核对、重放之间除 simpset 外没有搜索会读到的差别。
  它找出的两处写进了 4.13：solver 的清单在一次 simp 运行里会变（后来由 concept A1 定为取记下的那个 simpset 的清单）；带状态的 simproc 使 simpset 的行为不由值决定，要靠前提。
  它指出的几处说错的也改了：核对重放并不取首次搜索的记录；没有人包的 `auto` 是一次 simp 调用一张表；拿掉表的那几段里每次化简各有一张表。
- 第六版对着 `c82988f` 的重核，与此前不同的地方：
  - 用户规则的上限取消，花费的第二种改成目标数：记录里一个数，嵌套的取用处先问付不付得起再付（4.4–4.7）。
  - 键的第 3 项要三份前提（`Premises` 槽；simplifier 手里的；其中假设了自己的），4.3。
  - 键的第 7 项原先只有进门时的 `making_form`。它定不出已有的每条前提是拆开的还是只登记的（concept A1、concept B1 各给了一个例子，4.2 第 4 项），所以加上由 intro table 读出的每条前提的那个值。
  - solver 不得吞掉 `STOP` 的约定不再需要：停没停从计数器读。
- 第六版的简短核对（一个 Opus agent，2026-11-30；对着 `c82988f` 与那棵树的 `45e26d2`）：
  - 查过、没有找到问题的：4.2 的第 1–3、5、6、8、9、11 项与三条说明同代码相符；目标数作为花费（被自己的上限停下的搜索、消条件自己的计数器到上限、没有交回结果的单元里的命中、被吞掉的 `STOP`、最外面与嵌套之间互取记录）；
    "最里面的计数器的差就是这次搜索的目标数"；深度只比起点之和就够；消条件用的 simpset 由键的第 5、6 项与 `put_solvers` 定下；计划里的函数名在 `c82988f` 里都有。
  - **漏洞：参数的名字**（4.2 第 10 项原先写错了）：写成 4.14。concept A1 核过属实。修法 2026-12-01 定：名字表的起点改读键里的项，起名用专用的内部名字；它先提的按位置起名放弃了（理由在 4.14）。
  - 漏洞（窄）：键的第 7 项的"一位"分不出"只登记"与"没有经过 handler"。同一处它没能判断的一问：处理的先后要不要紧。
    concept B1 核对代码后答：要紧（条目归先处理的前提；被上限截断时条目本身也可以不同）。第 7 项改成"处理过的前提的清单，照先后"（4.3），两点都了结。
  - 说错的：交回的值只在"规则留下的变量的编号"之外相同：写进 4.9，命中时换编号。
  - 不清楚的：第 6 项在查表时可能还是空的：最外面的搜索先填槽再查表（4.1、4.3）。
  - 4.12 里 `Open` 的结论对、理由不对：理由照它的改了。
  - 文字：4.6 里一句属于历史的话删去；simpset 里规则的先后写进 4.9、第 10 节；"context 一层的东西"补上本包登记的别的数据（第 2 节）。
  - 它没有查的：`Subgoal.FOCUS_PREMS` 会不会在一次 tactic 里把前提登记成按命题索引的事实；extraction 的上限与处理先后的关系。

### 11.4 对着 `9ca7614` 的重核（一个只读的 Opus agent，2026-12-07；要紧的几处本会话自己读过；没有运行）

- 会破坏"结果一样"、已定了做法的：
  - 搜索的计数器（`5c7f952`）：查表排在它之后（4.1）。concept A1 也提醒了这一处。
  - `counted` 与结果里的 `way`（`cc6eb7e`）：一次命中不改 `counted` 的话，最外面那次被停下时说的"可能循环的规则"可以不同。记录记下最后写进去的路，命中时照设（4.2 第 12 项、4.4、4.6）。只影响那句话，不影响证明。
- 键要照实、已改的：handler 的第三条路"并进来"（`merge_work`），键的第 7 项的方式从两种改成三种（4.2 第 4 项、4.3）；没能构造出因此出错的例子。
- 消条件里固定子目标的参数时取的名字，与 schematic 变量的名字合成 4.14 末的一件；作者 2026-12-07 定了做法。
- 说明与文字：类型层不再起搜索，删了 4.2 末那条说明与 4.9 那处例外；这次调用的 simpset 只剩一份、由手上的事实做的规则没有了（4.2 第 2、5 项，4.3 末，4.11，4.13）；
  handler 也写 context 的 concept 事实（4.2 第 4 项）；匹配处由手上的事实关掉 concept 前提（4.2 第 13 项）；选项 `concept_fact_solver_in_simp`，`concept_extraction_limit_in_nested` 默认改成 50（4.2 第 11 项、4.3）；
  meter 只开在 `run` 里面（4.7）；登记过的工作经 `with_premise`，不用另拿掉表（4.11）。
- 看过、没有问题的：搜索结尾再消一次条件（`7111672`）并不只在最外面的搜索做，嵌套的搜索都是不要条件的，没有条件可消；最外面与嵌套之间别的差别本文件都已管住，`proved` 那张表随 4.12 去掉。
- 其后的 `b1d64f2`、`7328b05`（本会话 2026-12-07 读过）：前者只改 `tidy` 做定理的走法；后者 concept E 的 `concept_import.ML` 造副本都在从 theory 新造的 context 里，证明里的几条路不在 tactic 调用之内改 context（4.11）。4.2 不用改。

### 11.5 对着 `6d8054d`（缓存本身）的重核（一个只读的 Opus agent，2026-12-08；缓存的要紧几处本会话自己读过；没有运行）

- 没有找到缓存的代码与本文件的设计不符、或"结果一样"不成立的地方。
- 错的都是过时的状态句，已改：4.2 第 10 项（起名已不读 context 的名字表）、4.3 第 7 项（清单与修法已在代码里）、4.14 的标题、文件头、第 5、10 节。
- 不够准、已改：4.2 第 2 项（`Around` 里由最外面的搜索定一次的是四样，另有各层的账）、第 3 项（`put_as_selector_simpset`）、第 4 项（并进来的条件：只有一个假设、theory 的身份也在设定里）、
  第 5 项（solver 取 simp 调用进来时的那个 simpset 的；在 selector Simpset 的运行里起的最外面的搜索，`call_prems` 是被换下的那个的前提）、第 11 项（`concept_fact_max_leaps`、`concept_fact_cache`）、第 12 项、末尾 `Open` 的那条；
  4.4（账有四样；`way` 的记法定了）、4.6（命中时换编号）、4.7（meter 只在真的搜索时开）、4.11（填槽的两处的名字）。
- 4.2 没列、新加进第 10 项的：本包固定变量时读的 bound 计数器与 `Fixed_Types`、`schematic_premises` 的 `focus_cterm`，都随位置而变、不在键里，由 4.14 末管住。

### 11.6 对着 `69a99c5` 的重核（一个只读的 Opus agent，2026-12-09；item rules 只在声明时登记这一点本会话自己读过；没有运行）

- 其间 15 个提交，最大的是 item rules（`2131ab4`、`69a99c5`）。没有找到漏洞：造不出键相同、核对都过、结果或花费却不同的两处。键的代码没变。
- item rules 只在 concept 声明的钩子里登记到 theory（`register_item_rules`，经 `Concept_Package.Declared`），tactic 调用之内从不登记；它们是 context 一层的东西（第 2 节已补）。搜索照普通的反向规则读它们。
- 拆前提留下的东西变了（够得着 item rule 的项改记成 `Context_Facts` 里派生的事实），handler 的三种待遇没变；都只经拿掉表或不带表的几条路发生，由键的第 7 项管。
- 改了的说法：4.2 第 4 项（两种待遇的差别；`instantiations` 也读激活清单）、第 13 项、4.11（`concept_intro`、`[extract_concepts]` 自己拿掉表；没有前提时用 `tactic_entry`）、文件头与 4.2 的标题、第 2 节。

### 11.7 对着 extended_cong 的合并 `64ba2a0` 的重核（一个只读的 Opus agent，2026-12-11；下面列的几处本会话自己读过；没有运行）

- concept 的树换了 base（concept A1 2026-12-11 合并），simplifier 改动很大。没有找到漏洞：有没有缓存，结果仍然相同。
- 现在的 Pure 与 HOL 里没有登记任何关系、扩展的同余规则或条件 solver，本包也不用 extended_cong 的接口；所以下面几条要在用户登记了这些之后才起作用。
- 本会话读过：两处 `Concept.simp_entry` 与 `clasimp.ML` 的 `tactic_entry` 都还在；一批前提倒过来放进 simpset 的那一行还在（`raw_simplifier.ML:4815`），`add_prems` 仍是唯一写前提列表的地方；
  扩展同余规则与条件 solver 的槽是 simpset 的字段（`raw_simplifier.ML:578–597`），运行中的 `map_ss2` 原样传过，只有声明写它们（`:1329–1346`）；
  关系的 solver 解条件时用运行中的 context 的 `simp_prover`（`simplifier.ML:1136–1155`），所以那里另起的化简用的是同一套规则；`[sym]` 规则从 context 读（`simplifier.ML:1210–1222`）。
- agent 读出、本会话没有逐行读的：extended_cong 自己的两种缓存都不改变结果。
  一种是 `Generation_Cache`，只给关系之间的蕴含存路径，不证条件、不化简；另一种是每次 `rewrite_cterm` 新造的那份（条件的证明、正规形等），只活在那一次调用里。
  本包的缓存命中跳过一次搜索，只省下这两种缓存本来会记的东西，之后要用时照样算出相同的结果。
- 不再准确、已改的说法：4.13 的"记下的值加上第 5 项定下规则的集合"（还要加上 extended_cong 在 simpset 之外登记的三样）、"仍然靠前提的"一条、4.3 末、第 5 节末。
  那三样是关系的登记、`[sym]` 规则、`[cong entailment]` 的规则。它们只由声明写，属于第 3 节第 3 条"当时登记的规则在缓存期间不变"的前提。
## 12. 做到哪里

- 2026-11-29 06:19：第三版写成；06:23 提交（MLML `aeceea74`）。
- 2026-11-29 07:42：复审回来，裁定改完即可进入实现。
- 2026-11-29 08:23：第四版写成（复审的各条；作者 08:16 的两条决定；搜索那一侧的"新一批"），提交为 MLML `40238b62`。
- 2026-11-29 08:42：裁判要的简短核对做完（一个 Opus agent）：复审的各条都改到了；6.2 的数字、"新一批"的各处与来源相符；
  "用户规则的次数只对嵌套的取用处核对"它没能驳倒。它指出的几处已改：进门的那一次深度判断每次搜索都记，"探到多深"因此总有定义、不小于 0（4.4、4.5，8.1 第 8 条加一例）；
  solver 不得吞掉 `STOP` 的约定（4.2 末）；`in_package_simp` 是新一批的名字（4.2 第 4 项）；8.1 第 7 条的例子描述；8.3 的 auto_sledgehammer 测试；6.2"记录作废"的措辞；第 5 节的一句；第 9 节的"几处"。
  **设计的评审到此做完，可以进入实现。**
- 2026-11-29 08:47：concept B1 指出它下一批里的第三处要拿掉表的地方（`hold_premises`），写进 4.11（MLML `3bb259f8`）。
- 2026-11-29 10:08–12:01：作者定了第 3 节第 16–18 条；第五版的改动写成，12:30 前后做了简短核对（11.3）。
- 2026-11-30 08:18：照"取消 record extension"的各项决定改了 4.2 末、4.5、4.8 与对应的测试。
- 2026-11-30 08:50：次序定了（第 3 节第 20 条，第 9 节）：缓存排在取消 record extension 的重写之后实现。
- 2026-11-30 09:31：Pure 的改动进了 concept 的那棵树（`45e26d2`，4.11）。
- 2026-11-30 09:54：第六版写成（本版）：第五版的改动并进了正文；对着 `contrib/concept` 的 `c82988f` 重核了 4.2，与此前不同的地方列在 11.3。
- 2026-11-30：第六版的简短核对做完，结果在 11.3。直接改了的已改；键的第 7 项照 concept B1 的答复改成了"处理过的前提的清单"（4.3）。
- 2026-12-01：参数的名字（4.14）的修法定了。本会话读 concept A1 的工作副本把它先提的按位置起名走了一遍，发现它破坏"一次搜索之内参数互不同名"，另提了一个更小的改法；concept A1 采纳，说在它手上这一批提交之后、与缓存要的代码一起写。
  还要做的：搜索那一侧以后每提交一批，重核 4.2（第 9 节）。
- 2026-12-03：simp 的前提列表的次序改统一（第 3 节第 22 条、4.13），concept 那棵树的 `7718fa9`；规则的先后不再是例外。
- 2026-12-02 12:40：对着 `contrib/concept` 的 `834a9db` 重核了 4.2。改了 4.2 第 2、8、9、11 项，4.3 第 7 项，4.5，4.9，4.14 末；没有了结的两处写在文件头。
- 2026-12-01 08:38：照 concept B1 的一批（`contrib/concept` `40f3dd0`）改了名字与几处描述（文件头、4.11、6.1、第 7、8 节）；simproc `concept_fact` 提交之后重新考虑了次序，暂时不变（第 9 节）。
- 2026-12-01 13:59：用真的 simproc 重做了测量，结果写在第 9 节；次序不变。
- 2026-12-01 15:15：在 cslh19 上又量了一次（连同 concept extraction 的时间），发现并更正了此前"搜索占 tactic 时间"的数（第 9 节）。
- 2026-12-07 05:50：对着 `contrib/concept` 的 `9ca7614`（新的类型层与搜索）重核了 4.2，结果在 11.4；第 7 节 `uncounted` 那句改成现状（那棵树的 `5109447`）。
- 2026-12-07：concept A1 开始写缓存（第 9 节第 5 步）；它对 4.3 第 7 项与 4.12 的答复写进了那两节；`b1d64f2`、`7328b05` 核过，4.2 不变。auto_sledgehammer 的 `7e9ad4c` 改了 4.13 末与 6.2 的几句。
- 2026-12-07 下午：4.9 命中时换编号由 concept A1 实现（工作副本，`Concept_Cache_Work` 通过），做法写进 4.9。4.14 末照 concept A1 的通读改正；14:56 作者定了做法（计数器起名等五点），写进 4.14 末、4.9、8.1 第 22 条、8.2。
- 2026-12-07 晚：起名的改动提交并推送（`contrib/concept` `7f2ed29`，随 trace 的修正 `26f978c` 推送；后者的第三项见 4.5）；缓存的代码合到 `26f978c` 之上，8.1 写了九条（进度见 8.1 开头）；8.1 第 4 条后一半改由读代码说明，第 12 条的"没有 import `Concept` 时是恒等"挪到 8.3。
- 2026-12-08 早：8.1 各条都写了、通过；照 concept A1 的报告改了 8.1 开头与第 4、5、8、13、19、21 条的说法，4.3 第 7 项补了"没处理过的前提"只在哪种命题上要紧。8.2 的变异跑了（54 个抓到 50 个），结果与补的用例写进 8.1、8.2。
  缓存代码的评审做完；照裁判列的计划文字改了 4.2 第 5 项、4.3（第 6 项的槽填什么、第 5 项的说明、第 7 项的计数还没数）、4.11（handler 的三支）、8.2（"少比 `unconditional`"没抓到是测试的错；补的四个变异）。
  concept A1 改完评审的各处；它验证时找到的一处变慢（并账时两张表的次序）写进 4.4 末。
  4.3 第 7 项的数数过了，不改为记账（两点保留写在那里）；变异 58 个抓到 56 个；简短复审说可以提交；8.1 第 9 条加了"经过一次命中"一例，8.1 开头写了测试提交后的位置。
- 2026-12-08 下午（会话崩溃之后接着做）：调用方写了、测了、提交了（auto_sledgehammer `ecc0b91`、Isa-Mini `4b7e655`，6、8.3）；6.2 的 attribute 定了做法（concept B1 去做）；
  B2 的三条定案写进 4.1、4.10、4.12；L1 提交（`41d86db`），改了 4.12 与 4.2 末；作者签了 `clasimp.ML` 的改动，改了、在 concept 的树上构建测过，等批准提交（4.10、4.11）。
- 2026-12-09：`clasimp.ML` 的改动作者批准提交、推送（concept 的树 `394ade4`）；方法调用一张表（`6ddbc4f`）与改 concept 数据的 attribute 拿掉表（`150e013`）由 concept B1 提交，4.10、6.2 改成"做了"。
  **方案里定下要做的都做完了。** 还开着的只有以后的事：带状态的 simproc 与时间上限的例外（4.9）；有材料时再数 4.3 第 7 项；有真实材料时再看把消条件存进表（4.1）。
- 2026-12-08 11:40：缓存提交为 `contrib/concept` `6d8054d`（concept A1，作者批准，已推送）。对着它重核了 4.2 与 4.3–4.14 引代码的地方（11.5），过时的状态句与不准的几处已改。下一步：调用方（第 6 节、8.3）。
