# concept fact 的纯缓存，与 `with_concept_cache`（方案，第四版）

**本文件的地位**：会话 concept fact cache 写的方案。还没有代码。

- 第四版，写于 2026-11-29 08:23 UTC，08:42 照简短核对的结果改了几处（第 12 节）。时刻一律是 UTC。
- 经过：第一版（把已证事实的表开到一次 `simp` 外面共用）2026-11-28 评审未通过，之后作者改了方向；第二版（纯缓存）同日评审（Workflow `wf_7d85b4d7-86a`）认定方向成立、但有漏洞；
  第三版 2026-11-29 复审（`wf_75408938-1ee`）：设计成立，剩下的是局部的修改，裁定"改完之后可以进入实现，不必再做一次完整的评审，只需简短核对改过的段落"。
  本版就是照复审改过的，并写进了同一天别的会话里定下的、搜索那一侧的一批改动（见下一条）。各版与各次评审的明细在 `ai-artifacts/with_concept_cache_review/`（不提交）；评审的每条意见怎样了结见第 11 节。
- 所依据的代码：`contrib/concept` 的 `68bd9a9`（搜索 `concept_search.ML`、类型层 `concept_type.ML`、`concept_intro_table.ML`、`concept_fact.ML`）；
  concept 的 Isabelle patch 的树 `contrib/concept/worktrees/Isabelle2026-concept` 的 `c1ed659`（`src/…` 的路径都在这棵树里）；`contrib/Isa-Mini` 的 `eb8d4ee`；`contrib/auto_sledgehammer` 的 `d840b9a`。
  按函数名说位置，不按行号。
- **搜索那一侧还有一批没提交的改动**（concept A1 2026-11-29 08:06 转告；作者在 concept A1、B1、B2 的会话里定的；设计在 `ai-artifacts/concept_wrapper_hypotheses_report_2026-11-29.md`）。缓存排在它之后实现，所以本版按它写；与它有关的地方标着"（新一批）"：
  - 一个目标按它的形式连同在它那里在场的假设来认；一个条件交给 solver 时是一个子目标，带着它周围的参数与在场的假设。
  - 调用的参数 `closing` 是 `{solver: Simplifier.solver, bound: int option}`；solver 有身份，用 `Simplifier.eq_solver` 比。
  - 证明目标的前提就是最外层的在场假设：`prove_subgoal`、`host_premise` 把它们加进 simplifier 手里的前提（`Simplifier.add_prems`）。
  - 消条件在它那次搜索的层里跑，途中可以起嵌套的搜索。
  - 起点已经到了 `concept_fact_max_search_distance` 的嵌套搜索，不调内核，直接以"没有方案"结束。
  - 内核的钩子 `solved` 留着，供一次搜索之内的共用（`served`）。
  那一批提交之后，本会话把本文件里的函数名与它对齐，concept A1 再动手做缓存。
- 每条标 **【已定】**（作者已批，附原话与时刻）或 **【实现】**（实现层面，本会话定，交评审检验）。
- **2026-11-29 12:01 起的第五版改动，写在第 13 节，还没有并进前面各节。** 作者 10:08–11:58 定了：重放也要带缓存；在 simp 的入口点改 Isabelle 源码；一张表，把"哪一套规则"（simpset）放进键里。
  第 13 节与前面各节不一致的地方，以第 13 节为准；它经简短核对之后再并进正文。
- 分工：设计由本会话主导（作者 2026-11-28 11:02 对 concept A1：「把主导权交给它」）；`concept_search.ML` 里的实现由 concept A1 做；`concept_intro_table.ML`、`concept_fact.ML` 里的几处（第 7 节）由 concept B1 做；Pure 的钩子、Minilang、auto_sledgehammer 由本会话做。
- 现有的"一次调用之内的表"写在 `CONCEPT_FACT_CACHE_PLAN.md` 第 3 节（concept A1 维护；下称缓存计划）。本方案取代它的 3.1–3.11；它的第 4 节（碰到外面正在解的目标时）不动。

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
- **simplifier 手里的前提**：`Simplifier.prems_of ctxt` 给出的那些定理的命题，照它们的次序。化简到不同的位置、不同的子目标时各不相同。
- **这次调用的 simpset**：最外面的搜索进门时 context 里的 simpset；最外面的搜索是由 selector Simpset 的一次运行起的话，指第一次这样的运行换下来的那个（`Concept_Type.replaced_simpset`）。它就是用户的 `simp` 在那个位置的 simpset。消条件用的 simpset 由它做成。
- **这次调用怎样消条件**：最外面的搜索的参数 `closing`，即用哪个 solver、步数上限多少（新一批）。由最外面的搜索定一次，整次调用共用；嵌套的搜索不用自己的。
- **context 一层的东西**：context 的假设、intro table 里由 context 的事实得来的部分、concept B1 的查找表、用户登记的 simp 规则、各个选项。
- **花费**：一次搜索在别人也在读的计数器上数掉的量。两种：化简步数（`Simp_Steps`），用户规则的次数（`concept_fact_user_limit` 的计数器 `used`）。
- **表**：存放各次搜索记录的那张表。
- **被包装的调用**：`with_concept_cache f ctxt x` 里 `f` 的那一次运行。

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
    这取代了他 11:54 同时提的"大小两级缓存"（大的只存证得出的、套大范围；小的只存证不出的、套在 simp 入口）；理由见 13.1。
19. **"按分支包"作废，表套在 auto_sledgehammer 整体上** 【已定，2026-11-29 12:16】：「确认，"按分支包"作废，表套在整体上」。它取代上面第 4 条。
20. **缓存排在哪一步实现，交本会话定；重建那棵树的命令到时向他要** 【2026-11-30 08:49】：「1. 你自决 2. 到时候来问我要」。
    问的是：1. concept A1 打算把缓存排在"工作量上限"那一批、"规则留下的变量取什么值"、取消 record extension 的重写之后，这与第 8 条的"现在就做"不同；2. 带上 Pure 的改动重建 concept 私有树的命令。
    本会话定：照 concept A1 的次序，缓存排在重写之后（第 9 节）。
    2026-11-30 09:19，对"Pure 的改动搭 concept A1 当天的那次重建：先放进那棵树不提交，构建与它的测试都通过后由本会话提交、推送，构建不过就撤出"：「同意，搭这次重建」。已照做（13.5）。

## 4. 设计

### 4.1 单位：一整次搜索 【实现；由第 3 节第 2、5、6 条得出】

- **进门时查**：`run` 一进来，在做任何事之前查表。命中就交回记下的结果、付记下的花费，这次搜索不做了。
- **出门时记**：`run` 正常交回结果时，把这次搜索记进表。
- **搜索内部的子目标不进表，也不查表**。一次搜索之内，内核自己那张"已解出的目标"的表照旧。
- 最外面的搜索与嵌套的搜索用同一张表、同一套规矩。

为什么不能以子目标为单位：一次搜索是一个有头有尾的计算，它花了多少是定义清楚的。
内部的一个子目标是和别的子目标按优先队列交错着解的，中途还共用内核的表；它没有一个清楚的"单独解它要花多少"，照付就付不准。

### 4.2 一次搜索从它所在的位置读什么 【实现；与 concept A1 逐项核对过】

除了目标和 context 一层的东西，一次搜索还读下面这些。4.3–4.7 逐项管住它们。

1. **它自己的参数** `max_leaps`、`unconditional`。
2. **这次调用怎样消条件**：最外面的搜索的参数 `closing`（用哪个 solver、步数上限多少），和由这次调用的 simpset 做成的那个消条件用的 simpset。
   两样都由最外面的搜索定一次、放在 `Around` 里；嵌套的搜索不读自己的 `closing`。
3. **simplifier 手里的前提**，全部的 `Simplifier.prems_of`，连同它们的次序。selector Simpset 的每次运行带着它们；
   其中"假设了自己"的那些（`Simplifier.assumed_prems`）是这次搜索的顶层目标的在场假设，消条件时作为子目标的前提交给 solver，现成的 solver 按次序读它们（新一批）。
4. **这次调用的 simpset 里的前提**，也就是用户的 simplifier 在最外面的搜索那个位置已经假设下来的。它们与上一项的差别在于是谁假设的，这决定一次搜索读到的两样东西：
   用户的 simplifier 假设的前提是消条件用的那个 simpset 里的改写规则，并被 concept B1 的 mksimps handler 完整地拆进 intro table；
   本包起的一次化简假设的前提，在消条件用的 simpset 里不是规则，在 intro table 里只被登记一下。
   "本包起的一次化简"今天指 selector Simpset 的一次运行（标记 `Concept_Type.in_selector_simp`）；新一批里还包括一次消条件，标记改叫 `Concept_Type.in_package_simp`。
   （后一种前提在那次化简自己的 simpset 里可以成为改写规则，但没有搜索读那个 simpset。）
5. **起点** `start_dist`、`start_steps`：嵌套的搜索从引起它的那个目标的距离与规则数接着数；最外面的搜索从 `(0, 0)` 开始。起点在四处起作用：
   深度的判断 `steps + dist >= max_search_distance`（只对有子目标的一步）；带条件的一步的生效距离 `eff' = eff + dist + leap`，它决定排队的次序、哪个方案算第一个、结果的距离；`eff' >= max_leaps` 的判断；
   嵌套的搜索进门时的判断：起点已经到了 `max_search_distance`，就不调内核、直接以"没有方案"结束（新一批）。
6. **外面各层正在解的目标**（`levels`）。一次搜索给一个目标定了形式之后，若这个形式是外面某一层正在解的，就把它放下（`tell` 里的 `ASIDE`）。
   这一条对它里面的嵌套搜索同样成立：里面的搜索拿到的是包括外面各层在内的全部层，它也会因为更外面的某一层而放下目标；
   它若是不要条件的搜索，放下了照样可以正常交回一个结果。所以"一次搜索有没有受外层影响"必须把它里面的搜索碰到的也算上。
   其余的途径（里面抛出来的 `GIVE_UP`、结尾的 `unless_untold`）都由此而来。
7. **用户规则的计数器与上限**（`used`、`limit`）：嵌套的搜索与外面共用；最外面的搜索自己新开。只有留条件的用户规则的步才数；数到了上限，下一次就被拒（`STOP`）。
   一次被拒会结束除最外面之外的每一层搜索（嵌套的 `run` 把 `STOP` 往外传），只有最外面的搜索的内核接住它。
8. **开着的化简步数计数器**。它们只通过"数到上限就抛 `EXCEEDED`"起作用。消条件不算在任何外面的计数器上（第 3 节第 10 条），所以消条件从不抛 `EXCEEDED`。
9. **context 的名字表**：参数起的新名字避开它。只影响推导里参数的名字（4.9）。

另有两件不是"读"，但要交代：

- **类型层证等式时可能另起搜索**：selector 的 simproc 要的等式经类型层的缓存 `Concept_Type.cached` 取（selector Simpset 的每次运行里都可能；`concept_type.ML` 的 `stored_value`、`whole`）。
  今天按截断转换去匹配一条规则时也经它（concept A1 2026-11-29 实测到的是这样起的搜索），那一支要删去（4.8）。
  `cached` 是冷的话，会在一个从 theory 新造的 context 里证这条等式，证的途中可以起搜索（selector Simpset 里带条件的等式留着，`CONCEPT_NO_EXTENSION_PLAN.md` 2.8）。
  这些搜索是独立的最外面的搜索：看不到调用者的前提、层、表，用 theory 的选项，各有各的 `used`；只继承调用者开着的步数计数器。
  `cached` 热的时候不起搜索，改付存下的步数，是同一个数。所以外面那次搜索的结果与步数不受"它冷还是热"影响。例外见 4.9。
- **消条件的途中起的搜索**（新一批）：消条件在它那次搜索的层里跑，交给 solver 的 context 带着 `Around`。途中起的搜索因此是普通的嵌套搜索，经 `run`：
  它们读外面各层、共用 `used`，它们碰到的东西照样记进外面各层的账（4.4），下面的规矩原样适用。
  它们的化简步数数在那次消条件自己的上限上，不数在外面的计数器上（4.7）。
  本方案因此依赖一条对 solver 的约定：这种搜索抛出的 `STOP` 要穿过 solver 往外传，solver 不得把它吞掉（今天从 `run` 到最外面的内核之间没有任何一处接住 `STOP`）。这条约定请 concept A1 写进 solver 的接口。

### 4.3 键 【实现】

一条记录的键是五样，全部相同才算同一个问题：

1. 这次搜索的 `max_leaps` 与 `unconditional`；
2. 目标，照交给搜索的原样（按 `aconv` 比，可以带 schematic 变量；不做推广，不按化简后的形式认）；
3. 这次搜索进门时 simplifier 手里的前提，作为命题的**列表**比，要求逐项相同、次序相同；
4. 这次调用的 `closing`：solver 用 `Simplifier.eq_solver` 比，上限比数值（新一批）；
5. 这次调用的 simpset 里的前提，作为命题的列表比，要求相同。

- 第 4、5 项由最外面的搜索进门时算一次，放在 `Around` 里，嵌套的搜索从那里读。
- 第 5 项不论用哪个 solver 都比：它连同第 3 项定下"每条前提是谁假设的"，从而定下消条件用的 simpset 里的规则，和 intro table 里由前提得来的条目（4.2 第 4 项）。
- 第 3 项按列表比而不按集合比，是因为现成的 solver 按次序读子目标的前提（新一批）；次序不同只是少命中。
- **context 一层的东西不进键** 【已定，第 3 节第 3 条】。消条件用的 simpset 的其余内容（用户登记的规则；concept B2 正在设计的"手头的事实怎样进去"）都属于这一层。

为什么前提要"相同"而不是"包含"：多一条前提，就多出条目与规则，搜索走的路和花费都可能不同。
实测（`ai-artifacts/concept_cache_measure/`，2026-11-28）：45 次 tactic 运行里的 450 次搜索，"此前在更少的前提下证出过"的只有 6 次（1%）。

### 4.4 一条记录里有什么 【实现】

- **结果**：`run` 交回的值，原样。三种都记：不留条件证出、带条件、找不到方案。
  （实测里，与此前某次完全相同的搜索，那次失败的占 29%，那次证出的占 9%：失败必须记。）
- **化简步数**，一个数：这次搜索期间在它进门时开着的计数器上数了多少。量法见 4.7。
- **用户规则的次数**，两个数：
  - 净增：这次搜索期间 `used` 净增了多少。
  - 最高点：这次搜索期间每次调 `user_rule` 时它要的那个值（`used + 1`）里最大的一个，减去进门时的 `used`。**被拒的那一次也算**（与 `Simp_Steps` 把被拒的一步也数上是同一个道理）。
  - 两个数不同的原因：selector Simpset 的一个单元没有交回结果时，`used` 放回那个单元之前的值（`Concept_Type.restoring`）。
- **探到多深**：这次搜索里每一次深度判断处的 `steps + dist` 的最大值，减去这次搜索起点的 `start_steps + start_dist`。深度判断有两处：
  有子目标的一步走到 `steps + dist >= max_search_distance`，不论判断让不让它走；进门时的那一次，这时 `steps + dist` 取这次搜索自己的起点。
  进门的那一次每次搜索都记（嵌套的搜索在那里真的有一个判断，新一批；最外面的搜索从 0 起，记了也无妨）。所以"探到多深"从不小于 0，一条一步深度判断都没走到的记录也有定义。
- **有没有碰过带条件的一步**：指有一步走到了 `eff' >= max_leaps` 的判断，不论判断让不让它走。因为搜索不要条件而被直接跳过的步不算。碰过的话再记起点的 `start_dist`。
- **碰过的形式**：这次搜索里每个给了形式的目标的形式的命题，在看它是不是外面正在解的之前就记下，作为一个集合。

后三样，以及 `used` 的最高点，是**这次搜索连同它里面所有嵌套搜索**合起来的。做法是**边走边往外写**：

- 每次搜索有一本账（探到的最深处、有没有碰过带条件的一步、碰过的形式、`used` 到过的最高点），都用绝对的数记。
- **记一笔是一个函数**：它拿一本账，把它并进这次搜索自己的账，和它外面每一层搜索的账。外面各层的账经 `Around` 传下来。
  - 搜索途中发生一件事（给一个目标定了形式；到了一次深度判断或 `max_leaps` 的判断；调了一次 `user_rule`，在它检查上限之前），就是用只有这一项的一本账调这个函数。
  - 命中一条记录，就是把那条记录的账平移到取用处之后调这个函数：深度加上取用处的 `start_steps + start_dist`，最高点加上取用处进门时的 `used`。
  - 所以一次命中不可能只并一部分。
- 里面的搜索不论怎样结束（正常交回、`GIVE_UP` 被外面接住、包着它的单元到了步数上限），它碰到的东西都已经在外面各层的账上。
- `Concept_Type.restoring` 不放回账。

### 4.5 什么时候能记、什么时候能取：同一个判断 【实现】

**一条记录能记在哪里、能取在哪里，问的是同一句话：这个位置对这次搜索有没有影响。** 具体是两条：

- **不相干**：这次搜索碰过的形式里，没有一个是这个位置外面各层正在解的。
- **放得下**：这个位置的 `start_steps + start_dist` 加上"探到多深"，小于 `max_search_distance`。

记的时候用搜索自己所在的位置去问，取的时候用取用处的位置去问。

- "不相干"不成立，说明这次搜索（或它里面的某次搜索）因为外层放下过目标，它的结果取决于外面当时正在解什么。
- "放得下"不成立，说明有一步被深度上限拦下了，或这次搜索自己、或它里面的某次搜索因为起点太深而直接结束了；它的结果取决于起点有多深。
  查表在进门的深度判断之前，所以起点已经到了上限的取用处靠这一条取不到任何记录（"探到多深"不小于 0），真的搜索照样在进门处结束，并把这一次记进外面各层的账。

此外，下面这些搜索不记：

- 以异常结束的：`GIVE_UP`、`STOP`、`EXCEEDED`、中断、错误。
- `concept_fact_trace` 开着时：不查也不记。这样带 trace 的一次调用印出的东西是完整的，不用为"从缓存取的"另写文案。
- 槽被清掉的地方（4.11）：那里没有共用的表。
- 推导里有经截断转换匹配的解法的（只在 `match_rule` 的那一支还在代码里的期间，4.8）。

**被用户规则的上限停下的搜索不用另设规矩**：被拒的那一次算进了最高点（4.4）。被拒的一次会结束除最外面之外的每一层搜索，而最外面的搜索的 `used` 从 0 起，
所以活下来、交回了值的那一次必是最外面的搜索，它的记录的最高点是 `limit + 1`。
嵌套的取用处都付不起它（4.6 第 3 条），取不到：在那里真的搜索会把 `STOP` 往外传，而不是交回一个值。
最外面的取用处可以取它：同样的键、同样从 0 起，重新搜索会在同一处被停下、交回同一个值。被上限停下的搜索正是最贵的一种，值得记。
（不能按 `run` 交回的 `cut_short` 来判断"被停过"：那个值是过滤过的，距离为 0 或只要一个方案时被停下的搜索交回的是 `cut_short = false`。）

### 4.6 取的时候还要核对什么、付什么 【实现】

进门时，键相同的记录里，取第一条同时满足下面各条的：

1. 不相干、放得下（4.5）。
2. **距离对得上**：那条碰过带条件的一步的话，取用处的 `start_dist` 要与它记的相同。没碰过的不看。
3. **付得起用户规则的次数**（取用处是嵌套的搜索时）：`used` 现在的值加上那条的最高点，不超过 `limit`。这一条的意思正是"在这里重新搜索，不会有一次被拒"。
   取用处是最外面的搜索时不用核对：它的 `used` 从 0 起。键相同的记录若是最外面的搜索记的，两处在这一点上完全相同；若是嵌套的搜索记的，它没有被拒过，从 0 起更不会被拒。
   （复审的裁判建议对每个取用处都核对。那样也是纯的，但被上限停下的搜索就永远取不到了；本会话照上面的理由只对嵌套的取用处核对。）
4. **付得起化简步数**：`Simp_Steps.room` 问取用处的 context，答的是 `NONE`，或不小于那条的步数。

都满足：`used` 加上那条的净增数；`Simp_Steps.charge` 付那条的步数；把那条的账平移之后记一笔（4.4）；交回结果。

**有一条不满足就不取，照没有这条记录那样真的搜索一遍。**

- 这样，碰到上限的情形总是由真的计算去碰，停在哪里都与没有缓存时相同，不用去模仿。
- 能取的情形里，重新搜索一遍会走完全相同的路、数完全相同的数、不碰任何上限，所以交回记下的结果、付记下的数，与重新搜索没有差别。

### 4.7 化简步数怎样量 【实现；函数已在 `src/Pure/simp_steps.ML`，concept A1 2026-11-29 加的】

- 搜索进门时在自己的 context 上开一个 meter：`Simp_Steps.meter ctxt0` 交回一个带着新计数器的 context 和一个读数的函数。meter 没有上限，从不拒绝。
- 这次搜索此后都在那个 context 上做。它起的 selector Simpset 的运行、里面的嵌套搜索、匹配时类型层另起的搜索，每一步都数在这个 meter 上，不论那次运行怎样结束。
- 消条件不数在上面（消条件之前用 `Simp_Steps.uncounted` 去掉了所有计数器，再开它自己的上限）。这正对：消条件的步数别人读不到，命中时不用付。
  消条件途中起的嵌套搜索（4.2 末）在那次消条件的 context 里开它自己的 meter；它命中一条记录时，`room` 问的、`charge` 付的都是那次消条件自己的上限。
- 出门时读数，就是记录里的步数。量的不是"最里面那个计数器涨了多少"：没有计数器开着的地方（用户的 `simp` 直接起的最外面的搜索）那样量出来是 0。
- 命中时：`Simp_Steps.room` 问付不付得起（它答的是 `charge` 不抛 `EXCEEDED` 能收下的最大步数，忽略 meter），付得起才 `Simp_Steps.charge`。外面各层搜索的 meter 就在取用处开着的计数器里，付的时候自然数上。
- 约束（`generic_mksimps` 的评审加的）：带着 meter 的 context 上不得 fork 出去做化简，计数器是不带同步的引用。一次搜索内部没有并行，meter 是每次搜索在自己的任务里开的。

### 4.8 推导里惰性的值 【`run` 不求它们：由作者 2026-11-30 03:35:39 的决定得出；那一支还在的期间"不记"是实现】

- `run` 交回的推导里，每个解法的 `rule` 是惰性的值，建定理时（`tidy`、`prove`，经 `Intro.derivation_terms`）才求。别的都是现成的值。
- 缓存只关心一件事：求一个 `rule` 会不会花化简步数、会不会起搜索。会的话，同一个推导被第二个人拿去建定理时这些值已经求过，"命中之后建定理"就比"重新搜索再建定理"花得少，账不平。
- 作者 2026-11-30 03:35:39 UTC 定（在会话 concept 0 里，`CONCEPT_NO_EXTENSION_PLAN.md` 第 1 节第 9 条）：`concept_fact` 的搜索里不按等式接，`match_rule` 里经 `Concept_Type.truncate_eq` 的那一支整个删去。
  同日 08:54:02 又定（同一文件第 1 节第 11 条）：搜索把 major parent 当作普通的视图。于是匹配只剩"照写出来的样子"一种，只做代入与 resolution（那份文件的 2.3、2.11）；
  沿 major 链往上的每一层是搜索的又一个目标，像别的目标一样给形式、数步数、记进这次搜索的账（4.4），缓存不用为它另设什么。
- 所以那一支删去之后，求一个 `rule` 只做内核推理（代入、resolution），不动任何化简步数的计数器，也到不了 `run`。谁先求、求几次都不影响花费。
  **`run` 不在交回之前求这些值；原先计划的函数 `force_rules` 不做。**
- 那一支还在代码里的期间（`68bd9a9` 的 `concept_intro_table.ML:826-883`；求经它匹配的规则会花化简步数）：**推导里有经它匹配的解法的搜索不记**（`Solution` 的 `converted` 为真）。
  不记，就每次照实搜索，与没有缓存相同。这一条判断随那一支一起删去；缓存若在那一支删去之后才实现，就不写它。
  照第 9 节的次序，缓存在那一支删去之后才实现，所以这一条、8.1 第 11 条与 8.2 里它的变异都不写；只有次序变了才要。

### 4.9 "结果一样"的确切含义 【实现】

在前提（第 3 节第 3 条）成立时：

- 交回的值相同：同样的方案、同样的条件、同样的定理。
- 花费相同：`used` 与各个化简步数计数器上数掉的量相同。

例外：

- **参数的名字**。推导里参数起名时避开 context 的名字表，而取用处的名字表可以与记下时不同。定理相同；给用户的条件相同（它们的绑定变量换回了规则里的名字）；只有印出来的推导（`name_of`、trace）里参数名可能不同。
- **时间**。有缓存更快，原先超时的可能不再超时。连带的一处：auto_sledgehammer 把"搜索花了多久"存下来当以后重放的时限，而重放不带这张表，见 6.2。
- **类型层缓存的一处已知例外**（concept A1 2026-11-29，写在 `Concept_Type.cached` 的注释里）：两条等式的证明互相需要对方时，先被问到的那条存下的步数偏大，
  而且谁先被问、缓存有没有被垃圾回收清掉，会影响步数，甚至影响哪一条证得出。这时一次搜索的步数本身就随运行而变，本缓存记下的数可能不是别的运行会数到的。是定理的结果不受影响。
  这是类型层原有的，不是本缓存引入的；concept A1 认为库里不会出现这种互相依赖。

### 4.10 表、槽、范围 【实现；形状出自第 3 节第 1 条】

放在 `concept_search.ML` 里：

```ML
structure Cache = Proof_Data
(
  type T = record list Termtab.table Synchronized.var option;
  fun init _ = NONE;
);
```

- 键里的目标作 `Termtab` 的键，其余四样在记录里比。
- `Synchronized.var`：纯缓存不改变结果，所以所有任务共用一张表。两个任务同时没命中、各搜索一遍、各记一条，没有冲突。
- `run` 进门：槽里有表就用；没有就新建一张，只活在这一次调用里（与今天"一次调用之内"的范围相同）。
- 交给 selector Simpset 的 context（`inside`）带着表，嵌套的搜索由此拿到同一张。
- 这次搜索自己的 context 带不带表都一样：没有搜索从那里起（匹配时另起的搜索在从 theory 新造的 context 里，4.2）。实现时不特意去掉。

### 4.11 `with_concept_cache`、`without_concept_cache` 【已定放在 Pure，第 3 节第 7 条；写法是实现】

为什么要放进 patch：`Minilang.thy` 只 import `HOL.List` 与 `Auto_Sledgehammer`，`Auto_Sledgehammer.thy` 只 import `HOL.Sledgehammer` 与 `Performant_Isabelle_HOL.SSymb`，都不 import theory `Concept`。
试编译是在装载它们的那一刻做的，那一刻看得见的只有 Isabelle 自己的 heap 里的东西。

`src/Pure/concept.ML` 新增（签名里加钩子与两个函数；先例是同一个文件里的 `Instantiation_Rewrite`，钩子用 `src/Pure/hooks.ML` 的函子）：

```ML
(* the cache of the searches for concept facts *)

(*what session Concept does to the slot of its table in a context: with true a new empty
  table, with false none; and what puts the slot of a context back as it was.  Identity
  without hooks: session Concept keeps the table*)
structure Cache_Slot =
  Hooks(type arg = bool type state = Proof.context * (Proof.context -> Proof.context));

fun slot fresh f ctxt x =
  let
    val (ctxt', put_back) = Cache_Slot.invoke (Context.Proof ctxt) fresh (ctxt, I);
    val (y, ctxt'') = f ctxt' x;
  in (y, put_back ctxt'') end;

(*While f runs, the assumptions of the context and what it has registered (rules, facts,
  simpsets, options) are to stay as they are: a search is remembered for the same goal under
  the same premises of the simplifier.  Who changes them wraps again, or takes the table away*)
fun with_concept_cache f = slot true f;

(*f without a table: every outermost search in it has one of its own*)
fun without_concept_cache f = slot false f;
```

两个函数是同一个类型（作者给的那一个），都把交回的 context 的槽放回进来之前的样子。

`concept_search.ML` 里挂钩子：

```ML
val _ =
  Theory.setup (Context.theory_map (Concept.Cache_Slot.add 0 (fn fresh => fn (ctxt, put_back) =>
    (Cache.put (if fresh then SOME (Synchronized.var "concept_cache" Termtab.empty) else NONE) ctxt,
     Cache.put (Cache.get ctxt) o put_back))));
```

- `with_concept_cache` 的类型就是作者给的那一个。
- **每次调用都新开一张空表**；退出时把槽放回进来之前的样子。进来之前没有表，这就是删除；外面已经有表（嵌套），外面那张原样回来。
- 纯函数式，没有"关闭"的动作；`f` 以异常结束时没有东西要收拾。
- theory 没有 import `Concept` 时没有钩子，两个函数都是恒等。

**谁换了规则或假设，谁新开一张表，或者把表拿掉。** 这是第 3 节第 3 条的前提落到调用方身上的规矩。
在一次 tactic 调用之内、表开着的时候，本包自己会在两处一边改 intro table 一边起搜索，这两处要把表拿掉：

- `concept_intro_table.ML` 的 `with_premise`（mksimps handler `simp_handler` 的两支都经过它）：它先把前提加进 simplifier，再把这条前提拆进 intro table；拆的途中会起搜索，那时 intro table 是半成品。
- `concept_fact.ML` 的 `prove_subgoal`，从它的 `Intro.destruct_assms` 起到搜索结束：它把子目标的前提直接假设下来，不加掩码地拆进 intro table；这期间起的搜索可以用到带着这些前提的条目，
  而它留在 intro table 里的东西，与 `simp_handler` 对同样的前提会留下的不一样。新一批把这些前提也加进了 simplifier 手里的前提，这一点不变（concept A1 2026-11-29 确认要保留）。

concept B1 还没提交的下一批里有第三处（它 2026-11-29 指出的）：`concept_intro_table.ML` 的 `hold_premises`，由 `Form.of_thm` 在给一条带前提的事实定形式的那次转换里调。
它把这条事实自己的前提当作成立：前提里的 concept 事实登记成条目，前提加进 simplifier 手里的前提，再进查找表；那次转换里起的搜索用的就是这样一个 context，转换完就丢。在那次转换外面同样把表拿掉。

这几处把那一段包进 `Concept.without_concept_cache`（所以这个函数要放在 Pure：`concept_intro_table.ML` 比 `concept_search.ML` 先装载，看不见槽）。
`with_premise` 的函数体没有 context 以外的参数，包的时候给它一个 `unit` 参数；它交回的是写好了条目的 context，槽被放回成调用者的那张表。`prove_subgoal` 里的 context 不往外交，只取结果。
那里起的每次最外面的搜索各开各的表，与今天一样；它们不进共用的表。拿掉表放在这两个函数自己里面，不放在它们的各个调用处。

本包别的改 context 的地方不用管，理由有两种：

- 经"记事实、登记规则"到达的（按命题建了索引的事实上的钩子、attribute `concept_intro`、`concept_extract`）：只在证明文本记事实或登记规则时发生，而表开着的时候前提已经不许这样做。
- 在从 theory 新造的 context 里做的（一个 concept 的激活清单、声明时的条目、`host_premise`、`Concept_Type.cached`）：那里槽本来就是 `NONE`，没有表。

给以后新加的地方的规矩（concept B1 的 simproc、消条件的新做法都适用）：一次 tactic 调用之内，交给搜索的 context 里的 intro table 若与"键加上 context 一层的东西"所定下的不一样，就把表拿掉，而且拿掉的动作放在改 context 的那个函数里面。

### 4.12 `concept_search.ML` 里去掉什么，以及后果 【已定去掉，第 3 节第 5 条】

- 去掉：`Around` 里的 `proved`、类型 `proved`；`tell` 里查表；`Told` 的字段 `outside` 与它的注释；目标的键里"是不是从表里取的"那一位；规则 `Outside`；`Concept_Type.restoring` 里放回表的那一半（`used` 的放回留着）。
- 随 `Outside` 一起去掉的：`Intro.Solution` 的 `entry: entry option` 改回 `entry: entry`（签名与 datatype 两处；`derivation` 上面的注释里说"没有 entry 的解法"的那一句也去掉）。
  给 `NONE` 的只有 `Outside` 那一种解法；新一批的 `served` 给目标的是已解出的那个键的编号，内核直接用那一条的解法，不造没有 `entry` 的规则（concept A1 2026-11-29 确认）。
  `concept_intro_table.ML` 比 `concept_search.ML` 先装载，所以这处改动与去掉 `Outside`、`solution_of` 里 `SOME entry` 改成 `entry` 在同一次构建里做。
- 留着：缓存计划第 4 节的全部（`ASIDE`、`WAIT`、`GIVE_UP`、记号、`unless_untold`）；`used`、`limit`、`levels`、这次调用怎样消条件；内核自己的表；
  内核给问题的钩子 `solved`（新一批用它做一次搜索之内的共用 `served`；本文件前几版说要去掉它，那是因为当时它只为旧表服务）。
- 缓存计划 3.11（把表里的事实推广回 schematic 变量）与讨论 `wf_9f76c845-0d8`（改用 `Item_Net` 加单向匹配来查）不做：实例的搜索与原来那次不是同一个计算，取它不是纯缓存。

**后果：不只是少了共用，极少数结果会与今天不同** 【作者 2026-11-29 06:17 知道后确认】：

- 今天从那张表里取一条事实是不受限制的：`tell` 先查表、后看这个形式是不是外面正在解的；取来的一步没有前提、距离为 0、不算用户规则。所以它不被放下，不受深度上限管，不花化简步数。
- 改了之后，别的搜索证出的事实，一次搜索把它当作自己内部的子目标碰到时，要自己用规则推出来。这就可能被深度上限拦住、花掉步数、或者因为外面正在解而放下。
- 于是极少数 `concept_fact` 的结果会变：证出变成证不出，或带的条件不同。要碰到，得有规则绕圈或接近某个上限。
- 实测的 450 次搜索里没有嵌套的搜索，也没有一次从表里取，所以没有一例受影响；但那批目标很简单，这个数不说明真实使用时的比例。
- 另一项明知放弃的：在更少的前提下证出的不再供更多前提处取（实测 1%）。

## 5. 稳定性

**性质**：在 4.9 的含义下，有没有缓存，每次搜索的结果与花费都相同。

**论证**：

- 一条记录只在"这个位置对这次搜索没有影响"的地方记，也只在这样的地方取（4.5）。在这样的两个位置之间，一次搜索读的东西（4.2）要么相同，要么只差一个不改变任何判断的平移：
  键管住第 1–4 项；"放得下"与"距离对得上"管住第 5 项；"不相干"管住第 6 项；付得起才取、取了照付，管住第 7、8 项
  （第 7 项在最外面的取用处不靠核对，靠"两边都从 0 起"，4.6 第 3 条）。
- 账是边走边往外写的（4.4），所以"这次搜索碰过什么"包括它里面每一次搜索碰过的，不论那些搜索怎样结束。
- 记录里的搜索若又取了别的记录，那些取用同样是照付、照并账的；按搜索的嵌套层数归纳。
- 不能取时走的就是没有缓存的那条路。

**并行**：一次搜索得到什么与表里此刻有没有某一条无关，所以与别的任务的快慢无关。线程数是 1 还是更多没有差别。

**前提被违反时**（context 一层的东西在一张表活着的期间变了）：可能取到在另一套规则下得到的答案，后果由调用方承担（第 3 节第 3 条）。
本方案选的调用点都守着前提（第 6 节）；本包自己改 context 的两处把表拿掉（4.11）。

## 6. 调用方

### 6.0 兼容没有这个 patch 的 Isabelle 【实现；办法出自第 3 节第 9 条】

Minilang import auto_sledgehammer，所以适配只做一份，放在 auto_sledgehammer 里，Minilang 直接用。

- 新文件 `contrib/auto_sledgehammer/library/concept_hooks.ML`：

  ```ML
  (*Concept.with_concept_cache where this Isabelle has it: Auto_Sledgehammer.thy declares this
    structure again by a trial compile.  Else f as it is*)
  structure Auto_Sledgehammer_Concept_Hooks =
  struct
    fun with_concept_cache f = f;
  end;
  ```

- `Auto_Sledgehammer.thy` 在装载 `sledgehammer_solver.ML` 之前装载它，然后试编译：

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
  试编译失败时原来的结构原样留着，没有任何输出。批量构建里实现时再确认一次。
- 没有 patch，或 `Concept` 结构里没有这个函数（light_locale 的 patch 也有一个 `src/Pure/concept.ML`）：试编译失败，行为与今天完全相同。
- AoA 现在跑的树 `contrib/Isabelle2026` 上没有 concept 的 patch；concept 进入那棵树之前，这层包装在 AoA 里不起作用。

### 6.1 Minilang 【已定，第 3 节第 1、11 条】

都在 `library/proof.ML`。每一处是一次 tactic 调用、用一个 context，守着前提。

1. `SIMP'` 的两次尝试，各包一次：先 `Clasimp.auto_tac ctxt`；超时后退到 `Clasimp.clarsimp_tac (Smart_Split.add_smart_split ctxt) 1`。
   - 第二次换了规则（加了 split），所以它新开一张表（4.11 的规矩）。
   - 包的是"造 tactic 加上取它的第一个结果"：tactic 是用闭包里的 `ctxt` 造的，表要在造 tactic 之前放进 `ctxt`。
   - `raw_apply` 交回的状态里的 context 来自 `CONTEXT_TACTIC`，它原样传回不带表的那个，所以表不会留在证明状态里。
2. `SIMPLIFY_GOAL_AND_PREMISES'` 里的 `do_clarsimp`。
3. `high_auto_mode` 下对新目标的 `Simplifier.full_rewrite`。
4. `COMPUTE` 用的 `simp_conv`。

不包的：经 `raw_apply` 应用的任意 Isar 方法、function 的 pattern completeness 与 termination、`Agent/preprocess.ML` 的预处理。
它们一次调用里可以换规则（方法文本的各步各带各的 `simp add:`），守不住前提。它们里面的每次调用仍各有自己的表，与今天一样。

### 6.2 auto_sledgehammer 【已定：按分支包，第 3 节第 4 条；三个入口都包，第 3 节第 14 条】

在 `library/sledgehammer_solver.ML`。`fast_force` 只有一处：`run_mepo_and_render` 里的 `fastforce_branch`（`Method.insert_tac ctxt insert_thms i THEN Clasimp.fast_force_tac ctxt' i`）。它用一个 context `ctxt'`。

**包装就放在 `run_mepo_and_render` 里面**，包住 `fastforce_branch` 连同取它第一个结果的那一下。于是它的三个入口都带着表：
`sledgehammer` 里 `fastforce` 分支的 `try_stage`；`fast_mepo_tac`；Minilang agent 的 FactInTime（`Isa-Mini/Agent/agent.ML`）。

**重放不带这张表，时限的余量**：

- `fast_mepo_tac` 与 FactInTime 把 `run_mepo_and_render` 交回的时间存下来，当作以后重放这段证明的时限。
- 重放是把存下的方法文本交给 Isabelle 求值（`replay_mepo_proof` 经 `eval_prf_str`），那条通道不包（见下），所以重放比带着表的首次搜索慢一些。
- 时限的算法（`library/cache_file.ML` 的 `replay_limits_with`）：CPU 时限 = 1.5 × 记录的 CPU 时间 + 余量，余量在证明存储自己重放时是 1 秒、在 agent 里重放（含 FactInTime）时是 3 秒；墙钟时限 = 2 × 记录的墙钟时间 + 3 秒。
  超过任何一个：这次重放作废，改为重新搜索，结果不变。证明存储随后用新搜索到的结果换掉那条记录；agent 在重放模式下只是退回去搜索，不换记录。
- 所以要因为缓存而超时，缓存省掉的 CPU 时间得超过"半个搜索时间加 1 秒（或 3 秒）"。实测的简单例子里缓存省掉约 16% 的 tactic 时间，重放约是首次的 1.2 倍，在时限之内；真实的比例没有数据。
- `run_mepo_and_render` 的说明文字里"交回的时间是 fastforce 自己的时间、供重放作时限"要加一句：它是带着表量的。

不包的：

- 整个 `Phi_Sledgehammer_Solver.auto`：各个分支用不同的规则，整体包违反前提。
- 别的分支与全部重放（`eval_prf_str0`、`eval_prf_str_stat`、`replay_mepo_proof`）：它们求值的是方法文本。一段文本的各步可以各带各的规则；
  `replay_mepo_proof` 重放的是证明存储里按目标找到的任何文本，不一定是 `fast_force` 存的那一种。包上会违反前提。
- 重放不包，结果也一致：缓存不改变结果。

**没有做、等作者定的**：让重放也有缓存。作者 2026-11-29 08:18 问：「在重放时也是有缓存的，那么重放跟首次运行的理论耗时应该是接近的对吗？」
本会话 08:20 答：照本方案重放没有这张表；要有的话有两种办法，都超出他原先说的范围，本会话建议现在不做、等真的例子量过再说。他还没有答：
存下的文本里用一个自己开表的专门的方法名代替 `fastforce`（文本里多一个新名字，要作者定）；或在 concept 的 patch 里让 Isabelle 标准的 `simp`、`auto`、`fastforce` 等方法自己开一张表（patch 多改两个文件，普通的 Isar 证明也因此有缓存）。

## 7. 改动清单

| 文件 | 改什么 | 谁做 |
| --- | --- | --- |
| `src/Pure/concept.ML`、`simplifier.ML`、`raw_simplifier.ML`（concept 的 patch 的树） | 钩子 `Cache_Slot`、`with_concept_cache`、`without_concept_cache`（4.11）；simp 的入口、`put_solvers`（13.5） | 做了：本会话，那棵树的 `45e26d2`，随 concept A1 2026-11-30 的重建构建 |
| `contrib/concept/concept_search.ML` | 4.3–4.8、4.10、4.12，挂钩子 | concept A1 |
| `contrib/concept/concept_intro_table.ML` | `with_premise` 里拿掉表，它下一批的 `hold_premises` 那次转换外面也拿掉（4.11）；`Solution` 的 `entry` 去掉 option，签名与 datatype 两处，注释跟着改（4.12；与 concept A1 去掉 `Outside` 同一次构建） | concept B1 |
| `contrib/concept/concept_fact.ML` | `prove_subgoal` 里拿掉表（4.11） | concept B1 |
| concept A1 的测试与变异 | 第 8 节 | concept A1（本会话给清单） |
| `contrib/auto_sledgehammer/library/concept_hooks.ML`（新）、`Auto_Sledgehammer.thy`、`library/sledgehammer_solver.ML` | 6.0、6.2 | 本会话 |
| `contrib/Isa-Mini/library/proof.ML` | 6.1 | 本会话 |

`src/Pure/simp_steps.ML` 的 `room`、`meter`、`uncounted`，`Simplifier.eq_solver`、`Simplifier.assumed_prems`，都已经在那棵树里了（`c1ed659`）。

## 8. 测试与变异

### 8.1 搜索这一侧（concept A1 的测试 theory；一个计数器只给一个测试 theory 用，两个 theory 的证明是同时跑的）

测试里起带条件的嵌套搜索用现有的替身过程（`Search_Nested_Test.thy` 的 `probing` 等，它们从 selector Simpset 里调带条件的搜索）。

1. **总的对拍**：现有的全部搜索用例，带缓存与不带缓存各跑一遍，逐个比较结果、`used` 与各计数器的读数，必须相同。不带缓存的那一遍用一个只在测试里有的开关关掉查与记。
2. 同一个目标、同样的前提问两次：第二次命中（用缓存计划 3.8 的记号数：命中时一个目标也不重新给形式）。三种结果各一例：证出、带条件、找不到方案。
3. 前提多一条或少一条：不命中。同样的几条前提、次序不同：不命中。
4. 怎样消条件：一次被包装的调用里，两次最外面的搜索用不同的 solver（一次不消条件，一次用现成的 solver），走到同一个里面的目标，第二次必须自己证。嵌套的搜索自己的 `closing` 不同而最外面那次的相同：命中。
5. 这次调用的 simpset 里的前提：两次最外面的搜索，自己的前提相同，但一次的某条前提是用户的 simplifier 假设的、另一次是 selector Simpset 的运行假设的：不命中。（用一个替身 simproc 加一条 selector 的同余规则来造，不只靠 `add_prems`。）
6. 步数：
   - 记录由一次没有任何计数器开着的最外面的搜索产生（像用户的 `simp` 里一个替身 simproc 起的那样：不要条件，`max_leaps` 为 1，用现成的 solver），在一个有界的单元里被一次嵌套的搜索取；单元的读数与真的搜索一遍相同。
   - 剩下的步数不够付时不取、真的搜索，单元照没有缓存时那样停下。
   - 消条件的步数不在记录的步数里；消条件途中起的搜索命中时，付在那次消条件自己的上限上。
7. 用户规则：
   - 嵌套的搜索命中时 `used` 的读数与真的搜索相同；付不起时不取，整次调用照没有缓存时那样被上限停下；一个没有交回结果的单元里的命中，`used` 随单元一起放回。
   - 最高点与净增数不同，三层（最外面 O > 中间 M > 里面 S）：S 取一条最高点大于净增的记录；M 照记；之后在 `used = limit − (M 的最高点) + 1` 处问 M 的那条记录，不得取。
     （造这个例子时要让 S 平移后的最高点高过 M 自己各次调用到过的值，否则漏并最高点的错误实现看不出来。）
   - 被上限停下的最外面的搜索：一次被包装的调用里，一次最外面的搜索被上限停下、而交回的值上看不出来。
     现成的一例是 `Search_Nested_Test.thy` 里"只要一个方案、在化简它的条件途中被停下"的那个用例，它交回 `found` 而没有 `cut short`；另造一例第一个方案的距离为 0 的。
     之后一次键相同、从 `used = 0` 起的嵌套搜索不得取那条记录，整次调用照没有缓存时那样停下；
     而再起一次键相同的最外面的搜索，命中（按记号数），交回同一个值。
8. 深度：
   - 在更深的起点处，放得下就取，放不下不取。
   - 被深度上限拦过一步的搜索不记；**拦下的那一步在它里面的嵌套搜索里时，外面这次也不记**。
   - 嵌套的搜索因为起点已到上限而直接结束（新一批）：它不记，包着它的那次也不记。
     （造这个例子时，起了这次嵌套搜索的那个目标自己不能先被它那一步的深度判断拦下。）
   - 第 6 条的那条记录（一步深度判断都没走到的），由一次起点已到上限的嵌套搜索来问：不得取，那次搜索照没有缓存时那样以"没有方案"结束。
   - 三层（O > M > S）：S 取一条记录，M 照记；之后在一个"只有 S 平移后的深度放不下"的起点处问 M 的那条记录，不得取。
9. 距离：碰过带条件的一步的记录，只在 `start_dist` 相同处取。像证条件的过程今天那样起的不要条件的搜索，目标有一条带条件的规则：它不算碰过，在另一个 `start_dist` 处照取。
10. 外面正在解的目标（下面"不记"的各例都用记号数来验：之后在形式 F 不是外面正在解的地方、用同样的键再问一次，必须重新给目标定形式）：
    - 记录碰过的形式是取用处外面正在解的：不取。
    - **里面的搜索因为最外面那层而放下一个目标、自己照样正常交回：包着它的那次搜索不记。**
    - **里面的搜索以放弃结束**：O > M > I，I 是从 M 的 `tell` 里起的；I 放下一个形式 F 是 O 正在解的目标，带着 O 的记号以 `GIVE_UP` 结束；M 把自己的那个目标放下，经另一条规则找到不留条件的解法、正常交回。M 不记。
    - **里面的搜索所在的单元到了步数上限**：同上，但 I 放下 F 之后，包着 I 的那个 selector 单元到了 150 步、交回"没有结果"；M 照常往下走、正常交回。M 不记。
    - 里面的搜索只因为紧挨着它的那一层而放下目标：那一层照记，记录能命中。
    - 三层的一例（最外面 > 中间 > 里面，里面命中一条记录）：那条记录的账并进了中间与最外面两层。
    - 缓存计划第 4 节的用例（`ASIDE`、`WAIT`、`GIVE_UP`、记号）结果不变。
11. 经截断转换匹配的解法（只在 `match_rule` 的那一支还在代码里的期间，4.8）：推导里有这样一个解法的搜索不记；同样的键再问一次，重新搜索（按记号数）；带缓存与不带缓存"搜索加建定理"的读数相同。
12. `with_concept_cache`：里面两次最外面的搜索共用；交回的 context 里没有表；嵌套时里面是一张新表、退出后外面那张原样回来；没有 import `Concept` 时是恒等。`without_concept_cache`：之后的每次最外面的搜索各用各的表。
13. 本包改 context 的几处：一次被包装的调用里，方法 `concept_fact` 靠子目标的前提 `A` 证出一条，之后在没有 `A` 的地方问同一个目标，不命中；`prove_subgoal` 的 `destruct_assms` 途中起的搜索不进外面的表；`with_premise` 一次拆前提的途中对同一个目标起的两次搜索各算各的；
    `hold_premises` 的那次转换里起的搜索不进外面的表（concept B1 的下一批提交之后加）。
14. 并行：几个任务同时问同一批目标，结果与读数每次相同（反复跑）。
15. `concept_fact_trace` 开着：不查不记，印出的东西与今天相同。
16. 缓存计划里钉着"一次调用之内的表"的用例（`calls`、`ticks` 的数，从表里取的子树）照新的行为重算。**其中结局变了的（证出与否、带的条件），重新钉住之前先报告作者。**

### 8.2 变异（每个单独装上，测试必须失败）

- 键：少比一样（`max_leaps`、`unconditional`；这次搜索的前提；这次调用的 `closing`；这次调用的 simpset 里的前提），各一个；键里放的是这次搜索自己的 `closing`；第 5 项放的是最外面的搜索的前提而不是这次调用的 simpset 里的前提；前提按包含比；前提按集合比（不看次序）。
- 记：不记失败的结果；记了以异常结束的搜索；只看这次搜索自己放下的目标（不看它里面的搜索放下的）；只看这次搜索自己被深度拦下的一步；嵌套的搜索进门时的深度判断不记进账；
  账只在里面的搜索正常交回时才并；`Concept_Type.restoring` 像放回 `used` 那样把账（形式、深度、带条件的标记、最高点）也放回；被拒的那一次 `user_rule` 不算进最高点。
- 取：不核对放得下；不核对距离；不核对不相干；不付步数；不付用户规则的次数；按净增数判断付不付得起（应当按最高点）；最外面的取用处也核对用户规则的次数（少命中，由第 7 条末的记号数抓）；付不起时照样取；
  命中时不并账；命中时并账漏了最高点；命中时写记录的深度而不按取用处的起点平移。
- 步数量成"最里面那个开着的计数器涨了多少，没有计数器时是 0"。
- "碰过带条件的一步"在看搜索要不要条件之前就记上了（少命中，由第 9 条的记号数抓）。
- 经截断转换匹配的解法（那一支还在的期间）：推导里有这样的解法的搜索照样记。
- 槽：`with_concept_cache` 退出时不放回；嵌套时沿用外面的表；`prove_subgoal` 只在它的搜索外面拿掉表（没有从 `destruct_assms` 起）；`with_premise` 不拿掉表；`hold_premises` 的那次转换不拿掉表。
- trace 开着时照样取。

### 8.3 调用方这一侧

- 没有 patch 的 Isabelle 上：`Auto_Sledgehammer` 与 Minilang 照常装载，适配就是恒等，现有的测试结果不变。
- 有 patch 并 import 了 `Concept` 时：一个带 concept 的目标上跑 `SIMP`，带包装与不带包装结果相同，带包装时搜索的次数更少。
  今天用户的 simp 不起任何搜索（实测 45 次运行 0 次），所以这一条要用一个替身 simproc，或用 concept B1 的 simproc `concept_fact`（2026-11-29 它说已在它的工作拷贝里写好，每个 concept 谓词一个，还没提交）。
- auto_sledgehammer：同样用替身 simproc，在同一个目标上直接调导出的 `run_mepo_and_render`，与直接跑它里面的那个 tactic（`Method.insert_tac … THEN Clasimp.fast_force_tac …`）比：证出的状态相同，前者搜索的次数更少。
  不经 `sledgehammer` 来测：它用 `Par_List.get_some` 同时跑六个分支、有一个成功就取消其余的，`simp` 与 `hammer'` 分支也起搜索，次数混在一起而且随时机变。
  变异：`run_mepo_and_render` 里没有包。
- 前提还没查明：Minilang 能不能在 concept 那棵树上装载（那棵树的基是 `generic_mksimps`，不是 AoA 用的 `daily`）。实现的第一步先查。

## 9. 分工、次序、构建

- 次序（作者交本会话定，第 3 节第 20 条；本会话照 concept A1 2026-11-30 提的定）：
  1. （做了，2026-11-30 09:20–09:28。）concept 的那棵树重建了一次，带上"`simp_steps.ML` 改成 functor"（generic_mksimps 的改动，concept A1 做的；`Simp_Steps` 的名字与类型不变）与本会话的 Pure 改动（13.5）。
     那棵树现在在 `45e26d2`；13.5 列的那些函数从这个 heap 起就有，没有登记钩子时什么也不做。
  2. concept A1 提交"一次调用的工作量上限"那一批（连同消条件在搜索的层里跑、成立的假设等）。本会话对着它重核 4.2，把第 13 节并进正文，把函数名与它对齐。
  3. concept A1 做"规则留下的变量取什么值"（作者 2026-11-30 08:16 交给它的 14 条决定）。它给搜索加的一个选项 `concept_fact_instantiate_rule_variables` 只有用户设，归第 3 节第 3 条的前提，键不变。
  4. 取消 record extension 的重写（`CONCEPT_NO_EXTENSION_PLAN.md`；谁来实现由作者定）。`match_rule` 里经 `truncate_eq` 的那一支在这一步删去（4.8）。
  5. concept A1 在重写之后的代码上实现缓存（`concept_search.ML` 与测试），concept B1 改它的几处（第 7 节）。
  6. 本会话做 auto_sledgehammer 与 Minilang。它只依赖第 1 步（没有登记表时包装是恒等），现在起就可以做；看效果的测试（8.3）要等第 5 步。
  第 2、3、4 步每提交一次，concept A1 把 hash 给本会话，本会话对着新代码重核 4.2（那一节是对着 `68bd9a9` 逐项核的）。
- 为什么缓存排在重写之后：重写牵动每个分区，别的会话都在等它；缓存只省时间，而一次调用之内的共用今天仍由已有的那张表提供。
  缓存写在重写之前的话，它的测试 theory 要跟着重写一遍，还要多写 4.8 的那条过渡规矩；两件事也不宜同时做：重写要改类型层两千多行（那份文件第 4 节的估计），其间 session Concept 未必构建得过，缓存就无从测试。
  若重写迟迟不开始，而 concept B1 的 simproc `concept_fact` 已经提交（那时用户的 simp 才会起搜索），本会话重新考虑把缓存提前。
- 每一次 `isabelle build` 都要作者的命令或点名那棵树的授权。本会话现有的授权：2026-11-28 11:14「授权你在 concept 的树上构建」（给测量用的）。
- `CONCEPT_FACT_CACHE_PLAN.md` 仍由 concept A1 维护；它照本方案改写第 3 节。

## 10. 已知的限制

- 只认写法相同的目标；写法不同而化简后相同的两次搜索各算各的。
- 前提不同的两处不共用；实测里"同一个目标、此前在更多的前提下失败过"占 23%，这一类不靠缓存，要靠 simproc 不去问（已告诉 concept B1）。
- 4.5 列的那些搜索不记，每次真的做；本包改 context 的几处（4.11）里起的搜索不共用。
- 极少数结果与今天不同（4.12）。
- 两次被包装的调用之间不共用（第 3 节第 13 条）。
- 普通的 Isar 方法没有包装：它里面每次调用各有自己的表，嵌套的搜索在那张表里共用。重放存下的方法文本也是这样，所以重放比带着表的首次搜索慢（6.2）。
- 时间上限、参数的名字、类型层缓存的那处例外，不在性质之内（4.9）。

## 11. 两次评审的意见怎样了结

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
- D8（去掉 `Outside` 之后 `entry option` 与 `Told` 的 `outside` 没有人用）：4.12、第 7 节。
- D9（放回槽的函数叫 `closing`，与"消条件"撞名）：改叫 `put_back`（4.11）。

## 12. 做到哪里

- 2026-11-29 06:19：第三版写成；06:23 提交（MLML `aeceea74`）。
- 2026-11-29 07:42：复审回来，裁定改完即可进入实现。
- 2026-11-29 08:23：第四版写成（复审的各条；作者 08:16 的两条决定；搜索那一侧的"新一批"），提交为 MLML `40238b62`。
- 2026-11-29 08:42：裁判要的简短核对做完（一个 Opus agent）：复审的各条都改到了；6.2 的数字、"新一批"的各处与来源相符；
  "用户规则的次数只对嵌套的取用处核对"它没能驳倒。它指出的几处已改：进门的那一次深度判断每次搜索都记，"探到多深"因此总有定义、不小于 0（4.4、4.5，8.1 第 8 条加一例）；
  solver 不得吞掉 `STOP` 的约定（4.2 末）；`in_package_simp` 是新一批的名字（4.2 第 4 项）；8.1 第 7 条的例子描述；8.3 的 auto_sledgehammer 测试；6.2"记录作废"的措辞；第 5 节的一句；第 9 节的"几处"。
  **设计的评审到此做完，可以进入实现。**
- 2026-11-29 08:47：concept B1 指出它下一批里的第三处要拿掉表的地方（`hold_premises`），写进 4.11（MLML `3bb259f8`）。
- 2026-11-29 10:08–12:01：作者定了第 3 节第 16–18 条；第五版的改动写成第 13 节。第 13 节核对过了（13.7 第 3 项），还没有并进正文。
- 2026-11-30 08:18：照"取消 record extension"的各项决定改了 4.2 末、4.5、4.8、8.1 第 11 条、8.2 的一条（13.7 第 7 项）。还在等 concept A1 提交它那一批、重建那棵树。
- 2026-11-30 08:50：次序定了（第 3 节第 20 条，第 9 节）：缓存排在取消 record extension 的重写之后实现。
- 2026-11-30 09:31：Pure 的改动进了 concept 的那棵树（`45e26d2`，13.5）。

## 13. 第五版的改动（2026-11-29 12:01；核对之后并进前面各节）

### 13.1 把"哪一套规则"放进键里 【已定，第 3 节第 17、18 条；做法是实现】

**本质**：每次 simp 调用进来的那一刻，记下它带着的那个 simpset；搜索把它作为键的一项。规则不同的两次搜索因此永远对不上同一条记录。

- **为什么只有入口点认得出**：simp 运行途中，context 里的 simpset 一直在换（每假设一条前提就多几条规则，每深入一层深度加一）。进来的那一刻它还是调用方给的那一个值。
- **入口点在哪里**（与 concept A1 2026-11-29 12:10 核对后定的）：`src/Pure/simplifier.ML` 里的两个函数，用户层面的 simp 都经过它们：
  `generic_simp_tac`（`simp_tac`、`asm_full_simp_tac`、`safe_asm_full_simp_tac` 等全部 simp tactic）与 `simp`（`simplify`、`rewrite` 各种变体，即 `simp_thm`、`simp_cterm`）。进来时 context 里的 simpset 就是调用方给的。
  不放在更底层的 `Raw_Simplifier.rewrite_cterm`：它也是 `rewrite_rule`、`fold_rule`、`norm_hhf`、每一次 `unfold` 的入口，次数极多；而且一次 simp tactic 会循环调它好几轮，在那里开表就成了一轮一张。
  `simplifier.ML` 在 `concept.ML` 之后装载，可以直接调 `Concept` 里的函数，不需要钩子，别的路径上没有任何开销。
- **记的规矩是"先到的算数"**：槽空着才记。于是用户的 simp 里面再起的化简（本包的 selector Simpset 的运行、消条件，它们的 simpset 深度是 0，看上去也像最外层）不会把用户的那个值换掉。
- **怎样比**：`pointer_eq`，即是不是同一个值。Isabelle 合并 simpset 时也这样比（`merge_ss`）。
  是同一个值，规则必然相同；内容相同而不是同一个值，当作不同，只是少命中，不会取错。
- **什么时候是同一个值**：`auto`、`fastforce` 内部多次调 simp，用的是同一个 context，是同一个值；`simp add: foo` 每执行一次造一个新的 simpset，不是；auto_sledgehammer 各分支各自加了规则，各是各的。
- **键的新一项（第 6 项）**：这次调用的 simpset 的身份，即槽里记下的那个值。槽在三处被填，都是"空着才填"：
  - 用户层面的 simp 的入口（上面两个函数）：进来时 context 里的 simpset。
  - 搜索不在任何 simp 调用里起的（proof method、attribute、ML 调用）：最外面的搜索进门时、给第一个目标定形式之前，填 context 里的 simpset。
  - selector Simpset 的运行不在任何 simp 与搜索里起的（类型层自己用 `selector_conv`）：`put_selector_simpset`（`concept_type.ML`）在换上 selector Simpset 之前，把被换下的那个填进去。
    不这样的话，那里起的搜索会把 selector Simpset 当成这次调用的 simpset，而它消条件用的是被换下的那个（`replaced_simpset`）。
- **记下的值、第 5 项、再加 solver 的两张清单，定下消条件看到的规则的集合**（concept A1 在 `raw_simplifier.ML` 里核对；2026-11-29 12:30 前后的简短核对补了 solver 这一点）：
  simp 运行途中，simpset 里会变的只有：规则与前提（每假设一条前提，由 `mksimps` 做出它的规则加进去）、深度、**solver 的清单**。
  同余规则、simproc、`mk_rews`、looper 从不变；simproc、solver、looper、subgoaler 拿到的 context 是个值，交不回去。
  solver 的清单会变，是 Pure 自己做的：解一条带条件的规则的条件、或一条同余规则的前提时，subgoaler 在 `set_solvers` 过的 context 上再起一次化简（`solve_all_tac`）。
  经 `simp_thm`、`simp_cterm` 进来的（`simplify`、`rewrite` 各种变体，Minilang 的 `full_rewrite`、`simp_conv`），里外两层的 unsafe solver 次序正好相反；
  而消条件用的 simpset 取自搜索所在处运行中的 simpset，连同它的 solver。所以在主化简里起的搜索与在 subgoaler 里起的搜索，消条件时试 solver 的次序可以不同，结果也就可以不同。
  **处理**（concept A1 2026-11-29 12:40 定的，取代"把两张 solver 清单也放进键"）：消条件用的 simpset 的 solver 清单不取搜索所在处的，取这次调用的 simpset 的，即槽里记下的那个值的。
  理由：一次消条件应当像用户自己对那个子目标写的一次化简；subgoaler 为它自己那一层换上的 solver 清单是那一层的手段，不该带进来。
  做法：搜索那一层造这次调用的 simpset 时（`call_simpsets`，一次调用造一次），把记下的值的两张 solver 清单放上去。为此 Pure 里加一个 `put_solvers`（`solvers` 的逆，13.5）。随缓存那一批一起做，因为它要用槽。
  这样第 6 项只比记下的那个值就够了。说"规则的集合"而不说"规则"，是因为同一列前提可以由不同的先后假设出来，规则在网里的先后会不同；这一点不管。
  唯一的另一扇门是 mksimps handler 交回的 context。concept B1 2026-11-29 12:15 确认：本包的 handler 的每条路径交回的 context，simpset 都是交给它的那同一个值
  （`with_premise` 末尾把进来时的 simpset 放回；`hold_premises` 的 context 只活在定一个形式的那次转换里），它改的只是本包自己的数据；最后一步是 simpset 自己的 `mk`，与没有 handler 时相同。
- **仍要靠前提、要用文字写明的两种情形**：
  - 在一次 simp 运行里面，某个工具带着另一套**规则**再调 simp，而这套规则里仍有本包的 simproc（例如一个 simproc 或 looper 对运行中的 context 做 `addsimps` 之后调 `simp_tac`）。
    槽里是外面那一次的值，里面起的搜索看到的却是里面的规则。Pure、Provers、HOL/Tools 里没有这样的调用；换上一个不相干的 simpset（如 `HOL_basic_ss`）的不受影响，那里起不了搜索。
  - simpset 里有**自己带状态的 simproc**。这样的 simpset 的行为不由它的值决定。已知的一例就在本方案的调用点上：auto_sledgehammer 的 `fastforce` 分支往 context 里加 `Looping_Simp` 的"只用一次"的 simproc，
    它们共用一个记"用过没有"的引用；消条件用的 simpset 里也带着它们。一次消条件可以把"只用一次"的规则用掉；命中一条记录就跳过了那次消条件，那条规则就还留给用户的 simp。于是有没有缓存，结果可以不同。
    这是消条件与带状态的 simproc 之间本来就有的相互影响（没有缓存时，消条件同样会抢在用户的 simp 之前把规则用掉），缓存只是让它显出来。怎样处理归消条件那一侧的设计，已告诉 concept A1。
- **Pure 里放什么**：槽与"空着才填"的函数放在 `src/Pure/concept.ML`（`simpset` 这个类型在它之前已装载），`simplifier.ML` 的两个入口与 `concept_type.ML`、`concept_search.ML` 都调它。
- **仍然靠前提的**（第 3 节第 3 条）：context 的假设、intro table 里由 context 的事实得来的部分、查找表、各个选项。这些在一次 tactic 调用里本来就不变。
  simp 规则不再靠前提："谁换了 simp 规则谁新开一张表"由键自动做到。

**为什么不用"大小两级缓存"**（作者 11:54 的提议；他 11:58 同意换成上面的做法）：

- 它的出发点是对的：证出的事实换了规则仍是定理，证不出的结论换了规则就可能过时。
- 但失败的重复绝大部分发生在多次 simp 调用之间：实测里"与此前某次一模一样、那次失败了"的搜索，单跑 `simp`（恰好一次 simp 调用）2 次，`clarsimp` 7、`force` 14、`auto` 20、`fastforce` 88。
  失败只存在"一次 simp 调用"里的话，这些基本取不到，而它们是实测里最大的一类（占全部搜索的 29%）。
- 大缓存跨着规则不同的地方共用证出的事实，结果会取决于谁先跑到（并行的分支），首次运行与重放会不一致。
- 把规则的身份放进键里，两个目的都达到：证出的在大范围共用；证不出的不会用到规则不同的地方；失败的重复在多次 simp 调用之间也命中。

### 13.2 表套在哪里 【实现；由第 3 节第 16–18 条得出】

- 一张表可以套在任何一段"context 的假设、事实、选项不变"的执行外面，不管里面换不换 simp 规则。
- **simp 的入口**（13.1 的那两个函数）：有表开着就用它；没有，就为这一次 simp 调用开一张。这样没有人包的地方（重放存下的方法文本的每一步、用户手写的 `by simp`）每次 simp 调用之内也共用。
  一次 simp tactic 的各轮（looper 之后的再化简、`simp_all` 的各个子目标）在同一张表里。入口交回的是 tactic 或定理，不交回 context，所以没有"放回槽"这一步。
  为此 `Cache_Slot` 这个钩子多一种用法："没有表才新开"（原有两种：总是新开；拿掉）。
  - 没有人包的 `auto`、`fastforce`：它们每调一次 simp 就是一次入口，所以是一次 simp 调用一张表，多次 simp 调用之间不共用。要整体共用，外面得有一张表（`with_concept_cache`）。
    要让普通的 `auto`、`fastforce` 也整体共用，可以在 `src/Provers/clasimp.ML` 的几个入口同样"没有表才新开"；现在不做。
  - 本包拿掉表的那几段（4.11）里面：selector Simpset 的每次运行、每次消条件都是一次 simp 入口，于是各自有一张只活在那一次里的表。
    这没有问题：一次 simp 调用之内，intro table 只经 handler 变，而那由键里的前提管着。4.11 的"每次最外面的搜索各开各的表"并进正文时照此改写。
- `with_concept_cache` 不变：新开一张空表，退出时把槽放回（4.11）。`without_concept_cache` 与本包拿掉表的三处不变：它们改的是 intro table 与查找表，不是 simp 规则。
- **auto_sledgehammer**：包在它的入口上，一次调用一张表，里面的各个分支、成功后的核对、命中证明存储时的重放都在这张表里。这就是第 3 节第 16 条的"重放带缓存"。
  `fast_mepo_tac` 与 FactInTime 这两个入口同样各包一次，它们的重放也在里面。并行的分支共用一张表没有问题（纯缓存）。
  这取代 6.2 的"包装放在 `run_mepo_and_render` 里"与"重放不包"；第 3 节第 4 条"按分支包"已由第 19 条取代。
  **重放与首次运行各自带着缓存，但通常不互相取对方的记录**：首次运行的 context 是用 ML 加规则造的，重放时把文本重新解析一遍，文本里带 `simp:` 之类的修饰时造出来的是另一个 simpset 值，第 6 项对不上。
  各自之内的重复都命中，所以两者做的事一样多、耗时接近，这正是第 3 节第 16 条要的。时限的余量（6.2）因此基本不成问题；
  剩下的一种偏差：不带修饰的文本（如 `(insert …, simp)`），核对时表里已有并行的别的分支留下的记录，量出来的时间会比以后单独重放时短一点。
- **Minilang**：6.1 的四处照旧。
- 别的重放（AoA 的证明存储）与普通的 Isar 证明：靠 simp 入口，每次 simp 调用一张表。

### 13.3 键与记录的其它改动 【实现】

- **第 3 项要读的地方变了**（concept A1 2026-11-29 10:41，它没提交的那一批）：证明目标的前提不是加进 simplifier 手里的前提，而是放在搜索自己的一个槽 `Premises` 里（`Concept_Search.with_premises`，`prove_subgoal` 与 `host_premise` 调它）。
  原因是它实测的：加进 simplifier 的前提只是拷贝，没有由它们做成的改写规则，算术的 solver 会从拷贝里把等式前提直接证掉，它就成不了规则。
  所以第 3 项是：`Premises` 槽里的前提，接上 simplifier 手里的前提，都按列表比。文件头"新一批"的第三条、4.2 第 3 项相应要改。
  搜索自己用的那份（`local_prems_of`）是 `Premises` 槽接上 `Simplifier.assumed_prems` 的列表；concept A1 说代码评审之后每条命题只留第一次出现，核对时读到的一份开发拷贝里还没有去重，以它提交的为准。
  键里另外还要比 simplifier 手里其余的前提（4.2 第 3 项）。
- **第 7 项**（concept A1 转告，作者 11:34 同意 concept B1 的改动）：搜索进门时的 `Concept_Type.making_form`（配置项 `concept_making_form`；先前叫 `in_package_simp`，更早叫 `in_selector_simp`）。
  它在本包"给东西定形式"的地方为真：selector Simpset 的一次运行里，和把一条事实化简成它的形式的那次改写里。给条件做的消条件不再自己设它，而是沿用进来时的值：
  从 proof method、attribute、用户的 simp 起的搜索，它的消条件把假设下来的前提完整地拆开；从 selector Simpset 里起的只登记。
  同一个目标的两次搜索可以只在这一点上不同，而第 3、5 项定不出它。
- **碰过深度上限的搜索也记**（取代 4.5 里"记"的那一半的"放得下不成立就不记"，以及 8.1 第 8 条里写着"不记"的两例；出自 concept A1 那一批的代码评审）：
  这样的搜索的结果取决于它的起点，此外不取决于键与别的核对管不住的东西。所以记下它的起点，只在 `start_steps + start_dist` 相同的地方取。没碰过上限的仍按"放得下"。
  用处：消条件在搜索的层里跑之后，同一层的两个条件会在同一个起点问同一个目标，第二次因此命中；那种搜索个数随深度成倍增长的规则集，真正做的搜索变成随深度线性。
- 术语：搜索那一侧的计划把 hypotheses in force 叫「成立的假设」；并进正文时本文件的"在场的假设"改用这个名字（作者原话照录）。

### 13.4 共享的工作量上限 【上限由 concept A1 那边设计；本节是它对缓存的要求】

背景：作者 2026-11-29 对 concept A1：「我们得拦住的…如果还是共享的是否就没有这个问题了？缓存那里能兼顾吗？」要拦的是上一条末尾那种成倍增长；一个设计小组在做"一次调用的工作量上限"。

- **能兼顾**：共享的计数器对缓存只是多一项花费，记录里记下这次搜索数掉了多少，取用时照付，付不起就不取、真的搜索（4.6 的规矩）。
- **后果**：纯缓存命中照付，所以上限被用掉的速度有没有缓存都一样；缓存只省时间，不能让一次调用不碰上限。上限本身要对没有缓存的跑法也合适。
- 两种形状（它转来的）：
  - 一次调用一个新的、只增不减的计数（每展开一个目标加一，用完以 `STOP` 结束）：记录里一个数（出门减进门），像 `used` 那样处理——被拒的那一次算进去，只对嵌套的取用处核对。对缓存最简单。
  - 把展开的目标当作步数记到开着的步数计数器上，消条件里的消条件不再丢掉外面的计数器：一次搜索自己的消条件算不算在外面的计数器上，取决于它是否在一次消条件里面。
    要么把"是否在消条件里面"放进键，要么把消条件那部分步数分开记、只在取用处也在消条件里面时付。补上这一处才是纯的。
    另一个事实（concept B1 2026-11-29 12:05，经 concept A1 转告）：给用户 simp 用的 simproc `concept_fact` 起的搜索，它的消条件没有步数上限。所以这种形状在嵌套最多的那个调用点上什么也拦不住。

### 13.5 Pure 的改动 【实现】

**已在那棵树里**：concept 私有树的提交 `45e26d2`（2026-11-30，分支 `Isabelle2026/concept`，已推送），在 concept A1 的合并 `a79674e`（带进 `simp_steps.ML` 的 functor）之上。
它与那次合并一起构建过：Pure、HOL、concept A1 的测试 session `Concept_Search_Work` 都通过；HOL 用了 0:06:14（cpu 0:11:53），改动之前在 `c1ed659` 上两次是 0:06:23 与 0:07:21，看不出变慢。
在新的 heap 上核过（`isabelle ML_process -l HOL`）：`with_concept_cache`、`without_concept_cache`、`put_solvers` 的类型如下所列；没有登记钩子时 `simp_entry` 不记 simpset、`with_concept_cache` 只是调用被包的函数。
当初备的 diff 在 `ai-artifacts/with_concept_cache_review/pure_diff/concept_cache_pure.diff`（对 `c1ed659`；改前改后的三个文件在旁边的 `a/`、`b/`；不提交），提交的内容与它的 `b/` 逐字节相同。

- `src/Pure/concept.ML`：
  - `Concept.call_simpset: Proof.context -> Raw_Simplifier.simpset option` 与 `Concept.note_call_simpset: Raw_Simplifier.simpset -> Proof.context -> Proof.context`（空着才记）；
  - `datatype cache_slot = New_Table | Table_If_None | No_Table`，钩子 `Cache_Slot`（参数是它；状态是 context 连同"把槽放回"的函数）；
  - `with_concept_cache`（`New_Table`）、`without_concept_cache`（`No_Table`），类型都是作者给的那一个；
  - `Concept.simp_entry: Proof.context -> Proof.context`：没有装载 session `Concept` 时（钩子是空的）原样交回；否则记下 simpset（空着才记），再按 `Table_If_None` 过一遍钩子。
- `src/Pure/simplifier.ML`：`generic_simp_tac` 与局部的 `simp` 两个函数进门第一行 `val ctxt = Concept.simp_entry ctxt0`，各改两行。
- `src/Pure/raw_simplifier.ML`：`put_solvers: solver list * solver list -> Proof.context -> Proof.context`，放在 `set_solvers` 旁边；`SIMPLIFIER` 的签名 `include RAW_SIMPLIFIER`，所以它也是 `Simplifier.put_solvers`。
- 都属于 concept 的 patch（`hooks.ML` 本来就是 concept 的 patch 带进来的，基础 feature `generic_mksimps` 没有它）。
- 构建之前做的检查（不需要构建，isabelle-mcp，共享树的 HOL，`with_concept_cache_review/probe/Probe_Cache_Slot2.thy`，`concept.ML` 新增的部分原样拷进去，`hooks.ML` 用拷贝）：
  类型检查通过；没有钩子时两个包装是恒等、入口什么也不记；挂上钩子后：入口记下 simpset 并开一张表；里面换了规则再进一次入口，表与记下的值都不变；
  被包装的调用里入口用开着的那张；`without_concept_cache` 里没有表，那里的入口各开各的；出来之后槽与进来之前一样。
  `simplifier.ML` 与 `raw_simplifier.ML` 的那几行只能在构建 Pure 时检查。
- 要量：HOL 的构建时间改前改后的差（装载了 session `Concept` 的 theory 里，每次 simp 调用多一次记录与一次过钩子；别的 theory 里只多读一次数据）。

### 13.6 测试与变异的增补

- 键的第 6 项：同一个目标、同样的前提，在两个内容相同而不是同一个值的 simpset 下各问一次，不命中；一次被包装的 `auto` 内部两次 simp 调用问同一个目标，命中；`simp add:` 多一条能消掉条件的规则时与不加时各问一次，不命中、结果不同。
  solver 的清单：经 `simp_cterm` 进来的一次化简里，主化简里起的搜索与解一条规则的条件时（subgoaler 里）起的搜索，目标与前提相同：消条件试 solver 的次序相同（都是这次调用的 simpset 的），结果相同，命中。
- simp 入口：没有人包时，一次 simp 调用之内同一个问题只搜索一次；嵌在 simp 里面的化简不另开表、不改记下的 simpset。
- 第 7 项：从 selector Simpset 里起与从用户的 simp 起的同一个目标，不命中。
- 碰过深度上限的记录：同一起点命中；起点差一不命中。成倍增长的那个规则集（两条规则 `pp (pf X) ⟹ m (pc X)`、`pq (pf X) ⟹ m (pc X)`，两条 simp 规则 `m (pc Y) ⟹ pp Y`、`m (pc Y) ⟹ pq Y`，目标 `m (pc a)`）：真正做的搜索的个数随深度上限线性增长。
- auto_sledgehammer：一次调用里，核对重放之内同一个问题只搜索一次（它与首次搜索各自共用，互相通常不取，13.2）；文本不带修饰时，核对重放取得到首次搜索的记录。
- 变异：键里不放 simpset 的身份；消条件用搜索所在处的 solver 清单；嵌在里面的化简改写了记下的 simpset；simp 入口有表开着仍新开一张；碰过上限的记录在别的起点也取；键里不放 `making_form`。
  （"按内容相同而不是按同一个值比"不算变异：它没有现成的比法，而且只会多命中正确的记录。）

### 13.7 还要做的

1. （做了：作者 2026-11-29 12:16 确认，第 3 节第 19 条。）
2. （做了，2026-11-29 12:10 concept A1 的回答已写进 13.1、13.3–13.5；12:15 concept B1 确认它的 mksimps handler 不动 simpset。）还差：concept A1 在 `put_selector_simpset` 与最外面的 `run` 里填槽（实现时做）。
3. （做了，2026-11-29 12:30 前后：一个 Opus agent 的简短核对。两个入口盖住了用户层面全部的 simp，绕过它们的调用用的都不是带本包 simproc 的 simpset；
   套 auto_sledgehammer 整体时，各分支、核对、重放之间除 simpset 外没有搜索会读到的差别；深度那条成立。
   它找出的两处已写进 13.1：solver 的清单在一次 simp 运行里会变，要进键；带状态的 simproc 使 simpset 的行为不由值决定，要靠前提。
   它指出的几处说错的也改了：核对重放并不取首次搜索的记录；没有人包的 `auto` 是一次 simp 调用一张表；拿掉表的那几段里每次化简各有一张表。）
4. 把本节并进第 4–8 节：与"把名字对齐到 concept A1 提交的那一批"在同一次修改里做（实现本来就排在那一批之后）。
5. （做了。2026-11-29 12:40 Pure 的 diff 重备好、`concept.ML` 的部分做了不需要构建的类型检查；2026-11-30 09:20–09:31 随 concept A1 的重建构建通过，本会话提交为那棵树的 `45e26d2`，HOL 的构建时间见 13.5。）
6. 带状态的 simproc（13.1 末）：一个可能的了结办法是让 `Looping_Simp` 在"试探性的化简"里不动作，这需要 Pure 里一个由消条件设、别的工具可读的标记。它是新的设计，要作者定；现在不做。
7. （做了，2026-11-30 08:18。）"取消 record extension"对本文件的影响。作者 2026-11-29 17:06 在会话 concept 0 里定了方向，2026-11-30 定了各点，设计在 `ai-artifacts/CONCEPT_NO_EXTENSION_PLAN.md`，他的原话在它的第 1 节。
   本文件里立足于截断（truncation）的只有三处，现在的结果：
   - 4.8：`run` 不再求每个解法的 `rule`，函数 `force_rules` 不做（作者 2026-11-30 03:35:39 定搜索里不按等式接，`match_rule` 里经 `truncate_eq` 的那一支整个删去）。那一支还在代码里的期间，有经它匹配的解法的搜索不记（4.5、4.8）。
   - 4.2 末那一条与 4.9 里"类型层缓存的一处已知例外"：留着。selector Simpset 里带条件的等式留着（作者 2026-11-30 02:17:52 定 major parent 的视图沿用整个结构的隐藏字段），类型层证等式时仍可能起搜索。4.2 的那一条改写成不只说匹配。
   - 8.1 第 11 条与 8.2 里对应的变异：改成测上面"不记"的那一条。
   其余各节（单位、键、记录与账、记与取的判断、范围、Pure 的改动、调用方）不立足于截断，没有改。那份设计也没有让搜索或 selector Simpset 从 context 多读东西（它的 2.11），键不变。
