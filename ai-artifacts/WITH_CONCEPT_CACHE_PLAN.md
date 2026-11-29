# concept fact 的纯缓存，与 `with_concept_cache`（方案，第三版）

**本文件的地位**：会话 concept fact cache 写的方案。还没有代码。

- 第三版，写于 2026-11-29 06:19 UTC。时刻一律是 UTC。
- 经过：第一版（把已证事实的表开到一次 `simp` 外面共用）2026-11-28 评审未通过，之后作者改了方向；第二版（纯缓存）同日评审（Workflow `wf_7d85b4d7-86a`）认定方向成立、但有漏洞。
  本版照那次评审改。前两版与两次评审的明细在 `ai-artifacts/with_concept_cache_review/`（不提交）；第二次评审的每条意见怎样了结见第 11 节。
- 所依据的代码：`contrib/concept` 的 `68bd9a9`（搜索 `concept_search.ML`、类型层 `concept_type.ML`、`concept_intro_table.ML`、`concept_fact.ML`）；
  concept 的 Isabelle patch 的树 `contrib/concept/worktrees/Isabelle2026-concept` 的 `2adfeca`（`src/…` 的路径都在这棵树里）；`contrib/Isa-Mini` 的 `eb8d4ee`；`contrib/auto_sledgehammer` 的 `d840b9a`。
  按函数名说位置，不按行号。
- 每条标 **【已定】**（作者已批，附原话与时刻）或 **【实现】**（实现层面，本会话定，交评审检验）。本版没有等作者定的事项。
- 分工：设计由本会话主导（作者 2026-11-28 11:02 对 concept A1：「把主导权交给它」）；`concept_search.ML` 里的实现由 concept A1 做；`concept_intro_table.ML`、`concept_fact.ML` 里的两处由 concept B1 做；Pure 的钩子、Minilang、auto_sledgehammer 由本会话做。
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
- **simplifier 手里的前提**：`Simplifier.prems_of ctxt` 给出的那些定理的命题。化简到不同的位置、不同的子目标时各不相同。
- **这次调用的 simpset**：最外面的搜索进门时 context 里的 simpset；最外面的搜索是由 selector Simpset 的一次运行起的话，指第一次这样的运行换下来的那个（`Concept_Type.replaced_simpset`）。它就是用户的 `simp` 在那个位置的 simpset。
- **closer**：一次调用怎样消规则的条件（`closer_of`）：不消；只查；查不到再用一个 simpset 化简。由最外面的搜索按它的参数 `closing` 造一次，整次调用共用。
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
2. **这次调用的 closer**。它由最外面的搜索的参数 `closing` 和这次调用的 simpset 决定。嵌套的搜索不读自己的 `closing`，用的是外面传下来的 closer。
3. **simplifier 手里的前提**，全部的 `Simplifier.prems_of`。selector Simpset 的每次运行带着它们；消条件的化简把 simpset 里没有的那些补上；按前提查条件用的是其中"假设了自己"的那些（`Simplifier.assumed_prems`）。
4. **这次调用的 simpset 里的前提**，也就是用户的 simplifier 在那个位置已经假设下来的。它们与上一项的差别在于是谁假设的：
   用户的 simplifier 假设的前提是那个 simpset 里的改写规则，并被 concept B1 的 mksimps handler 完整地拆进 intro table；selector Simpset 的一次运行假设的前提只是一条前提，只被登记一下。
5. **起点** `start_dist`、`start_steps`：嵌套的搜索从引起它的那个目标的距离与规则数接着数；最外面的搜索从 `(0, 0)` 开始。起点在三处起作用：
   深度的判断 `steps + dist >= max_search_distance`（只对有子目标的一步）；带条件的一步的生效距离 `eff' = eff + dist + leap`，它决定排队的次序、哪个方案算第一个、结果的距离；`eff' >= max_leaps` 的判断。
6. **外面各层正在解的目标**（`levels`）。一次搜索给一个目标定了形式之后，若这个形式是外面某一层正在解的，就把它放下（`tell` 里的 `ASIDE`）。
   这一条对它里面的嵌套搜索同样成立：里面的搜索拿到的是包括外面各层在内的全部层，它也会因为更外面的某一层而放下目标；
   它若是不要条件的搜索，放下了照样可以正常交回一个结果。所以"一次搜索有没有受外层影响"必须把它里面的搜索碰到的也算上。
   其余的途径（里面抛出来的 `GIVE_UP`、结尾的 `unless_untold`）都由此而来。
7. **用户规则的计数器与上限**（`used`、`limit`）：嵌套的搜索与外面共用；最外面的搜索自己新开。只有留条件的用户规则的步才数。
8. **开着的化简步数计数器**。它们只通过"数到上限就抛 `EXCEEDED`"起作用。消条件不算在任何外面的计数器上（第 3 节第 10 条），所以消条件从不抛 `EXCEEDED`。
9. **context 的名字表**：参数起的新名字避开它。只影响推导里参数的名字（4.9）。

另有两件不是"读"，但要交代：

- **匹配规则时可能另起搜索**（concept A1 2026-11-29 实测）：按转换匹配一条规则时，类型层的缓存 `Concept_Type.cached` 是冷的话，会在一个从 theory 新造的 context 里证一条等式，证的途中可以起搜索。
  这些搜索是独立的最外面的搜索：看不到调用者的前提、层、表，用 theory 的选项，各有各的 `used`；只继承调用者开着的步数计数器。
  `cached` 热的时候不起搜索，改付存下的步数，是同一个数。所以外面那次搜索的结果与步数不受"它冷还是热"影响。例外见 4.9。
- **消条件的化简里起的搜索**：concept B2 正在看的一个方向是让这种搜索算作受外面各层管的嵌套搜索，还没有定。
  定成那样的话，它们就是普通的嵌套搜索，经 `run`，下面的规矩原样适用，不用另加东西。

### 4.3 键 【实现】

一条记录的键是五样，全部相同才算同一个问题：

1. 这次搜索的 `max_leaps` 与 `unconditional`；
2. 目标，照交给搜索的原样（按 `aconv` 比，可以带 schematic 变量；不做推广，不按化简后的形式认）；
3. 这次搜索进门时 simplifier 手里的前提，作为命题的集合比，要求**相同**，不是包含；
4. 这次调用的 closer 是哪一种：不消、只查、用给定的 simpset 化简（给定的 simpset 按指针比）、用这次调用的 simpset 化简；
5. 这次调用的 simpset 里的前提，作为命题的集合比，要求相同。

- 第 4、5 项由最外面的搜索进门时算一次，放在 `Around` 里 closer 旁边，嵌套的搜索从那里读。
- 第 5 项对每一种 closer 都比，不只是"用这次调用的 simpset 化简"那一种：它连同第 3 项定下"每条前提是谁假设的"，从而定下 intro table 里由前提得来的条目（4.2 第 4 项）。
- 给定的 simpset 按指针比会漏掉内容相同的两个值；漏掉只是少命中，不影响正确。
- **context 一层的东西不进键** 【已定，第 3 节第 3 条】。

为什么前提要"相同"而不是"包含"：多一条前提，就多出条目与规则，搜索走的路和花费都可能不同。
实测（`ai-artifacts/concept_cache_measure/`，2026-11-28）：45 次 tactic 运行里的 450 次搜索，"此前在更少的前提下证出过"的只有 6 次（1%）。

### 4.4 一条记录里有什么 【实现】

- **结果**：`run` 交回的值，原样。三种都记：不留条件证出、带条件、找不到方案。
  （实测里，与此前某次完全相同的搜索，那次失败的占 29%，那次证出的占 9%：失败必须记。）
- **化简步数**，一个数：这次搜索期间在它进门时开着的计数器上数了多少。量法见 4.7。
- **用户规则的次数**，两个数：这次搜索期间 `used` 净增了多少；期间到过的最高点比进门时高多少。
  （两个数不同的原因：selector Simpset 的一个单元没有交回结果时，`used` 放回那个单元之前的值，`Concept_Type.restoring`。）
- **探到多深**：这次搜索里走到深度判断的每一步（有子目标的一步，不论判断让不让它走）的 `steps + dist` 的最大值，减去这次搜索起点的 `start_steps + start_dist`。
- **有没有碰过带条件的一步**：指有一步走到了 `eff' >= max_leaps` 的判断，不论判断让不让它走。因为搜索不要条件而被直接跳过的步不算。碰过的话再记起点的 `start_dist`。
- **碰过的形式**：这次搜索里每个给了形式的目标的形式的命题，在看它是不是外面正在解的之前就记下，作为一个集合。

后三样，以及 `used` 的最高点，是**这次搜索连同它里面所有嵌套搜索**合起来的。做法是**边走边往外写**：

- 每次搜索有一本账（探到的最深处、有没有碰过带条件的一步、碰过的形式、`used` 到过的最高点），都用绝对的数记。
- 每发生一件事（给一个目标定了形式；一步走到了深度判断或 `max_leaps` 的判断；`used` 加了一），就往这次搜索自己的账、以及它外面每一层搜索的账里各记一笔。外面各层的账经 `Around` 传下来。
- 所以里面的搜索不论怎样结束（正常交回、`GIVE_UP` 被外面接住、包着它的单元到了步数上限），它碰到的东西都已经在外面各层的账上。
- `Concept_Type.restoring` 不放回账。
- 命中一条记录时，把那条记录里的这几样照取用处的起点换算成绝对的数，同样往自己的账与外面各层的账里记。

### 4.5 什么时候能记、什么时候能取：同一个判断 【实现】

**一条记录能记在哪里、能取在哪里，问的是同一句话：这个位置对这次搜索有没有影响。** 具体是两条：

- **不相干**：这次搜索碰过的形式里，没有一个是这个位置外面各层正在解的。
- **放得下**：这个位置的 `start_steps + start_dist` 加上"探到多深"，小于 `max_search_distance`。

记的时候用搜索自己所在的位置去问，取的时候用取用处的位置去问。

- "不相干"不成立，说明这次搜索（或它里面的某次搜索）因为外层放下过目标，它的结果取决于外面当时正在解什么。
- "放得下"不成立，说明有一步被深度上限拦下了，它的结果取决于起点有多深。

此外，下面这些搜索不记：

- 以异常结束的：`GIVE_UP`、`STOP`、`EXCEEDED`、中断、错误。
- 被用户规则的上限停下或打断收集的（`Failed User_Limit`，或 `cut_short`）。
- `concept_fact_trace` 开着时：不查也不记。这样带 trace 的一次调用印出的东西是完整的，不用为"从缓存取的"另写文案。
- 槽被清掉的地方（4.11）：那里没有共用的表。

### 4.6 取的时候还要核对什么、付什么 【实现】

进门时，键相同的记录里，取第一条同时满足下面各条的：

1. 不相干、放得下（4.5）。
2. **距离对得上**：那条碰过带条件的一步的话，取用处的 `start_dist` 要与它记的相同。没碰过的不看。
3. **付得起用户规则的次数**（取用处是嵌套的搜索时）：`used` 现在的值加上那条的最高点，不超过 `limit`。
4. **付得起化简步数**：`Simp_Steps.room` 问取用处的 context，答的是 `NONE`，或不小于那条的步数。

都满足：`used` 加上那条的净增数；`Simp_Steps.charge` 付那条的步数；把那条的账并进自己的与外面各层的账（4.4 末）；交回结果。

**有一条不满足就不取，照没有这条记录那样真的搜索一遍。**

- 这样，碰到上限的情形总是由真的计算去碰，停在哪里都与没有缓存时相同，不用去模仿。
- 能取的情形里，重新搜索一遍会走完全相同的路、数完全相同的数、不碰任何上限，所以交回记下的结果、付记下的数，与重新搜索没有差别。

### 4.7 化简步数怎样量 【实现；函数已在 `src/Pure/simp_steps.ML`，concept A1 2026-11-29 加的】

- 搜索进门时在自己的 context 上开一个 meter：`Simp_Steps.meter ctxt0` 交回一个带着新计数器的 context 和一个读数的函数。meter 没有上限，从不拒绝。
- 这次搜索此后都在那个 context 上做。它起的 selector Simpset 的运行、里面的嵌套搜索、匹配时类型层另起的搜索，每一步都数在这个 meter 上，不论那次运行怎样结束。
- 消条件不数在上面（`closing_rewrite` 用 `Simp_Steps.uncounted` 去掉了所有计数器）。这正对：消条件的步数别人读不到，命中时不用付。
- 出门时读数，就是记录里的步数。
- 命中时：`Simp_Steps.room` 问付不付得起（它答的是 `charge` 不抛 `EXCEEDED` 能收下的最大步数，忽略 meter），付得起才 `Simp_Steps.charge`。外面各层搜索的 meter 就在取用处开着的计数器里，付的时候自然数上。
- 约束（`generic_mksimps` 的评审加的）：带着 meter 的 context 上不得 fork 出去做化简，计数器是不带同步的引用。一次搜索内部没有并行，meter 是每次搜索在自己的任务里开的。

### 4.8 推导里惰性的值 【实现】

- `run` 交回的推导里，每个解法的 `rule` 可以是惰性的（被截断转换过的规则，求值时才证，会跑 selector 的转换）。别的都是现成的值。
- 以后建定理时（`tidy`、`prove`）会把**每个**解法的 `rule` 都求出来：它们都先调 `Intro.derivation_terms`，它对每个解法 `Lazy.force rule`。
- 同一个推导对象被第二个人拿去建定理时，这些值已经求过了，不再花步数。于是"命中之后建定理"比"重新搜索再建定理"花得少，账就不平。
- 做法：**`run` 在交回一个推导之前，把它里面每个解法的 `rule` 都求出来**，求值花的步数因此落在这次搜索的 meter 上。
  记录里的推导没有东西可求；取用者建定理时不再数化简步数。
- 求值放在 `unless_untold` 定了要正常交回之后：放在它之前的话，一次本该放弃（`GIVE_UP`）的搜索可能先在求值时碰到步数上限，变成另一种结局。
- 每一个交回推导的 `run` 都这样做，不论记不记，这样有没有缓存都一样。
- 写法：在 `Concept_Intro_Table` 里给一个有名字的函数，沿推导把每个 `rule` 求出来；不借 `derivation_terms` 的副作用。
- 对今天的调用方：`unconditional_fact`、`prove_subgoal` 搜索完马上建定理，本来就会求全部的 `rule`，只是求的时刻提前了一点。只搜索、从不建定理的调用方（现在只有测试里的替身）要多付求值的花费，也会碰到今天只有建定理时才碰到的错。

### 4.9 "结果一样"的确切含义 【实现】

在前提（第 3 节第 3 条）成立时：

- 交回的值相同：同样的方案、同样的条件、同样的定理。
- 花费相同：`used` 与各个化简步数计数器上数掉的量相同。

例外：

- **参数的名字**。推导里参数起名时避开 context 的名字表，而取用处的名字表可以与记下时不同。定理相同；给用户的条件相同（它们的绑定变量换回了规则里的名字）；只有印出来的推导（`name_of`、trace）里参数名可能不同。
- **时间**。有缓存更快，原先超时的可能不再超时。连带的一处：auto_sledgehammer 把"搜索花了多久"存下来当以后重放的时限，见 6.2。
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
    val (ctxt', closing) = Cache_Slot.invoke (Context.Proof ctxt) fresh (ctxt, I);
    val (y, ctxt'') = f ctxt' x;
  in (y, closing ctxt'') end;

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
  Theory.setup (Context.theory_map (Concept.Cache_Slot.add 0 (fn fresh => fn (ctxt, closing) =>
    (Cache.put (if fresh then SOME (Synchronized.var "concept_cache" Termtab.empty) else NONE) ctxt,
     Cache.put (Cache.get ctxt) o closing))));
```

- `with_concept_cache` 的类型就是作者给的那一个。
- **每次调用都新开一张空表**；退出时把槽放回进来之前的样子。进来之前没有表，这就是删除；外面已经有表（嵌套），外面那张原样回来。
- 纯函数式，没有"关闭"的动作；`f` 以异常结束时没有东西要收拾。
- theory 没有 import `Concept` 时没有钩子，两个函数都是恒等。

**谁换了规则或假设，谁新开一张表，或者把表拿掉。** 这是第 3 节第 3 条的前提落到调用方身上的规矩。本包自己有两处在改 context 的途中会起搜索，都要把表拿掉：

- `concept_intro_table.ML` 的 `with_premise`（mksimps handler `simp_handler` 的两支都经过它）：它先把前提加进 simplifier，再把这条前提拆进 intro table；拆的途中会起搜索，那时 intro table 是半成品。
- `concept_fact.ML` 的 `prove_subgoal`，从它的 `Intro.destruct_assms` 起到搜索结束：它把子目标的前提直接假设下来、不登记进 context；这期间起的搜索可以用到带着这些前提的条目。

这两处把那一段包进 `Concept.without_concept_cache`（所以这个函数要放在 Pure：`concept_intro_table.ML` 比 `concept_search.ML` 先装载，看不见槽）。
`with_premise` 交回的是写好了条目的 context，它的槽被放回成调用者的那张表；`prove_subgoal` 里的 context 不往外交，只取结果。
那里起的每次最外面的搜索各开各的表，与今天一样；它们不进共用的表。拿掉表放在这两个函数自己里面，不放在它们的各个调用处。

### 4.12 `concept_search.ML` 里去掉什么，以及后果 【已定去掉，第 3 节第 5 条】

- 去掉：`Around` 里的 `proved`、类型 `proved`；`tell` 里查表；目标的键里"是不是从表里取的"那一位；规则 `Outside`；内核给问题的钩子 `solved`；`Concept_Type.restoring` 里放回表的那一半（`used` 的放回留着）。
- 留着：缓存计划第 4 节的全部（`ASIDE`、`WAIT`、`GIVE_UP`、记号、`unless_untold`）；`used`、`limit`、`levels`、`closer`；内核自己的表。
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
  键管住第 1–4 项；"放得下"与"距离对得上"管住第 5 项；"不相干"管住第 6 项；付得起才取、取了照付，管住第 7、8 项。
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

### 6.2 auto_sledgehammer 【已定按分支包，第 3 节第 4 条；包哪一个入口是实现】

在 `library/sledgehammer_solver.ML`。`fast_force` 只有一处：`run_mepo_and_render` 里的 `fastforce_branch`。它有三个入口：

- `sledgehammer` 里 `fastforce` 分支的 `try_stage`：不用它交回的时间。**包这一个。**
- `fast_mepo_tac` 与 FactInTime（`Isa-Mini/Agent/agent.ML`）：把它交回的时间存下来，当作以后重放这段证明的时限。**这两个不包。**

理由：带着表搜索更快，量出来的时间更短；以后重放不带表，就可能超过这个时限。结果不变（重放超时有退路），但白费时间。

写法：把 `run_mepo_and_render` 的函数体变成一个内部的函数，多一个参数（恒等，或适配层的 `with_concept_cache`），包住 `fastforce_branch` 连同取它第一个结果的那一下。
导出的 `run_mepo_and_render` 用恒等，说明文字里"交回的时间就是重放的时限"照旧成立；`try_stage` 用一个带包装、不交回时间的变体。这样带着表量出来的时间从类型上就出不了这个模块。

不包的：

- 整个 `Phi_Sledgehammer_Solver.auto`：各个分支用不同的规则，整体包违反前提。
- 别的分支与全部重放（`eval_prf_str0`、`eval_prf_str_stat`）：它们求值的是方法文本，一段文本的各步可以各带各的规则。
- 重放不包，结果也一致：缓存不改变结果。

## 7. 改动清单

| 文件 | 改什么 | 谁做 |
| --- | --- | --- |
| `src/Pure/concept.ML`（concept 的 patch 的树） | 钩子 `Cache_Slot`、`with_concept_cache`、`without_concept_cache`（4.11） | 本会话出 diff；concept A1 应用、构建、提交（那棵树的 Pure 与 HOL 重建一次） |
| `contrib/concept/concept_search.ML` | 4.3–4.8、4.10、4.12，挂钩子 | concept A1 |
| `contrib/concept/concept_intro_table.ML` | `with_premise` 里拿掉表（4.11）；沿推导求 `rule` 的函数（4.8） | concept B1 |
| `contrib/concept/concept_fact.ML` | `prove_subgoal` 里拿掉表（4.11） | concept B1 |
| concept A1 的测试与变异 | 第 8 节 | concept A1（本会话给清单） |
| `contrib/auto_sledgehammer/library/concept_hooks.ML`（新）、`Auto_Sledgehammer.thy`、`library/sledgehammer_solver.ML` | 6.0、6.2 | 本会话 |
| `contrib/Isa-Mini/library/proof.ML` | 6.1 | 本会话 |

`src/Pure/simp_steps.ML` 的 `room`、`meter`、`uncounted` 已经在了（`2adfeca`）。

## 8. 测试与变异

### 8.1 搜索这一侧（concept A1 的测试 theory；一个计数器只给一个测试 theory 用，两个 theory 的证明是同时跑的）

测试里起带条件的嵌套搜索用现有的替身过程（`Search_Nested_Test.thy` 的 `probing` 等，它们从 selector Simpset 里调带条件的搜索）。

1. **总的对拍**：现有的全部搜索用例，带缓存与不带缓存各跑一遍，逐个比较结果、`used` 与各计数器的读数，必须相同。不带缓存的那一遍用一个只在测试里有的开关关掉查与记。
2. 同一个目标、同样的前提问两次：第二次命中（用缓存计划 3.8 的记号数：命中时一个目标也不重新给形式）。三种结果各一例：证出、带条件、找不到方案。
3. 前提多一条或少一条：不命中。
4. closer：一次被包装的调用里，一次不消条件的最外面的搜索与一次"查不到就化简"的最外面的搜索走到同一个里面的目标，第二次必须自己证。嵌套的搜索自己的 `closing` 不同而外面的 closer 相同：命中。
5. 这次调用的 simpset 里的前提：两次最外面的搜索，自己的前提相同，但一次的某条前提是用户的 simplifier 假设的、另一次是 selector Simpset 的运行假设的：不命中。（用一个替身 simproc 加一条 selector 的同余规则来造，不只靠 `add_prems`。）
6. 步数：在一个有界的单元里命中，单元的读数与真的搜索一遍相同；剩下的步数不够付时不取、真的搜索，单元照没有缓存时那样停下。消条件的步数不在记录的步数里。
7. 用户规则：嵌套的搜索命中时 `used` 的读数与真的搜索相同；付不起时不取，整次调用照没有缓存时那样被上限停下；一个没有交回结果的单元里的命中，`used` 随单元一起放回；最高点与净增数不同的一例。
8. 深度：在更深的起点处，放得下就取，放不下不取。被深度上限拦过一步的搜索不记；**拦下的那一步在它里面的嵌套搜索里时，外面这次也不记**。
9. 距离：碰过带条件的一步的记录，只在 `start_dist` 相同处取。像证条件的过程今天那样起的不要条件的搜索，目标有一条带条件的规则：它不算碰过，在另一个 `start_dist` 处照取。
10. 外面正在解的目标：
    - 记录碰过的形式是取用处外面正在解的：不取。
    - **里面的搜索因为最外面那层而放下一个目标、自己照样正常交回：包着它的那次搜索不记。**
    - 里面的搜索只因为紧挨着它的那一层而放下目标：那一层照记，记录能命中。
    - 三层的一例（最外面 > 中间 > 里面，里面命中一条记录）：那条记录的账并进了中间与最外面两层。
    - 缓存计划第 4 节的用例（`ASIDE`、`WAIT`、`GIVE_UP`、记号）结果不变。
11. 惰性的值：一个推导有两个解法、第二个的规则是经转换匹配的。命中之后建定理不数任何化简步数；带缓存与不带缓存"搜索加建定理"的读数相同；本该放弃的搜索照样放弃。
12. `with_concept_cache`：里面两次最外面的搜索共用；交回的 context 里没有表；嵌套时里面是一张新表、退出后外面那张原样回来；没有 import `Concept` 时是恒等。`without_concept_cache`：之后的每次最外面的搜索各用各的表。
13. 本包改 context 的两处：一次被包装的调用里，方法 `concept_fact` 靠子目标的前提 `A` 证出一条，之后在没有 `A` 的地方问同一个目标，不命中；`prove_subgoal` 的 `destruct_assms` 途中起的搜索不进外面的表；`with_premise` 一次拆前提的途中对同一个目标起的两次搜索各算各的。
14. 并行：几个任务同时问同一批目标，结果与读数每次相同（反复跑）。
15. `concept_fact_trace` 开着：不查不记，印出的东西与今天相同。
16. 缓存计划里钉着"一次调用之内的表"的用例（`calls`、`ticks` 的数，从表里取的子树）照新的行为重算。**其中结局变了的（证出与否、带的条件），重新钉住之前先报告作者。**

### 8.2 变异（每个单独装上，测试必须失败）

- 键：少比一样（`max_leaps`、`unconditional`；这次搜索的前提；closer 的种类；这次调用的 simpset 里的前提），各一个；键里放的是这次搜索自己的 `closing`；第 5 项放的是最外面的搜索的前提而不是这次调用的 simpset 里的前提；前提按包含比。
- 记：不记失败的结果；记了以异常结束的搜索；只看这次搜索自己放下的目标（不看它里面的搜索放下的）；只看这次搜索自己被深度拦下的一步；账只在里面的搜索正常交回时才并。
- 取：不核对放得下；不核对距离；不核对不相干；不付步数；不付用户规则的次数；按净增数判断付不付得起（应当按最高点）；付不起时照样取；命中时不并账。
- "碰过带条件的一步"在看搜索要不要条件之前就记上了（少命中，由第 9 条的记号数抓）。
- 惰性的值：`run` 不求；只求第一个成立的解法的 `rule`；在 `unless_untold` 之前求。
- 槽：`with_concept_cache` 退出时不放回；嵌套时沿用外面的表；`prove_subgoal` 只在它的搜索外面拿掉表（没有从 `destruct_assms` 起）；`with_premise` 不拿掉表。
- trace 开着时照样取。

### 8.3 调用方这一侧

- 没有 patch 的 Isabelle 上：`Auto_Sledgehammer` 与 Minilang 照常装载，适配就是恒等，现有的测试结果不变。
- 有 patch 并 import 了 `Concept` 时：一个带 concept 的目标上跑 `SIMP` 与 auto_sledgehammer 的 `fastforce` 分支，带包装与不带包装结果相同，带包装时搜索的次数更少。
  今天用户的 simp 不起任何搜索（实测 45 次运行 0 次），所以这一条要用一个替身 simproc，或等 concept B1 的 simproc `concept_fact`。
- `run_mepo_and_render`（导出的那个）量出的时间在有没有 patch、有没有 import `Concept` 时都不经过表：变异"存时间的入口用了带包装的变体"由一个比较两种入口搜索次数的测试抓。
- 前提还没查明：Minilang 能不能在 concept 那棵树上装载（那棵树的基是 `generic_mksimps`，不是 AoA 用的 `daily`）。实现的第一步先查。

## 9. 分工、次序、构建

- 次序：复审 → Pure 的 diff 交 concept A1（那棵树重建一次，约一刻钟，先通知别的 concept 会话）→ concept A1 实现 `concept_search.ML` 与测试，concept B1 改它的两处 → 本会话做 auto_sledgehammer 与 Minilang。
- 每一次 `isabelle build` 都要作者的命令或点名那棵树的授权。本会话现有的授权：2026-11-28 11:14「授权你在 concept 的树上构建」（给测量用的）。
- `CONCEPT_FACT_CACHE_PLAN.md` 仍由 concept A1 维护；本方案通过后它照此改写第 3 节。
- 若 concept B2 那边定了"消条件的化简里起的搜索算嵌套搜索"（4.2 末），实现前由 concept A1 告诉本会话，本会话核对本方案是否要动。

## 10. 已知的限制

- 只认写法相同的目标；写法不同而化简后相同的两次搜索各算各的。
- 前提不同的两处不共用；实测里"同一个目标、此前在更多的前提下失败过"占 23%，这一类不靠缓存，要靠 simproc 不去问（已告诉 concept B1）。
- 4.5 列的那些搜索不记，每次真的做；本包改 context 的两处（4.11）里起的搜索不共用。
- 极少数结果与今天不同（4.12）。
- 两次被包装的调用之间不共用（第 3 节第 13 条）。
- 普通的 Isar 方法没有包装：它里面每次调用各有自己的表，嵌套的搜索在那张表里共用。
- 时间上限、参数的名字、类型层缓存的那处例外，不在性质之内（4.9）。

## 11. 第二次评审（`wf_7d85b4d7-86a`）的意见在本版怎样了结

- C1（里面的搜索因外层放下的目标、被深度拦下的一步没有传到外面）：记与取用同一个判断；账边走边往外写（4.4、4.5）。
- C2（键没有管住消条件读的东西与 intro table 的 context 部分；本包改 context 时起的搜索进了共用的表）：键的第 4、5 项（4.3）；两处拿掉表（4.11）。"是否在 selector Simpset 里"不再是键的一项。
- C3（嵌套的搜索用的是外面的 `closing`）：键里放这次调用的 closer（4.3 第 4 项）。
- C4（两个步数的拆法与核对）：作者把规矩放宽了（第 3 节第 10 条），只有一个步数（4.4、4.7）。
- C5（"建定理只求第一个成立的解法的规则"是错的）：照实改（4.8）。
- C6（带着表量的时间成了不带表的重放的时限）：只包不存时间的入口（6.2）。
- C7（去掉旧表会改变极少数结果）：写明（4.12），作者确认（第 3 节第 5 条）。
- C8、C10：驳回。C10 连带的一句（"搜索自己的 context 不带表"的理由是借来的）：改成照实说（4.10）。
- C9（几个变异没有能抓住它的测试）：8.1 第 4、5、6、10 条，8.2。
- C11（"没有要作者定的"与提案矛盾）：各项都已由作者定（第 3 节第 10–12 条）。
- C12（"碰过带条件的一步"不准；起点起作用的地方说少了）：4.2 第 5 项、4.4。

## 12. 做到哪里

- 2026-11-29 06:19：第三版写成。还没有复审。
