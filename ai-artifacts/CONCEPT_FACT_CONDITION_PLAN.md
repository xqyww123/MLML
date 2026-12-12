# concept_fact：走一步时消掉规则的条件（方案）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_B_REASONING.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

**本文件的地位**：会话 concept B2 维护【作者 2026-11-27 05:45 UTC：「这个方案你来主导设计，让 concept A1 听你的」】。
本文件只写现行的设计、没有定的问题与作者的决定；一个决定改了，就改这里的那一句。
- 标着【作者 时刻】并带原话的是他定的。
- 标着【concept A1】【concept B1】的是那两个会话在他交给它们的范围里定的，或它们给的事实。
- 其余是本会话的设计。本会话或那两个会话定了、而他没有明说同意的，都列在第 8 节"要作者确认的"；他后来接受了的在同节"作者接受了的"。
- 现行设计的最后几处是 2026-11-29、2026-11-30 定的；代码到了哪一步只写在第 9 节。
- 2026-11-29 的方案评审（报告 `ai-artifacts/concept_condition_plan_review_2026-11-29.md`，不提交）找到的问题记在第 8 节第 5、7、8 项。
  它指出的文字修正里，concept B2 2026-11-30 15:59:34 UTC 列给作者的十处，他交给了本会话【15:59:49 UTC：「如果不需要跟我讨论的话我交给你了」】；
  这十处与其余不改设计的几处（计划的维护）2026-11-30 与 2026-12-01 做了。
  校对清单里标着 low 的几处小项没有做，列在 `ai-artifacts/concept_plans_proofread_2026-11-30/` 的 `final_batch_check.md` 与 `dec01_batch_check.md`（不提交）。

经过不在本文件里。作者的话按时间的记录、试过又放弃的做法的细节、实测的全部数据、按日期的进展，
都在记录文件 `ai-artifacts/CONCEPT_FACT_CONDITION_LOG.md`（本文件 2026-11-29 改写之前的全文，节号是它自己的；
记录文件不提交，同样的全文是 MLML 提交 `af3b9eaf` 里的本文件）。

术语只用已有的：
- concept fact、concept 前提、intro table、条目（intro table 的一项）、生效距离、不留条件的方案、selector Simpset、目标的 selector-normalized form（简作 form；此前写作"形式"）：
  定义在 `CONCEPT_FACT_SEARCH_PLAN.md` 第 0 节。
- 条件：一条规则的前提里不是 concept 前提的那些。
- 一步：搜索把一条规则用在一个目标上。simplifier 的步数是另一回事，一律写作"simplifier 的一步""simplifier 的步数"（4.5）。
- "消掉一个条件"：把这个条件证掉，证出的定理留给最后的证明用；它不再留给用户
  【说法是作者的，2026-11-27 05:41 UTC：「尝试消一下，如果能消除就不算带有条件了」】。
- condition solver：消一个条件用的 tactic；它是一次调用的参数 `closing` 的一格（4.1）。
- 一次调用：`concept_fact` 从外面被调用一次，即最外层的那次搜索连同它里面启动的一切。selector Simpset 自己的运行写作"selector Simpset 的一次运行"。
- simplifier 手里假设着的前提：搜索在 simplifier 的一次运行里面启动时，那次运行已经假设下来的前提（`Simplifier.assumed_prems`）。
  别的计划里把它写作"化简器手里假设着的前提"。
- 起作用的假设（对一个目标说）：搜索开始处已经假设下来的前提（simplifier 手里假设着的前提、证明目标自己的前提、声明实例时用户写的条件），
  加上通到这个目标的路上各层包着它的假设（如 `⋀i. i ∈ J ⟹ …` 的 `i ∈ J`）。
- 把一条前提告诉搜索：把它记成这次搜索里一条起作用的假设，不对它做 assumption destruction。
- 上下文的 fact：上下文按命题建了索引的 fact。
- 手上的 fact：上下文的 fact，与 assumption destruction 从它们拆出来的结果；不含 concept fact（concept fact 在 intro table 里）。
- 查找表：本包记着手上的 fact 的各种样子的那张表（4.3）。一条 fact 的"样子"专指它在查找表里的几种写法。
- 条件给用户看的写法：一个条件经 selector Simpset 化简之后、留给用户时的写法。
- 工作副本：一个会话还没有提交的那份代码。
- 会话的名字：会话 concept B 2026-11-27 05:22 UTC 分成两个：它自己之后写代码，现在叫 concept B1；它的 fork 写本文件，先叫 concept B discussion。
  2026-11-28 约 12:58 UTC 这个 fork 又分成两个：原来的 transcript 成了会话 relation entailment，新的 transcript 是本会话，叫 concept B2。

与别的文件的关系：
- 搜索的算法在 `CONCEPT_FACT_SEARCH_PLAN.md`（下称搜索计划，归 concept A1）；一次调用之内的表在 `CONCEPT_FACT_CACHE_PLAN.md`（concept A1）。
- 条件连同起作用的假设怎样成为子目标、搜索怎样认目标与共用解法：concept A1 的报告 `ai-artifacts/concept_wrapper_hypotheses_report_2026-11-29.md`；
  它与本文件合读的结果在 `ai-artifacts/concept_A_prototype/facts_probe/joint_reading.md`。
  两份都早于现行的做法（4.2）；与本文件不一致的地方以本文件为准。
- 起因在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.2。
- "把推理器扩展到任意的谓词与关系"2026-11-28 分到了 `RELATION_ENTAILMENT_SOLVER_PLAN.md`（会话 relation entailment），
  与 concept_fact 不再有关系，两边不共用类型【作者 2026-11-29 05:23:20 UTC：「relation entailment 的引擎已经要单独做了，跟我们的 concept_fact 没有一点关系了」】。
- **record extension 要取消**【作者 2026-11-29 在会话 concept 0 里，16:59:53 UTC：「我现在倾向于除了 concept 全部取消 extension」；
  17:06:18 UTC：「确认方向与第三节。我先睡了，请你继续，细节我明天敲定」】：除基础的 `concept` 之外，截断、more、`_scheme` 类型都去掉，major parent 变成一个视图。
  设计在 `ai-artifacts/CONCEPT_NO_EXTENSION_PLAN.md`（会话 concept 0 维护），细节他 2026-11-30 定。
  B 区的 reasoner 照那份设计的改写在 `ai-artifacts/CONCEPT_REASONER_NO_EXTENSION_PLAN.md`；assumption destruction 与激活在那里读，本文件讲的是消条件。
  本文件受它影响的只有一处：`concept_condition` 今天证的条件来自两种等式，沿来源走一步的截断等式与"整个视图由一个项给出"的等式
  （4.3 第 1 步、第 5 节的表）。他 2026-11-30 02:17:52 UTC 在会话 concept 0 里定了沿用整个结构的隐藏字段（「赞同沿用整个结构的隐藏字段」；
  那份设计原先的 5.3"每个 parent 节点存自己的隐藏字段"不做），所以 selector Simpset 里带条件的等式还是今天的那些，只是截断换成了视图【concept 0 的通知】。
  实例的 `rewrites` 等式也进 selector Simpset，可以带条件（C 区，还没有实现）【concept 0 2026-11-29 的更正】。
  所以这个过程留着。它不做带条件的改写，作者定了【2026-12-03 04:44:35 UTC，第 8 节"定了的一条"】；它在 selector Simpset 里的登记改成 solver（第 8 节第 6 项）。
- 依据的报告（都在 `ai-artifacts/`，都不提交）：`concept_condition_closing_discussion_2026-11-27.md`、`concept_closing_simproc_question_2026-11-28.md`、
  `concept_condition_solver_interface_2026-11-29.md`、`concept_facts_in_closing_2026-11-29.md`。
  最后一份的第 8 节第 1 项假定"证明目标的前提不是手上的 fact"；它对用户交给了包的本地 fact 不成立（本文件第 8 节第 7 项）。

---

## 1. 本质

一条规则用在一个目标上时，它的每个条件先试着证掉：条件连同它那里起作用的假设作为一个子目标交给 condition solver，证掉的不再算条件。
"这一步带不带条件"由"试过之后还剩不剩条件"决定，不再只看规则的陈述。
本包自己用的 solver 就是用户的 simplifier；手上的 fact 不是它的规则，只在它要证掉一个子目标的那一刻当作可以拿来合一的已知事实（4.2）。

消条件是设计的一部分，不是可有可无的优化：起因的例子靠它修好，不另记成已知的限制
【作者 2026-11-27 06:04 UTC：「然后按这个方案来，我就不反对继续惩罚 unsafe rule 了」。
他 05:13 UTC 的「可以作为一个优化但不能依赖」由此不再适用：他 07:42 UTC 把这一点交给本会话（「交给你自决了」），本会话定为不再适用】。

起因的例子：`fix G`、`assume "group G"`、`assume "⋀H. P G H ⟹ comm_group (sub.group G H)"`；simplifier 在前提 `P G H'` 之下问 `concept (sub.group G H')`。
- 不消条件时：经这条假设的那一步留下条件 `P G H'`，算带条件的一步；`sub.group` 自己的规则以生效距离 0 单独胜出，
  交回它的 `if` 条件，在 `P G H'` 之下证不出（`CONCEPT_FACT_ENTRY_PLAN.md` 3.2）；要求不留条件的搜索对这个目标交回"没有"。
- 消条件时：`P G H'` 是 simplifier 手里假设着的前提，所以是子目标的一条前提，条件被消掉，这是不留条件的一步；
  经它的方案不留条件，搜索提前结束、只取它，交回不带条件的 `concept (sub.group G H') ≡ True`。

## 2. 一次消条件做什么

一个条件连同它那里起作用的假设，作为一个普通的 Isabelle 子目标 `⋀参数. 假设₁ ⟹ … ⟹ 假设ₙ ⟹ 条件` 交给 condition solver；
solver 是作用在这个子目标上的一个 tactic，证掉了就是消掉了
【作者 2026-11-29 06:32:37 UTC 直接对 concept A1，对这个形状：「是的，我认为这是非常自然与简单的，这样不就解决了一切了吗？」】。

- 这个子目标就是该条件留给用户时用户会拿到的那一条。原则：用户会拿到什么，solver 就拿到什么。
  每个 solver 拿到的子目标是 HHF 范式，证出的定理再转回去【concept A1】。
- 证明目标自己的前提（`prove_subgoal` 处）是这个子目标的前提，由 solver 化简并使用
  【作者 2026-11-28 14:36:43 UTC：「子目标自己的前提肯定是要当场加的，并化简的」；他这句里的"子目标"是 `concept_fact` 作用的那个证明目标】；
  其中的 concept fact 照旧在入口处由 `destruct_assms` 拆开，放进这次调用的 intro table。声明实例时用户写的条件（`host_premise` 处）同样处理。
  【一条前提同时又是手上的 fact 时（用户 `using` 递进来的本地 fact），它先被自己的规则改写成 `True`，solver 用不上它：第 8 节第 7 项。
  这说的是已去掉的 fact 规则 `F ≡ True`（作者 2026-12-03 05:53:15 至 08:46:21 UTC 否了它、批了替代的做法，4.2）；现在没有这个毛病。】
- simplifier 手里假设着的前提一条不丢【作者 2026-11-28 11:00 UTC，否决"清空 simplifier 记的前提"：
  「那对条件的证明就完全用不上 these conditions 了，你不觉得会严重影响求解能力吗？会影响功能啊！你为何会向我提这种糟糕的建议？」】。
  它们是子目标的前提，线性算术的过程读得到：前提 `i < n`、条件 `i ≤ n` 消得掉。
- 搜索自己对条件什么都不做，连查也不查；它只看条件给用户看的写法是不是 `True`。
- 搜索按"目标的 selector-normalized form 连同起作用的假设"认一个目标（怎样共用解法在 concept A1 的报告 2.3、2.6）。
- 消条件的结果每次搜索记一份，键是（起作用的假设的条数，子目标）：同一个子目标，前几条前提算不算起作用的假设不同，`rewriting_and_lookup` 做的就不同。
  solver 给了定理的，这个子目标在这次搜索里再出现时都取用。
  没有给定理的（没消掉、到了上限、或里层的搜索放弃了）：那次运行里没有起搜索的，这次搜索里这个子目标再出现的地方都取用；
  起了搜索的，只在同一个情形下取用（距离、规则数、正在解的目标都相同），别的情形下重新交给 solver
  【"只在同一个情形下取用"：作者 2026-11-30 02:57:12 UTC 在 concept A1 的会话里，对"记录规则改严"：「按你建议来」；
  「赞同把"放弃"也记进消条件的结果记录」；细则在 `CONCEPT_FACT_CACHE_PLAN.md` 9.4。
  "没有起搜索的到处取用"：concept B2 2026-12-08 定（作者 11:23:15 UTC 交它裁定，`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.5），
  concept A1 实现，`contrib/concept` `41d86db`。此前"一次调用之内的表也没有变"那个条件随那张表并进缓存而去掉了（`6d8054d`，缓存方案 4.12）】。
- 消一个条件的这种运行里，solver 从不实例化条件里的 schematic 变量；变量在这次运行里是固定的，所以只有对变量的每个值都成立的条件消得掉【concept A1 的报告 2.4】。
  另有第二种运行，实例化规则留下的变量（在前提里、不在结论里的）：那些变量在那里不固定，由同一个 solver 给出值
  （`CONCEPT_FACT_CACHE_PLAN.md` 第 10 节；第 8 节第 3 项）。

**消条件在它那次搜索的那一层里跑**，本包放进 simpset 的东西一样也不删
【作者 2026-11-29 04:59:51 UTC，对"方向与次序：先写 simproc，同时改内核、做探针"与
"接受'一次消条件的时间由整次调用的上限管，不再只由 400 步管'"：「1. 同意 2. 接受」；
他 2026-11-28 15:51 UTC 问的就是这个方向：「为什么不能启用 the concept fact simproc？the concept_fact tactic 不是已经有防止重入的机制了吗？」】。
- solver 里启动的搜索（经 concept_fact 的 simproc、selector 的 simproc）是里层搜索，受现成的防重入机制管（上下文里的 `Around` 记录）。
- 不删的东西：各个 selector simproc、`concept_condition`、concept_fact 的 simproc、处理 simp 前提的 mksimps handler（名字 `concept`）。
- 另记一句他原则上同意的：消条件用的 simpset 里，把本包放进 extended_cong 的 simplifier 槽里的条目拿掉【作者 2026-11-28 14:48:26 UTC 在会话 relation entailment 里
  「道理上赞同，但实现上有多种方法，例如用一个 configuration option 等，具体如何实现我交给你了」】。本包还没有用那个槽（base 没有换到 extended cong），
  所以眼下没有对象；换 base、本包用上那个槽时照此做，并核它与上一行"一样也不删"是否冲突。
- 里层的搜索不看自己的 `closing`，跟最外层的那一次；最外层的那一次把它的 `closing` 留在一次调用共用的数据里（`Around`）【concept A1 提，concept B2 同意】。
- 在另一个搜索里面启动的搜索，起点（距离加规则数）已到 `concept_fact_max_search_distance` 的，不给方案就结束；这种失败不记进一次调用之内的那张表
  （`CONCEPT_FACT_CACHE_PLAN.md`；消条件的结果的记录是另一份，见第 2 节）
  【concept A1 定，作者 2026-11-29 05:55:15 UTC 交给它自决；写在搜索计划 3.1 与 4.3】。

**solver 假设下来的前提，在它下面的搜索开始之前就固定进 solver 的上下文并拆开**（assumption destruction）：
起作用的假设、条件自己的前提、条件里一个蕴含的前件都是。这与 `concept_fact` 入口处对证明目标的前提做的、用户的 `simp` 对它假设的前提做的一样
【作者 2026-11-29 在 concept B1 的会话里，11:32:45 UTC：「那为啥不在 concept_fact 搜索开始前就拆了，处理掉？」；
11:34:23 UTC：「这里就相当于之前的那个写法甲了是吗？我觉得可以的」「…这儿其实就是要写法甲的（固定 assumptions into the context）」】。
- 例：条件 `grp (nn G) ⟶ cgrp (center (kk G))` 要把 `grp (nn G)` 拆开才证得出；用户自己 `simp` 证得掉，消条件也就证得掉。
- 代价【concept B1 的探针】：每次假设下这样一条前提的消条件多约 0.4 毫秒。
- 例外：本包自己算 form 或样子的两处（selector Simpset 算一个 form；钩子算一条 fact 在查找表里化简后的样子，4.3）只把假设下来的前提告诉搜索，不拆。
  理由：form 是键，在哪里算都要一样，在一次 assumption destruction 的遍历里面算也一样；在那里拆会在遍历里面再起一次遍历。
  机制：类型层里一个标记（`Concept_Type.making_form`），算 form 或样子期间为真，mksimps handler 读它。一次消条件不动这个标记，所以从 selector Simpset 里面的搜索启动的消条件也只告诉、不拆。
  这个例外是 concept B1 定的；作者 2026-12-03 06:54:36 UTC 接受了（第 8 节"作者接受了的"）。

代价：
- 一次消条件的时间由整次调用的各个上限管，不再只由它自己的 simplifier 步数上限管【作者接受，上面】。
- 一次消条件可以启动里层的搜索，里层搜索的步又消条件、又可以启动搜索。嵌套的层数由深度上限管，次数由目标数的两个上限管（4.5）。
- 算术前提很多时一个消不掉的条件很慢，simplifier 的步数上限管不住；用户自己的 `simp` 在同样的前提下一样慢。不为它改 Pure。
  【实测，2026-11-28，把条件本身改写一次的做法上量的】40 条算术前提 30 至 115 毫秒，160 条 7 至 27 秒。
  【concept A1 的探针；作者 2026-12-12 08:58:21 UTC 在 B3 的会话里签收】`asm_full_simp_tac` 在前提多时涨得比线性快：160 条不相干的前提，什么都消不掉时 66 毫秒，条件正是其中一条时 2.4 秒；
  160 条等式 `f i = g i` 作前提时 30 秒。（条件正是一条前提时，现成的 solver 的第一步先把它消掉，4.2。）

## 3. 在搜索里：在哪里消，怎样算

- **走一步时**：搜索为一个目标造出它的各步的地方（`concept_search.ML` 的 `steps`）。
  对每条对得上的规则：它的 concept 前提照旧成为新目标；其余每个前提（条件）先试着消掉。
- 一步里碰到第一个消不掉的条件，后面的就不再试：内核只用"这一步留不留条件"，不用条件的个数【concept A1】。
  这样要求不留条件的搜索不必为每个条件都付一次尝试。
- **读结果时再消一遍**：对进入结果的方案，把每个条件给用户看的写法再试一次，连同走那一步时没试的条件。
  只对进入结果的方案做，内核不动【concept A1】。
  不这样做的话，走一步时消的是规则写的样子，而结果比的是给用户看的写法，会多出"或"。
- **连成"或"的条件**：结果里把几个并列的解法连成"或"的那种条件，在搜索有了结果之后也交给 solver 一次，
  照它给用户看的写法、带着搜索开始处的前提【concept A1 2026-11-29 定，依据第 2 节的原则】。
  例：两条规则各留 `P G` 与 `Q G`，用户写的前提是 `P G ∨ Q G`：两个条件各自消不掉，连成的 `P G ∨ Q G` 正是前提，消得掉。
- 给用户看的写法已经是 `True` 的条件不送去消；规则里字面上就是 `True` 的前提不算条件。
- **排序与提前结束**【concept A1 核过内核】：条件全被消掉的一步不加生效距离，也不算带条件的一步；它的分支与不留条件的分支排在一起；
  全由这样的步组成的方案一出来搜索就结束。还剩条件的一步照旧计一次。
- 条件只在读结果时才消掉的方案，搜索过程中是按"留条件"走的，不让队列提前结束；但收方案时会停：
  每收进一个方案（第一个，与每一个打平的）都把结果严格读一遍，读出来不留条件就停止再收
  【作者 2026-11-28 12:59:31 UTC 在 concept A1 的会话里，对"第一个方案不留条件时停止收集"：「赞同」；concept A1 把它用在每一次收进上】。
- 要求不留条件的搜索（`search_unconditional`）可以走条件全被消掉的步。
- 一条不安全的规则，条件全被消掉时不花生效距离，可以单独胜过一条留条件的安全规则：它是一个证明。
- **不再数用户规则**：`concept_fact_user_limit` 整个删除，连同两句"… after using conditional concept_intro rules N times"的提示
  【作者 2026-11-30 02:22:02 UTC 在 concept A1 的会话里：「按你建议来吧，交给你自决了。但如果要取消的话，要完全删除，而非设置了之后报错」；concept A1 定为取消】。
  管一次调用的工作量的是目标数的上限（4.5）。
- 搜索的结果依赖上下文里有哪些 fact、哪些假设起作用：同一个目标，上下文多一条 fact，选中的路线就可能不同。
  在同一个上下文里重放（`name_of` 印出的文字）得到同样的结果。
- 消掉的条件连同证出的定理留在 derivation 里，trace 用得上；怎样表示归搜索那一层（concept A1 的报告 2.5）。
- "碰到一模一样的条目就挡"可能少挡一点：证明里化简过的条目可能比 theory 里存的那份化得更开。记成已知的。
- 它取代的话：搜索计划 4.2「排序从不看条件的内容；一条规则算不算带条件，只看它的陈述」；作者 2026-11-20 14:49 赞同过的"搜索中别的分支上的条件不化简"；
  `CONCEPT_B_FACT_PLAN.md`、`CONCEPT_C_INSTANCE_PLAN.md`、`CONCEPT_OWN_TYPE_PLAN.md` 里各一句（位置在记录文件第 6 节）。

## 4. 用什么消

### 4.1 参数 `closing`

用什么消是一次调用的参数【作者 2026-11-28 08:44 UTC：「the 条件消除器要作为参数可配置」；与"是否允许输出条件""最大的生效距离"并列】，
用户可以任意配置【作者 2026-11-29 05:15:30 UTC：
「此外应当允许用户任意配置 the condition solver，我们之前讨论了那么久的基于 a weak simplifier 的做法也只是用户的选项之一」】。

`closing = {solver: Simplifier.solver, bound: int option}`。
- 每个调用点两格都明写，没有默认值
  【作者 2026-11-28 11:15 UTC：「默认值是什么？为什么这个参数有默认值？你是在说某种特定调用下的默认值吗？」】。
- 它是给调用搜索的 ML 代码的；Isar 层没有选 solver 的写法，也不加
  【已定：作者 2026-12-03 05:00:48 UTC：「“应当允许用户任意配置 the condition solver” 此处我说的是 ML 层用户。对于 Isar 用户，我们把各方面设置好。
  不需要 Isar 用户来决定 concept_fact_condition_solver／the concept_fact simproc 就是我说的一个用户。」】。
- 类型用 Isabelle 自己的 `Simplifier.solver`【作者 2026-11-29 06:12:18 UTC：「交给你自决了」；concept B2 定】；
  要用的 `solver_name`、`eq_solver` 经 generic_mksimps 导出。
- `bound` 是 simplifier 的步数上限（4.5）：给了就在 `Simp_Steps.limited` 之下跑；`NONE` 是不设。
- 不设配置项来关消条件【作者 2026-11-27 07:41 UTC：「建议第三档也直接启用，不需要用配置项关闭」；"第三档"是当时对"用 simplifier 化简条件"的叫法】。

现成提供的值，调用者写一个词就能用
【作者 2026-11-29 06:12:18 UTC：「…但你要为用户预先提供好。你要把原本的默认选项都提供好」；ML 的名字 concept A1 定】：
- `no_closing`：不消。
- `lookup_only`：只查（4.2 的第一步）。
- `rewriting_and_lookup`：2026-11-29 之前本包用的做法：查；查不到，把条件本身有上限地改写一次；再查。
  它要分得清子目标里哪几条前提是起作用的假设、哪几条是条件自己的：搜索经 solver 的上下文告诉现成的 solver"前几条前提是起作用的假设"，
  并把这次调用的 simpset 交给它（`CONCEPT_FACT_CACHE_PLAN.md` 9.4、9.7）。
  可以给一份 simpset，没给就用上下文的
  【作者 2026-11-28 10:23 UTC：「可以允许用户指定 which simpset，若为 NONE 则用 the contextual system 的」】。
  起作用的假设在那次改写里照原样是 simplifier 的前提。
- 这两个值比 2026-11-29 之前的做法强两处【concept A1 在它那一批的代码评审之后改的】：
  - "查"是 4.2 第一步的那个查。结论照原样查不到时，把子目标的一条前提当规则用，它自己的前提再由子目标的前提解决（Isabelle 的 `solve_tac`）；
    所以是合取等复合命题的条件、字面上就是一条起作用的假设时也消得掉。
    那条假设的前提的前提自己还带前提、再深也一样：照原样比的那一步（`literal_tac`）消得掉。它不做合一，每一步用掉一条前提，所以在任何深度都结束；
    "把一条前提当规则用"的深度（一条路径上两条）没有放宽【修到哪一步，作者 2026-11-30 02:46:43 UTC：「修复它很难吗？至于纠结修不修吗？交给你自决了」；
    concept A1 起初定为不修，2026-12-03 改为修；在它的工作拷贝 `ai-artifacts/concept_A_prototype/noext_search` 里，`Closing_Test.thy` 钉着，提交了的代码里没有】。
  - `rewriting_and_lookup` 对带 schematic 变量的条件也改写（变量在这次运行里固定，所以 `?j ≤ ?j` 消得掉）【作者 2026-11-30 08:21:31 UTC：「1. 认可」】。
- `simplifier`：4.2。本包的每个调用点都用它（第 5 节）。

### 4.2 现成的 solver `simplifier`，与手上的 fact

`simplifier`（trace 里的名字 `the simplifier`）在子目标上做两件事，两件的结果接成一个序列（不是"前一件有结果就不做后一件"）：
1. 查 fact：拿手上的东西去与写出来的条件合一。手上的东西是子目标的前提、simplifier 手里的前提、查找表里的 fact，各自拆出的部分。
   查的时候在逻辑连接词处把条件拆开（`∧`、`⟶`、`∀`、`∀x∈A`，`∨`、`∃`、`∃x∈A`），等式与否定的等式也反过来读一次；
   成立的假设拆出的带前提的部分当规则用，一条路径上至多两条。它不改写；它用合一，所以在实例化变量的运行里给出值，值只来自 fact。
   这是同一个 solver 里的第一步，不在这次调用的 simpset 里。
2. 跑 `asm_full_simp_tac`，即用户的 `simp` 做的事（前提之间互相化简，simpset 的 solver 收尾）。
   只在它自己的这一次化简里，查 fact 的那一步是化简收尾时最先试的 solver，作用在化简剩下的东西上；化简没有改动子目标时它不再动。
   simplifier 证一条条件改写规则的条件时没有它，所以 simplifier 怎样改写与没有它时完全一样。
运行先把条件在写出来的合取处拆开，合取支各自作子目标，先关第一个。

这一节的确切设计、各项的理由与实测在 `CONCEPT_FACT_CACHE_PLAN.md` 10.7，归 concept A1；已实现并提交（`contrib/concept` `68505d2`）。
提交之后的代码评审要的改动也已提交（`e9f068f`，第 9 节）。
【作者 2026-11-29 05:22:28 UTC，对"消条件的'化简'一环带上 solver，像 simp 证一条规则的条件那样证"：「我觉得可以…」。
查 fact 的这一步的加强：他 2026-12-01 07:24:58 UTC 在 concept A1 的会话里令一个 Opus 小组一口气定
（「…你 run an Opus agent team 看一下 the solver 还应该被怎样强化…一口气讨论强化一下」），设计以小组的两轮裁决为准
（他 12:29:17 UTC，同一会话：「你不能替代 agent team 决策，必须 resume the agent teams」）；
与实现相关的各项他 14:51:52 UTC 交 concept A1 自决（「这种与实现相关的不影响设计/需求的我交给你自决，最好 run Opus agent 讨论一下」）；
14:57:32 UTC 对"可否写进计划"（清单里点了本节与第 7 节的这两处）：「2. 允许」】
上面第 1 件里的四项（在哪些连接词处拆条件；等式反过来读一次；一条路径上至多两条规则；值只来自 fact）由 concept A1 在 14:51:52 那一句之下定，都照小组的裁决。
这四项不需要作者同意【他 2026-12-02 03:22:45 UTC 对 concept B2，对"这四项 concept A1 按他'与实现相关的交给你自决'归了自己定"：
「意思是不需要我同意，交给你自己定」】。
用 `asm_full` 是 concept A1 与 concept B2 两半合读时定的：`asm_lr` 下后来的假设不改写先前的前提（`P y ⟹ y = x ⟹ P x` 留着，concept A1 的探针量到）。

**手上的 fact 怎样参与。** 没有任何 fact 是改写规则。
手上的 fact（查找表里记着的各个样子，4.3）只在要证掉一个子目标的那一刻，当作可以拿来合一的已知事实，在下面两处。
【作者 2026-12-03 05:53:15、05:58:20 UTC 否了"fact 作规则 `F ≡ True`"（原话在第 8 节第 7 项）；06:40:16 UTC 把替代的做法交 concept B2 带一个 Opus 小组定；
concept B2 取小组的终稿（`ai-artifacts/concept_fact_rules_replacement_design_2026-12-03/final.md` 2.2，不提交）；
他看了量到的数之后 08:46:21 UTC：「好，按你建议来」】
- 本包的查（上面第 1 件），照旧：在写出来的条件上，与现成的 solver 自己的那一次化简剩下的东西上；simp 规则的条件上没有它。
- Isabelle 自己的 HOL unsafe solver（`Simpdata.unsafe_solver`：子目标是 `True`、是 `t = t`、或与 simplifier 的一条前提合一得上时证掉它）：
  在一次消条件里它每次运行的那一刻，查找表里的 fact 加进它那个上下文的 simplifier 的前提，排在 simplifier 手里已有的前提之后
  （`Simplifier.add_prems (Simplifier.prems_of ctxt @ Intro.lookup_table ctxt)`，放在清空了的 simpset 上；只跑这一遍）。
  simplifier 证一条带条件的 simp 规则的条件时调的就是它，所以这样的条件能由手上的 fact 证掉，规则留下的变量由合一实例化。
  先后：`using` 递进来的 fact 与起作用的假设在先，查找表里的 fact 在后，与包自己的查找一致
  【作者 2026-12-04 13:19:12 UTC：「批准 simp 手里的前提排在查找表的 fact 前面」。此前的设计原文把查找表的 fact 排在前面，2026-12-03 代码评审的 T1-1 查出：
  规则 `gh G h ⟹ hq h = hr G`、表里有 `gh G2 h`、用户 `using` 递进 `gh G1 h` 与 `P (hr G1)` 时，`?G` 被实例化成 `G2`，条件 `P (hq h)` 消不掉，
  而 Isabelle 自己的 simp 消得掉。concept A1 改了，已提交（`contrib/concept` `c4596d2`），两个测试钉着】。
- 别的都看不到这些 fact：改写、simproc、线性算术与序的 solver、用户自己装的 solver、本包会起搜索的 solver。
  只给这一个 solver 的理由：线性算术读它的 simplifier 的全部前提（给了它，表里 160 条序的 fact 时一次消条件十几秒，下面"没有取的"）；
  本包自己的 solver 起的搜索会把这些 fact 当成起作用的假设带进嵌套的搜索。
- 不加 Isabelle 的两条带条件的 `if` 规则 `if_P`、`if_not_P`（量到的代价超过小组事先定的条件，下面"量到的"）。
- 每次调用只有一份 simpset；上下文里系统的 simpset 不改，用户自己的 `simp` 看不到查找表。包不专门拿一条 fact 去化简另一条，不试两遍。
- 代码都在 `concept_search.ML`（归 concept A1）：新函数 `with_facts_in_hand`，改过的 `with_final_solver`；
  `fact_rule`、`fact_rules`、`fact_rule_for_tests` 与第二份 simpset 删掉。
  在 concept A1 的主拷贝里（`ai-artifacts/concept_A_prototype/noext_search/` 与 `noext_shown/`；这份代码 2026-12-04 随落地提交）【concept A1 2026-12-03 跑的】：
  它的 13 份测试 theory 全过，除了删掉的 `rule_case` 那几项之外钉住的结果没有变；30 个例子与测量用的拷贝逐例相同（消掉 23 个）。

得到的：
- 用户 `using` 递进来、同时又在手上的 fact 不再被抹掉：`using lt`（`lt: 1 < n`）、条件 `0 < n`，前提留着，算术从它证掉。
- 手上的 fact 证掉 simp 规则的条件（`m_closed`：规则 `x ∈ carrier G ⟹ y ∈ carrier G ⟹ x ⊗ y ∈ carrier G`，手上 `a ∈ carrier G`、`b ∈ carrier G`）。
- 规则留下的变量得到值（`img`：规则 `gh ?G ?H ?h ⟹ sb ?I ?G ⟹ sb (?h ` ?I) ?H`，手上 `gh G H hh` 与 `sb hI G`，条件 `sb (hh ` hI) H`）。fact 作规则时做不到。
- 一次消条件的时间不随手上 fact 的条数长（下面"量到的"）；作者 2026-11-29 08:36:02 UTC 接受的那条性质因此是量过成立的。

丢的（fact 作规则时消得掉的）：一条只在手上、没有 `using` 的 fact，要在命题里面起作用的地方。
用户的办法是把它 `using` 进来：它成为目标的前提，simp 把前提当规则用。
- `if` 的条件：手上 `x ∈ A`、`P (f x)`，条件 `P (if x ∈ A then f x else g x)`；`restrict` 同类。
- simp 规则的条件里析取的一支：手上 `a ∈ A`，规则的条件 `x ∈ A ∪ B`，化简成 `a ∈ A ∨ a ∈ B`，不是字面上的一条 fact。
- 【作者 2026-12-12 08:58:21 UTC 在 B3 的会话里签收】一条带条件的规则触发之后，把条件改写得离开了 fact 记着的样子（终稿 2.3 的 W2：`img` 那种实例化的代价）。

后果（与 fact 作规则时相同的）：
- 手上的等式不改写别的项：`n = 2 * k` 在手上、条件 `even n` 消不掉；用户要它改写就把它声明成 `[simp]`，或 `using` 它。
- 只在手上的算术与序的 fact 不交给算术过程：手上 `1 < n`、条件 `0 < n` 消不掉；把它 `using` 进来就消得掉。
  【这两条作者 2026-11-29 08:36:02 UTC 接受：「1. 接受／2. 接受」。他接受第二条时面前的说法"`using` 的 fact 算术读得到"，fact 作规则时不成立，现在成立。】
- 结果随语句的先后变：样子是 fact 进来时算的（4.3"性质"）【作者 2026-12-03 06:54:36 UTC 接受，第 8 节"作者接受了的"】。

量到的【concept A1 2026-12-03，它的拷贝在 `ai-artifacts/concept_A_prototype/`：`noext_cmpA`（fact 作规则）、`noext_factfinal`（这个做法）、
`noext_factfinal_if`（再加两条 `if` 规则）、`noext_factD1`（作者 07:35:02 UTC 的想法）；
它的原话存在 `ai-artifacts/concept_using_fact_erased_design_2026-12-03/measurements_by_concept_A1.md`；都不提交】：
- 30 个例子里消掉的：fact 作规则 21，这个做法 23，加 `if` 规则 25，作者的想法 23。另外 8 个输入：5、4、5、6（末一个是它推的，没有跑）。
- 它的搜索的 13 份测试 theory 在这个做法下全过，钉住的结果没有变。
- 一次消条件，表里 10 至 640 条 fact：这个做法 0 至 1 毫秒；fact 作规则与作者的想法 160 条以内 0 至 2 毫秒，640 条 3 至 7 毫秒（每次调用为每条 fact 造一条规则）。
- 总耗时（各四次 `threads=1` 的构建）：30 个例子 45.0、53.8、47.3 毫秒（fact 作规则、这个做法、作者的想法），同一种的四次之间差到四分之一，分不出先后；
  单次消条件的十几种情形里三者都在波动之内，只有"8 条起作用的假设之下"一行作者的想法只要五分之一（它不化简假设）。
- 两条 `if` 规则，量的是条件不是 fact 的 `if`：嵌套的 1.0 至 1.15 倍；并排的约 1.6 倍（4 个并排 54 对 94 毫秒，8 个 1.3 对 2.2 秒）。
  小组事先定的条件是并排的不超过约 1.3 倍。

没有取的：
- 作者 2026-12-03 07:35:02 UTC 的想法【「或者我们可以改进一下现在的做法，令 the rule 只作用于 conclusion 而非 condition/premise 之类／总之思路有很多的」】：
  留着 `F ≡ True`，只让它作用于结论。simplifier 里一条规则分不出自己在改写前提还是结论，所以它的写法是消条件时完全不动子目标的前提（`asm_simp_tac`）。
  它丢的是要先化简才用得上的前提（`using` 递进来 `x ∈ A ∩ B`、条件 `x ∈ A`），出在前提原样交进来的地方：方法 `concept_fact` 加 `using`，与规则的前提自己带的假设；
  用户的 simp 自己假设过的前提不丢（这半句是 concept A1 推的）。按例子数它不输。另一种写法是分两遍，属于下面他否了的那一类。
- 查找表里的 fact 全作这次调用的 simplifier 的前提：表里 10、40、160 条序的 fact 时，一次消条件 6、59、9899 毫秒（消掉）与 8、170、15169 毫秒（消不掉）。
- 留着 fact 规则、在它的后果上修（搜索的每个入口先把目标的前提假设下来）
  【作者 2026-12-03 05:55:46 UTC：「纯粹胡闹。纯粹是擦屁股。这种糟糕的方案为什么会被呈现上来？严厉批评！」】。

### 4.3 查找表：fact 进来时记下它的各种样子

钩子上的函数（`Proof_Context.Indexed_Facts` 上登记的那个，归 concept B1）每收下一条 fact，当场做，不惰性
【作者 2026-11-27 08:56、09:01 UTC；09:20:01 UTC 在给他的几个选项里选「钩子上立刻化简」】：
1. 用 selector Simpset 改写它。`Concept_Type.may_rewrite` 是闸：项里没有 selector Simpset 管得着的头时不花钱。
   到上限时这条 fact 照原样往下走。这次改写自己可能启动一次搜索（截断等式的条件 `concept t`）；他选"立刻"时知道这一点。
2. 再在系统的 simpset 里化简一次：钩子运行那一刻上下文里的那一份（在 selector Simpset 的一次运行里面时，是那次运行换下的那一份），
   simplifier 的步数上限同消条件的（4.5）。撞到上限的 fact 只按化简之前的样子进表。
   这一份由准备消条件的 simpset 的同一个函数准备（`Concept_Type.closing_simpset`），所以里面本包的东西同样不删，深度同样从 0 开始（4.4）；
   这次化简里 mksimps handler 只告诉、不拆（第 2 节）。
3. 进表：原样、selector Simpset 改写后的样子、后者化简后的样子，各自与前面的不同才记
   【作者 2026-11-28 04:04 UTC：「一条 fact 被 selector Simpset 改写了的话，改写前的原样要也进表」】。
   - 是合取的拆成各支分别进，带合取的整句不另外进；化简成 `True` 的不进
     【作者 2026-11-27 09:01 UTC：「赞同fact 是合取时拆成各支分别进表；化简成 True 的不进」】。
   - 头上 HOL 的全称量词也打开，被量化的变量成为查找表那一项的 schematic 变量【作者 2026-11-28 12:54 UTC：「批准拆」】：
     fact `∀i. finite (K i)` 这样才消得掉 `finite (K a)`。
   - 进表出错时不印任何东西，原样照进【作者同一条：「建议直接静默丢弃不报错」「建议原样还是可以进表的？」】。
     两步各自一层保护：化简出错时留原样与 selector Simpset 改写后的【作者 2026-11-28 13:06:01 UTC：「好的，那么赞同保留第一次的结果」】；
     selector Simpset 出错时留原样与原样化简后的。中断从不拦。

哪些进，哪些不进：
- 表是本包自己的，放在证明上下文里，不当成 Isabelle 的 fact 再记一遍【作者 2026-11-27 09:01 UTC：「赞同」】。
- **concept fact 一律不进**（它们在 intro table）；按每一部分判，`grp G ∧ x ∈ A` 的 `x ∈ A` 照进。
  - assumption destruction 拆出来的 concept fact 不进【作者 2026-11-28 13:17:10 UTC：「赞同建议的例外：激活拆出来的 concept fact 不进查找表」；
    14:40:04 UTC 对"extraction rule 取出的 concept fact 也不进"：「这个随你便了，但我觉得统一 concept fact 进查找表其实也无所谓；你看怎样更好就怎样来吧」】。
  - 钩子交来的 concept fact 也不进：concept B1 据他这一句把规矩定成没有例外；作者 2026-12-03 06:54:36 UTC 接受了（第 8 节"作者接受了的"）。
    它的理由：一条没有例外的规矩（concept fact 在 intro table，别的在查找表）；条件从来不是 concept fact，所以查不到也不损失；每条 concept fact 省一次化简。
- 带元层前提的 fact 不进【作者 2026-11-28 13:12 UTC：「同意不进」】。
- assumption destruction 从钩子交来的 fact 里拆出来的结果也进，concept fact 与带前提的产物除外
  【作者 2026-11-28 13:12:06 UTC 提：「建议每次拆出来的结果都进表，包括最初的 statement，你觉得如何？」；13:17:10 UTC 连同上面的例外定下】。
  只在钩子上做，theory 层的内部遍历不做。
- 同一批 fact 等全部拆完之后才进表，这样 selector Simpset 改写每一条时整批的 concept fact 都已知道；拆出来的结果也在同样晚的时刻进【concept B1】。
- 一条 fact 再次到钩子时，各部分都已在表里的什么都不做（之后新声明的 simp 规则不让旧 fact 长出新样子）。
  对合取与全称量词，"已在表里"读作"它原样的每一部分都在表里"【作者 2026-11-28 14:40:04 UTC：「接受」】。
  代价：一条新的合取、各支都已在表里时，不再作为整体去化简。
- **哪些 fact 到得了这张表，看选项 `auto_concept_extraction`；它 2026-11-30 起默认关**
  【作者 2026-11-30 15:16:15 UTC 直接对 concept B1；原话与细则在 `CONCEPT_FACT_ENTRY_PLAN.md` 1.3】。
  - 开着：本节上面写的，钩子每收下一条 fact 当场做。
  - 关着：进上下文的 fact 不进表，证明体里 `have`、`obtain` 的结果也不进。进表的只有交给包的：标了 `[extract_concepts]` 或 `[concept_intro]` 的 fact，
    与代码用 `extract_concepts` 交来的（Minilang 在得到 fact 的命令之后这样做）。拆与进表一起做【作者 2026-11-28 04:19 UTC 对当时的 `concept_extract`：「赞同做法一」】。
  - 所以选项关着的手写 Isar 里，4.2 的"手上的 fact"只有交给了包的那些；没有交的 fact 证不掉条件，要用就 `using` 它（它成为证明目标的前提，第 2 节），或标上 attribute。
    【这是 concept B2 由他的决定推出的后果，没有单独对他说过；起因的例子（第 1 节）在默认设置下也要先把那条假设交给包。】
- 不经过钩子、所以不在表里的：simplifier 手里假设着的前提、证明目标自己的前提、声明实例时用户写的条件
  （三样都是子目标的前提，第 2 节；后两样在入口处照旧被拆开；用户 `using` 递进来的本地 fact 是证明目标的前提，同时又在表里，第 8 节第 7 项）；
  theory 里的定理（只有 `[concept_intro]` 才进 intro table）；普通 Isabelle locale 的假设与 locale 里的其他 lemma。
- 普通 Isabelle locale 的假设不做来源，不为它改 Pure
  【作者 2026-11-28 14:42 UTC 直接对 concept B1：「等一下，为什么我们要讨论 locale 的问题，我们的 concept 系统不就是旨在完全替代 locale 吗？」；
  14:42:48 UTC 对"把'locale 的假设'从来源里拿掉"：「可以」】。在普通 locale 里用户要用哪条假设就在证明里点到它。
  concept 自己的上下文里那条假设（`mon S`）是按陈述里的 fact 放进去的，经过钩子、被拆。
- 唯一的例外：一条带前提的条目，在把它的结论化成它的 selector-normalized form 的那一次运行里，它的每条前提是 simplifier 手里假设着的前提，也临时进那一次运行的上下文的查找表；
  前提里的 concept fact 只告诉搜索；那里什么都不拆；运行结束就都没有
  【作者 2026-11-28 13:17:10 UTC：「建议 P G H 临时进查找表」；函数 `hold_premises`，concept B1】。
  - 做的先后是一条规矩：先把前提里的 concept fact 告诉搜索，再把各条前提设成 simplifier 手里假设着的前提，最后进查找表
    【concept B1 2026-12-01；它的测试连同一个变异钉住了：假设着 `grp H ∧ y ∈ core H` 时，查找表里要留下 `y ∈ mon.carrier (center H)`】。
  - 在 selector Simpset 的一次运行里面，这些样子是用那次运行换下的那一份 simpset 做的（上面第 2 步）。
    这只在一处看得出来：一次消条件的步数不够把假设着的前提重新化简一遍的时候。
    原因：起作用的假设在 solver 的子目标里，solver 自己会化简它们；查找表里的样子省下的正是这些步
    【concept B1 实测：前提 `x ∈ B ∩ UNIV`、规则 `x ∈ A ⟹ grp (gs x A)`；`concept_fact_condition_solver_step_limit` 是 1 或 2 时那次运行留下 `core (gs x B)`，
    而为这条前提记下的那一项里是 `mon.carrier (center (gs x B))`；是 3 时那次运行自己就改写了。测试在它的 `Fact_Test.thy` 里，不把这几个数写死】。
  - 做一条假设着的前提的样子时，这条前提本身是 simplifier 手里的前提。会读这些前提的过程（线性算术：`Suc 0 ≤ n`、`n ≠ 0`）因此把它在上下文的 simpset 下的样子化成 `True`；
    `True` 不进表，所以进表的只有它的原样。这不是毛病：条件仍由 solver 从起作用的假设消掉【concept B1 与 concept A1 商定的说法】。

性质：
- 用的是 fact 被记下那一刻的 simpset。之后新声明的 simp 规则不回头重算旧 fact 的样子；对不上时只是消不掉，不出错。结果只由证明文本决定。
  例：先 `assume a: "{x} ⊆ A"`，再 `note foo [simp]`，再 `by concept_fact`：`a` 化简后的样子里没有 `foo` 的作用，条件则按调用那一刻的 simpset 化简。
- 一条 fact 的样子受先来的 fact 影响：selector Simpset 改写它时用的是那一刻已知的 concept fact，它化简时启动的搜索也读得到已经在表里的 fact。
  所以分开写的两句的先后会改变表里的样子：先写 `{x} ⊆ core H`、后写 `grp H` 时，前一条的样子停在"还不知道 `grp H`"的写法上【concept B1 实测】。
  两条写在同一个 `assume` 里时，整批的 concept fact 在改写每一条之前都已知道（上面"同一批"）；但靠后的仍看得见靠前的，先后的影响没有全消
  （第 8 节"作者接受了的"）。
- 一次调用里面没有 fact 被记下（类型层、搜索、simplifier、本包的代码都不调 `note_thmss` 一类的函数），
  所以一次调用用到的表就是最外层那一刻上下文里的表（一条带前提的条目化成 form 的那次运行除外：它自己的前提临时进那次运行的表，4.3 末）。
- 同一条 fact 会不止一次到钩子：`have … if` 的前提在同一个上下文里来两次；一个证明块的结果在块里来一次、块外又来一次。
- 钩子上的 assumption destruction 与化简都在保护里跑：一条 fact 出错不传给用户的证明。
  （进表出错什么都不印；assumption destruction 出错在开着 `concept_extraction_trace` 时印。）
- 已知的限制【作者 2026-11-28 14:40:04 UTC，对"记进计划、不处理"：「接受」】：标了 `[simp]` 的等式 fact 没有化简后的样子
  （attribute 在钩子之前跑，它自己的规则把它化成 `True`；`assume e [simp]: "a + c = b + c"` 给不出 `a = b`）；不是等式的 fact 不受影响。
- 代价：每条经钩子的 fact 都付一次化简，不管这个证明用不用 `concept_fact`。
  【concept B1 实测，它的三套测试】进表的 fact 中位数 140 微秒、九成以内 328 微秒；撞到 simplifier 步数上限的约 6 毫秒；已在表里的中位数 5 微秒。
- 开着 `simp_trace` 时钩子上的化简会印它的 trace。

### 4.4 用哪一份 simpset

- 系统的 simpset：最外层的调用那一刻上下文里声明的那一份（规则、simproc、congruence rule、solver）；手上的 fact 不加进它的规则（4.2）
  【作者 2026-11-27 09:01 UTC：「赞同系统的 simpset」；他的理由，07:46 UTC：
  「我认为用系统 simplifier 的好处是，用户可以直接在证明中声明 local simp rule 就能直接强化 the concept_fact」】。
  库里现成的 `[simp]` 规则与证明里的 `note foo [simp]` 立刻起作用。
- `by concept_fact` 的证明像 `by simp` 的证明一样随 simp 规则的增减而变【作者 2026-11-27 07:48 UTC，对"结果随用户的 simp 声明变"：「我认为这是好事？」】。
- 整次调用同一份：最外层的调用把这一份留下，里面嵌套的搜索消条件时都用它，不用自己上下文里的那一份（那一份可能是 selector Simpset）
  【作者 2026-11-27 07:48 UTC，对"嵌套的搜索拿到的就是 selector Simpset 本身"：「可以改成系统的吗？」】。
- 最外层的搜索本身由 selector Simpset 的一次运行启动时（类型层在任何搜索之外改写一个项），用的是启动那次运行的上下文的那一份：
  `put_selector_simpset` 把它换下的那一份留着（`Concept_Type.replaced_simpset`）。
- theory 层的内部调用（`concept_instance` 判断宿主前提、登记与导入时存进 theory 的条目）用声明那一刻 theory 的 simpset
  【作者 2026-11-28 11:15 UTC：「点头」】。
  后果：某条 lemma 在声明之前有没有标 `[simp]`，可能使实例的规则长得不一样；同样的 theory 文本得出同样的规则。
- 消条件从 simplifier 的深度 0 开始（`Simplifier.reset_simp_depth`，经 generic_mksimps 导出）
  【concept A1 2026-11-28 定；作者 12:59:31 UTC 交给它自决：「你自决吧，但一定要深思，如有需要 run Opus agents」】。
  依据：`simp_depth_limit` 只在带条件的规则处查，超了那条规则被不出声地跳过；有的证明把它调低（`HOL/Library/Tree.thy:327` 用 `using [[simp_depth_limit=1]]`），
  那里从 auto 里面启动的消条件一条带条件的规则都不会试。管住嵌套的是里层搜索入口处的距离上限（第 2 节）。

### 4.5 simplifier 的步数：数法与上限

上限按 simplifier 的步数（`Simp_Steps`，在基础 feature `generic_mksimps` 里），不用时间
【作者 2026-11-27 05:49 UTC：「好的，那就不设超时，限制步长如何？1000 步？」】。

**simplifier 的一步 = simplifier 对项做的一次改动**：一条规则的实例真的用上了，或一条 congruence rule、一个 congproc 改动了项。
- 全系统只有这一种数法【作者 2026-11-27 09:06 UTC：「你先把这个步数改一下，改成实际发生作用的步数。现在就改，改完启 code 评审」；
  09:20:01 UTC 在给他的几个选项里选「改计数器本身」】。
- congruence rule 或 congproc 改动了项也算一步【作者 2026-11-28 03:58:06 UTC 在 concept A1 的会话里，在给他的选项里选「也数」】。
  后果：一次平常的 congruence rule 的应用（两边头相同）在它前提里的改写之外再算一步。
- simproc 给出改写算 1 步，没给出不算，不加权重【作者 2026-11-28 11:27 UTC：「simproc 赞同维持现状，给出改写算 1 步」】。
  系统的 simpset 里 simproc 的调用占全部尝试的九成上下，几乎全都什么也不给出。要限制某个贵的 simproc，用户可以 `simproc del`，对消条件立刻生效。
- 不算的：什么都没改的尝试、一次运行的开始、β 步。
- 数的位置【concept A1】：`raw_simplifier.ML` 的 `rewritec` 里 `rews` 交回改写的地方，与 `congc` 交回"有改动"的地方。

这种数法管得住"改写不停"，管不住下面几种运行；记成已知的限制【他选这种数法时，选项里写了"一直在试却没有一次起作用的不再受上限管"】：
1. 带条件的规则，条件证不出，层层往下试：每次失败不计步，链只被 `simp_depth_limit`（默认 40）截断；
   每层有两条对得上的带条件的规则时，尝试的次数可随深度指数增长。
2. 贵而失败的过程，每个对得上的位置调一次：次数有限，时间不受计数器管。一次什么都没找到的搜索就是这种（它有自己的上限）。
3. 子目标什么都没变的 looper；不返回的 ML 过程。发行版也一样。

两个上限都是用户可设的配置项
【作者 2026-11-29 10:33:12 UTC：「可以。建议命名：concept_fact_conditio_solver_step_limit, concept_selector_simp_step_limit」；
他写的是 `conditio`，concept B2 按 `condition` 拼，对他说了】：
- `concept_selector_simp_step_limit`，默认 150：selector Simpset 的一次运行【作者 2026-11-28 04:04 UTC：「selector Simpset 的上限要留，但降低到 150」】。
  【concept A1 实测，它两套测试的四千多次运行】没有一次接近 150，最大 9；撞到上限的只有不停改写的那些。
- `concept_fact_condition_solver_step_limit`，默认 400：本包那些设上限的调用点填进 `closing` 的 `bound` 的数（第 5 节），
  钩子上每条 fact 的那次化简用同一个数【作者 2026-11-28 10:23 UTC：「赞同 400」】。
  【实测，Main 的 simpset】平常的与中等大小的条件都过得去（到 `{十个} ⊆ {二十个}` 的 306 步）；
  150 会截掉 `distinct [1..8]`（208）、`{八个} ⊆ {十二个}`（173）；1000 撞上限要 1.4 至 132 毫秒，太慢；400 撞上限 0.63 至 25.7 毫秒。
- 用户的 simpset 里的 `concept_fact`（2026-12-03 起是 solver，此前是 simproc）这个调用点不设自己的步数上限（4.6）；它的步数记在哪里，见本节末"不带自己上限的消条件"。

**目标数的两个上限**管一次调用的工作量【方向，作者 2026-11-29 11:19:19 UTC：「先设计这个上限（代码评审一结束就起设计小组）」；
名字、默认值与文案，2026-11-30 02:22:02 UTC 在 concept A1 的会话里：「同意两个新选项的名字／同意两个默认值」，对"被停时的告知方式与文案"：「可以」；
设计与实现归 concept A1，细则在 `CONCEPT_FACT_CACHE_PLAN.md` 9.8】：
- `concept_fact_goal_limit`，默认 10000：一次调用告诉内核的目标数。到了上限，最外面的搜索停下：已有走完的方案就交回它并发 warning，没有就以"被上限停下"失败。
- `concept_fact_condition_solver_goal_limit`，默认 1000：一次消条件里面告诉内核的目标数。到了上限，这个条件留着不消，搜索接着走；它与撞到步数上限是同一回事。
- 一个目标第一次被告诉内核时数一个，数在给它定 selector-normalized form 之前；一次消条件里面的搜索告诉的目标，也记在外面各层与整次调用的计数上
  【作者 2026-11-30 02:57:12 UTC，对"在'给目标定形式'处计数；深度上限保持 100；队列次序不变"：「按你建议来」】。
- 数掉的不放回：一次没有交回结果的化简或消条件，它数掉的目标不退【作者 2026-11-30 02:46:43 UTC：「同意额度不放回」】。
- 深度上限 `concept_fact_max_search_distance` 仍是 100，里层搜索在入口的检查（第 2 节）与队列的次序都不变。
- concept_fact 的 simproc 那个调用点没有自己的步数上限，但这两个上限照样管着它。
- 为什么数目标、不让各处的 simplifier 步数共用一个计数【concept A1 实测】：嵌套的搜索那条链上每次尝试都失败，一步都不计，共用的步数是 0。

**一次带自己上限的消条件，它的 simplifier 步数只记在它自己的上限上，不记在任何别的计数器上**【作者 2026-11-28 14:33:39 UTC 在 concept A1 的会话里：「赞成放宽」；
他定这一句时每次消条件都带上限】：
不记在 selector Simpset 的任何一次运行上，也不记在本包之外的代码开着的计数器上。钩子上对一条 fact 的化简同样如此。
- 后果：这样的消条件从不抛出"超了"；到上限就把条件留着。
- 为什么：里层的搜索多半是在 selector Simpset 的一次运行里启动的（另一条路是消条件里的 concept_fact 的 simproc），那次运行的上限是 150；
  若里层的消条件也记在那 150 上，一个要 150 步以上的条件或一条不停的用户 `[simp]` 规则就不是把条件留着，而是把整次运行结束掉。
- 对他说过的代价：本包之外的代码套在一个 tactic 外面的上限数不到消条件的步数（今天没有人设这样的上限）。

**不带自己上限的消条件（本包里只有用户的 simpset 里的 `concept_fact` 那个调用点；下面写"simproc"的地方，2026-12-03 起是 solver），它的 simplifier 步数记在它所在的那次化简的计数器上**
【concept B1 定，2026-11-30，在作者 10:15:12 UTC 的委托之下（原话在第 8 节第 5 项）；
裁决 `ai-artifacts/concept_step_bound_discussion_2026-11-30/ruling.md`；已提交，`contrib/concept` `7230937`；它报给了他，他没有答，可以推翻】。
- 它自己不开计数器，也不拿走已经开着的；它的每一步都是它所在的那次化简的一步。把子目标化成 HHF 范式的那几步也算在这次运行里。
- 它去掉的缺陷：此前这样的消条件哪里都不记。钩子化简一条 fact（上限 400）时，simproc 启动的搜索消条件的步数没有东西管，
  "一条 fact 进上下文"这一步可能不结束（第 8 节第 5 项）。现在这些步数记在钩子的 400 上。
- 它偏离上面 14:33:39 那一句的地方：那句的后果"消条件从不抛出'超了'"对不带自己上限的消条件不再成立。两条代价【裁决第 6 节；都是推出来的，没有跑】：
  - 钩子上：一个试过的条件用光了 400 步，这条 fact 的那次化简就结束，整条 fact 只按原样进表。
    例：`st_rec` 是 simp 规则时，`assume "x ∈ A ∩ B ∧ (cgrp (wl G) ⟶ Q)"` 只按原样进表；没有这个 simproc 的代码进的是 `x ∈ A` 与 `x ∈ B`。
  - 用户的 `simp` 里：selector Simpset 的一次运行里面启动的搜索，消条件只有那次运行的 150 步里剩下的；`by concept_fact` 给同一个条件单独的 400 步。
    换来的：一个不停的里层条件现在结束那次运行，不再让 `simp` 挂住。
- 没有取的另一种：这个调用点处处用本包的上限（400）。那样 14:33:39 那句没有例外，钩子上一个长的条件只是留着、这条 fact 的其余部分照样有化简后的样子；
  但它放弃他 2026-11-29 05:14:31 UTC 的"配置成跟外部的 simplifier 一模一样"，用户的 `simp` 经这个 simproc 不再证得出要 400 步以上的条件。
- Pure 里还有一步：计数的那一层去掉"拿走所有计数器"这个操作（`uncounted`），换成两个"只在自己的上限上跑"的操作；这样这个缺陷就写不出来。
  它要重建。**重建他批了**【作者 2026-12-03 10:19:54 UTC，对"现在下令重建，还是等下一次重建顺带做"：「批准。最好在 cslh19 上做，本机上也可以」】。
  做了，提交并推送了【concept B1 2026-12-03，作者在它的会话里批的；concept 的树 `5109447`（`src/Pure/simp_steps.ML`），`contrib/concept` `68389cc`】：Pure 与 HOL 重建过；
  在它上面 concept B1 的八套测试、concept A1 的两个会话（各 13 份 theory，预期没有变）、提交了的 `Concept` 会话连同 `contrib/concept` 里调 `uncounted` 的四处改动都过了。
  还差 `generic_mksimps` 的树（`simp_steps.ML` 归它，同一处改动连同它的测试与 README）。各处的提交由 concept B1 自己向作者请求。
  【`generic_mksimps` 那一处他事先批了（2026-12-03 13:10:43 UTC），已提交（`6bacb44`）。】

### 4.6 concept_fact 的 simproc

每个 concept 的谓词上一个，放在 theory 的 simpset 里（基础 concept 的在 theory 的 setup 时放，其余的在各自声明时放）；
用户的 `simp` 与消条件用的是同一个。它在 simplifier 交来的上下文里做一次要求不留条件的搜索。
- 它只在搜索不留条件时交回 `C t ≡ True`
  【作者 2026-11-29 06:05:24 UTC：「交给你自决了」；concept B2 定为采纳他 05:14:31 UTC 自己提的：「…若这样的话，那的确是可以只在 C t ≡ True 时才返回了」】。
  这取代搜索计划 4.4 里"交回带条件的改写"。
- 它这个调用点的 `closing` 是 `simplifier`，不设 simplifier 的步数上限
  【同上；他 05:14:31 UTC：「但在 concept simproc 这里，我感觉可以配置成跟外部的 simplifier 一模一样，甚至都没有 the step limit，你觉得如何？」】。
  不设上限的代价【对他说过】：搜索试的条件比最后用上的多，用户的 simpset 在其中一个上不停，他的 `simp` 就不停。
  目标数的两个上限照样管着这次搜索（4.5）。
  不设自己的上限不等于没有东西管：它的步数记在它所在的那次化简的计数器上（4.5 末；concept B1 2026-11-30 定，起因在第 8 节第 5 项）。
  在用户自己的 `simp` 里，最外层没有这样的计数器开着，所以那里仍然没有步数上限；
  例外是那次 `simp` 里面 selector Simpset 的一次运行里启动的搜索，它消条件的步数记在那次运行的 150 步上。在钩子对一条 fact 的化简里，记在那 400 步上。
  后果：用户的 `simp` 经这个 simproc 消得掉的条件，`by concept_fact` 可能因为它的上限而留着
  【concept B1 的测试：规则 `st 300 ⟹ grp G ⟹ cgrp (wl G)`，`st` 要 300 步展开；`by (simp add: st_rec)` 证得出，proof method 留下 `st 300`】。
- 它改成一个有自己名字的 simproc `concept_fact`，不再是每个谓词上各一个没有共同名字的；这样 `simproc del: concept_fact` 管用
  【concept B1 定，已提交（`40f3dd0`）；第 8 节第 9 项】。本节头一句"每个 concept 的谓词上一个"说的是此前的做法。
- simp 规则的 concept 条件（`mon ?G ⟹ …`）由它证，与手上的普通 fact 无关。所以标了 `[simp]` 的 concept 子句能在消条件里起作用。
  例【concept B1 的探针 `ai-artifacts/concept_B_prototype/hook/lookup4/probe_block/Block_Probe.thy`】：concept `mon` 有子句 `unit: one ∈ carrier`；
  规则 `at_mon [concept_intro]: x ∈ mon.carrier G ⟹ mon G ⟹ mon (at G x)`；目标 `mon (at S (mon.one S))`，条件 `mon.one S ∈ mon.carrier S` 正是子句 `unit`。
  没有这个 simproc 时，`declare mon.unit [simp]` 之后条件仍留着：那条 simp 规则的条件 `mon S` 没有东西能证。
  子句没有标 `[simp]` 时怎样，是第 8 节第 1 项。

### 4.7 trace

只在 `concept_fact_trace` 开着时印；只由最外层的搜索印；只印结果里的条件，每个条件一条；不印展开过程中的每一次尝试。
包化简一条交来的 fact 时 simproc 启动的搜索也是一次最外层的搜索，所以开着 trace 时，交一条 fact 也可能印出下面这些行。
文案【作者 2026-11-29 06:12:18 UTC：「我不想管了。你自决」；concept B2 定】：
- solver 消掉的：`a condition was closed by NAME:\n  condition: C`，NAME 是 solver 的名字（现成的那个是 `the simplifier`）。
- 到 simplifier 步数上限的：`the simplification of a condition stopped: it reached its bound of N simplifier steps.\n  simplifying: C`；
  N 是 1 时写 `… its bound of 1 simplifier step.`。只对结果里留下来的条件印。
- 到目标数上限的消条件：同一句，末尾是 `… its bound of N goals.`（N 是 1 时 `1 goal`）【作者 2026-11-30 02:22:02 UTC：「可以」】。
  整次调用被目标数上限停下时的两句（没有方案时的 `gave up after searching N goals …`，有了方案之后的 `stopped collecting alternative solutions …`）
  不是 trace，是 warning 或错误，原文在 `CONCEPT_FACT_CACHE_PLAN.md` 9.8。
- selector Simpset 的那一句同样按 N 写单复数：`the selector Simpset stopped: it reached its bound of N simplifier steps.\n  simplifying: t`。
- 给用户看的写法已经是 `True` 的条件不送去消，也不印。

## 5. 各个调用点

每个启动最外层搜索的地方明写自己的 `closing`；solver 都是 `simplifier`。

| 调用点 | simpset 取自 | simplifier 的步数上限 |
|---|---|---|
| proof method `concept_fact`（经 `prove_subgoal`） | 用户的上下文 | 配置项，默认 400 |
| attribute `[[concept_fact "P"]]`（经 `prove_subgoal`） | 用户的上下文 | 配置项，默认 400 |
| 用户 simp 里的 concept_fact 的 simproc | 那次 simp 的上下文 | 不设自己的；步数记在它所在的那次化简上（4.5 末） |
| 包自己化简时那个 simproc 启动的搜索：化简一条交来的 fact、带前提的条目化成 selector-normalized form、登记规则 | 那次化简的上下文 | 不设自己的；记在那次化简的上限上（化简一条 fact 是 400） |
| selector Simpset 里针对 `concept _` 的过程（`concept_condition`） | 最外层的调用；没有搜索包着时是被换下的那一份（4.4） | 配置项，默认 400 |
| `concept_instance` 判断宿主前提（`host_premise`） | 声明那一刻的 theory | 配置项，默认 400 |
| Sledgehammer 的 trigger（还没有写） | 用户的上下文 | 配置项，默认 400 |

- 步数上限由每个调用点自己填【作者 2026-11-29 06:05:24 UTC：「交给你自决了」；concept B2 定】。
- 一次调用之内，从最外层到嵌套的搜索用同一份 simpset、同一个 `closing`。
- theory 层登记与导入时存条目（`concept_instance` 的第二个阶段在内）没有自己的调用点：那里的搜索是条目化成 form 时经 `concept_condition` 启动的，
  上下文是 theory 的，所以 simpset 是声明那一刻 theory 的。
- 哪里有 simplifier 手里假设着的前提：只有"用户 simp 里的 simproc"这个入口，与 selector Simpset 的一次运行启动最外层搜索的情形；
  proof method、attribute、trigger 那里没有。theory 层的两处没有上下文的 fact。
- 跨调用的表不存在，所以一张表存在的期间里上下文的 simpset 与登记的规则都是固定的
  【会话 stateful simplifier 2026-11-27 转述：作者 08:24、08:42 UTC 取消了那个一般的 feature；本会话没有核对过原话】。
  一整次 simp 或 auto 外面打开的那张表（`with_concept_cache`）在 `WITH_CONCEPT_CACHE_PLAN.md`。

## 6. 已知的限制

限制是设计或代码眼下的边界，不是作者的设计；每一条都写明去不去掉。
他反对拿限制当设计【2026-11-29 直接对 concept B1；06:01:41 UTC：
「不是，你取个或不行吗？有非常多的方法来解决绕过这些限制，为啥要偷懒地引入这种限制！这就是偷懒啊！」；06:02:39 UTC：「这些都不是我的设计。…」】。
concept B1 这一侧同类的限制列在 `ai-artifacts/concept_wrapper_hypotheses_2026-11-29/limits_concept_B1.md`。
concept A1 那一侧的在 `CONCEPT_FACT_CACHE_PLAN.md` 9.5 与 `CONCEPT_FACT_SEARCH_PLAN.md` 4.3 的已知限制（"深处先问到的目标会连累浅处"）；
经过消条件的路也在那条限制管到的路之内。

要去掉的：
- 起作用的假设是等式时，intro table 那一侧不在这些假设之下归一（第 8 节第 4 项）。
- 用户 `using` 递进来的本地 fact 被它自己的规则抹掉，算术与等式改写都用不上它：随 fact 规则去掉（第 8 节第 7 项；替代的做法在 4.2）。
  【已去掉：作者 2026-12-03 否了 fact 规则、08:46:21 UTC 批了替代的做法；这一条与下一条说的限制不再有。】
  fact 规则在提交了的代码里已经去掉（`contrib/concept` `c4596d2`，2026-12-04）。

已经去掉的：
- 规则留下的变量（只出现在前提里、结论里没有的）不由手上的 fact 或起作用的假设实例化：实例化规则留下的变量已实现并提交
  （`contrib/concept` `68505d2`；第 8 节第 3 项）。选项 `concept_fact_instantiate_rule_variables` 关着时仍是这条限制：
  规则 `sb h g ⟹ grp (kk h)`、手上有 `sb ta tb`、目标 `grp (kk ta)`，`concept_fact` 留下子目标 `sb ta ?g`【concept B1 在此前的代码上实测】。

作者接受了的：
- 手上的等式不改写别的项；手上的算术与序的 fact 不交给算术过程（4.2）【2026-11-29 08:36:02 UTC】。
  实际的限制比他接受时面前的那句话宽：`using` 的本地 fact 也用不上（上一条）。
- 标了 `[simp]` 的等式 fact 没有化简后的样子（4.3）【2026-11-28 14:40:04 UTC】。
- 结果随用户的 simp 声明变（4.4）【2026-11-27 07:48 UTC：「我认为这是好事？」】。
- simplifier 的步数管不住"一直在试却没有一次起作用"的运行（4.5）【他选这种数法时选项里写明了】。
- 结果随上下文里有哪些 fact、随语句的先后变（第 3 节、4.2、4.3）；钩子化简一条 fact 时启动的搜索读得到已经在手上的别的 fact
  【2026-12-03 06:54:36 UTC：「接受」；第 8 节"作者接受了的"】。

对他说了、他没有明说接受的：
- 一条带条件的 simp 规则触发之后把条件改写得离开 fact 记着的样子、因而对不上的情形（4.2"丢的"末条）：
  2026-12-03 给他的对比里它只算在"另外 8 个输入"的数里，没有单独举例讲。
- 不带自己上限的消条件记在它所在的那次化简上带来的两条代价（4.5 末；concept B1 报给他的，在第 8 节第 5 项，不在"要作者确认的"那张单子里）。

没有对他说过的：
- `asm_full_simp_tac` 在前提很多时涨得比线性快（第 2 节的那几个数，concept A1 的探针量的）。
  算术前提很多时慢这件事本身，2026-11-28 定"前提不清空"时在讨论里（他 10:36 UTC 问过那个算术 simproc 会不会不停）。

## 7. 没有采用的做法

每条只写结论与定它的话；细节与数据在记录文件的 4.5、4.6 与第 8 节。
- fact 互相化简到不变：否决【作者 2026-11-29 09:26:00 UTC，4.2 的原话；此前两句：「这个很慢的！代价很大的！为什么需要它」
  「用户既然没把它加入到 simpset 就不需要用它来化简啊」】。
- fact 只用本包的查、不交给任何 solver（2026-11-29 之前的做法）：手上的 fact 证不了 simp 规则的条件。
- fact 作规则 `F ≡ True`（2026-11-29 至 2026-12-03 的做法，他 2026-11-29 09:26:00 UTC 选的）：他 2026-12-03 否了（第 8 节第 7 项）。
- 手上的 fact 当 simplifier 的完整前提（等式定向后改写别的项，即 `using facts by simp`）：不采用。
  等式会把条件改写得越过 intro table 认得的样子（手上 `G = H` 与 `grp G`、条件 `mon G`；每个 `define` 都是这种等式），还可能不停。
- 先照 2026-11-29 之前的做法试一次、不行再用带 fact 的做法：否决【作者 2026-11-29 06:14:39 UTC：「这不脏吗？？」】。
- 把"查 fact 的 solver"放进这次调用的 simpset、让它也去证条件改写规则的条件：不采用。
  实测有三例，以前关得掉的条件因此关不掉：规则一触发，条件就被改写得离开了 fact 的原形（`CONCEPT_FACT_CACHE_PLAN.md` 10.7 第 4 项）。
  他 2026-11-29 05:22:28 UTC 提的"往 solver 列表最前加一个查 fact 的 solver"以窄的形式采用了（4.2）：只在现成的 solver 自己的那一次化简收尾时最先试。
  simp 规则的条件由 HOL 自己的 solver 拿手上的 fact 合一去证（4.2）。
- 保留"从消条件的 simpset 里删掉本包的 simproc"，再加一个不启动搜索的 solver 去证 concept 条件：否决
  【作者 2026-11-28 15:50 UTC：「太笨了。你这是补丁上打补丁。」】。
- 清空 simplifier 记的前提：否决【作者 2026-11-28 11:00 UTC，第 2 节】。
- 在项上判 `True`、`t = t`、合取、析取的那一档：删掉
  【作者 2026-11-27 08:29 UTC：「第二档无意义，建议删除，你这特定的检查还不如直接走 the simplifier 呢」；"第二档"是当时对这一档的叫法】。
- fact 当定向的改写规则加进 simpset：等式 fact 会不停（`f x = g (f x)`、`a = b` 与 `b = a`）。
- 惰性地算 fact 化简后的样子：不采用【作者 2026-11-27 09:07 UTC：「那建议不要惰性了」】。
- 固定的一份 simpset（`HOL_basic_ss` 加一张规则表）、`HOL_ss`：不采用；用户的 `[simp]` 规则用不上【作者 2026-11-27 07:46 UTC，4.4】。
- 时间上限：不采用【作者 2026-11-27 05:49 UTC，4.5】。
- 两种 simplifier 步数的数法并存、数尝试：不采用【作者 2026-11-27 09:20:01 UTC 选了只留一种】。
- simproc 的每次调用加权重（一次算 3 步）：不采用【作者 2026-11-28 11:27 UTC，4.5】。
- 条件被判为假时丢掉这一步：不做。它会丢掉"包着的假设可能为假"的路线（`⋀i. i ∈ J ⟹ i < i` 而 `J` 是空集），
  并使"有没有可用的规则"的判断（`has_applicable_rule`）与搜索实际走的不一致。
- 为普通 Isabelle locale 的假设改 Pure：不做【作者 2026-11-28 14:42 UTC，4.3】。
- 数用户规则的上限 `concept_fact_user_limit`：删除（第 3 节）。
- `rewriting_and_lookup` 把整个子目标不分前提地改写一次：不采用；那样起作用的假设是等式的那个例子（4.2 的 T17）消不掉【concept A1 的报告 2.4】。

## 8. 没有定的与还没有设计的

要作者定的（都了结了：第 1 项 concept B2 2026-12-02 定、作者 2026-12-03 确认；第 2 项不再有对象；留在这里是为了不改各项的编号）：
1. **`mon S` 被拆时，它与祖先的不带前提的 header 假设的结论不自动成为手上的 fact**
   【concept B2 2026-12-02 定，照作者已有的两条；作者 2026-12-03 07:59:15 UTC 确认「好」（入口计划 3.5"concept B2 2026-12-02 定的"一条）】。
   问题是：`mon` 的一条不带前提的 header 假设（导出之后如 `mon ?S ⟹ one ?S ∈ carrier ?S`）要不要在每条 `mon G` 被拆时都代进去，
   让 `one G ∈ carrier G` 在手上，不看它标没标 `[simp]`。下面说的 3.5、3.6 都是 `CONCEPT_FACT_ENTRY_PLAN.md` 的节。
   - 不做的依据一：每条 concept fact 出现时把 concept 的每条 header 假设都代一遍，正是 locale 做的事，
     是他要 concept 避开的开销（入口计划 3.5 开头他 2026-12-01 14:53:52 UTC 的话）。
   - 依据二：证条件是 simplifier 的事（入口计划 3.6，他 2026-12-02 13:20:41、13:22:05 UTC）。
     包自己给每条这样的 header 假设加一条 simp 规则 `mon ?S ⟹ 假设 ≡ True`，范围是三个条件：除了 `mon ?S` 没有别的前提、不是 concept fact、
     里面出现结构 `?S`【作者在会话 concept B1 里定：规则与头两个条件 2026-12-03 02:12:58 UTC，第三个条件 02:34:37 UTC；
     入口计划 3.6"包不另存结论是关系的定理"末条】。规则的条件 `mon G` 由 `concept_fact` 证。
     所以这种假设的结论不用在手上，simplifier 证条件时也用得上它。假设是等式而要拿它改写的，写 concept 的人自己标 `[simp]`。
   - 要某一条 header 假设在每条 `mon G` 上都向前给出结论的人，给它标 `[concept_extraction]`，等入口计划 3.5 的向前用规则做出来就能用。
     入口计划 3.6 的检查照样管它：结论只把字段、视图恰好作用在结构上的（`one ?S ∈ carrier ?S`）被接受；
     别的（`mon ?S ⟹ mult ?S (one ?S) (one ?S) = one ?S`，字段作用在别的参数上）flex mode 下报警、照用，strict mode 下报错，文案提示把它当普通的引理用。
   - 代价：这种假设的结论不是手上的 fact，`blast` 这类不经 simplifier 的 method 不会自己用上它；
     自己带前提的 header 假设要写 concept 的人决定标不标 `[simp]`。
2. （不再有对象：selector Simpset 证不了是"或"的条件，只在 `concept_condition` 做带条件的改写时才成问题；它不做，见下面"定了的一条"。）

定了的一条：selector Simpset 里针对 `concept _` 的过程（`concept_condition`）只在搜索不留条件时交回，不做带条件的改写
【作者 2026-12-03 04:44:35 UTC 在会话 concept B2 里：「concept_condition/concept_fact simproc 现在是不产出 conditional rewriting 的对吗？若是，我认为没问题」；
此前 03:24:44 UTC 的一句与依据在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.2】。
- 他 2026-11-27 03:20 UTC 定的"允许条件"的目的由消条件做到。
- 带条件的改写多得出的只有"条件带一个规则留下的变量"的情形【concept B1 2026-11-29 11:58 UTC，由两件实测的事推出，那个例子本身没有跑】；
  照下面第 3 项的设计（已提交，`68505d2`）这种情形也消得掉（实例化用的项可以来自 simplifier 手里假设着的前提）；那个例子在提交了的代码上本会话没有跑。
- 它与他 2026-11-30 03:22:39 UTC 在会话 concept 0 里说的「我们假设 `concept _` 都能被消除」一致。

作者接受了的【2026-12-03 06:54:36 UTC 在会话 concept B2 里：「接受」。答的是本会话列给他的四点，问的是"这几个后果你接受吗"，
列的时候写明它们是他定的"fact 一登记就立刻化简、记下样子"的后果，不接受要改的是那一条】：
- 结果随语句的先后变：fact 化简后的样子是登记那一刻算的，之后不重算（4.3"性质"；给他的两个例子是那里的两个）。对不上时只是消不掉。
- 结果随当时已经登记了哪些 fact 变：钩子化简一条 fact 时启动的搜索，读得到已经在手上的别的 fact；同一个 `assume` 里靠后的也看得见靠前的
  （4.3"性质"）。
- 钩子交来的 concept fact 不进查找表（4.3）。
- 本包自己算 selector-normalized form 或样子的两处只把假设下来的前提告诉搜索，不拆（第 2 节；concept B1 定的）。

要作者确认的（会话定了或对他说了，他没有明说同意）：
- 现在没有：此前列在这里的三条都是 fact 规则的读法，随它作废；替代的做法他 2026-12-03 08:46:21 UTC 批了（4.2）。

设计定了、过了评审、已实现并提交的（`contrib/concept` `68505d2`）：
3. **实例化规则留下的变量**（规则的前提里有、结论里没有的变量；规则 `?i ∈ I ⟹ group K` 碰到 fact `a ∈ I`）。
   设计归 concept A1，在 `CONCEPT_FACT_CACHE_PLAN.md` 第 10 节（英文全文 `ai-artifacts/concept_fact_instantiation_design2_2026-11-30.md`）。
   - 用 Isabelle 自己的办法【作者 2026-11-30 在 concept A1 的会话里，10:14:05 UTC：「为什么不用 simp/auto 中自带的 heuristic？你自己搞出来的就比 Isabelle 已有的更好吗？」；
     10:16:40 UTC：「如果比 Isabelle 已有的更好，我建议开个 feature 去做通用的改进；否则还是用 Isabelle 原本的」】。
     concept A1 核了 Isabelle 的源码之后答他：不比已有的好，所以用原本的。
     此前那一版（他 03:38:31 UTC 令小组迭代设计的）里作废的只是找实例化的写法：搜索自己把条件在合取处拆开、每一部分与手上的 fact 匹配、再组合成一组实例化。
     那一版里与实例化用的项从哪里来无关的各条仍然用：只实例化规则留下的变量；一个开关；各入口一样；两个 simproc 都留。
     那 14 条取舍是他 08:16:53 UTC 交给 concept A1 定的（「需要跟我讨论吗？需要的话请你讲一下；不需要的话我交给你了」），仍然有效。
   - 实例化由这次调用的 condition solver 给出：提到这些变量的条件交给它，照 simp 解一条带条件的规则的条件那样解，变量由合一得到值【concept A1】。
     条件不预先拆开，也不预先与 fact 匹配。提到这些变量的条件全部解掉才用这组实例化，所以交给用户的条件里从不出现搜索挑的值。
   - 只要 solver 的下一个解还能给出规则的 concept 前提的另一个实例，就接着取；只有上限让它停，已经取到的留着
     【concept A1 报：作者 2026-11-30 12:29:56 UTC「1. 留」】。实例化了的 concept 前提要不留条件地解出。
   - 目标自己的 schematic 变量：这份设计里哪个入口都不实例化它们；作者 2026-12-03 在 concept A1 的会话里另定了（本会话在它的转录里核过）：
     `concept_fact` 靠与证明里有的 concept fact 合一来实例化目标的 schematic 变量，ML 接口上有一个参数管要不要；
     simp 里登记为 unsafe solver 的 `concept_fact` 始终实例化【12:55:34 UTC：「是 the concept_fact solver in simp 始终实例化 schematic variables 吗？
     若是，赞同。接受会让今天能过的证明失败」】，登记为 safe solver 的那一个从不【13:08:54 UTC：「赞同 safe solver 从不实例化」】；
     【例外：包自己化成 form 时，unsafe solver 不接受结论里带 schematic variable 的目标（作者 2026-12-05 06:51:18 UTC 在会话 concept A1 里「好的，同意」；
     已提交，`contrib/concept` `c45fdec`；`CONCEPT_FACT_CACHE_PLAN.md` 10.8）】；
     Isar method `concept_fact` 默认实例化，写 `concept_fact (no_inst)` 时不【13:08:54、13:13:37 UTC：「concept_fact (no_inst) 可以的」】；
     `concept_condition` 实例化与否由 concept A1 定【13:14:11 UTC】。
     设计在 `ai-artifacts/concept_goal_variables_design_2026-12-03_final.md`（不提交），归 concept A1 的搜索计划；实现已提交（`c4596d2`，本文件第 9 节）。
   - 一个选项 `concept_fact_instantiate_rule_variables`，布尔，默认开，由最外层的搜索读一次；关掉就是今天的做法。
   - 它改 4.2 第一步里"查"的方式，不改查的是什么：用 resolution 代替匹配，这样规则的没有固定的变量在查的时候得到值。
     每个变量都固定的子目标上，它消掉的应当正好是匹配消掉的。
     `68505d2` 的提交说明：concept B1 的各套测试在选项关着时通过，开着时一个钉住的例子照设计变了【本会话没有跑】。
   - 计数上它与他的一句话不同【concept A1 2026-11-30 11:44 UTC 在它的会话里报给了他（"每取一个解也算一个目标"），并问能否写进计划；
     他 12:29:56 UTC：「1. 留／2. 可以／3. 可以」，第 2 句答的就是这一问；本会话 2026-12-03 在它的转录里核过】：他 02:57:12 UTC 定的是"在给目标定形式处计数"（4.5），
     这份设计另把两样各算一个目标：运行里每从 solver 取一个解；每做一个带实例化的步。这样一次运行取多少个解、几组解怎样组合，都在目标数的上限之内。
   - 设计评审与复评都通过了【concept A1 报】；已实现并提交（`68505d2`）。

还没有设计的：
4. **起作用的假设是等式时 intro table 那一侧的归一**：假设 `a = b`、手上有 `grp a`、条件 `mon a`。
   concept A1 的报告没有设计它（报告 2.11 的第二阶段是"目标的上下文"，这一处是报告之后才发现的）；它随那个第二阶段一起建，眼下由一个测试钉着现在的行为。

concept B1 定了、报给了作者、他没有答的（他可以推翻；小组的文件在 `ai-artifacts/concept_step_bound_discussion_2026-11-30/`）：
5. **不带自己上限的消条件，步数记在它所在的那次化简上**（做法、偏离他哪一句、两条代价、没有取的另一种，都在 4.5 末；已提交，`7230937`）。
   它去掉的缺陷：concept_fact 的 simproc 消条件时不设 simplifier 的步数上限（4.6），使"一条 fact 进上下文"这一步可能不结束。
   - 钩子收下每条 fact 时把它化简一次（上限 400 步）；途中这个 simproc 在 fact 里的 concept fact 上启动一次最外层的搜索。
     这次搜索用 simproc 自己的 `closing`，消条件的步数不记在钩子的 400 上，没有东西管它。带前提的条目化成 form、登记规则时走同一条路。
   - 例：规则 `lp x ⟹ grp (sg x)`，用户的 simpset 在 `lp a` 上不停；用户写 `have "Q a ∨ grp (sg a)"`，这一句就不结束，而他没有调 `simp`，也没有调 `concept_fact`。
   - 来源：方案评审的 C1（从代码读出，裁判核过）；concept B1 2026-11-30 向他报的是同一件，它在自己那一批上跑过，60 秒不结束。
   - 【作者 2026-11-30 直接对 concept B1，10:08:27 UTC：「为什么这里不带步数上限？／你要解决根本问题而不是掩盖问题！」；10:08:57 UTC：「你要解决这里的根本问题！」；
     10:15:12 UTC：「这个你跟 Opus agent team 讨论一下最好的方法。然后我交给你自决了」】
   - 不取的修法：只在本包自己做化简的三处（钩子化简 fact、带前提的条目化成 form、登记）加上限，"不设上限"只留给用户自己的 `simp`。
     评审的裁判提的是它，concept B1 起先向他提的也是这一类；上面他 10:08:27 UTC 的那句是对这一类说的。
6. **两处统一：用户的 simpset 里的 concept_fact 与 selector Simpset 里的 `concept_condition` 用同一种登记；哪一种由快慢定，量到的是 solver，所以两处都用 solver**
   【作者 2026-12-03 07:03:52 UTC 在会话 concept B2 里，对"用户自己的 simpset 我建议保留 simproc"：
   「为啥？我不是已经跟 concept B1 说了不考虑合取中的那些奇葩形状了吗？／两边必须统一。所以是否 solver 比 simproc 更快？
   若更快则两边统一 solver，否则两边统一 simproc」。此前他 05:44:26 UTC 对"concept_condition 用 simproc 还是 solver"：「我跟 B1 都倾向于 solver」】。
   快慢：selector Simpset 那一处量过，solver 没有一处更慢、有几种情形快几倍（下面"特意写出来的三种情形"与"条件真的证掉时"）。
   用户的 simpset 那一处两者一样快【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/abuse/fsbench`，simproc 的拷贝对 solver 的拷贝交替构建，不提交】：
   30 个不含 concept fact 的普通目标（`simp` 与 `auto` 各十遍），安静的三对 188.1、191.3、216.1 对 201.9、203.3、190.6 毫秒，范围重叠；
   五个证明块每一步里用到 simplifier 的方法，solver 对 simproc 之比的几何平均 0.98（0.86 至 1.14），用不调 simplifier 的 `blast`、`fast` 校正后也是 0.98；
   另一套库上 1.01。每一步的结果两边相同。
   **定了：两处都用 solver，正式做**【作者 2026-12-03 09:37:47 UTC，看了这些数之后：「两处都用 solver 可以正式做了」】。归 concept B1。
   随之不再成立的：下面"用户的 simpset 里留 simproc"的依据（九个例子，concept fact 在蕴含式之下）他定为不考虑；
   第 9 项的 `simproc del: concept_fact` 换成 solver 之后没有对象。
   concept B1 查的【2026-12-03】：Isabelle 没有删掉一个 solver 的写法（`Raw_Simplifier` 只有设与加，simp 的修饰词里没有 solver）；
   通常的做法是一个在 solver 里面读的配置选项（`declare [[…]]`、`using [[…]]`）。
   **关掉它的办法定了：配置选项 `concept_fact_solver_in_simp`，默认 `true`**【作者 2026-12-03 09:43:13 UTC，对 concept B2 提的 `concept_fact_solver` 与它的说明：
   「好的那我建议 concept_fact_solver_in_simp／批准文字说明」；他此前 09:42:15 UTC 问过为什么要关、能不能直接移除】。它的说明（名字照他的换过）：
   `concept_fact_solver_in_simp (default true)`／
   `Whether the simplifier calls concept_fact to prove a subgoal that is a concept fact.  Set it`／
   `to false, for a theory by "declare" or for one proof step by "using", to switch that off.`
   它只管用户的 simpset 那一处的 solver；selector Simpset 那一处没有开关。用处：搜索在 simp 里慢时绕开它，与调试。归 concept B1 做。
   **两处都做成了 solver，已提交**（`contrib/concept` `c4596d2`，2026-12-04）【concept B1 2026-12-03 做的】：
   - selector Simpset 那一处：`Concept_Type.map_selector_simpset` 加一个 unsafe solver，用要求不留条件的搜索证掉 `concept t`。
   - 用户的 simpset 那一处：solver `concept_fact`，同时登记为 safe 与 unsafe（`auto` 的收尾只看 safe 的 solver）；
     子目标的结论是不带 schematic 项变量的 concept fact 时，用不留条件的搜索证掉它。它读选项 `concept_fact_solver_in_simp`。simproc `concept_fact` 去掉了。
     - 只看结论：前提里有 schematic 变量不妨碍（`nm N G ⟹ ?x ∈ N ⟹ mon (grp.mon G)` 证得出；`?G` 在结论里时不管）
       【2026-12-03 代码评审的 T2-1：此前前提里有 schematic 变量时整个不管，原来的 simproc 证得出】。
     - schematic 类型变量不算：搜索从不实例化目标的类型变量（条目去匹配目标，不反过来），多态的实例常量上的目标因此照常证
       【concept B1 2026-12-03 用探针量过并钉了测试：若连类型变量也拦，`mon (pk :: ?'a mon)` 两个 solver 都不管，
       条件是 `mon pk` 的规则在带 schematic 类型的定理上不触发】。
     - 目标的 schematic 项变量：作者 2026-12-03 定了要实例化（本节第 3 项末"目标自己的 schematic 变量"），concept A1 做了，已提交（`c4596d2`）。
     - 一次化简最后剩下的子目标带着前提来；这些前提照 `simp` 与 `auto` 在改写结论之前假设子目标的前提的办法假设下来：
       每条先交给处理器（`Simplifier.mksimps_context`），全部交完再一起成为 simplifier 的前提（`Simplifier.add_prems`）；由前提做出的改写规则不留，消条件时从子目标再做。
       于是包的处理器 `concept` 像对待每次化简的前提那样对待它们，在一处决定：包自己的化简之内（标记 `making_form`）只让搜索知道它；
       前提有登记时取存好的结果（`CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 15 节第 4 项的缓存）；否则拆它
       【2026-12-03 代码评审的 T2-2、T2-3：此前这里照方法 `concept_fact` 的办法每次都拆，在包自己的化简之内也拆，并绕过了缓存】。
       方法 `concept_fact` 与 attribute 照旧。
       有登记的前提每一条都取得到存好的结果（`using h g by simp` 里 `h`、`g` 都取）。
       【2026-12-03 复审的 A-1：第一次改成了"交一条、加一条"，那样只有第一条取得到，其余每次重拆，正是做缓存要去掉的那种重复；
       第一次评审的裁决里"simp 自己的运行也一样"那句是错的，裁判收回了。改了，已提交；测试钉着两条前提都取到。】
     - **`c4596d2` 里这一处有过一个毛病，修了，已提交**（`contrib/concept` `6d3c248`，2026-12-05；作者当天 01:36:25 UTC 对这次提交：「1. 批准」）
       【concept B1 2026-12-04 跑出来的，`ai-artifacts/concept_B_prototype/port/quant_probe/`，不提交；
       concept B2 读了输出，当天告诉了作者】：最后剩下的子目标的前提带量词时，simp 不再从它证出 concept fact。
       规则 `mon M ⟹ grp (units M)` 之下，`(⋀x. mon (f x)) ⟹ grp (units (f a))` 与 `(⋀i. mon (f i)) ⟹ grp (dprod I (λi. units (f i)))`
       在这次改动之前由 `simp` 证出，现在留着不动；不带量词的 `mon (f a) ⟹ grp (units (f a))` 前后都证出；方法 `concept_fact` 前后都证得出这些。
       量词之下还带前提的（`(⋀x. P x ⟹ mon (f x)) ⟹ P a ⟹ grp (units (f a))`）改动之前是 simp 抛异常 `assume: variables`，现在是留着不动。
       是"照 simp 假设前提的办法假设"这一处改动（上一条）带来的，两次评审都没有查出，测试里没有带量词的前提。
       要的结果：方法证得出的，simp 从带量词的前提也证得出，并且从不抛异常；上一条的三点（包自己的化简之内不拆、取缓存、每条前提都取到）照留。
       原因与修法【concept B1 2026-12-04 用实验找到的，报告 `port/quant_probe/REPORT.md`；评审过，`ai-artifacts/concept_B_code_review_2026-12-04e/ruling.md`】：
       solver 交过去的是子目标的前提化成 HHF 范式之后的样子，外层的量词成了 schematic 变量（`mon (f ?x)`，假设是 `⋀x. mon (f x)`）；
       simplifier 只把"陈述自己的假设"的定理算作假设下来的前提，这样的定理不算，于是处理器写下的东西的 mask 不成立，搜索一条前提也读不到。
       改动之前同样的定理走另一条路：前提不带自己的前提时证得出，带的时候抛异常。修法：两条路（solver 的与方法的）都交"照原样假设下来的前提"（`A ⊢ A`），
       用同一个值；处理器与"照 simp 假设"那一步不动。方法与 solver 假设前提的两种做法不并成一种：方法是在一个上下文里不带 mask 地把前提逐条拆开，
       后一条成形时看得见前一条，有的目标靠这个才证得出。simp 自己在运行中假设的带量词的前提没有这个毛病（跑过）。
     - 随之变了的两处行为【concept B1 报的；concept B2 2026-12-03 告诉了作者第一处】：`simp only:` 之下处理器 `concept` 不在，这个 solver 不再拆前提
       （前提自己就是那条 concept fact 时照样证掉；丢的是要从前提里拆出东西才证得出的目标）；
       带 schematic 变量的前提也假设下来（那里它已被 `Subgoal.FOCUS_PREMS` 固定）。
   - 它的各套测试都过了。八套里六套没有改；两套里断言 simproc 行为的地方改了预期，用户因此丢的是这三种写法（都属于他定为不考虑的"concept fact 在 HOL 命题里面"；作者 2026-12-12 08:58:21 UTC 在 B3 的会话里签收）：
     - 目标是含 concept fact 的 HOL 组合：`(grp K ⟶ cgrp (center K)) ∧ (grp K ⟶ u ∨ cgrp (center K))` 单用 `simp` 证不出；
       先把连接词打开（`intro conjI impI disjI2`），每个子目标 `grp K ⟹ cgrp (center K)` 由 solver 证掉。`auto` 在析取那一支上帮不上。
     - 交过来的 fact 里 concept fact 作蕴含的前件：`cgrp (wq G) ⟶ Q`、手上有 `grp G`，查找表里不再有 `Q` 这个样子，只有原样。
     - 规则的一条前提是结论为 concept fact 的 HOL 蕴含：`(grp (nn G) ⟶ cgrp (center (kk G))) ⟹ grp G ⟹ cgrp (wb G)`，消条件不再证得掉这条前提。
     - `simproc del: concept_fact` 没有了，换成选项（`note [[concept_fact_solver_in_simp = false]]`、`using [[…]]`）。
   下面是这一项的来历与依据。
   - 【作者 2026-11-30 03:37:01 UTC 对 concept A1：「…登记为 simproc 好还是 solver 好？我现在感觉 solver 更好？」；
     10:21:52 UTC 对 concept B1：「此外我记得我跟一个 agent 说过，提议把 concept_fact 作为 solver 而非 simproc／你怎么看？」】
     他后一句是问看法，没有把这一条交给谁定。
   - concept A1 在他 08:16:53 UTC 交给它的 14 条里定的是不换、两个 simproc 都留着，理由是 solver 碰不到公式内部的 concept fact。
   - concept B1 的小组的裁决没有定这一条：它只判了"换成 solver 自己补不上计数器的洞"，并说另外定。concept B1 定：照 concept A1 的，两个 simproc 留着。
   - 它量的【它 2026-11-30 报】：把 simproc 换成 solver 的一份代码上，它的各套测试都过，钩子上的开销与提交了的代码相同；
     但一个探针的九个例子变差：条件是 `grp (nn G) ⟶ mark (nn G) ∧ cgrp (center (nn G))` 这种蕴含式之下带 concept fact 的，
     有 simproc 时消得掉（靠第 2 节"假设下来的前提先拆开"），只有 solver 时消不掉（`ai-artifacts/concept_B_prototype/hook/solver/`）。
   - 它对他先答赞成 solver，量过之后改报"只有 solver 不够"，裁决之后报"留着 simproc"；他之后没有再说。
   - 他 2026-12-03 03:16:14 UTC 在会话 concept B2 里又问：「为何你要单独引入 concept_condition？为何不重用已有的整体的 concept_fact 作为 simplifier 的 solver？
     为何要单独做一个 simproc？」。concept B2 答他的：
     - 两个 simproc 是同一个函数（`concept_fact.ML` 的 `fact_proc`）登记两次：selector Simpset 从空的 simpset 建起，用户 simpset 里的那个它没有。
       两处只差匹配的项（`concept t` 与任何命题）和消条件的步数上限。
     - 上面量到的损失都在用户的 simpset 那一处；selector Simpset 那一处换成 solver 没有人比过。按代码读，那里要证的条件都是整条 `concept t`，
       solver 收得到；不同的只是 simproc 还把正在被化简的命题里出现的 `concept t` 改写成 `True`，solver 不碰。
     - Isabelle 的线性算术两样都登记：simproc `fast_arith`（`HOL/Int.thy`）与 solver `lin_arith`（`HOL/Tools/lin_arith.ML`）。
   - 用户的 simpset 里留 simproc 是 concept B2 2026-12-03 05:27 UTC 向他建议的，依据是上面量到的损失；他 07:03:52 UTC 推翻了（本项开头）：
     那种形状不考虑，两处统一。selector Simpset 那一处换成 solver，依据是下面的运行。
     跑过的【concept B1 2026-12-03，拷贝 `ai-artifacts/concept_B_prototype/port/abuse/concept_solver`，不提交】：各套测试结果都不变，
     P7 探针两种登记的输出除了四处时间之外逐行相同。
     数过的【同上，每次调用连同结果记下，`cond_calls.proc` 与 `cond_calls.solver`】：各套测试合计，simproc 被调 158 次，证掉 78 次、没证掉 80 次；
     solver 也是 158、78、80，两份记录逐行相同；solver 没有碰到带 schematic 变量的条件；P7 探针从不走到它。
     这些调用全都落在 selector Simpset 的等式的条件上；没有一次落在被改写的命题里面的 `concept t` 上，也没有一次落在含 `concept t` 的合取条件上。
     所以在这些测试上两种登记分不出来；它们会不同的情形测试里没有。
     特意写出来的三种情形【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/bench_cond/`（`bench.proc.out`、`bench.solver.out`），不提交】：
     - 整个命题里有一条证得出的 `concept t`：simproc 在每个入口都把它改写成 `True`（`selector_conv`、`selector_full_conv`、`selector_simplify`），solver 留着。
       存下的东西只差一处：交过来 `concept t ⟶ Q G` 时，simproc 那边的查找表多一条没有用的 `True ⟶ Q G`；`Q G` 两边都有。合取时两边的表相同。
       它的目标没有一个因此走了别的路。
     - 没有等式要的搜索：那份 theory 里 simproc 为命题里面的 `concept t` 起了 7052 次搜索，solver 0 次。每 200 次转换的 cpu 时间（七次的中位数）：
       一个命题里三条 `concept t`，91.6 毫秒对 25.4；蕴含式 36.1 对 9.3；合取 25.7 对 1.0；没有 `concept t` 的对照 6.8 对 6.3。
       条件要试而没证掉的两种情形，11.7 与 13.2 毫秒对 11.2 与 11.4，在波动之内。
     - 条件是含 `concept t` 的合取的等式（`concept (mq.yg ?G) ∧ okg ?G ⟹ …`，`okg G` 是 simplifier 的前提）：simproc 触发，solver 不触发
       （solver 只接整个 `concept t`，合取从不被拆开）；写成两条分开的前提时两种都触发【concept B1 2026-12-03，`port/bench_why2/`，不提交】。
       **不支持这种写法，solver 照旧**【作者 2026-12-03 在会话 concept B1 里，06:20:56 UTC，对"丢的情形：一个条件写成合取，里面含 concept t"：
       「不允许，不支持这种」；06:21:15 UTC：「赞同继续 solver」；本会话在它的转录里核过这两句】。所以 selector Simpset 里等式的条件，concept 的那一条是单独的一条前提；
       C 区的 `rewrites` 存用户的前提时各自是一条前提，不并成合取。今天没有哪个命令会存出合取。
       用户把 `rewrites` 的前提写成这样的合取时：flex mode 下报警，命令仍照写的存下、不拆（这样的等式在 selector Simpset 里不触发）；strict mode 下报错
       【作者 2026-12-03 08:12:31 UTC 在会话 concept C 里：「合取前提要改成 flex 报警、strict 报错」，本会话在它的转录里核过；
       他 07:36:53 UTC 的「照写的存下、不管它」里"不管它"那一半由这一句取代】。
       哪种合取支算在内由 concept C 定；文案在 C 区计划 10.2，待他批。归 C 区，写在 C 区计划 5.1 第 7 步。
       【都定了：作者 2026-12-03 在会话 concept C 里定任何 `concept_predicate _` 的合取支都算（08:21:22 UTC），批了文案（08:24:19 UTC）。】
       C 区的命令为此要读选项 `concept_strict_mode`，它在 B 区的代码里（归 concept B1）；拿到之前那个命令只能报警。
     - 条件真的证掉时两种登记花的时间【concept B1 2026-12-03，`port/bench_why2/Why3.thy`，每 200 次转换的 cpu 毫秒，七次的中位数，各两遍，solver 对 simproc；
       负载约 1.5 至 2.5；不提交】：实例自己的等式、条件 `concept G`、交过来 `group G`，22.0、20.9 对 21.4、24.7；不交 `group G`（条件留着），13.7、13.5 对 12.7、13.9；
       手写的等式、条件只有 `concept (mq.yg G)`，27.4、27.9 对 30.2、34.9；两条前提 `concept (mq.yg G)` 与 `okg G`，34.0、32.3 对 32.0、38.3；
       只有 `okg G` 的对照，3.1、2.4 对 2.2、2.3。条件证得掉的地方两种在波动之内相同；连同上面的数，solver 没有一处更慢。
     concept B1 的看法（它也对作者说了）：solver 什么都不丢，还省掉没有等式要的那些搜索，"只证掉条件"由构造成立；concept B2 的看法相同。
     换成 solver 之后的一个后果：被 selector Simpset 改写的命题里面的 `concept t` 不再被改写成 `True`（上面第一种情形），进查找表的样子少一条没有用的。
9. （被第 6 项取代：simproc 换成 solver，关掉它用选项 `concept_fact_solver_in_simp`。下面是提交了的代码里的状态。）
   **concept_fact 的 simproc 是一个有自己名字的 simproc**（4.6），这样 `simproc del: concept_fact` 管用；已提交（`40f3dd0`）。
   起因：此前的 simproc 是用不登记名字的函数造的，`simproc del: concept_fact` 报 `Undefined simproc`，而计划写着用户可以这样关掉它。
   它 2026-11-30 09:29 UTC 把怎样做作为要他定的一条报给他，他没有答；12:44 UTC 它自己定了：只有一个，叫 `concept_fact`，定义一次，对着 HOL 的每个命题。

作者提过、没有谈完的一点【2026-11-30 15:08:47 UTC 直接对 concept B1，对"搜索消条件时，条件先被化简成标准写法再去查"：
「但这是我不想支付的代价。我不想每次搜索时都去查，而最好是 O(1) 的」】。concept B1 15:14 UTC 答他：fact 进来时处理一次并存好；
搜索时条件交给带步数上限的 simplifier 化简一次、再做一次索引查询，查表的开销与手上有多少 fact 无关。
这一点定了：每次搜索，规则的每个条件都由 simp 化简一次，时间与 fact 的多少无关【作者 2026-12-12 09:22:53 UTC 在 B3 的会话里签收这一代价（B3 第 6 组第 1 条）】。

方案评审找到的两项（2026-11-29 13:16 UTC 对作者说了）：都了结了，第 7 项定了，第 8 项没有了对象，各项里记着。
7. **用户 `using` 递进来的 fact 被它自己的规则抹掉：定了，fact 规则去掉，替代的做法在 4.2。**
   - 现象（fact 作规则时）：用户写 `using lt`（`lt: 1 < n`）想让算术用上它，条件 `0 < n` 仍然留着。
   - 原因：`lt` 是 `assume` 或 `have` 出来的，所以也是手上的 fact，消条件的 simpset 里有它的规则 `(1 < n) ≡ True`；
     simplifier 假设一条前提之前先化简它，子目标里的前提 `1 < n` 被改写成 `True`；算术过程只读 simplifier 假设下来的前提。
     于是多一条 fact 反而让条件消不掉。
   - **定了：不要 fact 规则**【作者 2026-12-03 05:53:15 UTC，对"包给每条手上的 fact F 加一条改写规则 F ≡ True"：
     「我觉得问题的根源在这里。这说明这种方法是不好的，太危险。建议改用 solver 的方法」；05:58:20 UTC：
     「总之 “把手上的 fact 做成改写规则 F ≡ True” 这个方案应该是走不通了，必须重新找别的方案」】。
   - **替代的做法定了**，写在 4.2"手上的 fact 怎样参与"【作者 06:40:16 UTC：「你启动 Opus agent team 去自己讨论，自决！反正 F ≡ True 我已经彻底否了」；
     concept B2 取小组的终稿；他看了 concept A1 量到的数与 concept B2 的决定之后，08:46:21 UTC：「好，按你建议来」】。
     量到的数、丢的几种、没有取的做法（他 07:35:02 UTC 的想法在内）都在 4.2。
   - concept A1 做了（终稿 2.2.1 的各处改动，4.2），已提交（`contrib/concept` `c4596d2`）。终稿第 6 节里要 concept B1 的移植的两项运行跑过了
     【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/r2` 与 `port/r5`，搜索是 concept A1 的这一版，两处登记都是 solver，不提交】：
     在一次消条件里面起的搜索读到的"simplifier 假设下来的前提"是空的，它的条件的子目标里也没有查找表的 fact 作前提，与设计说的一样；
     concept A1 的 13 份 theory 与 concept B1 的八套测试都过。那一项的变异检查没有跑（作者 2026-12-03 08:13:07 UTC 的话）。
     小组另提的三件要改他已有决定的事（终稿第 5 节）现在都不提。
   - 入口计划 3.6"没有定的"第 8 项说的那种条件（规则留下的变量只能由手上的 fact 给值，如 `group_hom ?G H h`）：
     `img` 与另两个实例化的例子量到消掉；那一项的文字已照改（"由替代 fact 规则的做法补上了"）。
   - AoA 的路径上 fact 怎样到 method 手里【一个 Opus agent 2026-12-02 读 Minilang 与 `auto_sledgehammer` 的代码，没有跑；
     `ai-artifacts/concept_minilang_fact_passing_2026-12-02/report.md`，不提交】：`Intro` 之后目标没有前提，前提成了上下文里的 fact；
     AoA 用 `HAMMER` 关目标，它不把全部本地 fact 插进目标。agent 点名的 fact，与 `fastforce` 那一步用 MePo 挑出的本地 fact，
     提到本证明里固定的变量的、或可能推出 `False` 的，插成目标的前提；别的加进 simpset 或 claset 当规则。
     没有被点名也没有被挑中的 fact 只在查找表里，照 4.2"丢的"与"后果"。
   - 留着的一件：只在查找表里的算术与序的 fact 不交给算术过程（他 2026-11-29 08:36:02 UTC 接受的；4.2"后果"）。
     例（AoA 的路径）：`obtain n where lt: "1 < n"`，规则 `0 < n ⟹ grp (zz n)`，目标 `grp (zz n)`，没有递 `lt`：留下。
   - 此前各种候选的做法与它们的测量（只用 solver、表里的 fact 全作前提、留着规则在后果上修）改写之前的原文存在
     `ai-artifacts/concept_using_fact_erased_design_2026-12-03/condition_plan_text_before_2026-12-03.md`（不提交）。
8. **带前提的条目化成 form 时，它的前提要不要仍临时进查找表**（4.3 的那个例外，作者 2026-11-28 13:17:10 UTC 定的）。
   两份方案评审都建议不进：这些前提现在已经是子目标的前提，进表之后剩下的作用只是用自己的规则把那条前提抹掉（第 7 项）。
   它问的是 fact 规则的一个后果。fact 规则去掉了（第 7 项），进表的前提没有规则可以抹掉什么，这一问没有对象了；那个例外照旧，不为它改代码。

## 9. 代码的状态（2026-12-02 10:03 UTC）

**提交了的**（`contrib/concept`，HEAD `834a9db`；`e9f068f` 之后的三个提交没有动搜索一侧的文件：
`05cb50c` 是 concept C 的 `concept_instance` 命令，`96e1a22` 与 `834a9db` 是 concept B1 的 assumption destruction 怎样结束，见 `CONCEPT_FACT_ENTRY_PLAN.md` 第 5 节）：
- `c82988f`（2026-11-30，concept A1 的那一批）是现行设计的搜索一侧的大部分【下面各点出自它的提交说明与对提交了的文件的检索，没有逐行对照设计】：
  - 条件连同起作用的假设作为子目标交给 solver（`closing = {solver, bound}`，四个现成的值）；入口假设下来的前提交给搜索；`close_by_premises` 去掉。
  - 一个目标按它的 selector-normalized form 连同它那里起作用的假设来认；一次搜索之内记着各次消条件的结果。
  - 目标数的两个上限（10000、1000）；`concept_fact_user_limit` 与对用户规则的计数删掉。
  - 两个 simplifier 步数上限是配置项（150、400）；消条件用的 simpset 不再删本包的 simproc 与 mksimps handler。
  - fact 规则（`fact_rule`：查找表里每个样子给一条 `F ≡ True`，头是变量的不给）；4.7 的 trace 的两句【2026-11-30 在提交了的 `concept_search.ML` 里检索到】。
    2026-12-03 定了去掉 fact 规则（4.2）；已去掉（`contrib/concept` `c4596d2`，2026-12-04）。
    concept A1 此前报在这一批里的"连成'或'的条件再交给 solver 一次"，提交说明没有写，本会话没有核。
  - 标记 `making_form`：算 form 或样子时 handler 只告诉、不拆，别处（一次消条件里 solver 假设下来的前提）拆开（第 2 节）【读 `simp_handler`，没有跑】。
  - `concept_condition` 明写它的 `closing`（带上限的 `simplifier`）。
- `b359cd6`：concept 的私有树的指针（Pure 里给"一整次 simp 外面那张表"留的位置）。
- `7230937`（2026-11-30）：不带自己上限的消条件，步数记在它所在的那次化简上（4.5 末）。
- `40f3dd0`（2026-12-01，concept B1 的那一批；`CONCEPT_FACT_ENTRY_PLAN.md` 第 5 节）【它 08:33 UTC 报；本会话只核了提交在树里，没有读它的代码】：
  concept_fact 的 simproc，一个有自己名字的 simproc，不设自己的上限（4.6）；assumption destruction 拆出来的结果进查找表、concept fact 不进（4.3）；
  `hold_premises`，做的先后由测试钉住；`Concept_Type.contextual_simpset`，查找表做样子时与搜索取 simpset 时都调它；视图的规则在声明 concept 时登记；
  结构改名 `Concept_Reasoner`（文件 `concept_reasoner.ML`）。
- `68505d2`（2026-12-02，concept A1 的那一批）【出自它的提交说明；本会话只核了提交在树里，没有读它的代码】：
  实例化规则留下的变量（第 8 节第 3 项），选项 `concept_fact_instantiate_rule_variables` 默认开；
  查 fact 的那一步的加强与现成的 solver `simplifier` 的两件事（4.2；`CONCEPT_FACT_CACHE_PLAN.md` 10.7）；
  `Concept_Reasoner` 多出 `lookup_candidates`、`fact_parts`、`instantiate_matched`。
  提交之后的代码评审裁定它照提交的样子不通过，照裁决改了之后通过（`ai-artifacts/concept_fact_solver_code_review_ruling_2026-12-02.md`，不提交）。
- `e9f068f`（2026-12-02，concept A1）：那次代码评审要的六处改动【它的提交说明与 concept A1 的报告；本会话只核了提交在树里】。
  用户碰得到的三处，确切的写法在 `CONCEPT_FACT_CACHE_PLAN.md` 10.7：
  - 查 fact 的那一步拆条件有预算，所以一定停；一条 fact 给的值带进来的连接词超出剩下的预算时，不拆到底。
  - 条件里存在量词的见证只取自 fact，变量都固定的运行里也如此（4.2 第 1 件的"值只来自 fact"对这种见证也成立）。
    丢的随先关哪一部分而不同：`∃h. h ∈ A ∧ P h` 在 `P` 只对闭包律造出的乘积成立时留着，同样的 fact 下写成有界的 `∃h∈A. P h` 关得掉。
  - 化简改动了条件、收尾处查 fact 的那一步给出结果时，simpset 的 looper 不再动。
- 搜索上定了、提交了的代码里没有的两条【2026-11-30 校对时读 `concept_search.ML` 得到，没有跑；`68505d2` 之后没有重读】：
  距离 0 上收集并列的解法（代码在第一个距离 0 的解法处停下）；每个第一个解法留条件的目标都记打平的解法（代码只在距离大于 0 时记）。
  concept A1 的计划（`CONCEPT_FACT_CACHE_PLAN.md` 第 2 节第 4 项）写的是还没有设计、也没有动代码。
- 提交了的代码里还没有的：Sledgehammer 的 trigger。
- 提交了的代码与现行设计逐条的差别没有人列过。

各提交：
- simplifier 的步数的数法：`generic_mksimps` 的私有树 `efe13d7`、feature 仓库 `7b0e285`；concept 的私有树 `b7ad005`。
- selector Simpset 的上限 150：`ac512c9`。两句提示的措辞：`7588d05`。
- `Simplifier.assumed_prems`、`Simplifier.reset_simp_depth`：`generic_mksimps` 的私有树 `f38db34`、feature 仓库 `bc57cfc`；concept 的私有树 `d72573e`。
- 准备消条件的 simpset：`8fd0e3c`。查找表：`f08eeb9`。搜索一侧的消条件：`5f7d979`。
- `solver_name`、`eq_solver` 的导出：`generic_mksimps` 的私有树 `2543cae`、feature 仓库 `af500ad`；concept 的私有树 `c1ed659`。
- 修补：`df83eec`（类型层的 `cached` 在自己的证明又来要同一个 key 时交回"没有"，此前无止境地嵌套）。不改行为的：`3468942`、`68bd9a9`。
- 2026-12-04 的落地：`c4596d2`。类型层不带 record extension；fact 规则换成"查找表的 fact 只是 HOL 的 unsafe solver 手里的前提，simplifier 的前提在先"（4.2）；
  用户的 simpset 与 selector Simpset 两处都是 solver，选项 `concept_fact_solver_in_simp`（第 8 节第 6 项）；实例化目标的 schematic variables（第 8 节第 3 项末）。

**在工作副本里、没有提交的**（会随时变，以那个会话的为准）：
- concept A1 的测试（`68505d2` 的提交说明：测试不提交）。
- concept B1 的测试（照例不提交），其中有手上有等式时现在的行为的测试（`G = H`、`define`）。

**还没有做的**：
- Sledgehammer 的 trigger。
- 第 8 节的各项。
- `with_concept_cache`（`WITH_CONCEPT_CACHE_PLAN.md`）。

起因的例子（第 1 节）除消条件之外还要的：
- 钩子上的函数（或 `[concept_intro]`），这样那条假设的条目才存在；带前提的 fact 的激活。两样已提交（`8086e4c`）。
- 经过条目自己的化简那条路：带前提的条目化成它的 form 时把自己的前提假设上
  （`CONCEPT_FACT_ENTRY_PLAN.md` 3.1；作者 2026-11-28 13:13 UTC：「赞同，要假设自己的前提」；已提交，`40f3dd0`）。
- 经过用户的 simp 那条路：concept_fact 的 simproc（上面）。
