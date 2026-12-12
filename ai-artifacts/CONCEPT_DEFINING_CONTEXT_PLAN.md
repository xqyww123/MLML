# concept：assumption destruction 的统一、激活与实例上下文（专题文件）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_B_REASONING.md` 与 `CONCEPT_DESIGN_C_INSTANCE.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

本文件讲：一条 concept fact 进入上下文时发生什么（assumption destruction 的两个阶段：拆，激活）；
打开 concept 的块与实例上下文怎样统一到它上面；extraction rule；header 假设带来的 notation。
它取代 B 区文件 `CONCEPT_B_FACT_PLAN.md` 11.2 里 B14 一条的内容。它要求别的文件跟着改的地方列在第 9 节；其中 concept B 自己已经改了的也写在那里。
文件名里的"defining context"是 2026-11-19 的术语，那个术语 2026-11-20 已退役（第 0 节）；文件名不改，因为别的文件按这个名字指过来。

**record extension 要取消**【作者 2026-11-29 在会话 concept 0 里，16:59:53 UTC：「我现在倾向于除了 concept 全部取消 extension」；
17:06:18 UTC：「确认方向与第三节。我先睡了，请你继续，细节我明天敲定」】：除基础的 `concept` 之外，截断、more、`_scheme` 类型都去掉，major parent 变成一个视图。
设计在 `ai-artifacts/CONCEPT_NO_EXTENSION_PLAN.md`（concept 0 维护；它的开头写着 2026-12-02 经方案评审通过），细节他 2026-11-30 定。
本文件有很多地方靠截断与 extension 的层级（拆的时候剥截断、激活列表沿 major parent 闭合、`sub C G G'` 的 `more` 相等、实例上下文等），
清单在 `ai-artifacts/concept_no_extension_2026-11-29/inventory_plans.md`。这些地方不照本文件施工，也不再整理：
B 区照那份设计的改写是 `ai-artifacts/CONCEPT_REASONER_NO_EXTENSION_PLAN.md`，本文件各节的去向列在它的第 14 节。
2.3"视图的 fact 留在激活列表里，带标记"一条本来就是照那份设计写的，仍是现行的。
本文件里凡说 notation 一侧在项上拆假设、拿 fact 作 notation 的来源的地方（2.1、第 4 节、第 6 节里都有）也都不再成立：
notation 只照 D 区的现行计划 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`，那里没有在项上拆的那一遍，也不用 extraction rule。
第 7、8、9 节里引第 6.1 节（五种来源、"先并的赢"）与第 6.2 节的句子，以及说 notation 的冻结等 `CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md` 定的几处，同样不再成立：
第 6 节不是现行设计（concept D 2026-12-03 在那一节开头写了说明，并列了与现行设计不同的三点），同一个类型上符号的意思照 D 区现行计划第 6 节。

由 concept B 会话写。会话 concept B 2026-11-27 分成两个之后：本文件由 concept B2 维护；代码与"assumption destruction 怎样停"的设计归 concept B1，它定的东西转来后由 concept B2 写进本文件。
作者 2026-11-19 11:20：「此外我建议你从现在开始尽量不要动计划文件了，要把决策写到新的文件中去，旧的计划只留链接」；
2026-11-20 08:47：「可以进行计划文档的更新与维护了」；
2026-11-21 02:12：「请现在重写与维护。写后 run Opus agent to proofread 确保没有决策落下或漂移」；
2026-11-21 03:38：「很好，我建议先把我们讨论下的决策以及开放的问题都写入计划文档，然后准备 compact
写完后你自己要先通读，然后 run Opus agent to proof read 看是否有决策落下或漂移」；
2026-11-21 07:16：「请开始清理并维护计划，之后要 run Opus agent 来 proof read」；
2026-11-21 08:35：「请写入计划，进行维护，通读，proof read，然后评审」；
2026-11-21 10:30：「请写入计划并维护，通读，proof read，评审」；
2026-11-21 14:21：「notation 的冻结先等等。其余决策请写入计划文件，通读，proof read」；
2026-11-21 15:27：「赞同每条进表的路都在进表时激活，请写入计划」；
2026-11-21 16:06（对"交给我设计的那两处小的，可以写进计划吗"）：
「可以，但写完后要 run Opus agent 校对以及考古，因为我们中途 compact 了，我担心你的记忆受影响」；
2026-11-22 05:35（对"关系 fact 不起名"与"登记时的激活"两处）：「好，把这两处写进计划，写完通读、交校对」；
2026-11-22 13:17（对"今天定下的东西可以写进计划吗"）：「请进计划，并维护，启 proofread」；
2026-11-22 16:28：「与停机方案无关的那一批，可以先写进计划并维护，启 proof read」；
2026-11-22 17:14：「可以把停机方案写进计划」「写入计划后通读，proofread，然后启评审」。

上面几句都是当时那一次的许可，不是长期的：本文件只在作者明说可以写的时候改（CLAUDE.md）。
谈的经过不写进本文件，记在备忘 `ai-artifacts/concept_B_pending_questions_2026-11-20.md` 里（不是计划，不提交）。

每条标明状态：
- **【已定】**：作者明确说了，或作者提出、concept B 赞同、作者此后没有改口。后面引作者的原话。
- **【concept B 的读法】**、**【concept B 的建议】**：concept B 说的，作者没有明确批。写明作者有没有看到过。
- **【concept B 的说明】**：concept B 对已定的事的解释或由它得到的推论，不是另一个决定。同样写明作者有没有看到过。
- **【实现】**：实现上的做法，由 concept B 定，没有试过。
- **【concept B 的设计】**：作者把设计交给 concept B、之后准许写入的。它不是作者逐条批的；其中作者没有看到过的部分另外标明。
  2026-11-22 标这个并写着决议文件名的各处，出自当天十二个小问题的 Opus agent team：每题讨论后经评审接受，由 concept B 定下。
  依据是作者 2026-11-22 的话：07:19「讨论后请你自主决定」；07:48「如此迭代设计直到评审认为可以接受，然后就直接接受」；写入的许可是 13:17「请进计划，并维护，启 proofread」；同日 16:28 写入的两份（`Q01_resolution_v7.md`、`Q08_resolution_v5.md`）的许可是文件头列的 16:28 那一句。
  决议的文件在 `ai-artifacts/concept_B_open_questions_2026-11-22/`（不提交），定稿是所写的那一版连同同题最后一轮 `Q<题号>_review_round<轮次>.md` 里列的更正。
- **【没有定】**：等作者定，集中列在第 8 节。

文中时刻都是 UTC。没有写日期的时刻是 2026-11-20 的；一条消息作者改发过的，取最后送达的那一版的时刻。作者的原话取自本会话的转录，导出在
`ai-artifacts/concept_unary_partition_B_owner_messages_2026-11-18_19.md` 与
`ai-artifacts/concept_unary_partition_B_owner_messages_2026-11-19_after_fork.md`（都不提交）。
标"在 concept A1 的会话里"的原话在转录 `501c3268-81d5-47ec-b55f-7cf0df721a90.jsonl`，concept B 逐句核过。
本文件的内容是讨论与推理，**实测过的只有两处**：第 2.1 节 tag 一条引的探针；第 4 节"声明时的检查"里 `Pattern.unify` 的那条提醒（探针 `Extraction_Termination_Probe.thy`）。
另有第 4 节一条出自 agent team 的报告，它的 Python 原型跑过。
第 4A 节出自五轮 agent team 的设计；它的数字出自团队的 Python 模型与模拟器，没有在 Isabelle 里跑过，concept B 也没有重跑。

## 0. 术语

- **结构项**：concept fact `C t` 里的 `t`。
- **宿主**：体内实例 `\<S>.sub H` 里的 `\<S>`。
- **`if` 子句**：`concept_instance` 命令里 `if` 后面的每一条，是这个实例成立的条件。
- **实例上下文**：每个 `concept_instance` 自动得到的块，证明结束后在 theory 层用 `context C.x begin … end` 打开
  （命令本身不带 `begin`，作者 2026-11-18 在 concept C 会话定，C 区 5.1）。
- **assumption destruction**：一条 fact 进入上下文时做的整件事，分两个阶段（第 2 节）。
  这条 fact（拆开 `∧`、`∀`、最外层的 `⋀` 之后，第 2.1 节）是 concept fact，或有 extraction rule 对得上的命题。
  第一阶段按实例的声明与 extraction rule 把它拆开；第二阶段是激活。
  接口、去重、命名等细则在分册 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 2 节（那一节还没有按本文件改，第 9 节）。
- **激活**、**激活列表**【作者 15:43 的词】：每个 concept 记一个激活列表；assumption destruction 走到一条 concept fact `C t` 时，
  把 `C` 的激活列表对 `t` 实例化、化简、去重，放进 intro table（第 2.2、2.3 节）。
  这条 fact 进表前若被补强过，用的是补强之后进表的每一条各自的 concept 的激活列表（第 2.5 节）。
  2026-11-21 15:27 起，别的进 intro table 的路也在进表时激活（第 2.2 节"每条进表的路都在进表时激活"）；
  用户登记的、导入进来的带 concept 条件的规则除外（作者 2026-11-22 03:57，同一条）。
  【这个例外已被推翻：作者 2026-11-27 04:06:08 UTC「2. B：带 concept 条件的规则登记或导入时也拆、也激活，推翻我 2026-11-22 03:57 的线。可以」，
  06:04:04 UTC「赞同有 concept 前提的 fact 也处处拆、激活」；现行的在入口计划 2.2、3.1。本文件下面凡写"有 concept 条件的不激活"的地方都照此作废。】
  另一处除外：selector Simpset 自己化简时收进来的前提只放进 simplifier 的本地表，不激活（作者 2026-11-22 17:14，第 4A.6 节）。
  这样得到的 fact 本文件叫**激活出的 fact**；它作为 intro table 的条目时，`CONCEPT_FACT_SEARCH_PLAN.md` 叫它**激活得到的条目**，本文件说到条目时也用这个叫法。
- **extraction rule**【作者 16:54「extraction rule 这个叫法可以」】：用户用 attribute `[concept_extraction]` 声明的规则，
  告诉 assumption destruction 怎样从一条不是 concept fact 的命题里拆出 concept fact（第 4 节）。
- **段名**【**2026-11-23 去掉了**：attribute `[concept_extraction]` 不带参数，拆出的 fact 不起名；第 4 节"段名"。下面三行是此前的定义，留作经过】：
  extraction rule 声明时可以带的那个名字（`[concept_extraction A]` 里的 `A`），拆出的 fact 叫"来源名.段名"（第 4 节）。
  结论是另一个关系的规则除外：拆出的那条关系 fact 不起名，它下面的名字照旧带这一段（第 4 节"段名"）。
  "段名"是 concept B 的叫法；作者 2026-11-21 03:03 说的是「加一个名字」。
- **实例项**：以实例常量为头的结构项，如 `G.sub H`（即 `group.sub G H`）。也说"实例造的结构"（concept B 的说法，作者 2026-11-21 05:09 引用过）。
- **补强**【作者 2026-11-21 03:34 的词「自动补强」】：一条结论为 `C t` 的定理进 intro table 时做的动作，`t` 是按 `D` 声明的实例项。
  结论推不出 `D t` 时，前提不动，由它再得到一条结论是 `D t` 的定理放进表里；原来那条若被新的蕴含就不留，否则两条都留。
  结论本来就推得出 `D t` 的不动（第 2.5 节）。
  【实现，concept B 的设计，2026-11-22，`Q09_resolution_v4.md`】"`t` 是实例项"在 `u` 上判：`u` 是结构项化简之后再去掉谓词下面直接套着的截断
  （B 区文件 `CONCEPT_B_FACT_PLAN.md` 7.1"给出 selector-normalized form 的函数"）。`C` 下面的截断剥不掉、selector-normalized form 里还留着它时，原来那条留着，另添结论是 `D u` 的那条，
  `C` 是 `D` 的严格祖先时也这样（第 2.5 节）。
- **ordinary fact**【作者 2026-11-21 06:28 定的词，见配置项 `concept_extraction_ordinary_fact_limit`】：assumption destruction 拆出的、不是 concept fact 的 fact（第 4 节）。
  【2026-11-22：那个配置项撤掉了（第 4A.3 节）；这个词留着。】
- **header 假设**：concept 的 header 里 `assumes` 写的每一条假设，不限形状。
  2026-11-21 之前本文件把它限定为 concept 形状的假设；那句限定写于有 extraction rule 之前，作者 2026-11-21 09:44 确认每条都算（第 2.3 节）。分三种：
  - **直接说 `\<S>` 的**：形如 `D \<S>`，如 `cm: "comm_monoid \<S>"`。各区文件把它当作一条 parent 边（A 区 2.1）。
  - **说别的结构的**：是 concept fact 而结构项不是 `\<S>`，如 `sub: "\<S>.sub H"`（读作 `group (\<S>.sub H)`）、`q: "\<S>.quotient N"`。
  - **不是 concept fact 的**：如 `ext: "sub field K L"`，`K`、`L` 是这个 concept 的字段。
    有 extraction rule 拆得动的，拆出的 concept fact 进激活列表、并进 static notation table；拆不动的什么都不贡献。
  作者 16:11 说的"其余的 assumptions"，本文件写作"其余的假设"，指后两种。
  （把第三种也算在"其余的假设"里是 concept B 的读法；他 16:11 说这句话时还没有 extraction rule。）
- **走过第一阶段的命题的集合**：每个上下文记的一个集合，里面是在这个上下文里走过 assumption destruction 第一阶段的命题：
  第一阶段开始时的那条命题，不论它是不是 concept fact；以及第一阶段走到的 concept fact。
  第一阶段的去重查它，不查 intro table（第 2.1 节）。它没有另起名字，本文件每次都写全称。
  【2026-11-22：记哪些命题、各带什么状态，现在照第 4A.4 节：进来的 fact 自己总是记，带"没有封顶"或"在上限 n 处封顶"的状态；
  它的合取支与走到的 concept fact 只在拆完了时才记。】
- 【2026-11-30：下面"停机的设计用的词"是 2026-11-22 那套设计的。随检查去掉、不再用的：较严的检查与放宽的检查、记录、同一种、变大、包含与来源、
  不通过检查、放到一边、label tree 与 label、参数组、类别、标记、第一遍、第二遍、放到一边的 fact 的单子、它带着的记录。
  现行的词与新加的几个（大小的上限、一段、一圈、扣一条规则）在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 的"术语"里；
  "完整的与被截断的激活列表"随 2026-11-30 的数法不再用（那份文件的记录文件第 2 节）。
  那份文件也说"变大"，意思不同：这里的"变大"是"比链上更早的一条 fact 大的一份"，那里的是"重复一圈时变量的值越来越深"。】
- **停机的设计用的词**（2026-11-22，定义都在第 4A 节，这里只列出处；括号里是报告里的英文）：
  - 第 4A 节开头：**一次拆**（traversal）、**进来的 fact**（root、stated fact）、**节点**（node）、**链**（path）、**关系 fact**（relation fact）、
    **进表那一步**（the intro-table step）、**较严的检查**与**放宽的检查**（the round 3 check；本节的检查）、**内部调用**（one-call use）。
  - 第 4A.1 节：**记录**（record；只指沿链的那一份）、**同一种**（of the same kind）、**变大**（grows；larger copy）、**包含**与**来源**（contains；source）、
    **不通过检查**（fails）与它的后果**不再往下走**（not taken further）、**放到一边**（set aside）、**拆过的命题的表**（the table of what was taken apart）、
    **头**、**键**（key）、**label tree** 与 **label**、**参数组**（argument tuple）、**类别**（报告里的 sort，不是 Isabelle 的 sort）。
    记录里的**标记**（flag）只指"这一部分里已经有一条变大过"。
  - 第 4A.2 节：**轮**（round）、**第一遍**、**第二遍**（the first pass、the second pass）、**放到一边的 fact 的单子**（the list of set-aside facts）。
  - 第 4A.3 节：**计数**（a fact's count）、**后续工作**（further work）。上限指配置项 `concept_extraction_limit`。
  - 第 4A.4 节：**封顶**（capped at n）、**拆完了的**与**没有拆完的**（complete、incomplete；"拆完了的"是第 2.1 节原有的说法）。
  - 第 4A.5 节：**被上限拦下的工作**，有三样：**被上限拦下的关系 fact**（评审报告里的 pending item）、**欠着后续工作的激活结果**（pending result）、
    **实例项没有拆的 concept fact**（2026-11-23 加）；它们记在**被上限拦下的工作的表**里；
    **它带着的记录**（stored record）、**记在谁的名下**（报告里的 keys）、**碰到表项**（meets an entry）、**接着做**（continuation）。
    2026-11-22 写的**从头重拆**（照现在的表重走一遍；评审报告里的 re-run 指它）2026-11-23 起不再有。
    2026-11-24 起另有两样：封顶的 fact **存下的数据**
    （把它记成封顶的那次拆开始之前的上下文数据，那次拆不是再用时的重拆；第 4A.5 节"存什么"）；
    调大上限后再用它时的**重拆**（在那份数据的私有副本上照新的上限拆一遍；
    修复小组的报告与第四轮复审报告里的 re-run 指它，与上面的"从头重拆"不是一回事）。
    把重拆的结果并进现在的上下文的那一步叫**合并**（规矩是第 4A.5 节"再并进现在的上下文"的六条；与"合并 notation 表"无关）。
    每一项被上限拦下的工作还带着**记下它的那条 fact**（2026-11-24 加）。
- **tag**：Isabelle 定理上可以带的标记（`Thm.tag_rule`）。assumption destruction 已经处理过、或它自己产生的定理带一个专门的 tag，
  `note_thmss` 的钩子见到就放过（第 2.1 节）。现在的设计里没有哪条定理带它（第 2.1 节 tag 一块）；机制留在代码里。
- 一条 concept fact 可以有三种去处，本文件分开说，不用"登记"这个笼统的词：
  **进 intro table**（`concept_fact` 查的表）；**挂 `[intro!]`**（classical 工具的规则集）；
  **作 notation 的来源**（解析符号时，拿它所属 concept 的 static notation table，以它的结构项去查）。
- **合并 notation 表**（下文也写作"并表"）：专指声明 concept 时把别的表并进它的 static notation table 的那一步（D 区 6.3"构造"）。
- **退役的词**，不再用：
  - **opening the defining context**：作者 2026-11-19 11:25 起的名字，指打开 concept 的块时为 `\<S>` 做的整个动作。
    作者 15:59：「……于是不再有 "openning concept context" 这种机制，一切统一为 assumption destruction 你觉得如何？」；concept B 16:02 赞同。
  - "清单"（concept B 用过的词）与 `concept activation`（作者 2026-11-19 10:40 提、11:25 自己改掉的名字）。
    现在的"激活"是另一件事：不是打开块时的一步，而是 assumption destruction 的第二阶段。
  - `[concept_dest]`：`[concept_extraction]` 的旧名（第 4 节）。

## 1. 本质

- 一条 concept fact 进入上下文，不论它是 `assume`、`lemma … if`、打开 concept 的块时的那条假设，还是打开实例上下文时的那条假设，
  走的都是同一个 assumption destruction：先把它拆到各条 concept fact，再对每条 concept fact 做激活。
  作者 15:59：「激活作为 assumption destruction 的最终对每个 concept fact 叶子的处理
  于是不再有 "openning concept context" 这种机制，一切统一为 assumption destruction 你觉得如何？」；concept B 16:02 赞同。
- 打开 concept 的块、打开实例上下文，都没有自己的"往上下文里放 fact"的机制（第 3、5 节）。
  所以块里与块外得到的 fact 相同。作者 2026-11-19 16:23：「这样 concept context 下的行为跟 assumption destruction 下的行为更统一」。
- concept 的 header 假设有两半后果，都在定义 concept 时备好，用在不同的时刻：
  - 它带来的 concept fact：记进激活列表，在第二阶段放进 intro table（第 2 节）。
  - 它带来的 notation：并进 static notation table，在一条 fact 作 notation 的来源时生效（第 6 节）。

## 2. assumption destruction 的两个阶段

作者 15:43：
「assumption destruction 是递归的，一路到 `group G` 等叶子后先把他们挂进 intro table，annotation table，然后进行第二阶段的激活」。

走一遍的例子。X 的 header：

```isabelle
concept 'a X = "'a group" + N :: "'a set" + assumes q: "\<S>.quotient N"
```

实例 `quotient` 有子句 `normal: "group (\<S>.normal N)"`。证明里 `assume a: "X G"`：
- 第一阶段：`X G` 进 intro table、挂 `[intro!]`、名字是 `a`、作 notation 的来源（X 的整张 static notation table 以 `G` 实例化后生效）。
  它的结构项是变量，没有可拆的。
- 第二阶段：X 的激活列表在 `G` 上实例化、化简，`group (G.quotient (X.N G))` 与 `group (G.normal (X.N G))` 进 intro table。
  【concept B 的说明，作者没有看到过；2026-11-22 维护】这里只举了两条。照现在的规矩进表的还有 `group (G.sub (X.N G))`，
  见第 2.3 节"列表里存的是什么"一条后面的说明。

### 2.1 第一阶段：拆

- 递归地拆到各条 concept fact：合取、`∀`、最外层的 `⋀` 先拆开；结构项以实例常量为头的，用实例的 destruction lemma 拆出宿主的 fact 与各条 `if` 条件；
  不是 concept fact 而有 extraction rule 的命题，照 extraction rule 拆（第 4 节）。细则在分册第 2 节。
  【实现，concept B 的设计，2026-11-22，`Q09_resolution_v4.md`】"结构项以实例常量为头"在 `u` 上判，不论谓词 `C` 是什么
  （`u` 见 B 区文件 `CONCEPT_B_FACT_PLAN.md` 7.1"给出 selector-normalized form 的函数"）；destruction lemma 的前提 `concept (实例项)` 由那个值带着的 `concept u` 填。
  此前没有哪一句让第一阶段在判头之前剥掉谓词下面的截断。例：`sub` 是 `group` 体内的实例，假设是 `monoid (monoid.truncate (K.sub H))`；
  化简不动 `monoid.truncate (K.sub H)`，头是 `monoid.truncate` 而不是 `sub`，于是既拆不出 `group K` 也拆不出各条闭合的事实，而 `monoid (K.sub H)` 两样都拆得出。
  现在它的 `u` 是 `K.sub H`，照 `monoid (K.sub H)` 一样拆。在 `u` 上判不依赖 `C` 的规则推没推出来。
- 走到的每条 concept fact：进 intro table；按调用处的规矩挂 `[intro!]`（分册第 2 节"接口"里各调用处的开关）。不起名（下面"不起名"一块；2026-11-23 之前这里还有"起名"）。
- 作 notation 的来源，是对进来的那条 fact 做的，不是对拆定理走到的每条 fact 分别做的：在开关打开的调用处，
  把进来的那条 fact 写出来的样子交给在项上拆的那个函数，由它读出各个来源与深度（B 区评审 B8；第 6.2 节）。
- 2026-11-21 起的两处（第 2.5 节）：实例的 destruction lemma 的前提写成 `concept (实例项)`，所以手上是哪个 concept 的 fact 都拆得动；
  一条 concept fact 放进 intro table 的那一步先做补强。

**不起名：assumption destruction 一个名字都不绑**【已定，作者 2026-11-23 16:14、16:23 UTC；写入的许可是 16:45 UTC「请写计划并维护，proof read，如有需要启动方案评审」】。
- 作者 16:14：「那我现在建议干脆一个都不绑定了，直接统一走 `[of_concept]` 你觉得如何？」；concept B 赞成。
  16:23：「确认 concept_implications 也没有了」「确认 实例上下文里的短名也不绑」。
- 规矩：
  - 进来的 fact 自己的名字是用户起的，照旧（`assume s: "group (G.sub H)"` 的 `s`）。assumption destruction 不再往上下文里 note 任何东西。
  - 拆出的 concept fact（宿主的 fact、concept 形状的 `if` 子句、extraction rule 拆出的）照旧进 intro table、照旧激活，没有名字。
  - 拆出的不是 concept fact 的条件（如 `closed`）不留在上下文里。有 extraction rule 对得上的照旧接着拆（第 4 节"怎样拆"），拆完同样不留。
  - `concept_implications` 这个名字没有了。
  - 实例上下文里不带前缀的本地名字（`ambient`、`closed`）也没有了（第 5 节第 3 项）。
  - extraction rule 的段名去掉了（第 4 节"段名"）。
- 用户要拆出的某一条时，写全局的 destruction lemma，把手上的 fact 填进去：
  - `group.sub.closed[xOF s]`，`s` 是关于 `G.sub H` 的任何一个 concept 的 fact（第 2.5 节"后代的 fact 可以填祖先的前提"）；
  - 或 `group.sub.closed[of_concept "group (G.sub H)"]`：先用 `concept_fact` 证出引号里的 concept fact，再照 xOF 填（E 区文件 5.3；fact 没有名字时也能用）；
  - 套了几层时一层一层接：手上是 `t: "group ((G.sub H1).sub H2)"` 时，`group.sub.closed[xOF group.sub.ambient[xOF t]]` 是 `H1` 在 `G` 里的那一条；
  - 实例上下文里写 `closed[of_concept _]`（第 5 节第 3 项）。
- 起因与经过（都在 2026-11-23，concept B 的会话）：复审查出名字有没有会随上限变（接着做出来的东西绑不绑名字，第 4A.5 节）。
  作者 14:35 先定接着做的不绑、并提议"计数不超过 50 才起名"；15:13 改提「只去 bind the concept instance, concept 自己的，以及 major ancestors 的，除此外不 bind」；
  15:58 至 16:08 又谈过"已经绑过的不再绑"与一个名字下几条定理算一组；
  16:12 他问：「如果我们现在完全不做 name binding, 其实 sub.group 中的 closed fact 也是可访问的，只是是全局模式对吗？」，concept B 答对；
  16:14 他提议一个都不绑，16:23 确认了范围。中间的几种做法都没有写进过本文件。
  15:13 那条消息里随起名一起提的另一半没有写进本文件，**他 2026-11-24 03:20 UTC 撤回了**。他 15:13 的原话：
  「可以对 intro table 也特例一下，concept instance, concept 自己的，以及 major ancestors 的不计入 the step limit 这样它们始终会被激活？」
  concept B 2026-11-24 03:19 UTC 报他"这一句没有写进计划，等你定"；他答：
  「很好，由于我们不再绑定 the facts' name binding，我撤回我之前说的话，整个激活策略还是按照之前的设计走」。
  所以计数照第 4A.3 节不变：进来的 fact 自己的实例项拆出的各部分照规则的产出数；激活列表本来就不数、不截。
  【2026-11-30 16:11:48 UTC 起激活列表要数：每得到一条 concept fact，数 1 加它的 concept 的列表的条数（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节）。
  2026-12-05 04:26:44 UTC 作者改成：数 1 加这次激活真正化成 selector-normalized form 或存下的条数，闸跳过的条不数，两个默认值不动（同一节）。】
- 代价：写起来长，要写出是哪个实例的 destruction lemma；这些条件不再是上下文里的 fact，Sledgehammer 要靠选中全局的 destruction lemma 才用得上
  （它对这类引理是否开箱即用，没有核）。`auto`、`simp` 不受影响：它们本来就只用 simpset、claset 里的与 `using` 交进来的
  （这一句是照 Isabelle 的一般行为说的，没有在 concept 的原型上试过）。
- 随之作废的（下面各处的旧文字留作经过，标了日期）：本节"名字有没有，取决于先后"与"不是 concept fact 的条件不查重"两条；tag 一块里为起名而 note 的那一种；
  第 4 节"段名"一块里此前的规矩；第 5 节第 3 项的旧规矩（起不带前缀的本地名字）；分册第 2 节讲名字的各条；B 区文件 10.1 第 8 组报错。
- 【concept B 的说明】去重（下面）不受影响：它管的"起名"没有了，管的另三样（作 notation 的来源、挂 `[intro!]`、拆）照旧。

**去重：走过第一阶段的命题不再走**【已定，作者 2026-11-21 09:33】。
每个上下文记一个集合，里面是在这个上下文里走过第一阶段的命题，记的是它进来时的样子（concept fact 是结构项化简之后的样子）。
【concept B 的说明；这两点 2026-11-21 09:32 向作者讲过】"进来时的样子"是相对补强说的：记的是补强之前的命题，
如 `monoid (G.sub H)`，不是补强得到的 `group (G.sub H)`（第 2.5 节）。括号里说的是 concept fact 的结构项先化简再记。
【实现，concept B 的设计，2026-11-22，`Q09_resolution_v4.md`；它偏离上面 09:32 向作者讲的那句。
concept B 2026-11-22 向作者报过两次（汇报十二个小问题的结果时，与列"本应由他决策"的清单时），他没有单独表态】
集合存的是键：concept fact 的键是它照 `CONCEPT_FACT_SEARCH_PLAN.md` 3.1 化成的 form 的命题，就是结构项化简之后、连谓词下面剥得掉的截断也剥掉；
别的命题的键仍是它的 β-η 范式。所以只差谓词下面剥得掉的截断的两种写法（如 `comm_group (group.truncate G)` 与 `comm_group G`）算同一条命题：
后到的那条整条跳过，不另起名；它的 `[intro!]`、拆出的部分与表里的条目，先到的那条已经给了。这与已定的"名字有没有，取决于先后"是同一类后果。
（2026-11-23：不起名之后，上一行的"不另起名"与最后一句没有对象了；整条跳过不变。）
键怎样造、谁能造，见 B 区文件 `CONCEPT_B_FACT_PLAN.md` 7.1"集合的键"。
【concept B 的说明，作者没有看到过】不是 concept fact 的命题，记的是照第 4 节化成 β-η 范式之后的样子。
它与 intro table 的上下文部分放在一起：嵌套的块继承它，块结束时丢掉。
集合里记两种【已定，作者 2026-11-21 11:44 对 concept B 转述的复审 `wf_4cc37b46-76d` 的建议：「按你建议来」】：
- 第一阶段开始时的那条命题，不论它是不是 concept fact。
- 第一阶段走到的 concept fact。

【2026-11-22：第 4A.4 节收窄了这两种。进来的 fact 自己总是记，并带"没有封顶"或"在上限 n 处封顶"的状态；
它拆开 `∧`、`∀` 得到的各部分与走到的 concept fact，只在拆完了时才记。下面"开始时的命题"一条里"拆开 `∧`、`∀` 之后的各部分"都记的说法随之改了。】

【concept B 的说明，出自复审的裁判；2026-11-21 14:39 向作者说过（当时只说了 `∧`、`∀`，没有说 `⋀`），他没有表态】"开始时的命题"包括进来的 fact 本身，也包括由它得到的各条，都记：
- 进来的 fact 本身（带着最外层的 `⋀`，如果有）；
- 去掉最外层的 `⋀` 之后的那条定理（没有 `⋀` 时就是前一条）；
- 拆开 `∧`、`∀` 之后的各部分。

【concept B 2026-11-22 改措辞，`Q11_resolution_v5.md`：去掉 `⋀` 得到的定理仍算进来的 fact 本身（分册第 2 节"接口"的步骤 (1)），不再叫"部分"；记哪些命题与改之前相同】

规矩合成一句：一条命题在一个上下文里至多走一次第一阶段。
【2026-11-22：这一句现在有三处例外（第 4A.4、4A.5 节；第三处 2026-11-24 加）。没有拆完的命题不记进集合，再来时再走一次；
记成在上限处封顶的 fact，调大上限后它自己再进来时接着做记在它名下的被上限拦下的工作（2026-11-23 起；此前写的是从头重拆）。
2026-11-24 起后一处是：从它存下的上下文数据起，照新的上限重拆一遍，再并进现在的上下文（第 4A.5 节"封顶的 fact 调大上限后再用"）。
2026-11-24 起的第三处（第 4A.4 节"记着的命题再来时"，第四轮复审报告 C1）：
没有封顶的 concept fact，表项名下还记着被上限拦下的工作时，再来时当作它不在集合里，再走一次第一阶段。】
拆出来的、不是 concept fact 的条件不记（下面"不是 concept fact 的条件不查重"一条）。

一条 fact 进来、或一条 concept fact 被拆出来时，查两个地方，各管各的：
1. 先查这个集合，它管第一阶段。命题已在里面：整条跳过，不作 notation 的来源、不挂 `[intro!]`、不拆（2026-11-23 之前这里还有"不起名"；现在本来就不起名）。
   不在：走第一阶段，并把命题记进去。
   【concept B 的设计，2026-11-22，`Q11_resolution_v5.md`】查"走过第一阶段的命题的集合"时，进来的 fact 用去掉最外层 `⋀` 之后的那条去查（没有 `⋀` 时就是它自己）：
   它仍算进来的 fact 本身（分册第 2 节"接口"的步骤 (1)）。记哪些命题不变（上面"开始时的命题"一条）。
   这样，一条定理与它去掉最外层 `⋀` 之后的样子（Isar 的规范化最后一步做的就是这个，`raw_simplifier.ML:1553`）在这里得到同样的回答。
   【2026-11-22：集合里记着的命题再来时分几种情形，见第 4A.4 节"记着的命题再来时"。
   2026-11-24 起，没有封顶的 concept fact 表项名下还记着被上限拦下的工作时不跳过（第四轮复审报告 C1）。】
2. 放进 intro table 时查 intro table，它管进表与激活。表里已有一模一样的：不重复放，也不再激活（第 2.2 节）。
   补强之后进表的若是两条，两条分别查（第 2.5 节）。
   【2026-11-22：这时还把被上限拦下的工作接着做，见第 4A.5 节"碰到表项"。】

集合里记的第二种"走到的 concept fact"与第 1 步的"记进去"，碰到总量上限时有一处细化：只记拆完了的
（下面"碰到总量上限时集合里留什么"，concept B 的设计）。【2026-11-22：现在的规矩在第 4A.4 节。】

作者 09:33 对"另开这个小集合，第一阶段的去重查它"：「1. 赞同」（"小集合"是 concept B 当时口头的说法，本文件写全称）。
- **为什么不能再查 intro table**（评审 `wf_2cb5c098-160` 查出的）。去重要回答的是"这条 fact 走过第一阶段没有"。
  以前进 intro table 的 fact 都走过第一阶段，查表就够。现在表里另有两种没有走过第一阶段的条目：
  - 激活放进来的（第 2.2 节）。例：`assume "X G"` 之后表里有 `group (G.quotient (X.N G))`；
    再写 `have q: "group (G.quotient (X.N G))"`，查表的话它被整条跳过，`q` 不被拆，没有 `q.ambient`、`q.normal`。
    （2026-11-23：不起名之后 `q.ambient`、`q.normal` 本来就不再有，这个例子不再说明问题；这条理由现在靠下面补强的那个例子。）
  - 补强得到的（第 2.5 节）。例：`assume m: "monoid (G.sub H)"` 之后表里是 `group (G.sub H)`，走过第一阶段的是 `monoid (G.sub H)`；
    再写 `assume g: "group (G.sub H)"`，查表的话它被整条跳过，`g` 不作 notation 的来源，group 才有的符号在 `G.sub H` 上读不出来。
- **为什么进来的命题不论形状都要记**（复审 `wf_4cc37b46-76d` 查出的；Isar 的做法 concept B 读源码核过）。
  Isar 会把同一条假设反复交给钩子：`from s`、`using s`、`note s2 = s` 引用它时各交一次；lemma 的 `assms` 是把全部前提再交一次；`case` 的名字也是。
  `assume s: "sub group H K"` 不是 concept fact。集合里若只记 concept fact，它每次重复交来都重走一遍第一阶段：
  再拆一遍；碰到总量上限时再警告一遍。
  【2026-11-22：warning 撤了（第 4A.3 节），"再警告一遍"这半句没有对象了；"再拆一遍"这个理由仍在。】
  （原先这里还有第三样：extraction rule 的结论是关系而又带段名时，会起出 `assms.X`、`s2.X` 这样的名字。
  作者 2026-11-21 16:59 定了这种关系 fact 不起名，第 4 节"段名"，这一样没有了。）
  记了之后它与 concept fact 一样：`note s2 = s` 什么都不起。
  2026-11-21 09:33 至 11:44 定的是"集合里是 concept fact 的命题"（第 7 节）；本节 10:40 至 14:25 照它写。
- **为什么不是在 intro table 的条目上加一个记号**（concept B 的说明，2026-11-21 向作者讲过）：
  `assume m: "monoid (G.sub H)"` 之后表里只有 `group (G.sub H)`，没有 `monoid (G.sub H)`。
  再写 `note m2 = m` 时查不到 `m` 走过第一阶段，会又拆一遍、起出 `m2.closed`，与下面作者接受过的行为不符。
  （2026-11-23：不起名之后"起出 `m2.closed`"没有了；"又拆一遍"仍是理由。）
- **名字有没有，取决于先后**【**2026-11-23 作废**：assumption destruction 不起任何名字，见上面"不起名"一块；这一条到"接受先无名后有名的别扭处"为止留作经过】。走过第一阶段的命题不再起名。
  评审的裁判建议改成"走到的 fact 自己的名字照起"，作者不采纳：2026-11-21 09:26「不是，我觉得去重是很好的呀」；
  09:33 对"名字照你的意思不动：走过第一阶段的命题不再起名，第 5 节第 3 项加一句说明"：「2. 好」。
  - 先有 `g: "group K"`，再 `assume s: "sub group H K"`：有 `s.A : group H`，没有 `s.B`，因为 `group K` 走过第一阶段了。要用就写 `g`（第 4 节"段名"）。
  - `context group.quotient` 里没有 `normal.ambient`（第 5 节第 3 项）。
  - 这与作者 2026-11-13 接受的是同一类：`note s2 = s` 不会得到 `s2.closed`；
    `assume "group (G.sub H)"` 之后再 `assume s: "group (G.sub H)"`，`s.closed` 不存在（分册第 2 节"去重"）。
    作者 2026-11-13 07:47：「好的，这个去重方案基本确认」「接受先无名后有名的别扭处」
    （那时的会话现在叫 concept D，转录 `f5beceb2-9619-4f63-a018-de3b65273f48.jsonl`，concept B 2026-11-21 核过）。
- 【2026-11-23 作废：不是 concept fact 的条件不再起名，也不留在上下文里，见上面"不起名"一块；下面三行留作经过】
  不是 concept fact 的条件不查重（concept B 的说明，2026-11-21 09:32 向作者说过；与此前的行为相同）：它们在所属的那条 concept fact 被拆时起名。
  例：`a: "group (G.sub H)"` 之后再 `assume s: "comm_group (G.sub H)"`。`comm_group (G.sub H)` 是新的命题，照常拆；
  拆出的宿主 `group G` 走过第一阶段了，没有 `s.ambient`；`s.closed` 有，它与 `a.closed` 是同一条命题的两个名字。
- 比两条命题是不是同一条的办法照分册第 2 节"去重"：没有 schematic 变量的按 aconv；带 schematic 变量的，只差变量改名就算同一条。
- **碰到总量上限时集合里留什么**【concept B 的设计，没有试过。起因是复审 `wf_4cc37b46-76d` 查出的一处缺口。
  作者 2026-11-21 14:51 把它交给 concept B：「这里交给你去自行设计吧，如有需要 run Opus agent team 来讨论」；
  concept B 同日 14:53 向他报了设计（没有起 team）；作者 2026-11-21 16:06 准许写入：「可以，但写完后要 run Opus agent 校对以及考古」（全句在文件头）。
  它不是作者逐条批的；14:53 那条消息里没有的部分在下面标明】。
  【**这一条由第 4A.4、4A.5 节取代**（那两小节的做法仍有效，随 2026-11-29、2026-11-30 的方案改的地方在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 10 节）；
  下面的文字留作经过。变了的有：
  两个总量上限撤了，现在只有一个上限 `concept_extraction_limit`；到上限时 2026-11-29 起默认给 warning；
  "没有拆完"指被上限停下的（2026-11-22 至 2026-11-29 之间还指被检查拦下的，检查已去掉）；
  进来的 fact 的合取支也只在拆完了时才记；
  被上限停下的进来的 fact 记成"在上限 n 处封顶"，调大上限后它再进来时在同一个上下文里接着做记在它名下的，不绑名字（2026-11-23 起；此前是从头重拆；2026-11-24 起是从存下的数据重拆一遍再并进来）；
  一条 concept fact 即使没有东西可拆，它的表项名下还记着被上限拦下的工作时也算没有拆完；
  记成封顶的 concept fact 在别的拆里被跳过时，仍算碰到它的表项；
  theory 层与判断宿主前提的各处不看外层上下文的集合（它们从自己的上下文、空的集合开始）。
  这里列的不全，以第 4A.4、4A.5 节连同那份文件的第 10 节为准。下面最后一点（selector Simpset 的一次调用到达步数上限不算碰到上限）不变。】
  集合里留两种：一次拆开始时的命题；这次拆里拆完了的 concept fact。
  【concept B 的说明，作者没有看到过】结构项不是实例项、没有东西可拆的 concept fact，走到就算拆完。
  （2026-11-22，`Q09_resolution_v4.md`："结构项是不是实例项"也在 `u` 上判，同本节第一条。）
  碰到上限时还没有拆完的不留：排在队里还没轮到的，和正拆到一半的那一条。
  它们照常留在 intro table 里、照常激活（第 4 节"总量上限"），只是不算走过第一阶段。
  - 例：`assume s: …` 拆到一半碰到上限，队里还有一条 `F` 没有拆。之后用户自己写 `assume b: "F"`：
    `F` 不在集合里，所以 `b` 有自己的第一阶段和自己的一份额度，它的宿主和条件照常拆出、起名。
    若把 `F` 留在集合里，`b` 会被整条跳过，`F` 的宿主和条件再也拆不出来，而搜索不会往下推
    （这半句 14:53 的消息里没有，它的意思 concept B 2026-11-21 11:39 向作者说过）。
  - 【实现，作者没有看到过】做法：拆定理的那一遍里，一次拆自己的"拆过的不再拆"（第 4 节"怎样拆"）用它自己的记录，
    开始时抄一份上下文的集合；拆结束时，把开始时的命题与拆完了的 concept fact 记回上下文的集合。
    在项上拆的那一遍不查这个集合（本节下面"不作 notation 的来源"一条），与这一条无关。
    【2026-11-22：这里说的"它自己的记录"现在是每条进来的 fact 各一张"拆过的命题"的表，同一个 name binding 的几条定理不共用（第 4A.1 节）。】
  - 开始时的命题即使被上限截断也留着：在同一个上下文里照同样的上限再拆一遍，会在同一处截断，还会再警告一次。
    随之的一处后果：用户调大上限之后，同一条命题要在新的上下文里才拆得更深。
    【2026-11-22：后一句被取代。调大上限之后，这条命题自己再进来时在同一个上下文里接着做被上限拦下的工作
    （第 4A.5 节；作者 2026-11-22 13:21 对那个例子答「对」；2026-11-22 写的是从头重拆，2026-11-23 改成接着做）。
    2026-11-24 又改：它自己再进来时，从它存下的上下文数据起照新的上限重拆一遍，再并进现在的上下文；
    别的 fact 碰到表项时仍是接着做（第 4A.5 节"封顶的 fact 调大上限后再用"，作者同意的）。】
  - 【concept B 的设计，2026-11-22，`Q01_resolution_v7.md` R4；写入的许可是作者 2026-11-22 16:28「与停机方案无关的那一批，可以先写进计划并维护，启 proof read」。
    作者看到过的只有第一点的大意（concept B 2026-11-22 15:19 向他讲的：照写的样子进表、照写的样子判断拆不拆与激活，不算被上限截断，再提时认得出）；其余各点他没有看到过】
    selector Simpset 的一次调用到达步数上限（B 区文件 7.1"selector Simpset 的一次调用有步数上限"），不算本条说的"碰到上限"，不是一次截断。
    - 那次调用交回输入，这条 concept fact 就照"selector Simpset 没有改动它的结构项"处理：照写的样子进 intro table，键取写的样子的头；
      头是实例常量才拆；补强照这个头判；激活把列表在写的样子的项上实例化。剥截断照做，那是一步固定的规则，不是一次调用。
    - 对走过第一阶段的命题的集合，它算拆完了的，照常记进去。理由：照写的样子它已经拆到头了；不记的话，以后每次再提它，整个第一阶段都要重走一遍，它拆出的每一部分、每条激活结果各一次调用。
    - 同一条 fact 再交进来时（`using s`、`note s2 = s`）：查集合之前要先化简，那次调用又到达上限、交回同样的输入，输入在集合里，于是认得出、整条跳过。代价是每次一遍至多 N 步的调用。
    - 丢的是：只有化简之后才做得成的拆与补强，和目标化简之后头会变的那些查表。
    - 上面"写的样子"照 `Q09_resolution_v4.md` R5（连同 `Q09_review_round4.md` 的更正 4）读：它是 `CONCEPT_FACT_SEARCH_PLAN.md` 3.1 的 form 里第 1 步没有改动结构项的那一种，第 2 步剥截断照做；
      键是 `u` 的键，"头"是 `u` 的头（`u` 见 B 区文件 7.1"给出 selector-normalized form 的函数"）；集合里记的是这个 form 的命题。
      这个读法只管 concept fact 与目标 `C t`；不是 concept fact 的 `if` 条件等别的东西到达上限时，"照写的样子"就是字面的意思。
- 【实现；复审 `wf_4cc37b46-76d` 提的，同样是作者 2026-11-21 14:51 交给 concept B、同日 16:06 准许写入的】
  钩子留在 `Proof_Context.note_thmss`，不挪进更底层的 `Proof_Context.note_thms`。
  `have … if` 先直接调 `note_thms` 把全部前提绑到 `that` 上，再经 `note_thmss` 逐条绑各自的名字（`Isar/proof.ML:1089-1093`，concept B 读过源码）。
  钩子若在 `note_thms`，先走第一阶段的是 `that`，各条前提随后被当作重复跳过，拆出的名字就挂到 `that` 下面去了。
  （2026-11-23：不起名之后这条理由没有对象了；钩子的位置不因此改。）
  【2026-11-27：这一条被取代，留作经过。钩子现在的判据（上下文按命题建了索引的 fact）、
  位置（`Proof_Context.Indexed_Facts`，在 `add_facts` 里）与 Pure 另改的一行，写在 `CONCEPT_FACT_ENTRY_PLAN.md` 第 1 节；
  分册第 2 节"机制""对象"的写法同样被取代。
  本文件与 B 区文件别处说的"`note_thmss` 的钩子"，一律读作那个钩子；"经过 `note_thmss`"读作"建了索引"。】
- 【2026-11-22：下面这一条的顾虑变了。simp 的本地假设是内部调用，一次调用有它自己的集合，调用结束就丢（第 4A.5 节）；
  所以"离开作用域之后误挡"只可能发生在同一次调用之内。同一次调用之内怎样顾及 mask，后来由 `CONCEPT_FACT_ENTRY_PLAN.md` 4.2 定了（下一条）。】
- 【实现；细则定了，写在别处】simp 的本地假设那一路的条目带 mask（分册第 2 节"去重"(b)）：记进这个集合的命题也要顾及 mask，
  否则那条前提离开作用域之后会误挡后来的同一条命题。
  细则由 `CONCEPT_FACT_ENTRY_PLAN.md` 4.2 定了，那一节取代本条，已提交（`contrib/concept` `8086e4c`）；查出的毛病与作者的话也在那份文件第 4 节。
- 【concept B 的说明，作者没有看到过】第 1 步里的"不作 notation 的来源"，对拆出来的 fact 没有可跳过的东西：
  拆定理走到的 fact 本来就不另作来源，来源由在项上拆读出（本节开头第三条、第 6.2 节），而在项上拆不查这个集合。
  例：先有 `g: "group K"`，再 `assume s: "sub group H K"`。`group K` 走过第一阶段了，没有 `s.B`（2026-11-23 起本来就没有 `s.B` 这种名字；这里要说的只是它不再被拆）；
  但 `sub group H K` 写出来的样子照样读出 `K`，深度 1，它仍是 notation 的来源。
  所以这半句实际管到的只有一种：进来的那条 fact 自己的命题已在集合里。
- concept B 曾建议连这一种也照常作来源；作者 2026-11-21 11:12 不同意，concept B 11:15 撤回。这件事随 notation 的冻结一起定（第 8 节第 12 项）。

**系统自己 note 的 fact 带 tag，钩子见到就放过**【已定，作者 2026-11-21 09:44 提、10:20 定】。
作者 09:44：「直接给拆过的 thms 一个 tag，之后看到此 tag 不再拆分你觉得如何？」。
concept B 建议 tag 只打在系统自己 note 的 fact 上，用户自己的 fact 重复出现照旧查上面那个集合；作者 10:20：「按你建议来」。
- **现在的设计里没有哪条定理带 tag**；用户重复引用自己的 fact 照旧靠上面那个集合。定下 tag 时举的三种定理各自的去向：
  - `destruct_assms` 为起名而 note 出去的拆出的 fact（`s.ambient`、`s.closed`、`s.A`）：2026-11-23 起不起名，assumption destruction 不再 note 任何东西（上面"不起名"一块）。
  - 实例上下文里假设的 `concept (\<S>.sub H)`：用 `Assumption.add_assumes` 放进上下文，钩子见不到它，用不着 tag（第 5 节第 1 项）。
  - 绑在 `sub_axiom` 上的那一条：不带 tag。它照 concept 的块里 `C_axiom` 的做法经钩子去拆（第 5 节第 1 项）；
    照下面按用途的定义它两样都不是，它正是要经钩子走 assumption destruction 的那一条。
  后两条是 concept C 与 concept B1 2026-11-30 的约定（`CONCEPT_FACT_ENTRY_PLAN.md` 1.3，`CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节）。
  机制留在代码里（`concept_reasoner.ML` 的 `mark_handled`；钩子用 `is_handled` 放过带它的定理），`contrib/concept` 里今天没有地方调 `mark_handled`。
- `note_thmss` 的钩子见到带 tag 的定理，不把它当作进来的 fact。
- **tag 按用途定义：带 tag 的是 assumption destruction 已经处理过、或它自己产生的定理**
  【已定，作者 2026-11-21 13:01 对 concept B 的这条建议：「按你建议来」；这个说法出自复审 `wf_4cc37b46-76d` 的裁判】。
  concept 的块假设的 `C_axiom` 两样都不是，所以不带 tag：它正是要经钩子走 assumption destruction 的那一条（第 3 节；它 2026-11-23 由 `C_axioms` 改名）。
  上面标题里"系统自己 note 的 fact"是 10:20 时的说法，照字面会把 `C_axiom` 也包进去；以这一条为准。
- 分工的道理：tag 标的是一条定理，集合记的是一条命题。
  同一条命题的另一条定理（第二次 `assume` 的、重新证出来的）身上没有 tag，只能靠集合。
- 【实测，探针 `ai-artifacts/concept_unary_B_probes/tag_survives_note/Tag_Survives_Note_Probe.thy`，2026-11-21 经 isabelle-mcp 在 `HOL` 上跑；不提交】
  tag 经 `Proof_Context.note_thms`、按名字取出、再 note 一次、`Thm.transfer'`，都还在；
  经 `RS`、`[symmetric]`、`have … by (rule b)` 重新证出、`Thm.assume` 新造同一条命题的假设，都没有。
- 【实现】打 tag 的入口是 `Concept_Reasoner.mark_handled`，tag 的名字是 `concept_handled`；钩子里的判断是 `is_handled`（`contrib/concept` `834a9db` 的 `concept_reasoner.ML` 890–894、2721）。

### 2.2 第二阶段：激活

**定了：第 1 件（激活列表的条登记成倒着用的规则）一定做；怎样做在 `CONCEPT_ITEM_RULES_PLAN.md`（作者 2026-12-05 02:39:42 UTC，见下面"量过了，他定了"一句）**【此前：作者 2026-12-01 16:21:29 UTC 对 concept B2，引着下面三件里的编号：「赞同 2 批准；1 和 3 方向上同意，但 1 等量出来的数字再最终定」。
第 1 件是：激活列表的每一条条目登记成一条倒着用的规则，激活时只存下被 selector Simpset 的化简改写了的，带上 concept B1 的修正
（"会改写的常量"照 selector Simpset 本身判：往里加等式的那一个函数记下各条等式左边的常量；2026-12-01 16:13:16 UTC 讲给了他）；
第 2 件是为此先量；第 3 件在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.5；
2026-12-02 08:06:16 UTC 他对 concept B1：「等新类型层出来用时间定」，原话与它答的那一问在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.5】。
**量过了，他定了：第 1 件一定做，怎样做先研究、单独写成计划、走方案评审、再实现**【作者 2026-12-05 02:39:42 UTC；
原话在 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节"六项的状态"第 1 项，量到的数在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.5】。
新的计划是 `CONCEPT_ITEM_RULES_PLAN.md`（2026-12-05，方案评审过），现行的以它为准；下面的方向与迭代小组在它上面的结果是它的来历，早先量到的数出自有 record extension 的实现，不作依据。
- 依据：他的原则"尽量少用 concept extraction"（那份文件 3.5）；做法出自 `ai-artifacts/concept_less_extraction_2026-12-01/report.md` 2.1（不提交）。
- 方向：声明 concept 时，列表的每一条条目登记成 intro table 里一条倒着用的规则，登记一次；别的已登记的规则照字面够得着的条目、与作不了规则的条目除外
  （结构项的头是 schematic 变量的，或结论里没有 `?S` 的：这两种照旧每次激活）。每次激活，每一处：条目与结构项里都没有 selector Simpset 会改写的常量时，
  这条条目不实例化；别处实例化、化成 selector-normalized form，只在 form 与那条规则的结论的实例不同时存下。登记一条规则时存的随之变少。计数是 1 加实例化了的条数。
  它是 2.3"视图的 fact 留在激活列表里，带标记"那条修补的原则推到每一条条目上。
- 没有定的细节：
  - "会改写的常量"：方向同意的是 concept B1 的修正（上面；报告原来写的"实例常量、视图、selector、截断"几类只是约定，现有的测试里就有左边全是普通常量的等式）。
    测量用的拷贝用 `Concept_Type.may_rewrite`：类型层在改 selector Simpset 的那一个函数（`map_selector_simpset`）里记下各条左边头上的常量，
    化成 form 时也用它决定改不改写。所以它就是那处修正，只差两处：看的是左边的头，不是左边的每个常量；问的是条目的结论在这条 fact 上的结构项。
    这两处要不要紧没有定【读代码（`concept_type.ML` 的 `with_heads`、`may_rewrite`；测量用的拷贝的 `gated`），没有跑】。
  - 条目登记成规则之后的名字：直接出自定义里一条假设的有现成的名字；从假设里再拆出来的、从 parent 继承来的，照现在的做法没有名字。
    不给它们起名【作者 2026-12-02 03:30:19 UTC 在会话 concept B2 里，对本会话 03:30:05 UTC 末尾的"你是想让它们都有名字吗？"：「不需要」】。
  - 声明 concept 时算它的列表，是否仍把每条条目都实例化、放进去。测量用的拷贝是这样做的；
    否则下面的 concept 的列表会丢掉祖先的条目，连同实例处被化简改写的那些。
  - "别的规则够得着"的确切定义。测量用的拷贝的定法：theory 里一条条目对上这条条目的结论之后只剩一个前提，那个前提是 `C S` 经 `concept_entailment`
    在 `S` 上给出的 concept fact，或是只带前提 `C S` 的一条 fact（视图的 fact 在内）。
  - 安全标记：声明时的判断做出来之前，这些规则都会被当成不安全的；concept B1 建议这个判断做好之前不上这个改动（2026-12-01 16:13:16 UTC 讲给了他）。
- 它的代价在搜索：这样的目标每个多一个目标，常见构造的键下多出会失败的候选。两头在真实规模上都没有量过。
  他说这一头"是必须要顾虑的"（2026-12-01 16:23:04 UTC，原话在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.5）。
- 它只对不带标记的条有差别。照现行的设计（2.3），视图的 fact 与跨 major parent 视图的 header 假设在列表里、带标记，
  两种做法对带标记的条做的一样（闸后面什么都不做；别处只在 form 不同的地方存下）。
  今天提交了的代码还没有 2.3 的这条修补：在它那里视图的 fact 不进列表、由声明时登记的视图规则在目标处给出
  （concept B2 的推断，concept B1 读代码确认）；照取消 record extension 的设计移植 `concept_reasoner.ML` 时，这条修补从一开始就要有。
- 本节与 2.3、2.4 说的现行做法是它要改的。
- 它要改的他的决定（报告 2.1 逐条列了）：本节下面 15:43 的第一句与"每条 concept fact 都激活，不看结构项的形状"收窄；2.3 的 15:43 第二句
  「concept assumption 的蕴含本身…不再放入 the intro table 中」；2026-11-27 04:06「登记时全存」与 06:04；2026-11-30 16:11:48 的计数。
- 最终定之前先量，他批了构建（测量的设计在 `ai-artifacts/concept_extraction_examples_2026-12-01/design.md`）。下面仍是现行的设计。

对第一阶段走到的每条 concept fact `C t`，把 `C` 的激活列表对 `t` 实例化、用 selector Simpset 化简、去重，结果放进 intro table。
（2026-11-21 起：激活是对第一阶段放进 intro table 的每条 fact 做的，各用自己的 concept 的激活列表；
补强之后进表的可能是一条，也可能是两条。激活出的 fact 放进 intro table 之前也先补强。第 2.5 节。
2026-11-21 15:27 起，别的进表的路也在进表时激活：本节"每条进表的路都在进表时激活"一条；
用户登记的、导入进来的带 concept 条件的规则除外，2026-11-22 03:57；
selector Simpset 自己化简时收进来的前提也除外，2026-11-22 17:14，第 4A.6 节。）
作者 15:43：「在 assumption destruction 递归到每个 `concept_predicate instance` 这种叶子 fact 时，对 concept_predicate 的激活列表进行实例化 + selector Simpset 化简，去重，然后把结果放入 the intro table 中」。

- **每条 concept fact 都激活，不看结构项的形状**【已定】。
  作者 16:21 问过另一种做法：只对结构项是固定变量的 concept fact 激活，实例项的（如 `group (G.quotient N)`）只走第一阶段。
  concept B 16:22 建议不加这个限制（会丢东西的有三种：fact 的 concept 是实例所声明的 concept 的后代；走声明时激活出的带前提的规则要重证非 concept 的 `if` 条件、
  且结构是具体实例时对不上；结构项既不是变量也不是实例项）。作者当时把对话退回、改问了别的；concept B 2026-11-21 重提，作者 02:24：「请视作我撤回了问题/提议」。
- **激活在运行时只动 intro table**【已定】。notation 是 header 假设的另一半后果，它靠定义时并好的 static notation table（第 6 节），激活时不用再做什么。
  concept B 16:24 向作者列了四处读法，作者 16:31：「很好，确认激活不涉及的」。四处是：
  1. 激活出的 fact 不挂 `[intro!]`（作者 2026-11-19 说过接受「intro! 注册会丢失，blast 等会用不了」）。
  2. 不作 notation 的来源。
  3. 在上下文里不起名。用户要引用就写 `X.q[OF a]`，块里写 `q`。
  4. simp 收前提那一路，激活得到的条目和它来源的那条共用同一个 mask。
- **激活出的 fact 不再走 assumption destruction**【已定】。作者 16:11：
  「不要。在激活列表中的 facts 已经是闭包了，其 intro rules 与 annotations 已经闭包了。因此不需要再递归 assumption destruction」。
  - 由此的一处限制（concept B 16:02 举过例子，作者定了不做）：化简改变了结构项的头时不再往下拆。
    例：X 有一个本身是结构的字段 `A`，header 假设 `group (X.A \<S>)`；具体的 `zp` 里 `A` 的值是 `G0.sub H0`。
    激活并化简后得到 `group (G0.sub H0)`，它不再被拆，`group G0` 不会由此进表。
  - 【2026-11-21 12:21 作者重新打开了这个决定，正在讨论，见第 8 节第 14 项。定下来之前本条与上面那处限制照旧写着。】
  - 【其中激活的一半作者 2026-11-21 15:27 已经改了：激活出的 fact 进表时被补强、换了 concept 的，在进表时补充激活
    （本节"每条进表的路都在进表时激活"）。拆的一半，也就是上面那处限制，仍在第 8 节第 14 项里等作者定。】
  - 【**2026-11-22 定了拆的一半**（第 4A.2 节）：激活出的 fact 里，化简改变了结构项的头、使它成了实例项的，在下一轮接着拆。
    作者 2026-11-22 17:14 对"激活结果化简后若成了实例项，下一轮接着拆它"：「相信你」。
    所以上面那处限制没有了：`zp` 的例子里 `group (G0.sub H0)` 被拆，`group G0` 由此进表。化简没有改变头的激活出的 fact 仍不拆，理由仍是作者 16:11 说的闭包。
    补充激活也放在下一轮做（作者 17:14：「好」）。这些后续的工作受上限管，被拦下的怎样接着做见第 4A.3、4A.5 节。】
- **已经激活过的不再激活**【已定】。作者 16:11：「已经被激活过的不再激活。先看看这样优化后，实现出来效果怎样再说」。
  做法【已定，作者 2026-11-21 09:33，第 2.1 节"去重"第 2 步】：一条 fact 要放进 intro table 时，表里已有一模一样的，就不重复放、不再激活。
  【concept B 的说明，作者没有看到过】为什么表里已有的不带前提的条目不必再激活，分四种：走过第一阶段的，当时激活过；
  第一阶段的 fact 经补强得到的，放进表时激活过（第 2.5 节）；
  激活放进来的，它的 concept 的激活列表已含在放它进来的那张列表里（激活列表是闭包，第 2.3 节）；
  用户用 `[concept_intro]` 登记的不带前提的事实与导入进来的不带前提的副本，登记时激活过（下一条）。
  第三种有一处例外，校对查出的：激活出的 fact 进表前被补强、换了 concept 的，新的那个 concept 的激活列表不在放它进来的那张列表里。
  这处例外由作者 2026-11-21 15:27 的决定补上：这样的 fact 在进表时补充激活（下一条）；细则在第 8 节第 14 项，还没有定。
  【2026-11-22：细则定了，补充激活在下一轮的激活里做（作者 17:14：「好」；第 4A.2 节）。】
  此前这里写的是 concept B 的读法"已在 intro table 里的整条跳过，不拆、不起名、不激活"；其中"不拆、不起名"现在改查另一个集合（第 2.1 节、第 7 节）。
  【2026-11-22，第 4A.5 节】"不重复放、不再激活"不变，另加一件：表里那一条自己还欠着后续工作、或它名下记着被上限拦下的工作时，这时接着做。
  上面"表里已有的不带前提的条目不必再激活"的四种理由随之收窄成第 4A.5 节的不变式：激活（整张列表）都做过；后续工作都做过，
  欠着后续工作的激活结果除外（2026-11-23 补上的另一种"没有通过检查的激活结果"随检查去掉，不再有）。
- **每条进表的路都在进表时激活**【已定，作者 2026-11-21 15:27：「赞同每条进表的路都在进表时激活，请写入计划」】。
  - 【concept B 的说明，2026-11-21 14:58 向作者说过】这样"在 intro table 里的条目，它自己的 concept 的激活一定做过"
    对不带前提的条目处处成立（带前提的规则见本条"用户登记的、导入进来的带前提的规则"一项），上一条的做法（表里已有一模一样的就不再激活）才不会漏：
    进表时的查重不用改，条目上也不用另加记号。
    （"对不带前提的条目"这个限定是 2026-11-21 15:49 照校对加的，向作者说的那一句里没有；它来自第 8 节第 17 项当时还没有定。
    作者 2026-11-22 03:57 定了之后：这句话不成立的只剩用户登记的、导入进来的带 concept 条件的规则，它们照他的决定不激活，
    本条"用户登记的、导入进来的带前提的规则"一项。【2026-11-27 起这个例外也没有了（第 0 节"激活"一条下的说明）。】）
    【2026-11-22，第 4A.5、4A.6 节】这句话现在读作第 4A.5 节的不变式：激活（整张列表）一定做过；激活结果的后续工作可以欠着。
    selector Simpset 自己化简时放进 simplifier 本地表的条目没有激活过，它们只活在那一次调用里。
  - 来由：作者 2026-11-21 14:57：「我感觉进 intro table 时补激活可能是无法避免的？」。
    【concept B 的说明，2026-11-21 14:58 向作者说过】补强发生在进表那一步；它把 concept 换成新的时，
    新 concept 的激活列表是原来的列表没有包含的，只能在这一刻补做。
  - 各条路：
    - 第一阶段的 fact：进表时激活；补强之后进表的每一条各自激活（作者 2026-11-21 09:30，第 2.5 节）。
    - 激活的结果：补强实质发生时补充激活（作者 2026-11-21 12:15 提的第 2 点，原话在第 8 节第 14 项）；它的细则、拆不拆、建列表时怎样做，还在第 8 节第 14 项里等作者定。
      【2026-11-22：补充激活在下一轮的激活里做、化简改变了头的接着拆，作者 17:14 定了（第 4A.2 节）。
      建列表时走的是同一个遍历，出自停机的设计，作者没有单独看到过这一句（第 4A.3 节的表第三行、第 2.3 节的注）。】
    - 【2026-11-22 的一处例外，第 4A.6 节】selector Simpset 化简时收进来的 concept fact 前提只放进 simplifier 的本地表，不激活（作者 2026-11-22 17:14 接受）。
    - 声明实例时：已有（第 2.4 节）。
    - 用户用 `[concept_intro]` 登记的不带前提的事实，与导入进来的副本（不带前提的；带前提的见本条"用户登记的、导入进来的带前提的规则"一项）：登记时也做激活。
      这两条是新的（下面的例子）。
  - 例：`lemma r [concept_intro]: "X c0"` 登记时不激活的话，之后证明里 `assume "X c0"`，表里已有一模一样的，照查重不再激活，
    X 的激活列表在 `c0` 上就始终没有人做。
  - **用户登记的、导入进来的带前提的规则：没有 concept 条件的登记时激活，有 concept 条件的不激活；实例照已定的不变**【已定，作者 2026-11-22 03:46、03:57】。
    【后半句已被推翻：2026-11-27 04:06:08、06:04:04 UTC 起有 concept 条件的也拆、也激活；登记时前提带在定理上、不假设（2026-11-28 14:24:38、11-29 06:13:05）。
    本项以下到"后果与补救"为止是当时的设计，现行的在入口计划 2.2、3.1。】
    - 作者 2026-11-22 03:46：「激活只对不带有 concept 条件的 rule 做，对吗？但如果用户给的也是不带有 concept 条件的，我感觉可以激活？因为其实是无害的？」。
      concept B 答：后一句对；前一句照当时的计划不完全对，声明实例时也激活，而实例的规则带着宿主这个 concept 条件。
    - 作者 2026-11-22 03:57：「确认 实例：照已定的不变，声明时激活，带不带 concept 条件都做」
      「确认 用户用 [concept_intro] 登记的规则、导入进来的副本：没有 concept 条件的激活；有 concept 条件的不激活」。
    - 【concept B 的说明，2026-11-21 16:28、2026-11-22 03:46 向作者说过】"concept 条件"指规则的前提里有 concept fact。
      例：`P x ⟹ X (f x)` 没有，登记时把 X 的激活列表在 `f ?x` 上实例化一次，得到的条目带着同一个前提 `P ?x` 进表；
      `Y ?S ⟹ X (g ?S)`、`group ?G ⟹ group (center ?G)` 有，登记时不激活。
      带前提的激活条目怎样标记、哪些不进表，照 `CONCEPT_FACT_SEARCH_PLAN.md` 对这类条目已有的规矩（第 2.4 节）。
    - **"concept 条件"精确指什么**【concept B 的设计，2026-11-22，`Q03_resolution_v5.md` 连同 `Q03_review_round5.md` 的更正；
      依据是作者 2026-11-22 07:19、07:48 的话（文件头）。它取代此前这里一条没有给他看过的读法。
      作者看到过的只有两样：concept B 2026-11-23 04:02、04:23 UTC 向他讲过"登记跟着搜索的判断走"与 `⋀i` 的例子，他没有单独表态；
      "什么算 concept 前提"一点是他 2026-11-23 定的。其余各点他没有看到过】
      - 指规则的一条前提，照规则进 intro table 时的样子，它是 concept 前提（下一点）。
        它把上面"前提里有 concept fact"说准了：在上面的例子（`P x`、`Y ?S`、`group ?G`）上答案相同；那句话定不了的前提，以这一条为准。
      - **什么算 concept 前提**【已定，作者 2026-11-23，在 concept A1 的会话里；原话 concept B 在那个会话的转录里核过。
        写在 `CONCEPT_FACT_SEARCH_PLAN.md` 第 0 节与 4.1 末条"外面包着 `⋀`、`⟹` 的 concept 前提"，以那里为准。2026-11-23 04:4x UTC 写入这里】
        - 前提 `⋀xs. H₁ ⟹ … ⟹ Hₙ ⟹ B`（`B` 外面不再有 `⋀`、`⟹`）是 concept 前提，当且仅当 `B` 是 concept fact `C' t'`，并且没有一条 `Hᵢ` 自己的结论是 concept fact。
          没有 `⋀`、`⟹` 时，它就是"前提自己是 `C' t'`"。
        - 作者 04:10:29 UTC：「`Q G ⟹ group G` 我想是可以理解的，整个算法照旧视其为 `group G`，只是所有从中得到的条件全部带有 Q G 这个前提，不好吗？」
        - 作者 04:19:03 UTC：「点头。」（这条消息的后半句问的是别的事：这件事为什么是在同 concept A1 讨论。）
          这是答 concept A1 的两条：`⋀i. group (G i)` 同样算；外面的假设里有 concept fact 的那一种，初版整条算非 concept 条件、留给用户。这两条是 concept A1 提的。
          后一条 concept A1 问的是两种处理里取哪一种，它建议第 1 种（留给用户）；把「点头。」读成取第 1 种是 concept A1 的读法。
        - 算的：`group ?G`、`Q ?x ⟹ group ?x`、`⋀i. group (?G i)`。不算的：`⋀H. group H ⟹ group (?f H)`。
        - 所以 `(⋀i. group (?G i)) ⟹ group (prod ?G)` 有 concept 条件，登记时不激活；
          `(⋀H. group H ⟹ group (?f H)) ⟹ X (g ?f)` 没有，登记时激活，那条前提留在条目上。
        - 经过：concept B 2026-11-23 03:1x UTC 把"包在 `⋀`、`⟹` 里的算不算"转给管搜索的 concept A1，它先答不算；一小时后作者改成上面这样，那个答案作废。
      - 登记与搜索调的是同一个函数，所以登记时的判断与搜索不会不一致。
        - 名字【concept B 起的，2026-11-23 04:2x UTC；实现名，没有问作者】：
          `Concept.concept_of_premise: Proof.context -> term -> string option` 与 `Concept.is_concept_premise`。同日 03:2x 起的名字 `concept_of_fact`、`is_concept_fact` 作废。
          （2026-12-07：两个都不进 Pure；实际是 `Concept_Reasoner.is_concept_premise: theory -> term -> bool`，`concept_of_premise` 没有写）
        - 语义：`is_concept_prop ctxt P andalso not (exists (is_concept_prop ctxt) (Logic.strip_assums_hyp P))`。
        - 它不是 Pure 里现成的 `Concept.is_concept_prop`：那个只看剥掉 `⋀`、`⟹` 之后最里面的结论，不看外面的假设。proof method 那边仍用 `is_concept_prop`。
        - 它要认 base 谓词 `concept`（concept A1 说它已把这个谓词登记进谓词表，concept B 没有核）。
      - 所以 `sub group ?H ?G ⟹ X (f ?H ?G)` 没有 concept 条件，登记时激活。
        前提 `sub group ?H ?G` 虽然能被 extraction rule 拆出 concept fact，它自己不是 concept 前提；判断时不看 extraction rule。
        只把 concept fact 包在 `∧`、`∀` 里的前提（`group ?G ∧ P ?G`）同样不算。
      - 只要有一条前提是 concept 前提，整条规则就不激活，不论别的前提是什么。例：`group ?G ⟹ sub group ?H ?G ⟹ X (f ?H ?G)`。
      - 理由：作者说的"无害"对 `sub group ?H ?G` 与对 `P ?x` 一样成立，搜索把两者都原样留给用户，不去拆。
        这样分只看规则的陈述，不看登记时看得见哪些 extraction rule；它们以后会变，而条目进表之后改不了。
      - 怎样做，见本条"登记时的激活怎样做"一项。
    - 【concept B 的说明，2026-11-21 16:28、2026-11-22 03:42 向作者说过；03:42 问过他接不接受，他 03:57 确认这条线时没有单独回答】
      后果：有 `Y G` 时，`concept_fact` 证得出 `X (g G)`，却证不出 X 的 header 假设在 `g G` 上的后果；
      用户要先写一句 `have "X (g G)"`，或者把 `g` 声明成 `concept_instance`。
      （指路）这条后果涉及哪些规则、症状与补救，见本节"用户登记的、导入进来的有 concept 条件的规则登记时不激活：后果与补救"一条。
    - 经过：concept B 2026-11-21 14:58 向作者举的只有不带前提的事实与导入的副本；同日 15:49 照校对把副本限定为不带前提的并记成没有定，
      同日 15:50 向他说明。现在副本与用户登记的规则照同一条线分。
  - **登记时的激活怎样做**【实现，没有试过。concept B 的设计，2026-11-22，`Q03_resolution_v5.md` R1 第 4 项连同 `Q03_review_round5.md` 的更正。
    作者 2026-11-22 12:55 对"登记 `[concept_intro]` 规则时多做一遍拆，是新行为，没有试过"答「好」；下面的细节他没有看到过】
    - 范围：登记时做的每一次激活。也就是上面"用户用 `[concept_intro]` 登记的不带前提的事实，与导入进来的副本"一行说的，
      加上"用户登记的、导入进来的带前提的规则"一项里没有 concept 条件的那些。`[concept_intro!]` 同样。声明实例（第 2.4 节）不归这一项。
    - 前提：在一个临时的本地上下文里固定规则的变量，用 `Assumption.add_assumes` 假设它的各条前提。
      【已改：作者 2026-11-28 14:24:38、11-29 06:13:05 UTC 定登记时前提带在定理上、不假设（入口计划 3.1）；本小节下面讲假设与导出的几条照此作废。】
      这个函数不经 `Proof_Context.note_thmss`，所以钩子看不到这些前提。前提不拆。
      不带前提的事实是没有前提的情形：只固定变量，什么都不假设。
    - 结论：由规则与假设的前提得到结论（不带前提的事实就是它自己），在临时上下文里交给 assumption destruction 的两个阶段。
      直接调 `destruct_assms`，四个开关全关；不 note 它。
    - 为什么要第一阶段：带 `concept` 条件的 selector 等式要靠它。
      整块填视图的等式要 `concept K`，它出自实例的 `if` 子句的 fact 或这些 fact 的激活结果，只有第一阶段把子句的 fact 拆出来。
      截断的等式要 `concept t`，结论成了临时上下文里的 fact 才有。
    - **导出什么**分两种【2026-11-23 起；concept B 定，取评审报告第 5 节的 (2′)。
      作者 2026-11-23 04:19 UTC：「只在讨论 intro table 的话，我可以接受你的建议。这里我交给你去自主决定了」；
      他那时听到的是"激活结果的后续工作得到的 concept fact 也导出"。下面这条线与那句不同：带前提的不多导出；不带前提的导出得更多，
      是"在上下文里 `assume` 它会得到的全部 concept fact 条目"，这句 04:48 UTC 向他讲了】：
      - **带前提的规则**（这一点与下面"带前提的规则怎样算"是 2026-11-22 的写法，不变）：只导出结论自己那一两条表项的激活结果，带着规则的前提。
        "结论自己的表项"指结论补强之后进表的那一两条。
        【2026-11-27：这一点被取代。作者 04:06 UTC：「A：挡，并且登记时全存。可以」：带前提的规则登记时也导出这次拆放进临时上下文的
        intro table 的全部条目；表里已有一模一样的条目照样挡。下面"为什么这样分"与"带前提的规则怎样算"两项随之过时。
        现行写法在 `CONCEPT_FACT_ENTRY_PLAN.md` 2.2、3.1。】
      - **不带前提的 fact**：导出这次拆放进临时上下文的 intro table 的全部条目。
        结论自己的第一阶段拆出的（宿主的 fact、子句的 fact）、各轮的激活结果、激活结果的后续工作得到的 concept fact，都在内。
        它正好是在一个上下文里 `assume` 这条 fact 会放进 intro table 的东西。"不带前提"说的是没有 `⟹` 前提；带 schematic 变量的（`X (f ?x)`）也算。
      - 两种都只进 intro table：不产生名字，不挂 `[intro!]`，不作 notation 的来源。不是 concept fact 的条件本来就不进 intro table。
    - 为什么这样分：
      - 丢东西只经"一模一样的表项不再激活"这一条路（第 4A.10 节第一条的 `zp` 的例子）。运行时的节点是不带前提的 fact，
        它只可能与不带前提的 theory 条目一模一样（下面"不是永久的"一条）。所以要补的正好是不带前提的条目；带前提的条目少了后续工作，不挡住任何人。
      - 不带前提时导出全部、而不只是"激活结果的后续工作得到的"，是为了盖住一种情形（评审的辩护方用模型跑出的）：
        结论自己的激活结果与它自己的第一阶段已经放进临时表的一条（如一条子句的 fact）一模一样，于是这条激活结果自己没有后续工作；
        只导出"激活结果下面的"就什么都没多导出，后来别的 fact 激活出同一条时仍然少东西。导出全部时这种情形不存在。
      - 大小（评审团队的 Python 模型）：`X zp` 这样一条登记，多导出约 87 条（在评审叫 doubled library 的库上）或 141 条（在带 10 个集合层构造的库上），原来是 1 条。
    - 带前提的规则怎样算：直接算。两个阶段都返回之后，对结论自己的每条表项，把它的 concept 的激活列表在它的结构项上实例化，在临时上下文里用 selector Simpset 化简，去重。
      不从临时上下文的 intro table 里读回：一条结果即使与那张表里已有的（如第一阶段拆出的子句的 fact）一模一样，也照样导出。
      临时上下文里别的东西都不导出：第一阶段从结论拆出的宿主的 fact、子句的 fact，它们的激活结果。它们只用来在化简时关掉带 `concept` 条件的条件。
    - 不带前提的 fact 怎样算【concept B 定，实现上的选择；复审没有单独跑它；交下一轮复审】：两个阶段都返回之后，取这次拆放进临时上下文的 intro table 的条目；把固定的变量放回成 schematic 变量。
      临时上下文从 theory 另建时，它的上下文部分开始是空的，拆完之后的上下文部分就是这次拆放进去的全部。
      临时上下文若是由某个 level 的上下文建出来的（第 4A.3 节表后"attribute 在 local theory 的各个 level 上的作用"里探针不通过的那一种），
      上下文部分里本来就有块自己的条目，不能一起导出：要记下拆之前有哪些，只取多出来的。
    - 导出的结果照已有的规矩进 theory 的 intro table：先补强；带前提的做声明时的判断、定标记；`CONCEPT_FACT_SEARCH_PLAN.md` 2.1 说的两种不进表的条目丢掉。
      【第一种已改：作者 2026-11-27 05:13:59 UTC「赞同"各处都不筛"，因为各处必须一样」「可以推翻 前提里的变量在化简后的结论里不出现的那种不进表」，这种条目进表。】
    - 上限：在 theory 里登记、导入，2026-11-29 起也到 `concept_extraction_limit` 为止，每条陈述各算；不报错；被停下时在声明处给 warning，每条被停下的陈述一条
      （`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节；作者 2026-11-29 06:21:29 UTC 直接对 concept B1：「按你建议来」。此前是没有上限、不出 warning）。
      在证明里登记（`note … [concept_intro]`）照运行时，每条 fact 各算：带前提的规则仍照这一项在临时上下文里做；
      不带前提的 fact 不走这一项，就在证明的上下文里拆（第 4A.3 节表后"在证明里登记"一条，仍有效）。
    - 一条命令里 Isabelle 对同一条定理作用这个 attribute 不止一次：partial evaluation 一次，作用到 theory 一次，作用到 local theory 的各个 level 的上下文各一次。
      作用到 theory 的那一次在自己的临时上下文里做上面的事。
      在各个 level 的上下文上的那几次怎样做，2026-11-23 定了做法、等探针：第 4A.3 节表后"attribute 在 local theory 的各个 level 上的作用"一条
      （2026-11-22 这里写的是"每一次都在自己的临时上下文里做，照哪一行的上限没有定"）。
    - **探针**（类型层、搜索、assumption destruction 都有了之后才能做）。比较三种做法存进 theory 的条目：
      - 直接实例化：在 theory 的上下文里把列表实例化、化简，不建临时上下文；
      - 只做第二阶段：临时上下文里结论是一条 fact，不做第一阶段；
      - 两个阶段都做：上面写的做法。
    - 探针的例子（细节在 `Q03_resolution_v5.md` R6）：
      - 整块填视图的等式，化简后的结构项不是变量。concept `Z` 有视图 `G`（group）与字段 `N`，列表里有 `Z ?S ⟹ group ((Z.G ?S).quotient (Z.N ?S))`；
        全局实例 `z` 带参数 `K`、子句 `if group K`，整块视图 `G` 填 `K`，`N = M K`；用户规则 `P ?K ⟹ Z (z ?K)`。
        预期：两个阶段都做，存 `P ?K ⟹ group (?K.quotient (M ?K))`；另两种存 `P ?K ⟹ group ((Z.G (z ?K)).quotient (M ?K))`。
      - 同一个例子，登记的是不带前提的事实 `lemma r [concept_intro]: "Z (z K0)"`（`group K0` 证了但没有登记）。
        预期：两个阶段都做，存 `group (K0.quotient (M K0))`；另两种存没有化简的，之后 `assume "Z (z K0)"` 也补不回来。
      - 第一个例子的变体：子句改成 `if group (K.quotient (M K))`，导出的结果与子句的 fact 一模一样。预期：两个阶段都做，仍存下那一条。
      - 整块填视图的等式，化简后的结构项是变量：`P ?K ⟹ abhom (id_abhom ?K)`。
        预期：两个阶段都做，结果化成 `comm_group ?K` 而被丢掉（结构项是变量的不进表）；另两种把没有化简的那条存下。
      - 条件只有激活结果才关得掉：concept `Y` 有不是视图的结构字段 `A` 与假设 `group (Y.A \<S>)`；实例 `z'` 的子句是 `if Y L`，整块视图 `G` 填 `Y.A L`。
        预期：两个阶段都做，存化简了的；另两种存没有化简的。这个例子另跑一遍"第一阶段之后、第二阶段之前就算结果"，预期是没有化简的。
      - 截断的等式：列表里有 `W ?S ⟹ Q (h (monoid.truncate ?S))`，用户规则 `P ?G ?H ⟹ W (sub.group ?G ?H)`。
        预期：只做第二阶段的与两个阶段都做的都存 `P ?G ?H ⟹ Q (h (sub.monoid ?G ?H))`；直接实例化的存带 `monoid.truncate` 的。
      - 前提 `sub group ?H ?G`：比较"前提不拆"与"前提也交给 assumption destruction"。预期：没有差别。
    - 探针的结果意味着什么：
      - 两种带条件的等式上，直接实例化与两个阶段都做存下的都相同：建临时上下文的理由不成立，这一项往直接实例化改。
      - 只做第二阶段与两个阶段都做处处相同：改成只做第二阶段。
      - 变体里两个阶段都做的没有存下那一条：是实现读回了临时上下文的表，改实现，不改设计。
      - "第二阶段之前就算结果"已经是化简了的：那个例子不说明次序是必要的；设计不改，因为第二阶段反正要跑。
      - 前提 `sub group ?H ?G` 的例子有差别：重新考虑"前提不拆"。
      - 探针顺带数一条登记的定理上 attribute 被作用了几次。
- **用户登记的、导入进来的有 concept 条件的规则登记时不激活：后果与补救**
  【2026-11-27 06:04 UTC：这一条所依的线改了。作者：「赞同有 concept 前提的 fact 也处处拆、激活；赞同这两处小改」。
  有 concept 条件的规则登记、导入时也拆、也激活，结果存进 theory 部分；下面说的后果在"存下的写法与目标的写法相同"的情形不再有。
  现行写法在 `CONCEPT_FACT_ENTRY_PLAN.md` 2.2、3.1。下面的文字留作经过；
  四种补救里，"在证明里把 fact `X t` 说出来"与"在一个固定的具体项上登记 fact `X t`"对具体的宿主与过时的条目仍有用。】
  【concept B 的说明，决议 `Q02_resolution_v5.md`。这条线本身已定，见本节"每条进表的路都在进表时激活"一条里"用户登记的、导入进来的带前提的规则"一项。
  2026-11-22 12:42 之前，作者看到过的后果只有那一项里以「后果：有 `Y G` 时」开头的一条。
  同日 12:42、12:43 的两条消息给了他本条的概要：不改行为、不加任何提示，只在计划和文档里写明，有四种补救（只说了个数）；这条线管到块里证的 lemma；
  X 的 header 假设在 `g G` 上的后果不在表里；补救讲了三种（"在证明里把 fact `X t` 说出来"、"用 `concept_instance` 定义这个构造"、"把要用的条目登记成有名字的规则"），
  没有讲各自够得着的范围。
  同日 14:32 补了三点："在一个固定的具体项上登记 fact `X t`"这种补救，它只管一个项；什么都不假设的上下文不给 lemma 添前提；"这条线以后要不要改"记成了第 8 节第 18 项。
  下面各点的细节他没有看到过】
  - 【concept B 的说明，作者没有看到过】**丢的是什么**。
    - 一条有 concept 条件的登记规则或导入的副本，补强之后以一条或两条条目进 intro table（第 2.5 节的四种情形），每条都带着规则的前提。
    - 这些条目都不激活：条目的 concept 的激活列表不在条目的结构项 `t` 上实例化。
    - 例 `Y ?S ⟹ X (g ?S)` 里 `g` 是普通常量，补强不做事，条目只有规则自己；丢的就是上面「后果：有 `Y G` 时」那一条说的。
    - 带补强的例：有体内实例 `Y.g : X` 时，规则 `W ?S ⟹ group (Y.g ?S)` 进表的只有 `W ?S ⟹ X (Y.g ?S)`。
      group 的激活列表也许是空的，但 X 的列表不会由这条规则在 `Y.g ?S` 上实例化。声明 `Y.g` 自己给了什么，见下面"结构项是实例项时"一点。
    - 仍证得出的：每条这样的条目在 `t` 上的结论，条目的 concept 的祖先在 `t` 上的 fact，`t` 的各视图在它们声明的 concept 上的 fact。
      例里，除「后果：有 `Y G` 时」那一条说证得出的之外，还有：X 的祖先在 `g G` 上的 fact，`g G` 的各视图的 fact。
    - 证不出、或只能带着剩余条件证出的：每条这样的条目的 concept 的激活列表在 `t` 上实例化出的各条。
      这张列表就是第 2.3 节定义的那一张。它存什么，见第 2.3 节"列表里存的是什么"（「header 假设里是 concept fact 的那些、以及各条 header 假设拆出的 concept fact」）。
      header 里每条 `assumes` 都走 assumption destruction（第 2.3 节同名的一条），
      它用实例的 destruction lemma 与 extraction rule 拆（第 2.1 节「用实例的 destruction lemma 拆出宿主的 fact 与各条 `if` 条件」与「照 extraction rule 拆」）。
      列表沿四种来源取闭包（第 2.3 节"闭包沿四种来源走"；作者原话「所以此列表是传递闭包」）。
      例（第 2.3 节的）：X 的列表里有 `X ?S ⟹ group (?S.quotient (X.N ?S))`，它是一条本身是 concept fact 的 header 假设的全局形式；
      还有 `X ?S ⟹ group (?S.normal (X.N ?S))`，它由 `quotient` 的 destruction lemma 从那条假设里拆出（子句 `normal`）。在 `t = g G` 上这些都丢了。
    - 这些 concept 的激活列表若都是空的，什么也不丢。
  - 【concept B 的说明，作者没有看到过】**哪些规则**。
    - 凡有 concept 条件的规则（"concept 条件"照本节"每条进表的路都在进表时激活"一条里的说法）。
    - 在 concept 的块里证的 `[concept_intro]` lemma 都是：块里也以全局形式登记，带前提 `C ?S`
      （`CONCEPT_A_DECLARATION_PLAN.md` 2.3"声明块里也只用全局形式"；公共文件 `CONCEPT_PLAN_INDEX.md` 第 9 节讲 `notes` 的一行）。
    - 在假设了一条 `concept (…)` 的实例上下文里证的 `[concept_intro]` lemma 都是，带前提 `concept (…)`（本文件第 5 节第 5 项；`CONCEPT_FACT_SEARCH_PLAN.md` 2.1）。
    - 什么都不假设的实例上下文不给 lemma 添前提（`context int.group`，第 5 节第 4 项；fact 不带前提的 family 成员的上下文，C 区文件 5.6；
      2026-11-23 起还有带参数而没有任何条件的全局实例，如 `context int_mod`）。
      那里证的 lemma 自己不写前提的，是不带前提的事实，登记时激活（本节"每条进表的路都在进表时激活"一条里以「用户用 `[concept_intro]` 登记的不带前提的事实」开头的一行），
      什么也不丢；自己写了前提的，照它的前提分，与在 theory 层面写的规则一样。
      例：`context int.group` 里的 `lemma r1 [concept_intro]: assumes "Y H" shows "X (g H)"` 导出成 `Y ?H ⟹ X (g ?H)`，有 concept 条件，丢的与规则 `r` 相同。
    - 带宿主前提的导入副本是（E 区文件 5.3）。
    - 由这样的规则补强出来的条目带着它的前提，也不激活。
  - 【concept B 的说明，作者没有看到过】**结构项是实例项时，声明实例时放进表的条目补上一部分**。
    - 对实例所声明的 concept：它们给出这个 concept 的后果，留下实例的非 concept 的 `if` 条件。
      结论落在所声明的 concept 的祖先上、被补强换成所声明的 concept 的，也在内。
    - 宿主处的字段、视图或截断在条目的变量代入之后会被 selector Simpset 改写时，这些条目对不上
      （`CONCEPT_FACT_SEARCH_PLAN.md` 3.2；下面"用 `concept_instance` 定义这个构造"一点细说）。
    - 对所声明的 concept 的后代：只给出所声明的 concept 的后果；后代自己的激活列表里多出来的，没有东西补。
    - 对与所声明的 concept 无关的 concept：没有东西补。
  - 【concept B 的说明，作者没有看到过】**症状**：没有任何消息说明原因。按搜索在 `t` 上找不找得到一条的推导，分两种。
    - 第一种：搜索找得到推导，但留下非 concept 的条件。例：对第 2 节开头例子里的 X，`group ((g G).quotient (X.N (g G)))`；
      搜索经 `quotient`、`normal`、`sub` 这些实例自己的规则关掉它，留下它们在 `X.N (g G)` 上的 `if` 条件（`normal` 的 `conj`、`sub` 的闭合条件）。
    - 第一种里，proof method `concept_fact` 把这些条件留作子目标，尽管 X 的 header 推得出它们。
      `by simp` 通常证不掉：`concept_fact` simproc 交回带条件的改写，条件留给外层的 simp，simp 通常证不出。
      Sledgehammer 的 trigger 把这个结果连同剩余条件交给 ATP。
    - 第二种：搜索找不到推导。例：值是结构的字段，如 `field (X.K (g G))`；或 extraction rule 从 header 假设里拆出的 concept fact。
      method 失败，simproc 不改写，trigger 什么都不交。
    - `concept_instance` 的义务与 proof method 一样：第一种里剩余条件留给用户，第二种里那条 concept 子目标原样留下。
    - 【2026-11-27：作者 03:20 UTC 定了针对 `concept _` 的 simproc 允许条件、不另设生效距离为 0 的限制
      （`CONCEPT_FACT_ENTRY_PLAN.md` 3.2），它不再属于下面说的"只接受不留条件的推导的调用方"；代码还没有改。
      下面一条对 selector Simpset 说的话，改了之后大体仍成立：simproc 交回带条件的改写，可这里留下的是实例的普通 `if` 条件
      （如 `normal` 的 `conj`、`sub` 的闭合条件），selector Simpset 证不出，等式照样用不上；
      只有条件正好是化简器手里假设着的前提时，才用得上。】
    - 两种里，只接受"不留条件的推导"的调用方（`CONCEPT_FACT_SEARCH_PLAN.md` 4.4；B 区文件 7.1）对这些条目什么也得不到。
      所以一条带 `concept` 条件 `concept u` 的 selector 等式，若少了这些条目之后 `concept u` 没有不留条件的推导（如第一种里的 `(g G).quotient (X.N (g G))`）：
      在 selector Simpset 里用不上；在用户的 `simp` 里只有 simp 证掉剩余条件时才用得上。
      例：C 区文件 5.4 的整体等式 `concept K ⟹ group_hom.G (id_hom K) = K` 用在 `id_hom ((g G).quotient (X.N (g G)))` 上。
      关于 `u` 的任何一条 concept fact 都关得掉 `concept u`，所以只要还有一条不留条件证得出（如 `u` 是 `t` 的视图），等式照常用。
    - 不受影响的：不带条件的 selector 等式（从定义直接算出来的，如 `carrier ((g G).quotient (X.N (g G)))` 的那条），激活了什么都照样改写。
      受影响的只是条件要靠搜索去证的那些带条件的等式。
    - 范围：以上只说点到的这些调用方。显式写结构的 notation 不查 intro table（本节末条），与这里无关。
  - 【concept B 的说明，作者没有看到过】**不是永久的**。
    - 规则的结论在某个项 `t` 上（例里是 `X t`）经四个调用处的任何一个进来时，由它补强出的条目进 intro table，各自按自己的 concept 激活（第 2.5 节）。
      能这样，是因为规则的条目没有一条与它是同一条命题：规则的条目带着前提。
    - 激活在 `t` 上化简，所以"声明实例时的条目在某些宿主处对不上"的限制不影响这条路。
    - 这次激活与经这些调用处进来的任何 fact 的一样，受同样的限制：selector Simpset 一次调用的上限，以及停机的设计给激活与拆定下的上限（这里不定，随那份设计）。
      【那份设计现在在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md`。一次激活把整张列表用上，受上限管的是激活结果的后续工作；
      列表自己在声明 concept 时可以被上限截断（那里第 3 节）。】
    - 有一处没有定：`note_thmss` 的钩子收不收这样一条 `have`，它的推导没有用到上下文的任何假设、定理没有 hyps。
      在带假设的证明里也会有：只要 `X t` 只由全局的 fact 推出，如全局的 `zz : Y` 上由 `zz` 的实例 fact 得到 `X (Y.g zz)`，或由 `r` 与全局的 `y_c0: "Y c0"` 得到 `X (g c0)`。
      现在写着的规矩要求有 hyps，把"theory 级无 hyps 的定理"排除在外（分册第 2 节"对象"）。这一点记在第 8 节第 9 项。
      【2026-11-27 定了：收。判据换成"建了索引的 fact"，这样一条 `have` 是证明里的 fact，照收（`CONCEPT_FACT_ENTRY_PLAN.md` 第 1 节）。
      本条下面"是不依赖这处未定的路""取决于……没有定的那一处""照钩子的规矩重写之后定的说"三句随之了结。】
      「后果：有 `Y G` 时」那一条里的 `have "X (g G)"` 依赖 `y: "Y G"`，有 hyps，不受影响。
      `X t` 只由全局的 fact 推出的项上，"在一个固定的具体项上登记 fact `X t`"是不依赖这处未定的路。
  - 【concept B 的说明，作者没有看到过】**补救：用 `concept_instance` 定义这个构造**。
    - 实例声明时激活，带不带 concept 条件都做（第 2.4 节）。
    - 只对用这条命令定义的构造有用（它定义一个新常量），对已有的常量没用。
    - 声明实例时激活出的条目带着实例的前提；宿主是变量、或以普通常量为头时对得上。
    - 宿主处的字段、视图或截断在条目的变量代入之后会被 selector Simpset 改写时对不上，如带参数的实例作用在一个具体实例上。
      那里搜索退回实例自己的规则，上面的症状又出现（`CONCEPT_FACT_SEARCH_PLAN.md` 3.2"所以一条规则会被漏掉的情形是"；本节"结构是具体实例时对不上"）。
    - 例：体内实例 `Y.g : X`，`N` 填的是 `Y.M \<S>`，激活出的条目末尾是 `group ((Y.g ?S).quotient (Y.M ?S))`。
      全局的 `zz : Y` 的字段 `M` 是 `K0`，目标化简后是 `group ((Y.g zz).quotient K0)`；条目在 `zz` 上实例化得 `… (Y.M zz)`，与目标的写法不同，对不上。
      "在一个固定的具体项上登记 fact `X t`"管得到这个项。
  - 【concept B 的说明，作者没有看到过】**补救：把要用的条目登记成有名字的规则**。
    - 在 theory 里做一次；要用的每条一条规则（一条 `lemmas` 可以装下全部）。
    - 例：`lemmas g_q [concept_intro] = X.q[OF r]` 给出 `Y ?S ⟹ group ((g ?S).quotient (X.N (g ?S)))`。
    - 要用哪些条目，由写的人照第 2.3 节对列表的定义手工推出来；没有命令把列表印出来（要不要有，是第 8 节第 18 项里的一件）。
    - 出自拆 header 假设的后果，要手工用 destruction lemma 或 extraction rule 接出来，填 `concept (…)` 前提的地方用 xOF（xOF 还没有写）。
    - 结构项以普通常量（如 `g`）为头时，这些条目在具体项上也对得上，因为 selector Simpset 不改写 `g` 下面的东西；
      规则的变量站在代入后会被改写的字段、视图或截断之下时，与声明实例时的条目受同样的限制。
  - 【concept B 的说明，作者没有看到过】**补救：在证明里把 fact `X t` 说出来**。
    - 「后果：有 `Y G` 时」那一条里的 `have` 可以写成 `have "X (g G)" by concept_fact` 或 `note r[OF y]`；在块里的证明中也行；只管这一个证明。
    - fact 激活时在那个项上化简，所以不受"对不上"那个限制。
    - 推导没有用到上下文的假设、定理没有 hyps 的 `have`，取决于上面"不是永久的"一点里没有定的那一处。
  - 【concept B 的说明，作者没有看到过】**补救：在一个固定的具体项上登记 fact `X t`**。
    - 在 theory 层面用 `[concept_intro]` 登记不带前提的 fact `X t`。例：对全局的 `y_c0: "Y c0"`，`lemmas g_c0 [concept_intro] = r[OF y_c0]`。
    - 不带前提的 fact 没有 concept 条件，登记时就在 `t` 上激活，激活在那里化简。
    - 所以它也管得到声明实例时的条目对不上的那个具体宿主：登记 `X (Y.g zz)` 把 `group ((Y.g zz).quotient K0)` 放进表。
    - 只管这一个项。
  - 【concept B 的设计，作者没有看到过；2026-11-22，`Q02_resolution_v5.md`】**文档里要写明**。
    - 写在哪：`[concept_intro]`、`[concept_intro!]`、`import_concept` 的用户文档，以及 `concept` 命令自动导入非 major parent 的 lemma 那一处（E 区文件 2.5）。
      2026-11-22 起不带参数的全局实例在 `concept_instance` 证明结束时也自动导入（E 区文件 5.3"导入处与触发"），那一处的文档同样要写
      【2026-11-22 维护，照 concept E 同日的通知】。
    - 写什么：这个行为，用 X 的例子，连同上面四种补救；说明它管到在 concept 的块里、在假设了 `concept (…)` 的实例上下文里证的 lemma。
    - 各种补救够得着的范围也写："用 `concept_instance` 定义这个构造"只管用它定义的构造，条目在某些具体宿主处对不上；
      "把要用的条目登记成有名字的规则"是要用的每条一条规则，手工推出；
      "在证明里把 fact `X t` 说出来"只管一个证明（没有 hyps 的 `have` 照钩子的规矩重写之后定的说）；
      "在一个固定的具体项上登记 fact `X t`"只管一个项。
  - 【concept B 的设计，作者没有看到过；2026-11-22，`Q02_resolution_v5.md`】**不改行为，也不出任何消息**，理由：
    - 登记时不出 warning：它会在每次构建里对块里普通的 lemma 响，而这个行为是作者选的。
    - 失败时不给提示：没有失败的消息可以挂，而且要用一个计划里已经去掉的反向搜索。
    - trace 里不加一行：失败的目标根本没有取到这条规则时，没有地方挂。
    - 不设让规则"选择激活"的开关：那会改作者定的这条线。
    - 这条线以后要不要改，是第 8 节第 18 项。
  - 【concept B 的设计，作者没有看到过；2026-11-22，`Q02_resolution_v5.md`】**测试**（`concept_fact` 与 concept 的 target 实现之后）。
    - (a) 有 `r` 与 `Y G` 时，`concept_fact` 证得出 `X (g G)`。
    - (b) X 的 header 在 `g G` 上的一条只能靠激活得到的后果证不出。取值是结构的字段，或 extraction rule 的后果，使结果不取决于实例怎样声明。这条测试钉住作者定的线。
    - (c) `have "X (g G)" by concept_fact` 之后，(b) 里那条后果由 `concept_fact` 与 `by simp`（经 `concept_fact` simproc）都证得出。这条钉住"在证明里把 fact `X t` 说出来"这种补救，它靠去重比的是命题。
      可以加一条带条件的 selector 等式的检查（如 C 区文件 5.4 的整体等式用在 `id_hom ((g G).quotient (X.N (g G)))` 上），只在补救之后断言；不查 `carrier ((g G).quotient …)`。
    - (d) 把 `r` 写成 Y 的块里的 `[concept_intro]` lemma，在块里与块外各用一次，重做 (a) 至 (c)。
- **四个调用处都做激活，先照"fact 一进来就做、不推迟"实现**【已定】：`note_thmss` 的钩子、simp 的本地假设、proof method 的子目标前提、trigger 的目标前提。
  concept B 15:53 向作者说的是"先按立刻做写，原型里量出开销大再改成推迟"并请他定；作者 16:36 对此：「接受」。
  TAT 的 Lemma node 要跳过激活，怎样做定了（第 8 节第 5 项；作者 2026-11-27 02:58:41 UTC，`auto_concept_extraction` 2026-11-30 15:16:15 UTC 起默认关；入口计划 1.3）。
  四处照旧都做。后三处是内部调用：被上限拦下的工作在里面不接着做（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4、10 节；"只走第一遍"随检查去掉，现在只有一遍）。
  另有一处不做：selector Simpset 自己化简时收进来的前提只放进 simplifier 的本地表（第 4A.6 节）。
- **selector Simpset 的一次调用到达步数上限时的激活**【concept B 的设计，2026-11-22，`Q01_resolution_v7.md` R4；作者没有看到过这一条。
  写入的许可是 2026-11-22 16:28 那一句（文件头；这是那一题里 B 区的部分，当时留到与停机的设计一起写，修订记录 16:40 一条）】。
  - 一条 concept fact 的结构项化简时到达步数上限：激活把列表在写的样子的项上实例化（第 2.1 节"碰到总量上限时集合里留什么"的最后一点）。
  - 每条激活结果化简时各是一次调用，各有自己的步数上限；到达的那一条照写的样子进表。
  - 进表时的查重比的是写的样子；没有东西记着"这里到达过步数上限"。
- 显式写结构的 notation（如 `A *⇘G.quotient (X.N G)⇙ B`）不读 intro table，不看 concept fact，也不用 concept extraction。
  带下标的写法怎样读在 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 4.4（下标里写的 concept、标记、实例的表、类型）
  【作者 2026-11-29 在会话 concept D 里：「批准带下标的写法不再看 concept fact」；会话 concept D 2026-12-01 15:01:01 UTC 与 2026-12-02】。

### 2.3 激活列表

作者 15:43：
「每个 concept 会额外记录一个 thm list 激活列表。在定义时，对其每个 concept assumption 进行 assumption destruction，把所有获取的 concept facts 去重后加入此激活列表中。
这种去重是考虑了蕴含关系的，例如 `[monoid G, group G]` 去重后的结果是 `[group G]`，即留下最大的不彼此蕴含的那些 concept facts.
然后对新加入的 concept facts 中的 concepts 自己的激活列表也进行实例化 + selector Simpset 化简，并也去重加入 the defining concept's 激活列表中（所以此列表是传递闭包）」
「concept assumption 的蕴含本身 `concept_predicate S ==> an_assumption_in_the_concept` 不再放入 the intro table 中」。

- **header 里每条 `assumes` 都走 assumption destruction**【已定，作者 2026-11-21 09:44】：
  「确认：定义 concept 时，header 里每条 assumes 都走 assumption destruction，用当时看得见的 extraction rule；走到的 concept fact 进激活列表，并作 notation 并表的来源；拆不动的照旧丢掉」。
  - 所以不是 concept fact 的假设也算。例：`assumes ext: "sub field K L"`，`K`、`L` 是 X 的字段；
    有 `sub C G G' ⟹ C G` 与 `sub C G G' ⟹ C G'` 两条 extraction rule 时，X 的列表里有 `X ?S ⟹ field (X.K ?S)` 与 `X ?S ⟹ field (X.L ?S)`。
  - 起因（评审 `wf_2cb5c098-160` 查出的）：本文件此前把 header 假设限定为 concept 形状的，上面这种假设于是什么都不贡献；
    同样的条件若是经实例的子句来的却会被拆（第 4 节"怎样拆"），两处不一致。
  - 不是 concept fact 的假设拆出的 concept fact，作 notation 并表的来源时归第 6.1 节表里的第 5 种来源
    【concept B 的说明，评审的裁判也这样读；作者没有看到过】。
  - 【concept B 的说明，作者没有看到过】拆用的是第 4 节那个遍历，两个总量上限照常管；计数以一条 header 假设为单位。
  - 【concept B 的建议，作者没有看到过】碰到上限时的 warning 在 `concept` 命令处打。
    作者定的规矩是"只在 fact 由命令进入上下文时打"（第 4 节）；定义 concept 时算激活列表算不算这种情形，他没有说过。
  - 【**上面两条被取代**】定义 concept 时算激活列表也到 `concept_extraction_limit` 为止，每条 header 陈述是一次拆、各有一个计数
    （作者 2026-11-29 06:21:29 UTC 直接对 concept B1：「按你建议来」；它收回他 2026-11-22 13:21 的"这些地方不设任何上限"）。
    被上限停下时在 `concept` 命令处给 warning，存下的列表比完整的闭包短（它不再另记成"被截断的"）；检查与两遍都没有了（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 3、4 节）。
  - 【concept B 的设计，2026-11-22，`Q01_resolution_v7.md` R5；作者没有看到过】selector Simpset 的一次调用到达步数上限时：
    header 假设照第 2.1 节那一点拆（照写的样子）；列表去重"比之前先化简"比的是没有化简的条目，所以可能多留一条重复的。
    照写的样子存下的条目，以后每次激活这个 concept 时都会再到达一次步数上限，在后来的每个 theory 里都是。
  - 限制【已定，作者 2026-11-29 10:18:31 UTC「赞同不补」；此前是 concept B 的说明，2026-11-21 向作者说过】：concept 定义之后才声明的 extraction rule，
    不补进它的激活列表；激活列表在定义时就固定。
- **列表里存的是什么**【concept B 的读法，15:50 向作者说过，作者没有更正】：定理 `X ?S ⟹ D u`，就是 header 假设里是 concept fact 的那些、以及各条 header 假设拆出的 concept fact 的全局形式。
  上例里 X 的列表是 `X ?S ⟹ group (?S.quotient (X.N ?S))` 与 `X ?S ⟹ group (?S.normal (X.N ?S))`；
  拆出的宿主 `group ?S` 被 `X ?S` 蕴含，去掉。
  【concept B 的说明，作者没有看到过；2026-11-22 维护】上面只举了两条。照现在的规矩，这个例子里 X 的列表还有 `X ?S ⟹ group (?S.sub (X.N ?S))`：
  它由 assumption destruction 从 `group (?S.normal (X.N ?S))` 里拆出（`normal` 的条件 `subgroup`；这种条件见 `CONCEPT_INSTANCE_WHERE_PLAN.md` 第 2 节，
  作者 2026-11-22 05:24、06:37 在 concept C 的会话里定），去重时留着（本节"去重时'蕴含'指什么"里的理由与例子）。
- **闭包沿四种来源走**【已定】：major parent、直接说 `\<S>` 的假设、视图、其余的假设。concept B 问"是否就是这四种"，作者 16:31：「是」。
  - 例：Y 以 X 为 major parent，`assume "Y G"` 要带出 `group (G.quotient (X.N G))`，所以 Y 的列表含 X 的。
  - 直接说 `\<S>` 的 fact 本身不进列表（它由 `concept_entailment` 推得出），只把它的 concept 的激活列表实例化后并进来。
    视图的 fact 2026-11-30 起留在列表里、带标记，它的 concept 的激活列表照旧并进来（下面"视图的 fact 留在激活列表里，带标记"一条）。
    直接说 `\<S>` 的那一半是 concept B 把它归到作者 03:21 批的"被 X 自己蕴含的也去掉"之下得到的，这个归类作者没有单独表态（见下面"去重"一条）。
- **去重时"蕴含"指什么**【已定，作者 2026-11-21 03:21】：只认一种——两条 fact 说的是同一个结构，且一条的 concept 是另一条的祖先（查 `concept_entailment`），留后代的那条。
  经 `if` 子句、实例规则、视图推出的不算。作者：「赞同窄的」「赞同比之前先化简」「赞同被 X 自己蕴含的也去掉」。
  - 为什么只认这一种（concept B 的理由）：被去掉的 fact 用的时候必须还能由 `concept_fact` 推回来。同一个结构上沿祖先关系的推得回来；
    `group (?S.sub N)` 虽然由 `group (?S.normal N)` 推得出，却是往下拆的方向，`concept_fact` 不走这个方向，去掉就丢了。
  - 比之前先化简（concept A1 补的）：结构项先用 selector Simpset 化简，并剥掉谓词下面的截断，否则 `group (group.truncate S)` 与 `group S` 比不出来。
    （2026-11-22，`Q09_resolution_v4.md`：用的是 B 区文件 `CONCEPT_B_FACT_PLAN.md` 7.1"给出 selector-normalized form 的函数"，比的是两条的 selector-normalized form。
    这里的"剥掉谓词下面的截断"是 `CONCEPT_FACT_SEARCH_PLAN.md` 3.1 的第 2 步，剥不剥得掉看判据函数；不是得到 `u` 的那种无条件的剥。
    若在 `u` 上比，会去掉一条 `concept_fact` 推不回来的 fact。）
  - 被 X 自己蕴含的也去掉（concept A1 补的）：结构项就是 `?S`、concept 是 X 的祖先的 fact 不进列表，激活时 `X G` 本身就在表里。
    【concept B 的归类，2026-11-21 03:22 向作者说过，作者没有单独表态】直接说 `\<S>` 的假设（`cm: "comm_monoid \<S>"`）拆出的 `comm_monoid ?S` 属于这一种。
  - 例：X 有 `q: "\<S>.quotient N"` 与 `m: "monoid (\<S>.sub N)"`。留下 `group (?S.quotient N)`、`group (?S.normal N)`、`group (?S.sub N)`；
    去掉 `monoid (?S.sub N)`（同一个结构上已有 `group`）与宿主的 `group ?S`。
  - 运行时把激活出的 fact 放进 intro table 时只查"是不是已有一模一样的"，不查蕴含【已定】。
    作者 2026-11-21 03:28：「赞同运行时把激活出的 fact 放进 intro table 时，只查"是不是已有一模一样的"，不查蕴含」。
- **视图的 fact 留在激活列表里，带标记；一次激活只在"化简与规则的实例化不可交换"的地方把带标记的条存下**（如 `order (X.ord ?S)`、`comm_group (ocg.comm_group ?S)`）。
  "不可交换"指：条目在被激活的结构上化简出的 form，与"规则的结论在化简后的子项上实例化"写出来不一样；一样的地方，规则照原样倒着够得着它。
  【2026-11-30 定。一个 Opus 小组在作者的委托下定的：10:19:14 UTC：「这个你启动 Opus agent team 讨论一下最佳方案是怎样的」；
  10:19:54 UTC：「然后我交给 the team 自决了」；10:29:19 UTC：「好的，我不反对，可以让小组从整体上看看能否优化整个设计与整个系统整体」。
  他 13:35:23 UTC 批了：「激活口子的裁决：代价批了／激活口子的方案批准了」。
  全文是小组的裁决 `ai-artifacts/concept_view_facts_gap_report_2026-11-30.md`（不提交），下面叫**裁决**；这里写它的设计，论证与各个攻击的经过在裁决里。
  它是照取消 record extension 之后的设计写的（major parent 是一个视图）。没有实现，也没有跑过：裁决里的每一条都是读代码或论证得来的。】
  - 本质：一条说结构变量的陈述，如 `ocg ?S ⟹ comm_group (ocg.comm_group ?S)`，有两种用法。倒着用：当规则放着，目标来了照字面匹配，不存东西。
    正着用：知道具体结构时把它实例化，把结果存下。视图的 fact 用哪一种，此前在声明 concept 时一次选定为倒着用；
    但规则倒着够不够得着要看具体的结构，这只有激活时才知道。所以这个选择挪到激活时，逐条做。
  - 它改动作者的三条决定。这三条是小组在他的委托下定的，2026-11-30 12:50 UTC 报给了他；他 13:35:23 UTC 批了方案与代价，没有单独说这三条：
    - 2026-11-21 03:28「赞同视图的 fact 本身不进列表」：字面变了（进列表，带标记）。实质留着的确切说法【裁决第 4 节】：
      一条条目，它自己的规则照原样从它自己的前提的 form 够得着的地方，从不存；在变量上，这样够得着的条目什么都不存。
      新多出的两种条目：别名上每个视图一条重复的（同一条规则的另一个实例够得着它）；声明时视图就已经被改写掉的条目每次激活都存，变量上也存（没有规则够得着它）。
      【concept B2 12:50 UTC 对他说的是"规则够得着的从不存，变量上什么都不存"，说得太满；校对查出后向他更正了。】
    - 2026-11-23 09:38「可以」（初版维持 03:28，把"视图被实例项整块填上"记成已知的例外，第 8 节第 14 项）：收回。
      那个例外在视图的等式的条件于激活时证得出的地方都没有了；剩下的是下面"仍然够不着的"第 1 种。
    - 2026-11-20 16:53:37 UTC「赞同」里关于视图的规则的那一半（下面"只带一个 concept 前提的 intro rule 不进激活"一条；裁决把日期写成了 11-21）：收窄。
      视图的规则仍在 intro table 里倒着用；它在激活列表里的实例，规则够不着时改为存下。用户自己的 intro rule 不受影响。
  - 起因（作者 2026-11-30 在会话 concept 0 里定的三条合起来）：major parent 成了普通的视图（08:54:02 UTC）；
    simp 把实例的视图化成它的来源（02:24:52 UTC）；搜索里不按等式接（03:35:39 UTC）。
    于是实例上视图的 fact 既不由激活存下，也不再被视图的规则够着；2026-11-23 那种"已知的例外"在实例上成了常态。
  - 走一遍的例子。`concept 'a ocg = "'a comm_group" + le :: … + …`（视图 `ocg.comm_group`）；
    `concept_instance int_add: group …` 得到 `int_add.group`；`concept_instance int_add: ocg where le = …` 得到 `int_add.ocg`，接在 `int_add.group` 上。
    1. 声明 `ocg`：规则 `ocg ?S ⟹ comm_group (ocg.comm_group ?S)` 进 intro table。
       列表里留着 `comm_group (ocg.comm_group ?S)`，它是 ocg 的视图规则的结论、前提就是 `ocg ?S`：带标记，跨 1 层视图。
       列表里还有 `monoid (group.monoid (ocg.comm_group ?S))`，它是 group 的视图规则在 `ocg.comm_group ?S` 上的结论，前提由上一条经 `concept_entailment` 给出：带标记，跨 1 层。
    2. 声明 `int_add.ocg`，激活 `ocg int_add.ocg`（类型层已把等式 `ocg.comm_group int_add.ocg = int_add.group` 放进 selector Simpset）：
       - 第一条的 form 是 `comm_group int_add.group`；规则的结论照原样在 `int_add.ocg` 上是 `comm_group (ocg.comm_group int_add.ocg)`。两者不同：存下。
       - 第二条的 form 是 `monoid (group.monoid int_add.group)`；规则的前提说的子项 `ocg.comm_group int_add.ocg` 的 form 是 `int_add.group`，
         规则的结论在它上面是 `monoid (group.monoid int_add.group)`。两者相同：不存，group 的视图规则由刚存下的那条够得着它。
    3. 目标 `comm_group int_add.group` 照字面查到存下的那一条，距离 0，不留条件。此前它证不出：目标总是写成化简后的样子，对不上规则的结论。
    4. `assume "ocg G"`：`G` 与带标记的条里都没有实例常量，这些条连实例化都不做，什么都不存；目标 `comm_group (ocg.comm_group G)` 照字面对上视图的规则，和以前一样。
  - **声明 concept `C` 时**（`declare_activation`）：
    - 列表留下那次遍历找到的每一条：不再去掉视图的 fact 与跨 major parent 视图的 header 假设。
      照旧去掉的两种不变：说 `S` 自己、由 `C` 的祖先给出的；同一个结构项上被后代 concept 的 fact 盖住的（上面"去重"一条）。
      算列表的这一次遍历里，激活把它用到的每张列表的每一条都化成 form、放进表，不看标记（遍历的一个参数，只在这里设）；别处的激活都看标记。
      同一个参数也把向前用的规则关掉：列表不因它们而变（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5；concept B2 在作者的委托下定，他 2026-12-01 06:57:10、07:16:03 UTC 的话在那里）。
    - 打标记：列表算完之后，只带前提 `C ?S` 的每一条，照字面去对"声明登记在视图上的规则"。
      有这样一条规则以它为结论，并且规则的前提 `E w` 由 `C ?S` 给出（`w` 就是 `?S`，`C` 是 `E` 或蕴含 `E`），
      或由列表里说 `w` 的另一条经 `concept_entailment` 给出，那另一条也得只带前提 `C ?S`
      （2026-12-02 的收紧，来历在 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节"打标记"），这一条就带标记。标记是这条规则跨过的视图的层数：
      视图的 fact 是 1，跨 major parent 视图的 header 假设是那条链的长度；几条规则都合格时取层数最少的。
      从带标记的条的结构项上剥掉这么多层视图，得到的正是 `w`，下面叫**规则的前提说的子项**。
    - 不带标记的：别的条目（每次激活照旧都存）；带别的前提的条目；在声明时视图就已经被化简改写掉的条目（它不是任何规则的结论）。
    - "前提有东西给出"这一步不能省。concept `Y` 有一个普通字段 `g :: 'a group`（不是视图）与假设 `comm_monoid (group.monoid (Y.g \<S>))`，
      而 `comm_group` 的 header 假设登记了规则 `comm_group ?x ⟹ comm_monoid (group.monoid ?x)`：只按匹配会给 Y 的这一条打标记，
      它的前提 `comm_group (Y.g ?S)` 却没有东西给出，这条 fact 就永远不存。
    - "声明登记在视图上的规则"由一个函数说出：每个视图的规则（major parent 的在内），与每条跨 major parent 视图的 header 假设的规则。
      登记（`add_view_entries`）与打标记都读它；钩子里先登记 `C` 自己的规则，再算列表
      （这个次序不改变别的东西是论证的；concept B1 实现时用一个测试钉住：视图的规则先进表之后，算列表的那次遍历自己的 fact 不被它挡成"不是新的"）。
      这样"带标记的正好是登记了的规则从列表的其余部分够得着的"由构造成立，不是要人记住的一条规矩。
    - header 假设说的是带 qualifier 的视图时（`X` 有视图 `G: "'a group"` 时的 `comm_group (X.G \<S>)`），没有规则为它登记，它不带标记，每次激活都存；
      它的 concept 的各条经闭包并进来，各照自己的规则打标记。
    - 列表仍只在声明时写一次，之后不改。
  - **一次激活**。各处都一样：声明实例、登记规则、导入副本、证明里的 fact、simp 的本地假设、判断宿主前提。对 fact `C t` 用 `C` 的列表：
    - 不带标记的条：照旧（实例化，带着这条 fact 的前提化成 form，补强，表里没有一模一样的就放，安排后续工作）。
    - 带标记的条，激活不用化成 form 就判得出"它的 form 就是它的规则在已记下的 form 上给出的"时：不实例化，不化成 form，不存。
      这个判断叫**闸**，它前面有快的那一步。现行的写法在 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节"闸"；
      已提交，`contrib/concept` `9a279bc`（作者 2026-12-05 12:18:06 UTC 批）与 `b4373ba`（2026-12-06 07:57:26 UTC 批）。
      2026-11-30 批的写法是两条条件，都成立才跳过。
      第一条：条目与 `t` 里都没有实例常量（实例声明定义的常量，如 `int_add.group`、`sub.group`）。
      第二条：`t` 里没有带节点的等式的带 qualifier 的视图；看的是整个 `t`，不只它的头（`comm_group (ring.add (X.R s))`）。
      第二条随节点的等式而来：header 的 `where` 整块给一个节点时，那个节点有一条等式，如
      `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`，它在变量上也改写
      【concept 0 2026-12-02 定，在作者的委托下（他在 concept 0 的会话里 03:10:56 UTC：「你自决」）；`CONCEPT_NO_EXTENSION_PLAN.md` 2.3、5.13、5.17】。
      两条的理由：都成立时，selector Simpset 里没有哪条等式会把它的一个视图整个改写掉（那样的等式要么是实例的，要么是节点的等式）。
      现行的闸直接问这件事（预测：在已记下的 form 上，这一条的视图还会不会被改写；作者 2026-12-05 01:36:25 UTC），两条条件都换掉了：
      条目或 `t` 里有实例常量时闸也照预测判，可以跳过（作者 2026-12-05 15:04:47 与 16:18:37 UTC）；只有快的那一步不跳过提到实例常量的条。
      向前用的规则对得上的条，激活不跳过（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5"一次激活里"；向前用的规则没有提交）。
    - 带标记的条，闸不跳过时：实例化，化成 form。取规则的前提说的子项 `w` 与它的 form `w'`；`w'` 是同一次激活里列表的另一条的结构项或被激活的 fact 的结构项，
      一次激活之内按项记着，不另跑一次化简。**条目的 form 与"规则的结论在 `w'` 上实例化"不同时才存**（`aconv`）。
      `w` 在一次激活里记下的 form 可以不止一个（上下文在这次激活里会长）；那时与每一个都相同才不存
      【更正，2026-12-02；例子与来历在 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节"存下"】。
      存下之后它是一条普通的激活结果：补强，碰到一模一样的条目就挡，照现有的规矩得到后续工作。
    - 代码里的 `changed`（激活结果的结构项的头有没有被化简改变）只管它原来的事：哪些激活结果下一轮接着拆（作者 2026-11-22 17:14）。它不是存不存的判据。
      只看头会丢 fact：同类型的来源（`ring.monoid int.cring` 化成 `ring.monoid int.ring`，头没有变）与跨两层视图的 header 假设。
  - 由此成立的不变式【裁决 1.3，论证的】：`C t` 激活之后，`C` 的列表的每一条在 `t` 上的 form，要么是表里的一条条目，
    要么搜索从这次激活存下的条目或 `C t` 出发、照字面走安全的步子够得着。所以"视图的规则随时推得回来"不再是声明时的假设，而是逐个实例查过的。
    它说的只是被激活的那个项本身。条目里留着变量的（带参数的实例、带前提的规则存下的条目），变量日后代成别的项时它不管：
    那是 `CONCEPT_NO_EXTENSION_PLAN.md` 2.11 第 5 项记下的一种损失（四个例子，今天都证得出）。
    上面闸的理由对一次激活成立，不管这种带变量的条目：变量日后代成别的项时，header 的 `where` 映射的叶子与节点的等式也会把项挪走。
    【会话 concept 0 的小组 2026-12-01 查出：`ai-artifacts/concept_no_extension_2026-11-29/algorithm_check_ruling.md` 第 2.3 节与第 9 节】
    作者随后在会话 concept 0 里定了目标也按写出来的样子查表【2026-12-01 12:50:20 UTC：「采用目标也按它写出来的样子查表」；本会话在那边的记录里核了原话】：
    目标先照写出来的样子取键、匹配；它的 form 不同时再多一步系统的步子（leap 0）走到 form。
    写在视图上或实例项上的目标因此够得着这种带变量的条目，下面"仍然够不着的"第 1 种里目标写在实例自己的视图上的情形也够得着了；
    到达时已经写在来源上、或已经被化简过的目标仍够不着，所以激活时的存仍然需要（细节在 `CONCEPT_NO_EXTENSION_PLAN.md`；那份设计由方案评审定，不由作者批：
    他 2026-12-01 13:34:31 UTC 在会话 concept 0 里，对"是否整体批准这份设计"：「不是我来批准而是方案评审」）。
  - 各种情形：
    - 带参数或带 `if` 条件的实例：定理上留着 `concept (x ?a)`，条目带着它化成 form；存下的是一条带这个前提的规则，
      如 `concept (sub.ocg ?G ?H) ⟹ comm_group (sub.group (ocg.comm_group ?G) ?H)`，在"声明时的判断"（归 concept B1 写，`CONCEPT_NO_EXTENSION_PLAN.md` 第 6 节第 12 项）写出来之前记不安全。
      证明里 `assume "ocg (sub.ocg G H)"` 时，`concept (sub.ocg G H)` 由这条 fact 自己消掉，存下不带变量的 fact。
    - 由 major 链上 concept 的名字（如 `group = t`）或 `q = t` 给出的节点：视图被改写成 `t`，那条等式要 `concept t`。它在激活时证得出，条目就挪到 `t` 上并存下；
      `t` 是带 destruction 的实例项时接着被拆。证不出时不挪、不存（下面"仍然够不着的"第 1 种）。
    - 同类型的来源（带自己常量的 refinement 成员；refinement concept 上以 major parent 的名字给的子句，如 `group = t`；别名）：别名自己不被改写，它的视图被改写，所以存下。
      `zadd: comm_group where group = int_add.group`、`comm_group` 有 header 假设 `cmm: "comm_monoid \<S>"`、没有 monoid 成员：
      存下 `comm_monoid (group.monoid int_add.group)`；别名与来源仍是两个结构，`comm_group int_add.group` 不由此得出。
    - 来源没有提到实例的每个参数（`x a b` 的来源是 `y a`）：不带条件时存 `D (y ?a)`；带条件时存 `concept (x ?a ?b) ⟹ D (y ?a)`，照"各处都不筛"留着，
      目标 `D (y a)` 把 `x` 的条件连同 schematic 的 `?b` 留给用户。手上有这个实例的 fact 时存下的不带变量。
    - 证明里的 fact：钩子在证明的上下文里照同一条规矩激活；嵌套在参数里的来源由化简照常改写。
    - 陈述在变量的视图上、而没有哪个声明登记的规则（块里的 lemma、theory 层的 `[concept_intro]` 与 simp 规则、手上带量词的 fact）：不归这一条管，
      仍照 `CONCEPT_NO_EXTENSION_PLAN.md` 2.11 的第 1、2、5 项，由用户自己接。
  - 与别的机制：
    - 【数法已改：作者 2026-12-05 04:26:44 UTC，数 1 加这次激活真正化成 form 或存下的条数，闸跳过的条不数；结束计划第 2 节。下面这条与"带标记的算在条数里"是旧数法。】
    - 上限 `concept_extraction_limit`：每得到一条 concept fact，数 1 加它的 concept 的激活列表的条数
      【作者 2026-11-30 16:11:48 UTC 直接对 concept B1 定；`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节】。
      带标记的条算在条数里，不管存没存、闸有没有跳过【concept B1 定，对他说了，他没有反对】。
      存下的条目得到后续工作时照旧数 1（作者 2026-11-22 16:15）。
      所以这一条往列表里添的每一条，在得到那个 concept 的每条 fact 时都计进上限；研究里最长的列表有 58 条（没有节点的等式时 264 条），而上限默认是 300。
    - 碰到一模一样的条目就挡：不变。family 里不带条件时，低一层成员的节点上的那一条多半就是那个成员自己的 fact，被挡。
    - 存下的条目过时：没有新的种类；已接受的那一种里有一个变得常见的情形，写在 `CONCEPT_FACT_ENTRY_PLAN.md` 2.3。
    - 向前用的规则（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5，没有实现）：它们在每个节点上起作用。
      带标记的条化成 form 时，它的 form 不管存不存都是一个节点；被闸或快的那一步跳过的不实例化，不是节点，向前用的规则看不见它。
      `b4373ba` 起实例上的带标记的条也可以被跳过，所以小组交给那份设计的要求（同一条向前用的规则在"节点有来源"的实例上
      与在"每个字段都自己给"的实例上都有结果）现在靠两样，都是作者 2026-12-06 定的（那份文件 3.5"一次激活里"）：
      向前用的规则对得上的条，激活不跳过；存下的条目上的结果靠声明时的补全（声明 concept 时登记视图的规则那一步向前用的规则开着）。
    - 距离：存下的不带前提的条目在距离 0。带前提 `concept (x ?a)` 的是一条不安全的规则，比变量上经视图的安全规则远一步。
  - 仍然够不着的，与用户的办法：
    1. 来源的条件在激活时还证不出、之后才知道。先 `assume a: "X (pq G H)"`、后 `assume b: "H ⊆ carrier G"`：来源 `sub.group G H` 上的结论不存。
       用户把 `t` 的条件写成实例的 `if`，或在条件知道之后写 `note X.grp[OF a]`（钩子在当时的上下文里化成 form、存到来源上）。
       它落在作者的前提之内【2026-11-30 03:22:39 UTC 在会话 concept 0 里：「我们假设 `concept _` 都能被消除」】。
    2. 别名被接上了一部分：上面 `zadd` 的例子里，`comm_monoid (group.monoid int_add.group)` 证得出，这个目标里没有 `zadd`，而 `comm_group int_add.group` 仍证不出。
       它是"实例的视图化成来源"的后果，是对的；但那两个结构他 03:22:39 UTC 说要分开，这里等于接上了一部分【报给了他，他 13:35:23 UTC 连同方案批了】。
    3. 带条件的实例而来源漏掉一个参数：theory 层上用户拿到带 schematic 变量的条件。
  - 代价【他 13:35:23 UTC 批了。他批的时候没有看到的：
    链复形与它们之间的态射的六个数、上面"距离"一条里带条件的实例远一步（concept B2 15:22 UTC 补报了，他没有答）；
    `module_hom` 与短正合列的三个数、随深度指数增长的那一种形状、hom 塔的四个数、"连同一个三层 hom 塔"那半句、整块 `where` 的那一句（没有报过）。
    数字出自 2026-11-23 的两份研究，Python 模型，没有跑 Isabelle，而且是有 record extension 时数的。
    下面是有节点的等式时的数（concept 0 2026-12-02 采用，上面"闸"的第二条），出自 `CONCEPT_NO_EXTENSION_PLAN.md` 5.13；
    他批的时候看到的是没有节点的等式时的数，各条里并列写着】：
    - 列表变长。HOL-Algebra 译成 67 个 concept：各张激活列表的条数合计 22 → 约 84（今天非空的那些 22 → 32）。
      `Padic_Field`：照计划的译法（构造写成实例，`padic_fields` 不是 concept）18 个 concept 合计 0 → 26，最长的一张 4 条；
      把 sublocale 抄成 header 假设时 `padic_fields` 18 → 32（整个库 73 → 175）；写成视图时整个库 26 → 218
      （系到视图上的整块 `where` 有节点的等式，系到 `\<S>` 上的没有；没有节点的等式时整个库 30 → 271，其中 `padic_fields` 10 → 84）。
      【concept B2 2026-11-30 13:33 UTC 对他说过 `padic_fields` 18 → 29，那是另一种读法（`where` 改写视图项）下的数；校对查出后向他更正了。】
    - 为测试造的复合结构（都落在今天是空的列表上；它们的整块 `where` 都系到带 qualifier 的视图上，有节点的等式）：
      `module_hom` 4 条，一个短正合列 7，短正合列之间的态射 19（另带一个 module 视图时 25）；
      长度 3、5、8 的链复形 10、16、25，它们之间的态射 23、37、58（链复形这两组是研究里"改写嵌套的视图项"那一栏的数，没有照定下的范围重跑）。
      没有节点的等式时依次是 6、23、69（89）与 30、56、95、89、159、264。
    - 随深度怎样涨：视图套视图、各层的下层结构不系在一起时指数增长（2、6、14、30…，结构本身就有这么多不同的分量）
      【已签：作者 2026-12-12 09:16:45 UTC 在会话 B3「第 6, 8, 9, 10 条签收」的第 8 条；他看到的是条数与"时间跟着涨"，没有具体的时间；补救是用 `where` 把共用的部分写成同一个】；
      每层两个、由整块的 `where` 系到带 qualifier 的视图上时是平方的（2、5、9、14…；没有节点的等式时同样指数增长）；
      `CONCEPT_NO_EXTENSION_PLAN.md` 2.9 的 hom 塔有节点的等式时是线性的：5、8、11、14（`hom` 之上一到四层，手数的；没有它时 7、14、23、34）。
    - 取消 record extension 之后每个结构项沿 major 链每层再多一条（一个 ring 3 条而不是 1 条），没有数过。
    - 这些都要在第一个移植过来的库上实际数一遍，连同一个照 2.9 写的三层 hom 塔【裁决 1.7；还没有人做】。
    - 每次激活：闸跳过的条不多做什么（`assume "ring R"`）；闸不跳过的每条带标记的一次实例化、一次有上限的化简、一次比较。
      下面的时间是在 2026-11-30 批的两条条件之下量的；现行的闸跳过得更多（reasoner 计划第 7 节）。
      时间：列表长 3、30、264 条时量过，数在 `ai-artifacts/concept_extraction_examples_2026-12-01/design.md` 与它指到的输出里。
    - 【旧数法下的代价；2026-12-05 起只数真正化成 form 或存下的条（上面"与别的机制"的说明）。】
    - 列表的每一条在这个 concept 的每条 fact 上都计进上限（上面"与别的机制"）：列表变长就是计数变多，一条 58 条列表的 concept fact 用掉 59
      （没有节点的等式时最长 264 条，用掉 265）。
      这个数法是他 16:11:48 UTC 定的，在他批这份代价之后。
    - 多存的条目：实例比它的来源多说了东西的每个节点一条；别名的每个视图一条重复的；声明时视图就被改写掉的条目每次激活都存；
      带条件的 family 成员叠在一起时有冗余的条目（不改变任何结果，没有数过）。
      节点的等式之下还有两种【`CONCEPT_NO_EXTENSION_PLAN.md` 5.13】：节点上的 concept 比等式右边的说得多时，那一条在变量上也存
      （`ab_hom` 的 `comm_monoid (monoid_hom.MA …)`）；激活说在带节点的等式的视图上的 fact 时，被挪动的带标记的条都存下
      （`assume "comm_group (group_hom.GA h)"` 存 `comm_monoid`、`semigroup`、`carrier` 三条，`group_hom h` 在手时后两条重复；
      `monoid` 那一条不在 `comm_group` 的列表里：同一个结构项上的 `comm_monoid` 盖住了它，上面"去重"一条）。
  - 没有采用的（理由与反例在裁决第 3 节）：按结构项的头判；在第二份表里另记；激活时沿每个 concept 自己的规则走一遍；不改写同类型来源的视图；
    搜索里沿来源接；声明实例时为每个节点登记一条规则；激活时读实例的记录；带标记的每次都存；在来源的条件没有消掉时带着条件存；按蕴含筛掉冗余的；
    更细的闸（只在条目或项里提到"视图会被改写的"实例常量时才做；它要为每个常量另记一份记录，省下的只是没有任何来源的实例声明时的那几次化简）。
  - 实现时要过的测试：裁决第 6 节列了 19 条，每条带着它必须抓住的变异；其中第 10 条与第 6 条的一个变体在类型层重写之前就能在现在的代码上跑。
    那一节末尾列了不跑就核不了的几件。
  - 小组看了整个系统之后采纳的三条（都不改作者的决定）：一条原则，"化简与实例化可交换的地方倒着用，不可交换的地方把实例存下"；
    登记了哪些规则由一个函数说出；`changed` 只管接着拆什么。它留下一个没有定的方向，交给 concept B1 与 concept E：
    把向前用规则做成也补全陈述在视图上的 `[concept_intro]` 规则的那一个机制（裁决第 8 节第 4 项；它要改作者的三条决定，代价不知道，现在不问他）。
  - 代码归 concept B1（裁决第 5 节末列了各函数的改动）；排在它那一批提交与停机的实现之后，随类型层照取消 record extension 的设计重写时做。
    做出来之前的现状：实例上视图的 fact 不存；`concept_instance` 的证明义务里碰到它时由第一阶段构造，用户重新证。
    裁决已转给 concept 0（它已写进 `CONCEPT_NO_EXTENSION_PLAN.md` 的 2.3、2.11、5.13）、concept B1、concept C、concept E。
    小组的各份方案、攻击与被取代的候选在 `ai-artifacts/concept_view_facts_gap_2026-11-30/`（不提交）。
- **闭包是有限的**（concept B 的推理）：header 假设只能提到先定义的 concept，不能提到正在定义的这一个。
  【concept B 的说明，2026-11-22，作者没有看到过】这个推理只管列表套列表这一层。
  有了 extraction rule、又让化简改变了头的激活结果接着拆之后，算列表的那次拆会停，靠的是上限（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节；2026-11-29 之前靠的是检查）。
- **header 假设的规则不再进 intro table**【已定，上面第二句原话】。
  它取代 05:33 至 15:43 之间的做法（给每条 header 假设及它拆出的 concept fact 各写一条规则 `X ?S ⟹ …` 进 intro table，标不安全）。
  改成激活之后（concept B 的说明）：fact 进来时就知道 `?S` 是谁，`?S` 只出现在字段里的假设（如 `group (prod (X.f \<S>) (X.g \<S>))`）也用得上；
  进上下文的是化简过的具体 fact，具体实例上查表时写法对得上。
  搜索里原来为这类规则加的"参数化简后再匹配"随之去掉（作者 15:55 在 concept A1 的会话里：「好的，赞同去掉」；`CONCEPT_FACT_SEARCH_PLAN.md` 3.2）。
- **只带一个 concept 前提的 intro rule 不进激活，仍放 intro table；视图的规则也留在 intro table**【已定】。
  【2026-11-30：关于视图的规则的那一半被小组的裁决收窄了（规则仍在 intro table 里倒着用；它在激活列表里的实例，规则够不着时改为存下），
  见上面"视图的 fact 留在激活列表里，带标记"一条。用户自己的 intro rule 不受影响。
  2026-12-01：一条引理只在不能当 introduction rule 时才是向前用的规则，没有一条引理两样都是（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5）。】
  （这里的"不进激活"指不把规则本身当作激活列表里的一条向前推。它与第 2.2 节"带 concept 条件的规则登记时不激活"是两件事，
  后者说的是登记时不把结论的 concept 的激活列表实例化；concept B 2026-11-21 16:28 向作者讲过这个区别。）
  作者 16:31 问：「我在想只包含一个 concept premise 的 intro rule 是不是也可以进激活机制而非直接进 the intro table？」；
  concept B 16:34 建议不进，作者 16:53：「赞同」。
  作者那句「赞同」引的是标题"只带一个 concept 前提的 intro rule：我建议不进激活，仍放 intro table"；"视图的规则也留着"是那个标题下的一段，算在内是由此推的。
  理由（concept B 的）：这类规则的结论可以是前提的同一个 concept 或它的后代，闭包不终止（`center G`、`center (center G)`、…）；
  激活列表在定义 concept 时就固定，intro rule 是之后陆续加的；每条 fact 进来都要为每条这样的规则生成一条；
  它们的结论是 `D (f ?S)`，按 `f` 查表没有匹配上的困难。

### 2.4 声明 `concept_instance` 时

- **声明实例时也做激活**【已定】。作者 15:52 在 concept A1 的会话里（引着"theory 数据那部分也要做激活"）：「是的，在定义 concept_instance 时候做」。
- **怎样做**【已定】：命令在实例的上下文里把实例的 fact 交给 assumption destruction，激活出的 fact 带着原前提导出到 theory 数据。
  【现行的写法：登记时前提带在定理上、不假设（作者 2026-11-28 14:24:38、11-29 06:13:05 UTC；入口计划 3.1、2.2 的 `add_instance_entries`）。】
  这是 concept B 16:02 的读法，作者 16:11：「确认」。
  - 全局实例 `zx : X`（字段 `N` 的值是 `K`）：得到事实 `group (zx.quotient K)`。
  - 隐藏字段不是字面的 `True` 的实例（有条件的全局实例、体内实例）：得到带着实例原前提的规则。
    "实例原前提"在这里指实例上下文的那一条假设 `concept (实例项)`，不是实例的前提表（上一行与下面各处说"带着实例的原前提"都是这个意思；concept C 2026-11-23 提醒这个说法容易读错）。
  - 命令在声明时用的这个实例上下文从 theory 建起，不嵌在宿主的块里【2026-11-23，concept C 定并转告，C 区 5.2】：
    嵌在块里的话，导出会经过块的 `C_axiom`，把 `C ?S` 加回到条目上。所以激活出的条目带的是 `concept (实例项)`，宿主前提判为推得出与推不出时相同。
  - 带参数而没有任何条件的全局实例（`concept_instance int_mod: ring … for n`）：它的上下文什么都不假设（第 5 节第 1 项，2026-11-23 改），
    激活又是在同一个上下文里做的，所以得到的是不带前提的事实。2026-11-23 之前这一行写的是"带参数或带 `if` 的实例：得到带着实例原前提的规则"。
- **不起名，条目本身留在 intro table**【已定】。作者 2026-11-21 02:48：「赞同声明实例时激活出的条目不起名，条目本身留在 intro table」。
  所以激活在声明实例时和在上下文里一样，只往 intro table 里放条目。
  - 它改掉 2026-11-20 的做法：名字用实例名加假设名（`zx.q`、`zx.q.normal`；concept A1 的建议，作者 16:00 在 concept A1 的会话里「2. 按你建议来」）。
  - 经过：作者 2026-11-21 02:28 问「为什么会有 `foo.q : P ?a ⟹ group ((foo ?a).quotient K)`？需要这个吗？你不是说激活仅仅是配置 concept intro table 吗？」；
    02:38 指出「……没有这个用户还是能进行手动推理呀 用户可以自己 `X.q : X ?S ⟹ group (?S.quotient (X.N ?S))` 拼接 `P a ==> X (foo a)` 对吗？」。
    concept B 02:39 答对：`X.q[OF foo[xOF h]]`，结论里的 `X.N (foo a)` 再经化简成 `K`。
  - 作者 2026-11-21 02:48 对名字的总的看法：「我认为需要 name binding 的其实都有了？每个 instance 自己的 assumption 都是有名的……；每个 concept definition 的视图与assumption 都是有名的。所有的 concept entailment facts 都是有名的？」
    concept B 随后答：基本是。实例的 `if` 子句、concept 定义里的 `assumes`、视图（用 qualifier）、major parent（用 parent 的 concept 名，如 `ordered_group.group`）、
    用户的 `[concept_intro]` 规则都有名字；实例自己的规则用裸名加 xOF。没有名字的两处是通往 base `concept` 的那条边与视图的事实 `concept (C.q ?c)`，都是作者先前接受过的。
    （上一行是 2026-11-21 的情形；2026-11-25 起不写名字的规则也能登记，条目不存名字。）
  - 随之不用再定的：激活出的名字的全名形状、与同一前缀下别的名字撞了怎么办。C 区评审 C10 回到它本来的范围（导入副本与实例自己的 fact）。
  - `CONCEPT_FACT_SEARCH_PLAN.md` 原先说的两种"不进 intro table、只绑名字"的激活结果，现在什么都不留（concept A1 已改 `CONCEPT_FACT_SEARCH_PLAN.md`：「都不进 intro table，也不留别的」）。
- **带前提的那种条目的标记、哪些不进 intro table**：写在 `CONCEPT_FACT_SEARCH_PLAN.md` 2.1"第六类"、2.3 表后第五条，这里不另抄。
  【"前提里的变量在结论里不出现的不进表"已推翻：作者 2026-11-27 05:13:59 UTC「各处都不筛」；只剩结构项是变量的不进表。】
  要点：声明时对每条做一次判断，通过的与实例自己的规则同样对待，不通过的标不安全；
  前提里的变量在化简后的结论里不出现的、化简后结论的结构项剥掉外面的截断之后是变量的，不进 intro table，也不留别的。
  （作者 16:37、17:14 在 concept A1 的会话里定；后一种是 concept A1 18:16 照作者 17:16 的授权定的。）
- **用户登记的规则不做激活**（concept A1 对作者 15:52 那句话的读法，它向作者说过；`CONCEPT_FACT_SEARCH_PLAN.md` 2.1）。
  【2026-11-21 15:27 作者定了每条进表的路都在进表时激活（第 2.2 节）：用户登记的不带前提的事实登记时要激活，这一句对它们不再成立；
  带前提的规则 2026-11-22 03:57 也定了：没有 concept 条件的登记时激活，有 concept 条件的不激活；导入进来的副本照同一条线分（第 2.2 节）。
  所以这一句现在只对用户登记的、导入进来的带 concept 条件的规则成立。】
- "参数化简后再匹配"去掉之后，带前提的激活得到的条目只对结构是变量的目标对得上；带参数的实例作用在具体实例上时退回实例自己的规则（concept A1 的说明，`CONCEPT_FACT_SEARCH_PLAN.md` 3.2）。
- 激活在命令里发生的确切时机（相对于绑定裸名 fact、登记 intro rule 的先后）【没有定，第 8 节第 3 项】。
  【2026-11-27 定了：登记与激活是同一次调用，先后的问题不存在了。
  做这两件的是 B 区的 `add_instance_entries`，上面"怎样做"说的实例上下文由它自己从 theory 建；命令只调它。
  写在 `CONCEPT_FACT_ENTRY_PLAN.md` 第 2 节。】
- **2026-11-22 停机的设计对这一节的三处**（第 4A 节）：
  - 声明实例时的那次拆 2026-11-29 起也到 `concept_extraction_limit` 为止，被停下时在声明处给 warning，导出的只有被停下之前的条目
    （`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节；它收回 2026-11-22 13:21 的"不设上限"）。
  - `concept_instance` 判断要不要宿主前提的那几次拆，上限是固定的常数 50（2026-11-23 改，此前不设上限；第 4A.3 节表后"判断宿主前提的上限"一条）；
    它用的上下文从 theory 另建（同一节"判断宿主前提用的上下文"一条）。
  - 化简改变了头的激活结果现在接着拆；声明实例时，这样拆出的东西与它们的激活结果导不导出【2026-11-23 定了，concept B，照第 2.2 节"导出什么"的同一条线】：
    - 实例的上下文什么都不假设时（激活出的条目不带前提）：除了上面"怎样做"说的激活出的 fact，还导出这次拆放进 intro table 的全部条目，
      也就是在一个上下文里 `assume` 实例的 fact 会放进表的东西。只进 intro table，不起名。
    - 实例的上下文有假设时（激活出的条目带着实例的原前提）：照上面"怎样做"，只导出激活出的 fact，不多导出。
    - 理由同第 2.2 节"为什么这样分"。它也答了第 8 节第 14 项里"声明实例时导出的条目变多是否接受"：不带前提的变多，带前提的不变。
- 【concept B 的设计，2026-11-22，`Q01_resolution_v7.md` R5；作者没有看到过】selector Simpset 的一次调用到达步数上限时：
  声明实例时的激活与导出的条目都照写的样子（同第 2.2 节"selector Simpset 的一次调用到达步数上限时的激活"）。

### 2.5 手上的 fact 比实例所声明的 concept 弱时：destruction lemma 的前提与补强

**问题**。`sub` 是按 group 声明的实例。上下文里只有 `monoid (G.sub H)` 时，按实例自己的 concept 陈述的 destruction lemma
（`group.sub.closed: group (group.sub ?G ?H) ⟹ …`）用不上，这条假设什么也拆不出，尽管它在逻辑上蕴含 `sub` 的全部条件。

作者 2026-11-21 03:34 提了两条做法，concept B 赞同：
「我认为根本上在于 group.sub.closed 等最初导出时就应该写成 `concept (G.sub H) ⟹ closed 那条条件` 你觉得如何？
当然 `concept (G.sub H) ⟹ group (G.sub H)` 这种 rules 也可以存起来，之后任何 intro rule 进 the table 时候，对其结论做这样的自动补强。你觉得如何？」

**destruction lemma 的前提写成 `concept (实例项)`**【已定】。
- 如 `group.sub.closed : concept (G.sub H) ⟹ …`、`group.sub.ambient : concept (G.sub H) ⟹ group G`。
- assumption destruction 于是不分情形：手上是哪个 concept 的 fact，都先由"每个 concept 都蕴含 `concept`"推到 `concept (实例项)` 再拆。

**每个实例存一条定理 `concept (实例项) ⟹ D (实例项)`**【已定】，`D` 是声明实例时写的 concept。
- 如 `concept (group.sub ?G ?H) ⟹ group (group.sub ?G ?H)`。它成立，是因为实例的条件记在结构的隐藏字段里。
- 【做法是 concept A1 说的，没有试过；实现归 concept C 的命令】它由 `concept_instance` 命令在证明结束时做出：
  隐藏字段的等式 `concept (实例项) = ⟨各条 if 的合取⟩` 给出各条 `if`，再接实例自己的规则。
  **它的形状对每个有自己常量的实例都一样，恒是 `concept t ⟹ D t`**【2026-11-23 改，concept C 定并转告，见第 5 节第 1 项的标注；concept B 没有核它的核查小组的结果】：
  隐藏字段是字面的 `True` 时，它就是 `D t` 加一条恒成立的前提。
  此前这里写的"不带 `if` 的实例它就是 `D (实例项)` 这条定理本身"不对：照那句，补强那一步（把 `monoid ?S ⟹ concept ?S` 接到 `x.of_concept` 上）
  与 `x.of_concept[xOF m]` 对这类实例都没有前提可接；它对 `dual` 这种不带 `if` 的体内实例也不成立。
  做好之后存在类型层的实例记录里。类型层自己做不出它，因为类型层没有关于谓词 `D` 的事实。
- 它的名字是实例名加 `of_concept`，如 `group.sub.of_concept`【已定，作者 2026-11-21 08:27：「建议 group.sub.of_concept」】。
  用户手动把较弱的 fact 接上去时用它：`m : monoid (G.sub H)` 时 `group.sub.of_concept[xOF m]` 是 `group (G.sub H)`。
  `of_concept` 像 `ambient` 那样是保留名，用户的 `if` 子句不能叫这个名字。这原是 concept B 的读法；
  作者 2026-11-21 09:10 在 concept C 的会话里批了拒绝同名子句的报错文案（C 区文件 10.1；concept C 转告，concept B 没有核它的转录）。
- 它自己不进 intro table【已定，作者 2026-11-21 08:27 对 concept B 的这条建议：「实例存着的那条定理按你建议来」】。
  有了补强它在表里是多余的，而且会让搜索绕圈：要证 `group (G.sub K)` 就转去证 `concept (G.sub K)`，后者又可以由 `group (G.sub K)` 推出。
  它只有两个用处：补强那一步用它；用户按名字手动用它。
- 它怎样做出来【2026-11-23，concept C 定并转告，C 区 5.2；它取代上面"做法是 concept A1 说的"一点里的做法；concept B 没有核】：
  由"把实例的每条前提经 destruction lemma 换成 `concept (实例项)`"的那个函数做；实例自己的规则与裸名上的 iff 再由它与隐藏字段的等式做出。

**补强**【已定】。对象是一条结论为 `C t` 的定理，`t` 是按 `D` 声明的实例项。
【实现，concept B 的设计，2026-11-22，`Q09_resolution_v4.md`】"`t` 是实例项"在 `u` 上判，与拆的时候判头看的是同一个结构项（第 2.1 节第一条）。
`C` 满足判据（它下面的截断剥得掉）时，与下面写的完全一样。selector-normalized form 里 `C` 下面还留着截断时：原来那条留着，另添结论是 `D u` 的那条；
那一条是把实例存着的 `concept u ⟹ D u` 接在那个值带着的 `前提 ⟹ concept u` 后面得到的。
原来那条要留，是因为没有 `C` 的规则，`D u` 推不回它（下面那句"原来那条若被它蕴含就不留，否则留着"）。
例：`osub` 是 `ordered_group` 体内的实例，`weird_group` 没有规则；`weird_group (group.truncate (G.osub H))` 进表，表里得到它自己和 `ordered_group (G.osub H)`。
下面表里第一行（`C` 是 `D` 的严格祖先）说的"只放换过的那条"，同样只在 form 里不留截断时成立；留着截断时原来那条也留，因为 `concept_entailment` 推不回带截断的那条。
另添的那条照已定的规矩记 `Unsafe`（它的结论推不出留着的那条；`CONCEPT_FACT_SEARCH_PLAN.md` 2.1）。
规矩只有一条：结论推不出 `D t` 时，intro table 里要有一条结论是 `D t` 的；原来那条若被它蕴含就不留，否则留着。
结论是 `D t` 的那一条这样得到：前提不动，在后面接上两条现成的定理。

```
输入        :  P ?H ⟹ monoid (G.sub ?H)                 （用户的规则）
接上第一条   :  monoid ?S ⟹ concept ?S                   （每个 concept 都蕴含 concept）
接上第二条   :  concept (G.sub ?H) ⟹ group (G.sub ?H)    （实例存着的那条）
输出        :  P ?H ⟹ group (G.sub ?H)
```

intro table 按结论查，所以要证 `group (G.sub K)` 时，结论是 `monoid (G.sub ?H)` 的条目查不到，结论是 `group (G.sub ?H)` 的查得到。

按 `C` 与 `D` 的关系分四种情形，以按 group 声明的 `sub` 为例：

| `C` 与 `D` 的关系 | 例 | intro table 里放什么 |
|---|---|---|
| `C` 是 `D` 的严格祖先 | `monoid (G.sub H)` | 只放结论换成 `group (G.sub H)` 的那条；原来的由 `concept_entailment` 推得回来 |
| `C` 就是 `D` | `group (G.sub H)` | 原样 |
| `C` 是 `D` 的后代 | `comm_group (G.sub H)` | 原样；`group` 本来就推得出 |
| 互不为祖先 | `comm_monoid (G.sub H)` | 两条：原来的，和另添的 `… ⟹ group (G.sub H)`。从 `group` 推不回 `comm_monoid`，所以原来的不能丢 |

- 第一种，作者 2026-11-21 05:22：「赞同只在条目的 concept 是实例所声明的 concept 的严格祖先时补」。
- 第四种，作者 2026-11-21 05:29：「可是你若补了，那原本的 comm_monoid (G.sub ?H) 是不是就证不出来了？此时是不是两个 rule 都要有？」；
  2026-11-21 05:35 对"原来的留着，另添一条结论是实例所声明的 concept 的"：「好的，赞同」。
- **只对实例造的结构补，视图不补**。作者 2026-11-21 05:09：「赞同只对实例造的结构补，视图不补（视图没有自己的条件，补不出更强的）」。
- **凡是往 intro table 里放条目，都先补强**（这个说法是 concept B 的；作者定的是下面三条路各自都补）。进表的路有三条，作者分两次定的：
  2026-11-21 05:22：「赞同声明成规则的，进上下文的 fact，在这两个瞬间进行补强」；2026-11-21 08:27：「激活出的 fact 赞同补强」。
  - 声明成规则的（`lemma r [concept_intro]: "P ?H ⟹ monoid (G.sub ?H)"`）：登记时补一次，表里存补过的。
  - 进上下文的 fact（`assume s: "monoid (G.sub H)"`）：assumption destruction 把它放进 intro table 的那一步补，表里放的是 `group (G.sub H)`。
    名字 `s` 指的仍是用户写的 `monoid (G.sub H)`。
  - 激活出的 fact：放进 intro table 之前补。激活列表里的 fact 在定义 concept 时已经补过，这一步管的是化简之后结构项的头才变成实例常量的。
    例：X 有假设 `monoid (\<S>.A)`，`A` 是 X 的一个本身是结构的字段；具体的 `zp` 里 `A` 的值是 `G0.sub H0`。
    对 `X zp` 激活、化简后得到 `monoid (G0.sub H0)`，补成 `group (G0.sub H0)` 再进表。
- **进上下文的 fact 补强之后，`[intro!]` 两条都挂**：用户写的那条与补过的那条【已定，作者 2026-11-21 08:27 对 concept B 的这条建议：「按你建议来」】。
  【concept B 的读法，2026-11-22，`Q09_resolution_v4.md`】"用户写的那条"指化成 form 之后的那条 fact：它是相对补强说的，
  同第 2.1 节"'进来时的样子'是相对补强说的"；分册第 2 节接口里 `safe_intro` 的注释本来也是给登记的那条 fact 挂 `[intro!]`。
  只挂补过的，`blast` 关不掉用户刚假设的 `monoid (G.sub H)`；只挂用户写的，`blast` 关不掉 `group (G.sub H)` 而 `concept_fact` 关得掉。
  （挂不挂 `[intro!]` 仍照各调用处的规矩，第 2.1 节；这里说的是要挂的时候挂哪几条。）
- **补强之后进表的每一条，各自按自己的 concept 激活，各自查表里是不是已有**【已定，作者 2026-11-21 09:30：「意见二按你建议来」；评审 `wf_2cb5c098-160` 查出的】。
  （"意见二"是 concept B 向作者汇报评审时给这一条编的号；它的建议就是本条与下一条。）
  - 前三种情形进表的只有一条，用它的 concept 的激活列表。
    第一种情形只激活 group 的列表就够：激活列表沿 parent 取了闭包（第 2.3 节），group 的已含 monoid 的。
  - 第四种情形进表的是两条，两个 concept 互不为祖先，谁的列表也不含谁的，所以两条都要激活。
    例（评审里的）：`concept 'a Y = "'a comm_monoid" + assumes u: "comm_group (\<S>.units)"`，`assume y: "Y (G.sub H)"`。
    进表的是原来的 `Y (G.sub H)` 与另添的 `group (G.sub H)`。只激活 group 的列表的话，`comm_group ((G.sub H).units)` 进不了表；
    header 假设的规则已不进 intro table（第 2.3 节），实例 `units` 自己的规则只给出 `group ((G.sub H).units)`，`concept_fact` 没有别的路推出它。
  - 另添的那条也要激活：它已在表里，以后用户再写同一条命题时不会再激活（第 2.2 节）。
  - 此前这里写的是"激活用的是补过之后那个 concept 的激活列表"；那句写于只有第一种情形的时候（2026-11-21 05:11），第四种是 05:29 之后才定的。
  - 【concept B 的说明，作者没有看到过】用户登记的规则与导入的副本有 concept 条件时，补强之后的条目带着规则的前提（上面"前提不动"），
    所以照 2026-11-22 03:57 的那条线，它们同样不激活。见第 2.2 节"用户登记的、导入进来的有 concept 条件的规则登记时不激活：后果与补救"一条。
    【那条线 2026-11-27 已推翻（第 0 节"激活"一条下的说明），它们也激活。】
- **另添的那条不计入 concept fact 的总量上限**【已定，作者 2026-11-21 09:30，同上一条；是 concept B 提的】：它不是拆出来的，每条进来的 fact 至多添一条。
  【2026-11-22：concept fact 的总量上限撤了；在 `concept_extraction_limit` 下，另添的那一条同样不数（第 4A.3 节）。
  2026-11-30 16:11:48 UTC 的数法下它怎样数还没有人定（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节末）。
  后来 concept B1 在作者 2026-12-01 12:28:54 UTC 的委托下定了（结束计划第 2 节第二条细则）；2026-12-05 的新数法下只数真正化成 form 或存下的条。】
- 定义 concept 时建激活列表走的是 assumption destruction，所以列表里的 fact 是补过的【concept B 的说明，2026-11-21 05:11 向作者说过】。
- 声明实例时把实例的 fact 交给 assumption destruction 的那一步同样带上补强【concept B 的说明，作者没有看到过】。
- 查重见第 2.1 节"去重"：第一阶段查的是走过第一阶段的命题的集合，比的是 fact 进来时的命题，不是补过的；进表时查 intro table，比的是补过的。
  此前这里写的"次序是先补强、再查表里是不是已有、再激活"由它取代。
- 【concept maintain 读 E 区文件得到的，2026-11-21 06:47 向作者说过】导入进来的副本只经 `[concept_intro]` 的登记进表，所以也带上补强；
  补强按副本的结论判，不按原件的。实现时留意：导入去重命中时、目标 concept 以后新增带 `[concept_intro]` 的 lemma 而补导入时，
  同一条规则会再来登记一次，进表时的查重（比补过的）要挡得住。
  【2026-11-22 维护，照 concept E 同日的通知：作者 2026-11-22 改定了导入的设计，写在 E 区文件 `CONCEPT_E_IMPORT_PLAN.md` 5.3。
  副本不再经 `[concept_intro]` attribute 进表，改经登记"系统做出的条目"的那个函数；`[concept_intro]` 的副本不起名，也不记名字表达式；
  结论改写后没有变的 `[concept_intro]` 规则不做副本，那个导入处也就不为它激活。
  所以上面"只经 `[concept_intro]` 的登记进表"与"同一条规则会再来登记一次"两句不再是现状。
  副本进表时照样带上补强、按副本的结论判：进表的那个函数是 concept B 的，照第 2.5 节做【concept B 的说明，作者没有看到过】。
  自动导入处怎样跟上以后新增的规则，见 E 区文件 5.3"保持最新"。】
- 补强出来的条目怎样算代价、标什么安全标记，由 `CONCEPT_FACT_SEARCH_PLAN.md` 定（属 concept A1）：
  - 代价：目标 `C t` 的 `t` 是按 `D` 声明的实例项、`C` 是 `D` 或 `D` 的祖先时，把目标当作 `D t` 来算（`CONCEPT_FACT_SEARCH_PLAN.md` 4.2）。条目上不多记东西。
  - 标记：换掉结论的条目沿用原来的标记；另添的条目一律记 `Unsafe`（`CONCEPT_FACT_SEARCH_PLAN.md` 2.1、2.3）。
- 补过的、另添的条目不再是用户那条定理，`name_of` 怎样写它们【没有定，第 8 节第 7 项】。
  【2026-11-25 定了：Sledgehammer 里每条 concept fact 统一写成 `[[concept_fact "P"]]`（作者 2026-11-25 10:51 UTC），
  条目都不存名字（concept B 列给作者的后果，他没有反对），所以这个问题没有了（B 区文件 7.1 `name_of` 一条的"2026-11-25 定"一块）。】

**xOF 跟着改的**（xOF 在 A 区的 `rule_attributes.ML`，还没有写，归 concept A1）：

- **后代的 fact 可以填祖先的前提**【已定】。作者 2026-11-21 05:09：
  「赞同xOF 在填 concept t 这种前提时，接受任何关于 t 的 concept fact，而且可以一般化，不只是对于 the `concept` 而是一般地对所有的 concept 间的蕴含关系。你觉得如何？」；
  concept B 赞同。
  【concept B 的说明，2026-11-21 05:11 向作者说过；实现归 concept A1】前提的头是 concept 谓词 D、给的 fact 的头是另一个 concept 谓词 C、
  `concept_entailment` 说 C 蕴含 D 时，xOF 先把 fact 变成 `D t`，再照常填。
  例：`foo: "monoid ?G ⟹ P ?G"`，`g : group G`，`foo[xOF g]` 得 `P G`。
  `concept` 是所有 concept 的祖先，所以 `group.sub.closed[xOF s]` 里 `s` 是哪个 concept 的 fact 都行。
- **只走"后代填祖先"这一个方向**【已定】。作者 2026-11-21 05:22：「确认只走"后代填祖先"这一个方向」。
  拿 `monoid (G.sub H)` 去填 `group ?X`，xOF 不做；用户手动时用 `group.sub.of_concept` 自己接一步。
- **前提的谓词是变量时照 OF 原样合一**【已定】。作者 2026-11-21 05:22：「确认前提的谓词是变量（?C ?G）时照 OF 原样合一」。

## 3. 打开 concept 的块

为结构 `\<S>` 打开 concept C 的块，做四件事，没有一件是专门放 fact 的【已定：concept B 16:02 的读法，作者 16:11「确认」】：

1. fix `\<S>`。
2. 假设 `C \<S>`，名字是 `C_axiom`。它是一条普通的假设，经 `note_thmss` 的钩子走标准的 assumption destruction，最后一步是激活。
   【2026-11-23 改名：此前叫 `C_axioms`。作者 16:14 UTC 对 concept B：「确认一下 group_axioms 这个 name binding 也还会有对吗？我建议改名为 group_axiom」；
   16:30 UTC 在 concept A1 的会话里：「group_axioms 要改名 group_axiom」（concept B 在那个会话的转录里核过）。它归 A 区。
   本文件第 9 节与记录文件（`CONCEPT_DEFINING_CONTEXT_LOG.md` 的第 7 节与修订记录）里讲旧事的地方仍写 `C_axioms`，那是当时的名字。实例上下文里的 `sub_axioms` 等 2026-11-24 也跟着改成了 `sub_axiom` 等（第 5 节第 2 项）。】
3. 接上查找链，让短名找得到 C 与它祖先的 lemma。
4. 打开 `global_form` 的开关。

第 3、4 件是 target 自己的事（名字怎样解析、定理怎样导出）。
所以块里和块外得到的 fact 完全相同；区别只剩名字：块里写 `q`、`assoc`，块外写 `X.q[OF a]`、`group.assoc`。

不变的：不给 lemma 造本地副本（A 区 2.3"打开时不激活"说的是这件事；那里的"激活"指给 lemma 造副本，与本文件的"激活"不是一回事）。
此前公共文件第 9 节、分册第 2 节末条写的"打开时接着做的一步"（算一次 morphism、按清单逐项套用）不再存在。

**块里各种 fact 从哪里来**：

| fact | 例（`\<S>` 是块的结构） | 怎样得到 | 作者的原话 |
|---|---|---|---|
| 块自己的 | `C \<S>` | 就是那条假设 | 2026-11-19 10:54「只要还被登记就要挂」（指它照旧挂 `[intro!]`） |
| major parent 及更远的祖先 | `group \<S>`、`monoid \<S>`、`concept \<S>` | `concept_fact` 沿 parent 规则推 | 2026-11-19 10:40「不再提取 major parents 的祖先（例如 monoid \<S>、concept \<S> 这些），也不再将其注册到 intro!」；10:54「我赞同读法一」（连 major parent 那一层也不放） |
| 视图的 fact | `order (ordered_group.ord \<S>)` | `concept_fact` 用视图的规则 `C c ⟹ D (C.q c)` 推 | 2026-11-19 16:23「赞同不放」 |
| 两层视图的 fact | `order (ordered_group.ord (ordered_ring.add \<S>))` | 视图的规则，走两步 | 2026-11-19 16:12「确认两层视图的 fact……完全不处理，既不进 intro table 也不挂 [intro!]」 |
| 直接说 `\<S>` 的 header 假设 | `comm_monoid \<S>` | `concept_fact` 沿 parent 边推 | 05:33「"赞同不放"也包括 cm: "comm_monoid \<S>" 这一类」 |
| 说别的结构的 header 假设 | `group (\<S>.quotient N)` | 激活放进 intro table（第 2 节） | 15:43，见第 2.3 节 |

- 这改了 A 区 2.3 里作者 2026-11-10 定的"祖先、视图的 fact 一律 `[intro!]`"。
- **接受的代价**：上表里除第一行外的 fact 都不挂 `[intro!]`，`blast`、`fast`、`safe` 关不掉它们；`concept_fact`、`simp`、`auto` 照常。
  作者 2026-11-19 10:40 已知晓对 `blast` 等的影响；06:08 对 header 假设的这一项「接受 1」。
- 另一处后果：`auto` 遇到带 schematic 变量的目标 `monoid ?S` 时，不再有原子 fact 把 `?S` 定成 `\<S>`；只有 `C ?S` 还会这样。
  concept B 2026-11-19 10:41 向作者说过，归在对 `blast` 等的影响里，作者没有单独表态。

## 4. extraction rule 与 `[concept_extraction]`

**来由**。作者 15:43：
「我意识到 `definition "sub concept G G' <--> G.carrier \subseteq G'.carrier /\ G.more = G'.more /\ concept G /\ concept G'"` 是不可避免的，我们需要 `sub group G G'` 来描述关系
那么我们需要一个 `[concept_dest]` 以允许 `lemma [concept_dest]: "sub C G G' ==> concept C G"` 进而允许对 `sub group G G'` 进行 destruction」。
`sub group H G` 读作"H 是 G 的子群"。它不是 `C t` 形状的 concept fact，没有这种规则时 assumption destruction 不认识它。
concept B 16:43 把它读作两条规则：`sub C G G' ⟹ C G` 与 `sub C G G' ⟹ C G'`。
作者 16:50：「没错。其实应该是 `lemma [concept_dest]: "sub C G G' ==> C G"` 我之前是写错了」。

**名字**【已定】。作者 16:50：「这里我想把 `[concept_dest]` 重命名为 `[concept_extraction]` 以语义更好，你觉得呢？」，concept B 赞同；
这类规则在文档里叫 extraction rule（作者 16:54「extraction rule 这个叫法可以」）。

**规则的形状**【已定】。作者 16:50：「赞同。直接用 Net 做 match 就好」
「所有的 destruct 规则一定是 `target_prop ==> concept_fact_or_another_prop_for_recursive_destruction`」。
- 恰好一个前提，按前提用 Net 匹配。
  【2026-11-27 05:05 UTC 作者放宽了这一条：第一个前提拿来匹配，后面可以再有前提、原样留在拆出的结果上；
  两个以上前提不再报错。下表末一种拒绝随之改成"结论里的变量要出现在某一个前提里"。
  现行写法在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.4。】
- 结论是一条 concept fact，或另一个要接着拆的命题。
  结论的头可以是规则自己的变量（`sub C G G' ⟹ C G` 里的 `C`）：用的时候只认它被代成 concept 谓词的情形；代成别的，结果丢掉，即使有规则能接着拆。
- **声明时形状不对的报错**【已定，作者 2026-11-21 06:49：「赞同七种都报错」】。除"前提不是恰好一个"外有七种：
  【这张表已被取代：前提可以不止一个（作者 2026-11-27 05:05:45）；第一个前提是 concept fact 的引理是向前用的规则（2026-12-01），其中 `C ?S ⟹ P ?S ⟹ D ?S`
  这一类后向用（2026-12-05 06:09:01）；别的形状的产物照留（2026-11-28 08:16:12）。现行的检查与文案在入口计划 3.4 至 3.6。】

  | 形状 | 例 | 为什么拒绝 |
  |---|---|---|
  | 结论是合取 | `sub C G H ⟹ C G ∧ C H` | 一条规则对应一条 fact；应写成两条（2026-11-23 之前这里写的是"一个段名、一条 fact"） |
  | 前提本身是 concept fact | `group G ⟹ …` | concept fact 归实例拆 |
  | 前提以 `∧`、`∀`、`⋀` 为头 | `A ∧ B ⟹ …` | assumption destruction 先把它们拆开了，这条规则永远对不上 |
  | 前提的头是变量 | `?P x ⟹ group x` | 什么命题都对得上 |
  | 前提里有变量作用在"几个互不相同的约束变量"以外的东西上 | `R (?f ?x) ⟹ …` | 匹配没有唯一解。`R (λx. ?f x)` 这种有唯一解的允许 |
  | 结论的头是变量，却不在前提里 | `sub C G H ⟹ ?D G` | 它永远代不成 concept 谓词 |
  | 结论里有前提没有的变量 | `sub C G H ⟹ group ?K` | 拆出的 fact 带着没定的变量 |

  作者 2026-11-21 07:07 另说：「然后 the premise 具有高阶 pattern 也要被拒掉」；07:12 说明：「……我意味的是 pattern match 没有唯一解的那种」。
  【concept B 的读法，2026-11-21 07:12 向作者说过，作者没有再提】这就是上表第五种，不是新的一种。
  这些拒绝的理由都是"这条规则没有用或用起来有歧义"，与会不会停无关。
  报错文案九组（含"前提不是恰好一个"与下面"段名相同"）作者 2026-11-21 07:07 批，逐字在 B 区文件 10.1。
  【2026-11-23："段名相同"那一组的关系名与段名两格补了双引号，见 B 区文件 10.1 那一组的标注。】
  【2026-11-23 下午：段名去掉了（下面"段名"一块），"段名相同"那一组作废，现行的是八组。】
- **规则在声明时化成 β-η 范式存起来；进来的命题在匹配之前也化成 β-η 范式**【已定】。
  作者 2026-11-21 06:49：「赞同判断"C 是不是 concept 谓词"之前先做 η 收缩；实际上整个 rule 可以先做 beta eta normalization」。
  这样用户写 `sub (λx. group x) H G` 时 `C` 被代成 `group`。
  （"进来的命题也化"是 concept B 的读法，向作者说过，作者没有提出异议。）

**怎样拆**。
- 拆出的 concept fact 就是第一阶段走到的 concept fact：结构项若是实例造的就继续拆，最后照常激活。作者 2026-11-21 03:03：「是的，这里是递归的」。
- 实例拆出的条件若不是 concept fact 而有 extraction rule 对得上（如实例 `normaliser` 的子句 `sub: "sub group H \<S>"`），接着用 extraction rule 拆【已定】。
  作者 2026-11-21 05:55：「建议要递归拆」。这样它与直接 `assume "sub group H G"` 得到的相同。
- 按 BFS 走，先拆浅的【已定，作者 2026-11-21 06:21：「我建议一个 BFS 的 extraction 流程……」】。
  一层指 extraction rule 的一步或拆实例的一步；拆开 `∧`、`∀` 不算。
  作者 2026-11-21 06:11：「赞同 extraction rule 的一步和拆实例的一步各算一层；拆开 ∧、∀ 不算」。
  （这句话当时说的是后来去掉的深度上限；把同一个数法用于 BFS 的先后与第 6.2 节 notation 的深度，是 concept B 的读法。）
  BFS 分成一轮一轮地做（每轮先第一阶段、后激活），只有一遍；"放到一边"与第二遍 2026-11-29 随检查去掉了
  （`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 10 节 4A.2）。层怎样数不变。
- 【实现，concept B 2026-11-20 16:52 向作者说过】一次拆的过程里，拆过的命题不再拆。
  【2026-11-22，第 4A.1 节】比的是命题连同它属于三类里的哪一类；每条进来的 fact 各有自己的一张"拆过的命题"的表。它只是去重，停机不靠它。
- 拆的过程会停，靠的是上限 `concept_extraction_limit`；另有循环探测让探测到的循环只转一圈（`CONCEPT_DESTRUCTION_ENDING_PLAN.md`）。
  2026-11-22 定的沿链的检查（一条链上只许变大一次）2026-11-29 去掉了。
- 实例化后既不是 concept fact、也没有规则能接着拆的结论，直接丢掉，不报错。
- **拆定理与在项上拆共用同一个遍历**【已定，作者 2026-11-21 09:25：「意见一赞同你的建议」；评审 `wf_2cb5c098-160` 查出的】。
  （"意见一"是 concept B 向作者汇报评审时给这一条编的号；它的建议是本条，加上"总量上限"里在项上拆的计数单位与不打 warning。）
  extraction rule 有两个用处：assumption destruction 拆定理；解析 notation 时在项上做同样的拆法（syntactic destruction，本节"notation"一条）。
  BFS 的次序、一次拆的过程里拆过的不再拆、下面的两个总量上限，都是这个遍历自己的性质；两个用处用同一个遍历、同两个配置项、同样的默认值。
  【2026-11-22：两个总量上限与它们的配置项撤掉了（第 4A.3 节）。第 4A 节定的是拆定理的那一遍。
  在项上拆的那一遍怎样停、有没有上限、按什么数，归 notation 的会话定，本文件不定；concept B 2026-11-23 通知了 concept D。】
  - 起因：上限原来只写了按 name binding 数，在项上拆时没有 name binding；而声明时的检查把一些回环留给上限（下面"它保证什么"）。
    例：两个 theory 合并后才有的 `M1 x ⟹ M2 (f x)` 与 `M2 x ⟹ M1 x`。`lemma assumes "M1 a" …` 在解析语句时
    `M1 a`、`M2 (f a)`、`M1 (f a)` 一直拆下去，每一步都是新的项，"拆过的不再拆"拦不住，没有上限就停不下来。
    【2026-11-22 维护：声明时的检查作者 2026-11-22 02:58 撤掉了，见本节"声明时的检查"一块开头的注；"起因"里说到它的那半句留作经过。】
  - 【实现】遍历只写一份，"一步"是拆定理还是拆项作为参数传进去。这样没有哪个调用处绕得开上限。
    【2026-11-29 起后一句又成立：每个地方都有上限（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节）；2026-11-22 的检查去掉了。】
  - 【concept B 的说明，出自评审的裁判；作者没有看到过】两个用处走的是两遍，结果可以不同，这是正常的：
    拆定理的那一遍要化简结构项、跳过走过第一阶段的命题、做补强；在项上拆的那一遍只管读出 notation 的来源。

**【2026-11-30：从这里到本节末的"总量上限""assumption destruction 怎样停""循环探测"三块，连同整个第 4A 节，被 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 取代。**
**这几处冻结，不再维护；assumption destruction 怎样结束（上限与循环探测）只读那份文件**
**（作者 2026-11-30 13:35:23 UTC：「assumption destruction 的停机以及 激活口子的方案都可以写入计划文档了…如有需要冻结旧版本，新写一个新版本的计划文件」）。】**

**总量上限**（2026-11-29 的规矩；冻结）。
- 一个配置项 `concept_extraction_limit`，默认 300；每条 fact 各有一个计数。它数规则的产出（两遍里都数）与得到后续工作的激活结果；补强另添的那一条不计入。
- 它同时管命题变大的幅度：一条命题比它所出自的 fact 多出的符号数超过上限的数，就不再往下拆
  （与计数到上限一样：工作停下，那条 fact 封顶，上限调高后重新拆）。告诉过作者的代价：上限设得很小时，平常的变大也被截。
- theory 层的四处（定义 concept 时算激活列表、声明实例、在 theory 里登记规则、导入）也到这个上限为止，每条陈述各算
  【作者 2026-11-29 06:21:29 UTC 直接对 concept B1，对"theory 层四处也用上限"：「按你建议来」】。
  它收回他 2026-11-22 13:21 与 2026-11-23 10:01 UTC 的"theory 层不设上限"。判断宿主前提用固定的上限 50。
- 一个 concept 的激活列表在声明时被上限截断的（或收进了这样一份列表的），它的各条 fact 在推出这个 concept 的 fact 的地方各算一步；完整的列表不计数。
- 到上限时默认给 warning：经命令进到证明里的每条 fact 一条，theory 里一个声明的每条陈述一条；simp 与 proof method 里面不给，除非开着 `concept_extraction_trace`。
  它收回他 2026-11-22 13:21 与 15:19 的"不出 warning"和 2026-11-24 03:41 的"只在开着 trace 时"。
  告诉过他的代价：用到一条会造东西的规则（能再用在它自己的产物上的规则）的库，用户在每条这样的 fact 上都看到它，关不掉。warning 的文案没有拟，要他批。
- "一条链上只许变大一次"的检查整个去掉，连同 trace 的 T1、T2 两句。
- 上面"变大的幅度""被截断的列表""warning""去掉检查"四点是一起批的
  【作者 2026-11-29 10:03:28 UTC 直接对 concept B1，对它列的四条：「1-4 都同意」；设计在 `ai-artifacts/concept_ending_design_report_2026-11-29.md` 第 1.1 至 1.6 节】。
- 到上限之后，已经拿到的 fact 照常留着、照常激活。在项上拆的那一遍怎样停，归 notation 的会话定。
- concept B1 在下面的委托之下自己定的三点：从产物里去掉重复的前提；后续的工作每开始一次算一次；声明 extraction rule 时不给诊断。

**assumption destruction 怎样停，设计归 concept B1；作者只批代价**
【作者 2026-11-29 06:22:22 UTC 直接对 concept B1：「停机这边我全都交给你自主设计了，我想你已经明白我的期望了」；06:22:33 UTC：「现在我只批代价」】。
- 它定的范围：上限之外留不留剪枝的规则、上限在 theory 层怎样用、命题大小的界、数什么、默认值、撞上限时说什么、文档的建议；先经 Opus 小组讨论与实测。
- 他批的代价：用户少得到什么、时间与条目上花多少、收回他先前的哪些决定、用户看得见的文字。
- 它定的每一条转来时标明是它定的、连同他批过的代价，再写进本节。
- 还没有批的【concept B1 2026-11-30 报】：方案里给用户看的四段文字的逐字批准，它在按文案报批的格式一段一段报给他。
  代价：他 2026-11-30 10:55:53 UTC 通过方案时看的是当时的代价表；评审之后改正的各处是 concept B1 在他 12:31:47 UTC 那一句之下定的（下面）。
- 代码【concept B1 报】：上面已批的部分在它的工作副本 `ai-artifacts/concept_B_prototype/hook/ending_real/concept/` 里
  （检查去掉了；上限管条数与变大；被截断的列表计数；重复的前提去掉），没有提交；warning 还没有写。
**循环探测：方案作者通过了，方案评审与复评都做完、方案成立；内容还没有写进本文件**（归 concept B1，由 Opus 小组迭代设计【作者 2026-11-29 09:30:41 UTC：「loop detection 这里我记得我的要求是迭代设计」】）。
- 【作者 2026-11-30 直接对 concept B1，10:52:21 UTC：「…我认为循环检测不需要考虑步数限制。探测的是无限步数下的循环。你不需要把问题弄那么复杂」；
  10:55:53 UTC：「好的，我通过你的方案。请走方案评审」】
  他通过的方案写在 `ai-artifacts/concept_ending_cost_sheet_2026-11-30.md`（上限加循环探测；附录是给用户看的各句，他还没有逐字批）；
  评审在 `ai-artifacts/concept_ending_scheme_review_2026-11-30/`（`ruling.md`：方案成立，代价表有十二处不对；`reruling.md`：改正八处之后通过）【concept B1 报】。
  他之后对 concept B1 的两句：12:31:35 UTC，对"声明 extraction rule 时出不出 warning"：「交给你自决了」，
  对消息末行不截断：「赞同不截断，但为何会有 100 个字符之多的提示？」；12:31:47 UTC，对代价表的十处改法：「不需要跟我讨论的我交给你自决」。
  concept B1 据此定的四点已转来（声明 extraction rule 时什么都不拆、不给 warning；探测用改稿人的方案 v8；代价照改正后的表；要用户陈述的 fact 在消息里不截断）。
  4A 等作者说可以写之后照改正后的代价表重写；四段文字他逐字批之前不当成批过的文案写进来。
  下面各条是他通过方案之前的方向与过程中的现状。
- 方向：停机的检查尽力而为、不牺牲功能，更多地把维持停机的责任交给用户，另给工具指出哪些规则在哪些项上不停
  【作者 2026-11-29 06:25:09 UTC 直接对 concept B1：「我现在的倾向是停机检查尽力而为但不能牺牲功能，更多地把维持停机的责任交给用户好了／
  然后我们可以提供一些工具当循环发生时候告诉用户哪些规则在哪些 terms 上产生了不停机」】。
- 他的提议：在 assumption destruction 应用 extraction rule 的阶段，一条规则要再次用在同一条分支上时，
  把它上次使用以来的那一串规则复合成一条 `A ⟹ … ⟹ B`，看 `B` 是否匹配 `A`；匹配就是循环
  【08:42:56 UTC：「…取 rule_i RS ... RS rule_N（每个 rule 的 schematic variables 都 varify / 增加 the index）
  然后看得到的新 rule `A ==> ... ==> B` 中 B 是否 match A，若 match 则一定是循环，对吗？」；
  08:46:36 UTC：「进一步可以把 A 实例化到 the term at step i，记为 A[\sigma]，然后看 B[\sigma] 是否能匹配 A[\sigma]」】。
  他要的是经济、完备、可靠的探测；是否每一种不停都表现为一串重复的规则，他不确定（08:52:08 UTC）。
- 探测到循环的分支剪掉，可以剪得过头
  【10:04:31 UTC：「然后循环探测一旦发现了循环那个分支就剪掉了…可以用力猛一点，此时过度剪枝也是可以接受的」】。
- 现状【concept B1 报，2026-11-29 11:21 UTC】：第一轮的三个方案各有站得住的缺陷（一个不可靠；一个漏掉每条规则出现两次的周期；一个在实例那一步丢 fact；都丢要第二轮才出的 fact），
  它在迭代（brief `ai-artifacts/concept_loop_detection_iteration_brief_2026-11-29.md`；第一轮的 brief 与文件是 `ai-artifacts/concept_loop_detection_brief_2026-11-29.md`、
  `ai-artifacts/concept_loop_detection_2026-11-29/`）。brief 里有一个永不停、也永不重复一段规则的两条规则的例子，跑过。
  原型量到：一条会造东西的规则 2 个条目而不是 151 个；四种构造 65 个条目、不到上限；会停的规则上不触发
  （`ai-artifacts/concept_B_prototype/hook/ending/measurement.md` 第 10 节）。

（这一块 2026-11-21、2026-11-22 的旧规矩，即两个分开的上限、按 name binding 计数、到上限时的两句 warning，都已被取代；原文在记录文件
`ai-artifacts/CONCEPT_DEFINING_CONTEXT_LOG.md` 第 4 节"总量上限"一块。记录文件不提交，同样的全文是 MLML 提交 `af3b9eaf` 里的本文件。）

**拆出的 fact**【已定】。作者 16:50：「拆出的 fact 不起名，至于挂不挂 [intro!] 我认为这是 assumption destruction 机制决定的，对吗？」。
concept B 答是：照各调用处的规矩（经 `note_thmss` 钩子进来的挂，simp 的本地假设与 proof method 的子目标前提不挂）。
"不起名"2026-11-21 细化成下面的段名规则：规则带段名的起名，不带的照旧不起；结论是另一个关系的规则，拆出的那条关系 fact 本身不起名。
【2026-11-23：段名去掉了，回到最初这一句：extraction rule 拆出的 fact 一律不起名。】

**段名**【**2026-11-23 去掉了。** 下面先写现行的规矩；从"下面是此前的规矩"起，到"规则与'名字取决于先后'作者 2026-11-21 09:33 定"为止，留作经过，不再是现行设计。】
- 现在：attribute 只写 `[concept_extraction]`，不带参数。extraction rule 拆出的 fact 不起名，它接着拆出的东西也不起名；不是 concept fact 的条件不留在上下文里（第 2.1 节"不起名"）。
- 作者 2026-11-23 15:17 UTC：「extraction rule 这边也接受，而且 extraction rule 从此不需要 the identifier 了，也算是一个简化？」；
  15:19 UTC 对"核过没有别的用处之后，把'去掉段名'连同起名的新规矩一并写进计划"：「可以」。
- concept B 核过的：本文件与 B 区文件里段名只用来起名；concept D 同日答它的区（notation 的来源、打印、在项上拆的那一遍）不用段名，也不用拆出的 fact 的名字。
- 不受影响的：同一条命题拆出的几条 fact 之间的先后，按规则声明的先后（本节"同一条命题拆出的几条 fact 之间的先后"一块），不靠段名。
- 随之作废的：下面的全部规矩与例子；"同一个关系的两条规则段名相同"的报错（B 区文件 10.1 第 8 组）；
  作者 2026-11-21 07:16 的「赞同 extraction rule 不带名字时，它拆出的 fact 接着拆出的非 concept 条件，收进 concept_implications」（`concept_implications` 没有了）。
- 例子里的 `[concept_extraction A]`、`[concept_extraction S]` 现在都写 `[concept_extraction]`。

下面是此前的规矩。【已定，作者 2026-11-21 03:03 提，03:17 定细则】。规则声明时可以带一个段名：`[concept_extraction A]`。
作者 03:03：「一种思路是给 `[concept_extraction name]` 加一个名字，例如 `[concept_extraction A]`, `[concept_extraction B]`，
于是在 `assume s: "sub group A B"` 拆出*大于一个 facts* 时，分别给 A, B 的后续拆解出的 facts 起名 s.A... s.B... 你觉得如何？」；concept B 赞同。
- 来源有名字 `s`、规则带段名 `A` 时，拆出的那条 fact 本身叫 `s.A`，它接着拆出的挂在后面（`s.A.ambient`、`s.A.closed`）。
  只拆出一条 fact 时也挂在 `s.A` 下面，不直接挂在 `s` 下面。作者 03:17：「是。那既然如此我觉得只拆出一条 fact 时，如果给了名字 A，就还是要在 s.A 下面去挂的，而非直接挂在 s 下面，否则会撞名对吗？」
  这一条说的是拆出的那条是 concept fact 的情形；拆出的是另一个关系时，见下面"结论是另一个关系的规则"一条。
- 规则不带段名时照旧不起名。作者 03:17：「是」。
  这时它拆出的 fact 接着拆，和来源没有名字时一样：不起名，非 concept 的条件收进 `concept_implications`。
  作者 2026-11-21 07:16：「赞同 extraction rule 不带名字时，它拆出的 fact 接着拆出的非 concept 条件，收进 concept_implications」。
- **结论是另一个关系的规则：拆出的那条关系 fact 本身不起名，它下面拆出的 fact 名字里照旧带这一段**
  【已定，作者 2026-11-21 16:59、17:10；前一条消息他 16:58 发过一次、16:59 原样重发，照文件头的规矩取后一次的时刻】。
  - 起因是作者 2026-11-21 16:56 的确认：「concept extraction rule 只是为了提取 concept facts，其他提取出来的 ordinary facts 不会被绑定，而是直接丢弃，对吗？」。
    concept B 答有两处例外，作者逐处定了：
    对"中间的那条关系 fact，在规则带段名时有名字"：2026-11-21 16:59「建议取消此名字」；
    对"拆实例得到的非 concept 条件是留着的"：同一条消息「这点没问题」。
  - 对"它下面的两条叫什么……名字照旧带着这一段"：2026-11-21 17:10「赞同」。
  - 例：`lemma [concept_extraction S]: "normal_sub N G ⟹ sub group N G"`，另有本节下面例子里带段名 `A`、`B` 的两条 `sub` 的规则。
    `assume s: "normal_sub N G"`：没有 `s.S`；`s.S.A : group N`、`s.S.B : group G` 照旧有。
    此前这里的结果是另有一条 `s.S : sub group N G`。
  - 【concept B 的说明，2026-11-21 16:59 向作者说过，他没有单独表态】那条关系 fact 照常接着往下拆，照常计入 ordinary fact 的上限；
    用户要用它，规则若有名字可以写 `规则名[OF s]`。
    【2026-11-22：ordinary fact 的上限撤了。它怎样计数照第 4A.3 节：在它通过检查、要对它用规则时数 1，在哪一遍都是（2026-11-23 起；此前第一遍里不数）。】
- 同一个关系的两条规则段名相同时，声明第二条时报错。作者 03:17：「是」。文案在 B 区文件 10.1。
- 段名是规则声明时定的，与用户变量的名字无关，与引理自己的名字也无关；它相当于实例声明里 `if` 子句的名字。
- 例：`lemma [concept_extraction A]: "sub C G G' ⟹ C G"`、`lemma [concept_extraction B]: "sub C G G' ⟹ C G'"`；
  `assume s: "sub group H K"` 得 `s.A : group H`、`s.B : group K`。
  `H` 是实例造的时（`assume s: "sub group (K.sub H0) K"`），`s.A : group (K.sub H0)` 接着拆出 `s.A.closed`；它的宿主也是 `group K`，与 `s.B` 是同一条命题。
  走过第一阶段的命题不再走、不再起名（第 2.1 节"去重"）；BFS 下浅的 `s.B` 先到，所以得名的是 `s.B`，`s.A.ambient` 这个名字不出现。
  同理，前面若已有 `g: "group K"`，`s.B` 这个名字也不出现，要用就写 `g`。
  【concept B 的说明：这两处是那条去重规则的推论，后一处 09:28 向作者讲过；规则与"名字取决于先后"作者 2026-11-21 09:33 定，第 2.1 节】

**声明时的检查：只在找到真回环时报错**【已定，作者 2026-11-21 08:23；这一块里没有写日期的时刻都是 2026-11-21 的】。
【**2026-11-22 02:58 撤掉。** 作者：「是的上面四样撤掉」。四样是当时谈的四种限制：规则只能在某个声明时机之前声明；结论里不许出现实例常量；
结论里不许把变量作用在参数上（连同按类型的限制）；以及这一块说的声明时找回环，连同 B 区文件 10.1 的报错文案。前三样没有写进过计划，写进过的只有这一块。
所以这一块的全部文字（到"早先的研究笔记"一条为止）留作经过，不再是现行设计：声明 extraction rule 时不做这项检查。
其中"交给总量上限""漏掉的由总量上限拦住"几句随两个总量上限撤掉而没有对象；"第一版只做上面这些"、三句报错文案、`Pattern.unify` 的提醒都只属于这项撤掉的检查。
拆的过程怎样保证会停，正在重新设计（作者 2026-11-22 08:28、10:02、10:34、13:21 至 13:23 给了方向），定稿并经作者准许后写入本节。
2026-11-22 17:14 作者准许之后写在第 4A 节：停机靠运行时沿链的检查；声明时不再为停机查什么（形状照旧查；段名 2026-11-23 去掉了，不再查）。
后半句是团队的设计、concept B 采用，不是作者定的；他撤的只是上面那四样（第 4A.1 节"声明 extraction rule 时不为停机做任何检查"一条）。
这一块里"两个参数对调的规则报错"一条也撤掉了（作者 2026-11-22 17:14：「接受"对称规则"的报错去掉」）：对调回来的那一步在运行时是拆过的命题，自然停下。】
作者 08:23：「采纳"只在找到真回环时报错"」。它取代他同日 05:53 批的"环上找不到变小的选法就报错"（第 7 节）。
- **为什么不追求既不漏报又不错拒**：这样的检查不存在。extraction rule 能模拟带两个计数器的机器，"一组规则会不会转圈"不可判定。
  这是一个 Opus agent team 的结论，其中的归约 concept B 自己重推过；报告 `ai-artifacts/concept_extraction_loop_detection_discussion_2026-11-21.md` 第 1 节（不提交）。
  于是只能二选一：宁可漏掉回环（由总量上限拦住），不错拒正当的规则。
- **做法**是作者最初的想法。作者 06:08：「我最初的想法是用 unification 去 biresolution 各个 rules 构造各种链条，寻找其中的回环」。声明一条规则时：
  1. 结论是 concept fact 的（含头是变量的）：接受。
  2. 按合一画图：结论是关系的规则各是一个节点（结论是 concept fact 的规则在第 1 步已经接受，不进图）；
     规则甲的结论与规则乙的前提（变量改名分开之后）能合一，就从甲到乙连一条边。新规则不在任何环上：接受。
  3. 新规则在环上：把环上的规则沿边用合一接成复合规则 `P' ⟹ Q'`，它恰好描述连走这几步的链；在界内找回环。
     回环是指某条复合规则的结论 `Q'` 是它自己的前提 `P'` 的实例。
     例：`M1 x ⟹ M2 (f x)` 接上 `M2 x ⟹ M1 x` 得 `M1 x ⟹ M1 (f x)`，结论是前提的实例。
     【team 的报告第 2 节的第二种判法，作者没有看到过】`Q'` 与 `P'` 不改名就能合一（合一子 σ）时，`P'σ` 回到它自己，也是回环。
     例：`R x x ⟹ R x a`，σ 把 `x` 定成 `a`，`R a a` 拆成 `R a a`。
  4. 找到之后，用运行时那套匹配把这条链重放一遍，确认了才报错：
     第一种判法从 `P'` 出发，确认它回到 `P'` 的实例；第二种判法从 `P'σ` 出发，确认它回到自己。
  5. 没有找到：接受，不打 warning。作者 08:23 对"都没有结论时打不打 warning"：「赞同不打」。
- **界**【已定，作者 08:23 对 concept B 提的数字：「按你建议来」；数字实现时可调】：接起来的链至多 10 步，复合规则至多 500 条。
  【实现，team 的报告第 2 节第 8 条；作者没有看到过】规则把变量用两次时，复合规则里的项可能随步数成倍变大，所以项的大小也要设一个上限。
- 【team 的报告第 2 节第 7 条，Python 原型跑过；2026-11-21 08:24 向作者说过】界内的搜索要从环上每条规则出发，不能只从新声明的那条出发：
  同一个回环从不同的规则起头，要接的步数可能不同。
- 【实现，作者没有看到过】只报用到了新规则的回环。搜索从环上每条规则出发，可能碰到一条不经过新规则的回环；
  那是 theory 合并带进来的（合并时不查），不算在新规则头上，不报错。
- **它保证什么**：报出的回环一定是真的，所以从不错拒会停的规则集。
  它找不全，漏掉的由总量上限拦住。会漏的有两种：界内没搜到的回环（链比 10 步长，或 500 条复合规则用完了还没搜到）；
  不回到自己实例的不停机，如 `R (s x) y ⟹ R x (s y)` 与 `R 0 y ⟹ R (s y) 0`，从 `R 0 0` 出发永远跑而每一圈都更大。
- **管多大范围**【已定，作者 08:23 对 concept B 提的三处：「接受」】：只管 extraction rule 之间；实例不进检查，`concept_instance` 不因它报错；theory 合并时不查。
  所以下面两种回环不在检查之内，交给总量上限：
  - 经过实例的。例：先有实例 `quotient`，子句是 `normal_sub N \<S>`；再声明 `normal_sub N G ⟹ group (G.quotient N)`。
  - 两个 theory 各自没有回环、合并后才有的。例：一边有 `M1 x ⟹ M2 (f x)`，另一边有 `M2 x ⟹ M1 x`。
- **两个参数对调的规则报错**【已定，作者 06:05：「对称的规则 要报错」】：`iso C G H ⟹ iso C H G` 的结论 `iso C H G` 就是它前提 `iso C G H` 的实例。
- 例（接受还是报错与 team 的报告第 4 节的表一致；理由是照第一版的做法写的）：
  - `chain C (G # Gs) ⟹ chain C Gs`：在环上，界内找不到回环，接受。
  - `sub ring S T ⟹ sub group (add S) (add T)`：结论与它自己的前提合一不了，不在环上，接受。
  - `R (f x) y ⟹ R (f x) x`：结论是前提的实例，报错。它把 `R (f a) a` 拆成 `R (f a) a` 自己。
  - `P1 (f (f x)) ⟹ P2 x` 与 `P2 x ⟹ P1 (f x)`：每绕一圈少一个 `f`，会停；找不到回环，接受。05:53 的检查会错拒它。
- **第一版只做上面这些**【已定，作者 08:23 对"第一版做多少"：「按你建议来」】。team 的报告第 3 节另有两步，都不会带来错拒，以后需要时再加：
  - 环上的规则都只挪动或丢弃参数时的精确判定。它能找出比界更长的回环。
  - 用"环上的参数变小"先证明会停，证得出就直接接受。用的是 05:53 批的那个检查，降为只用来接受，对规则与两步的复合规则各做一次。
- 报错文案三句作者 08:35 批，逐字在 B 区文件 10.1。
- 【实现上的提醒，探针实测】合一用 `Pattern.unify`，比之前抹掉 sort，并把不是 pattern 的部分换成新变量（只会多连边）。
  后一步是需要的：规则的结论可以不是 pattern（如 `Rf ?F ?x ⟹ Rf ?F (?F ?x)`），`Pattern.unify` 碰到它会抛异常。
  不用 `Unify.unifiers`（碰到深度上限悄悄返回空），不用匹配（`R ?x a` 与 `R a ?y` 两个方向都匹配不上却能合一）。
  近似得来的回环不会造成错拒，因为报错之前要重放确认。
- 早先的研究笔记 `ai-artifacts/concept_extraction_termination_analysis_2026-11-21.md`，
  探针 `ai-artifacts/concept_unary_B_probes/extraction_termination/Extraction_Termination_Probe.thy`（都不提交）。

**规则只在 theory 里声明；在证明里声明报错**【已定，作者 2026-11-24 08:35 UTC：「证明里声明 [concept_extraction] 报错」】。
- 规则存在 theory 的数据里。在 theory 里声明，包括在 concept 的块与 `context … begin … end` 里，照常生效。
- 在证明里声明（`note r [concept_extraction]`）或写在语句的假设上，报错；文案是作者给的，逐字在 B 区文件 10.1。
- 此前这种声明什么都不做、也不报错。没有取的做法：让它只在那个证明里生效。
  那要在上下文里另开一份存放处、另定它与 theory 里的规则的先后，而且一条封顶的 fact 调大上限后是从存下的数据重拆的（第 4A.5 节），两次之间规则变了会怎样没有人核过。
- 第 5 组形状（变量作用在别的项上）的报错里，那个参数照用户写的样子印，2026-11-24 改，细则在 B 区文件 10.1 那一组。

**规则本身不需要有名字**【已定】。作者 16:50：「规则本身不需要有名字」。
后果（concept B 16:52 向作者说过）：规则没有名字时，拆出的 fact 写不出 `规则名[OF s]`，Sledgehammer 给它的名字用后备写法 `[[concept_fact "group H"]]`。
【2026-11-25：现在 Sledgehammer 里每条 concept fact 都写成 `[[concept_fact "P"]]`，与规则有没有名字无关（B 区文件 7.1 `name_of` 一条）。】

**notation**【已定】。作者 16:50：「是的要照这些规则的陈述在项上做同样的拆法。实际上就是 pattern match 然后实例化」。
即语句一侧（只看项、不用定理）照 extraction rule 的陈述做同样的拆法。拆出的 concept fact 作 notation 的来源，深度照第 6.2 节。
在项上拆与拆定理共用同一个遍历，受同两个总量上限管（本节"怎样拆"末条、"总量上限"）。
【2026-11-22：两个总量上限撤了；在项上拆的那一遍怎样停、有没有上限，归 notation 的会话定（本节"怎样拆"末条的注）。】

**同一条命题拆出的几条 fact 之间的先后**【已定】：按规则声明的先后。
作者 16:50 先说「建议按实例化后的 term order 来，这样比较稳定」；concept B 指出 term order 取决于变量的名字
（`sub group H G` 与 `sub group A B` 里不写结构的 `carrier` 会指向不同的一方），建议改按规则声明的先后；作者 16:53：「赞同。但请确保在 theories 合并时也是稳定的」。
- 【实现】每条规则带一个键（声明它的 theory 的祖先个数，那个 theory 的全名，在那个 theory 里的序号）；theory 合并只做并集，用的时候按键排序。
  【键里的祖先个数：作者 2026-12-03 08:39:12 UTC 对 concept B2 讲的"规则的先后"一件：「按你建议来」。此前的键只有全名与序号（2026-11-22 16:54 向他说过），
  一个 theory 与它 import 的 theory 之间那时按全名比，不按声明的先后。代码已提交（`contrib/concept` `c4596d2`，2026-12-04）。
  键里的序号是那个 theory 里第几次声明，删掉过的也算在内（有了 `del` 之后，"还在的规则的个数"会让新声明的规则与别的规则撞键）。】
  同一个 theory 里就是声明的先后。一个 theory 的祖先比它 import 的每个 theory 都多，所以它的规则排在它们的规则之后：沿着 import 也是声明的先后。
  互不 import 的两个 theory 的规则之间按祖先个数比，个数相同按全名比，与 import 的顺序无关。
  不用 `serial ()`：并行加载的 theory 之间它的先后每次运行可能不同。
  同一条规则声明了不止一次（同一个 theory 里两次，或两个 theory 各一次后合并）时，只用一次，算键最小的那一次
  【concept B 定，代码评审 `wf_b9f2d388-5ae` 的 C3；2026-11-24 13:49 UTC 列给了作者，他没有表态】：
  同一个 theory 里是最先声明的那一次；一个 theory 与它 import 的 theory 之间是被 import 的那个 theory 里的那一次；
  互不 import 的两个 theory 之间是祖先个数少的那个里的那一次，个数相同时是全名排在前面的那个里的那一次。
  例：theory `Zeta` 先后声明 `q`、`r`，theory `Alpha` import `Zeta` 又声明一次 `r`；在 `Alpha` 里的次序是 `q`、`r`。
  "同一条规则"也包括换了变量名再写一遍的（按规范化后的命题比）。
  【2026-11-26：作者定了"成批作用规则"；一批是一条关系 fact 上全部适用的规则
  （concept B 的读法，他 05:43:13 UTC 确认：「你读对了」；第 4A.3 节"计数到了上限之后"的 2026-11-26 一块），那本来就是第 4A 节的做法：
  同一条关系 fact 上规则的先后不影响这一步拆出什么，只决定产出排在队里的次序；碰到上限时拆到多深仍随这个次序。
  所以"算哪一次"管的只是队里的先后。】
  做法：存放处按"声明"认同一项（键如上），theory 合并是并集；取用时按键排序，命题相同的只留最前面的一条。
  此前的代码按命题认同一项，合并时留哪一份的键随 import 的先后变，同一个 theory 里重复声明后序号还会重。

**与 2026-11-11 取消的 `[concept_deriving]` 的关系**【已定】。concept B 的说法：当时退役的 deriving rule 指"从已有 fact 推出 concept fact 的规则"，
退役的理由是引擎里没有用它的地方；`[concept_extraction]` 是新的 attribute，用它的是 assumption destruction，不算推翻那次取消。作者 16:50：「6. 没错」。
那次留下的一句"parent 规则不参与解析（关系谓词不是 concept fact，不贡献候选）"（D 区文件"不再有的"一条）随之要改：`sub group H G` 拆出的 fact 现在作 notation 的来源。

**`sub C G G'` 本身**：定义照上面作者的原话。它里面 `G.more = G'.more` 那一支怎样用，由 concept A1 定，
写在类型层计划 `CONCEPT_OWN_TYPE_PLAN.md` 3.14（第 8 节第 4 项）。extraction rule 的形状不因它而变。

## 4A. assumption destruction 怎样保证会停，上限数什么（2026-11-22 定）

**【2026-11-30：本节冻结，被 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 取代，不再维护。**
**本节里哪些规矩仍然有效、改了什么，逐小节列在那份文件的第 10 节：4A.4、4A.5、4A.6 的做法留着，4A.1、4A.2、4A.3、4A.8 各有几条留着；其余只作旧设计的记录。】**

【状态】本节写的是 2026-11-22 至 2026-11-27 定下的设计。其中下面四处已被作者 2026-11-29 的决定取代：
- "一条链上只许变大一次"的检查整个去掉了：4A.1 全节、4A.2 的第二遍、各处"用较严的检查""不通过检查""放到一边"、4A.4 里"没通过检查的节点"、
  4A.5 里随被拦下的工作带着的检查记录、4A.7 里靠这个检查的论证、4A.8"检查让用户丢的"都不再成立；
- theory 层的四处（定义 concept 时算激活列表、声明实例、在 theory 里登记规则、导入）也到 `concept_extraction_limit` 为止，本节各处"不设上限"不再成立
  （4A.3 的表与表后各条、4A.4、4A.5、4A.7、4A.8、4A.10 里都有）；
- 到上限时默认给 warning，本节各处"不出 warning"不再成立（4A.3）；
- 上限同时管命题变大的幅度；被上限截断的激活列表在被用到的地方计数；产物里重复的前提去掉；后续的工作每开始一次算一次（4A.3 的数法随之变）。
本节冻结之后，第 2.1、2.2、2.3、2.4 节与第 4 节其余各处讲"拆的过程怎样停、上限、声明时的检查"的地方，以 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 为准，不以本节为准。
写入的许可：作者 2026-11-22 17:14「可以把停机方案写进计划」「写入计划后通读，proofread，然后启评审」。
来历：五轮 Opus agent team 的迭代设计。前四轮每轮有设计者、攻击者、裁判；第五轮是三个攻击者与一个裁判，只攻击第四轮的方案。
英文底稿是 `ai-artifacts/concept_destruction_line1_refinement_round5_2026-11-22.md` 第 3 节（下面叫**底稿**），证明在它的 4.4。
它说"与第三、四轮相同"的部分在同目录 `…round3…md`、`…round4…md` 的第 3 节；比较的定义出自 `ai-artifacts/concept_destruction_stopping_design_round3_2026-11-22.md` 3.2。
这些报告都不提交，所以实现要用到的定义都抄在本节里，不靠报告。
本节在底稿之上并进了作者同日的几项决定（4A.9 列着）。
本节没有在 Isabelle 里跑过；数字出自团队的 Python 模型。没有被任何运行覆盖、只在纸面上核过的部分列在 4A.8。
本节里没有写日期的时刻都是 2026-11-22 的。

**2026-11-23 评审之后改过**。许可是作者 2026-11-23 05:31 UTC 的一句，他打的字是：`两遍都计数、默认 300」连同评审里归我定的那八条改法，可以写进计划`。
这句照抄 concept B 05:29 UTC 的问句（去掉了末尾的"吗？"），所以其中"归我定的"指归 concept B 定的，八条就是 concept B 04:48 UTC 向他讲的八条。
评审是对本节 2026-11-23 03:17 的写法做的（三名评审、八名辩护、一名裁判，都是 Opus；报告 `ai-artifacts/concept_destruction_plan_review_2026-11-23.md`，不提交，下面叫**评审报告**）。
它判停机成立，另五项标准不成立。改了的是：
- **计数回到两遍都计数，默认上限 300**（作者 2026-11-23 05:27 UTC：「赞同 两遍都计数」「我建议的默认值是 300」）。
  它取代他 16:15 的「赞同第一遍不计数，第二遍和激活结果的后续工作计数，100 封顶」。
  起因在 4A.3"为什么两遍都计数"。
  底稿本来就是照两遍都计数写的。
- **被上限拦下的工作不丢，记下来，以后从那里接着做**（4A.5）。它取代"调大上限后从头重拆"与"做到一半被上限打断"。
  【2026-11-24：其中"封顶的 fact 自己调大上限后再用"又改了，见下面"2026-11-24 又改过两次"；别的 fact 碰到表项时仍是接着做。】
- 内部调用直接用较严的检查（4A.1）；在 theory 里登记时导出什么（第 2.2 节）；
  （这里原来还列着"一个表项还欠不欠工作在一次拆结束时一起判"，复审之后那一条连同它管的 (a) 删掉了，4A.5。）证明里登记的不带前提的 fact 在哪里拆（4A.3 表后"在证明里登记"一条）。
- 这些改法出自评审报告第 3、5、7 节，【concept B 定】照作者的授权采用（4A.9）。
  **"两遍都计数"配"被上限拦下的工作记下来接着做"没有人模拟过**：评审的模拟是在"第一遍不计数"之下做的。改完送复审，复审时用评审留下的模拟器跑（作者 05:31 UTC：「好」）。
  【这是 05:44 时的状态。复审已在两遍都计数之下跑过，见下一段。】

**2026-11-23 复审之后又改过**（复审 `wf_3d08a189-59b`：三名评审、五名辩护、一名裁判，在两遍都计数之下跑了模拟；
报告 `ai-artifacts/concept_destruction_plan_rereview_2026-11-23.md`，不提交，下面叫**复审报告**。许可：作者 2026-11-23 11:12 UTC「可以写进计划」，两句各答一件）。
它判停机仍成立，查出 05:44 那一版的 4A.5 有三处缺陷，另指出上限管不住拆实例项。改了的是：
- 4A.5 原来的 (a) 删掉；接着做的每一项各起一张"拆过的命题"的表；每一次被拦各是一项。
- 一次拆结束时几件事的先后写明（4A.4）；拆出来的关系 fact 不查集合写明（4A.4）。
- 把一个实例项拆开得到的东西也算进上限（4A.3；作者 09:59 UTC 交给 concept B 定：「这个我交给你自主设计了」）。
- 不设上限的各处保持，并写明那里做不完的三种形状（4A.3"已知的代价"；作者 10:01 UTC：「赞同保持，并在计划里写明」）。
  【2026-11-29 收回：theory 层的四处也用 `concept_extraction_limit`，见第 4 节"总量上限"一块。】
- 几句说得太满的话改了：上限给出的界（4A.3、4A.7）；"结果不随前提的先后变"（4A.1）；"不是永久丢了"（4A.8，改成写明"先后的渠道"）。
- 复审的模型里，照它的改法修好之后没有卡住的、没有计数未满而封顶的。**"拆实例项也数"与 4A.4、4A.5 现在的文字没有人模拟过，要送下一轮复审。**
  【2026-11-23 下午：第三轮复审 `wf_04e45150-42d` 跑过、核过这两样（第三轮复审报告第 2 节、第 4 节 A、B）；它之后新写、还没有人核的列在 4A.10。】

**2026-11-24 又改过两次。**
- 封顶的 fact 调大上限后再用：从它存下的上下文数据起，照新的上限重拆一遍，再并进现在的上下文（4A.5）。
  作者 03:21 UTC：「赞同你的建议」。它取代 2026-11-23 的"接着做记在它名下的各项"；那种做法再用之后，少数情况下会永久少几条 concept fact。
- 第四轮复审（`wf_77bd3dca-fa7`，Opus，带模拟；报告 `ai-artifacts/concept_destruction_plan_rereview4_2026-11-24.md`，不提交，下面叫**第四轮复审报告**）
  核了上一条、"三样照同一条规矩"、"一张表里只在头一次出现时数"、判断宿主前提处的上限 50。
  它判停机成立、再用对单条 fact 精确；七条意见都归 concept B 定，作者 08:37 UTC 说了动手。改了的是：
  - 查集合时多看一眼表项名下；合并不补记集合（4A.4"记着的命题再来时"，4A.5"再并进现在的上下文"）。
  - 每一项被上限拦下的工作多带一样"记下它的那条 fact"；合并的细则照它重写（4A.5）。
  - 被上限拦下的工作不再记在进来的 fact 名下；"封顶"定义成这次拆结束时第一种原因对它成立（4A.4）。
  - 判断宿主前提处，被上限拦下的工作照平常的规矩记在它自己的临时上下文里（4A.3"判断宿主前提的上限"）。
  - 计数的读法写成一句（4A.3"只在头一次出现时数"）；界的措辞（4A.3、4A.7、4A.5"代价"）；2026-11-23 的做法的经过搬到第 7 节。
  - **改成的文字合在一起没有人跑过，要送复审**（4A.10）。

**2026-11-26 又改过两处。**
- 第五轮复审（`wf_919ddbe7-884`，Opus，带模拟，2026-11-25；报告 `ai-artifacts/concept_destruction_plan_rereview5_2026-11-25.md`，不提交，下面叫**第五轮复审报告**）
  把上面第四轮复审之后改成的文字合在一起跑了。它判机制在每一次运行里都对，文字作为写代码的规格还差五处修补，都归 concept B，作者没有要定的。
  2026-11-26 照它改了的是：
  - "实现时要做的测试"的第 2、4 条重写（4A.8）；"几条 fact 之间不再往前修"还剩的情形添到三种（4A.5）。
  - 一项被上限拦下的工作的身份多一样"记下它的那条 fact"；不记在任何表项名下的项不留（4A.5"三样照同一条规矩"）。
    这是五处里唯一改了行为的一处，它连同别的改法一起跑过。
  - 存下的数据是"这次拆之前的"，不说"头一次拆之前的"（4A.5"存什么"）。
  - 一条记着的 concept fact 的"它的表项"怎样算出来（4A.4"记着的命题再来时"开头）。
  - 4A.4、4A.5 里被上限拦下的工作只留一份描述；各次改写的状态与经过搬到第 7 节。
- 规则成批地用：上限只在两批之间看（4A.3"计数到了上限之后"）；一批是一条关系 fact 上全部适用的 extraction rule
  （concept B 的读法，作者 2026-11-26 05:43:13 UTC 确认：「你读对了」）。
  作者 2026-11-26 04:43:04 UTC：「建议走我提出的成批作用规则，可接受改计数逻辑；可接受超出上限一些」。
  这本来就是本节的"一步"，也是各轮复审的模拟器的做法，所以设计与数都没有改，只是把几处含糊的说法写明了；
  concept B 向他讲的"现在会停在两条规则之间"与超出的量都不对，05:22、05:47 UTC 向他更正了（4A.3 那一块）。

**哪些是作者定的，哪些不是**。本节里引着作者原话的各条是他定的。其余的出自团队的设计，由 concept B 照他的授权采用
（13:21「你可以自决」「这里你可以自主设计的」、13:23「交给你自主设计好了」、14:16「这边你可以自主设计」）；4A.9 列着它们，并写明哪些向他讲过、哪些没有。
各小节里凡不是他定的，都另标着【concept B 定】或【concept B 的设计】。

本节的用词（都收在第 0 节；括号里是报告里的英文）：
- **一次拆**（traversal）：从一条进来的 fact 出发做的一趟 assumption destruction，它的各轮第一阶段与激活都算在内。它比第 2.1 节的"第一阶段：拆"大。
- **进来的 fact**（报告里的 root、stated fact）：一次拆开始时的那条 fact，第 2.1 节的说法。在运行时它是 4A.3 说的"一条 fact"。
- **节点**（node）：一次拆走到一条命题的一处。同一条命题沿两条链走到，是两个节点。
- **链**（path；作者 03:05 说的「路」）：从进来的 fact 走到一个节点所经过的各步。
- **关系 fact**（relation fact）：化成 β-η 范式、去掉 `Trueprop` 之后，不是 concept fact、头不是 `∧`、`∀`、`⋀`、而头是常量的命题，如 `sub group H G`。
- **进表那一步**（the intro-table step）：一条 concept fact 要进 intro table 时做的事：先补强，再查表里有没有一模一样的。补强属于这个节点，不另算一步。
- **不通过检查**、**不再往下走**、**放到一边**、**放到一边的 fact 的单子**（the list of set-aside facts）：4A.1、4A.2。
  **较严的检查**指第三轮的检查（来源有两个不同的参数组就不通过）；**放宽的检查**指本节的检查（三个才不通过，两个放到一边）。
- **轮**、**第一遍**、**第二遍**：4A.2。**后续工作**：4A.3。**封顶**、**拆完了的**：4A.4。
- **被上限拦下的关系 fact**、**欠着后续工作的激活结果**、**碰到表项**、**接着做**：4A.5。说一条激活结果"欠着"，就是说它是欠着后续工作的激活结果。
  这两样连同"实例项没有拆的 concept fact"合起来叫**被上限拦下的工作**。2026-11-23 起不再有"从头重拆"与"做到一半被上限打断"。
  2026-11-24 起另有：封顶的 fact **存下的数据**与调大上限后再用它时的**重拆**（4A.5"封顶的 fact 调大上限后再用"；
  它在存下的数据的私有副本上拆，与上一句的"从头重拆"不是一回事），把重拆的结果并进现在的上下文的**合并**；
  每一项被上限拦下的工作带着的**记下它的那条 fact**（4A.5"三样照同一条规矩"）。
- **内部调用**（作者 2026-11-21 06:21 的说法）：simp 的本地假设、proof method 的子目标前提、trigger 的目标前提这三个调用处。它们做出的东西调用结束就丢。
  【concept B 的读法】后备 attribute 的命题的前提与 proof method 的子目标前提走同一条路（分册第 2 节的表），也算在内。

### 4A.1 检查：一条链上只许变大一次

**规矩**（底稿 3.1 第 2 至 5 条、3.4、3.5）：
- 每个节点带着一份沿它的链积累的**记录**（作者 03:05、03:08：「记录肯定是每条路各带一份」）。记录分两部分：
  关系 fact 的部分管整条链；concept fact 的部分只管最后一次用规则之后的那一段。
- **同一种**：两条关系 fact 的关系相同；两条 concept fact 的 concept 相同、结构项的头也相同
  （作者 04:29：「确认按"concept 常量加结构项的头"这一对」；03:23：「对，头是常量或固定变量」）。
- **变大**：一条命题比它链上更早的一条同一种的命题变大，是指删掉它的一些部分能得到那一条而它严格更大，
  或者除类型与 schematic 变量、约束变量的名字之外它就是那一条。
- 一条关系 fact **包含**链上更早的一条关系 fact：同一个关系时，指它比那一条变大；
  不同关系时，指删掉它参数的一些部分能得到那一条的参数、并且确实删掉了东西。
  比的时候不看是 concept 名字的参数；视图算作它的结构（`R.add` 算 `R`）；结构只同结构比。
- 要查的是三种步子：用用户的 extraction rule；把实例项拆开；补充激活。拆开 `∧`、`∀`、`⋀` 与激活本身不查。
  不用规则的步子也查，是作者 17:14 接受的（「接受检查也管不用规则的步子」；他 04:30、04:31 原想只限制用户的规则）。
- 一个节点**不通过检查**，有三种情形：
  - 一条关系 fact 变大，而它的链上已经有一条关系 fact 变大过；
  - 一条 concept fact 变大，而它那一段里已经有一条 concept fact 变大过；
  - 一条关系 fact 包含链上更早的、参数互不相同的三条 fact。

  不通过检查的节点**不再往下走**：不对它用规则，不拆它的实例项，不做它的补充激活。
  沿每条路记录、不通过的丢弃，是作者的方向（02:58、03:05、03:23）。
  拿什么比（整条命题能不能删成更早的那一条）、许变大一次、第三种情形、下一条的"两条放到一边"，都是团队的设计。
  【concept B 定】照 13:23 的授权采用，取"三条不通过、两条放到一边"这一档（4A.9）。
- **放到一边的**：一条关系 fact 通过了检查，但包含链上更早的、参数互不相同的两条 fact。它不算不通过，只是排到后面（4A.2）。
  - **内部调用里没有"放到一边"：这样的节点在那里算不通过检查**【concept B 定，2026-11-23，评审报告 C3】。也就是内部调用直接用较严的检查。
  - 理由：内部调用只有第一遍（4A.3 的表），放到一边的节点在那里本来就再也不拆。若它不算不通过，它上面的节点会被记成拆完了的；
    同一次调用的后一条前提恰好是那条 concept fact 时就被整条跳过，而在它自己的链上那条关系 fact 只有一条来源、本来是要拆的。
    评审的例子：前提依次是 `r a` 与 `C (f a)` 时少一条 fact，次序反过来不少。算作不通过之后，4A.4 的第二种原因管住了它，这个例子里结果不再随前提的先后变。
    这句只管这个例子。一般地，内部调用里结果仍会随前提的先后变，出自"哪条前提先碰到某个表项"（4A.8"先后的渠道"；复审报告 C9：2,890 对前提里，不设上限时 80 对随先后而变，上限取 3、6 时是 146、214 对）。
- 不通过检查的节点怎样处置：
  - 第一阶段的 concept fact：照样补强、进 intro table、激活。（2026-11-23 之前这里还有"起名"；现在哪里都不起名，第 2.1 节"不起名"。）
  - 激活结果：照样进 intro table；不拆，不做补充激活。
  - 规则产出的关系 fact：丢弃，不计数（作者 03:23：「对，被剪掉的直接丢弃」；17:14：「接受被检查剪掉的关系 fact 不计数」）。
  - 实例的条件：不是 concept fact 的，不留（2026-11-23 之前是"照样起名、留着"；现在拆出的不是 concept fact 的条件哪里都不留，第 2.1 节"不起名"）。
  - 它没有被拆过，所以同一条命题以后沿另一条通得过的链走到时，在那里照常拆。
- 【2026-11-23：下面这一条与本节各处说的"这次拆里拆过"，都要读成"同一张'拆过的命题'的表里拆过"。
  一次拆有它的一张表；被上限拦下的工作接着做时，每一项另起自己的一张（4A.5）。】
- 一次拆里拆过的不再拆（第 4 节"怎样拆"里的那一条【实现】）：一个节点的命题同这次拆里已经拆过的一个节点的命题相同，而且两者属于同一类时，跳过，不计数。
  三类是：第一阶段的 fact；化简改变了头的激活结果；化简没有改变头的激活结果。
  - 每条进来的 fact 各有自己的一张"拆过的命题"的表。同一个 name binding 的几条定理按写的次序一条一条地拆，不共用这张表。
    理由：计数是各算各的；共用的话，被上限停下的那条里拆到一半的节点会挡住下一条自己的工作。
  - 所以一条命题沿几条链都走得到时只拆一次，取先到的、它在上面通过了检查的那条链。先后是：浅的链在前，其次按规则的声明次序。
    不同的 fact 之间按进来的先后，靠的是走过第一阶段的命题的集合与 intro table（4A.4、4A.5）。
- **声明 extraction rule 时不为停机做任何检查**【团队的设计（第一轮报告 3.11），concept B 采用；不是作者定的】。
  - 作者定了的只有两件：声明时找回环撤掉（02:58「是的上面四样撤掉」，四样里的一样）；"对称规则"的报错去掉（17:14：「接受"对称规则"的报错去掉」）。
  - **"结论比前提小"的检查不加，bypass 标记不做**【已定，作者 2026-11-23 04:31 UTC：「好」，引的是 concept B 的"所以我仍建议不加，标记也不做"】。
    - 这项检查是 concept B 02:50 向他提过的"声明时只留一项检查：H 若出现在结论里，必须在头上，且结论比前提小"；他 02:58 撤的四样里没有它。
      bypass 标记出自他 2026-11-21 15:56：「此外 the attribute 提供一个 flag 以允许用户 bypass 此检查，强行声明」，"此检查"就是这一项。
    - concept B 向他讲的理由（2026-11-23 04:2x UTC）：在现在的设计下，停机靠的是运行时沿链的检查，这一项不再是依据；
      而它会拒掉有用而且安全的规则，例如 `sub group ?H ?G ⟹ sub group (?G.normaliser ?H) ?G`，结论比前提大。要声明这类规则就得靠 bypass 标记，标记于是成了常态。
    - 经过：concept B 16:30 与 17:15 两次向他说"那项声明时的检查你 02:58 撤了"，不对；2026-11-23 04:0x UTC 向他更正，他随后问「这个“结论比前提小”具体如何做？」，听了上面的理由后定。
    - 评审报告 C1 顺带指出的（没有跑，只是论证）：这项检查会拒掉 4A.3 那个例子里四条规则中的三条；但自然的构造规则也得靠 bypass 才能声明，有了 bypass 用户照样写得出那四条。
  - 形状照旧在声明时查（第 4 节"规则的形状"），那与会不会停无关。（段名 2026-11-23 去掉了，不再查。）

**精确的定义**【实现照这个做。出自底稿 3.3、3.4 与它引的各轮报告，concept B 抄录；作者没有看到过这些细节】：
- **头**：把应用剥掉之后剩下的东西。常量给出它的名字，不看类型实例；这次拆开始的上下文里固定的变量给出这个变量；别的都算没有头。
- **键**（"同一种"就是键相同）：
  - 关系 fact `R u1 … um` 的键是关系 `R`，按名字比。
  - concept fact `C t` 的键是一对（`C`；`t` 的头）。`C` 取这条 fact 进来时的 concept，也就是补强之前的；`t` 取化简之后、去掉外面的截断的
    （selector Simpset 的那次调用到达步数上限时取写的样子，第 2.1 节）。
- **label tree**：命题化成 β-η 范式、去掉 `Trueprop`、抹掉类型之后看成的一棵树。
  - 应用 `h a1 … ak`（`h` 自己不是应用）是 label 为 `h` 的节点，孩子依次是 `a1 … ak`；抽象 `λx. b` 是 label 为 `λ` 的节点，孩子是 `b`。
  - label 有四种：常量名；开始的上下文里固定的变量；其余的变量共用的一个 label；`λ`。大小是树的节点数。
- **嵌入**（报告里写 `p ⊴ q`）：`p` 嵌入 `q` 的某个孩子；或者两者的 label 相同，并且 `p` 的孩子依次嵌入 `q` 的孩子的一个子序列。
- **`p ≈ q`**：抹掉类型，并把开始的上下文里没有固定的变量按第一次出现的先后改名之后，两者一模一样。
- **变大**的精确说法：`q` 比 `p` 变大，是指两者的键相同、`p` 嵌入 `q`，并且 `p` 比 `q` 小或者 `p ≈ q`。
- **结构**：类型是 concept 类型的项（只看最外层的类型构造子）；集合、数、列表、元素都不是结构。
  一个参数的**类别**：是结构的归"结构"一类，别的按它的类型分。
- **参数组**：`R u1 … um` 里不是 concept 名字的那些 `ui`，各自去掉外面的视图常量，各带着它的类别。
- 一条关系 fact `q` 的**来源**（上面"`q` 包含 `p`"的精确说法是"`p` 是 `q` 的来源"）：`q` 的记录里的一条 `p`，并且
  - `p` 与 `q` 同一个关系，`q` 比 `p` 变大（比整棵 label tree，concept 名字的参数也在内）；或者
  - `p` 是另一个关系的，`p` 的参数组嵌入 `q` 的参数组而且严格更小，其中 `p` 的每个参数依次配上 `q` 的一个同类别的参数。

  "参数互不相同的几条"按来源的参数组数：两个参数组彼此不是 `≈` 才算不同。
- 例（第三轮报告 3.3）：
  - `normal_sub (G.normal_closure H) G` 有来源 `sub group H G`：`(H, G)` 嵌在 `(G.normal_closure H, G)` 里，两个参数都是结构。
  - `sub group N G` 没有来源 `normal_sub N G`：两个参数组相等，不是严格更小。
  - `sub group (G.sub H) G` 没有来源 `subgroup H G`：`H` 是集合，后一条里没有哪个不是结构的参数包含它。
    所以 `sub group (G.normaliser (G.sub H)) G` 只有一条来源 `sub group (G.sub H) G`，通得过。
- **记录**的两部分各是一张从键到条目（带深度）的表，另加一个标记"这一部分里已经有一条变大过"。表是 persistent 的，兄弟节点互相看不到对方加的东西。
  - 通过了检查并接着往下走的节点把自己加进它那一部分；它变大了的，把标记立起来。
  - 用一次规则时，concept fact 的那一部分连同它的标记从空的开始。
  - 没有通过的节点、放到一边的节点（直到第二遍接着拆它）什么都不加。
- **判定**（"标记"在这里都指记录的那个标记）：
  - 一条关系 fact `q` 不通过检查：(a) 它变大，而关系 fact 那一部分的标记已经立着；或 (b) 它的来源有至少三个彼此不是 `≈` 的参数组。
  - 一条关系 fact 放到一边：它通过了，但来源有两个彼此不是 `≈` 的参数组。只在第一遍里判。
    内部调用里不放到一边：这样的节点算不通过检查（上面"放到一边的"一条）。
  - 一条 concept fact 不通过检查：它变大，而 concept fact 那一部分的标记已经立着。
  - 不通过时，是哪几条更早的条目拦住了它，要记下来给 trace 用（底稿 3.4 的 blockers；trace 的文案 2026-11-24 已批，代码还没有写，4A.10）。
- 判的先后：先查它是不是这次拆里拆过的；然后，这个节点没有要查的步子可走时，不查，也不记进记录；否则查 (a)、(b)，第一遍里再判要不要放到一边。
- 检查是单调的：在一份记录下不通过的节点，在更大的记录下也不通过。停机的证明、"被上限拦下的工作用它自己带着的记录接着做"都靠这一点。
- 【实现，可选，不改变结果】一条规则的结论与前提同一个关系，并且结论嵌着前提（声明时在规则自己的项上判：每个 schematic 变量对到它自己，没有变量作用在参数上）。
  这样的规则不必用在一条已经变大了的 fact 上，也不必用在关系 fact 那一部分的标记已经立着的 fact 上：结果一定因 (a) 不通过。
  省下的结果仍算一个没有通过的节点（4A.4 的第二种原因与 trace 要用）。

### 4A.2 次序：一轮一轮，先第一遍，后第二遍

底稿 3.7。一次拆分成一**轮**一轮地做，每一轮先做第一阶段、再做激活。
【这一小节谁定的】按 BFS 走是作者定的（10:34）。分两遍，他 16:15 的话里接受了（「赞同第一遍不计数，第二遍……计数」；其中的计数 2026-11-23 改了，分两遍没有变）。
**放到一边的 fact 等到第一遍的各轮都做完才拆，是第五轮的修法，【concept B 定】**：
他 15:17、15:22 听到的是第四轮的次序，放到一边的 fact 排在"这一轮的最后"；第五轮查出那样在上限下会丢较严的检查拿得到的 fact（如 `zp` 的例子里的 `group G0`），改成了现在这样。
concept B 2026-11-23 04:02 UTC 向他补报了这处改动；他 04:11 UTC：「1,2 是算法相关的对吗？若是，我全部交给你跟 the agent team 去自主决策」（第 2 件就是这个次序）。
- **第 0 轮的第一阶段**：从进来的 fact 出发按 BFS 拆（作者 10:34：「建议把线一改造成 BFS 然后引入我所说的机制」），拆到头。
  - 一层是一步用规则或一步拆实例项，拆开 `∧`、`∀`、`⋀` 不算一层。同一个节点的孩子里，规则按声明的键排先后（第 4 节"同一条命题拆出的几条 fact 之间的先后"）。
    【2026-11-26 写明：一步用规则是对一个节点用它全部适用的规则，中间不看上限（4A.3"计数到了上限之后"的 2026-11-26 一块）；
    这个先后只决定孩子排在队里的次序。】
  - 走到的每条 concept fact 当场做进表那一步：先补强，再查表里有没有一模一样的。
  - 放到一边的关系 fact 按碰到的先后记进这次拆的"放到一边的 fact 的单子"。它这时不计数，不进任何记录，也不算拆过；第二遍接着拆它时才数（4A.3）。
- **第 d 轮的激活**：先是这一轮第一阶段走到的、该激活的 concept fact，按它们做进表那一步的先后各自激活；再做属于这一轮的补充激活。
  每张列表按存着的次序整张做完。放进表的激活结果属于第 d+1 轮。
- **第 d+1 轮的第一阶段**：上一轮的激活结果里，化简改变了结构项的头、使它成了实例项的，各带着自己的记录接着拆
  （作者 17:14 对"激活结果化简后若成了实例项，下一轮接着拆它"：「相信你」；此前是第 8 节第 14 项里没有定的一问）。
  补强给它换了 concept 或另添了一条的激活结果，它的补充激活在第 d+1 轮的激活里做（作者 17:14 对"补充激活放在下一轮做"：「好」）。
  这两样后续工作受上限管（4A.3）。2026-11-23 起规则的产出在第一遍里也计数，所以第一遍的每一轮里都可能有被上限拦下的东西。
- **第一遍**指上面各轮一直做到没有事可做为止的全部。
- **第二遍**：第一遍做完之后，按单子的次序回头拆放到一边的关系 fact。
  - 每一条先再查一次是不是拆过的：别的链可能已经拆了同一条命题。
  - 然后按 BFS 接着拆它，连同由它拆出的一切，同样一轮一轮地做：它拆出的 concept fact 照常激活，激活结果在后面的轮里得到后续的工作。
  - 第二遍里不再把东西放到一边；4A.1 的 (a)、(b) 与上限照常管。
- 第二遍没有事可做时，这次拆结束。每次化简读的都是那一刻的 intro table。
- 被上限拦下的工作接着做时（4A.5），从碰到表项的那个节点做进表那一步的地方接上：
  欠的补充激活在当前这一轮的激活里做；欠的拆、被上限拦下的关系 fact 要重做的那一步，在下一轮的第一阶段里做。
  被上限拦下的关系 fact 放在"下一轮的第一阶段"接着做，也是 concept B 定的；评审的模拟器是把它当第二遍的东西放回去。
  **接着做出来的东西算哪一遍**【concept B 定，2026-11-23；评审报告第 7 节第 9 项只指出原文没有写，没有选】：照接着做的这次拆当时所在的那一遍处理。
  碰到表项时这次拆在第一遍里，产出里该放到一边的就放到这次拆的单子上，等它的第二遍；在第二遍里，就照第二遍，不再放到一边。
- **第一遍做的就是较严的检查会做的**（底稿 3.7："The first pass is the round 3 run"）。
  较严的检查判不通过的节点，在这里不是不通过就是被放到一边；放到一边的节点在第一遍里什么都不留下。
  所以没有被上限拦下时，较严的检查拿得到的 fact，这里在第一遍里都拿到。
  底稿的原话带着限定："在每一个上限下，较严的检查在那个上限下拿得到的，这里都拿得到"，两边用的是同一种数法。
  2026-11-23 起两遍都计数，与底稿的数法相同，这句限定照原话成立。
  复审跑过（复审报告 C9）：它对单独的一条进来的 fact 成立（6,000 条里 0 条不成立），跨几条陈述时不成立（3,000 个序列里 21 与 28 个），【concept B 的读法，复审报告没有这样说】原因仍是"哪条 fact 先碰到某个表项"。
- 例（规则是示意的）：`assume "subgroup H G"`，库里有集合层面的构造 `nzs`、`ncls`。
  - `sub group (G.normaliser (G.sub H)) G` 只有一条来源，在第一遍里拆。
  - `normal (ncls G (nzs G H)) G` 包含 `subgroup H G` 与 `subgroup (nzs G H) G` 两条参数不同的 fact，放到一边，第二遍才拆。
- 每一轮的第一阶段做完才做这一轮的激活。底稿的例子：`assume "Z (id_hom K)"` 仍得到 `comm_group K`，因为 `group K` 在这一轮的激活之前就在表里了。
- 代价：
  - 只经放到一边的 fact 才走得到的 concept fact，要等第一遍的各轮都做完才激活；早先各轮的激活列表化简时表里还没有它。
    受影响的只有带条件的 selector 等式，计划里的例子没有靠它的。
  - 在上限之下，只有放宽的检查才留下的那些推导排在所有别的之后，最先被上限拦下。

### 4A.3 上限：数什么，不数什么

底稿 3.10、3.12。计数就是底稿的数法：规则的产出在两遍里都数（2026-11-23 改回，见下面"为什么两遍都计数"）。
- **一个选项**：Config 选项 `concept_extraction_limit`，默认 300（作者 2026-11-23 05:27 UTC：「我建议的默认值是 300」；名字是 17:14：「赞同选项的名字 concept_extraction_limit」）。
  此前的默认值 100 是他 10:02 提的；16:15 起它与"第一遍不计数"配在一起。
  此前的两个总量上限（`concept_extraction_concept_fact_limit` 默认 10、`concept_extraction_ordinary_fact_limit` 默认 50）撤掉。
  作者 14:16：「都撤掉，只留 100 个的宽度限制」。
- **为什么两遍都计数**【已定，作者 2026-11-23 05:27 UTC：「赞同 两遍都计数」。它取代他 16:15 的「赞同第一遍不计数，第二遍和激活结果的后续工作计数，100 封顶」】。
  - 起因（评审报告 C1）：第一遍不计数时，没有东西管住一条 fact 在运行时的工作量。四条形状都合格的 extraction rule 合起来模拟一台 counter machine：
    `qD v w (Suc x) y ⟹ qD v w x (Suc (Suc y))`、`qD v w 0 y ⟹ qB v w y 0`、`qB v (Suc w) x y ⟹ qD v w x y`、`qB (Suc v) 0 x y ⟹ qD v x x 0`。
    这条链上没有一条命题是更早一条的变大，来源至多一条；4A.1 的检查不拦，也不放到一边，整条链都在第一遍里。
  - 评审的模型在小的输入上跑出 22、140、780 步，与闭式相符；闭式给出从 `qD 2 1 1 0` 出发约 10^41 步（这个数没有真跑）。
    concept B 15:30 向作者讲的是"可能拆出几千上万条才停"，量级讲错了；他 16:15 是照那个量级定的。
  - 4A.1 的检查保证一次拆会停（4A.7），但不给出实际的界。上限管住的是计数的工作：
    【下面到"这些都是论证的"为止，2026-11-24 照第四轮复审报告第 4 节 E 重写，它的 C7。
    此前写的界是"计数的工作至多 n + r 件，节点数与 (n + r + s)·(1 + A) 成正比"，漏了下面列的几样。】
    两遍都计数时，一条 fact 的一次拆至多做 n + max(r, p) 件计数的工作。
    n 是上限；r 是对一条关系 fact 用一次规则（它全部适用的规则一起用，下面"计数到了上限之后"）最多得到几条结论，拆开合取之后算；
    p 是拆一个实例项最多得到几个部分。
    理由：对关系 fact 用规则、激活结果的后续工作、接着做一项，都在计数小于 n 时才开始，拆实例项之前也先看计数；
    超出 n 的只有正在做的那一步的产出（下面"计数到了上限之后"）。模型里没有见过超出 2 的。
    不计数的工作，复审核了（复审报告 H）：原先不数的"拆实例项"会单独大得做不完，所以 2026-11-23 改成也数（下面"数的"）。
    改了之后，一次拆走到的节点数至多与 (n + r + p + s)·(r + p + A·(1 + p)) 成正比。
    s 是进来的 fact 的合取支数；A 是一条 concept fact 最多得到的激活结果数，补强第四种情形的两张列表与补充激活的列表都算进去。
    不计数的节点有三种：
    - 每件计数的工作旁至多 r + p 个不计数的兄弟节点：没有通过检查的、丢掉的、被集合跳过的、放到一边的、等着用规则的关系 fact；
    - 激活结果：只有头一次把自己的表项放进表的第一阶段的 concept fact 才激活，它们不是计数过的就是合取支，每条至多 A 条；
    - 与一条先出现过的激活结果一模一样的第一阶段节点：它不计数（下面"只在头一次出现时数"），而"拆过的不再拆"按类分开，所以它的实例项还会拆一次；
      每张表里每条激活结果至多有一个这样的节点，各至多 p 个部分。

    每个节点另有一次 selector Simpset 调用（受它的步数上限管）与一次与链长成正比的检查；一次拆结束时的几个闭包是节点数的多项式。
    这个界靠"一张表里只在头一次出现时数"：接着做的每一项数 1、各起一张表，所以一次拆至多 n + 1 张表，每张表里不计数的工作由那张表里计数的工作管着；
    照"每次拆一次"（一次拆里只数一次、不论在哪张表）数时，接着做的各项可多出约 n·(n + r + p) 个不计数的节点。
    这些都是论证的（第三轮复审报告第 4 节 E，第四轮复审报告第 4 节 E）。
  - 默认值 300 时的情形。300 是作者 05:27 UTC 提的，那时他看到的只有"最多的要 311 条"；下面的数是 concept B 05:29 UTC 才向他报告的，不是他选 300 的理由。
    数出自评审团队的 Python 模型，concept B 2026-11-23 用它的脚本量的，不是 Isabelle：
    九个例子拆完各要 59、135、157、222、215、174、156、252、311 件计数的工作。300 时前八个拆完。
    拆实例项也数之后是 63、143、166、236、230、184、167、269、332，300 时仍是前八个拆完。
    要 311 的那个（`assume "X zp ∧ sub group K G"`，34 条规则，其中 14 个可以互相套的构造）在 300 处停时得到 176 条 concept fact 里的 **153 条**
    【2026-11-23 更正，第三轮复审（`ai-artifacts/concept_destruction_plan_rereview3_2026-11-23.md`，下面叫**第三轮复审报告**）C3，裁判照现在的数法重跑的：拆实例项也数，而且计数满了就不拆】。
    少的 23 条里，结构项套两层的 4 条、三层的 12 条、四层的 7 条，如 `group (nz G (nz G K))`、`group (nz G (core G K))`。别的上限下：250 得 128 条，310 得 158 条，330 得 174 条，340 得 176 条。
    此前这里写的是 171 条、"少的 5 条的结构项都套了四层"：那是拆实例项不数时量的；校对试算的"约 167 条"是数而不拒绝时的。两个数都不是现在的规矩下的。
    concept B 2026-11-23 13:42 UTC 向作者报第三轮复审时把 153 这个数告诉了他（他 05:27 选 300 时看到的只有"最多的要 311 条"）。
    【concept B 的看法】它是压力例子，不是自然的用法；评审报告把这九个都叫量过的自然的例子。
    不带 `X zp` 的三个例子要 59、135、157：前两个只用结构层的库（4 个构造，第二个另加一条规则 `cent`），第三个用加倍的库（结构层与集合层各 4 个构造，28 条规则）。
    concept B 05:29 UTC 向作者说的"只用结构层那套库的三个例子要 59、135、157 条"不对，第三个不是；汇报时更正。
- **每条 fact 各有一个计数**（作者 13:21 对"额度按一条 name binding 算"：「建议分别算？」）。
  - 【concept B 的读法，出自团队】这里"一条 fact"指在运行时的一个调用处交进来的一条定理：`note_thmss` 的钩子收到的一个 name binding 里的每条定理；
    simp 的每条本地假设；proof method、trigger 的每条前提；在证明里登记的一条 fact。它的合取支算在它名下。
  - 计数是这条 fact 在一个上下文里的这次拆已经用掉的数。
- **数的**，每样数 1，记在做这件工作的那次拆的那条 fact 上（底稿 3.10）：
  - 用户的 extraction rule 产出并留下来的每条命题，在哪一遍都数。
    产出的是关系 fact 的，在它通过检查、要对它用规则时数。
    产出的是 concept fact 的，先查走过第一阶段的命题的集合：被集合跳过的不数，否则在规则产出它时数。
  - **一条 concept fact 在用同一张"拆过的命题"的表的那些工作里，只在头一次出现时数**【concept B 定，2026-11-23，第三轮复审报告 C4；作者 2026-11-21 06:28：「赞同重复的不数」】。
    不论它属于三类里的哪一类、结构项是不是实例项；规则再产出它、它还排在队里没有轮到的，都不再数。它管上一条，也管下一条"把实例项拆开得到的东西"。
    它也管下面"得到后续工作的激活结果"【concept B 的读法；第四轮复审接受了】。
    【concept B 定，2026-11-24，第四轮复审报告 C4：这一条此前有两种读法，取下面这一种】
    这里的"出现"指在用这张表的那些工作里出现（排在队里没有轮到的也算），
    不论这次是规则产出的、实例项拆出的、激活结果，还是进来的 fact 自己与它的合取支。
    只有头一次出现可以数；头一次出现本身不数的（进来的 fact 自己与它的合取支、没有后续工作的激活结果），以后在这张表里也不再数。
    （没有取的读法是"同一条命题在一张表里至多数一次"：头一次出现本身不数时，它让以后的一次出现数。
    两种读法下，同一条陈述会在不同的地方封顶；上面"默认值 300 时的情形"里九个例子的数相同，单条 fact 再用一次在两种读法下都精确。第四轮复审报告 C4。）
    - 起因：上一条写的是"在规则产出它时数"，而"拆过没有"是轮到它时才知道的；照字面，同一条 concept fact 被产出两次、头一次还没轮到时会数两次。
      第三轮复审的例子：一条语句 `sub group H K ∧ sub group H2 K ∧ rel x` 与三条规则，上限 4 时 `group K` 数了两次，`rel x` 因此被拒绝，少一条 `group (k x)`。
    - 上面"默认值 300 时的情形"里的数不变：那九个例子都是从空的上下文起的单独一次拆，"每张表一次"（本条的规矩）与"每次拆一次"（一次拆里只数一次、不论在哪张表；第三轮复审的模型用的数法）是一回事（第三轮复审的裁判重跑过后一种，得 63 至 332 与 153）。
    - 接着做的每一项各有自己的表（4A.5），在它的表里头一次出现的照样数；所以接着做时会比"每次拆一次"多数几条。
      取"每张表一次"而不取"每次拆一次"的理由（辩护方的论证，没有跑）：后一种之下，接着做的各项可以不计数地把这次拆已经数过的 concept fact 再拆一遍，不计数的节点可以多出约 n·(n + r + p) 个
      （2026-11-24 照第四轮复审报告第 4 节 E 补上 p；此前写的是 n·(n + r)）。
    - 第三轮复审与修复小组（`wf_6cbdb29c-ddb`，4A.5"封顶的 fact 调大上限后再用"）的模型都是"每次拆一次"。
      【2026-11-24：第四轮复审在"每张表一次"之下重跑了 4A.5 的试验（它的第 4 节 B）：
      三名评审各自的模型里，单条封顶的 fact 调大上限再用（调到不设上限与调到两倍上限），都与在存下的数据上照新上限全新地拆一遍相同：
      基本的、扩展的、嵌套的三类随机世界里各是 20,943、11,098、17,605 条封顶的 fact，全部相同
      （照当时的数法；照现在的读法是 20,728、10,985、17,513 条，同样全部相同，第五轮复审）。】
  - **把一个实例项拆开得到的东西，照规则的产出一样数**【concept B 定，2026-11-23；作者 09:59 UTC 对"拆实例项计不计数"：「这个我交给你自主设计了」，11:12 UTC 准许写入】：
    拆实例项就是用这个实例的 destruction lemma（`ambient` 那条与各条条件的），它们在这里与用户的 extraction rule 同样算规则。
    拆出的是 concept fact 的，被集合跳过的不数，否则在拆出它时数；拆出的是关系 fact 的，在它通过检查、要对它用规则时数。
    - 此前本节把"把实例项拆开得到的一切"列在不数的里面，是照作者 13:21"静态闭包不计数"的话读的。
      复审（`ai-artifacts/concept_destruction_plan_rereview_2026-11-23.md`，下面叫**复审报告**，C5）查出，不数的话上限拦不住一种形状：
      d 个实例一个套一个，每个带两条讲前一个实例的条件，拆最外面那个得到 2^(d+1)−1 条 concept fact，计数是 0；这种形状声明实例时就要先付同样的代价。
      另一种形状声明时便宜：实例的字段是别的实例项，运行时靠 selector 化简把字段交回来，模型里 d = 16 时 131,072 条。
      Isabelle 收不收这两种形状的声明没有核。【concept B 的论证，没有跑】数了之后它们在上限处停，因为每层都拆出新的 concept fact。
      【2026-11-23 下午：第三轮复审的裁判重跑了这两种形状（它的第 2 节的表）：试过的各个深度都是数到 300、走到 301 个节点、151 项实例项没有拆的，停在上限处。】
    - 对自然的例子影响小（concept B 在评审的模型上临时加的计数量的，没有人核过）：上面"默认值 300 时的情形"里的九个例子各多 4 至 21，300 时仍是八个拆完。
    - 向用户怎样讲这个上限【2026-11-24 03:40 UTC 定了：作者「批准向用户讲 concept_extraction_limit 的文档」；批的那一段逐字在 B 区文件 10.1"2026-11-24 批的四样"。
      下面是定之前的经过。作者 2026-11-23 10:28 UTC 问的是一句话，原话：
      「我们可以简单地说这个上限是 assumption destruction 进行推理的步数吗？包括产出的 concept fact + 规则的作用次数？而实例的拆解也是一种规则作用？」
      他 11:08 UTC 说明这只是在讨论怎样向用户解释，数值与代码逻辑不改。下面是 concept B 11:09 UTC 答他的，是 concept B 的话，他没有再表态】：
      - 大意可以这样讲：上限是 assumption destruction 推理的步数，实例的拆解也是规则作用。
      - 讲的时候要注意它与数法只是大致对得上：这里数的是规则产出一条留下来的 concept fact（数 1），与规则产出的关系 fact 被拿来接着用规则的那一次（数 1）；
        不是"每用一次规则数 1"（照那种数法，九个例子要 238 至 1306，concept B 量过）。得到后续工作的激活结果、接着做的每一项也各数 1。
      - 不算的要向用户提一样：定义 concept 时已经算好的激活列表。
      - 写进文档的句子是用户可见的文字，拟好要给作者看。
  - 放到一边的关系 fact 也照上一条：它在第一遍里被放到一边时不数，第二遍接着拆它、它通过检查、要对它用规则时数 1
    （评审报告 C4 指出 03:17 的写法在这一点上有两句相抵的话；两遍都计数之后只剩这一种读法）。
  - 每条得到后续工作的激活结果，在哪一遍都数。
    **后续工作**指它在放它进表的那张列表之外还要做的事：化简改变了头、成了实例项时把它拆开；补强给它换了 concept 或另添了一条时做补充激活
    （补到新的那个 concept 的列表减去原来那个的列表）。
    它在头一件后续工作开始时数：要拆的在下一轮的第一阶段，否则在下一轮的激活。
    数过之后它的后续工作全做：补充激活是整张列表，从不做到一半；拆它产出的东西照这里的规矩另数。
  - 被上限拦下的工作被接着做时（4A.5）数 1，记在接着做它的那次拆的那条 fact 上：
    一条欠着后续工作的激活结果照上一条数；一条被上限拦下的关系 fact 在重做被拦的那一步时数；一条实例项没有拆的 concept fact 在开始拆它时数。
    这是"接着做"本身的那 1；接着做出来的东西再照上面各条另数。
- **不数的**：
  - 进来的 fact 自己与它的合取支；
  - 激活列表里的每一条：自己的列表、补充激活的列表、接着做的列表都是；
  - 补强另添的那一条（第 2.5 节）；
  - 这次拆里拆过的；同一张"拆过的命题"的表里已经出现过的 concept fact（头一次出现数没数过都算；上面"只在头一次出现时数"）；被集合跳过的；没有通过检查的关系 fact；
  - 没有规则对得上、又不是 concept fact 的结论（它们直接丢掉，第 4 节"怎样拆"）。

  这是作者 13:21 的话的落实：「concept 已经记录了的静态闭包里的数据可以不用计数（但其后续新激活出的 activation 还是要的）」「只给之前没想到的，非预期的计数」。
- **计数到了上限之后**：
  - 不再对关系 fact 用规则，在哪一遍都是。被拒绝的那条关系 fact 不丢：它成为一条被上限拦下的关系 fact，记下来以后接着做（4A.5）；它上面的节点因此算没有拆完（4A.4）。
    已经做了的一步，它的各个产出都留；所以计数可以超出上限，至多超出正在做的那一步的产出数：
    一步规则的结论数，或一个实例项的部分数（上面"为什么两遍都计数"的 max(r, p)）。
  - **【2026-11-26，已定：一条关系 fact 上适用的规则成批地用，一批是原子的。这就是本节一直写的"一步"，设计没有因此改】**
    - 作者 2026-11-26 04:30:44 UTC：「不能成批次地作用规则，把一组可作用规则的作用视作原子的吗？」；
      04:43:04 UTC：「建议走我提出的成批作用规则，可接受改计数逻辑；可接受超出上限一些」。
      写入的许可是他 04:46:52 UTC：「可以把它写进专题文件第 4A 节」。
    - 一批 = 一条关系 fact 上全部适用的 extraction rule，不是一整层
      【concept B 的读法；04:44 UTC 报了他，05:07 UTC 又请他确认；他 05:43:13 UTC：「你读对了」】。
    - 上限只在两批之间看：要对一条关系 fact 用规则时计数小于上限，就把它适用的规则全部用完，各个产出都留；
      计数已满，就一条规则都不用，这条关系 fact 成为被上限拦下的关系 fact（照本条上面"不再对关系 fact 用规则"一点）。
    - **这本来就是本节的做法**【concept B 2026-11-26 05:20 UTC 对着文字与模拟器核过之后的更正】：
      - 看计数只在"要对一条关系 fact 用规则时"（本条上面"不再对关系 fact 用规则"一点、上面"数的"、4A.5"被上限拦下的关系 fact"）；
        被拒绝的是整个节点（4A.5"一项"）；4A.5 写着没有"做到一半"。
      - 各轮复审的模拟器都这样做：对一个节点先收齐各条适用规则的结论，看一次计数，再全部放进队里
        （第四轮、第五轮各名评审的 `r4c.py`、`r5c.py`、`msimf.py`；例如第五轮 `reviewer2/r4c.py` 第 184 至 202 行）。
      - 所以计数的逻辑不用改，各个数不用重量，也不必为它另起一轮带模拟的复审。
    - concept B 2026-11-26 04:31 UTC 向作者讲的"现在上限会停在同一条 fact 的两条规则之间，留下 `group K` 还是 `group L` 取决于规则的先后"**不对**，
      他是听了这句才定的。04:48 UTC concept B 照这个错的理解在这里写过一块（一步是"一条规则"、超出"产出数减一"、七处要逐句改、要第六轮复审），已删掉。
      concept B 04:31、04:43 UTC 向他讲的超出量也不对（"计数可以超出上限 1""至多是这一批拆出的条数减一"，例子里"数到 299……计数到 301"）：
      这条关系 fact 是规则的产出时自己先数 1，例子里是 302；超出量照下面"计数至多超出……"一句。
      两处 2026-11-26 05:22、05:47 UTC 向他更正了。
    - 本节讲计数与上限的各句里，"一步规则""用一次规则"都读作"对一条关系 fact 用它全部适用的规则"
      （"向用户怎样讲这个上限"里的"每用一次规则数 1"说的是每条规则各算一次，不在此列）；
      界里的 r 是这样一步最多得到几条结论（上面"为什么两遍都计数"）。
      计数至多超出这一步留下来的 concept fact 的条数：这条关系 fact 自己数的 1 至多把计数带到上限。
    - 拆实例项同样是整步做的（先看计数，再把各个部分一起拆出来）。
    - 规则的先后管什么：同一条关系 fact 上各条规则的先后不影响这一步拆出什么，只决定它们的产出排在队里的先后（4A.2）。
      排在后面的产出轮到时计数可能已满，所以碰到上限时拆到多深仍随这个先后与陈述的先后；
      这一处的次序依赖成批消不掉（concept B 04:31 UTC 讲给他的这一半是对的）。
      第 4 节"同一条规则声明了不止一次"取哪一次的键，管的就是队里的这个先后。
    - 向用户讲 `concept_extraction_limit` 的已批文档（B 区文件 10.1）开头是"The maximal number of inference steps"，
      而计数本来就可以超出上限几条（正在做的一步做完）；加不加一句，2026-11-26 05:07 UTC 给了他一个改法。
      他 05:43:13 UTC：「与测试、文档相关的，在不改变需求、设计、与我的决策的前提下，你可以自决」；
      concept B 定：加一句讲计数可以超出上限几步（文字写进 B 区文件 10.1 时定）。
  - 激活结果不再得到后续的工作：它照样补强、进表，成为欠着后续工作的激活结果（4A.5）。
  - 不再拆实例项【2026-11-23 加】：一条第一阶段的 concept fact 照样补强、进表、整张激活；它通过了 4A.1 的检查、要拆它的实例项时计数已满的，不拆，
    它成为一条实例项没有拆的 concept fact（4A.5）。先做 4A.1 的检查，通过了才看计数：没有通过检查的本来就不拆，不记成被上限拦下的。
  - 要接着做的工作，要开始时计数已满的，不开始；那一项原样留着。
  - 不数的都照做：拆开合取，concept fact 进表并整张激活。
    作者 2026-11-21 06:40：「赞同到上限之后，已经拿到的 fact 照常留着、照常激活，只是不再往下拆」。
- **上限停下工作时不出任何 warning**（作者 15:19：「确认上限停下工作时完全不出 warning」；13:21 对"做前 100 条，出一条 warning"：「不用出 warning」）。
  - 此前批过的两句 extraction warning 作废（B 区文件 10.1）。
  - 决议 `Q10_resolution_v2.md` 的 R1 至 R4（warning 在哪里打）随之没有对象。
  - 【团队的设计（第一轮报告 3.10），concept B 采用；作者那两句话说的是上限，没有说到检查】一个节点不通过检查时也不出 warning。
    理由：在常见的规则下，每个提到 `sub group … \<S>` 的 concept 定义都会响。
  - 要看发生了什么，开 trace：配置项 `concept_extraction_trace`，关着时一条消息都不出
    （名字与七种消息作者 2026-11-24 03:41 UTC 批了，逐字在 B 区文件 10.1；用哪条通道印还没有定，4A.10）。
- **各处有没有上限**（底稿 3.12）：

  | 地方 | 上限 | 走过第一阶段的命题的集合、被上限拦下的工作 |
  |---|---|---|
  | `note_thmss` 的钩子；打开实例上下文时交给 assumption destruction 的 fact（第 5 节第 1、4 项）；`concept_instance` 证义务的证明上下文里的各条；在证明里登记（见表后"在证明里登记"一条） | 有，每条 fact 各算 | 记在上下文里；每次碰到表项都接着做；调大上限后再用那条 fact 时从存下的数据重拆一遍再并进来（4A.5；2026-11-24 改，此前是接着做它名下的） |
  | 内部调用：simp 的本地假设、proof method 的前提、trigger 的前提 | 有，每条前提各算；只走第一遍，用较严的检查（4A.1） | 这次调用自己的集合与表，调用结束就丢；外层封顶的照样跳过，外层被上限拦下的工作不接着做 |
  | 定义 concept 时算激活列表（每条 header 假设一次拆）、声明实例、在 theory 里登记、导入 | 没有；多少条都不报错 | 没有东西会封顶或被上限拦下；不看外层上下文的集合；碰到外层被上限拦下的工作，一直做到完 |
  | `concept_instance` 判断要不要宿主前提（用户写的每条条件一次拆） | 有，固定的常数 50，不看 `concept_extraction_limit`；每条条件各算（2026-11-23 改，表后"判断宿主前提的上限"一条） | 这次判断自己的集合与表，照平常的规矩记、接着做，判断结束就丢（2026-11-24 改，此前是不记）；不看外层上下文的集合；判断用的上下文见表后"判断宿主前提用的上下文"一条 |
  | 解析 notation 时在项上拆的那一遍 | 归 notation 的会话定 | — |

  - 【2026-11-23：第四行现在有上限了（下面"判断宿主前提的上限"一条）；本条说的是 2026-11-22 定的样子，对第三行仍然成立。】
    第三、四行的第二栏里，作者 13:21 定的是这四处不设上限、不报错：对"定义 concept、声明实例、theory 里登记规则、判断宿主前提这些地方不设任何上限"：「按你建议来」；
    对"若一条假设拆出的命题超过 1000 条，直接报错"：「别」。所以存进 theory 的激活列表、声明实例时导出的条目、登记的结果都不会是被上限截断的。
    导入算在第三行、以及这两行的第三栏，出自底稿 3.9、3.11，【concept B 的设计】。
    （第四行的第三栏 2026-11-23 改了，2026-11-24 又照第四轮复审报告 C3 改了，concept B 定，见下一条。）
  - **判断宿主前提的上限：固定的常数 50**【已定，作者 2026-11-23：14:35 UTC 他提议由 30 改成 50，concept B 14:36 照办，16:45 UTC 准许写入；它把第四行从"没有"改成"有"】。
    - 作者 12:11 UTC 在 concept A1 的会话里，对"只在判断宿主前提那一处把上限固定成 30"：「定」（原话 concept B 在那个会话的转录里核过）；
      14:35 UTC 对 concept B：「然后之前有个 concept instance 的 intro rule 中的 axiom 是否要合并，也是用 the assumption destruction 做的，对吗？那里的 limit 我原本说的是 30，现在也建议调整到 50」。
    - 它是一个常数，不是 Config 选项，不随 `concept_extraction_limit` 变。数的东西与别处相同（上面"数的""不数的"）；用户写的每条条件各有一个计数。
      （这一句与下一句的前半是 concept A1 在他 12:11 说「定」之前向他报的读法；转告的，concept B 只在它的转录里核了他那一句。）
    - 到了就停，不报错，不出 warning。这时该拆出的东西可能没有拆出来，随后的搜索证不出 `C \<S>`，就判为推不出，宿主前提照旧留在实例的前提表里：
      错的方向只会是多留一条本可省掉的前提。
      （这一句是 concept B 照 C 区 5.2 的做法推的；第四轮复审核了，C 区文件 5.2 写着同样的意思：
      "被上限拦下的后果只是 `C \<S>` 证不出、判为推不出，宿主前提照旧留着"。）
    - 【concept B 定的两处细节】
      - 被上限拦下的工作照平常的规矩（4A.4、4A.5）记在这次判断自己的临时上下文里，记法同内部调用。
        用户写的几条条件共用这个上下文：后一条条件碰到表项时，接着做前一条条件被拦下的工作，用它自己的计数。
        判断结束，这个上下文连同记着的东西一起丢。
        【2026-11-24 改，第四轮复审报告 C3。此前写的是"不记、不接着做，因为这个上下文用完就丢"：
        那个理由说的是判断结束之后，管不到共用这个上下文的几条条件之间；那样后一条条件做不完前一条欠着的，文字还有两种读法。
        第四轮复审的代理模型（一名评审把几条陈述放在一个新的上下文里，没有 `C \<S>` 的搜索）里，
        两条不同的条件时"不记"比平常的规矩少条目的有 12.6% 至 16.7%；
        手造的一例（两条条件）里，照"不记"一种先后得 3 条、另一种得 6 条，照平常的规矩两种先后都得 6 条。】
      - 判断的结论仍可能随条件写的先后变（4A.8"先后的渠道"；
        代理模型里两条条件的序列有 5.3% 拆出的条目随先后变，结论本身变多少没有量）。方向都是留着宿主前提。
      - 检查与拆的次序同别处：它不是内部调用，照 4A.2 两遍都走，用放宽的检查。
    - 所以这一处不再在下面"已知的代价"说的"做不完"之列。
  - 内部调用只走第一遍，不做第二遍【concept B 定；16:30 向作者说过这一句，他没有单独表态】。理由：它们每次调用都要付一遍拆的开销。
    例（Python 模型的数）：前提 `sub group H G` 在子群库下，做第二遍要产出 126 条关系 fact、留下 59 条、得 34 条 concept fact；只走第一遍是 53、17、9。
    代价：一次调用的前提在这次调用里不再给出只有放宽的检查才留下的那些组合；在上下文里陈述的 fact 照样给。
    2026-11-23 起它直接用较严的检查（4A.1"放到一边的"一条），所以"只走第一遍"与"用较严的检查"在这里是同一件事。
    评审报告 C11 提的"内部调用里不设上限"是要作者定的放宽，没有采用：concept B 2026-11-23 04:48、05:00 UTC 把它作为可选的一问向他提过，建议不放宽；
    05:29 UTC 告诉他这一问随两遍都计数消失、照旧设上限；他没有单独回答。
    "两遍都计数之后上限在内部调用里管得住每条前提的工作量"是 concept B 的论证。复审核过（复审报告 C5、第 7 节）：
    上限在那里管住的是计数的工作，所以拆实例项也数之后才管得住；它也说了不该在内部调用里去掉上限，否则例一的四条规则在每次 simp 里都做不完。
  - **在证明里登记**【concept B 定，2026-11-23，评审报告 C8】：
    - 不带前提的 fact 在证明里登记（`[concept_intro]` 用在证明里的一条不带前提的 fact 上）：就在这个证明的上下文里拆，与钩子同一条路，
      只是不起名、不作 notation 的来源、不挂 `[intro!]`。它的集合、被上限拦下的工作、封顶的状态于是记在本节说的地方，表的第一行对它照字面成立。
    - 带前提的规则在证明里登记：照第 2.2 节"登记时的激活怎样做"，在临时上下文里做，只导出直接算出的激活结果。
      它不进集合，没有封顶的状态；照第 2.2 节"导出什么"，它的后续工作本来就不导出，所以在那里被上限拦下的东西不藏住任何别处要用的工作。
    - 评审指出的问题：03:17 的写法一面说它的封顶与欠着的东西记在上下文里，一面照第 2.2 节在临时上下文里做、临时上下文里别的东西都不导出，两处相抵。
  - **`context … begin … end` 里用 `[concept_intro]` 时，attribute 在 local theory 的各个 level 上的作用**【concept B 定，2026-11-23，评审报告 C7、C9；
    探针 2026-11-24 约 03:45 UTC 做了，取下面的第一种，结果在本条末尾】：
    - 事实（评审读的 Isabelle 源码，`generic_target.ML`、`local_theory.ML`）：一条 `lemma [concept_intro]` 的 attribute 先作用在背景 theory 上，再在各个 level 的上下文上各作用一次；
      theory 那一次之后，各个 level 的上下文都被 transfer 到新的 theory 上。
      （level 是 Isabelle 的词，`Local_Theory.level`：local theory 里叠着的一摞上下文，最底下的 level 1 是 target 的上下文，每嵌套一个不带名字的 `context … begin` 再压一个。）
    - 取哪一种，看探针：
      - 两件事都成立时，各个 level 上的那几次不拆、不加任何东西，各个 level 通过 theory 数据看到 theory 那一次导出的条目。
        一次登记只拆一遍，各个 level 与 theory 一定相同，钩子与 attribute 在同一个 level 上谁先谁后的问题也没有了。
        要成立的两件事：intro table 的 static part 是经上下文的 theory 读的；attribute 分得出"某个 level 上的作用"与"在证明里登记"
        （`Local_Theory.map_contexts` 对别的层关掉 visible，`Attrib.partial_evaluation` 在 `not_really` 下跑；命令所在的那一层分不分得出，不知道）。
      - 有一件不成立时，各个 level 上的每一次都照 theory 的规矩：不设上限，各在自己的临时上下文里。
        这时还要定下命令所在的那个 level 上钩子与 attribute 的先后，免得钩子拆带 hyps 的本地定理时碰到 attribute 刚放的一模一样的表项而少做后续工作。
    - 不取的读法：把各个 level 上的作用照运行时算（有上限）。临时上下文用完就丢，被上限拦下的工作没有地方记，登记也不会再经过钩子，所以永远没有接着做的时机；
      那一层的表会是截断的，而 theory 里的是全的。它也与作者 13:21 对"theory 里登记规则……不设任何上限"的「按你建议来」相抵。
    - **探针的结果**（2026-11-24 约 03:45 UTC；Isabelle2026 原版，session `HOL`，没有构建；
      理论与结果在 `ai-artifacts/concept_unary_B_probes/attr_levels/`，不提交；后台 agent 做的，concept B 读了它的结果）：
      - 两件事都成立，所以取第一种：各个 level 上的那几次不拆、不加任何东西，靠 theory 那一次。
      - 第一件：theory target 里 attribute 先在背景 theory 上作用，之后各个 level（最上面的在内）当场看得到 theory 数据里的东西，后面的命令与块关上之后也看得到。
      - 第二件：分得出。判据是 `Context.Proof ctxt`，而且 `Variable.is_body ctxt` 与 `Proof_Context.is_stmt ctxt` 都是假。
        `lemma`、`theorem`、`declare`、`lemmas` 在每个 level 上两个都是假；证明里的 `note`、`have`、`using`、`from`、method 参数两个都是真；
        写在语句的假设上的 attribute（`lemma assumes a [attr]`、`context assumes c [attr]`）是 body 假、stmt 真，没有 theory 的那一次，照"在证明里登记"在那个上下文里做。
      - 已知的边角：stock 的 locale 里（`locale L … begin`、`context L begin`、`lemma (in L)`）的声明，在 L 没有 interpretation 时没有 theory 的那一次，
        所以在 locale 里面不生效，到 interpretation 才登记；块里直接写 `thm foo [concept_intro]` 与最里层的作用分不出，什么都不做。
      - 没有测的：`global_interpretation`、`sublocale`、class 与 instantiation 的 target、各种 package、批量构建。
      - `[concept_intro]` 的代码（`contrib/concept/concept_intro_table.ML` 的 `on_level`）照这个判据写了；`[concept_extraction]` 用同一个判据（第 4 节"规则只在 theory 里声明"）。
  - 判断宿主前提用的上下文【concept B 定，取底稿第 7 节第 5 项的 (a)；16:30 向作者说过，他没有单独表态】：从 theory 另建，固定 `\<S>` 与 `for` 变量，里面没有宿主的 fact。
    用户写的每条条件（每条 `if` 子句，以及 `where 名字: "项"` 带来的条件）各是一次拆，按写的先后一条一条做；它们由 `Thm.assume` 交进去，不经 `note_thmss`。
    然后对 `C \<S>` 跑从不展开带条件规则的那个搜索。它看得到的是 theory 里存下的内容与它自己拆出的条目，看不到外层上下文运行时的表。
    所以判断的结论不随 `concept_extraction_limit` 变。concept C 16:43 告知 C 区 5.2 写的判断本来就只能这样做（concept B 没有核 C 区的文件）。
    【2026-11-23：这一处的上限现在是固定的常数 50（上面"判断宿主前提的上限"一条）。上一句的结论不变，理由多了一半：用的上限是常数，不是那个选项。】
    【2026-11-23，concept C 定并转告（它说作者 07:56 UTC 对它：「3. 赞同开一个 Opus 讨论小组核查后定」，小组 `wf_fefdbde2-f6a`；全文在 C 区 5.2"体内实例的宿主前提"；concept B 没有核）】
    - 这个判断做在命令读入之后、定义常量之前。
    - 判为推得出时，它交回的不只是"是"，而是一条定理 `w₁ ⟹ … ⟹ wₙ ⟹ C ?S`，`w₁ … wₙ` 是用户写的全部条件，照写的先后。
    - 它的用处在 C 区：实例有一张表，叫**实例的前提表**（公共文件术语表；它不是 simplifier 的前提表），是用户写的各条条件照先后，判为推不出时最前面加宿主谓词 `C \<S>`；
      隐藏字段、裸名上的 iff、intro table 里的规则都照这张表造，判为推得出时这三处都没有宿主谓词。
- **已知的代价**：有的规则集，4A.1 的检查拦不住它，一次拆要做的步数大得做不完。
  - 例一：上面"为什么两遍都计数"里的四条规则，约 10^41 步。链上没有一条命题是更早一条的放大。
  - 例二：一个带 12 个参数的关系，每个参数各有一条规则把它换成更小的项，能拆出 8191 条互不相同的命题；每一步都把命题变小，没有"变大"可拦。
  - 在有上限的各处（表的第一、二行），这样的拆在上限处停，不出任何消息；被拦下的工作照 4A.5 记着。例二因此不再拆完，它要调大上限才拆得完。
  - **在不设上限的各处（表的第三行），这样的规则集仍然跑不完**：定义 concept、声明实例、在 theory 里登记、导入。
    （2026-11-23 之前这里还列着判断宿主前提，即表的第四行；它现在有固定的上限 50，在上限处停，不在此列。）
    用户看到的是声明的那条命令卡住，没有任何消息。这是作者 13:21 两句话的后果（「按你建议来」「别」）；
    他答那两句时没有听到任何量级，15:30 concept B 告诉他的是"几千上万条"，并说定义 concept 时本来就是这样。
    10^41 这个量级 concept B 2026-11-23 04:48 UTC 向他讲过；这一处后果是写入时才发现的，05:46 UTC 向他报告了。
  - **这几处保持不设上限**【已定，作者 2026-11-23 10:01 UTC：「赞同保持，并在计划里写明」】。
    他听了五个选项后定的：保持；固定的大界加报错；不出声地截断；另设一个更大的选项；加回声明时的检查。
    所以这里写明：在这四处（他定的时候是五处，判断宿主前提后来改成了固定的上限），下面三种形状会让命令做不完，没有任何消息，用户只能打断，也看不出是哪几条规则或哪个实例造成的。
    - 例一的四条规则（约 10^41 步）；
    - 例二的 12 个参数的关系（8191 条）；
    - 一个套一个的实例，各带两条讲前一个实例的条件（复审报告 C5）：每次声明时的拆要拆出约 2^(d+1) 条 concept fact。
    不取"不出声地截断"的理由要记住：这几处算出的东西存进 theory，截断了就永远是残缺的，第 2.2 节"导出什么"靠的不变式也不再成立。

### 4A.4 走过第一阶段的命题的集合

底稿 3.9【concept B 的设计，出自五轮 team；它接着第 2.1 节里作者 2026-11-21 交给 concept B 设计的"碰到总量上限时集合里留什么"。
下面的细则作者没有看到过；向他讲过的大意列在 4A.9。
本小节各次改写的经过 2026-11-26 搬到了第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条（第五轮复审报告 E7）】。
它改写第 2.1 节"去重"里的两处："集合里记两种"与"碰到总量上限时集合里留什么"（那两处已加注）。
集合存的是键、怎样查、跳过时不起名等其余各点，照第 2.1 节不变；
"去重"第 1 步的"整条跳过"2026-11-24 起有一处例外（下面"记着的命题再来时"第二条）。
- **记什么**：
  - 进来的 fact 自己：总是记，带一个状态，"没有封顶"或"在上限 n 处**封顶**"。去掉最外层 `⋀` 得到的那条算它自己（第 2.1 节）。
    封顶的还连同存着一份上下文数据（4A.5"存什么"）。
  - 它的合取支、第一阶段走到的别的 concept fact：只在**拆完了**时才记，状态是没有封顶。
  - 从不记的：进来的 fact 与它的合取支之外的关系 fact；激活结果；经过一步激活才走到的节点。
- 一个节点**没有拆完**，在这次拆结束时判，是下面三种原因的最小闭包。"它下面"指从它出发经拆开合取、拆实例项、用规则走得到的节点。
  1. 这次拆结束时，它下面（含它自己）有一项被上限拦下的工作（4A.5）还没有被接着做，
     或它下面（含它自己）某条 concept fact 的表项名下还记着被上限拦下的工作。
     "含它自己"不能省：一条自己的实例项被拒绝、下面什么都没有的 concept fact 也是没有拆完的，
     否则它会被记进集合，以后被整条跳过而没有人接着拆它。
     这里"它下面某条 concept fact"包括：把这条表项放进表的、碰到这条表项的、被集合跳过的封顶的 concept fact。
  2. 它下面有一个节点没有通过检查，而只用这个节点和它以下的条目去查（两个标记也照这些条目重算）它本会通过。
     被 4A.1 末条那种可选的做法省下的结果也算这样的节点。
  3. 它下面有一个节点因为同一张"拆过的命题"的表里拆过而被跳过，而先拆的那一个没有拆完。
     （2026-11-23 起说"同一张表"：接着做的每一项各有自己的一张表，4A.5；此前写的是"这次拆里拆过"。）
- **一次拆结束时几件事的先后**【concept B 定，2026-11-23，复审报告 C8；原文没有写，复审的一个模型因此做错了】：
  先把碰到表项带来的"记在谁的名下"加完，加到不再变（一处加上的名下会让另一处碰到的表项也记着东西）；
  然后判哪些节点没有拆完；最后记集合与进来的 fact 的封顶状态。
  4A.5 的不变式"一条命题被记成拆完了的时候，这次拆里它下面没有被上限拦下的工作"靠的就是这个先后。
- 进来的 fact **在上限 n 处封顶**，当且仅当这次拆结束时第一种原因对它成立，而那时的上限是 n。
  【concept B 定，2026-11-24，第四轮复审报告 C6；此前的定义与改的理由在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条】
  一条 fact 只在它的计数到过上限时才会封顶，"封顶"的意思就是"上限拦下了东西"（复审与第四轮复审修好之后的模型里都没有一例计数未满而封顶的）。
  这靠上面"一次拆结束时几件事的先后"与 4A.5 删掉原来的 (a)（复审报告 G (i)）。
  2026-11-23 起，封顶只是进来的 fact 的状态；被上限拦下的工作自己没有封顶的状态。
- **记着的命题再来时**（第 2.1 节"去重"第 1 步）：
  这里、上面第一种原因与 4A.5"碰到表项"说一条记着的 concept fact 的"它的表项"，指它做进表那一步放进或碰到的那一两条表项。
  集合里记的是补强之前的 selector-normalized form（第 2.1 节"去重"），所以查的时候先对这个 form 照第 2.5 节补强，算出那一两条，再看它们名下；
  不另存（补强只读 form 与实例的记录，不读 intro table）。
  补强给出两条时，有一条名下记着被上限拦下的工作就算"名下还记着"；被跳过的封顶的 concept fact 两条都算碰到。
  【concept B 定，2026-11-26，第五轮复审报告 E4；没有模型覆盖补强，这一段是论证的】
  - 没有封顶的，而且它是 concept fact 时它的表项名下没有记着被上限拦下的工作：整条跳过，照第 2.1 节。
  - 没有封顶的，它是 concept fact，而它的表项名下还记着被上限拦下的工作：当作它不在集合里。
    它照常走第一阶段，做进表那一步时碰到自己的表项，照 4A.5 接着做。
    内部调用里也照这一条：那里名下记着的只会是这次调用自己被拦下的工作（4A.5 讲内部调用的一条）。
    【2026-11-26 改，代码评审 5 的 X5；此前的写法在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条】
    【concept B 定，2026-11-24，第四轮复审报告 C1】两种情形会造成它。一是再用后的合并：
    重拆在私有副本里判这条命题拆完了，看不到之后别的 fact 记在这条表项名下的工作（4A.5"再并进现在的上下文"）。
    二是补强换了它的 concept（第 2.5 节第一、四种情形；2026-11-26 加，第五轮复审报告 E4）：
    集合里记的是 `monoid (G.sub H)`，表项是 `group (G.sub H)`；
    后来的 fact 走到 `group (G.sub H)` 时它不在集合里，照常走，在它下面被拦下的工作记在这条表项名下。
    有了这一条，"没有封顶、被集合整条跳过的 concept fact，它的表项名下没有记着被上限拦下的工作"不靠写集合的各处来保证，查集合的这一处自己保证。
  - 在上限 n 处封顶，而且是它自己经钩子再进来（再陈述一次，或被引用：`from s`、`using s`、`note s2 = s`），或在证明里登记：
    现行的上限不大于 n 时整条跳过，不出声；
    更大时从它存下的上下文数据起照新的上限重拆一遍，再并进现在的上下文（4A.5"封顶的 fact 调大上限后再用"）。
    （2026-11-24 改，作者同意的；2026-11-23 写的是"更大时接着做记在它名下的"。）
  - 在上限 n 处封顶，而在别处碰到（在另一次拆里面走到它；在内部调用里）：不论上限是多少都跳过。
    它是 concept fact 时，这个被跳过的节点仍算碰到它的表项（4A.5），碰到的是外层上下文的表项时也是。
    例外只有一种：进来的 fact 自己被集合跳过时不碰任何表项，它不是哪一次拆里的节点（内部调用自己的一条前提就是这样）。
    【2026-11-26 改，代码评审 5 的 X5；此前的写法在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条】
    **这一种情形只说 concept fact**【concept B 定，2026-11-23，复审报告 C4】：照第 2.1 节"去重"第 1 步，查集合的只有进来的 fact 与拆出来的 concept fact；
    拆出来的关系 fact 不查集合。所以后来的一次拆走到一条与早先封顶的关系 fact 相同的命题时，照常自己拆它，用自己的计数与记录，不跳过。
    进来的 fact 的合取支是拆开合取得到的，先拆开再查：合取支是 concept fact 的查集合，是关系 fact 的不查。
    （复审的三个模拟器都让拆出来的关系 fact 查集合，在那种读法下后来的 fact 会跳过它而什么都不接着做；照这里的读法没有这种丢失。）
  - 被集合跳过的命题不计数。
- 不设上限的各处（4A.3 的表第三行）不看外层上下文的这个集合：那里的拆从空的集合开始。那里没有上限，所以也不记封顶。
  判断宿主前提的那一处（表的第四行，2026-11-23 起上限是固定的 50）同样从空的集合开始；
  它在自己的临时上下文里照平常的规矩记集合与封顶（2026-11-24 改，4A.3"判断宿主前提的上限"），判断结束就丢。
- 集合在一次拆结束时算出、记回上下文。它与 intro table 的上下文部分放在一起，mask 照第 2.1 节。
- 到达 selector Simpset 的步数上限不算没有拆完（第 2.1 节"碰到总量上限时集合里留什么"的最后一点，`Q01_resolution_v7.md` R4），这一点不变。

### 4A.5 被上限拦下的工作怎样接着做

【concept B 的设计。大意 2026-11-23 04:48 UTC 向作者讲过，他 05:31 UTC 准许写入；下面的细则他没有看到过（4A.9）。
本小节各次改写的状态与经过 2026-11-26 搬到了第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条（第五轮复审报告 E7）；
哪些运行核过现在的规矩，在 4A.8。】
来由是作者 10:02 的话：「对于未能完全激活的 concept fact 记录一个其已生效的激活宽度，与 frontiers，然后之后再次被添加进 the intro table 时，从 frontier 上继续激活直到完成或宽度达到 100」；
13:21 对"在哪里接着做"：「很好！这里你可以自主设计的」。
照他 13:21"静态闭包不计数"的话，激活列表从不做到一半，所以不记宽度；记下来的是被上限拦下的那些步子，也就是他说的 frontier。
- **三样照同一条规矩**：被上限拦下的工作有三样，都记在 intro table 的上下文部分旁边的一张表里，下面叫**被上限拦下的工作的表**。
  【concept B 定，2026-11-23，第三轮复审报告 C7，连带它的 C2、C6；作者 16:45 UTC 准许写入。
  2026-11-26 照第五轮复审报告 E7，原来另有的一份分三样写的描述并进了这一块，现在只有这一份。】
  - **一项**被上限拦下的工作，是一个通过了 4A.1 的检查、下一步被上限拒绝的节点。三样按被拒绝的那一步分：
    - **被上限拦下的关系 fact**：一条通过了检查的关系 fact，要对它用规则时计数已满（4A.3），在哪一遍都算。
      被拒绝的那一步是对它用规则。接着做它时直接对它用规则，不再判要不要把它放到一边。
    - **欠着后续工作的激活结果**：一条已在 intro table 里的激活结果，它的头一件后续工作要开始时计数已满。
      被拒绝的那一步是它的全部后续工作，一点都没有做。
      补充激活的两张列表的差，接着做时照它带着的补强之前的 concept 重新算出来。
    - **实例项没有拆的 concept fact**（2026-11-23 加，随 4A.3"把一个实例项拆开得到的东西也数"）：
      一条第一阶段的 concept fact，要拆它的实例项时计数已满。
      被拒绝的那一步是拆它的实例项（用的是这个实例的 destruction lemma，4A.3 把它们当规则）。
      先后：它先做进表那一步与 4A.1 的检查；通过了、要拆时才看计数（4A.3"计数到了上限之后"）。
      它照样进表、照样整张激活，只是实例项先不拆。
      它的激活不受被拒绝这件事影响：激活结果带的记录与不被打断时相同，含这条 fact 自己
      【concept B 定；第三轮复审报告 C2 说带不带它自己都保得住停机，差别只是多几条真的 fact；没有模型覆盖得到这一处】。
      接着做它，就是对它用这个实例的各条 destruction lemma，得到的各部分照 4A.2 排进去、照 4A.3 数。
      它没有补充激活可欠（它不是激活结果）。
  - 它**带着**三样：它补强之前的命题；它到达时的记录（4A.1 的两部分连同标记），不含它自己；记下它的那条 fact。
    接着做时，照正常往下走的节点那样先把它自己加进记录，键里的 concept 取补强之前的（4A.1）。
    **记下它的那条 fact**，是记下它的那次拆的进来的 fact【2026-11-24 加，第四轮复审报告 C2】：
    接着做另一项时被拦下的，算接着做的那次拆的；再用时重拆记下、并进来的，算被再用的那条 fact 的。
    再用的合并靠它认出"这条 fact 记下的各项"（下面"再并进现在的上下文"）。
    （2026-11-26：此前这里还写着"它的 mask 从这里取"，改了，见下面 mask 一条。）
  - **每一次被拒绝各是一项**，命题、记录与记下它的那条 fact 都相同才算同一项
    【concept B 定，2026-11-26，第五轮复审报告 E2；此前是"命题与记录都相同"】。
    所以别的 fact 的拆在同一处、以相同的记录被拒绝，是另一项：碰到表项时两项各自接着做，各数 1；
    合并的第 2 条只去掉这条 fact 自己记下的，第 4 条的"那份数据里有"也不会把重拆自己记下的认成存下的数据里别的 fact 的项。
    同一条命题在两条链上各被拒绝一次也是两项，各带各的记录。
    一条表项名下因此可以同时有好几项：
    一条欠着后续工作的激活结果，加上同一条命题沿不同的链各被拒绝一次得到的几项实例项没有拆的。
    一个与已有表项一模一样的第一阶段节点照常做自己的第一阶段；它要拆时计数已满，就是它自己的一项，不并进那条表项原有的各项里。
    在一次拆里，激活结果那一样不会有第二项：与已有表项一模一样的激活结果不得到后续工作。
    再用并进来的可以有【2026-11-24 改，第四轮复审报告 C2】：
    现在的表里已有一项，重拆在私有副本里又欠着一次而记录或记下它的那条 fact 不同，是两项，各自接着做
    （第四轮复审的基本的随机世界里，调到两倍上限的 24,697 次合并有 504 次，那是照旧的身份、只算记录不同的）。
  - **记在谁的名下**（三样都照这一条）：
    - 一项工作被上限拦下的时候，记在这些表项名下：它进表那一步放进的或碰到的每一条表项；
      它的链上每条 concept fact 进表那一步放进的或碰到的每一条表项，各轮的都算，跨过激活。
      补强给出两条表项时，两条都算。
      它自己是 concept fact 时，它自己的表项因此在内：以后一模一样的命题再来、碰到这条表项时，就接着做它。
    - 它是在接着做另一项时被拦下的，被接着做的那一项记在谁的名下，它也记在那些名下。
    - 一个节点碰到了它记在其名下的一条表项（它是激活结果时，也包括碰到它自己），而这次拆结束时没有把它做完：
      这个节点的链上各条 concept fact 的表项（碰到的那条也在内）也加进来。
    - 所以一项被上限拦下的工作，记在每一条走到过它的链上、它上面的每一条 concept fact 的名下。
    - 名下只有表项，没有进来的 fact
      【2026-11-24 改，第四轮复审报告 C6：此前还记在这次拆的进来的 fact 名下，那个名下没有人读了】。
    - 一项不记在任何表项名下的工作（它在一条关系 fact 的根下面被拒绝，链上没有 concept fact），那次拆结束、判过封顶之后不留。
      理由：之后只有记下它的那条 fact 的再用碰得到它，那次再用要么照合并的第 2 条去掉它，要么用重拆记下的同一项、连同重拆给的名下代替它；
      碰到表项碰不到它，别的 fact 在同一处以相同的记录被拒绝是另一项。第五轮复审的模型里，留与不留结果全同。
      【concept B 定，2026-11-26，第五轮复审报告 E2：留与不留它交给 concept B 选，取不留】
  - **接着做一项**：数 1；把它加进它带着的记录；在它自己的"拆过的命题"的表里做被拒绝的那一步。
    那一步排在 4A.2 给它的地方：用规则与拆实例项在下一轮的第一阶段，补充激活在这一轮的激活。
    数 1 与"计数已满就不开始"都在那一步真正开始的时候判（4A.3），不在碰到表项的时候。
    接着做时，三样在计数上只有一处不同：接着做一条实例项没有拆的 concept fact，比不被打断时多数 1（不被打断时只数拆出的各部分）；无害。
  - **mask**：一项被上限拦下的工作的 mask，是被拒绝的那个节点的 mask；一条表项的 mask，是放它进表的那个节点的 mask。
    一个节点的 mask，是它的定理出自的那条进来的 fact 的 mask。
    接着做一项时得到的节点、表项与新被拦下的各项，取被接着做的那一项的 mask：它们的定理出自那一项的定理，带着它的假设。
    这与第 2.2 节"激活在运行时只动 intro table"一条的第 4 处读法是同一条规矩：激活得到的条目和它来源的那条共用同一个 mask。
    【concept B 定，2026-11-26，代码评审 5 的 X4；作者 2026-11-26 11:30:43 UTC 准许写入。
    此前的写法与它错在哪里，在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条】
  - 一条激活结果做进表那一步时若与已有的表项一模一样，它不放进去，自己不得到后续工作，也不会成为欠着的；它算碰到那条表项。
- 一个节点**碰到表项** `E`，有两种情形：
  - 它做进表那一步时与 `E` 一模一样。不论这个节点是什么：进来的 fact 或它的合取支；任何一轮、任何一遍里第一阶段的 concept fact；激活结果；在证明里登记的 fact。
  - 它是一条封顶的 concept fact，在另一次拆里被集合跳过（4A.4）。
- 碰到表项时，除了照第 2.2 节不再放一遍、不再激活一遍之外，把被上限拦下的工作**接着做**：
  - 这个节点自己若有第一阶段（它是第一阶段的 fact，没有被跳过），它自己的第一阶段照常做，两边互不替代。
    【concept B 定，2026-11-23，复审报告 C1、C7、C10：这里原来有一条 (a)，删掉了；
    它是什么、为什么删，在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条。】
  - 记在 `E` 名下的每一项被上限拦下的工作都接着做；这次拆已经接着做过的除外。几项一起接着做时，按它们被记下的先后【concept B 定；复审报告 C3 只要求定一个固定的先后，这是它举的例子】。
    - **每一项接着做时各起一张自己的"拆过的命题"的表，它产出的一切都用这张表**【concept B 定，2026-11-23，复审报告 C2】。
      理由就是 4A.1 说的那一句：共用的话，先到的一项会挡住后到的一项自己的工作；被挡住的不留任何记录，那条 fact 也不记成封顶，调大上限也回不来。
      代价：接着做的一项与正在做的这次拆走到同一条命题时会各拆一遍（复审的模型里节点多 1.7%），偶尔比一次全新的拆多拿到几条，都是真的 fact。
    - 接着做一项，先给这次拆的那条 fact 数 1（4A.3）；计数已满时不开始，那一项原样留着。
    - 欠着后续工作的激活结果：做它的全部后续工作，排在上面"接着做一项"说的地方：要拆的在下一轮的第一阶段，补充激活在这一轮的激活。
    - 被上限拦下的关系 fact：重做被拦的那一步，也就是对它用规则；产出算哪一遍，照 4A.2"接着做出来的东西算哪一遍"。
    - 做的时候用它带着的记录，不用这个节点的记录。
    - 做的过程中再被上限拦下的，各成为新的一项被上限拦下的工作，照上面"记在谁的名下"记。
- 一次拆对同一项被上限拦下的工作至多接着做一次。开始做了的，从表里去掉；因计数已满没有开始的，原样留着。
  没有"做到一半"：一项要么没有开始，要么它的那一步做了，那一步之后再被拦下的是新的、更深的各项。
- **封顶的 fact 调大上限后再用**：一条记成在上限 n 处封顶的 fact，在现行的上限大于 n 时照 4A.4 再进来（它自己经钩子再进来，或在证明里登记）：
  **从它存下的上下文数据起，照新的上限把它重新拆一遍，再把结果并进现在的上下文。**
  【已定，作者 2026-11-24 03:21 UTC：「赞同你的建议」。他答的是 concept B 03:19、03:20 UTC 的建议"取修复小组的改法，几条 fact 之间不再往前修"，连同它要他点头的两处。
  做法出自修复小组 `wf_6cbdb29c-ddb` 的报告 4.1，concept B 采用
  （报告是 `ai-artifacts/concept_destruction_reuse_exactness_2026-11-23.md`，不提交，下面叫**修复小组的报告**）。
  第四轮复审跑了它：对单条 fact 成立；"再并进现在的上下文"的细则照它改了（下面）】
  - **存什么**：一条进来的 fact 的一次拆（不是再用时的重拆）结束时若记成封顶，集合里它的那一项连同存下**这次拆之前的上下文数据**：
    intro table 的上下文部分、走过第一阶段的命题的集合、被上限拦下的工作的表，三样在这次拆开始之前的样子。
    这次拆是它的头一次拆，或照 4A.4"记着的命题再来时"第二条当作它不在集合里走的那一次
    （那时它记成没有封顶，头一次拆之前的数据没有存过，或已照下面合并第 6 条丢掉）。
    再用时的重拆结束时仍封顶，存下的数据留着不换（合并第 6 条）。
    【concept B 定，2026-11-26，第五轮复审报告 E3；此前的写法在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条】
    这些在 Isabelle 里是不可变的值，存的是一个引用（多占的内存是之后被换掉的那些；论证的，没有量）。没有封顶的 fact 不存。
  - **再用时做什么**：在那份数据的一份私有的副本上，照新的上限对这条 fact 做一次平常的、头一次那样的拆。
    计数从 0 数起，新的上限是这条 fact 的总数；两遍都走；拆的过程中碰到那份数据里的表项，照常接着做记在它们名下的各项（上面"碰到表项"不变）。
    它不作 notation 的来源、不挂 `[intro!]`。
  - **再并进现在的上下文**【2026-11-24 照第四轮复审报告 C1、C2、C6 重写；下面"被上限拦下的工作的表"简称"表"】：
    1. 这次重拆放进私有副本的每一条表项，都加进现在的 intro table，已有一模一样的不重复放。
    2. 记下它的是这条 fact 的各项（上面"带着"的第三样），这次重拆没有再记下同一项的，从现在的表里去掉。
       同一项指命题、记录与记下它的那条 fact 都相同（"三样照同一条规矩"）。
    3. 那份数据里原有的、被这次重拆开始做了的各项，从现在的表里去掉（它们的工作已经在这次重拆的表项里）。
    4. 这次重拆的表里的各项：
       - 现在的表里已有同一项的，把这次重拆给它的名下并上；
       - 那份数据里没有的，连同名下加进现在的表；
       - 那份数据里有、现在的表里已经没有的（后来的 fact 开始做了）不加回。
    5. 这次重拆记进私有副本的集合的命题，**不补记**进现在的集合。它们以后再来时照常走，碰到自己的表项，有东西就接着做，没有就什么都不多做。
    6. 这条 fact 的状态取这次重拆的：重拆结束时第一种原因对它成立（4A.4），就是"在上限 n′ 处封顶"（n′ 是现行的上限），存下的数据留着不换；
       否则是"没有封顶"，那份数据的引用丢掉。
    - 这六条 2026-11-24 照第四轮复审报告 C1、C2、C6 重写过；此前的写法与缺陷在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条。
    - 仍没有带上的名下（论证的，量很小）：后来的 fact 给这条 fact 的一项（合并的第 2 条）、
      或给那份数据里原有而被这次重拆开始做了的一项（第 3 条）添过名下，
      而重拆把那一项做了下去、记下的是更深的新项时，那些名下不在新项上。
      （第 3 条的那一半 2026-11-26 加，第五轮复审报告 E6；一名评审量的 124,021 次后来的陈述里没有一次因此不同。）
  - **它保证的**：单独一条 fact 调大上限后再用，得到的就是在那份数据上照新的上限全新地拆一遍得到的。
    修复小组在模型里的每一次试验都是这样：单条 fact 50,067 条，调到不设上限与从 n 调到 2n 都是。
    （论证的一点：真的 selector Simpset 化简时读当时的表，那时可能多出几条真的 fact，不会少。）
  - **两处随之改了意思，作者同意的**：
    - 调大上限的意思是"照新的上限从头拆一遍得到的"：新上限是这条 fact 的总数，不是在已用的 n 之上再给一份。
      他 2026-11-22 13:21 的例子（100 调到 200、要做 150 条）在两种读法下结果相同。
    - 再用这一处不再是他 2026-11-22 10:02 说的「从 frontier 上继续」。后来的 fact 碰到表项时，仍是从记下的那一步接着做。
  - **几条 fact 之间不再往前修**（同一条建议里他同意的）：调到不设上限、每条再用一遍之后，有封顶的序列里仍有少数比全新的拆少，
    模型里是 26,365 个里 2 个、13,655 个里 0 个、21,785 个里 29 个，都出在两条不同的陈述之间；其中 2 个里 2 个、29 个里 17 个在不设上限时换个陈述的先后也会少。
    调大得仍不够（从 n 到 2n）时，比全新的上限 2n 的拆少的有 10% 至 11%，几乎都是调大后仍有封顶的；这比 2026-11-23 的做法（4% 至 5%）多。
    （10% 至 11% 是修复小组照"每次拆一次"的数法量的；照本节"每张表一次"的数法，第四轮复审量的是 10.0% 至 11.6%。）
    照第四轮复审改过合并的细则之后还剩的三种（头两种是它的 C1，论证加模型；第三种是第五轮复审跑出来的，2026-11-26 加）：
    调大得不够时，嵌套的随机世界里 3,469 例有 1 例的工作藏在一条名下没有记着东西的表项下面一层；
    被再用的 fact 自己不是 concept fact 时（关系 fact，或合取），再陈述它仍被集合跳过，
    够不到它下面别的 fact 欠着的工作（那些表项可以由陈述它们自己、或由后来的 fact 走到）。
    再用本身不接着做别的 fact 记在表项名下、而它存下的数据里没有的工作
    （别的 fact 后来碰到这些表项而没有做完，或别的 fact 的再用在更早的数据上把它们当拆出来的 concept fact 走过）：重拆看不到，合并不动。
    被再用的 fact 是 concept fact 时，它自己的表项名下也可以这样留着东西，而它记成没有封顶；
    下一次陈述它时照 4A.4"记着的命题再来时"第二条接着做，那些工作的记下它的那条 fact 再用时也做掉。
    第五轮复审的模型里，有东西记在自己表项名下的封顶的 concept fact，不设上限地再用之后约 7% 至 23% 仍留着；再陈述一次每一例都清掉了。
    再陈述一次添出条目的在 0.5% 至 2.7% 的这种再用之后，添出的全在全新的不设上限的拆里的至多约 0.4%；
    调到不设上限、每条陈述再提一遍之后没有卡住的。
    用户碰到时可以：把上限调到没有东西封顶，照原来的先后把封顶的 fact 再提一遍；或把少的那条 concept fact 自己陈述出来；或在陈述之前就设好上限。
  - **代价**：每条封顶的 fact 多存一个引用；不再用时不多做事；再用一次要把已经做过的计数的工作重做。
    模型里（单条 fact）是 2026-11-23 的做法的：节点数 1.14 至 1.24 倍，计数的工作 1.11 至 1.19 倍（此前这里把两个单位写成了一个"1.11 至 1.24 倍"）。
    【下面两段 2026-11-24 照第四轮复审报告第 4 节 E 加，它的 C7；都是论证的，没有量】
    再用一次就是在私有副本上照新的上限 n′ 做一次拆：计数的工作至多 n′ + max(r, p) 件，节点数照 4A.3 的界把 n 换成 n′；
    其中存下数据的那次拆做过的、至多 n + max(r, p) 件计数的工作重做一遍（两次拆到头一次被拒绝为止一模一样）。
    之后是一次合并，不计数，工作与这次重拆放进的表项、记下的项成正比，
    另加找出这条 fact 记下的各项（没有按记下它的那条 fact 建索引时，要扫一遍被上限拦下的工作的表）。
    块里再用一条外层封顶的 fact，并进来的随块结束丢掉，下一个块里再用又要付一次。
    存下的数据留不住无界的东西：每条封顶的 fact 存一个引用，指的是不可变的值，与现在的数据共用没有改过的部分；
    多占的只是之后被换掉的部分，它们都是这个上下文里后来的拆做出来的，所以不超过这个上下文里做过的工作，上下文结束或那条 fact 不再封顶时随之释放。
    一条 fact 的工作被后来的 fact 做完了它仍记着封顶时（模型里有封顶的序列约 4%），引用一直留着，再用一次是一整次拆、什么也不添。
  - **没有模型覆盖到的，交评审**：块里再用一条外层封顶的 fact（存着的是外层的数据，并进的是块里的上下文，块结束时丢掉块里加的）；带 mask 的条目；
    两次之间 theory 变了；补强与补充激活；真的 selector Simpset。
    （此前这里还列着"一张表里只数一次"的数法；第四轮复审在这种数法下跑了，4A.3。）
  - 2026-11-23 的做法（接着做记在它名下的每一项）、它的缺陷、小组怎样找到现在的做法，这 36 行经过 2026-11-24 搬到了第 7 节
    （那里"2026-11-23 的'封顶的 fact 调大上限后再用时，接着做记在它名下的每一项'"一条；第四轮复审报告 C5）。
    这条规矩取代第 2.1 节"用户调大上限之后，同一条命题要在新的上下文里才拆得更深"一句。
    作者 2026-11-22 13:21 对那个例子的两句，结果上仍然成立：「对，note z2 = z：什么都不做」「对，把选项调到 200 后 note z3 = z：做第 101 到 150 条」
    （没调大，再提不做事；调大了，再提时在存下的数据上照新上限重拆一遍，头一次做过的计数的工作重做一遍，并回来之后多出的是头一次没做的那些）。
- 一条后来的 fact 用它自己的新计数，可以做完早先一条 fact 的计数满了之后留下的工作，不必等调大上限：它碰到那些表项时照上面接着做。
- 内部调用有它自己的集合与自己的这张表，调用结束就丢。外层上下文里记成封顶的，在里面照样跳过；
  内部调用进来时没有被上限拦下的工作，所以外层被上限拦下的工作在里面不接着做，也不被改动。
  外层上下文的表项在里面照这次调用自己放的一样碰到、记名：
  这次调用的后一条前提碰到它时，接着做前一条前提记在它名下的工作。
  【2026-11-27：对 simp 的本地假设，这一句改了：同一次 simp 里，被上限拦下的工作后一条前提碰到时不接着做
  （concept B 定；作者同日 04:06 UTC：「交给你自决了。准许写入计划」；`CONCEPT_FACT_ENTRY_PLAN.md` 4.2）。
  simp 的本地假设怎样进表（一条命题的条目里各条前提的定理并存，mask 原样）也在那里，
  本节与第 2.1、4A.3、4A.4 节讲 simp 那一路的集合、mask 的句子以它为准。】
  这次调用自己的一条前提被集合跳过时，不碰任何表项。
  【concept B 定，2026-11-26，代码评审 5 的 X5；作者 2026-11-26 11:30:43 UTC 准许写入。
  此前的写法与改的理由，在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条】
- 存多久：嵌套的上下文继承集合与这张表（连同"记在谁的名下"）并可以改；块结束时丢掉块里加的与改的。
  这些都不进 theory 数据。
  每一项被上限拦下的工作的 mask 照 4A.5"三样照同一条规矩"的 mask 一条（2026-11-26 改）：
  一条被上限拦下的关系 fact 记在好几条表项的名下，这些表项的 mask 可以不同，它取的是被拒绝的那个节点的 mask。
- 不设上限的各处（4A.3 的表第三行）：没有东西会被上限拦下或封顶。
  在那里一个节点碰到外层上下文里记着被上限拦下的工作的表项时，把那些工作一直做到完。
  判断宿主前提的那一处（表的第四行，上限是固定的 50）：计数满了就不再做；
  被拦下的照平常的规矩记在它自己的临时上下文里，后面的条件碰到表项时接着做（2026-11-24 改，4A.3"判断宿主前提的上限"）；
  它的上下文从 theory 另建，里面没有外层的表项可碰。
- **不变式**（它收窄第 2.2 节"在 intro table 里的条目，它自己的 concept 的激活一定做过"）：
  - 不带前提的表项都做过自己的激活，整张列表。
  - 不带前提的表项里，有后续工作的激活结果都得到了后续工作。两种除外：
    欠着后续工作的激活结果，它缺的恰好是它的后续工作；没有通过检查的激活结果，它照 4A.1 进表而不拆、不做补充激活。
  - 每一项被上限拦下的工作，都记在每一条走到过它的链上、它上面的每条 concept fact 的名下。
    所以一条命题被记成拆完了的时候，这次拆里它下面没有被上限拦下的工作。
    再用后的合并，以及补强换了 concept 的命题（4A.4"记着的命题再来时"），
    可以留下记成没有封顶、而表项名下记着别的 fact 的工作的命题；
    所以查集合时看它的表项名下有没有东西（4A.4"记着的命题再来时"；2026-11-24 加，第四轮复审报告 C1；补强的那一半 2026-11-26 加，第五轮复审报告 E4）。
  - 在 theory 里登记、导入、声明实例时放进 theory 的不带前提的条目也满足第二条：靠的是第 2.2 节"导出什么"2026-11-23 定的那条线。
    带前提的表项不在这两条里：运行时的节点不带前提，碰不到它们（第 2.2 节"不是永久的"一条）。
- 进表时的查重本身不变：表项的格式不变；"不重复放"不变；"不再激活"仍对每条表项都成立，只是多了上面的接着做。

### 4A.6 selector Simpset 化简时收进来的前提

底稿 3.6；第一轮报告 3.6 讲得最全。作者 17:14 接受了它（原话在下面）；怎样做是团队的设计。
- selector Simpset 的入口函数在它交回的上下文里立一个标记（一个只表示"正在 selector Simpset 里"的标记，与 4A.1 记录的标记无关）。标记在的时候，concept 的处理器（B 区文件 7.1）：
  - 收到的前提是 concept fact 的：只补强（至多两条），放进 simplifier 的本地 intro table，带 mask；
  - 别的前提：什么都不做；
  - 不起任何一次拆，不激活，不用 extraction rule，不接着做任何被上限拦下的工作。
- 这管到 selector Simpset 收进来的每一条前提，不只是结构项里面的：把它当 tactic 用在目标上时目标的 `⟹` 前提（C 区 5.6）也在内；
  改写导入的副本、改写 xOF 的结果时收进来的前提（那种改写若收前提）也在内。
- 这样放进去的条目只活在 simplifier 的本地作用域里，调用结束就丢。所以 4A.5 的不变式在调用之外仍成立。
- 没有标记时（用户的 `simp`），处理器照第 8 节第 13 项与 B 区文件 7.1：在收进来的前提上起一次拆。那是内部调用（4A.3）。
- 所以没有一次拆跑在 selector Simpset 的一次调用里面，也没有一次拆跑在另一次拆里面。停机的证明靠这一点（4A.7）。
- 它在这一处偏离三项已定的事，作者 17:14 接受：「接受selector Simpset 化简时收进来的前提，只放进表，不拆、不激活」。三项是：
  - 2026-11-21 14:18、14:20 的"有 extraction rule 对得上的前提交给标准的 assumption destruction"（第 8 节第 13 项）；
  - 2026-11-18 02:50 对"simp 的本地假设登记时做不做 assumption destruction"的「1. 赞同拆」（B 区文件 7.1）；
  - 2026-11-21 15:27 的"每条进表的路都在进表时激活"（第 2.2 节）。
- 丢的例子：`group (G.sub {y. group (K.sub H) ⟶ y ∈ carrier (group_hom.G (id_hom K))})`。
  结构项里面的前提 `group (K.sub H)` 不再被拆，项内部拿不到 `concept K`。

### 4A.7 为什么会停

【团队在纸面上的证明，底稿 4.4 的 8.1。concept B 读过，没有独立核对；第五轮的三个攻击者都没有找到不停机的例子。
2026-11-23 的评审逐步核过它对 03:17 的写法成立，并说它提的各项改法都保得住它，理由是没有一项会在计数未满时造出被上限拦下的工作（评审报告第 4 节 A）；
照那些改法重写之后的 4A.5，复审（`wf_3d08a189-59b`）又核了一次：判停机成立，是论证的（复审报告第 4 节 A）；
2026-11-23 11:13 之后照复审改的文字与"拆实例项也数"没有人再核过；
2026-11-23 下午补：第三轮复审核了这些，判停机成立，仍是论证的（第三轮复审报告第 4 节 A）；
2026-11-24 补：第四轮复审核了它之后新写的"三样照同一条规矩"与再用的新规矩，判停机成立，仍是论证的（第四轮复审报告第 4 节 A）】
- **结论**：每一次拆都有限。运行时、不设上限的各处、判断宿主前提时都是；接着做也算在内，封顶的 fact 调大上限后再用也是。
- **证明不用**：上限的数值；进表时的查重；"拆过的不再拆"；走过第一阶段的命题的集合；4A.1 的 (b) 与"同类别"的条件；第二遍；规则的先后；
  被上限拦下的工作带着的记录，以及它记在谁的名下。
  所以上限不管停不停。作者 15:28 问：「如果第一类不计入限制的话，会停机吗？」；照这个证明，会。
  **但"会停"不等于"做得完"**：这份证明不给出实际的界，4A.3"为什么两遍都计数"的例子要约 10^41 步。
  有上限的各处，计数的工作至多 n + max(r, p) 件，走到的节点数至多与 (n + r + p + s)·(r + p + A·(1 + p)) 成正比
  （4A.3"为什么两遍都计数"，论证的；2026-11-24 照第四轮复审报告第 4 节 E 改，此前这里的一句说不计数的工作"对每条 concept fact 至多是一张激活列表那么多"，不对）。
  不设上限的各处没有界（4A.3"已知的代价"，作者定了保持）。
- **要点**：
  - 一次拆里接着做的工作只有有限件：计数没满时没有东西被拒绝，接着做的只能是这次拆开始时已经记着的各项，每项至多一次；计数满了就不再开始接着做。
  - 假如一次拆走到无限多个节点：每个节点的孩子有限，所以有一条无限长的链（König 引理），它的尾巴上不再有接着做。
  - 尾巴上用规则的步子有限：同一个关系的 label tree 排成的无限序列里，迟早有一条比更早的一条变大（Kruskal 的树定理）；
    至多一条变大的被放行，再变大的被 (a) 拦住。
  - 最后一次用规则之后，剩下的要查的步子都记在 concept fact 那一部分的记录里，同样的道理说明它们有限。矛盾。
- **用到的前提**：
  - 每条规则恰好一个前提，匹配有唯一解；规则、子句、列表里的条、合取支都有限；补强至多给两条（第 4 节、第 2.3、2.5 节）。
    【2026-11-27：规则可以有不止一个前提了（`CONCEPT_FACT_ENTRY_PLAN.md` 3.4）；拿来匹配的仍只是第一个，匹配仍有唯一解。
    这一节的论证在新形状下还成不成立，没有重新核过。】
  - 一次拆里，激活只从不是激活结果的节点出发，补充激活除外；激活结果从不拆开合取。
  - 拆的过程中不声明新东西，所以 label 与键只有有限个。
  - 一个参数的类别、去掉视图常量之后是什么，都只由命题决定（单调性靠它）。
  - selector Simpset 的每次最外层的调用一定结束，要么交回完整的结果，要么交回输入。
    这靠步数上限（B 区文件 7.1"selector Simpset 的一次调用有步数上限"）；它还要求两步之间跑的 ML 代码自己会结束。数步数的功能做出来之前这一条没有核过。
  - 没有一次拆跑在 selector Simpset 的一次调用里面或另一次拆里面。照 4A.6 才成立；B 区文件 7.1 原来的写法下不成立。
  - 检查是单调的（4A.1）。
- 封顶的 fact 调大上限后再用，只发生在 fact 自己再进来的时候。它是在存下的数据上又一次平常的拆（4A.5），上面的论证管着它；之后是一次有限的合并。
  所以也有限（论证的，修复小组的报告 4.1；第四轮复审报告第 4 节 A 判停机成立）。
  （2026-11-23 的做法是接着做那时记在它名下的各项，每项至多一次；2026-11-24 改了。）

### 4A.8 丢什么，没有核到什么

- **检查让用户丢的**（第四轮报告第 7、10 节，第一轮报告第 9 节）：
  - 一条链上同一个关系里的第二次变大：同一个关系里构造套构造，如 `group (G.centralizer (G.normaliser H))`。把中间那条 fact 陈述出来就有。
    其中一步换了关系的组合留着，如 `group (G.normaliser (G.centralizer H))`。
  - 一条链上跨关系的第三次套构造（来源有三个不同的参数组）。
  - 最后一次用规则之后，同一种的 concept fact 第二次变大。没有已知的自然的例子。
  - selector Simpset 收进来的前提不拆、不激活（4A.6）。
  - 一条命题只在先到的链上拆。先到的链上它没有通过检查、后到的链上本可通过时，要等后到的那条链真的走到它。
  - 定义 concept 时算激活列表：没有通过检查的节点下面的东西永久不在那张列表里。补救是把它写成一条 header 假设。
  - 分开陈述的几条 fact 之间，结果可以随陈述的先后变（进表时的查重、集合、计数记在谁头上）。
- **上限让用户丢的**（只在运行时）：
  - 一条 fact 的计数到了上限之后的工作：规则步（两遍里都是），拆实例项，激活结果的后续工作。它们记着（4A.5）。
    补上的时机有两个：调大上限后那条 fact 自己再进来，从存下的数据照新的上限重拆一遍（2026-11-24 起；此前是接着做）；
    或一条后来的 fact 走到名下记着这些工作的那条 concept fact，接着做（计数记在后来的那条上）。
  - **调大上限并把每条 fact 再用一遍之后，仍可能比不设上限时少**，只经下面这一条渠道【复审报告 C6；此前这里写的"不是永久丢了"说得太满】：
    - **先后的渠道**：哪条 fact 先碰到一个表项，决定那个表项下面的工作照谁的记录做。陈述的先后能改变它（"检查让用户丢的"末条），上限也能改变它：
      上限让一条 fact 提前停下，于是另一条 fact 先把某个表项放进了表。内部调用里几条前提之间同样有它（4A.1"放到一边的"一条末尾）。
    - 量级（复审修好之后的两个模型）：13,000 个序列里 26 或 27 个比不设上限时少，都出自这条渠道；这 27 个在某种陈述的先后下不设上限时也少。
      没有一例卡住，没有一例计数未满而封顶，封顶过的单条 fact 再用一次之后没有一条变少。
      【**2026-11-23 下午更正：最后半句不对，"只经这一条渠道"也要写宽。**第三轮复审（C1）与修复小组在别的随机种子上跑出了反例：单独一条封顶过的 fact 再用一次也会变少
      （调到不设上限再用一次，与全新的不设上限的拆比：基本的随机世界里 21,179 条里 6 条，嵌套的那一类里 17,709 条里 273 条）。先后的渠道不只在几条 fact 之间：
      它是"哪个节点先把一条表项放进表、或先拆一条命题"，一条 fact 自己被上限打断之后再接着做，里面的先后也变了。
      原因与例子在第 7 节"2026-11-23 的'封顶的 fact 调大上限后再用时，接着做记在它名下的每一项'"一条（2026-11-24 从 4A.5 搬去），
      现行的改法在 4A.5"封顶的 fact 调大上限后再用"。】
      【2026-11-24：再用改成从存下的数据重拆之后（4A.5），单独一条 fact 不再有这种丢失；剩下的只在几条 fact 之间，
      量级写在 4A.5 那一条"几条 fact 之间不再往前修"，合并之后还剩的三种也写在那里（第三种 2026-11-26 加）。
      后来的 fact 碰到表项时的接着做没有变，所以先后的渠道在几条 fact 之间仍在。】
  - 默认上限 300 拦得到的，量过的只有评审造的那个压力例子（4A.3"为什么两遍都计数"末条）：176 条 concept fact 里少 23 条，结构项套两层到四层的都有（2026-11-23 更正，第三轮复审报告 C3；此前这里写的"少 5 条，都是结构项套了四层的"是旧数法下的）。
  - 较严的检查在不设上限时拿得到、而在上限下拿不到的 fact：两遍都计数时第一遍也会被拦，所以有这种情形（4A.3"已知的代价"的例二）。
  - 内部调用里：第二遍整个不做，外层被上限拦下的工作不接着做。块里做的，出块就丢。
- **不设上限的各处让用户付的**：4A.1 的检查拦不住的规则集在那里跑不完，命令卡住而没有消息（4A.3"已知的代价"）。
- **不是丢、是开销**（Python 模型的数）：
  - 放宽的检查下，`sub group H G` 在子群库里给 34 条 concept fact；较严的检查是 9 条。
  - 量过的几个 header 上，激活列表是较严的检查的 1 到 4.1 倍（`sub group` 8 变 33，`subring` 9 变 34，`submodule` 30 变 64）；每次激活都要付。
  - 分层的规则集（几个关系排成一串，每个关系有 b 条构造规则通到下一个）上按 b 的平方长：4 个关系各 10 条构造，111 条 concept fact；较严的检查是 11 条。
- **模拟器查过的**（设计的第五轮的裁判写的模拟器，3000 个随机的陈述序列；它模拟的是"两遍都计数"、被拦下的规则步丢掉、调大上限后从头重拆的写法）：
  - 没有工作卡住；
  - 调大上限后再用一次，没有一条 fact 仍然封顶（1552 次里 0 次）；
  - 733 次从头重拆里 721 次与一次不设上限的新拆结果完全相同。不同的 12 次里只追查了结果更少的那 1 次，它出自"只在先到的链上拆"；另外 11 次没有追查。
- **2026-11-23 的评审跑过的**（评审报告第 9 节；都是在"第一遍不计数"之下跑的 Python 模型，concept B 没有重跑）：
  - "被上限拦下的那一步记下来、以后从那里接着做"：在带着真的检查（记录、标记、来源）的模拟器上 13,000 个随机序列，没有工作卡住；
    调大上限后再用一次，没有一条 fact 仍然封顶（6,884 次里 0 次）；封顶过的单条 fact 3,100 条里 3,099 条与一次全新的拆相同，另一条更多。
  - 03:17 的写法照最直接的读法：同样的 13,000 个序列里，1,524 个在调大上限并把每条 fact 再用一遍之后比全新的拆少；
    215 条 fact 丢了工作而没有记成封顶；封顶过的单条 fact 再用一次之后，2,628 条里 921 条仍比全新的拆少。
  - 内部调用里结果随前提的先后变，改用较严的检查后不变：只有辩护方的一个两条前提的模型，没有随机测试。
- **2026-11-23 的复审跑过的**（复审 `wf_3d08a189-59b`，复审报告第 3、8 节；两遍都计数之下的 Python 模型，裁判重跑了大半，concept B 没有重跑）：
  - 05:44 的写法有三处缺陷，都跑了出来：原来的 (a)（计数未满而封顶、卡住、丢东西）；接着做的各项共用一张表（丢了不留痕迹）；同一条关系 fact 两次被拦并成一项。
  - 照复审的改法（就是 4A.4、4A.5 2026-11-23 11:13 时写的）修好之后，在两个模型里：没有一例卡住，没有一例计数未满而封顶，封顶过的单条 fact 再用一次之后没有一条变少；
    仍比不设上限时少的只有上面"先后的渠道"那 26 或 27 个序列。
    （"封顶过的单条 fact 再用一次之后没有一条变少"只对复审用的那几个种子成立，见上面"上限让用户丢的"里 2026-11-23 下午的更正。）
- **2026-11-23 的第三轮复审与修复小组跑过的**（`wf_04e45150-42d` 与 `wf_6cbdb29c-ddb`；都是 Python 模型，两个裁判各重跑了大半，concept B 没有重跑）：
  - 封顶过的单条 fact 调到不设上限再用一次会变少（上面的更正）。有封顶的序列（一至四条陈述）调大到不设上限、每条再用一遍之后变少的，
    在三类随机世界里是 26,365 个里 47 个、13,655 个里 11 个、21,785 个里 508 个；其中 42、8、164 个在同样几条陈述换个先后、不设上限时也少（修复小组的报告 2.3）。
  - 到头一次被拒绝为止，有上限的拆与不设上限的拆一模一样（33,537 次里 33,537 次）。
  - "拆实例项也数、计数满了就不拆"：最大的例子在 300 处得 153 条；原先不数时拦不住的两种形状都停在上限处（4A.3）。
  - 实例项没有拆的那一样，每次被拒绝各是一项时，没有丢了东西而又不是先后的渠道造成的序列；并成一项时有（4A.5"三样照同一条规矩"）。
  - 小组提的改法"从头一次拆之前存下的数据重拆"：单条 fact 上每一次都与全新的拆相同；有封顶的序列调大到不设上限后还剩 2、0、29 个变少的；
    调大得仍不够（从 n 到 2n）时比全新的拆少的是 10% 至 11%，比 2026-11-23 的写法（4% 至 5%）多。
    作者 2026-11-24 03:21 UTC 同意采用，现在是现行的规矩（4A.5）。
  - 第三轮复审与修复小组都没有覆盖的：补强与补充激活；内部调用；块与 mask；"一张表里只数一次"的数法；Isabelle 里的任何行为。
  - 【2026-11-24 维护】本小节与 4A.4 里三处写的"两个模型里没有一例计数未满而封顶"，其中"计数未满而封顶"这一项第二轮只有一个模型量过（第三轮复审报告第 4 节 G）；
    第三轮复审的 C1 辩护方在那个模型里量到 57,255 次里 0 次。结论不变。
    （4A.4 那一处 2026-11-24 改写，已不说"两个模型"。）
  - "导出什么"那条线（第 2.2 节）：复审判成立，是论证的，没有跑。
- **2026-11-24 的第四轮复审跑过的**（`wf_77bd3dca-fa7`，第四轮复审报告第 2、3、8 节；三名评审各写了一个照文字做的 Python 模型，裁判重跑了一部分，concept B 没有重跑）：
  - 再用的规矩本身成立：照"一张表里只在头一次出现时数"，单条封顶的 fact 调大上限再用，与在存下的数据上照新上限全新地拆一遍逐条相同
    （三个模型都是；基本的、扩展的、嵌套的三类随机世界里各是 20,943、11,098、17,605 条封顶的 fact，全部相同；
    这是照当时的数法，照 4A.3"只在头一次出现时数"现在取的读法是 20,728、10,985、17,513 条，同样全部相同，第五轮复审）；
    没有卡住的；几条 fact 之间剩下的与修复小组量的一样（2、0、29）。
  - 2026-11-24 03:2x 写的"再并进现在的上下文"六条有缺陷（它的 C1、C2），都跑出来了：约 4% 至 6% 的合并把一条命题记成拆完、而别的 fact 的工作还记在它的表项名下；
    调到两倍上限的 24,697 次合并里 504 次出现文字说不会有的第二项欠着的激活结果；只加新项丢了名下的一例少 28 条。改法写在 4A.5、4A.4。
  - 改法各自跑过：查集合时看表项名下、不补记，之后，不是再用的不设上限的后来的陈述走到的表项名下不再记着东西，比率不变
    （那次的测试跳过了封顶的进来的 fact，陈述它们是再用；第五轮复审量了再用，见 4A.5"几条 fact 之间不再往前修"）；
    去掉进来的 fact 的名下，20,000 例无一不同；每项带上记下它的那条 fact、并上名下，后来的陈述 31,019 次里 54 次不同、都是更多
    （最后一组是辩护方跑的，裁判没有重跑）。
  - 判断宿主前提处"不记"与平常的规矩的比较，是一名评审的代理模型（几条陈述放在一个新的上下文里，没有 `C \<S>` 的搜索），数在 4A.3。
  - 它没有覆盖的：Isabelle 里的任何行为；补强、补充激活；块与 mask；theory 数据；真的 selector Simpset；默认上限 300 下的比率。
  - **改成的文字合在一起没有人跑过**：第四轮复审的评审与辩护方的模型里各项改法是开关，下一轮复审要把它们一起打开跑，并加一条"不跳过集合里的条目"的第四条测试
    （修复小组的后来陈述的测试跳过了集合里的每一条，所以没有看到 C1）。
    【2026-11-25：第五轮复审把它们一起打开跑了，见下一条。】
- **2026-11-25 的第五轮复审跑过的**（`wf_919ddbe7-884`，第五轮复审报告第 2 节、第 5 节 B；三名评审各自从第四轮的一个模拟器起、把各项改法一起打开，
  合并照现在的六条各写了一份，共三份独立的实现；裁判重跑了主要的数，concept B 没有重跑）：
  - 机制在每一次运行里都对：没有卡住的（有封顶的序列 25,892、13,478、21,580 个）；
    调到不设上限、每条 fact 再用一遍之后没有一条仍然封顶；没有一例计数未满而封顶（约 146 万次拆，再用的重拆在内）。
  - 单条封顶的 fact 再用，与在存下的数据上全新地拆一遍相同：20,728、10,985、17,513 条，全部相同；从 n 调到 2n 也是。
  - 几条 fact 的序列：调到不设上限、每条再用一遍之后比全新的拆少的是 2、0、29 个；
    从 n 调到 2n 比全新的上限 2n 的拆少的是 10.3%、10.1%、11.6%，几乎都是仍有封顶的。与此前的数相同。
  - 第 4 条测试，对不是再用的后来的陈述：走到的表项名下一条不剩（基本的随机世界 607,904 个表项，嵌套的 1,186,565 个；集合里的条目不跳过）。
    **对再用不成立**：有东西记在自己表项名下的封顶的进来的 concept fact，不设上限地再用之后，
    约 7% 至 23% 自己的表项名下仍留着别的 fact 的工作；
    再陈述一次每一例都清掉。这是设计如此，不是缺陷，测试的文字因此改了（下面"实现时要做的测试"第 4 条）。
  - 去掉"查集合时看表项名下"之后，集合里记成没有封顶的 165 个条目全都留着工作，别的 41,228 个条目里没有一个；
    序列的比率只变动一例（647 对 646）。所以不陈述集合里的条目的测试看不出这处退化。
  - 把"记下它的那条 fact"放进一项的身份（第五轮复审报告 E2），连同别的改法一起跑过：
    单条再用仍精确（10,375 条里 10,375 条），比率不变，没有卡住的，没有计数未满而封顶的；
    后来的陈述得到的条目从不比改之前少，35,130 次里 8 次更多；调到两倍上限之后表里的项约多 8%。
    不记在任何表项名下的项留与不留，量出的结果全同。
  - 照 4A.4"记着的命题再来时"第二条再走的那一次会以封顶结束：嵌套的随机世界里 107 次有 7 次（裁判重跑的；E3 的辩护方量的是 422 次有 20 次）。
    存下"这次拆之前的数据"是各个模拟器本来的做法（4A.5"存什么"）。
  - 只在纸面上推过、没有模型的：补强换了 concept 的命题的"它的表项"（4A.4"记着的命题再来时"开头一段；辩护方有一个手造的模型，裁判读了没有重跑）。
  - 它没有覆盖的：补强、补充激活；既有实例项又激活的 concept fact；内部调用；块与 mask（含嵌套的块里的再用）；theory 数据与导出的那条线；
    判断宿主前提（上限 50 与它的搜索）；真的 selector Simpset；默认上限 300 下的随机世界；
    4A.3"默认值 300 时的情形"的九个例子在再用之下；存下数据与再用之间 theory 变了；Isabelle 里的任何行为。
  - **2026-11-26 照它改成的文字没有人跑过**；它说照它给的句子改、再由一名独立的校对对着报告核过，就不必再来一轮带模拟的复审。
    2026-11-26 作者定的"规则成批地用"（4A.3；一批是一条关系 fact 上全部适用的规则，他 05:43:13 UTC 确认了这个读法）
    就是它与此前各轮的模拟器一直跑的做法，不需要另跑。
- **只在纸面上核过、没有被任何运行覆盖的**（复审报告第 8 节列的；没有拆完的第二、三种原因与集合里的合取支，复审的模型是覆盖了的）：
  - 补强与补充激活这两种后续工作；
  - 内部调用连着外层上下文、块与 mask、不设上限的各处碰到外层上下文、导出的那条线。
- **没有人模拟过的，交下一轮复审**：
  - 【2026-11-23 下午：下面头两条第三轮复审跑过了（上面"第三轮复审与修复小组跑过的"）。现在没有人跑过的是：4A.5"三样照同一条规矩"一块的文字；
    4A.3"一条 concept fact 在一张表里只在头一次出现时数"；判断宿主前提的上限 50；修复小组的改法若被采用，它写成文字之后的样子。】
  - 【2026-11-24：上一条列的四样第四轮复审都核了（上面"第四轮复审跑过的"）。现在没有人跑过的是照它改成的文字合在一起的样子。】
  - 【2026-11-25：第五轮复审把照第四轮复审改成的文字合在一起跑了，合并照文字各写了三份（上面"第五轮复审跑过的"）；
    2026-11-26 照它改成的文字没有人跑过，见那一条末尾。下面"4A.5 现在的文字本身"一条随之过时。】
  - "把一个实例项拆开得到的东西也数"（4A.3）与随它加的"实例项没有拆的 concept fact"（4A.5）：复审之后才定的。
  - 4A.5 现在的文字本身：复审跑的是它提的改法在模型里的样子，不是这几段文字。
  - 4A.3 表后"attribute 在 local theory 的各个 level 上的作用"靠的两件 Isabelle 的事：2026-11-24 约 03:45 UTC 探了，两件都成立（结果在那一条末尾）；没有测的几种 target 列在那里。
  - 复审接受了的三处：封顶的定义（4A.4）、不补记集合（4A.5）；原来 (a) 里的那一处随 (a) 删掉而没有了。
    【2026-11-24：封顶的定义改成了"第一种原因对它成立"，与复审接受的那个在一次拆里等价（4A.4）；
    "不补记"2026-11-24 03:2x 一度被合并的第 5 条改掉，第四轮复审查出毛病后改了回来，现在是现行的（4A.5"再并进现在的上下文"第 5 条）。】
- **实现时要做的测试**（设计的第五轮的裁判的建议；2026-11-23 照复审报告第 6 节第 8 项改成能判对错的四条，2026-11-24 加第五条；
  2026-11-26 照第五轮复审报告 E1、E5 重写第 2、4 条，排成编号的列表）：把模拟器的检查做成对真实代码的随机测试，下面五条都能判对错。
  1. 没有工作卡住。
  2. 调到不设上限、照原来的先后把每条陈述再提一遍之后，没有一条 fact 仍然封顶。
     （写"调到不设上限"的理由，第五轮复审的裁判：调到两倍上限时多数序列里仍有封顶的 fact，基本的随机世界里 13,016 个序列有 9,196 个。）
  3. 没有一条 fact 在计数未满时封顶。
  4. 一条不设上限的后来的陈述，不是封顶的 fact 的再用，走到一个表项之后，那个表项名下不再记着东西。
     - 陈述的命题包括集合里记成没有封顶的那些，不跳过它们；而且要在有 fact 再用过之后测。
     - 模型里，集合里记成没有封顶、表项名下却记着东西的命题只在再用的合并之后才有；
       补强换了 concept 时，不再用也会有（4A.4"记着的命题再来时"第二条）。
     - 只跳过集合里的条目、或只在再用之前测的，看不到第四轮复审报告 C1 的那种缺陷。
     - 封顶的 fact 再陈述一次是再用：重拆只走它存下的数据的私有副本，
       合并不动现在的表项名下别的 fact 记着的工作（4A.5"几条 fact 之间不再往前修"），所以这一条不判再用。
     - 被再用的是 concept fact 时，判的是再用之后再陈述它一次（那一次照 4A.4"记着的命题再来时"第二条走）。
  5. 单独一条封顶过的 fact 调大上限再用一次，得到的与在它存下的那份数据上照新上限全新地拆一遍相同
     （2026-11-24 加，修复小组的报告 4.1：它由比率变成了对错的判据）。

  与"一次不设上限的新拆"的比较不作对错的判据：要求的是"不比它少，先后的渠道除外"，作为量出来的比率连同追查过的样例来报。
  几条 fact 的序列与全新的拆的比较仍只作量出来的比率。

### 4A.9 本节用到的作者的决定（原话都在导出文件里）

- 02:58：声明时的四样限制撤掉（「是的上面四样撤掉」；四样列在第 4 节"声明时的检查"一块开头，其中没有"结论比前提小"那一项，4A.1）。
  03:05、03:08、03:23：记录每条路各带一份；被剪掉的直接丢弃；头是常量或固定变量。04:29：按"concept 常量加结构项的头"这一对。
- 04:31 想只限制用户的规则（「换句话说我们上面的条件只用来限制 user extraction rule 的作用」）；17:14 接受检查也管不用规则的步子。
- 08:28：「可以适当多剪掉一点不直觉的奇怪的反常的 cases」；13:23：「现在我们有宽度限制了，我感觉不用过分剪枝也够？」。
- 10:02：BFS 的激活数目上限、默认 100、记下做到哪里、再加进表时接着做。10:34：与线一（沿路的记录）结合，改成 BFS。
- 13:21：数什么「你可以自决」；"做满就封顶"「对」；「不用出 warning」；「建议分别算？」；在哪里接着做「这里你可以自主设计的」；
  不设上限的各处「按你建议来」；超 1000 条报错「别」；只给没想到的计数。
- 14:16：「都撤掉，只留 100 个的宽度限制」。15:19：「确认上限停下工作时完全不出 warning」。
  16:15：「赞同第一遍不计数，第二遍和激活结果的后续工作计数，100 封顶」（2026-11-23 05:27 被他自己改掉，见下）。
- 17:14 逐项：检查也管不用规则的步子；selector Simpset 收进来的前提只放进表；被剪掉的关系 fact 不计数；"对称规则"的报错去掉；
  激活结果成了实例项接着拆「相信你」；补充激活放下一轮「好」；选项名；「可以把停机方案写进计划」。
- 2026-11-23（时刻是 UTC）：
  - 04:11：「1,2 是算法相关的对吗？若是，我全部交给你跟 the agent team 去自主决策」（第 2 件是放到一边的 fact 的次序，4A.2；第 1 件里算法的那一半）。
  - 04:19：「只在讨论 intro table 的话，我可以接受你的建议。这里我交给你去自主决定了」（在 theory 里登记时导出什么，第 2.2 节）。
  - 04:31：「好」，引的是"所以我仍建议不加，标记也不做"（声明时不加"结论比前提小"的检查，bypass 标记不做，4A.1）。
  - 05:27：「赞同 两遍都计数」「我建议的默认值是 300」（4A.3）。
  - 05:31：他打的字是 `两遍都计数、默认 300」连同评审里归我定的那八条改法，可以写进计划`（照抄 concept B 的问句，"我"指 concept B，本节开头）；对"写完送复审、复审时用评审留下的模拟器跑"：「好」。
  - 12:11（在 concept A1 的会话里）：判断宿主前提那一处的上限固定成 30，「定」；14:35：「那里的 limit 我原本说的是 30，现在也建议调整到 50」（4A.3"判断宿主前提的上限"）。
  - 14:35：接着做出来的东西绑不绑名字，「不绑定」。15:17、15:19：extraction rule 的段名去掉（第 4 节"段名"）。
    16:14、16:23：assumption destruction 一个名字都不绑，`concept_implications` 没有了，实例上下文里的短名也不绑（第 2.1 节"不起名"）。
  - 16:45：「请写计划并维护，proof read，如有需要启动方案评审」。这是下午这一批的写入许可：不起名与去掉段名；判断宿主前提的上限 50；第三轮复审归 concept B 定的几处；
    B 区文件里步数上限"固定规则的改写不计步"。最后这一条 concept B 16:43 UTC 曾说要他先说同意，他这句没有提它；concept B 读作四批都准许写，
    那一条本身的状态是他还没有明说同意（B 区文件 7.1）。【2026-11-24 03:22 UTC 他明说了：「"不计步"这一条同意」。】
  - 2026-11-24 03:20：撤回他 2026-11-23 15:13 的"……不计入 the step limit"（「我撤回我之前说的话，整个激活策略还是按照之前的设计走」；第 2.1 节"不起名"一块）。
  - 2026-11-24 03:21：「赞同你的建议」——封顶的 fact 调大上限后再用，改成从它头一次拆之前存下的上下文数据重拆一遍再并进来；几条 fact 之间不再往前修。
    连同两处意思的改变：调大上限是"照新的上限从头拆一遍得到的"；再用这一处不再「从 frontier 上继续」（4A.5"封顶的 fact 调大上限后再用"）。
    他听到的是这条做法的大意、它的代价、它不如旧做法的一处与几条 fact 之间剩下的量级；并进现在的上下文的六条细则他没有看到过。
  - 2026-11-24 08:37：「之后再 动手代码评审其余九条改法，动手第四轮方案评审的七条改法」。
    七条是 concept B 06:27 UTC 向他逐条讲的第四轮复审的意见与改法（第四轮复审的裁判判定没有一条要他定）：
    再用的做法对单条 fact 成立、并回来的细则有缺陷并修了；计数取"只有头一次出现可以数"；判断宿主前提处后一条条件会做完前一条欠着的；两处代价；界的措辞；旧句的清理。
    改成的句子本身（4A.3 至 4A.5 里 2026-11-24 标着"第四轮复审报告"的各处）他没有看到过。
  - 2026-11-26 04:43:04：「建议走我提出的成批作用规则，可接受改计数逻辑；可接受超出上限一些」（4A.3"计数到了上限之后"）。
    他 04:30:44 的问句：「不能成批次地作用规则，把一组可作用规则的作用视作原子的吗？」；04:46:52：「可以把它写进专题文件第 4A 节」。
    "一批是一条 fact 上全部适用的规则，不是一整层"是 concept B 的读法：04:44 UTC 报了他，05:07 UTC 又列进请他确认的清单；
    他 05:43:13 UTC：「你读对了」。
    所以他定的就是本节原有的做法；他是听了 concept B 04:31 UTC 一句不对的话（"现在会停在两条规则之间"）才定的，
    他 04:31、04:43 听到的超出量（"超出上限 1""减一""计数到 301"）也不对；两处 05:22、05:47 UTC 向他更正了（4A.3 那一块）。
  - 2026-11-26 05:43:13，同一条消息里另三句（答的是 concept B 05:07 UTC 那张清单的第 2、3、4 件）：
    「与测试、文档相关的，在不改变需求、设计、与我的决策的前提下，你可以自决」（问的是 `concept_extraction_limit` 的文档改不改字）；
    「这个交给你自主决策了」（`concept_extraction_trace` 的消息用哪条通道，4A.10）；
    「可以只印 proposition，如果有 position 的话也记录一下并打印」（trace 里一条规则怎样印；归 B 区文件）。
  - 2026-11-26 11:30:43：「2. 准许」。准许的是把代码评审 5 查出的两处措辞写进本节：
    4A.5 讲 mask 的三句，4A.4、4A.5 讲内部调用的三句（两处都是 concept B 写的细则；修订记录 2026-11-26 11:32 UTC 一条）。
- **concept B 照授权定的**（13:21「你可以自决」「这里你可以自主设计的」、13:23「交给你自主设计好了」、14:16「这边你可以自主设计」）。他没有逐项表态。
  向他讲过大意的（15:17 汇报第四轮、16:30 汇报第五轮时，以及 2026-11-23 04:02、04:48 UTC；各条写着是哪一次）：
  - 检查拿什么比、许变大一次，取"三个不同的参数组不通过、两个放到一边"这一档。另两档：较严的，有四种推导永久拿不到；更宽的，激活列表是 5 到 7 倍。
  - 一步数什么：规则的产出与得到后续工作的激活结果各数 1，列表里的条不数。
  - 被上限拦下的工作记下来，那条 concept fact 再被陈述或被别的 fact 拆到时接着做；接着做的计数记在碰到它的那条 fact 上。
  - 调大上限后在同一个上下文里从头重拆（15:17 讲的；2026-11-23 04:48 UTC 向他讲了改成"从被拦下的那一步接着做"，4A.5）。
  - 内部调用只走第一遍。
  - 判断宿主前提时不看外层上下文运行时的表（4A.3 表后"判断宿主前提用的上下文"一条）。
  - 放到一边的 fact 等到第一遍的各轮都做完才拆（2026-11-23 04:02 UTC 补报，他 04:11 交给 concept B，4A.2）。
  - 评审之后的八条改法（2026-11-23 04:48 UTC 各讲了一两句，他 05:31 UTC 准许写入）：被拦下的那一步记下来接着做；放到一边的 fact 第二遍接着拆时数 1；
    内部调用直接用较严的检查；一个表项还欠不欠在一次拆结束时一起判；登记不带前提的 fact 时导出什么；attribute 在 local theory 的各个 level 上的作用；
    证明里登记的不带前提的 fact 在证明的上下文里拆；更正"几千条"那几句。
    其中"一个表项还欠不欠在一次拆结束时一起判"复审之后删掉了（4A.5）。
  - 复审之后的改法（2026-11-23 08:2x UTC 讲了三处缺陷的改法与几句更正，他 11:12 UTC 准许写入）：删掉原来的 (a)；接着做的每一项各起一张"拆过的命题"的表；
    每一次被拦各是一项；一次拆结束时几件事的先后；拆出来的关系 fact 不查集合；"先后的渠道"写宽；测试改成四条。
  - 他 2026-11-23 定的与交给 concept B 的：不设上限的各处保持并写明（10:01「赞同保持，并在计划里写明」）；
    拆实例项计不计数（09:59「这个我交给你自主设计了」，concept B 定成照规则的产出数，11:1x UTC 向他讲了、他准许写入）。
    他问过、2026-11-23 没有定的：向用户怎样讲这个上限（10:28 他的问句，4A.3）；
    2026-11-24 03:40 UTC 他批了那段文档（B 区文件 10.1"2026-11-24 批的四样"）。
  - 第三轮复审之后的改法（2026-11-23 13:42 UTC 报复审时讲了，15:40、16:43 UTC 列进要写的几批，他 16:45 UTC 准许写入）：
    一条 concept fact 在一张"拆过的命题"的表里只在头一次出现时数；300 时的数更正成 153 条；三样被上限拦下的工作合成一条规矩（4A.5"三样照同一条规矩"，17:41 UTC 写的；其中各项细节他没有看到过）。
  - "八条"之外写那八条时一并定的几处（算哪一遍、在哪一轮、声明实例时不多导出、怎样读出条目、三处边角的取法），06:52 UTC 逐条列给了他，他 07:07 UTC：「"八条"之外我写的时候一并定的几处，我没有异议」。

  没有向他讲过的：
  （下面个别条里写着"讲了"的，是 2026-11-24 06:27 UTC 只讲了大意，句子本身他没有看到。）
  - attribute 在 local theory 的各个 level 上的探针结果带来的两处后果（4A.3 表后那一条末尾，2026-11-24 约 03:45 UTC 探的）：
    stock 的 locale 里没有 interpretation 时，`[concept_intro]` 的声明不生效，到 interpretation 才登记；块里写 `thm foo [concept_intro]` 什么都不做。
    （头一处 2026-11-24 13:49 UTC 列进了给他的清单，标的是"只是告诉你"；他没有表态。）
  - 一个节点不通过检查时不出 warning（4A.3；他定的是上限停下工作时不出）。
  - 被上限拦下的工作记在谁的名下、碰到表项时的细则（4A.5）；集合的各处细则（4A.4）。
    （这里原来还列着"封顶的 fact 调大上限后再用时不绑名字"：2026-11-23 13:42 UTC 报第三轮复审时向他讲了，他 14:35 答「不绑定」，16:14 起整个不起名。）
  - 接着做出来的东西算哪一遍、被上限拦下的关系 fact 在哪一轮接着做（4A.2）。
  - 一项被上限拦下的工作的 mask 随记下它的那条 fact（4A.5）。
    （这里原来还列着"被上限拦下的工作记在进来的 fact 名下时存在哪里"：那个名下 2026-11-24 去掉了，理由在第 7 节"第 4A.4、4A.5 节各次改写的状态与经过"一条。）
  - 每一项被上限拦下的工作带着"记下它的那条 fact"；合并怎样用它；查集合时看表项名下（4A.5、4A.4；2026-11-24 照第四轮复审改的）。
  - 判断宿主前提那一处（上限 50）的两处细节（4A.3"判断宿主前提的上限"）：
    被上限拦下的工作在这次判断自己的临时上下文里照平常的规矩记、接着做（2026-11-24 改，此前是不记；改这一处 concept B 06:27 UTC 向他讲了一句）；
    它照 4A.2 两遍都走、用放宽的检查（这一处他没有听过）。
    数什么、每条条件各算、不可配置、到了就停不出 warning，concept A1 在他 12:11 UTC 说「定」之前向他报过（转告的，原话在它的转录里，concept B 只核了他那一句）。
  - "只在头一次出现时数"也管得到后续工作的激活结果（4A.3，concept B 的读法）。
    两种读法里取"只有头一次出现可以数"，2026-11-24 06:27 UTC 向他讲了。
  - "实例项没有拆的 concept fact"这一样被上限拦下的工作怎样记（4A.5）；接着做的各项按被记下的先后做（4A.5）。
  - 声明实例时，实例的上下文有假设的只导出激活出的 fact、不多导出（第 2.4 节末条）。他 04:12 UTC 听到的是声明实例时"同样"多导出，04:48 UTC 只讲了登记的那一半。
  - 不带前提的 fact 登记时怎样读出这次拆放进去的条目（第 2.2 节"不带前提的 fact 怎样算"）。
  - 上面各条里，算哪一遍、在哪一轮、声明实例时不多导出、怎样读出条目这四条 06:52 UTC 列给了他，他没有异议（上面）；其余各条他没有看到过。
    "实例项没有拆的 concept fact"的大意（计数满了时先不拆、记下来以后接着拆，记法同欠着后续工作的激活结果）08:20、09:59 UTC 向他讲过，细则没有讲。
    （2026-11-23 下午：细则改成照被上限拦下的关系 fact，每一次被拒绝各是一项，不再照欠着后续工作的激活结果；4A.5"三样照同一条规矩"，第三轮复审报告 C2。）
    复审之后的改法里，"测试改成四条"没有向他讲过。
  - 2026-11-26 照第五轮复审改的各处（它的裁判判定没有一条要他定，本节开头"2026-11-26 又改过两处"列着）：
    一项的身份多一样记下它的那条 fact，不记在任何表项名下的项不留；测试第 2、4 条的重写；存下的数据是"这次拆之前的"；
    一条记着的 concept fact 的"它的表项"怎样算；4A.4、4A.5 的描述并成一份。
    裁判请 concept B 用平常的话告诉他三件（第五轮复审报告第 6 节），还没有讲：
    - 调大上限后把一条封顶的 fact 再陈述一次，对这条 fact 自己，得到的正是照新上限全新地拆一遍得到的（他 2026-11-24 听到的、已批的文档写的就是这个）。
      别的 fact 留在它的表项名下的工作，这一次陈述不做；下一次陈述它、或那些 fact 再陈述时做
      （属于他 2026-11-24 03:21 同意的"几条 fact 之间不再往前修"；模型里这样的再用有 7% 至 23% 留着东西）。
    - 两条 fact 在同一处被上限拒绝，现在记成两项被上限拦下的工作：存的项约多 8%，免掉一种少见的丢失。
    - 写代码时要过的测试改得更严了，好看得出第四轮复审那处主要改法的退化。

### 4A.10 没有定的，与还没有写的

- 【2026-11-23 定了，写在第 2.2 节"导出什么"】在 theory 里登记时与声明实例时，激活结果的后续工作得到的东西导不导出。
  - 作者 2026-11-23 04:19 UTC：「只在讨论 intro table 的话，我可以接受你的建议。这里我交给你去自主决定了」。
    concept B 照评审报告第 5 节取的线：不带前提的条目，导出这次拆放进临时 intro table 的全部；带前提的照原来。
  - 来由留在这里备查：激活结果在化简改变了头时接着拆（4A.2）是 2026-11-22 才定的，而登记与声明实例时导出什么写于激活结果不拆的时候。
    不导出的后果，用第 2.2 节的 `zp`（字段 `A` 的值是 `G0.sub H0`，X 有假设 `group (X.A \<S>)`）：
    `lemma [concept_intro]: "X zp"` 在 theory 里登记，表里有 `X zp` 与激活结果 `group (G0.sub H0)`。
    之后证明里 `assume "X zp"`：碰到一模一样的表项，不再激活；`group (G0.sub H0)` 没有记成欠着的，没有人把它拆开，`group G0` 拿不到。
    没有那条登记、直接 `assume "X zp"` 时却拿得到。
- 【2026-11-24 办了：探针做了，取第一种，结果写在 4A.3 表后那一条末尾】在 local theory 里或块里登记时，attribute 在各个 level 的上下文上各作用一次（`Q03_review_round5.md` 裁定 A 查出的）。
- 【2026-11-24 03:41 UTC 批了文案与名字；通道没有定】trace 的文案（`concept_extraction_trace` 印什么）。
  作者：「批准 T1-T7 / 但需要一个 configuration option `concept_extraction_trace` 被打开时才 warn 否则正常情况下没有任何报警」。
  七种消息 T1 至 T7 逐字在 B 区文件 10.1"2026-11-24 批的四样"；配置项的名字随之定了；它关着时一条都不出。
  没有定的：用 tracing 还是 warning 通道印（2026-11-24 13:49 UTC 列进了要他定的清单）；T7 单数版的后半句是 concept B 照单数补的，等他批。
  T3 至 T7 讲的是 4A.5 的机制；2026-11-24 照第四轮复审改的各处没有改变这几种消息说的事（concept B 的判断，复审时请核）。
  【2026-11-25：第五轮复审逐条核了，成立（它的第 5 节 G）。一项的身份改了之后，T6 会把两条 fact 的相同的两项数成两件，与实际接着做的相符。
  2026-11-26 05:07 UTC 通道与 T7 的后半句又列给了他，concept B 建议用 warning 通道。】
  【2026-11-26 05:43:13 UTC 通道定了：他说「这个交给你自主决策了」，concept B 定用 warning 通道（照他批的时候写的"被打开时才 warn"）。
  T7 单数版的后半句仍等他批。】
  【2026-11-26 06:47:22 UTC 他批了 T7 单数版的后半句（「14. 批准」）。
  同日 07:47 UTC：七种消息的代码写了（`contrib/concept/concept_intro_table.ML`，用 warning 通道），连同本节的遍历一起在代码评审里。
  T1、T2 里文案没有写到的三种情形由 concept B 定了取法，列在 B 区文件 7.1"签名：三个文件"的 2026-11-26 07:47 UTC 状态所指的 brief 里，评审之后报他。】
  （此前这里写的是：文案没有写，草稿在底稿 3.13，名字是设计的团队拟的、作者没有批。）
- 【不归本文件】解析 notation 时在项上拆的那一遍有没有上限、按什么数：归 notation 的会话定。
- 【2026-11-23 定了】bypass 标记不做，声明时不加"结论比前提小"的检查（4A.1；作者 04:31 UTC：「好」）。
- 【2026-11-23 办了：复审 `wf_3d08a189-59b` 06:40 至 08:1x UTC，它查出的已改进 4A.3 至 4A.8】原来这里写的是：4A.8"没有被攻击过、也没有模拟过的"各条要送复审。复审时用评审留下的模拟器（带着真的检查的那一个，评审报告第 7 节第 1 项给了路径）跑"两遍都计数"配 4A.5 的写法。
- 【2026-11-23 办了】向作者报告 4A.9"没有向他讲过的"几条：06:52 UTC 列给了他；不设上限的各处他 10:01 UTC 定了保持。
- 【要送下一轮复审】4A.4、4A.5 现在的文字与"拆实例项也数"（4A.8"没有人模拟过的"）。复审留下的两个模拟器可作起点（复审报告第 6 节开头给了路径）。
  【2026-11-23 下午：第三轮复审 `wf_04e45150-42d` 做了这一轮。它之后新写、还没有人核的：4A.5"三样照同一条规矩"；4A.3"一张表里只在头一次出现时数"；判断宿主前提的上限 50。
  这一轮等作者定了下一条再起。】
- 【2026-11-24 03:21 UTC 定了，写进了 4A.5】封顶的 fact 调大上限后再用会比全新的拆少（4A.5 那一条）：取修复小组的改法"从头一次拆之前存下的数据重拆"，几条 fact 之间不再往前修
  （作者：「赞同你的建议」）。此前这里写的是：取不取修复小组的改法"从头一次拆之前存下的数据重拆"，几条 fact 之间修到哪一档。
  现在没有人跑过、要交评审的：4A.5 那一条 2026-11-24 新写的文字；4A.5"三样照同一条规矩"；4A.3"一张表里只在头一次出现时数"；判断宿主前提的上限 50。
  【2026-11-24：第四轮复审 `wf_77bd3dca-fa7`（03:26 起，约 06:25 至 06:30 UTC 结束；它的报告写的是约 06:30）核了这四样，七条意见都归 concept B，改进了 4A.3 至 4A.5（4A.8"第四轮复审跑过的"）。】
- 【要送复审，带着模拟】2026-11-24 照第四轮复审改成的文字，头四件改了设计：
  查集合时看表项名下与合并不补记（C1）；每一项带着记下它的那条 fact、合并的第 2、4 条（C2）；去掉进来的 fact 的名下、"封顶"的新定义（C6）；判断宿主前提处照平常的规矩记（C3）。
  第四轮复审的评审与辩护方的模型里这些都是开关（第四轮复审报告第 6 节给了路径），下一轮复审要一起打开跑，并加"不跳过集合里的条目"的第四条测试。
  计数的那一句（C4）、界的措辞（C7）、旧句的清理（C5）可以在纸面上核。
  【2026-11-25 办了：第五轮复审 `wf_919ddbe7-884` 一起打开跑了，加了那条测试（4A.8"第五轮复审跑过的"）；它要的五处修补 2026-11-26 写了。】
- 【2026-11-26 办了：校对核过、它查出的 21 处小问题也改了，修订记录最后一条】2026-11-26 照第五轮复审写的五处修补（本节开头"2026-11-26 又改过两处"列着），
  尤其是 4A.4、4A.5 并成一份时有没有改了意思。裁判说核过之后第 4A 节作为写代码的规格被接受，这五处不必再来一轮带模拟的复审。
- 【不需要另起一轮】2026-11-26 作者定的"规则成批地用"（4A.3"计数到了上限之后"）：照 concept B 的读法它就是本节原有的做法，
  各轮的模拟器一直是这样跑的。"一批是一条关系 fact 上全部适用的规则"这个读法他 05:43:13 UTC 确认了（「你读对了」）。
  （2026-11-26 05:07 至 05:20 UTC 之间这里写过"要送第六轮复审，带着模拟""各个模拟器都是一条规则一步"，不对，05:20 UTC 改了。）
- 【2026-11-26 05:43:13 UTC 他交给 concept B 定】向用户讲 `concept_extraction_limit` 的已批文档（B 区文件 10.1）开头是"The maximal number of inference steps"；
  计数本来就可以超出上限几条，加不加一句。concept B 05:07 UTC 给了他一个改法；
  他说「与测试、文档相关的，在不改变需求、设计、与我的决策的前提下，你可以自决」。concept B 定加一句，文字写进 B 区文件 10.1 时定。
- 【2026-11-24 03:20 UTC 定了：不改】进来的 fact 自己的实例项拆出的各部分要不要不计数。他 2026-11-23 15:13 UTC 提过「……不计入 the step limit 这样它们始终会被激活？」；
  2026-11-24 03:20 UTC：「我撤回我之前说的话，整个激活策略还是按照之前的设计走」。照 4A.3 仍是数的（第 2.1 节"不起名"一块"起因与经过"末尾）。
- 【不再需要】他 2026-11-23 14:35 UTC 随"计数不超过 50 才起名"提的「且 the limit 最小 50，若比 50 小则取 50」：是为起名稳定提的，不起名之后没有对象，没有写进 4A.3；
  这是 concept B 的读法，报告时向他说。
- 【没有写】第三轮复审报告第 6 节第 8 项：4A.3"已知的代价"里不设上限的各处做不完的形状，还要添上"实例的字段是别的实例项、靠 selector 化简交回来"的那一种在不带前提的登记时的情形，或写明那里列的只是例子。
- 【2026-11-24 写了】4A.7 与 4A.3 里界的措辞，连同 4A.5"代价"里再用一次的代价：照第四轮复审报告第 4 节 E 的句子。

## 5. 实例上下文

以 `context group.sub begin … end` 为例，`sub` 是 `group` 体内的实例。
它和 concept 的块是同一串事：fix 变量、假设一条 fact、让一条 fact 走标准的 assumption destruction（最后一步是激活）、接上查找链、打开 `global_form`。
不同在于假设的那条与走 assumption destruction 的那条不是同一条，后者由前者推出（第 1 项）。
作者 16:11 问：「此外 `context group.sub` 是否也是同样的处理？是否就统一了？」；concept B 16:14 答是并给了下面的说法，作者没有再回应。

1. **至多假设一条：`concept (\<S>.sub H)`；名字 `sub_axiom` 绑的是由它推出的 `group (\<S>.sub H)`**【已定】。
   固定的变量不变：`for` 的变量，体内实例再加宿主 `\<S>`。
   - **假设不假设，看实例有没有条件**【concept C 2026-11-23 定，并转告 concept B 写在这里。
     作者 2026-11-23 04:13:02 UTC 在 concept C 的会话里：「建议 run an Opus agent team 检查会不会有问题，若验证通过则准许你自决」（原话 concept B 在那个会话的转录里核过）；
     concept C 说它的核查小组 `wf_05f96e85-445` 带修正通过（concept B 没有核），规则是带上修正之后的。
     写入这里的许可：作者 2026-11-23 05:31 UTC：「始终信任 concept A B C D」「可以写进计划」。分册第 1 节 assumes 一条由 concept C 先写明】：
     - 记 `t` 为实例项（不定义自己常量的成员是它所接成员的 `a.P 参数`）。
       上下文取实例存着的那条从 `concept t` 到 `D t` 的定理：有自己常量的是 `x.of_concept`（第 2.5 节），不定义常量的成员是它自己的 fact。
     - 这条定理带前提 `concept t`、而 `t` 的隐藏字段是字面的 `True` 时：用类型层的 `concept_holds` 当场消掉前提，上下文什么都不假设。
       `concept_holds` 现在不在类型层的接口里，要 concept A1 把它放进去（concept C 的核查小组的修正；分册第 1 节）：
       截断等式带不带条件、`rewrites` 等式带不带前提、成员的 fact 带不带前提与这里，四处用同一个判断才不会走样。
     - 这条定理带前提、隐藏字段不是 `True` 时：照本项假设 `concept t`（不经钩子，下面"实现"一点），用它消掉前提。
     - 这条定理本来就不带前提时：什么都不假设。
     - 三种情形下得到的 `D t` 都绑在第 2 项那个名字上（不带 tag），由钩子去拆（下面"实现"一点）。
     - "隐藏字段是字面的 `True`"看的是字面，不是证不证得出：`if p: "prime (37::nat)"` 证得出，仍算有条件。
       隐藏字段里放的是：没有任何条件时 `True`；只有一条条件时就是那条条件本身；否则是各条条件的合取，次序是宿主的谓词、`名字: "项"` 带来的条件、`if` 子句。
       所以体内实例的隐藏字段从不是 `True`。
       【2026-11-23 补，concept C 定并转告，C 区 5.2】宿主的谓词只在宿主前提判为推不出时才在隐藏字段里；判为推得出时没有它，那时实例一定有用户写的条件，隐藏字段仍不是 `True`。
       【出处：concept C 的核查小组的修正，concept C 转告。小组指出 A 区文件 4.1 与类型层的计划现在写的不是这样，要类型层写明；concept B 没有核那两份文件】
     - **照这条规则，变了的是这几种实例**：
       - 带参数而没有任何条件的全局实例，如 `concept_instance int_mod: ring … for n`。
         此前 `context int_mod` 假设 `concept (int_mod n)`，块里的 lemma 导出时带一条恒成立的前提；
         现在什么都不假设，`int_mod_axiom : ring (int_mod n)`，lemma 导出不带前提。
         family 里有自己常量、带参数、没有自己条件的成员（如 `int_mod.ring n`）也是全局实例，同这一种。
       - 唯一的条件就是字面的 `True` 的实例（`if c: "True"`）：算没有条件，此前假设、现在不假设。不为它另设检查（分册第 1 节）。
       - 别的各种实例与此前相同（第 4 项列着不假设的各种）。
     - 没有假设时，下面"实现"一点里讲假设的那一句不出现；绑名字的那一次 note 照旧由钩子去拆。
   - 只假设实例自己的一条、不另假设宿主的 fact。
     作者 2026-11-18 10:44：「我建议：删除“实例上下文要假设宿主的 group \<S>”，三种打开方式无论哪种都是对 group.sub 进行 destruction 走标准的 assumption destruction」；
     2026-11-19 08:34：「1. 确认」。
     它取代作者 2026-11-12"实例 fact 不作 assumption、假设宿主的 fact 加各条 `if` 子句"的裁定（分册第 1 节）。
   - 假设的是 `concept (…)`、绑的是 `group (…)`。作者 2026-11-21 05:35：「建议在块中最初假设的就是 concept (\<S>.sub H)，但绑定的是 group (\<S>.sub H)
     这样是否导出的 lemmas 就自动被补强了？」；concept B 答是并赞同。
   - 【concept B 2026-11-21 05:37 向作者讲的做法，没有试过；实现归 concept C】块假设 `concept (\<S>.sub H)`；接上实例存着的那条 `concept (实例项) ⟹ group (实例项)`（第 2.5 节）
     得到 `group (\<S>.sub H)`，把它绑在 `sub_axiom` 上；交给 assumption destruction 的就是这一条，拆、激活都照下面各项（2026-11-23 起不起名，第 3 项）。
   - 【实现，归 concept C；concept C 2026-11-30 16:25:06 UTC 提，concept B1 16:30:43 UTC 同意，
     写在 `CONCEPT_FACT_ENTRY_PLAN.md` 1.3 与 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节】
     走 assumption destruction 的只是绑在 `sub_axiom` 上的那一条 `group (\<S>.sub H)`。
     假设的 `concept (\<S>.sub H)` 不被钩子当作进来的 fact 拆一遍，免得同一个结构先照 `concept (…)` 拆一遍、再照 `group (…)` 走一遍
     （这一点最初是评审 `wf_2cb5c098-160` 查出的）：它用 `Assumption.add_assumes` 放进上下文，钩子见不到它。
     绑 `sub_axiom` 的那一次 note 照 concept 的块里 `C_axiom` 的做法：不带 tag，只在这一次 note 前后把选项 `auto_concept_extraction` 置开再复原，由钩子去拆
     （钩子放过带 tag 的定理，所以这一条不能带；选项默认关着，所以要置开）。
     concept 的块同样：它假设的 `C \<S>` 就是走 assumption destruction 的那一条，经钩子进来（第 3 节）。
2. **`sub_axiom` 这个名字**【已定】。
   - **一般的规则：名字是实例名的最后一节加 `_axiom`**
     【已定，作者 2026-11-24 04:59:37 UTC，在 concept C 的会话里：「实例上下文里的 _axioms 要随块里的改名改成 _axiom」；
     原话 concept B 在那个会话的转录里核过。concept C 转告，分册第 1 节由它先改；2026-11-24 05:04 UTC 写入这里】。
   - 例：`context group.sub` 里是 `sub_axiom`；`context sub.group` 与 `context int.group` 里是 `group_axiom`；`context int.comm_monoid` 里是 `comm_monoid_axiom`。
   - 它是本地的名字，不带前缀。
   - 经过：作者 2026-11-19 08:34：「5. 赞同 sub_axioms」；
     2026-11-23 04:05:58 UTC 在 concept C 的会话里定了一般的规则：「1. 同意 实例名最后一节加 _axioms」（原话 concept B 在那个会话的转录里核过）。
     concept 的块那一条 2026-11-23 由 `C_axioms` 改名 `C_axiom`（第 3 节）；这里 2026-11-24 随它改。记录文件 `CONCEPT_DEFINING_CONTEXT_LOG.md` 的修订记录里讲旧事的地方仍写 `sub_axioms`，那是当时的名字。
3. **拆出的部分不起名**【已定，作者 2026-11-23 16:23 UTC：「确认 实例上下文里的短名也不绑」；第 2.1 节"不起名"】。
   - 实例上下文里不再有拆出的本地 fact `ambient`、`closed`。拆出的 concept fact 照旧进 intro table、照旧激活；不是 concept fact 的条件不留在上下文里。
   - 短名照查找链读（第 8 项）：块里写 `closed` 取到的是全局的 `group.sub.closed`，前提是 `concept (group.sub ?S ?H)`。
     要不带前提的本地形式，写 `closed[of_concept _]`，与 concept 的块里 `assoc` 的规矩一致
     （`_` 在实例上下文里指这个实例的结构项、用上下文的假设：这是 concept B 16:1x UTC 向作者列这一项时带的写法；concept E 已照此写进 E 区文件 5.3）。
     【他后来说了 `_`：2026-12-02 05:27:09 UTC 在会话 concept C 里「赞同，`_` 也先查登记表」，05:27:47 UTC 要求 `[of_concept]` 不带参数与 `[of_concept _]` 同义（C 区计划）。】
   - 宿主的 fact 同理：`ambient` 取到 `group.sub.ambient`，本地形式 `ambient[of_concept _]`；`concept_fact` 证 `group \<S>` 不需要它，表里有。
   - 下面"拆一个实例项得到的各部分的先后"仍然成立，它管拆的次序；其中讲哪条绑上名字的话作废。
   - 分册第 1 节由 concept C 同日照此写了。
   下面到本项末尾是 2026-11-23 16:23 之前的规矩，留作经过。**拆出的部分起不带前缀的本地名字**【已定】：宿主的 fact 叫 `ambient`，`if` 子句叫 `closed`、`conj`，
   concept 形状的子句 `foo` 往下是 `foo.closed`、`foo.ambient`。作者 2026-11-19 08:34：「2. 好」。
   这是实例上下文与 concept 的块不同的一处：别的调用处拆出的名字带来源的名字作前缀（`s.ambient`）。
   拆出的某条 fact，它的命题前面已经走过第一阶段时，不再起名【已定，作者 2026-11-21 09:33，第 2.1 节"去重"】。
   例：`context group.quotient` 里（子句 `normal: "group (\<S>.normal N)"`），宿主的 `ambient : group \<S>` 先到；
   `normal` 拆出的宿主也是 `group \<S>`，所以没有 `normal.ambient`，要用就写 `ambient`。
   - **拆一个实例项得到的各部分的先后**【2026-11-23 写明；先后是 concept C 定并转告的（C 区 5.2），此前本文件只对 extraction rule 写了"按规则声明的先后"】：
     照这个实例的 destruction lemma 声明的先后。`ambient` 永远有，声明时排第一，然后是各条条件，照写的先后。
   - 所以用户自己把宿主写成一条条件时（`if g: "group \<S>"`），`ambient` 与 `g` 两条陈述相同，`ambient` 先到：
     实例上下文里绑上名字的是 `ambient`，`g` 因这次拆里拆过而被跳过、不起名。全局的 `C.x.g` 仍在，写全名拿得到。
     （concept C 2026-11-23 请 concept B 确认这一点，concept B 确认。）
4. **什么都不假设的实例上下文**【已定】：没有东西可假设，由 setup 把定理 `D t` 绑在第 2 项那个名字上、交给 assumption destruction。
   最初定的是全局不带参数的实例（`context int.group`，定理 `group int.group`，绑在 `group_axiom` 上，当时叫 `group_axioms`）：作者 2026-11-19 08:34：「3. 好」。这是与 concept 的块不同的另一处。
   2026-11-23 起它是第 1 项"假设不假设，看实例有没有条件"里不假设的那两支，共这几种：
   - 既没有参数也没有条件的全局实例：`context int.group`。
   - 带参数而没有任何条件的全局实例：`context int_mod`，绑 `int_mod_axiom : ring (int_mod n)`（2026-11-23 起；此前它照第 1 项假设）。
   - family 里不定义自己常量的成员，它所接的成员没有条件：`context int.comm_monoid`，绑 `comm_monoid_axiom`；它的 fact 本来就不带前提。
   - 归第 1 项、要假设的：只有条件没有参数的全局实例（如 `concept_instance f: field … if p: "prime (37::nat)"`），它的 `context f` 不固定变量，
     假设 `concept f`、绑 `f_axiom : field f`，lemma 导出成 `concept f ⟹ …`
     （2026-11-22 维护时照 concept C 的转告写在本项下；它在作者 2026-11-22 06:59 UTC 给它的授权下定的，C 区文件 5.6 与 11.2）。
   - family 里不定义自己常量的成员（如 `int.comm_monoid`、带参数的 `frac.field`）也可以 `context a.D`：固定这个成员自己的 `for` 变量；
     它的 fact 带前提 `concept (a.P 参数)` 时照第 1 项（隐藏字段不是 `True` 就假设这条前提），不带前提时照本项。
     名字以 `a.D` 为前缀。声明时做激活用的那个临时上下文就是它。
   - 不在 family 里的全局实例的上下文（`context int_mod`、`context f`）的查找链：自己的 qualifier，后面接所声明 concept 的查找链，如 `[int_mod, ring, …]`
     【作者 2026-11-12 07:47:03 UTC 在会话 concept D 里看过 `context int.group` 的链 `[int.group, group, monoid, …]`，答「没错，全局实例也可打开」；concept C 2026-12-12 照此实现】。
5. **导出用 stock 的**【已定】：至多一条假设。有假设时 stock 的导出直接给出单条前提 `concept (group.sub ?S ?H) ⟹ …`，与 destruction lemma 的前提一致；
   没有假设时（第 4 项）lemma 导出不带前提。
   块里证的 lemma 不论证明用的是 `sub_axiom` 还是 `closed[of_concept _]`（2026-11-23 之前是拆出的本地 fact `closed`），导出时消去的都是块真正的假设。
   任何关于这个结构的 concept fact 都能用 xOF 填这条前提；普通的 `OF` 拿 `group (G.sub H)` 去填对不上，destruction lemma 也是如此。
   公共文件第 9 节专门的导出规则、分册第 1 节"实例项级别比宿主深一层"的例外都删去。作者 2026-11-19 08:34：「4. 好」。
6. **宿主**【concept B 16:14 的说法，作者没有回应】：宿主的 `group \<S>` 就是从 `sub_axiom` 拆出来的一条 concept fact（2026-11-23 起没有名字，此前叫 `ambient`），和别的拆出的 concept fact 一样进 intro table、照常激活。
   此前写的"为宿主打开 group 的 defining context"（作者 2026-11-19 11:33：「不是只为宿主这样做吗？实例其本身是走 assumption destruction 的啊」）随那个机制退役而不再需要；
   它当时管的两件事里，放 fact 的一半由上一句取代，查找链与 `global_form` 的一半见第 8 项。
7. **notation**【照第 6.2 节的已定规则】：实例项 `\<S>.sub H` 深度 0，宿主 `\<S>` 深度 1。所以 `x * y` 指实例的运算，宿主的写 `x *⇘\<S>⇙ y`。
8. **查找链不变**【已定，作者 2026-11-12，分册第 1 节"名字"一条】：实例上下文的查找链是 `[group.sub, group, monoid, …]`，
   实例自己的 qualifier 在前，后面是宿主的链；另外打开 `global_form`（concept B 16:14 的说法）。
   短名先按上下文自己的 fact 读，再按查找链试。
   【2026-11-23：上下文里不再有拆出的本地 fact（第 3 项），所以块里的 `closed` 照查找链落到全局的 `group.sub.closed`，前提是 `concept (group.sub ?S ?H)`；
   此前这里写的是"块里的 `closed` 首先是第 3 项拆出的本地 fact，它导出后的全局形式就是 `group.sub.closed`"。】
   group 自己若有同名的 fact，仍要写 `group.closed`。
   【concept B 定，2026-11-22：作者 2026-11-22 13:07 UTC 把这一件留给 concept B（「这些我也相信你能自己解决好，如有需要可以 run Opus agent team 来专题讨论」）；
   取的是 concept C 的小组的建议】family 里不定义自己常量的成员的上下文（第 4 项），如 `context int.comm_monoid`，查找链是 `[int.comm_monoid, int.monoid, comm_monoid, monoid, …]`：
   这个成员自己的 qualifier 在前，后面是同一个结构项上、concept 是它祖先的那些成员，再接所声明 concept 的查找链。
   有自己常量的成员是自己的 qualifier 接所声明 concept 的查找链，如 `context int.group` 是 `[int.group, group, monoid, …]`。
   【2026-12-05 改读法，作者在会话 concept C 里 07:44:37 UTC：「赞同做法1」（做法 1 就是下面这句）；他否掉了用匹配比较结构项的做法：07:42:46 UTC
   「我以为 name binding 只是我们之前在 name space 中做的 default qualifiers 等，是只限于 name space 的，你这里怎么把这么复杂的计算也搞进来了？至于吗？」；
   concept C 经 concept B1 转来，本会话在 concept C 的转录里核过原话】"同一个结构项上"读作：结构项头上是同一个常量的那些成员，
   即被接着的成员 `a.P` 自己，与不定义常量、接着 `a.P` 的别的成员，照每个成员接着的是谁读出来，不比较结构项。
   接受的后果：声明在 `a.P` 的不同类型上的成员也算进来，所以短名可能找到一条用不上的引理
   （`p.comm_monoid` 写 `for x :: int`、`p.acm` 写 `for x :: 'a` 时，`context p.acm` 里的 `foo` 是 `p.comm_monoid.foo`），用它的证明会失败。
   详细的写法在 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节与 C 区计划 5.6（concept C 写的）。

## 6. notation

【2026-12-03，会话 concept D（本节归它）：本节不再是现行设计，只留作当时讨论的记录，不照它施工。
现行的在 D 区文件 `CONCEPT_D_NOTATION_PLAN.md`（2026-12-03 全文改写）与 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`。与下文不同的要点：
- 6.1 的并表（D 区文件 6.3.2、6.3.3、6.16）：第 1、2 种来源（major parent、整条直接说 `\<S>` 的假设）之间不排先后，意思不同的条目都留着、用到时报歧义；
  "先并的赢"只在视图、说别的结构的假设、体内的 import 之间用；第 5 种来源（destruction 得到的 fact）没有了，header 里写在合取里面的 `C K` 也不算；
  X 自己的声明按 key 顶替拿到的条目，但 X 不拥有类型（refinement）时只能新增 key；6.3 的"优化"（key 已在表里的直接不加）对前两种来源不能做。
- 6.2：语句里、证明里，notation 的来源只有写出来的标记与所在块的结构；没有标记的假设不是来源，带下标的写法不查 intro table、不看 fact（D 区文件 6.3.7；`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 第 1、4 节）。
- 6.3：并表撞 key 不打 warning 照旧；名字也有带结构的写法 `carrier⇘K⇙`（D 区文件 6.4）。】

每个 concept 的 static notation table 仍在定义时算好。作者 15:43：
「然后每个 concept 的 annotation table 还是提前计算好的。具体的计算细则我记得有很多问题没有敲定，请你列出来讨论」。
（作者说的 annotation table 就是 static notation table。）

### 6.1 static notation table 的并表顺序【已定】

作者 16:11：
「在顺序上，我建议在定义 a concept 时，其 annotation table 中最优先的是 the major parent 然后是 assumptions 中直接描述 \<S> 的，然后是视图，然后是其余的 assumptions。你觉得如何？
由于 assumptions 会被 destruct，因此在计算这个静态表时，也要考虑来自 destruction 的记号，但其优先度很低：
the major parent 继承而来的，assumptions 中直接描述 \<S> 的，视图 这三者的 depth 都可认为是 0，
于是 depth 大于 0 的 assumptions 中蕴含的那些 concept facts 的记号是优先度最低的。
对了，在计算这些 annotation table 时，激活列表所用的去重机制也可以用来优化」。
它取代作者 06:16 提的顺序（major parents、assumptions、视图、自己的）。

concept B 16:14 的读法，作者 16:24：「确认」（16:21 的那一版消息里已有这句「确认」）。例：X 的 major parent 是 group，另有 `cm: "comm_monoid \<S>"`、视图 `ord`、假设 `q: "\<S>.quotient N"`。
并表的先后如下，先并的赢：

| 次序 | 来源 | 例子里并的是 |
|---|---|---|
| 1 | major parent | group 的表 |
| 2 | 直接说 `\<S>` 的假设 | comm_monoid 的表 |
| 3 | 视图 | order 的符号，复合上 `X.ord \<S>` |
| 4 | 其余的假设，按写出来的结构 | group 的表，复合上 `\<S>.quotient N` |
| 5 | 假设经 destruction 得到的 concept fact | group 的表，复合上 `\<S>.normal N` |

**每种来源并什么**【已定，作者 2026-11-21 05:37 在会话 concept D 里（转录 `f5beceb2-9619-4f63-a018-de3b65273f48.jsonl`，concept B 核过）】：
第 2 种符号和名字都并（同第 1 种）；第 4、5 种只并符号（同第 3 种）。
会话 concept D 问的是「你同意"第 2 种符号和名字都并，第 4、5 种只并符号"吗？」，作者引着后半句答：「赞同你的建议」。
它向作者讲的理由：后两种若并名字，`carrier` 会有 `'a set` 与 `'a set set` 两条，`x ∈ carrier` 定不下 `x` 的类型。
并进来的符号的一个后果：X 的表里 `⊗` 有 `\<S>` 的与 `\<S>.quotient N` 的两条、type pattern 不同，并表的先后管不到它们；
于是在 `X G` 的上下文里，类型没被别处定下的 `x ⊗ y` 从一个候选变成两个候选、报歧义（类型定不下来时报错是 D 区 6.4 已定的）。
作者接受这个后果、规则不变【已定，作者 2026-11-21 05:40 在会话 concept D 里：「赞同 (a)」，(a) 是"接受这个后果，规则不变，用户写 `x ∈ carrier` 或标类型"；
会话 concept D 转告，concept B 没有核它的转录】。

随这个读法一起确认的三处：
- 第 4、5 两种来源是分开的：写出来的结构先于拆出来的，拆出来的之间按深度。
- X 自己的字段、definition、notation 仍然按 key 覆盖全部（D 区 6.3 现在的规则）。
- 深度不存进表里，只靠并表的先后实现。后代并 X 的表时整张都算 major parent 那一种来源。

**去重用在这里**（作者上面最后一句）。concept B 16:14 的说明，作者没有单独回应：
例如 `[monoid \<S>, group \<S>]` 只并 group 的表；group 覆盖了 monoid 的某个 key 时，胜出的是 group 的版本（当时还说"也不会多打一条冲突的 warning"；2026-11-21 10:41 起并表撞 key 的 warning 本来就都不打，第 6.3 节）。

**不需要递归**：每张表本来就完整地含它祖先和视图的条目，并一张表就一步拿到全部（D 区 6.3"视图的视图"，作者 2026-11-14 认可）。
作者 2026-11-19 11:10：「视图自己的 parents 是不会注册到 notation table 的！」；16:11 说激活列表里的 fact「其 intro rules 与 annotations 已经闭包了」。
把这两句用到新增的几种来源上，是 concept B 的理解（15:50 向作者说过）。

### 6.2 证明里与语句里怎样读【已定】

**证明里只有假设作 notation 的来源**【已定，作者 2026-11-21 09:44 提、10:20 定】。
作者 09:44：「确认一下，之后用户用 have 或者 note 绑定的 concept fact 会走这样的 assumption destruction 机制吗？
我建议是可以，但只增强 the concept intro table 而不改 notation table 你觉得如何？」；concept B 09:48 赞同，并讲了下面的读法、边界与理由；
作者 10:20 引着 concept B 讲这件事的那一节的标题答：「赞同你的建议」。
- 算假设、作来源的：`assume`、语句的 `assumes` 与 `if` 前提、`case`、`obtain`、块与实例上下文自己的假设。
  `obtain` 是 concept B 提请作者定的，作者 10:20：「赞同 obtain 算假设」。
- 算推出来的、不作来源的：`have`、`note`、calculation 的结果。
- 对推出来的 fact，关掉的只是"作 notation 的来源"这一项；拆、进 intro table、激活、拆出的名字（`h.ambient`、`h.closed`）、`[intro!]` 都照旧。
  这是 concept B 对「只增强 the concept intro table」的读法，作者 10:20：「确认你对"只增强 intro table"的读法」。
  名字要留着：用户写 `note s = X.q[OF a]` 之后要能用 `s.ambient`、`s.normal` 这些拆出的名字（concept B 向作者讲的理由）。
- 此前的规定是"`have` 推出的本地 concept fact 也算"（分册第 2 节"对象"、D 区 6.3）；现在的取代它（第 7 节）。
- 理由（concept B 2026-11-21 09:48 向作者讲的）：
  - 证明中间推出一条 fact，不该改变后面的式子怎么读。例：`assume g: "group G"` 之后 `x * y` 读作 `G` 的乘法；
    再写 `have h: "group (G.sub H)"`，照此前的规定 `G.sub H` 成了同一深度的新候选，会和 `G` 争后面的 `*`。
  - 语句的前提在证明里就是假设，所以语句与证明两边的来源正好对上。
  - 用户仍可显式写 `x *⇘G.sub H⇙ y`：显式写结构时查的是 intro table（第 2.2 节末条），`have` 的 fact 在表里。
- 【实现，没有试过】钩子按定理来分：假设的定理，它的命题就在它自己的假设（hyps）里。
  复审 `wf_4cc37b46-76d` 查出这个办法不成立：Isar 引用一条假设时（`from a`、`using a`、`note`、lemma 的 `assms`、case 的名字）
  会把同一条定理再交给钩子，按定理分不出"新假设"与"引用一条旧假设"；在更里层引用一下，它说的结构就成了更里层的来源。
  怎样改随 notation 的冻结一起定（讨论稿 `ai-artifacts/CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md`，归 concept D）；
  作者 2026-11-21 14:21：「notation 的冻结先等等」。本节在那之前不改。
  【concept B 的说明，作者没有看到过；校对 2026-11-21 指出】11:44 定的"进来的命题不论形状都记"之后，被引用的假设的命题已在
  走过第一阶段的命题的集合里，第 2.1 节"去重"第 1 步把它整条跳过，包括不作 notation 的来源；所以上面"引用一下就成了更里层的来源"不再出现。
  按定理分不出新假设与旧假设这一点仍然成立；随之变大的另一个洞见第 8 节第 12 项。

**怎样读、深度怎样算**。在 notation 开关打开的调用处（分册第 2 节"接口"），把一条假设写出来的样子交给在项上拆的那个函数（第 4 节"notation"），
它拆到的每条 concept fact 都作 notation 的来源，深度是拆的步数：写出来的那条 fact 的结构项深度 0，拆一步得到的深度 1，依此类推。
- 证明一侧用的是语句一侧同一个函数（B 区评审 B8），读的是假设写出来的样子，不是从拆定理的结果里取；
  所以它也受第 4 节那个遍历的总量上限管，计数单位是一条假设写出来的样子。
- 深度的这个数法改掉 2026-11-18 的规则（B 区评审 B8："按 fact 写出来的样子读，结构项深度 0、宿主深度 1，从 `if` 子句拆出的不作来源"）里的最后半句。
  起因：照第 6.1 节，X 的块里 `\<S>.normal N` 的符号是有的；而证明里 `assume "group (G.quotient N)"` 之后按旧规则没有。
  concept B 建议改成一致，作者 16:31：「赞同改成一致。我想你的代码优化会把深深度低优先级的那些很早就排除掉，不会浪费太多计算资源」。
- 【concept B 的读法，16:34 向作者说过，作者没有回应】语句一侧（lemma 的前提，D 区 6.3 的 syntactic destruction）同样改，否则两侧又不一致。
- 激活出的 fact 不作来源（第 2.2 节）。
- extraction rule 拆出的 fact 作来源，先后照第 4 节。

### 6.3 撞 key 与打印

作者 16:31：「你说的是 notation table 的 key 吗？建议不打 warning，且你可以优化掉. 此外这种情况时 printing 是始终会打印 the structure 的对吗？」。
- **并表撞 key 的 warning 全都不打**【已定，作者 2026-11-21 10:41 在会话 concept D 里：「赞同这个范围」】。
  他答的是会话 concept D 的问句"并表撞 key 的 warning 全都不打，模板冲突的 warning 保留，你同意这个范围吗？"
  （转录 `f5beceb2-9619-4f63-a018-de3b65273f48.jsonl`，concept B 核过）。
  即第 6.1 节表里五种来源之间"同 key 不同项、取先并的"一律不打 warning；D 区 6.1 模板冲突的 warning 保留，它不在并表里。
  此前这里写的是 concept B 的读法：只有输的一方来自第 4、5 种来源时不打，major parent、视图之间照作者 2026-11-14 定的打（第 7 节）。
  取代 warning 的是作者 05:49 提的打印（第 8 节第 6 项），细则由会话 concept D 与作者定，写在 D 区文件里。
- **优化**【实现】：key 已经在表里的条目直接不加；结构与 `\<S>` 类型相同时（如 `\<S>.normal N`）它的每个 key 都已经在了，整个结构跳过，连实例化都不做。
- **打印**（concept B 16:34 照 D 区 6.4 答的）：是的，会带着结构打印，不需要新规则。
  现行规则是"不写结构的形式只在读回来选中的正好是这个运算时才印"；输掉的条目读回来选中的是 `\<S>` 的运算，所以 `\<S>.normal N` 的乘法印成 `a *⇘\<S>.normal N⇙ b`。
  一处例外：名字没有带结构的写法，它的 `carrier` 印成 stock 的形式 `group.carrier (\<S>.normal N)`。

### 6.4 没有定的

见第 8 节第 6 项：取代撞 key 的 warning 的打印；显式写结构而按类型查到多条时要不要放宽；并进来的条目怎样打印。

## 7. 被取代的写法（免得以后照旧文动手）

本节的内容（被后来的决定取代的各种写法）是经过，不是现行的设计；全文在记录文件 `ai-artifacts/CONCEPT_DEFINING_CONTEXT_LOG.md` 的同名一节里（不提交）。

## 8. 没有定的

标着"（已定）"或"（已写进正文）"的第 1、2、3、4、5、8、11、13、15、16、17 项只留指路、结论，第 16、17 项另留着定之前的写法：别的文件按项号指到这一节，所以项号不动。

1. （已定，不再要定。）激活列表的几处细节：去重时"蕴含"指什么、被 X 自己蕴含的去掉、视图的 fact 本身不进列表
   （这一处 2026-11-30 改成了留在列表里、带标记，第 2.3 节）、运行时只查完全相同的。
   作者 2026-11-21 03:21、03:28 定，写在第 2.3 节。
2. （已定，不再要定；编号留着是因为别的文件按"第 8 节第 2 项"指过来。）激活对每条 concept fact 都做，不只对结构项是固定变量的做：
   作者 16:21 问过后一种，2026-11-21 02:24 撤回（「请视作我撤回了问题/提议」）。写在第 2.2 节第一条。
3. （已定，2026-11-27。）**激活在 `concept_instance` 命令里的时机**：激活相对于"绑定裸名 fact、登记 intro rule"的先后。
   concept B 与 concept C 约定：先后的问题用一次调用消掉，命令只调一次 `Concept_Intro_Table.add_instance_entries`。
   作者 2026-11-26 14:39:45 UTC 对这一件：「赞同这是实现上的问题。建议过一轮 Opus 讨论小组」。
   起因、做法、接口写在 `CONCEPT_FACT_ENTRY_PLAN.md` 第 2 节；第 7 步的次序在 C 区文件 5.1。
   留给作者的一问（一条 fact 已经在 intro table 的 theory 部分里，后来的声明要不要重做它的激活）他 2026-11-27 04:25 UTC 答了：
   不重做（那里 2.3）。
   （本项此前还有"激活出的名字"的三个小问题：名字要不要、全名带不带一段可省的 concept 名、与实例自己的 `if` 子句同名时怎么办。
   作者 2026-11-21 02:48 定了不起名，后两个随之不用再定；第 2.4 节。）
4. （已定，不在本文件定。）**`sub C G G'` 里的 `G.more = G'.more` 怎样用**：作者 2026-11-21 08:51 交给 concept A1（「赞同交给 concept A1，请通知它」）。
   concept A1 定的做法写在类型层计划 `CONCEPT_OWN_TYPE_PLAN.md` 3.14（它标的状态：探针测通，没有评审；它说已向作者报过，concept B 没有核它的转录）。
   concept A1 2026-11-21 通知 concept B 的要点：
   - 类型层每层存一条等价，把"`more` 相等"拆成"这一层各字段相等，且下一层的 `more` 相等"，由 simproc 给出，装进 selector Simpset 与系统的 simpset。
   - 对本文件：extraction rule 的形状照旧，结论仍只能是 concept fact 或另一条待拆的命题。
     fact 进上下文时不自动往 simpset 里加规则；用户把 `sub …` 交给 simp 时才生效（这半句与下面作者 14:18 的话有关）。
   - `sub` 这个实例要写 `more = \<S>.more`（体内实例不再默认继承宿主的 more，作者 2026-11-21 02:45 在 concept A1 的会话里定）；
     库里要有一个叫 carrier 的 concept 垫在 semigroup 之下，这是库的事。
   concept B 此前提的另一种做法不采用（第 7 节）。
   **作者 2026-11-21 14:18 对其中一处的话**（concept B 向他讲"用户把 `sub group H G` 交给 simp 时，要有人从它里面取出 `more` 的等式交给 simp"之后）：
   「不不！这不是我的意图！这做的太多了！`sub group H G` 这个前提就从中抽取出 `group H`, `group G` 就够了，最多加上一个标准的 assumption destruction 机制，
   不需要抽取出 `G.more = G'.more` 然后再利用」。
   concept B 同日把这句原话转给了 concept A1；类型层计划 3.14 里与它有关的部分由 concept A1 向作者确认，以那份文件为准。B 区这边照它做的见本节第 13 项与 B 区文件 7.1。
5. （已定，2026-11-27。）**TAT 的 Lemma node 怎样跳过激活**。作者 16:36：
   「记一笔：TAT 的 Lemma node 要以某种方式跳过。例如把激活放在 AoA 的 proof block 实际打开时。也许我们可以用某种开关来做。」
   怎样做（定之前）没有设计。concept B 的两点备注（不是作者的话）：
   - concept A1 提过"fact 进来时只记还没激活，等这个上下文里第一次有搜索要查表时再做"；照那样做，只陈述、不开证明的 Lemma node 自然不付这笔开销，可以作为候选。
   - 若用 Config 选项作开关，注意它的值在第一个 `end_nested` 处会丢（memory 里有一条实测记录）；TAT 的 Lemma node 与 AoA 打开 proof block 的代码到时要先读。
   【2026-11-27：做法与两个名字定了（开关 `auto_concept_extraction`，ML 函数 `concept_extract`，名字是作者起的）。
   开关管到哪里、开关的形式同日也定了。现行写法在 `CONCEPT_FACT_ENTRY_PLAN.md` 1.3。
   上面两点备注是定之前记的。TAT 的文档里这个节点叫 `Theorem` 节点。】
6. **notation 还开着的三处**（第 6 节）。2026-11-21 起由会话 concept D 向作者问（作者同日把 D 区全部交给它）；作者答了它转告 concept B，concept B 再改第 6 节。
   - 撞 key 打不打 warning：已定，并表撞 key 的全都不打（作者 2026-11-21 10:41，第 6.3 节）。还开着的是取代它的打印。
     作者 2026-11-21 05:49 在会话 concept D 里提的做法，细节在那边确认（会话 concept D 转告，concept B 没有核它 05:49 这一条的转录）：
     「我建议这里的 warning 全都不打；而是在交互模式下，把此 concept/instance context 下生效的 notations 及其类型都打印出来。只在交互模式下的，`concept` 和 `context` 命令处打印。」
     「我们再提供 `print_conceptual_notations` 命令以随时打印此 context 下的此信息」。
   - 显式写结构、而那个结构一条 concept fact 都没有、改按类型查到多条时，要不要放宽成只在 type pattern 相同而项不同时才报错（D 区评审里没定的一条）。
     类型不同的同名符号靠类型挑这件事本身 D 区 6.2、6.4 已定，不取决于它（会话 concept D 的说明，concept B 没有核 D 区文件）。
   - 并进来的条目怎样打印（D 区 6.4 记着声明先后和来自第几个 parent，来自假设的记什么要补）。
7. **补强留下的几处**（第 2.5 节）：
   - 补过的、另添的条目在 `name_of` 里怎样写。concept B 重拟 `name_of` 时拟好报作者。
     【2026-11-25 了结：条目不存名字，`name_of` 只印命题（B 区文件 7.1 `name_of` 一条的"2026-11-25 定"一块）。】
   - 与导入有关而 E 区文件没有规定的两处（concept maintain 2026-11-21 指出）：
     导入处在 concept 体内时副本的 `[concept_intro]` 怎样登记，还开着；
     激活与导入的关系，作者 2026-11-21 15:27、2026-11-22 03:57 定了：导入进来的副本照用户登记的规则办，
     没有 concept 条件的登记时激活，有 concept 条件的不激活（第 2.2 节）。【后半句 2026-11-27 已推翻，见第 0 节"激活"一条下的说明。】
   - 那条定理的名字、它进不进 intro table、激活出的 fact 补不补、`[intro!]` 挂哪条：作者 2026-11-21 08:27 都定了，在第 2.5 节。
   - 一个常量上有几个 family 成员的 fact 时（不带任何条件的 refinement 成员不定义常量，fact 写在拥有它类型的成员上，
     如 `int.comm_monoid : comm_monoid int.monoid`；C 区 5.6），补强按哪个 concept 算。
     这是 concept C 2026-11-21 问 `int.comm_monoid.of_concept` 这个名字合不合适时，concept B 自己想到的；作者没有看到过。
     （2026-11-22 维护：此前写的是"不带 `if` 的"。concept C 转告，作者 2026-11-22 06:37 UTC 在它那边定了 `where 名字: "项"` 带来的条件与 `if` 一样算数，
     只由它带条件的 refinement 成员也定义自己的常量；所以不定义常量的只剩不带任何条件的 refinement 成员。）
     【concept B 的读法】这种成员的 fact 无条件地在 intro table 里，用不到补强；写补强的实现时定。
8. （已定，不再要定。）实例自己的带前提的规则不另起绑定，用裸名加 xOF（`rule group.sub[xOF]`）。
   作者 15:55 在 concept A1 的会话里定了「所有的 concept intro rule 都必须有 name binding 以允许用户手动证明」；
   这一种怎样算，concept A1 向作者讲了两种做法并建议这一种，作者 2026-11-21 02:25 在 concept A1 的会话里：「好的，赞同你的建议」。
   写在 B 区 7.3 第 (1) 类与 `CONCEPT_FACT_SEARCH_PLAN.md` 2.1。
   这条规矩现在有一处例外：激活得到的条目不起名（作者 2026-11-21 02:48，第 2.4 节）。
9. **`destruct_assms` 的签名**（分册第 2 节"接口"）。concept B 欠作者一份草稿，要改的有：
   - `note` 多一个"起名、不带前缀"的取值（第 5 节第 3 项）。
     【2026-11-23 改：反过来，字段 `note` 整个去掉。assumption destruction 不起任何名字（第 2.1 节"不起名"），没有东西可开关。】
   - 调用处的表里"块打开时由 morphism 得到的 fact"一行去掉。
   - 第二阶段（激活）与 extraction rule 进接口。
   - 2026-11-21 定的几处也要进接口与调用处的表：走过第一阶段的命题的集合（含带 mask 的调用处怎样记，第 2.1 节；已由入口计划 4.2 定）；
     给系统自己 note 的 fact 打 tag 的入口（第 2.1 节）；钩子那一行的 `notation` 按"假设"与"推出来的"分开（第 6.2 节）；
     拆定理与在项上拆共用的那个遍历（第 4 节）。
   - 【concept B 的说明，作者没有看到过】`note_thmss` 的钩子收不收证明上下文里一条没有 hyps 的定理
     （一条 `have`，它的推导没有用到上下文的任何假设），同时仍不收 theory 级的定理。
     现在写着的规矩（分册第 2 节"对象"）要求有 hyps，把"theory 级无 hyps 的定理"排除在外。
     这是个真的选择：theory 级的 note 也到同一个钩子（`Generic_Target.notes` 末尾调 `Attrib.local_notes`，后者调 `Proof_Context.note_thmss`），
     所以现在是靠"有 hyps"把全局的定理 `C t` 挡在外面；要收这样的 `have`，就得换一个办法分开这两种。
     【2026-11-27 定了：这样的 `have` 收，theory 级的定理不收。
     分开两者的办法是把判据换成"建了索引的 fact"（`CONCEPT_FACT_ENTRY_PLAN.md` 第 1 节）：theory 级的 note 不建索引，到不了新的钩子。
     下面 `context int_mod` 的那种：无名 `context … begin` 里证的 lemma 实测不建索引、不收；
     `context int_mod` 里证的定理照同样的道理不收，这是 concept B 的读法，没有测。】
     随它而定的：第 2.2 节"用户登记的、导入进来的有 concept 条件的规则登记时不激活：后果与补救"一条里"在证明里把 fact `X t` 说出来"这种补救，和它的文档。
     【2026-11-23，concept C 的核查小组指出的同一类例子】`context int_mod` 现在什么都不假设（第 5 节第 1 项），
     它里面的 `int_mod_axiom : ring (int_mod n)` 与在里面证的定理都没有 hyps，与 `context int.group` 里的情形、theory 层的情形相同；定这一条时把它一并算进去。
   - 【2026-11-22】停机的设计（第 4A 节）要进接口与调用处的表的：每条 fact 的计数与配置项 `concept_extraction_limit`；
     集合里的状态；被上限拦下的工作的那张表（2026-11-23 起是三样：被上限拦下的关系 fact、欠着后续工作的激活结果、实例项没有拆的 concept fact；
     接着做的每一项各起一张"拆过的命题"的表）；
     内部调用不接着做外层被上限拦下的工作（"只走第一遍、用较严的检查"与"不设上限的各处"2026-11-29 起没有了：只有一遍，没有检查，每处都有上限）；
     2026-11-24 加的：封顶的 fact 存下的数据（一个引用）；每一项被上限拦下的工作带着的记下它的那条 fact；
     再用时在私有副本上的重拆与合并（第 4A.5 节）；判断宿主前提时它自己的集合与那张表（第 4A.3 节）；
     2026-11-23 加的两行：登记不带前提的 fact 时读出临时上下文的 intro table 的上下文部分（第 2.2 节"导出什么"）；在证明里登记不带前提的 fact（第 4A.3 节表后）；
     selector Simpset 的入口立的标记怎样让处理器看到（第 4A.6 节）；登记时直接调用、四个开关全关的那一行（第 2.2 节"登记时的激活怎样做"）；`concept_extraction_trace`。
     2026-11-29 起又需要的：到上限时的 warning 要的东西（theory 层的声明把提示交回给印它的那一层；`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节）；
     提示的内容在重拟，交回什么随它定。2026-11-30 加的：循环探测要的（每个节点的链、被扣的规则；那份文件第 5 节）。
10. **在块里再开一个有名字的 context** 是另一件事，单独成文：`ai-artifacts/NAMED_CONTEXT_IN_BLOCK_PLAN.md`
    （作者 2026-11-18 10:57 定了要这个功能、单独成文、排在 B 区手头的事之后）。
    **初版不做**【已定，作者 2026-11-22 15:42:56 UTC，在 concept A1 的会话里：「我建议初版先不支持嵌套 context，这些设计请保留，之后再考虑激活」；
    他 2026-11-23 07:29 UTC 对 concept B 说这句也管这件事（「我记得我跟 agent concept A1 说过初版里我们先不考虑嵌套 context 了」），07:39 UTC 准许记在这里（「可以」）】。
    那份计划原样留着；下面记的各处没有定的事都不用现在定，本项不再算"等作者答"的。
    机制：作者 2026-11-19 08:11 让照"把外层的块留着、之后原样放回"的思路重写那份计划
    （「很好，那么你是否应该用这个思路重写你的计划然后重新做评审？」），这个决定没有撤回。
    第二次评审查出放回的外层看不到里层做的声明，concept B 请作者重新考虑；
    作者 2026-11-19 09:04 问「里层在 note 时候不应该层层 note 吗？包括自己，外层，以及 global theory 层？」，此后作者没有再谈
    （concept B 2026-11-21 03:20、05:04 两次把"转发算不算真嵌套"列给作者，没有答）。
    现状以那份文件为准。
    2026-11-22：这一点交给了一个 Opus agent team（作者 07:19 的授权）。评审接受的方案是"放回时把里层在 theory 层面做的改动补给外层"
    （`ai-artifacts/concept_B_open_questions_2026-11-22/Q04_resolution_v3.md`，连同同目录的 `Q04_review_round3.md`，不提交）。
    作者 2026-11-22 12:55 听了"这个方案要改 Pure 的七个文件"答「好」；同日 13:17 又说「Q04 你有把握吗？针对这里单独发起评审」，随即「如果不好做我们可以先搁置」。
    **concept B 定为搁置**：这个方案全是照源码读出的推断，没有跑过，要先做十一个探针、再有一棵打了补丁的树才能验证；评审的三轮里每一轮都查出过事实错误。
    它不写进那份计划的正文，动手之前重新评审。现行的规矩仍是"存起、放回"，外层看不到里层声明的东西这一点照那份文件第 11 节写的。
11. （已定，不再要定。）extraction rule 声明时的检查：只在找到真回环时报错，只管 extraction rule 之间。
    作者 2026-11-21 08:23、08:35 定，写在第 4 节"声明时的检查"；报错文案在 B 区文件 10.1。
    2026-11-22 02:58 作者撤掉了这项检查（「是的上面四样撤掉」），见第 4 节那一块开头的标注。
12. **走过第一阶段的命题再以假设的身份进来时，作不作 notation 的来源**【concept B 2026-11-21 10:43 提过一条建议，11:15 撤回；随 notation 的冻结一起定】。
    第 2.1 节"去重"第 1 步现在写的是整条跳过，包括不作 notation 的来源；作者 2026-11-21 09:33 批的是这个写法。
    它与同日 10:20 定的"推出来的 fact 不作来源"（第 6.2 节）合在一起有一个洞：
    - 例：上下文里有 `assume g: "group G"`。先 `have h: "group (G.sub H)"`：它是推出来的，不作来源，但走过了第一阶段，命题记进了集合。
      之后一条语句 `have "x * y = z" if "group (G.sub H)"`：语句一侧把这条 `if` 前提读作来源，`*` 读作 `G.sub H` 的乘法；
      进了它的证明，这条前提是假设，本该作来源，却因为命题已在集合里被整条跳过，证明里再写 `x * y` 读作 `G` 的乘法。语句与证明读得不同。
    - concept B 的建议：把"作 notation 的来源"从跳过里拿出来。每条进来的假设，不论命题在不在集合里，都把它写出来的样子交给在项上拆的那个函数去读；
      集合只管起名、挂 `[intro!]`、拆。这也合第 6.2 节"证明一侧读的是假设写出来的样子，不是从拆定理的结果里取"。
    - 不带 `have` 也有轻一些的同类情形（校对指出的）：外层 `assume a: "group (G.sub H)"`，里层 `assume b: "group K"`，更里层再 `assume c: "group (G.sub H)"`。
      候选的优先级是越靠里层越高（D 区 6.3"优先级"）；`c` 被整条跳过，`G.sub H` 只算外层的候选，输给里层的 `K`。
    - （当时的状态：这是对作者已批的写法的偏离，要作者批了才改第 2.1 节。）
    - **2026-11-21 11:15 concept B 撤回了这条建议。** 作者 11:12 不同意：「相反，我认为第二类需要被跳过」（"第二类"指让一条假设成为 notation 的来源），
      并另提了冻结证明里 notation 的符号表。
      【concept B 的说明，是对一个没有定的提议的分析；2026-11-21 14:49 向作者说过】照那个方向，重复进来的假设赢不过它自己第一次出现，
      上面的例子里语句与证明读的都是先到的那个。
    - 【concept B 的说明，校对 2026-11-21 指出；concept B 14:39、14:49 向作者讲过（14:49 带例子），作者 14:51：「很好」】
      11:44 定的"进来的命题不论形状都记"使上面的洞多出一种：
      不是 concept fact 的前提现在也会被整条跳过。例：先 `have h: "sub group H G"`，再 `have … if "sub group H G"`，进了证明之后这条前提不作来源。
      复审的裁判提醒过这两件事的先后（它的报告 J3："Decide it after J1. Before J1 it would widen the hole that item 12 describes."）；
      concept B 11:39 向作者转述时没有带上这句，14:39 补报了。
      这一项随 notation 的冻结一起定（讨论稿 `ai-artifacts/CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md`，归 concept D）；作者 14:21：「notation 的冻结先等等」。
13. （已定，不再要定。）**simp 收进来的、不是 concept fact 的前提**：concept 的处理器也接有 extraction rule 对得上的前提，交给标准的 assumption destruction。
    - 缺口：第 4 节把 simp 的本地假设列为 extraction rule 的调用处，B 区文件 7.1 写的处理器却是"头不是 concept 谓词就返回 `NONE`"；
      那句写于有 extraction rule 之前。例：目标 `sub group H G ⟹ …` 交给 `simp`，`sub group H G` 进不来，`group H` 不进表。
    - 作者 2026-11-21 14:18：「我们是否应该走完整的 assumption destruction 机制？」。concept B 答：simp 这一路调的本来就是同一个 `destruct_assms`，
      只是起名、挂 `[intro!]`、作 notation 来源三样关着（作者 2026-11-18 定的，分册第 2 节"接口"）；缺的只是入口。
    - 作者 14:20：「那我建议接受所有 patterns，然后看是否有 extraction rule 覆盖，没有的话就直接短路退出
      这样的话我建议始终就只有一个处理器了，你觉得如何？」；concept B 赞同。
      这正是 B 区文件 7.1 已有的结构（只登记一个处理器，pattern `Trueprop ?P`，包加载时登记一次）；要改的只是处理器里的一句判断，已写在那里。
      【实现，concept B 14:21 向作者说过】查的是处理器被调用那一刻上下文里的 extraction rule，所以后来声明的规则自动生效。
    - 不从 `sub group H G` 里取 `more` 的等式（作者 14:18，原话在第 4 项），所以没有第二个处理器。
    - 【2026-11-22 的一处例外，第 4A.6 节】selector Simpset 自己化简时（它的入口立了标记），处理器对收进来的前提只做一件事：
      是 concept fact 的补强后放进 simplifier 的本地表；不交给 assumption destruction。作者 2026-11-22 17:14 接受。用户的 `simp` 里照本项。
14. **激活出的 fact 被补强之后，新的那个 concept 的激活列表做不做；化简后结构项的头变成实例常量时，这个结构项拆不拆**
    【校对 2026-11-21 查出的；作者同日 11:44 起在谈。前一个问题作者 15:27 定了：做，在进表时做（第 2.2 节）；后一个问题与细则没有定】。
    - 下面三条例子说的是 15:27 之前的写法下的毛病，留着是为了说明这一项的来由。
    - 例（第 2.5 节的）：X 有假设 `monoid (\<S>.A)`；具体的 `zp` 里 `A` 的值是 `G0.sub H0`。对 `X zp` 激活、化简得 `monoid (G0.sub H0)`，补强成 `group (G0.sub H0)` 进表。
    - X 的激活列表里含的是 monoid 的列表（在 `?S.A` 上），没有 group 的列表在 `G0.sub H0` 上的实例。
      激活出的 fact 不再激活（第 2.2 节）；以后用户再写 `group (G0.sub H0)`，表里已有，也不激活。group 的激活列表在 `G0.sub H0` 上于是永远没有人实例化。
      补强第四种情形下，由激活出的 fact 另添的那一条同样。
    - 更看得见的例子：X（major parent 是 group）有假设 `q: "\<S>.quotient N"`，`foo.X a` 是按 X 声明的实例；
      W 有结构字段 `A` 与假设 `group (\<S>.A)`，`w` 的 `A` 是 `foo.X a`。`assume "W w"` 激活出 `group (foo.X a)`，补强成 `X (foo.X a)` 进表；
      X 的列表里的 `group ((foo.X a).quotient …)` 不在表里。之后用户写 `assume g: "X (foo.X a)"`，表里已有一模一样的，照第 2.1 节第 2 步也不激活。
    - **作者的方向：改进激活，不动 intro table 的注册。**
      2026-11-21 12:15：「我感觉第三步 "商群是群"没有进表 就已经出问题了对吗？我感觉问题其实是出现在激活这里。」
      「我感觉正解是 1. 激活在实例化、化简后要再加一个补强。2. 在补强实质发生后，针对新 concept 和旧 concept 间的激活列表差值去补充激活」。
      其中第 1 点 08:27 已定（第 2.5 节）；第 2 点是新的。
      【concept B 的说明，12:17 向作者说过】X 的列表一定包含 group 的（闭包沿 major parent 走，第 2.3 节），所以"差值"定义得清楚。
    - **作者 12:21 重新打开了 2026-11-20 16:11 的"激活出的 fact 不再走 assumption destruction"**：
      「之前说不需要拆是因为我之前认为一个 concept 激活列表已经把拆解这些都做了，已经是闭包了，所以不需要再拆解。
      但现在我希望你启动 Opus agent team 来讨论一个更好的方案。包括是否在 concept 定义时进行自己的 assumption destruction 时，在实例化、化简后就应该加上补强，差值补充激活等」。
    - 讨论的范围，作者 14:03：「我原本想的是对激活机制做改进，不动 intro table 的注册的啊！」。
      照这个范围，进表时的查重、条目的格式、`[concept_intro]` 的登记都不在讨论之内；concept B 与复审提过的"给条目加一位"也不在讨论之内。
      （`[concept_intro]` 的登记后来由作者自己定了两处：2026-11-21 15:27，登记不带前提的事实时、导入不带前提的副本时也激活；
      2026-11-22 03:57，带前提的规则与副本里没有 concept 条件的也激活、有的不激活。都在第 2.2 节。
      进表时的查重与条目的格式仍不动。）
    - 作者 12:21 对"补做出来的 fact 照同一套办法再处理吗"：「我认为你已经知道我的意图。你可以自己设计也可以 run Opus agent team 去讨论」；
      对实现上怎样取差值：「实现上的优化交给你，我不插手」。
    - **作者 15:27 定了标题里的前一个问题：每条进表的路都在进表时激活**（第 2.2 节）。所以补充激活发生在进表那一步，进表时的查重不改。
    - 现状：一个 Opus agent team 照这个范围讨论过（Workflow `wf_56894ff1-559`，报告 `ai-artifacts/concept_activation_improvement_discussion_2026-11-21.md`，不提交）。
      它的建议里还等作者定的七处（concept B 14:54 报过他）：化简改变了结构项的头的激活结果要不要拆；建列表时是否用同一条规矩；
      视图的 fact 是否留在列表里作单独的一部分；激活里的拆怎样计入总量上限、在哪里警告；拆不拆是否只看这一轮里拆过没有；
      只在结构具体之后 extraction rule 才对得上的普通命题是否记为例外；声明实例时导出的条目变多是否接受。
      此前同日一次范围出错的讨论（`wf_faa265c1-762`，报告 `concept_activation_closure_discussion_2026-11-21.md`）作废，不要引它的结论。
    - **2026-11-22：标题里的后一个问题定了；上面七处里四处随停机的设计定了，三处仍等作者**（第 4A 节）。
      作者 2026-11-22 17:14 对"激活结果化简后若成了实例项，下一轮接着拆它"：「相信你」；对"补充激活放在下一轮做"：「好」。
      - 定了：化简改变了结构项的头、使它成了实例项的激活结果要拆，在下一轮拆（第 4A.2 节）。
      - 定了【出自停机的设计，作者没有单独看到过这一句】：建列表时用同一条规矩，算列表走的是同一个遍历（第 2.3 节的注）。
      - 定了：激活里的拆怎样计数、在哪里警告——每条得到后续工作的激活结果数 1，拆它产出的东西照第 4A.3 节另数（作者 2026-11-22 16:15）；
        上限停下工作时不警告（作者 2026-11-22 15:19）。
        【2026-11-29 起这一条改了：到上限时默认给 warning，后续工作每开始一次数 1；现行的数法在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节。】
      - 定了【出自停机的设计，concept B 采用；作者没有看到过】：拆不拆看的是这次拆里拆过没有（不是这一轮里），比的是命题连同它属于三类里的哪一类（第 4A.1 节）；
        跨几条 fact 时靠走过第一阶段的命题的集合（第 4A.4 节）。
      - **视图的 fact 是否留在列表里作单独的一部分：初版不留，维持 03:28，记成已知的例外**【已定，作者 2026-11-23 09:38 UTC 对"初版维持 03:28、记成例外"：「可以」】。
        - 例外是什么：一个实例把 X 的某个视图整块填成一个带宿主或带条件的实例项（如 `zp` 的 `grp` 视图是 `G0.sub H0`）。
          `X zp` 进表时激活不产出 `group (G0.sub H0)`，它也就不被拆开，`group G0` 拿不到；目标 `group (G0.sub H0)` 按 `sub` 取键，视图的规则对不上。
        - 用户的绕法：`have "group (G0.sub H0)" by concept_fact`（证得出，实例自己的条件留给用户）；`note X.grp[OF h]`；把这条写成实例的一条 `if` 子句；写一条 `[concept_intro]` 规则。
        - 【2026-11-30：下面"出现得少"说的是有 record extension 的时候。取消它的设计之下这个例外在实例上成了常态，
          小组的裁决收回了"记成例外"；见第 2.3 节"视图的 fact 留在激活列表里，带标记"一条。】
        - 它出现得少，留着能补回的也有限：整块填视图的那条等式带条件 `concept (w a)`，条件用不上时留着视图的 fact 也补不回什么。
          小组数过的层级里这种情形：计划的例子 0 次，原型 0 次，HOL-Algebra 逐个字段填视图时 0 次。
        - 留着的代价（一个 Opus 小组用 Python 模型数的，`wf_6b2c1a5f-2c4`，报告 `ai-artifacts/concept_view_facts_in_list_study_2026-11-23.md`，不提交；没有跑 Isabelle）：
          现在大的几张列表涨 1.00 至 1.27 倍（`sub group` 33 条不变，`submodule` 64 条多 10 条）；HOL-Algebra 译成 67 个 concept 后合计 22 条变 83 条，只算现在非空的是 22 条变 32 条；
          只在视图里套视图、又没有 `where` 把它们系在一起时是指数的，数过的层级里没有这种形状。结构项的头不是变量时，每次激活每条视图的 fact 多一次 simplifier 调用。
          作者的直觉是「指数级的，至少十倍以上」；他 09:38 UTC 要小组再数 `padic_fields` 这样复杂的情形（「你看的都是简单的 cases 就已经 1.2 了」）。
        - 第二轮数的是 AFP 的 `Padic_Field`（`wf_7b4c846e-e03`，报告 `ai-artifacts/concept_view_facts_in_list_study_padic_2026-11-23.md`，不提交；同样是 Python 模型，译法是人工定的，计划与作者都没有定过）。
          **倍率由"开发里造出来的那些结构怎样译成 concept"决定，不由套得多深决定**：
          - 照计划的意思，把构造译成实例：每张激活列表现在都是空的，留下视图的 fact 每个 concept 多 0 至 4 条，18 个 concept 合计 0 条变 25 条。这种译法下 `padic_fields` 不是 concept。
          - 特意把证出来的 sublocale 抄进 header 当假设：`padic_fields` 18 条变 29 条（1.61 倍，各种读法下 1.44 至 2.00）；现在非空的列表合计 73 条变 138 条（1.89 倍）；较不利的读法下 2.0 至 3.9 倍。
          - 特意把那些 sublocale 写成视图：现在非空的列表合计 4.65 至 13.5 倍；`padic_fields` 是 6 条变 29 条，`where` 不改写视图项时是 2 条变 57 条或 10 条变 84 条，最不利的组合 10 条变 153 条。
            **十倍以上只出现在这一种写法里。** 这种写法下留着视图的 fact 之后的列表与"抄成假设"的写法一样大（`padic_fields` 都是 29 条）；
            倍率高，是因为 03:28 的规矩在这种写法下把视图带着的 fact 都留在了列表之外，现在的基数小。视图套到 5 层（74 条视图的 fact）也只在这种写法、`where` 不改写时出现，别的译法至多 2 层。
          - 运行时每次激活多 1 至 4 次 simplifier 调用。没有连带的成倍增长。
        - 留着以后看的候选（都没有细做、没有核）：声明实例时为实例整块给出的每个视图登记一条规则 `concept (x ?a) ⟹ P (w ?a)`（每对一条，只做一次，列表不变，不拆 `w`）；
          激活时看实例的记录而不是列表；在搜索里加一个索引；只留 X 自己的与继承来的视图的 fact。
      - **只在结构具体之后 extraction rule 才对得上的普通命题：记成已知的例外，候选留着以后看**【已定，作者 2026-11-23 09:38 UTC：「赞同也记成例外，候选留着以后看」】。
        - 他给的尺度（07:53 UTC）：「我们的 concept_fact 以及 assumption destruction 不是要做到完美，因为无法做到完美，完美的在有限短时间内是不存在的，
          我们只能在有限的资源下尽可能做到完美。如果你能找到经济地支持这一特性的方案，我支持，否则只能接受」。
        - 例外是什么：定义 concept 时，header 假设里不是 concept fact 的命题当场拿 extraction rule 去配，配不上的不进列表。有的规则要等结构具体了才配得上。
          例：规则 `R (Suc ?n) ⟹ group (f ?n)`，X 有假设 `R (X.K \<S>)`；`zp` 的 `K` 是 `Suc 3` 时本该得到 `group (f 3)`，但列表里没有这条命题，没有人再去配。
          用户直接 `assume "R (Suc 3)"` 是拿得到的，所以绕法是把那条命题自己说出来。它与已有的例外"concept 定义之后才声明的 extraction rule 不进它的列表"并列。
        - 不取的做法（讨论小组的另一条路）：列表里多留"没配上的普通命题"、每次激活再配一遍。每次激活都付，激活结果里还多出一种关系 fact，停机的设计要重开。
        - 留着以后看的候选【concept B 的想法，没有核】：不在每次激活时做，在声明实例时做一次——那时 X 的各条 header 假设在这个实例上都是定理，把它们在实例上再拆一遍，结果导出进 theory 的表。
          只在声明时付，列表不涨，运行时不变。没有核的：与 C 区声明实例的步骤、与第 2.2 节"导出什么"合不合，多出多少条目，带参数与带条件的实例。
      - 仍等作者：声明实例时导出的条目变多是否接受。它现在就是第 4A.10 节第一条（在 theory 里登记时也有同样的问题）。
        【2026-11-23 定了：作者 04:19 UTC 把它交给 concept B（「只在讨论 intro table 的话，我可以接受你的建议。这里我交给你去自主决定了」）；
        取的线写在第 2.2 节"导出什么"与第 2.4 节末条：不带前提的条目导出这次拆放进表的全部，带前提的不多导出。】
15. （已定，不再要定。）**concept 的块假设的 `C_axiom`（2026-11-23 由 `C_axioms` 改名）不带 tag**：tag 按用途定义，作者 2026-11-21 13:01：「按你建议来」。写在第 2.1 节 tag 一段。
16. （已写进正文，不再要定；写在第 2.1 节"去重"一段里的两条："碰到总量上限时集合里留什么"与紧接着的一条【实现】。
    它们是 concept B 的设计，不是作者逐条批的。）**复审 `wf_4cc37b46-76d` 里 concept B 打算自己改的两处**。
    concept B 2026-11-21 11:39、14:08、14:19 三次报过作者。
    14:19 那一次是请他对包括这两处在内的一批说一句可以写；他 14:21 答「其余决策请写入计划文件」，没有单独提这两处。
    作者 2026-11-21 14:51 把设计交给 concept B：「这里交给你去自行设计吧，如有需要 run Opus agent team 来讨论」。
    concept B 同日 14:53 向他报了设计；作者 2026-11-21 16:06 准许写入（原话在文件头）。下面两条是 14:51 之前的写法，以第 2.1 节为准。
    【2026-11-22：其中第一处（碰到总量上限时集合里留什么）又由第 4A.4、4A.5 节取代，见第 2.1 节那一条开头的注。】
    - 被总量上限截下、没有拆完的 fact 不留在走过第一阶段的命题的集合里。
      例：拆到一半碰到上限，队列里还有几条 fact 没有拆，它们已经记进了集合；之后用户自己写其中一条，会被整条跳过，它的宿主和条件再也拆不出来。
      打算的写法：一次拆结束时，集合里只留拆完了的和起头的那一条。这是 concept B 对"走过第一阶段"的读法。
    - 一行【实现】：钩子留在 `Proof_Context.note_thmss`，不挪进更底层的 `note_thms`。
      `have … if` 的 `that` 是直接调 `note_thms` 绑的（`Isar/proof.ML:1089-1091`，concept B 读过源码），钩子若在那里，`that` 也会被重走一遍。
17. （被取代：2026-11-27 起有 concept 条件的也做，见第 0 节"激活"一条下的说明。）**用户用 `[concept_intro]` 登记的带前提的规则，登记时做不做激活**：没有 concept 条件的做，有 concept 条件的不做；
    导入进来的副本照同一条线分；实例照已定的不变。作者 2026-11-22 03:46、03:57 定，
    原话与例子在第 2.2 节"每条进表的路都在进表时激活"一条里"用户登记的、导入进来的带前提的规则"一项。
    前提能被 extraction rule 拆出 concept fact 的规则（`sub group ?H ?G ⟹ …`）算哪一边，2026-11-22 定在同一项里的"'concept 条件'精确指什么"：不算有 concept 条件，登记时激活。
    下面是定之前的写法。
    作者 2026-11-21 15:27 定的是每条进表的路都在进表时激活；concept B 当时向他举的只有不带前提的事实与导入的副本。
    导入进来的带前提的副本同此：副本只经 `[concept_intro]` 的登记进表（第 2.5 节），所以它与用户登记的带前提的规则是同一个问题。
    【concept B 的读法；2026-11-21 15:50 向作者说过，并建议做】带前提的规则若也做，做法会像声明实例时那样：激活出的 fact 带着规则的前提（第 2.4 节）。
    此前的读法是不做（第 2.4 节"用户登记的规则不做激活"）。
18. **用户登记的规则与导入的副本有 concept 条件时登记不激活，这条线以后要不要改**【定了：改，作者 2026-11-27 04:06:08 UTC「2. B：带 concept 条件的规则登记或导入时也拆、
    也激活，推翻我 2026-11-22 03:57 的线。可以」、06:04:04 UTC「赞同有 concept 前提的 fact 也处处拆、激活」；下面"还没有单独问过作者"不再成立。】
    （线本身见第 2.2 节"每条进表的路都在进表时激活"一条里"用户登记的、导入进来的带前提的规则"一项；
    后果见第 2.2 节"用户登记的、导入进来的有 concept 条件的规则登记时不激活：后果与补救"一条；来历见上面第 17 项。这个问题本身还没有单独问过作者。）
    【concept B 的建议，作者没有看到过；2026-11-22，`Q02_resolution_v5.md`】
    - 先放着，等第一个移植过来的 concept 库、或 agent 在它上面的运行，显示这个缺口碰到得有多频繁。
    - 能定它的第一个数：有 concept 条件的登记规则里，补强之后某条条目的 concept 的激活列表不空的，有多少条。
    - 第二个数：有多少个证明用上了 `have "X t"` 或一条补救用的规则。
    - 第三个数：agent 有多少次败在一条 header 假设本来推得出的剩余条件上。
    - 可能的出路，都归作者定：这样的规则登记时也激活（同实例）；每条规则各自选择要不要激活；给每个 concept 的激活列表绑一个名字。
    - 另一件也等他的小事：要不要有办法把一个 concept 的激活列表印出来（一条命令或 trace 里的一行），它能让"把要用的条目登记成有名字的规则"这种补救好用；连同它的名字与文案。
    - 还有一件：`CONCEPT_TAT_NOTES.md` 里要不要为这个行为加一项（那个文件收的是作者要的条目）。
19. **带前提而结论是 concept fact 的 fact**（如 `⋀i. i ∈ I ⟹ X (G i)`）【2026-11-27 加】。
    方向、讨论小组的结论写在 `CONCEPT_FACT_ENTRY_PLAN.md` 第 3 节；当时没有定的六处都定了（3.1 至 3.4；带前提的 fact 往下拆、激活已提交，`8086e4c`）。
    别处讲"运行时的节点不带前提"的句子（第 2.2 节"导出什么"、第 4A.5 节"不变式"）据此要改写，还没有改；现行的以入口计划第 3 节为准。

## 9. 对别的文件的影响

各文件的维护者照下面改；列出的是已知的地方，不保证全。

- **分册 `CONCEPT_INSTANCE_CONTEXT_PLAN.md`**：
  - 第 1 节（concept C）：已照本文件改过；按项号指到本文件第 5 节第 6、7 项的两处，concept C 2026-11-21 核过，都对得上。
    它的第 26 行原先欠着（见下面 C 区一条），concept C 2026-11-21 已改。
  - 第 2 节归 B 区，**还没改**，等第 8 节第 9 项的签名报批后一起改：
    "本质"与"机制"里加第二阶段与 extraction rule；"接口"里的 `destruct_work` 与调用处的表、(v) 那一条；
    "去重"(a)（旧的 Net 与祖先 key 的说法；为"块打开时先登记的 `C_axioms`"打的补丁；承诺的测试"ordered_group 的块里 blast 关得掉 `group \<S>`"现在关不掉）；
    "destruct 出的 concept fact"一条里的"块打开时"；"是导出 fact，不是 assumption：所以 `G.sub H` 不会和 `G` 争 notation"与第 6.2 节的关系；
    末条（块打开时算一次 morphism 的三步、两条边界、"块外不变"）整条不再需要。
- **B 区 `CONCEPT_B_FACT_PLAN.md`**（concept B）：2026-11-21 都已改——7.3 第 (6) 类换成激活得到的条目；7.3 第 (1) 类"没有名字"改成"不另起绑定、裸名加 xOF"；
  11.2 里指向本文件旧节号的几处（B14 一条、三步做法一条、名字一条）；7.1 里指向本文件的几句由 concept B maintain 同日改完。
- **公共文件 `CONCEPT_PLAN_INDEX.md`**（2026-11-21 05:28 起不设专人维护：哪个会话让作者定了影响它的事，哪个会话自己改；此前由 concept maintain 维护）：
  下面几处是 2026-11-21 重写本文件时列的；concept maintain 照本文件 2026-11-21 03:28 之前的内容改过公共文件，这几处是否都已改没有核。文件表里本文件那一行的内容说明（还写着"打开一个 concept 的块时上下文里放什么"）；
  术语表"实例上下文""assumption destruction"两行，加"激活""激活列表""extraction rule"（术语表里没有 opening the defining context 一行，不用删）；
  第 9 节"打开时接着做的一步"与"实例上下文"一条（专门的导出规则、同一次 `add_assms` 的约束）。
- **A 区 `CONCEPT_A_DECLARATION_PLAN.md`**（concept A1）：2.3 里打开时挂 `[intro!]` 的那批 fact（现在只有 `C_axiom`，2026-11-23 之前叫 `C_axioms`）与 `blast` 关得掉什么的几句；
  2.3 里指向本文件的两处（"……第 2 节；这个打开的动作作者定名 opening the defining context of a concept""逐类的对照见……2.2"）：那张对照表现在在第 3 节，那个术语已退役；
  2.3 的标题"打开 concept 时不激活"里的"激活"是旧的意思（不给 lemma 造副本），与本文件的"激活"撞词，请换个说法或加注；
  2.1"不往 static notation table 加条目"（第 6.1 节）；concept 命令要在定义时算出激活列表（第 2.3 节）。
- **C 区 `CONCEPT_C_INSTANCE_PLAN.md`**（concept C）：5.1 里 `concept_instance` 命令做激活的那一步，它现在指向"本文件第 3 节"，应是第 2.4 节（时机见第 8 节第 3 项）；C10。
- **D 区 `CONCEPT_D_NOTATION_PLAN.md`**：6.3"构造"照第 6.1 节；6.3 的 syntactic destruction 与 dynamic notation table 的来源照第 6.2 节、第 4 节；
  "关系谓词不是 concept fact，不贡献候选"一句（第 4 节）；撞 key 的 warning 照第 6.3 节。第 8 节第 6 项定了之后一起改。
- **`CONCEPT_FACT_SEARCH_PLAN.md`**（concept A1）：2.1"第六类"已是"激活得到的条目"，并写明机制以本文件为准；本文件第 2.4 节指回它的 2.1、2.3。
- **第 2.5 节与第 5 节第 1、5 项（2026-11-21 定）要别的文件跟着改的**。concept A1 与 concept C 都已通知；它们改到哪里以各自文件的修订记录为准。
  - A 区（concept A1）：4.1 里 destruction lemma 的陈述；类型层的实例记录加一栏，存每个实例的 `concept (实例项) ⟹ D (实例项)`；`rule_attributes.ML` 的 xOF。
  - `CONCEPT_FACT_SEARCH_PLAN.md`（concept A1）：2.1 登记规则时的补强；4.2 的代价；2.3 的标记；4.3"已知的限制"里那一条不再是限制。
  - C 区（concept C）：`concept_instance` 命令生成的 destruction lemma 的陈述；命令在证明结束时做出每个实例的那条定理，交类型层存；
    实例上下文的假设（C 区 5.1、分册第 1 节）。
    分册第 26 行原先指向本文件"第 5 节第 0 项"（现在是第 5 节第 1、5 项），时刻写成了 05:31（应是 05:35）；
    concept B 2026-11-21 告诉了 concept C，它同日改好了（指向改成"第 5 节第 1 项"）。
  - B 区（concept B）：7.3 登记进表的那一步（凡进表都先补强）、7.1 的 `name_of`，随 B 区文件 2026-11-25 的 `name_of` 一块改；分册第 2 节随 `destruct_assms` 的签名一起改。
  - 公共文件：术语表"实例的 destruction lemma 的前提""补强""实例上下文真正假设的 fact"三行与第 9 节 xOF 下一条，concept B 2026-11-21 写入。
- 【2026-11-22：下面一条与再下面"2026-11-21 09:25 至 10:20 定的一批"里讲两个总量上限、声明时找回环的话已过时，以本节末尾"2026-11-22 停机的设计"一条为准。】
- **第 4 节 2026-11-21 定的**（形状上的拒绝、β-η 范式、实例的条件接着拆、BFS、总量上限与两个配置项、声明时只在找到真回环时报错、文案）：
  文案与配置项的名字在 B 区文件 10.1、11.3，已写；公共文件术语表新加了一行"extraction rule 的声明时检查与总量上限"。
  分册第 2 节还没有跟着改，随 `destruct_assms` 的签名一起改（第 8 节第 9 项）。
- **`of_concept`（第 2.5 节）**：每个实例存着的那条定理叫 `实例名.of_concept`、不进 intro table（都已定）；它是保留名。
  要 concept C 的命令绑这个名字、拒绝同名的 `if` 子句，要 `CONCEPT_FACT_SEARCH_PLAN.md` 不把它当 intro rule。2026-11-21 已通知 concept C 与 concept A1。
  concept C 2026-11-21 通知：已写进 C 区 5.1；拒绝同名 `if` 子句的报错文案作者 09:10 在它的会话里批了，在 C 区 10.1（concept B 没有核它的转录）。
  公共文件 11.3 2026-11-21 登记了这个名字。
- **2026-11-21 09:25 至 10:20 定的一批（评审 `wf_2cb5c098-160` 之后）要别的文件跟着改的**。concept A1、concept C、concept D 都已通知。
  - D 区（concept D）：`CONCEPT_D_NOTATION_PLAN.md` 6.3 里 2026-11-18 的注"对上下文里每条 concept fact 写出来的样子……读出结构与深度"
    与它下面第 1 项括号里的"`have` 出的本地 concept fact"：现在只有假设算（第 6.2 节）。
    syntactic destruction 受第 4 节的总量上限管；header 里不是 concept fact 的假设拆出的 concept fact 并进 static notation table（第 2.3 节）。
  - C 区（concept C）：实例上下文里假设的 `concept (\<S>.sub H)` 带 tag 或不经 `note_thmss`（第 5 节第 1 项）；打 tag 的入口由 B 区提供。
  - A 区、`CONCEPT_FACT_SEARCH_PLAN.md`（concept A1）：header 假设不限于 concept 形状的（第 0 节、第 2.3 节）；
    往表里放条目时碰到一模一样的已有条目，留较强的安全标记（评审转给它的，它已写进 `CONCEPT_FACT_SEARCH_PLAN.md` 2.1）。
  - 分册第 2 节（concept B）：2026-11-21 在"对象"与"去重"两条下各加了一句指路；正文仍等 `destruct_assms` 的签名（第 8 节第 9 项）。
  - B 区文件（concept B）：7.1 的预检查加了一种情形（concept A1 转来的，与这一批无关，同一次写入）。
  - 公共文件（concept B 2026-11-21 写入）：术语表"激活列表"一行改了一处，另加三行；11.3 登记 `of_concept`。
- **2026-11-21 10:41 至 14:20 定的一批要别的文件跟着改的**（14:25 写入）。
  - B 区文件（concept B）：7.1 里 concept 处理器的那句判断，已加注（第 8 节第 13 项）。
  - 分册第 2 节（concept B）：2026-11-21 加的"去重"那段注里，集合里记什么已照第 2.1 节改。
  - 公共文件（concept B）：术语表"assumption destruction 的去重与 tag"一行已照第 2.1 节改。
  - D 区（concept D）：并表撞 key 的 warning 全都不打是作者在它的会话里定的，D 区 6.3 与 10.1 由它改（第 6.3 节）。
  - 类型层计划（concept A1）：作者 14:18 说不从 `sub group H G` 里取 `more` 的等式；concept B 已把原话转给它，3.14 由它向作者确认（第 8 节第 4 项）。
  - `CONCEPT_INSTANCE_WHERE_PLAN.md` 2026-11-21 起归 concept C 维护（concept C 通知：作者在它的会话里说「那份专题文件由你接手」；concept B 没有核它的转录）。
    concept B 13:15 已收到这条通知；通知里写的时刻"约 13:25"与此不合，没有核。
  - 分册第 2 节与 B 区文件 7.1 里还有几处旧文字与这一批不合，校对 2026-11-21 指出，都随 `destruct_assms` 的签名一起改（第 8 节第 9 项）：
    分册第 2 节"对象"一条写钩子只认形如 `C t` 的定理；B 区文件 7.1 里"非 concept 的 `if` 条件丢掉"与"激活出的 fact 不再往下拆"两句。
  - notation 的冻结另有讨论稿 `CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md`，归 concept D；它定了之后本文件第 6.2 节与第 8 节第 12 项要改。
- **2026-11-21 15:27 定的"每条进表的路都在进表时激活"（第 2.2 节）要别的文件跟着改的**。15:28 已通知 concept A1 与 concept maintain。
  - `CONCEPT_FACT_SEARCH_PLAN.md`（concept A1）：2.1 里"用户登记的规则不做激活"对不带前提的事实不再成立。
  - E 区文件（concept maintain）：导入进来的不带前提的副本登记时做激活；带前提的副本没有定（第 8 节第 17 项，通知里已写明）。
  - 2026-11-22 03:57 作者定了带前提的（第 2.2 节）：用户登记的规则与导入的副本，没有 concept 条件的登记时激活，有 concept 条件的不激活。
    【2026-11-27 推翻：有 concept 条件的也激活（第 0 节"激活"一条下的说明）。】
    上面两行随之要再改一次：`CONCEPT_FACT_SEARCH_PLAN.md` 2.1 那一句只对带 concept 条件的规则成立；E 区的副本照同一条线分。2026-11-22 05:38 已通知两个会话。
  - B 区文件（concept B）：7.3 `[concept_intro]` 登记的那一步，随 B 区文件 2026-11-25 的 `name_of` 一块改。
  - E 区文件 5.3 以"后果（concept B 2026-11-22 03:42 UTC 向作者讲过，他随后确认）"开头的一段（由 concept E 改，它就是改名前的 concept maintain）：
    "他随后确认"要改成"作者 2026-11-22 03:57 确认了这条线，没有单独回答这处后果"；只写了一种补救的那句，换成指向本文件第 2.2 节
    "用户登记的、导入进来的有 concept 条件的规则登记时不激活：后果与补救"一条。
    concept B 2026-11-22 14:15 通知了 concept E；concept E 告知它同日 14:17 改完。
- **2026-11-23 评审之后的改动（第 4A 节开头列着）与第 5 节第 1、4 项的改动，要别的文件跟着改的**。concept B 2026-11-23 06:41 UTC 通知了 concept A1、C、E（concept D 05:29 UTC 已告知）：
  - B 区文件、分册第 2 节的注、公共文件术语表一行（concept B）：已改，细目在修订记录 2026-11-23 05:44 一条。
  - `CONCEPT_FACT_SEARCH_PLAN.md`（concept A1）：2.1 里那处例外说的"欠着后续工作的激活结果"现在是"被上限拦下的工作"三样里的一样，默认上限是 300；
    "声明实例时激活出的条目带着实例的原前提"对带参数而没有条件的全局实例不再成立（它们是不带前提的事实）；登记不带前提的 fact、声明这类实例时 theory 的 intro table 里多出的条目（第 2.2 节"导出什么"）。
  - C 区（concept C）：声明实例时导出什么（第 2.4 节末条）；`concept_instance` 证义务的证明上下文里的各条照运行时计数，默认上限 300。
  - E 区（concept E）：不带前提的导入副本登记时，导出照第 2.2 节"导出什么"不带前提的那一种；带前提的不变。
  - D 区（concept D）：计数改成两遍都计数（已于 05:29 UTC 告知）。与 notation 有关的文字本文件没有动。
  - 第 5 节第 1 项的规则另要的（concept C 的核查小组列的，由 concept C 去说）：concept A1 把 `concept_holds` 放进类型层的接口；
    A 区文件 4.1 与类型层的计划写明隐藏字段里放什么；公共文件术语表"实例上下文"一行与第 9 节讲实例上下文的几行还照"只假设一条"写着。
    后一处 concept B 2026-11-23 请 concept C 定由谁改；concept C 同日 06:4x UTC 答由它改，并说已改完（concept B 没有核）。
    前两处它说 04:5x UTC 已直接告诉 concept A1。
- **2026-11-21 16:59、17:10 定的"结论是另一个关系的规则，拆出的那条关系 fact 不起名"（第 4 节"段名"）要别的文件跟着改的**：
  公共文件术语表"extraction rule 的段名"一行（concept B 2026-11-22 已改）。B 区文件 10.1 的文案不受影响。
- **2026-11-22 停机的设计（第 4A 节）与同次写进的两份决议要别的文件跟着改的**。
  - B 区文件、分册第 2 节、公共文件术语表（concept B）：2026-11-23 已改，细目在修订记录 2026-11-23 一条。
    分册第 2 节的正文仍等 `destruct_assms` 的签名（第 8 节第 9 项）。
  - `CONCEPT_FACT_SEARCH_PLAN.md`（concept A1）：2.1 里说"进表的条目，它的激活做过"的地方，要加上"欠着后续工作的激活结果除外，它缺的是它记着欠的那些"（第 4A.5 节的不变式）；
    登记时判断有没有 concept 条件，与搜索用同一个认 concept 前提的函数，是哪一个由它定（第 2.2 节"'concept 条件'精确指什么"）。
    【2026-11-23：两处它都已写进那份文件的 2.1。函数随作者同日对"什么算 concept 前提"的决定定了，名字与语义在第 2.2 节那一项。】
  - C 区（concept C）：5.2 判断宿主前提时不设上限、不报错，用的上下文从 theory 另建（后一句它 2026-11-22 已写明）；
    【2026-11-23：那一处改成固定的上限 50，仍不报错（第 4A.3 节"判断宿主前提的上限"）；concept B 14:4x UTC 已告诉 concept C 与 concept A1。】
    【2026-11-24：那一处被上限拦下的工作改成照平常的规矩记、接着做（第四轮复审报告 C3）；concept B 14:16 UTC 告诉了 concept C，
    它 14:17 UTC 写进了 C 区 5.2（它 14:18 UTC 告知的，concept B 没有核那份文件）。】
    `concept_instance` 里没有上限的 warning 可打，决议 `Q10_resolution_v2.md` 要它加的几句不用加。
    【2026-11-29 起这一句不再成立：声明实例时的那次拆也到 `concept_extraction_limit` 为止，被停下时在声明处给 warning（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节）。】
  - E 区（concept E）：5.3"它终止"一条，靠的是 selector Simpset 一次调用的步数上限与第 4A.7 节；导入不设上限；导入的副本登记时怎样激活照第 2.2 节"登记时的激活怎样做"。
    【2026-11-29 起：导入也到 `concept_extraction_limit` 为止；"它终止"靠的是上限（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2、4 节），不再是第 4A.7 节的证明。】
  - D 区（concept D）：两个总量上限撤了；在项上拆的那一遍怎样停、有没有上限、按什么数，由它定。
  - 2026-11-23 已通知 concept A1、concept C、concept D、concept E。
- **2026-11-23 下午定的"不起名"、去掉段名、`C_axiom` 改名（第 2.1 节"不起名"、第 3 节、第 4 节"段名"、第 5 节第 3 项）要别的文件跟着改的**：
  - 分册第 2 节（concept B）：开头加了一段，列出本节作废的各处；正文没有逐句改写，仍等 `destruct_assms` 的签名（现在要去掉字段 `note`）。
  - 分册第 1、4 节（concept C）：第 1 节它 2026-11-23 已照"实例上下文里的短名也不绑"写了（concept B 16:4x UTC 看过那几行；文件的修改时间是 16:27 UTC）；
    concept E 指出的两句旧话（"等 concept E 的结论"与第 4 节"`r[of_concept _]`……只在 concept 的块里能用"）归它改，17:19 UTC 看时两句都已改掉。
    它在第 1 节把实例上下文里 `_` 的读法写成"是 concept E 的读法"；本文件第 5 节第 3 项与 E 区文件写的是 concept B 向作者列那一项时带的写法。已告诉 concept C。
  - B 区文件、公共文件术语表（concept B）：已改，细目在修订记录 2026-11-23 16:47 一条。
  - C 区（concept C）：提到段名的一处、实例上下文里拆出的本地名字，17:19 UTC 看时 C 区文件里已经没有"段名"；`sub_axioms` 等是否改成 `_axiom`，它与作者确认。
    （2026-11-24 定了：改成 `_axiom`，第 5 节第 2 项；分册第 1 节 concept C 已改。）
  - A 区（concept A1）：`C_axiom` 改名它已做（转告的）；xOF 填完 concept 前提之后与 `of_concept` 调同一个函数（它与 concept E 对）。
  - E 区（concept E）：`of_concept` 的参数改成 concept fact 的项，它 2026-11-23 已写进 5.3（转告的）；证那一步调 `Concept_Fact.prove`，在调用处的上下文里证、交回的 fact 可以带 hyps。
    （2026-11-24：入口是 `Concept_Fact.prove_proposition`，交回 `条件 ⟹ P`；B 区文件 7.1"签名：三个文件"。约 05:06 UTC 已告诉 concept E。）
  - `CONCEPT_FACT_SEARCH_PLAN.md`（concept A1）：它说搜索里用到的名字只有全局 destruction lemma 的名字与 concept 声明时的各条规则，不受影响。
  - 本文件第 6 节（notation，归 concept D，concept B 不动）：第 6.2 节里有一句理由"名字要留着：……要能用 `s.ambient`、`s.normal` 这些拆出的名字"，不起名之后不成立；已告诉 concept D，由它看那一句的结论还站不站得住。
  - 2026-11-23 16:25 UTC 已把作者的原话转给 concept A1、concept C、concept E；concept D 随本批写完通知。
- **各文件里指向"B14 第 (n) 项"的指路**：那九项编号已不存在。公共文件的已由 concept maintain 改成指向本文件；A 区 11.2、C 区 11.2、D 区 11.2 各有一处，是否已改没有核。

## 修订记录

修订的经过在记录文件 `ai-artifacts/CONCEPT_DEFINING_CONTEXT_LOG.md` 的同名一节里（不提交）。
