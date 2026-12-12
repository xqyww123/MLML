# concept：取消 record extension，major parent 改为视图（专题文件）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_T_TYPE_LAYER.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

维护者：会话 concept 0。状态：方向与第 1 节的二十三项作者已定，第 3 项（读取与打印）的细节归 concept D（5.4）。第 2 节是照它们写出的设计；类型层、reasoner、搜索、`concept_instance` 命令、导入（E 区）与 item rule 已照它实现、合入 `contrib/concept`（第 6 节第 1 条）；
1.22 的改动已实现（`contrib/concept` `7c30518`）；D 区读取的那一步已作为原型文件提交，还没有被 session `Concept` 加载；1.23 的补全方案还没有实现。
第 5 节各点都已定或已交给管那一区的会话（5.4 归 concept D，5.10 的文案待逐条重拟报批）。
本文件作为一个整体通不通过，由方案评审定【作者 2026-12-01 13:34:31 UTC，答"是否整体批准这份设计"：「不是我来批准而是方案评审」】；2026-12-02 他又说：「不是我负责的。是方案评审负责的」。
**本文件已经方案评审通过**（2026-12-02）：第五轮评审（查整份文件）的裁决是"改完所列各处即通过"，所列各处与其后的改动（节点的等式经它自己的小组与第六轮评审）由两个只读的 agent 复核
（`recheck2_1.md`、`recheck2_2.md`），两个的结论都是：所列的改动都做了，改掉复核查出的不一致之后可以作为各会话改计划的依据；那些不一致已改。
评审的情况：
- 前两轮没有通过；第三轮（只查 2.3、2.5 连同 5.0 与 5.3、2.11 连同 5.6 与 5.7）的裁决是"改完所列各处即通过"，所列各处改过，B 区与 concept A1 也核过。
- 此后作者定了搜索里不按等式接（1.9）、搜索里把 major parent 当普通视图处理（1.11）、激活时存下 selector-normalized form 被挪到来源上的 fact（1.15），2.3 与 2.11 随之改写。
  改写之后的 2.3、2.11 与 5.13 经第四轮评审（2026-11-30），裁决是"改完所列各处即通过"：它交给维护者的十处已改；交给作者的三点，一点作者定（1.17），两点由他委托小组定（5.15）。
- 作者 2026-12-01 令查整个算法（三个检查者、一个综合、两个攻击者、一个裁判，`algorithm_check_ruling.md`）：算法没有错，不变式写在 2.3 第一条；查出的更宽的损失，目标照视图或实例项写着交到搜索手里时由"目标先照它写出来的样子查表"补回（1.20）；经 simp 到的目标照旧（2.3）。
- **作者 2026-12-01 14:53:52 UTC 起在 concept B2 的会话里给整个 concept 的设计定了一条原则，并令一个小组照它查全部计划**（concept 0 在它的转录里核过）：
  「我们要尽量减少 concept extraction 的量，这个非常慢的！…滥用的话最后就会像 locale 一样 don't scale!」「尽量少用 concept extraction，能避免的话要认真考虑避免」
  「基于这个原则检查你现有计划是否哪里需要重新设计. run an Opus agent team 来审查并提议新的做法」「不只是你管的几份计划，我说的是全部设计！」。
  本文件里靠"进表时把实例存下"的几处都在被查之列，可能重定：激活时存下 form 被挪到来源上的 fact（1.15）、说在视图上的条目的 base 事实（1.17）、声明 `rewrites` 等式时的补全（2.3）。
  小组的报告已出（`concept_less_extraction_2026-12-01/report.md`）：它保留这三处，提议把 1.15 的原则推广到激活列表里的每一条、把"什么情形激活时什么都不做"的判断放宽到所有的条。
  （声明 `rewrites` 等式时的补全在这条原则下是否保留，concept B2 交给了下面那个迭代的小组，不再等作者；concept B2 2026-12-02 告知。）
  作者 2026-12-01 16:21:29 UTC 在 concept B2 的会话里（concept 0 在它的转录里核过）：「赞同 2 批准；1 和 3 方向上同意，但 1 等量出来的数字再最终定」。
  第 1 件是上面那条提议（激活列表里的每一条在声明时登记成一条倒着用的规则，激活时只存下化成 form 时被改写了的），第 2 件是为它先量，第 3 件是把事后证出的"每个 `C` 都是 `D`"记成用户登记的 entailment、由搜索来查。
  2026-12-02 05:19:52 UTC 他令 concept B2 接着迭代（「请跑迭代」；小组的任务书 `concept_less_extraction_iteration_2026-12-02/brief.md`），第 3 件的三个细节他同日 05:21:06 至 05:22:07 UTC 交给 concept B2 自决。
  小组定它定得了的，只有改他某条有日期的决定的才回到他那里（concept B2 告知）。记录在 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.2 与 `CONCEPT_FACT_ENTRY_PLAN.md` 3.5。
  新类型层出来、量过之后，作者 2026-12-05、12-06 在会话 concept B2、concept B1 里定了下面几件（concept 0 都在转录里核过），2.3、2.11、5.13 已照改；细节、量到的与他接受的代价在 B 区计划 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节：
  - 闸照设计小组的预测修、前面加快的一步（concept B2 那里 01:36:25 UTC「这个是你用 Opus agent team 跑出来的结果是吗？若是，则可以」）；
    2026-11-30 批的第一条条件只在快的那一步里留下一半（concept B1 那里 15:04:47 UTC「第一件事：赞同只对快的那一步留着，对闸放开…」，16:18:37 UTC「第二件事：赞同去掉」）；
    闸因此漏掉的三种情形他看了跑出来的例子之后逐条接受（concept B1 那里 2026-12-06 02:44:21、06:01:57、06:05:08、06:09:20 UTC）。
  - 不带标记的条改成声明时登记成倒着用的规则，怎样做另写计划（concept B2 那里 02:39:42 UTC「…我认为一定要做的。但具体如何做，你可以先研究…单独写成计划，走方案评审，然后实施」，计划是 `CONCEPT_ITEM_RULES_PLAN.md`）。
  - 计数改成"1 加真正化成 form 或存下的条数"（concept B2 那里 04:26:44 UTC）；两个默认值改成 100 与 50，此前是 300 与 100（concept B2 那里 13:49:33 UTC「赞同」）。
- 第五轮评审（2026-12-01，查整份文件）的裁决是"改完所列各处即通过"，不要再来一轮对抗评审（若取节点的等式，2.3、2.8、2.9、2.11 与闸另做一轮，就是下一条的第六轮），改过的段落由一两个只读的 agent 复核；它交给维护者的十六处已改，交给作者的两点他都交给 concept 0 定了（5.16：整个带 qualifier 的视图由后代类型的项给出时也自动套视图；5.17：hom 层级里加节点的等式）。
- 5.17 定的节点的等式经第六轮评审（2026-12-02，`review_design_ruling_6.md`："照所列的改动写进去"），照 `node_equation_ruling.md` 5.2 与那一轮的改动写进 2.3、2.5、2.8、2.9、2.11、2.12、第 3、4 节与 5.13。
- 第四轮之后改过的文字（不变式、三种标记、"一个结构项预设了什么"、目标先照它写出来的样子查表）由两个只读的 agent 对着作者的决定与两份裁定复核过一遍（2026-12-01），查出的不一致已改；之后第五轮评审读过它们。
本文件通过之后，别的计划文件由各自的维护会话照第 7 节改（它们与本文件不一致的地方列在那里），改之前各自报作者；代码照第 7 节的次序改，类型层的重写由 concept A1 写
【作者 2026-12-02 07:02:36 UTC 在 concept A1 的会话里：「类型层由谁你来写」，07:38:06「请你按流程自主推进」，concept 0 在它的转录里核过】：先写它的计划、送评审，评审过了写代码。
讨论的经过、各会话的答复、探针的原始结果、评审的裁决在 `ai-artifacts/concept_no_extension_2026-11-29/`
（`LOG.md`、六轮评审的裁定 `review_design_ruling*.md`、节点的等式的裁定 `node_equation_ruling.md`、两次复核的报告 `recheck*.md`、查算法的裁定 `algorithm_check_ruling.md`、各会话的答复 `answers_of_sessions_2026-12-01.md`、各只读小组的报告、`probe/`），本文件不重复。

## 0. 用词

- **major parent**：concept 的 header 里不带 qualifier 的那个 parent，如 `concept 'a group = "'a monoid" + …` 里的 monoid。每个 concept 至多一个。
- **视图**：`concept` 命令为一个 parent 定义的投影常量，如 `ordered_group.ord :: 'a ordered_group ⇒ 'a order`。
- **major 链**：从一个 concept 沿 major parent 一路往上的那串 concept。**major 链的视图**指这条链上各个 major parent 的视图，一个套一个。
- **refinement**：不拥有类型、与 major parent 共用类型的 concept，如 `comm_group`。
  不写 `(no_type_reuse)` 时，它就是不存任何新叶子的 concept（只加假设，或它的字段全被 `where` 给出）；写了 `(no_type_reuse)` 的 concept 不存新叶子，却拥有自己的类型，不是 refinement（2.1，1.22）。
- **节点**：一个结构里对应某个 parent 的那一部分；视图读出的就是它。
- **隐藏字段**：每个结构里那个 `bool` 分量，谓词 `concept` 读的就是它；实例的 `if` 条件存在里面。
- **`P = t`**：`where` 里把节点的 major 链上一个 concept `P` 那部分整个取自项 `t` 的子句，左边写的是 `P` 的名字（不带限定），如 `ordered_group` 的节点上 `group = t`、`monoid = t`（第 2 节贯穿的例子，1.22）。
  2026-12-09 之前左边写的是保留词 `super`（`super = t`，隔层的写 `super.super = t`）；作者那以前的话里照旧是这种写法。
- **来源**：实例声明时把某个节点整个取自一个已有的项，那个项叫这个节点的来源。来源有这几种出处：family 里所接的成员；`P = t`、`q = t`；`名字: "t"`；从 `others = t` 或 `= t` 认出的来源。
- **parent 边**：header 里的一条合取，形如 `D u`，`D` 是 concept，`u` 是 `\<S>` 外面套着零个或多个 major 链的视图（2.3）。
- **selector-normalized form**（公共文件 `CONCEPT_PLAN_INDEX.md` 术语表的词，作者 2026-12-06 03:15:13 UTC 在会话 concept B2 里定名「建议把术语改为 "selector-normalized form"」，concept 0 在它的转录里核过；此前本文件写作"形式"）：
  一条 concept fact 或一个目标经 β-η、有上限的 selector Simpset、β-η 之后的命题（2.11；谓词 `concept` 另去掉结构项头上的 major 链视图，2.3）。条目进表时就是 selector-normalized form。"化成 selector-normalized form"就是算出它。
  照术语表的写法，每一节头一次写全称，同一节里再出现时简作 form。
- **目标写出来的样子**：一个目标到搜索手里、selector Simpset 还没有动它时的样子（2.3，1.20）。本文件里这个词只指这一样东西。
- **照字面**：匹配时不用任何等式，条目与目标逐个符号对上。**照项本身读**：读一个结构项时不去掉它头上的视图。
- **预设**（presuppose；公共文件术语表的词，作者 2026-12-02 04:44:55 UTC 对 concept A1：「这个地方需要一个新的术语，具体叫什么你自决」「“预设” 是可以的」，concept 0 在它的转录里核过）：
  结构项 `t` 预设 concept fact `F`，指证关于 `t` 的目标时，`F` 算作目标本来就带着的要求，不算规则多要的。
  预设什么由 `t` 的头是哪一种常量定：实例常量时是它所声明的 concept 说在 `t` 上的 fact；视图常量（`t` 是 `C.q w`）时是 `C w`；别的头什么都不预设；连同这些沿 parent 边给得出的（2.3，1.19；定义与读法在 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 5.1）。
- **激活列表里的一条**（术语表的词，作者 2026-12-05 14:38:46 UTC 在会话 concept B1 里「赞同。且如果你的同事有误用的话也要纠正」，concept 0 在它的转录里核过）：激活列表的一个元素，一条定理 `C ?S ⟹ D (…?S…)`。
  本文件里简作"这一条""带标记的条""不带标记的条"；此前写作"项"。"项"只指 term（如结构项）与编了号的要点。
- **闸**（B 区计划 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 的词）：一次激活里，决定带标记的条跳过（不实例化、不化成 selector-normalized form、不存）还是照常做的那个判断（2.3"由激活补上"一条）。
  现在是两步：快的那一步，之后是预测；2026-11-30 批的两条条件都已换掉（B 区计划 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节，代码 `contrib/concept` `b4373ba`）。
- **selector Simpset**：类型层维护的内部 simpset，装着"selector 作用在实例、视图上等于什么"的 simproc。

## 1. 作者已定的

1. **方向**【作者 2026-11-29 16:59:53 UTC「我现在倾向于除了 concept 全部取消 extension」，17:06:18 UTC「确认方向与第三节」】：
   除 base concept `concept` 之外，concept 不再用 record extension。major parent 与别的 parent 一样经视图到达。
   - 他给的理由（16:04:39、16:59:53）：同一个结构以多个类型出现，两个写法之间的等式改变类型，所以常量下面的改写不能靠一条通用的 simp 规则，
     每个在 concept 下定义的常量都要一条自己的规则（`monoid.Units int.ring` 化不到 `monoid.Units int.monoid`）；`_scheme` 写法的区分；`concept_fact` 里对截断的匹配。
     extension 并不省表达，层级照样在类型里，`'a group` 的类型大小随层数增长。
   - 「我现在感觉通用的 sub 与 quotient 并不重要，因为类型不同的常量在推理中就是两个常量；不会带来实际的好处」（16:59:53）。
   - base 的处理：16:59:53 他说的是「我们依然可以用 `'a concept`，可以只特殊地对 concept 类型作为 base 去特设」；2026-11-30 02:22:37 UTC 改定为 base 类型也不留（5.1）。
4. **隐藏字段**【作者 2026-11-30 02:17:52 UTC「赞同沿用整个结构的隐藏字段」】：major 链的视图沿用整个结构的隐藏字段（5.0、2.5）。
5. **base 类型不留**【作者 2026-11-30 02:22:37 UTC「赞同不留，class 叫 concept，谓词沿用 concept」】：每个存叶子的 concept 是自己的类型构造子，都是 type class `concept` 的实例；
   这个 class 只有一个操作，就是谓词 `concept :: 'a ⇒ bool`（5.1、2.1）。
6. **major parent 的视图常量用 parent 的名字**【作者 2026-11-30 02:24:52 UTC「赞同用 parent 的名字」】：`group.monoid`、`ordered_group.group`（5.2、2.2）。
7. **simp 把实例的视图化成它的来源**【作者 2026-11-30 02:24:52 UTC】：这条等式装在系统的 simpset 与 selector Simpset 两边（5.6、2.8）。
8. **`C.equality` 挂 `[intro?]`**【作者 2026-11-30 02:41:25 UTC「赞同 `[intro?]`」】：不带参数的 `proof`、`rule` 会选中它；不挂 `[intro]`、`[intro!]`，`auto`、`blast` 不自己用它。
   它取代 A 区计划 3.3 的"不挂 attribute"。
   **形状**【作者 2026-11-30 02:49:49 UTC「赞同 C.equality 沿用批过的形状、去掉 more」】：前提逐个列 major 链上每个带名字的字段、每个带 qualifier 的视图整体，没有 `more`（5.5、2.4）。
   TAT 的备忘（作者 02:41:12 UTC）：目标是两个 concept 类型的结构相等时，提示可以引用这条规则并给出它的陈述，记在 `CONCEPT_TAT_NOTES.md` 第 19 节。
22. **`where` 左边用 major 链上 concept 的名字，`super` 取消；命名规则；`(no_type_reuse)`**【作者 2026-12-09 在会话 concept E 里，concept 0 在它的转录里核过：
    11:08:51 UTC「1. 确认」（命名规则）「2. 确认」（用名字取代 `super`），11:24:23 UTC「赞同 where 左边也认更远祖先的名字」，11:52:17 UTC「确认，请重写计划并送评审」；
    10:32:06 UTC「建议 `concept (no_type_reuse)` 你觉得如何？」「赞同 默认不变」；14:29:47 UTC「可以提交并推送，然后通知各区改计划」。
    细节与文案在专题计划 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md`（concept E 维护）】：
    - 在一个节点上，它 major 链上任何一个 concept 的名字是 `where` 左边的一个路径段，指节点里那个 concept 那部分（第 0 节的 `P = t`）。
      直接的 major parent 的名字与原先的 `super` 同义；更远的祖先的名字是连着走几步。header 的 `where` 与 `concept_instance` 的 `where` 都如此。
      项的写法与 `where` 的右边不变：右边裸写的 `monoid` 仍只是谓词（专题计划第 3、4 节）。
    - 命名规则 R1 至 R5 使一个节点上的名字两两不同，其中 R1 是"字段不能叫它所在的 concept 的名字"（专题计划第 2 节）。
      所以例子里 major 链顶上那个只有 `carrier` 一个字段的 concept 叫 `carrier_struct`（2.9）。
    - `concept (no_type_reuse)`：有 major parent、没有新叶子的 concept 写了它就拥有自己的类型，不是 refinement；不写时照旧（第 0 节、2.1；专题计划第 5 节）。
23. **补不补以补全方案为准**【作者 2026-12-12 在会话 concept B2 里，concept 0 在它的转录里核过：03:11:38 UTC「我希望把一切关于补充不补充的问题，全部交给你 Fable agents 去决策」；
    05:37:30 UTC「最后给我一个方案，我只批计算和功能代价」；07:00:09 UTC 对方案的功能代价与计算代价「签」；07:51:37 UTC「好，写进计划，走方案评审，然后准备 COMPACT 后开工」】：
    - 补全方案是 `CONCEPT_COMPLETION_PLAN.md`（concept B2 维护）。intro table 在 theory 层始终补全：表里已存的一条 concept intro rule，碰上同一个 theory 里会改写它的等式时，包把结果存一次。
      这样的等式有五种：节点的等式、映射的叶子的等式、实例的来源等式、selector 在实例上的值、`rewrites` 等式。向前作用的规则也同样补。
    - 补全只往表里加，不重做激活；搜索仍照字面匹配，不倒着用等式。simp、intro、elim、dest、iff 的规则不补全，只在导入处得到副本；证明里不补。
    - 各步分开打开，打开之前照现在。本文件里说"补不上""没有补的时刻"的句子，凡与它不一致的以它为准（2.3、2.9、2.11、2.12、5.17、第 7 节）。
21. **`名字: "t"` 的结果类型只能是所声明的 concept 的类型**【作者 2026-12-01 13:34:45 UTC「确认」，5.9、2.6】：`t` 是后代类型时套上视图；今天"结果类型取 `t` 的、可以比声明的宽"随 more 槽作废。
20. **目标先照它写出来的样子查表**【作者 2026-12-01 12:50:20 UTC「采用目标也按它写出来的样子查表」，2.3】：目标按它写出来的样子（selector Simpset 之前）定键、照字面匹配；它的 selector-normalized form 与它不同时多一步系统的、leap 为 0 的步子，前提是 form 那个目标。
    它补回目标照视图或实例项写的那些损失：2.11 第 5 项（子结构的子结构等）、第 1 项、第 2 项里的 `[concept_intro]` 规则、第 8 项，与第 3 项里写在实例的视图上的那一种。不把等式反过来用，5.7 的三问照旧不做。
    细节在 concept A1 的搜索的新计划（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md`）第 4 节，2026-12-02 经小组评审；其中 4.5 之后由作者改定（2.3"要留意的"第一条）。
19. **concept 距离只数目标的项没有预设的那几层**【作者 2026-12-01 12:50:20 UTC「同意 把 2026-11-21 07:22 的数法推到视图上」，2.3】：
    他定的是"把实例上的那条数法推到视图上"；"预设"这个词是 concept A1 起的、concept 0 写进本文件的，他 2026-12-02 04:44:55 UTC 认可了这个词（第 0 节）。
    结构项 `t` 预设 concept fact `F`，指证关于 `t` 的目标时 `F` 算作目标本来就带着的要求、不算规则多要的；concept 距离只数目标的项没有预设的那几层。
    这一句写成算法的读法（搜索的新计划 5.2）在实例项上与 2026-11-21 07:22 的那条数法有两种情形不同；用这个读法是 concept A1 在作者 2026-12-02 04:47:11 UTC 的委托
    （「问题 A 交给你自决，最好 run Opus agent(s) 讨论一下」，concept 0 在它的转录里核过）之下定的（2.3、第 6 节第 8 项）。
    预设什么照 `t` 的头读：实例常量时是它所声明的 concept 说在 `t` 上的 fact（搜索计划 4.2 的那条数法，他 2026-11-21 07:22 赞同的），视图 `C.q w` 时是 `C w`，别的头没有，连同它们沿 parent 边给得出的。
18. **跨视图的 header 假设的规则，concept 还要别的假设时记不安全**【作者 2026-12-01 12:50:20 UTC「同意 concept 还要别的假设时，跨视图的 header 假设那条规则记不安全」，2.3】：
    它收窄他 2026-11-30 09:11:56 的"作为安全规则进表"（1.11）。另两种情形的标记（与视图的规则一样；与 `[concept_intro!]` 一样）是小组在他的委托之下定的，concept A1、concept B1 接受；concept B2 收到了裁定，还没有答复。
17. **说在 major 链视图上的条目也放 base 事实**【作者 2026-12-01 06:36:16 UTC「补上」，答的是第四轮评审的 C1；2.3】：
    条目的结构项是 `V u`（`V` 非空的一串 major 链视图，`u` 不是实例项）时，同时放进 `concept u`。它越过他 2026-11-21 05:09 的「只对实例造的结构补，视图不补」。
    同一条消息里他把另两点交给 concept 0 与各会话、Opus 小组自决：跨视图的 header 假设的规则的 leap（「交给你自决了，最好跟 agent concept A1 等讨论一下，你们自决」）、
    相连的键去不去（「同样交给你和 agent team 自决了」）；并令查整个算法（「这是否意味着设计中更大的问题？…最好 run Opus agent team 确认我们的算法，看是否有地方需要改进」）。
16. **extraction rule 机制照留**【作者 2026-11-30 14:29:24 UTC「确认 extraction rule 机制照留，只换掉用 sub C G G' 举的例子」】：
    作废的只是通用关系 `sub C G G'` 这个定义（1.2）；`[concept_extraction]`、`Concept.thy` 声明的 `bspec` 与 `mp`、用户为自己的关系声明的规则都不变（第 7 节）。
15. **激活时存下 form 被挪到来源上的 fact**【concept B2 的小组在作者 2026-11-30 10:19:54 UTC 的委托之下定；作者 13:35:23 UTC 在 concept B2 的会话里
    「激活口子的裁决：代价批了」「激活口子的方案批准了」，5.13、2.3】：激活列表留着视图的 fact 与跨 major parent 视图的 header 假设，带标记；一次激活只在这一条的 form 不同于规则给得出的样子时才存下它。
    它改动他 2026-11-21 03:28 的字面、收回 2026-11-23 09:38 的"已知例外"、收窄 2026-11-20 16:53:37 里关于视图规则的一半。
14. **`P = t` 仍只设置字段**【作者 2026-11-30 12:28:17 UTC「确认 super = t 仍只设置字段，不要这个变体」，5.3】：
    他 2026-11-16 的规矩原样搬过来；不采用"`P = t`、`q = t` 把 `concept t` 也放进实例自己的隐藏字段"那个变体。要带上 `t` 的条件，照旧由用户明写一条 `if`。
13. **化完之后两边成了同一个项的 `rewrites` 等式：发一条 warning，然后忽略**【作者 2026-11-30 10:44:45 UTC「然后不报错，而是报警上述，然后直接忽略」，5.12】。
    文案（他给的，逐字）：`The rewriting "Units int.ring = Units int.monoid" is redundant and thus ignored`
    这样的等式登记为 simp、或被用户点名交给 `simp only:`、`unfolding`，都不停机（实测），所以不登记、也不进 `x.rewrites`。
12. **跟着 major parent 走的三条约定照旧**【作者 2026-11-30 09:19:55 UTC】：
    「赞同它不写名字，所以名字不加前缀地继承」（2.2）；「赞同 refinement 与它共用类型」（2.1）；「赞同 family 沿它继承」（2.7）。
    同一条消息里他问：family 里是否应该每个有类型的 concept 都建一个实例。
    **不建，family 的现行规则照旧**【作者 09:31:53 UTC「好的，赞同你的建议」，5.14】：一条命令只定义一个常量；common base 必须有自己的常量；不得插入祖先。
11. **搜索里把 major parent 当普通视图处理**【作者 2026-11-30 08:54:02 UTC「1. 赞同」，答的是"搜索里把 major parent 当普通视图处理（视图的规则是安全规则，不再透明）"；
    他的话（2026-11-30 08:41:40 UTC）：「我的直觉是改成普通视图应该更安全？因为 the term 本身就引导了推理的方向」】：目标 `monoid (group.monoid G)` 归在 `group.monoid` 名下，
    遇到视图的规则 `group ?S ⟹ monoid (group.monoid ?S)`（系统加的安全规则，作者 2026-11-20 定视图的规则都是安全的），接着证 `group G`。
    此前照评审写进本文件的"透明"做法随之去掉：`concept_entailment` 里带视图串的 entailment、查键时去掉视图的读法、每条规则多存的那份 form、5.11 的限制；
    留下的是在 major 链视图下面读的几处：给 `concept t` 定 form（base 事实靠它，1.17），以及 2.3 第一条列的那几种读法
    （补强与 assumption destruction 要的实例）；"一个结构项预设了什么"是沿每一层视图往下读的，不属于这一类。写法在 2.3。
    **距离**【作者 2026-11-30 09:06:43 UTC「赞同取"统一"」，此前 08:56:12「赞同同一类型之内距离在这里仍然要」】：经过 major parent 视图的一步与别的视图一样不加距离；
    concept 距离只留给同一类型上的 refinement 与谓词 `concept`。`concept_entailment` 因此只剩同一个结构项上的 entailment，按类型分成互不相连的小块（除了各自到谓词 `concept` 的那一条），每块是一个拥有类型的 concept 和与它共用类型的各个 refinement。
    已知的一处行为变化（concept A1 核的）：隔着一层 major parent 视图的安全规则（`!`）变得与目标自己那一层的规则一样近，原来并列的会变成它独自胜出。
    **形如 `D (V \<S>)` 的 header 假设的蕴含进表**【作者 2026-11-30 09:11:56 UTC「确认第 3 点，赞同进表」】：`cring ?S ⟹ comm_monoid (ring.monoid ?S)` 作为安全规则放进 intro table，
    只对这种形状取消 2026-11-20 15:43 的"header 假设的蕴含不进 intro table"（2.3）。
    它带哪一种标记，他 2026-12-01 交给 concept 0 与各会话、Opus 小组自决，定的是"按它实际有的保证"：规则自己的结构项预设了前提的与视图的规则一样（leap 0），前提只对它自己的结论必要的与 `[concept_intro!]` 一样（`d'`），
    concept 还要别的假设的不安全（`d' + 1`；这一种收窄他这里的"安全"，他 2026-12-01 12:50:20 UTC 同意，1.18）。
10. **major parent 的视图不算导入处**【作者 2026-11-30 08:20:48 UTC「赞同 major parent 的视图不算导入处」；concept E 的提议，5.8、2.12】。
9. **`concept_fact` 的搜索里不按等式接**【作者 2026-11-30 03:35:39 UTC「确认三问都不做」】：不沿实例的来源走，不伸进参数里接，不按"视图等于来源"反过来匹配（5.7、2.3、2.11）。
   他的两个前提（03:22:39 UTC）：「我们假设 `concept _` 都能被消除」；别名是有意的，「此时不能自动化简而是要真的视作不同」，所以 simp 也不把整个实例化成它的来源（2.8）。
   它改掉 2026-11-21 定的"simp 不用成员与来源之间的等式、`concept_fact` 在匹配时用"的后一半。
2. **随之作废的既有决定**【作者 17:06:18 确认】：
   - 通用关系 `sub C G G' ⟷ G.carrier ⊆ G'.carrier ∧ G.more = G'.more ∧ C G ∧ C G'`（2026-11-19）。子结构写成各个 concept 自己的实例，如 `group (group.sub G H)`。
   - 实例里的 `more = …`、`more = \<S>.more`，family 成员不许设 `more` 的规则与它的文案。
   - 视图的 row variable，以及靠代入 row variable 搭起来的 hom 层级。每一层自己声明视图并映射到上一层（2.9）。
   - 用户可见的 `C.truncate`、`C.more`、`C_scheme`、`C.extension`、attribute `truncate_cong`、统一规则 `C (P.truncate t) ⟷ C t`，以及 `CONCEPT_TRUNCATE_CONG_PLAN.md` 整份。
3. **读取与打印**【作者 16:16:27 提的做法；读取时自动插入视图、major 链的视图登记成 Isabelle 的 coercion（他 2026-11-30 03:28:01、08:16:12 UTC 在 concept D 的会话里定）与打印规则（他 2026-12-01 15:11:45 UTC 批）已定；
   细节归 concept D，没有还等他定的设计点，5.4】：「我们可以用某种 pretty printing 语法例如简单地把 the ambient chain 隐藏；读取时候通过充足的类型信息判断是否要插入 ambient chain 作为 coercion」。

## 2. 设计

贯穿的例子：

```
concept 'a monoid = carrier :: "'a set" + mult :: "'a ⇒ 'a ⇒ 'a" + one :: 'a + assumes …
concept 'a group = "'a monoid" + inv :: "'a ⇒ 'a" + assumes …
concept 'a comm_group = "'a group" + assumes comm: …
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier + assumes …
concept 'a cring = "'a ring" + assumes cm: "comm_monoid \<S>"
concept_instance int: monoid where carrier = UNIV  mult = "(*)"  one = 1
concept_instance int: ring   where …            （同一个 family，接在 int.monoid 上）
```

### 2.1 类型

- 每个存叶子的 concept 有一个自己的类型，名字就是 concept 的名字，类型参数就是声明的那些：`'a monoid`、`'a group`、`'a ring`、`('a,'b) group_hom`。没有 more 槽，没有 `_scheme`。
- refinement 没有自己的类型：`'a comm_group` 是 `'a group` 的类型缩写（名字留着，标记与 header 按写出来的类型名认 concept）。与现在相同。
  以代入了类型的 concept 作 major parent 而不加叶子的（`natm = "nat monoid" + assumes …`），不写 `(no_type_reuse)` 时同样是 refinement。
- 有 major parent、没有新叶子、写了 `(no_type_reuse)` 的 concept 拥有自己的类型，不是 refinement（1.22；专题计划 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节）：
  `concept (no_type_reuse) 'a topology = "'a set carrier_struct" + assumes …` 的类型照本名印作 `'a topology`，有视图 `topology.carrier_struct`，拥有类型的 concept 的规定全部适用。
  它用在"另一种对象、数据碰巧与 major parent 相同"的时候；"同一种对象、多几条定律"（`comm_group` 之于 `group`）不写它。
- `lemma fixes G :: "'a group"` 说的是所有的群。有序群要用在群的 lemma 上，就经它的视图 `ordered_group.group O`。
- 类型的大小不随层数增长。层级改在项里出现：`monoid.mult (group.monoid G)`。
- 没有共同的 base 类型。每个存叶子的 concept 的类型是一个自己的类型构造子（一次 `typedef`），照本名打印；Isabelle 自己报的类型错误里说的是 `group`、`monoid`。
- 所有这些类型都是 type class `concept` 的实例，由 `concept` 命令在 theory 层做一次 `instantiation`。这个 class 只有一个操作 `concept :: 'a ⇒ bool`，就是今天的谓词 `concept`，在每个类型上定义为读它的隐藏字段。
  - "一个类型是不是 concept 的类型"就是它是不是这个 sort；对一切 concept 类型说话的 lemma 写 `'s::concept`，带着这个 sort。
  - 用 class 而不用单纯的重载：非 class 的常量在更具体的类型上不能有 code equation（`code.ML:678-686`），而 `concept` 今天有 code。
  - `concept` 是命令关键字，所以 class 的名字在外层语法里要加引号（`instantiation … :: (type) "concept"`）；项与类型里照写 `'a::concept`（探针 `probe/Class_Name_Probe.thy`）。
  - 今天"所有 concept 共同的 base concept `concept`"不再是一个有类型的 concept：没有 major parent 的 concept 的谓词直接以 `concept S` 开头；`concept_instance x: concept`（今天允许、没有意义）取消。

### 2.2 major parent 是一个视图

- `concept 'a group = "'a monoid" + …` 定义视图常量 `group.monoid :: 'a group ⇒ 'a monoid`（用 parent 的名字，记作 `C.P`）。
- 它与带 qualifier 的 parent 的视图是同一种常量，parent 的规则也同形。差别有四处：没有 qualifier（下面两条）；它沿用整个结构的隐藏字段（2.5）；
  读取时自动插入、打印时隐藏，不算导入处（5.4、1.10）；它那一层作为一个分量整个存着（2.5）。搜索里它与别的视图一样处理（2.3）。没有 qualifier 的后果：
  - 它的名字（字段、体内的 definition、体内实例）不加前缀地继承下来，header 里它后面不能写 `where`（都与现在相同）；
  - 这个视图没有短名：不进名字表，不是 header 读取上下文里的变量，不是继承来的名字，不是点号字段。
    类型层里视图的 qualifier 是可有可无的，恰好 major parent 的那个没有；凡是给短名的地方因此自然跳过它。
- major parent 照旧不写名字，不放开给它起 qualifier【作者 2026-11-30 08:25:13 UTC「赞同先不放开，major parent 不写名字」】。
  机制上现在已经没有障碍（它是一个视图）；不放开的缘由是"哪个 parent 是 major"今天靠"不写名字"来标，单靠位置不行（`hom` 的第一个 parent `A` 不是 coercion）。
- 群的字段只有一种写法：`monoid.carrier (group.monoid G)`、`monoid.mult (group.monoid G) x y`。`monoid.mult G` 是类型错误（读取时怎样补上视图见 5.4）。
- monoid 的 lemma `monoid ?S ⟹ …` 用在群上，代入的是 `?S := group.monoid G`，结果就是群这边的标准写法，不用复制、不用改写。
  ring 的加法群今天就是这样重用 group 的证明的；现在 major 链也走同一条路。

### 2.3 搜索里的 major parent、`concept_entailment`、header 假设

- **搜索只照字面匹配，靠的是一条不变式**（查算法的裁定，`concept_no_extension_2026-11-29/algorithm_check_ruling.md`）：
  系统自己登记的蕴含（`concept_entailment` 里的 entailment；视图的规则与 `concept (C.q ?c)`；跨 major parent 视图的 header 假设的规则；实例自己的规则；系统存下的带变量的条目）倒着用时只照字面匹配，
  对的是目标写出来的样子，以及经那一步 leap 为 0 的步子到达的目标的 selector-normalized form（下面"目标先照它写出来的样子查表，化成 form 是一步"）。
  所以凡是算 form 的某一步会改写一个站在这条蕴含留作 schematic 的位置之上的常量，它在那里的实例就由同一个函数（下面"由激活补上"里那一句的比较）在填那个位置的项进表的那一刻（声明、激活、条目进表）化成 form 存下，
  这样写成 form 的目标（写在来源上的，或已被 simp 化过的）才对得上；
  没有这样的时刻的地方，目标照视图或实例项写的照它写出来的样子对得上，写成 form 的目标是 2.11 里点名的损失。
  - 会这样改写的步子只有这几种（2.8）：selector 作用在实例上（整个结构项，或参数里的）；被 header 的 `where` 映射的叶子（在任何以那个带 qualifier 的视图开头的项上，变量上也改）；header 的 `where` 整个给出、右边的隐藏字段字面上是 `True` 的节点化成右边（2.8 第 2 项节点的等式，同样变量上也改）；
    实例的视图、整个带 qualifier 的视图化成来源；实例的 `rewrites` 等式；只对谓词 `concept`，去掉头上的 major 链视图。
  - 逐格的结果：`concept_entailment` 里的 entailment 只在最后一种上不交换，由 base 事实与补强补上（下面），视图下面是 schematic 变量时补不上（2.11 第 6 项）；视图的规则与 header 假设的规则在"化成来源"、`rewrites` 与节点的等式上不交换，由激活补上（下面；节点的等式那一种，由声明时化成 form 的激活列表与闸的预测补上，只有节点的等式左边有两层以上的视图、而那个 fact 只由变量站在里层视图之下的规则推出时补不上，补全方案的 D1 打开之后补得上，2.11 第 1 项）；
    实例自己的规则只在 `rewrites` 的左边是实例的应用时不交换，由声明 `rewrites` 等式时的补全补上（下一条；2.11 第 8 项）；
    系统存下的带变量的条目在前五种上都可能不交换：`rewrites` 那一种同样由那个补全补上；
    另四种（selector 在实例上的值、映射的叶子、节点的等式、实例的来源等式）由补全方案补（1.23；它的 D1 至 D4，selector 的值要不要补看 concept E 的对照检查），各自打开之前是 2.11 第 5 项的损失；
    不带变量的条目进表时已化成 form。
  - **声明 `rewrites` 等式时补全**【作者 2026-12-01 14:40:02 UTC 在 concept B2 的会话里：「赞同做"声明时补全"」「接受"证明里临时假设的规则不补"」，concept 0 在它的转录里核过】：
    在一条 `rewrites` 等式那里，包把已存的条目在等式左边的实例照改写之后的样子存下（声明等式时、之后 theory 层的登记时、parent 的等式不同的 theory 开头）；搜索不变，不按等式接。
    证明里临时假设的规则不补。设计在 `CONCEPT_FACT_ENTRY_PLAN.md` 2.5（concept B2 的小组，`concept_rewrites_completion_2026-12-01/report.md`），已实现、合入 `contrib/concept`，代码归 concept B1。
    补全方案（1.23）把它并进 intro table 在 theory 层的补全，并加了深度的规矩：不同声明的等式不在同一条规则的两个互不相干的变量上自动组合，这拿掉了今天的代码做的一件事（补全方案第 6 节第 1 项）。
  - 读结构项的地方三种读法。`Form` 给两样项、各起名字：照项本身的结构项，与它在 major 链视图下面的项；沿 parent 边的判断是下面 xOF 一条的那个函数。
    问"条件记在哪个结构项的隐藏字段里"的，在 major 链视图下面读（类型层的那个函数）：补强与 base 事实要的实例，assumption destruction 的 `parts`、第一阶段的判断、`changed`/`apart`。
    "一个结构项预设了什么"（1.19）不这样读：它沿项头上每一层视图往下走，带 qualifier 的也在内，最下面的项是不是实例项照它的头认（下面"concept 距离只数目标的项没有预设的那几层"一条）。
    问"一条 concept fact 给不给得出另一条"的，沿 parent 边（下面 xOF 一条的那个函数）：补强换不换掉原来那条，xOF、`of_concept`、E 区做副本，"前提说的就是目标自己的结构项时距离保持"，concept 距离里预设的 fact 给得出什么（1.19），
    跨视图的 header 假设的规则在声明时的标记，
    给带前提的激活条目定安全或不安全的那个"声明时的判断"（旧搜索计划 2.3，`CONCEPT_FACT_SEARCH_PLAN.md:418-435`）里"前提 `E' v` 由已得到的 `E v` 给出，`E` 是 `E'` 或它的后代"一问
    （它问的正是这一种，所以跨视图时也沿 parent 边读：前提 `monoid (group.monoid w)` 由已得到的 `group w` 给出；搜索的新计划第 11 节提的，复核之后添的；
    已照这样实现，`contrib/concept` `18b0ccf`，`concept_reasoner.ML` 的 `premises_given` 用 `gives_along_parent_edges`，第 6 节第 12 项）。
    激活列表里的一条"带标记"（下面"由激活补上"、5.13）是另一件事，它问"规则的前提由什么给出"时不沿 parent 边读，只认 `C ?S` 自己，与列表里说同一个结构项、也只带前提 `C ?S` 的另一条经 `concept_entailment` 给出的（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.3"打标记"）：
    带标记的条在激活时可以不存，靠的是它的规则的前提在那个子项的 form 上仍够得着；隔着视图的给出在视图化成来源之后不再成立（上面的不变式），同一个结构项上的照旧成立。
    键、匹配、`[concept_intro]` 拒绝的形状、2.11 末条的两条规则，照项本身读（不去掉视图）。
    经过 concept fact 的循环的判断里结构项的头那个条件（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 5.7 第 2 条，设计、没有实现；已实现的 `forward_loop_detection.ML` 不读 concept fact）也照项本身读：
    头既不是实例常量、也不是 major 链的视图常量。它要的是补强把这条 fact 原样给回；major 链的视图下面不是实例项时，1.17 会另添一条 base 事实。
- **搜索里 major parent 是一个普通的视图**【作者 2026-11-30 08:54:02 UTC，1.11】。目标 `monoid (group.monoid G)` 的结构项就是 `group.monoid G`，键是视图常量 `group.monoid`。
  表里在这个键下有视图的规则 `group ?S ⟹ monoid (group.monoid ?S)`，是系统加的安全规则，与别的视图的规则一样（作者 2026-11-20 定视图的规则都是安全的）；用它之后接着证 `group G`。项自己指出了推理的方向。
  这条规则安全、照字面匹配、不带条件，所以经过它的一步不加距离【作者 2026-11-30 09:06:43 UTC「赞同取"统一"」】。每上一层 major 链是一次规则应用加一个目标，所以每次调用拿起的目标数随层数增长。
- **`concept_entailment` 只留同一个结构项上的 entailment**：refinement 到它的 major parent（共用类型，`comm_group ?S ⟹ group ?S`）、header 里与本 concept 同类型的 `assumes "D \<S>"`、每个 concept 到谓词 `concept`。
  它按类型分成互不相连的小块（除了各自到谓词 `concept` 的那一条），每块是一个拥有类型的 concept 和与它共用类型的各个 refinement。concept 距离就是在一块里沿 refinement 数的步数；
  作者定的各条距离规矩在块内原样适用（08:56:12 UTC「赞同同一类型之内距离在这里仍然要」）。
  对搜索来说，每个结构项带着它的类型那一块，上面挂着关于它的 fact 与规则；不同结构项的小图之间靠规则相连（视图的规则把 `ring.monoid R` 的连到 `R` 的）。
- **跨了 major 链视图的 header 假设进表**【作者 2026-11-30 09:11:56 UTC「确认第 3 点，赞同进表」】：`cring` 的 `assumes cm: "comm_monoid \<S>"` 读进来是 `comm_monoid (ring.monoid \<S>)`。
  header 的一条合取恰好是 `D u`、`D` 是 concept、`u` 是 `\<S>` 外面套着一个以上 major 链的视图时，它的蕴含 `cring ?S ⟹ comm_monoid (ring.monoid ?S)` 作为一条规则放进 intro table
  （它的标记是它实际有的那种保证，声明时用下面 xOF 一条的那个函数定，落在搜索计划 4.2 那张 leap 的表已有的各种里【concept 0 的小组在作者 2026-12-01 06:36:16 UTC 的委托之下定，5.15；concept A1（撤回了它的"一律 `d' + 1`"）、concept B1（放弃了它的"一律 `d'`"）都接受】：
  `V` 最里面那个视图预设的 fact（拥有那个类型的 concept 在视图下面的项上）推得出前提时（本 concept 拥有类型，如 `ocg` 的 `pm`），与视图的规则一样，系统标安全，leap 是 0；
  它与规则的结论一起才推得出前提时（`cring`、`comm_group`），与 `[concept_intro!]` 的规则一样，leap 是 `d'`；
  推不出时（concept 还要别的假设，如再加 `finite (carrier \<S>)`），不安全，leap 是 `d' + 1`【这一种收窄作者 2026-11-30 09:11:56 的"安全"；他 2026-12-01 12:50:20 UTC「同意 concept 还要别的假设时，跨视图的 header 假设那条规则记不安全」，1.18】），
  记在视图常量名下，与视图的规则并列。于是 `comm_monoid (ring.monoid R)` 由它引到 `cring R`；`monoid (ring.monoid R)` 两条都能用（后者多一步块内的 concept 距离）。
  这只对这种形状取消作者 2026-11-20 15:43 的"header 假设的蕴含不进 intro table"（「concept assumption 的蕴含本身 … 不再放入 the intro table 中」，`CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.3）；说带 qualifier 的视图的假设（`X` 有视图 `G: "'a group"` 时的 `comm_group (X.G \<S>)`）照旧只进激活列表。
  这条规则与视图的规则由同一个函数登记（B 区在 concept 声明之后登记视图条目的那个，经 `add_system_entries`；具体由 concept B1 定），写进 theory 部分的东西仍只走一个函数。
  `u` 就是 `\<S>`（`D` 与本 concept 同类型）时照今天，是 `concept_entailment` 里的一条 entailment。这两种形状的假设在别处都仍算 parent 边：xOF 与 `of_concept` 的填法（下面）；它的 concept 的表并进 notation table 时连名字一起并、与那串视图复合（2.10），查找链、名字的盖住照旧认它。
- **类型层的一个函数**管 major 链的视图，建在 `major_chain`（`concept_type.ML:474-478`；本文件的代码行号除另注明外都指 `contrib/concept` `05cb50c`）与 `dest_view` 上。它给三样东西：
  两个 concept 的类型之间的那串视图（`where` 与 family、xOF、D 区的标记与下标、读取时的插入共用）；一个结构项去掉头上那串 major 链视图之后的项；
  定理 `concept (V t) ≡ concept t`（由每个 major 链视图的 `concept (C.P ?S) = concept ?S` 用内核推理接起来，2.5）。
  类型层在 `declare` 里定义类型与视图常量，并把 major parent 的视图登记成 Isabelle 的 coercion（5.4）。
  D 区读取时的那一步另要三样查询（concept D 的规格 3.1）：一个类型构造子归哪个 concept；一个常量是不是 major parent 的视图、属于哪个 concept；一个 concept 的类型构造子。
  refinement 的名字是类型缩写，由 Isabelle 自己展开，类型层不为它另做类型构造子上的对应。
  从写出来的类型名认 refinement 照今天：读的一方不展开缩写地读（`Proof_Context.read_typ_abbrev`），再按名字查类型层的 `get_info`，它对每个 concept 都有一项，refinement 在内
  （header 的读取是 `concept_package.ML:116-126` 的 `dest_written`；C 区读 `if K: "'a comm_group"` 同样，C 区计划 :452）。所以类型层要做的只是照旧给 refinement 留一项；D 区那一步在 Isabelle 展开缩写之后读类型，不问这个（规格 `round6/SPEC_v4.md` :97）。
  登记视图条目的函数还要类型层给两样（concept B1 对着代码提的）：major parent 列在它读的视图分量里，并标出这个视图没有不带条件的 fact `concept (C.P ?S)`。
  两层都把 major parent 的视图与带 qualifier 的并成一种（concept A1 的类型层新计划第 5 节，2026-12-02 经方案评审，裁定 code-3）：
  类型层 `info` 的 `views` 里列着 major parent 的视图，它没有 qualifier；包的分量的种类里，拥有类型的 concept 的 major parent 那条合取（`group S ≡ monoid (group.monoid S) ∧ …`）从 `Major` 并进 `View`，qualifier 同样可有可无；
  refinement 的 major parent 与它同一个类型、没有视图，那条合取说的是结构自己（`comm_group S ≡ group S ∧ …`），仍是 `Major`，是 `concept_entailment` 里的一条 entailment（concept A1 补的，`concept_package.ML:220-224`、`:388`）。
  登记视图条目时，规则取自包的各个 `View` 分量（major parent 的在内；类型层的记录里没有规则），事实 `concept (C.q ?S)` 取自类型层的 `views`、跳过没有 qualifier 的那一个。
  `declare_activation` 读 `View` 分量的那一处今天把视图的规则管得到的合取留在列表外；照 5.13，这些合取（major parent 的在内）留在列表里、带标记。
- **`concept t` 的 form**（搜索里还要看到视图下面的地方有两处：谓词 `concept` 的目标，与条目的 base 事实）：只对谓词 `concept`，算 form 时把结构项头上的 major 链视图去掉，做两次，次序是：β-η、去掉、selector Simpset、β-η、去掉。
  每一步用的是上面那条定理，不是在 `concept t` 上跑 selector Simpset；代码的形状与今天的 `strip` 相同（concept B1 对着 `fixed_form` 核过）。
  前面那一次不能省：否则 selector Simpset 先把 `ring.monoid int.ring` 化成 `int.monoid`，由 `ring int.ring` 就得不到 `concept int.ring` 了。
  补强与 assumption destruction 要的实例，用类型层的那个函数从条目的结构项（已在 form 里）去掉头上 major 链的视图读出，不照项本身读；这样它们照旧穿过 major 链的视图。
  （从条目的 base 事实里读给出同一个项，不另算；concept B2、concept B1 2026-12-02 提的，concept 0 认可。）
  - 补出的条目换掉原来那条、沿用它的标记，判据穿过视图时这样读：`D u` 沿 parent 边推得出原来那条的结论 `C (V u)`（`V` 是 `u` 外面那串 major 链的视图；与 xOF 用同一个函数）。
    今天代码判的是 `concept_entailment` 有从 `D` 到 `C` 的 entailment、而且 form 里不留截断；跨了视图，那一条 entailment 没有了，原来那条由视图的规则与 header 假设的规则从 `D u` 推回来，
    所以照作者的规矩（补强出来的条目的标记，2026-11-21 07:22；"原来那条若被它蕴含就不留"）沿用原来的标记，原来那条不留。
    例：`[concept_intro!]` 的 `P ?H ⟹ monoid (group.monoid (G.sub ?H))` 进表的只有 `P ?H ⟹ group (G.sub ?H)`，仍标 `!`；`group (G.sub K)` 上它与实例自己的规则并列，与今天相同。
  - **条目说在 major 链的视图上、视图下面不是实例项时，把 base 事实也放进表**【作者 2026-12-01 06:36:16 UTC「补上」，1.17；第四轮评审的 C1】：
    一条进表的条目，结构项是 `V u`（`V` 是一串非空的 major 链视图，`u` 不是实例项）时，同时放进它的 base 事实 `concept u`（`Form.base_thm` 本来就算它），带着条目的前提；
    带前提的照作者 2026-11-21 07:22 的规矩标不安全，原来那条留着；不带前提的沿用条目自己的标记（标记对不带前提的条目不起作用）。`u` 是实例项时补强已经给出 `D u`，不必再放。
    `u` 的头是带 qualifier 的视图时也不放：表里已有不带条件的 `concept (C.q ?S)`。
    所以带前提时它的 leap 总是 1，今天那一行是 2：不安全的 `P ?x ⟹ monoid (group.monoid (f ?x))` 与 `Q ?x ⟹ concept (f ?x)`，目标 `concept (f a)`，今天得到 `Q a`，以后 `P a ∨ Q a`。只差排序。
    没有它，手里只有 `monoid (group.monoid G)`（`G` 是变量）时，目标 `concept G` 证不出（条目在 `group.monoid` 名下，目标在 `G` 名下）；今天证得出。
    有了它，`concept (V t)` 与 `concept t` 由同样的 fact 与规则证得出，在目标与条目两边都成立。结构项在 major 链视图下面是 schematic 变量的规则（每个视图自己的规则，也有用户的 `Q ?G ⟹ comm_monoid (group.monoid ?G)`）给出的 `concept ?S` 头是变量，照旧不进表（2.11 第 6 项）。
    它越过作者 2026-11-21 05:09 的「只对实例造的结构补，视图不补」：那句话的理由（视图没有自己的条件）对 major 链的视图不成立，它带着整个结构的隐藏字段。
- **键**：照结构项自己的头读，不去掉视图。一个视图上的所有目标共用视图常量这一个键。
  搜索计划 2.5 的相连的键与"在 `super` 参数的键下再查一次"都是为靠截断转换服务的，随它去掉【concept 0 的小组在作者 2026-12-01 06:36:16 UTC 的委托之下定，5.15】：
  键是头上常量的函数，相连的键下取到的条目头上是另一个常量，照字面永远对不上；它们原来给的（目标在实例上、条目在来源上）现在由目标的 form 落在来源上给出。
  去掉的是 `Links`、`linked_keys`、`super_param` 与 `entries_for` 里的那两处；实例记着的来源留着，视图的等式要它。
  family 的成员按自己的常量定键，不再共用 family 的名字（今天 `Concept_Type.key_of` 给的是 family 的名字：旧搜索计划 2.1，作者 2026-11-19 13:23 UTC 定的，为的是靠截断转换把一个成员上的条目用到另一个成员上）
  【concept A1 定，作者 2026-12-02 05:16:46 UTC 在它的会话里听了这一问之后：「交给你自决」，concept 0 在它的转录里核过；搜索的新计划第 2 节第 2 项】：
  理由与去掉相连的键相同，另一个成员名下的条目头上是另一个常量，照字面永远对不上；搜索的结果不变，按键取出的候选变少。
- **搜索里不按等式接**【作者 2026-11-30 03:35:39 UTC「确认三问都不做」，5.7】：匹配只有照字面一种。今天"靠截断转换"的那一支（`match_rule` 调 `Concept_Type.truncate_eq`）整个删去，
  `Converted`、`extra` 与 leap 里"到得了"那一位随之没有了（匹配总是照字面的）。正规化全交给 simp 与 selector Simpset（2.8 第 3 项）；
  同类型的两个名字（`sub.comm_monoid G H` 与 `sub.monoid G H`，`zadd` 与 `int_add.group`）搜索当作不同的结构，要接由用户按名字取等式，或自己写一条 `[concept_intro]` 规则。
- **`[concept_intro]` 规则结论的形状**：`… ⟹ monoid (group.monoid ?G)` 的头是常量 `group.monoid`，可以登记，与结论写在别的视图上的规则一样；头是变量的（`… ⟹ comm_group ?G`）照旧不许（5.11）。
- **与今天不同的一处行为**（concept A1 在纸上核的）：隔着 major parent 视图的安全规则变得与目标自己那一层的规则一样近。
  例：目标 `monoid (group.monoid t)`，`t` 不是实例；U 是用户的不安全规则，结论就是它，条件 `Q`；R 的结论是 `group t`，条件 `P`。
  R 不安全时，今天用户得到 `Q`，以后得到 `Q ∨ P`；R 标了 `!` 时，今天两者并列得到 `Q ∨ P`，以后 R 独自胜出得到 `P`。手里有不带条件的 fact 时没有变化。
  这是作者 2026-11-20 03:53 给视图定的"视其为等价"用到 major parent 上；他 2026-11-21 07:22 赞同的实例上的那条数法照 1.19 推到了视图上（下面"concept 距离只数目标的项没有预设的那几层"），视图的规则那一段距离恒为 0 是它的特例。
  跨视图的 header 假设的规则按上面的标记，连同下面那条数法，与今天不同的三处（concept 0 的小组在纸上核的），与上面同一种：
  目标就是它的结论、另有一条不安全的规则直接证它时（`[!] P ?x ⟹ cring (r ?x)`，不安全的 `W ?x ⟹ comm_monoid (ring.monoid (r ?x))`，目标 `comm_monoid (ring.monoid (r a))`），今天并列得到 `P a ∨ W a`，以后 `P a` 独自胜出；
  拥有类型的 concept 上，目标比 header 的结论弱、视图的规则又给不出时（`ocg` 的 `pm: "PQ_monoid \<S>"`，目标在 `P_monoid` 上），`!` 的 `ocg` 规则独自胜出。
  目标自己的项预设了规则的前提、规则自己的项没有预设时（`ocg` 在 `comm_group` 之上，目标 `Q_monoid (group.monoid (ocg.comm_group (h a)))`，`[!] K ?x ⟹ ocg (h ?x)`，不安全的 `Z` 直接证目标），
  今天得到 `Z a`，以后得到 `K a`，与弱一层的目标相同。
  视图是带 qualifier 的（`ring.monoid (X.cr s)`）时以后得到 `K`，与今天相同（裁定 5.2 的表）。
- **concept 距离只数目标的项没有预设的那几层**【作者 2026-12-01 12:50:20 UTC「同意 把 2026-11-21 07:22 的数法推到视图上」，1.19；concept A1 的说法】：
  一个结构项预设了什么：实例项预设它所声明的 concept（搜索计划 4.2"实例造的结构上，实例所声明的 concept 及其祖先之间的层数不计"，concept A1 提的；作者 2026-11-21 07:22「赞同 concept 距离的数法加了一条」），
  视图 `C.q w` 预设 `C w`（他 2026-11-20 给视图定的"视其为等价"），以及这些沿 parent 边给得出的。
  读法是沿项头上那串视图一层一层往下：每一层视图 `C.q w` 预设 `C w`，最下面是实例项时再加它所声明的 concept（沿 `dest_view` 走过每一层视图，带 qualifier 的也在内，最下面的项是不是实例项照它的头认）。
  例：`group.monoid (ocg.comm_group (h a))` 预设 `group (ocg.comm_group (h a))` 与 `ocg (h a)`，所以也预设 `comm_monoid (group.monoid (ocg.comm_group (h a)))`；整串去掉之后的 `h a` 什么都不预设。
  一条规则用在一个目标上的 concept 距离，只数目标的项没有预设的那几层；"前提说的就是目标自己的结构项时距离保持"读作"目标连同它的项预设的，给得出前提"。
  于是 2.3 第一条里那两处读法的修正（`keeps`、concept 距离）是这一条规则的两面；视图的规则那一段距离恒为 0，跨视图的 header 假设的规则上面三种标记里的第一种是它的推论。
  对用户：不安全的用户规则用在预设了更强的 concept 的项上少记一个 leap（如结论在 `comm_monoid (group.monoid (ocg.comm_group ?x))` 上的不安全规则用在 `monoid (group.monoid (ocg.comm_group O))` 上），
  与他 2026-11-21 对实例接受的同向（搜索计划 4.2「`d'` 由 1 变成 0…这是更准的数」）；在视图上，它只在"视其为等价"已经说两个 concept 在那个项上是同一件事的地方降距离。
  在实例项上，这个读法与他 2026-11-21 07:22 赞同的那条数法有两种情形不同，两种都数得更少（实例所声明的 concept 与规则结论的 concept 互不为祖先时；一条同类型的 header 假设给出一条更短的路时）；
  用它是 concept A1 在作者 2026-12-02 04:47:11 UTC 的委托（「问题 A 交给你自决，最好 run Opus agent(s) 讨论一下」）之下定的（搜索的新计划 5.2，两种情形的例子在那里；第 6 节第 8 项）。
  超出裁定 5.2 那几行的排序变化没有逐个走过。
- **目标先照它写出来的样子查表，化成 form 是一步**【作者 2026-12-01 12:50:20 UTC「采用目标也按它写出来的样子查表」，1.20；做法是 concept A1 建议的那一种，细节在它的搜索的新计划第 4 节，2026-12-02 经小组评审】：
  目标按它写出来的样子（selector Simpset 之前）定键、照字面匹配；form 与写出来的样子不同时，除了对得上写出来的样子的规则，再多一步系统的、leap 为 0 的步子，唯一的前提是 form 那个目标（照 form 写，所以它的 form 就是它自己），规则就是 form 带着的那条等式。
  目标每一种写出来的样子都通到 form 那一个目标；form 那个目标是一个键，在每个距离上进一次，一个键的步子取自它第一次被交来的时候（与今天的消条件一样；搜索的新计划 4.7）；带条件的解共用。不拿任何等式去对别的条目，不是 5.7 否掉的三问。
  - 例：`comm_group (osub (osub G K1) K2)` 写出来是 `comm_group (ocg.comm_group (osub (osub G K1) K2))`，对上 ocg 的视图的规则，接着证 `ocg (osub (osub G K1) K2)`；它是实例项、不被整个改写，osub 自己的规则用两次，到 `ocg G`。
    `comm_monoid (group.center (ring.add R))` 写出来是 `comm_monoid (group.monoid (group.center (ring.add R)))`：comm_group 的 header 假设的规则，center 自己的规则，`ring.add` 的视图的规则，到 `ring R`。
  - 它补上的：目标照视图或实例项写的时候，2.11 第 1 项、第 2 项里的 `[concept_intro]` 规则、第 5 项、第 8 项，与第 3 项里"写在实例的视图上"的那一种。
    它补不上的：目标照来源写的、或到手时已经被 simp 化成 form 的（它写出来的样子就是 form）；所以激活时存下（下面）与 base 事实照旧要，2.11 各项对这样的目标照旧。
    照写出来的样子交到搜索手里的，是方法 `concept_fact`、attribute `[[concept_fact "…"]]` 与 `of_concept`，以及搜索自己从规则前提造出的子目标。
    经 `simp`、`auto` 到的目标（simproc `concept_fact` 收到的：要关掉的子目标、改写规则的 concept 条件）参数已先被 simp 化过（simp 自底向上），属于"到手时已被 simp 化成 form"的那一种，1.20 对它们没有用
    （第五轮评审查出的；作者 2026-12-01 采用 1.20 时只听到"已被 simp 化过的目标不受益"，已另向他说明）。
  - 要留意的（concept A1 列的，复核时添过几条）：
    - 在一次搜索里目标按它的 form 认，与今天一样
      【作者 2026-12-02 05:09:19 UTC 在 concept A1 的会话里：「按算：就此打住，不证 Y」「不用跑 agent team 了」，concept 0 在它的转录里核过；
      问的是：正在证目标 X 时，某条规则的前提 Y 的 form 就是 X 的 form，算不算回到了 X。它推翻搜索的新计划那一轮评审的意见】：
      一个写出来的样子与 form 不同的目标，它的 form（连同那里成立的假设）与它这一支上正在证的某个目标的相同时，只经它的 form 试：只有通到 form 那个目标的那一步，对得上它写出来的样子的规则一条不试。
      form 那个目标若就是正在证的那一个，就等它、取它的解
      【作者 2026-12-03 02:54:27 UTC 在 concept A1 的会话里确认：「好，这种情形下 Y 只经形式试，接受"从形式引回另一种写法的规则不起作用"这个写明的限制」，concept 0 在它的转录里核过】。
      写法、理由与试过而否掉的两种做法在搜索的新计划 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 4.5、4.6。
    - 随之的一条限制（点名在 2.11 那张清单的末段）：从一个已经是 form 的目标引回它的另一种写出来的样子的用户规则不起作用（它的前提的 form 就是正在证的目标的 form，只经 form 试，也就是等正在证的目标自己）。
    - 键变多，记入 `concept_fact_goal_limit` 的目标变多。按 form 定键的表（解法表，`CONCEPT_FACT_CACHE_PLAN.md` 9.3 与第 3 节的表）改成按目标自己的命题定键
      （按写出来的样子定键的目标是它写出来的样子，form 那个目标是 form；搜索的新计划 4.3）；
      `WITH_CONCEPT_CACHE_PLAN.md` 里调用的缓存的键本来就是交给搜索的命题、按写出来的样子比，不用改（搜索的新计划 4.6）。
    - `entries_for`、`match_rule` 要能拿目标写出来的样子（concept B1）；推导里目标不再带 form 这个字段、多出那一步（`Intro.Goal`、`goal_thm`、`map_derivation`、测试的打印），与搜索的重写一起做。
    - 谓词 `concept` 的目标，它写出来的样子取在去掉头上的 major 链视图之前（concept A1 定，搜索的新计划 4.9）：
      只登记了 `Q ?G ⟹ comm_monoid (group.monoid ?G)` 时，目标 `concept (group.monoid G)` 照写出来的样子证得出，它的 form `concept G` 碰不到这条规则。
    - form 那个目标按它自己的项算预设（上面那条数法）；目标写出来的样子预设得更多时，那一部分不带过去（concept A1 定，搜索的新计划 5.5）；只影响排序。
  - 没有核的：这个做法是查算法时一个攻击者提的，裁判在上面两个例子上走过，concept A1 从代码推过代价；它作为搜索的新计划第 4 节经过一轮小组评审（2026-12-02，`concept_search_section4_review_ruling_2026-12-02.md`），
    其中 4.5 之后由作者改定（上面"要留意的"第一条），它的代码经过搜索的代码评审，定成"只经 form 试"。做到哪一步、试了什么见搜索的新计划的文件头与第 9、10 节。
- **目标的 form 被 selector Simpset 挪到来源上的地方，由激活补上**【concept B2 的小组在作者 2026-11-30 10:19:54 UTC 的委托之下定，作者 13:35:23 UTC 批准，5.13】。
  视图的规则挂在视图常量名下，碰不到已挪到来源上的目标；所以这样的 fact 要在激活时存下。规则是两句：
  - 一个 concept 的激活列表留着声明时那次遍历找到的每一条，视图的 fact 与跨 major parent 视图的 header 假设也在内；
    补强那一步放进表的 base 事实（1.17）不算一条（concept B1 2026-12-02 提的，concept 0 认可；论证的）：带出它的那一条每次存下时补强照样做出它；那一条带标记而不存时，它的规则的前提给得出这条 base 事实；
    那一条的视图被挪到来源上时，用到的等式以 `concept u` 为条件或 `u` 的隐藏字段字面上是 `True`，所以 `concept u` 在那里本来就证得出；
    其中"声明时登记的某条规则从列表的其余部分够得着"的条打上标记，记下那条规则跨了几层视图；给出规则前提的那另一条，自己也得只带前提 `C ?S`
    【concept 0 与 concept B2 定，方案评审提的。作者 2026-12-02 15:58:49 UTC 听了说明之后：「加了有什么代价吗？没有的话为啥要来问我呢？」，concept 0 据此自决：加】。
    没有这个要求时，那另一条多带的条件（`Y ?S ⟹ Y.b ?S ⟹ group (Y.g ?S)` 里的 `Y.b ?S`）会成为本来无条件的 `monoid (group.monoid (Y.g ?S))` 的条件。代价：这种形状的条每次激活多存一条。
  - 一次激活存下带标记的这一条，恰好在它的 form 不同于"那条规则的结论，代在规则的前提所说的那个子项的 form 上"的地方；别处不存。
    那个子项在一次激活里记下的 form 可以不止一个（先存下的条让后面的条件证得出），与其中任何一个不同就存【更正：concept B1 的移植查出只比最后一个会丢一条 fact，concept B2 2026-12-02 14:18:22 UTC 报过作者、说不同意就退回】。
    带标记的条什么情形下跳过、连实例化都不做（这个判断叫闸，第 0 节；写法以 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节为准，代码是 `contrib/concept` `b4373ba` 里的 `fate`）：
    - 正在声明一张列表的那次遍历里不跳过，每一条都化成 form（列表存的就是 form）。
    - 快的那一步【作者 2026-12-05 01:36:25 UTC 批，见文件头】：被激活的结构项的骨架是变量（变量、普通常量、`F x`）、它的 form 不随上下文变、selector Simpset 里别的规则对不上列表与结构项里的常量、这一条里没有实例常量时，带标记的条全部跳过。
    - 其余由闸照预测逐条判：看这次激活为"规则的前提说的子项"记下的 form，在它之上这一条的视图还会不会被改写，不会才跳过。
      这一条或被激活的结构项里有没有实例常量，在闸里不再单独起作用；只有快的那一步还看这一条里有没有实例常量【作者 2026-12-05 15:04:47、16:18:37 UTC，见文件头】。
    原先批的两条条件（这一条与被激活的结构项都不含实例常量；被激活的结构项里没有带节点的等式的带 qualifier 的视图）都已换掉；它们在被 header 的 `where` 映射的叶子上与左边只有普通常量的 `rewrites` 等式上会漏（第 6 节第 14 项），预测管得到这两处。
    预测管不到、会少存 fact 的三种情形，作者看了跑出来的例子之后逐条接受了（见文件头；例子在 B 区计划第 7 节）：同一个项上两条改写、带条件的那条在激活中途才成立；
    selector Simpset 的步数上限截停了化简；被上限拦下的工作在上下文的 selector Simpset 多了一条等式之后才接着做。
    向前用的规则对得上的条，激活不跳过【作者 2026-12-06 06:13:28 UTC 在会话 concept B1 里给的规矩，08:02:45 UTC 确认，concept 0 在它的转录里核过；B 区计划第 7 节第 6 项】；它与向前用的规则一起做，`b4373ba` 里没有。
  - 例 1：`int_add.ocg` 接在 `int_add.group` 上面，`ocg.comm_group int_add.ocg = int_add.group`。激活 `ocg int_add.ocg` 时，这一条 `comm_group (ocg.comm_group ?S)` 的 form 是 `comm_group int_add.group`，
    规则的结论代在 `int_add.ocg` 上是 `comm_group (ocg.comm_group int_add.ocg)`，两者不同，存下。之后目标 `comm_group int_add.group` 直接对上它。
  - 例 2：`cring int.ring` 激活时，这一条 `comm_monoid (ring.monoid ?S)` 的 form 是 `comm_monoid int.monoid`，与 `comm_monoid (ring.monoid int.ring)` 不同，存下。
  - 例 3：激活 `comm_group (group_hom.GA h)` 时，这一条 `comm_monoid (group.monoid ?S)` 代进去之后被节点的等式挪成 `comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))`，与规则的结论不同，存下。
    宿主自己的列表在声明时已化成 form，所以 `assume "group_hom h"` 什么都不多做。要看的是整个被激活的结构项，不只是它的头（`comm_group (ring.add (X.R s))`，`X` 的 header 写 `R: "'a ring" where add.monoid = M`）。
  - 没有来源的地方（family 里只有 `int_add.group` 时的 `monoid (group.monoid int_add.group)`）两者相同，不存，照旧由视图的规则去给。
  - 补充激活（补强换了 concept 的激活结果，再用新的那个 concept 的列表激活一次）里，先照今天去掉两张列表给出同一条的，剩下的带标记的条同样过闸与上面的比较。
  - 跨视图的 header 假设的规则的三种标记（上面），声明时只用定义给出的 entailment 判，用户登记的 entailment（形如 `C ?S ⟹ D ?S` 的引理登记的）不参与（concept A1 2026-12-02 提的：否则标记取决于声明那一刻登记过哪些）。
- xOF 与 `of_concept` 照 A 区计划现在的规定（xOF 一节，作者 2026-11-21 至 11-23 定）先把 fact 变成前提的谓词再填，沿 parent 边：同类型的沿 `concept_entailment`；跨类型的，结构项外面那串视图由类型层的函数给，
  谓词沿"声明登记在视图上的规则"走（每个视图的规则，major parent 的在内，与每条跨 major parent 视图的 header 假设的规则；就是上面登记视图条目、B 区打标记读的那个函数给出的），其间接 `concept_entailment` 里的 entailment。
  补强的判据（上面）问的是同一件事，用同一个函数。
  `monoid.assoc[xOF g]`（`g: group G`）得到 `?S := group.monoid G`。
  `comm_monoid` 的 lemma 用 `[xOF c]`（`c: cring R`）经 `cring ?S ⟹ comm_monoid (ring.monoid ?S)` 得到 `?S := ring.monoid R`。
  - 只管"后代的 fact 填祖先的前提"；前提的谓词是变量（`?C ?G`）时照 OF 普通地合一（作者定的）。
  - 要填的前提的谓词是 `concept` 时：用 `concept (V t) ≡ concept t` 把头上的 major 链视图全部去掉，再不改写地匹配；前提的参数是变量（`concept ?S`）时去到变量的类型为止：
    它的类型是 sort `concept` 的类型变量时全部去掉，填进去的是结构本身（`?S := t`）；是某个 concept 的类型时，填进去的是结构外面套上从它的类型到那个类型的那串视图（类型层的函数给）。
    这样 `s: monoid (group.monoid (group.sub G H))` 照旧填得上 `concept (group.sub ?G ?H)`。E 区做副本的函数同样。
  - xOF 已合入 session `Concept`（`contrib/concept` `eec2535`，2026-12-09：从 Minilang 的 xOF 移来的 `rule_attributes.ML`；
    concept 前提由 `concept_package.ML` 的 `fill_concept_premise` 填；测试 `tests/Rule_Attributes/Xof_Test.thy`）。它是否句句照这里做，concept 0 没有核。

### 2.4 谓词、相等

- `group S ≡ monoid (group.monoid S) ∧ ⟨group 的假设⟩`，与今天的 `group S ≡ monoid S ∧ …` 同形（`concept S` 含在 `monoid (group.monoid S)` 里，2.5）。
  没有 major parent 的 concept 直接以 `concept S` 开头。refinement 照旧：`comm_group S ≡ group S ∧ ⟨comm⟩`。
- parent 的规则 `group.monoid: group ?S ⟹ monoid (group.monoid ?S)`，与带 qualifier 的 parent 的规则形状相同。
- `C.equality`【已定，1.8】：沿用作者 2026-11-17 批的形状，去掉 `more`：前提逐个列 major 链上每个带名字的字段、每个带 qualifier 的视图整体。
  `group x ⟹ group y ⟹ monoid.carrier x = monoid.carrier y ⟹ monoid.mult x = monoid.mult y ⟹ monoid.one x = monoid.one y ⟹ group.inv x = group.inv y ⟹ x = y`
  （字段里的 major 链视图打印时隐藏；项里是 `monoid.carrier (group.monoid x)`）。挂 `[intro?]`。

### 2.5 隐藏字段【major 链的视图沿用整个结构的隐藏字段：作者 2026-11-30 已定，5.0】

- 一个结构只有一个隐藏字段，存实例的 `if` 条件的合取；它在这个结构自己的类型里（今天在 base 那一层），由 `concept` 读出。
- major 链的视图不动它：`concept (group.monoid x) = concept x`。这是视图定义里就有的，不带条件。带 qualifier 的视图照旧，重建出来的值隐藏字段是 `True`。
- 今天凡是对截断成立的，对 major 链的视图原样成立：
  - `monoid (group.monoid S)` 给得出 `concept S`；谓词的定义与今天同形，`group S ≡ monoid (group.monoid S) ∧ ⟨group 的假设⟩`。
  - 带 qualifier 的视图上的无条件事实 `concept (C.q ?c)`（作者 2026-11-17）照旧。
  - 补强与 assumption destruction 穿过 major 链的视图，如同今天穿过截断：`monoid (group.monoid (G.sub H))` 带着 `G.sub H` 的条件。
    它们靠的是：由一个条目得到的 base 事实是 `concept u`，`u` 是条目的结构项去掉头上 major 链视图之后的项（2.3"`concept t` 的 form"）。xOF 的填法见 2.3。
  - 定理 `concept (V t) ≡ concept t` 有四处用：`concept t` 的 selector-normalized form；xOF、`of_concept` 与 E 区做副本时填 `concept (…)` 前提；
    类型层陈述一个来源的条件时写在来源头上的视图下面（这样命令交来的蕴含 `concept (实例项) ⟹ concept S` 照旧对得上 `add_implication`，ordered_group 的块里的实例写 `group = \<S>` 时来源是 `ordered_group.group \<S>`）；2.8 第 4 项。
- **实例的视图与它的来源**之间的等式，就是今天"沿来源走一步"的截断等式，把截断换成视图。一般的说法：`X` 是实例，`s` 是它在节点 N 上的来源，
  对从 `X` 的类型到 N 或 N 下面的节点的每一串非空的 major 链视图 `V`，有 `V X = V' s`，`V'` 是从 `s` 的类型到同一个节点的那串视图。
  所以来源隔着两层以上（family 在中间一层没有成员，或 `ordered_group` 的节点上写 `monoid = t`）、带 `if` 的 refinement 成员的视图（`group.monoid (sub.comm_group G H)`）都在内。
  存的是每个实例在来源那个节点上的一条等式，更深的节点由同余得到。带什么条件照旧看隐藏字段（A 区计划 3.5）：
  - 两边的隐藏字段都是字面上的 `True`（不带 `if` 的全局实例）时不带条件：`ring.monoid int.ring = int.monoid`。
  - 否则各带各的 `concept _`；存着"实例成立则来源成立"这条蕴含（`add_implication`，family 里总有）时只带实例那一个：
    `concept (sub.group G H) ⟹ group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`。
  - 与今天不同的只有一点：等式两边是同一个类型。所以它在任何常量下面都能用（普通的同余），不需要 truncate congruence rule。
- 来源与实例同一个类型的情形（带条件的 refinement 成员、refinement 的 concept 上、`P` 与它共用类型的 `P = t`（`comm_group` 上的 `group = t`；`acg = "'a comm_group" + …` 上的 `group = t` 隔两层 refinement，同样）、`名字: "t"`、盖住整个结构的 `= t` 与 `others = t`）：等式是 `X = s`，`s` 是来源；
  `名字: "t"` 的 `t` 是后代类型时，来源是类型层套上视图之后的 `V t`（2.6），等式是 `X = V t`。带什么条件与上面视图的等式是同一条规矩（A 区计划 3.5）：
  某一边的隐藏字段是字面上的 `True` 时那一边的条件当场消掉；存着"实例成立则来源成立"的蕴含时（family 的成员；`名字: "t"`，由第一条 `名字` 条件做出；体内实例的 `P = \<S>`）只带 `concept X`；
  其余（`P = t` 而 `t` 不是宿主、`= t`、`others = t`）两边各带各的：`concept X ⟹ concept s ⟹ X = s`。
- 整个带 qualifier 的视图由一个项 `K` 给出时照今天：`concept K ⟹ C.q (inst) = K`（`K` 的隐藏字段是 `True` 时不带条件）。
- 这个视图 `C.q` 下面的节点有节点的等式时（2.8 第 2 项），节点的等式从 `C.q X` 下面化到的每一个节点，类型层各记一条来源，是 `K` 下面对应的那个节点，带什么条件照上面：
  `X: group_hom where GA = K` 时 `MA (monoid_hom X)` 的是 `group.monoid K`，`SA (semigroup_hom (monoid_hom X))` 的是 `monoid.semigroup (group.monoid K)`，
  `hom.A (semigroup_hom.hom (monoid_hom.semigroup_hom (group_hom.monoid_hom X)))` 的是 `semigroup.carrier_struct (monoid.semigroup (group.monoid K))`；
  `X: monoid_hom where MA = int.monoid` 时是 `SA (semigroup_hom X)` 与 `hom.A (…)` 两条。离 hom 第 j 层的视图记 j 条；只记一层的话，下一层的节点的等式与它化不到一处。
  实例接在 family 的成员上、那一层已有来源时（接在 `Y: monoid_hom` 上），`monoid_hom X` 先化成 `Y`，这些来源不触发，`MA Y` 与 `group.monoid K` 仍是同一个节点的两个名字，与不加节点的等式时相同（第 3 节）。
- 一个实例的来源对"换名"与"派生"封闭（类型层计划第 13 节第 1 处）。做出来的来源存不存【concept 0 2026-12-12 定，5.17 末】：
  - 路径还能再换名的不存（它只是中间一步）。
  - 路上（它的路径的一段不空的真前缀上）有一条来源、而那条来源的等式在这个实例上不带前提时不存：那条总是先用上，下面的节点永远碰不到。
    "不带前提"是那条来源的项、和它的路径作用在实例上的项，隐藏字段都字面上是 `True`（`concept_holds` 两样都成立）。
  - 路上的来源带前提时照存：前提证不出时，由下面这条接上。子句给出的来源都存。
  - 同一条路径上做出几条项不同的来源时，照旧存第一条"项的隐藏字段是 `True`"的，没有才存第一条。
- 存法（实现，归类型层；照 concept A1 的类型层新计划 `CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md` 2.1，concept 0 同意）：每个拥有类型的 concept 只做一次 `typedef`，
  表示类型是"第一个分量 × 自己的叶子与没被 `where` 给出的视图叶子"的平衡积；第一个分量在有 major parent 时是 major parent 的类型的一个值，没有 major parent 时是隐藏字段（`bool`）。
  major parent 的视图就是取第一个分量；隐藏字段在 major 链最里面那个 concept 的第一个分量里，所以 `concept (C.P x) = concept x` 就是 `concept` 在这个类型上的定义反过来，不带条件。
  它与此前写在这里的存法（隐藏字段配上一个内部的"层"类型，视图取出分量再配上隐藏字段重建）给出同构的类型，少一半 `typedef`；探针 `concept_A_prototype/noext_probe/Storage_Probe.thy`（会话 HOL，没有接 `concept_type.ML`）。

### 2.6 `where` 的各种写法

今天的分工（`CONCEPT_INSTANCE_WHERE_PLAN.md` 第 2 节的表）与新设计下的读法：

| 写法 | 今天的意思 | 新设计 |
|---|---|---|
| `f = v` | 给一个字段 | 不变 |
| `P = t`（左边是 major 链上一个 concept 的名字，第 0 节） | major parent 那几层的字段取 `t` 的，不带 `t` 的条件 | 不变（5.3） |
| `q = t`（整个视图由一个项给出） | 视图的字段取 `t` 的 | 字段取 `t` 的，不变（5.3）；`t` 是后代类型时由类型层套上视图（下面，5.16） |
| `others = t`、concept 后面的 `= t` | 没写的字段取 `t` 的，不带条件；类型层从值上认来源 | 不变；认出的来源照 2.5 |
| `名字: "t"` | 全部字段取 `t` 的，带条件，结果的类型取 `t` 的 | 意思不变；结果的类型是所声明的 concept 的类型，5.9 |

- major 链上 concept 的名字在 `where` 里只是左边的路径段，不是项；右边裸写的 `monoid` 仍只是谓词（1.22）。
  直接的 major parent 的名字与原先的 `super` 同义，更远的祖先的名字是连着走几步：`ordered_group` 的节点上 `monoid = t` 与 `group.monoid = t` 同义。
- 整节点由一个项给出时，项的类型可以是这个节点的类型，也可以是 major 链上更靠后代的类型：**类型层自己**套上从项的类型到节点的类型的那串视图（用 2.3 里类型层的那个函数），没有这样的一串就是普通的类型错误。
  这一步不靠 5.4 的读取。`ordered_group` 体内的 `where group = \<S>` 是 `group = ordered_group.group \<S>`；`ord = g`（`g` 是格）读成 `ord = lattice.order g`，用户不用自己写。
  `q = t`（整个带 qualifier 的视图由一个项给出，header 的 `where` 在内）的 `t` 是后代类型时也由类型层套上视图
  【concept 0 定，作者 2026-12-01 15:20:44 UTC 委托：「这个交给你自决了，如有需要可以 run Opus agent 讨论一下」，5.16】。
  它取代他 2026-11-21 02:55 对 concept A1「是的」的规矩（A 区计划 3.5 与第 11 节第 12 项）：整个视图由一个项给出时项的类型要与视图的类型相同，用户自己写，系统不替他做。
  `P = t`、`名字: "t"`、family 的成员套上视图已有他的话（A 区计划「赞同不管，super = t 照旧」；1.21；5.9）。
- header 里的 `where`（整节点映射到 `\<S>` 的一部分）同样处理。

### 2.7 实例与 family

- family 的成员接在已有成员上，就是 major 链上那个节点的字段整个取自它（隐藏字段是成员自己的，2.5）。C 区计划 5.6"继承按 record 的层定"里的"层 L"读作"major 链上那个节点"；找来源的规则不变。
- 这一步由类型层做：成员的参数是结构时，每个参数套上它自己的那串视图再交给来源，`sub.group G H` 的来源是 `sub.monoid (group.monoid G) H`。
  今天类型层是对一次类型匹配之后直接搭 `a.P 参数`（`concept_type.ML:3957-3985` 的 `member_at`），新设计在搭的时候加上视图。
- 作者 2026-11-21 定的 family 类型规则（新成员截到 L 之后恰好是 `a.P` 的类型）不再需要单独立一条：接在成员 `a.P` 上就是隐含的 `P = a.P 参数`，
  它的类型条件就是普通的类型检查——`a.P` 作用在成员的参数上（每个结构参数套上它的那串视图）这个项通得过类型检查，类型是成员那个节点的类型。
  今天要单独立，是因为 scheme 类型上"类型相同"要说清哪一边的类型变量可以代入、more 槽怎样算；这些随 more 槽没有了。
  仍然留着的两点（作者 2026-11-21 定的，与类型无关）：接在哪个成员上，先按 concept 与 family 定，不看类型；定了之后类型对不上就报错，不换一个类型对得上的成员来接。
  报错仍用专门的文案（那条 `P = …` 不是用户写的，直接抛类型错误会说到他没写过的项），文案随 5.10 重拟。
- 没写类型的参数今天从所接的成员推断；现在两边类型不同，要连同 `where` 的各条一起推断（`inv = "group.inv G"` 给出 `G :: 'a group`）。这正是 5.4 里"类型只由用处决定的变量"。
  这一步由 C 区的命令在读子句时做（C 区计划 :151、5.6 第 4d 项 :789）；类型层的 `define_instance` 收到的参数都已有类型。
- C 区的流程照旧（concept C 对着 C 区计划 5.1 第 3、4、7 步与 5.6 核过）：多陈述的那条"祖先实例成立"、交给类型层的蕴含、证明义务里那条带条件的规则，理由都不变；
  阶段一底下的 `concept (V X)` 就是 `concept X`，在义务的上下文里。
  只有一处随 1.11 改（C 区的方案评审查出的，concept C 2026-12-02 定，concept A1 同意）：跨 major parent 视图的 header 假设的规则与视图的规则进了表，它们的前提可能正是阶段一在构造的目标。
  例：family `int` 里有 `int.ring`、没有 `int.monoid`，写 `concept_instance int: cring`，阶段一造出 `comm_monoid (ring.monoid int.ring)`，它对得上 `cring ?S ⟹ comm_monoid (ring.monoid ?S)`，前提就是顶上的目标。
  所以"有可用的规则"不算前提是正在构造的目标的规则，`has_applicable_rule` 多收一张这些目标的表（C 区计划 5.1 第 4 步）。本文件的设计不因此改。
- 正在声明的实例，它的视图等式在自己的证明义务里就要用，所以从定义出常量那一刻起就在 selector Simpset 里（今天 selector simproc 从实例的记录现算，本来如此）。
- "不得插入祖先""common base 必须有自己的常量""theory 合并时的检查"照旧，按节点说。

### 2.8 selector Simpset 里有什么

1. selector 作用在实例上等于给的值（照旧）。
2. 被 `where` 映射的叶子朝子 concept 的写法改写（照旧），如 `monoid.carrier (group.monoid (ring.add R)) = monoid.carrier (ring.monoid R)`。
   header 的 `where` 落在整节点上、右边（类型层套上视图之后，2.6）的隐藏字段字面上是 `True` 时，节点本身也有一条等式，朝右边改写，不带条件【concept 0 定，作者 2026-12-02 03:10:56 UTC 委托「你自决」，5.17】：
   `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`。一般的形状：视图 `C.q` 的 header 里写 `p = r`、`p` 落在整节点上，等式是 `N_p (C.q ?S) = r`，
   `N_p` 是从 `C.q ?S` 沿 `p` 往下的那串视图（major 链上一个 concept 的名字是走到它的那串 major 链的视图，走进 refinement 的那一步不加视图；qualifier 是那个视图），`r` 里的 `\<S>` 换成 `?S`。
   方向与叶子的等式相同（A 区计划 3.2 的方向惯例；反过来与叶子的等式来回改写）。由 selector simproc 现场合成（与实例的"整个视图由一个项给出"同一种做法），有对应的 fact trigger。
   整节点的叶子的等式由它推得出；simp 自底向上，先用它。
   节点经过一个自己另有节点的等式的视图、停在那个视图的节点上面时，声明时另补一条把节点的两个名字接起来的节点的等式（5.17 末，2026-12-12 定）。右边的隐藏字段不是字面上的 `True` 时（右边是 `\<S>` 套着视图、带条件的实例）没有这条等式，只按叶子接。
3. 实例的视图，节点有来源时，等于来源，带什么条件照 2.5。它装在哪些 simpset 里，见 5.6。
4. `concept (C.P t) = concept t`（major 链的视图不动隐藏字段，2.5），朝右改写。
5. 各实例的 `rewrites` 等式（作者 2026-11-22 15:17 UTC 对 concept E 定的；C 区还没有实现，代码里还没有）。它们带着实例的 concept fact 与用户写的前提。
6. 没有的：截断的合并与恒等两条、统一规则 `C (P.truncate t) ⟷ C t`（它的位置由 2.3 里视图的规则接替，那是 intro table 里系统加的安全规则）、truncate congruence rule、"more 相等按层拆开"。
- 带 `concept _` 条件的等式与今天是同一批：第 3 项里隐藏字段不同的成员、整个带 qualifier 的视图由一个项给出的等式（`concept_type.ML:2251-2295` 的 `whole_equation`）、第 5 项；
  另添一种：实例里整个带 qualifier 的视图由一个带条件的项 `K` 给出时，节点的等式从这个视图下面化到的各层的来源（2.5）照 2.5 的规矩带条件：
  从 `K` 到那个节点的那串视图都是 major 链的视图时（hom 塔）带 `K` 的条件；其中有带 qualifier 的视图时，两边的隐藏字段都是字面上的 `True`，不带条件（`ee.od (ee.of G H) = ordered_group.ord G`）。
  【作者 2026-12-02 16:23:41 UTC 在 concept A1 的会话里交给小组定（「我就交给 the agent team 了。不用我再决定」，concept 0 在它的转录里核过）；裁定 `concept_derived_source_study_2026-12-02_ruling.md`，已在类型层的副本里实现。】
  来源与实例同类型时的 `X = t` 不在 selector Simpset 里，simp 今天不用它改写、以后也不用，不带条件时也不用
  【作者 2026-11-30 03:22:39 UTC，答 concept 0 提的"不带条件时把整个实例化成来源"：「如果是化简整个实例的话我反对。用户单独定义一个别名往往是有意的，此时不能自动化简而是要真的视作不同」】；
  simp 用的是 `X` 的视图上的等式。搜索要不要沿这条等式走，是 5.7 第一问。
  所以 selector Simpset 里那个针对 `concept _` 的 simproc（`concept_condition`）、"给目标算 selector-normalized form"的那个单位里起的嵌套的搜索、
  `Concept_Type.making_form`、条目带着自己的前提算 form（`hold_premises`）都保留，理由不变。
  ML 层的用户照旧可以经 `map_selector_simpset` 往里加规则，带不带条件由他负责。
- 用户在实例上写的 `rewrites` 等式，存下之前只把左边头上那个常量的**各个参数**用有上限的 `Concept_Type.selector_conv` 化一遍（等式的前提只当作 simp 的前提）；头上的应用、右边、前提照写的留着（判断是否多余时右边的参数也化，5.12）。
  化参数用的 selector Simpset 是加进本实例自己的 `rewrites` 等式之前的那个（5.12）。
  不这样做，左边里的视图先被第 3 项化掉，等式永远不触发；而若把整条等式都化一遍，`int.ring` 上的 `monoid.pow (ring.monoid int.ring) x n = x ^ n` 会被 `int.monoid` 先存下的同一条等式化成 `x ^ n = x ^ n`。
  后果【要告诉作者，5.6、5.12】：绑在 `int.ring.rewrites` 上的 fact 印出来左边是 `monoid.pow int.monoid x n`，用户写的是 `int.ring` 上的；
  同一个 family 的两个成员不能再给 parent 的同一个常量两种不同的标准写法；化完之后两边成了同一个项的等式（如 `Units int.ring = Units int.monoid`）怎样办见 5.12。

### 2.9 hom 层级

```
concept ('a,'b) hom = A: "'a carrier_struct" + B: "'b carrier_struct" + f :: "'a ⇒ 'b" + assumes …
concept ('a,'b) semigroup_hom = "('a,'b) hom"
  + SA: "'a semigroup" where carrier_struct = A
  + SB: "'b semigroup" where carrier_struct = B  + assumes …
```

`carrier_struct` 是只有一个字段 `carrier :: "'a set"` 的 concept，`semigroup` 的 major parent（命名规则 R1 不许它也叫 `carrier`，1.22）。

- `semigroup_hom` 有自己的类型；hom 的 lemma 用在 `semigroup_hom.hom h` 上，semigroup 的用在 `semigroup_hom.SA h` 上；`semigroup.carrier_struct (SA h)` 与 `hom.A (semigroup_hom.hom h)` 是同一个结构：
  header 的 `where` 落在整节点上时按叶子映射（A 区计划 3.5 第 1 条），节点本身也有一条等式，朝 `hom.A` 那边改写（2.8 第 2 项）。所以每层的节点只有一个标准写法，在最下面那一层：
  `monoid.Units (group.monoid (group_hom.GA h))` 化成 `monoid.Units (monoid_hom.MA (group_hom.monoid_hom h))`，monoid_hom 的 lemma 直接用得上；
  group 的块里陈述在 `group.monoid ?G` 上、带六种声明之一的 lemma，由视图 `group_hom.GA ?S` 处的副本在 simp、classical reasoner 与 intro table 里用得上，宿主是变量时也一样（2.12）；
  副本不起名，按名字用（`rule`、`OF`、`subst`）的仍是原件，对 simp 化过的项对不上，要写 `r[of_concept "group (group_hom.GA h)"]`。
- 后果（往上每层一样，点名在 2.11）：写在 theory 层或不带那六种声明的 group 的 lemma，在 `GA h` 上 simp 之后对不上（2.11 第 1、2 项）；
  group_hom 的块里 simp 规则的左边，与 intro、elim、dest 规则（`auto` 先 simp），都要把被映射的部分写在下层的写法上（`pow⇘MA⇙`、`Units⇘MA⇙`，不写 `pow⇘GA⇙`），与被映射的叶子的规矩相同（TAT 提示）；
  到手时已被 simp 化过的目标，碰不到"变量站在节点的等式左边那串视图里面、之后代成其余部分"的存下的条目（2.11 第 5 项）。今天靠代入 row variable，各层只有一个项 `hom.A h`。
  这几样以补全方案为准（1.23）。它 2.1 第 2 项说：写在 theory 层的 lemma 对不上、块里的规则要写下层写法这两样，由它的 D1（节点的等式喂进补全）、D6（simp 规则进 simpset 前先化成下层写法）、
  D7（块在自己身上导入一次）、D9（theory 层的规则记成 concept 的表里的行）消掉，各自打开之后生效；没挂任何声明的 lemma、按名字用原规则仍对不上（它第 6 节第 13 项）。
  存下的条目那一样由 D1 补上：`ab` 在 `GA h` 上的例子，concept B1 的原型在三个时刻都证过（`concept_B_prototype/port/nodeeq1/REPORT.md` 例 (a)；2.11 第 5 项末）。
- 代价（作者 2026-11-29 17:06:18 已确认接受）：定义在 hom 上的构造（如像）不再带着半群的结构，每一层自己再声明；每一层多一对名字；上一条的后果不在他那次确认的代价里；节点的等式由 concept 0 在他 2026-12-02 03:10:56 UTC 的委托（「你自决」）之下定（5.17）。
- 不想要这条链的库可以直接在两个群上声明 `group_hom`（A 区计划 2.4 的写法）。

### 2.10 名字与 notation（D 区）

- 体内：major parent 的 notation table 与别的视图一样复合上视图 `λ\<S>. e (C.P \<S>)`，但照旧连名字一起带进来（别的视图只带符号）。
  group 体内 `carrier` 是 `monoid.carrier (group.monoid \<S>)`。parent 边同样：连名字并进来，与它的那串视图复合（`comm_group = group + assumes cm: "comm_monoid \<S>"` 里 `finprod` 仍不带前缀）。
- 标记：`assumes "C K" (structure)` 等于 `structure "K" :: "_ C"`（今天是 `"(_, _) C_scheme"`）。
- "一个 record 类型一种意思"的规则改按 concept 的类型说：major parent 的表经视图进来，拥有类型的 concept 自己的声明盖住进来的。
- 点号写法（原型里还没有启用）：不能再靠"登记在 `('a,'m) monoid_scheme` 上，后代都对得上"，要按类型沿 major 链找。
- 读取与打印见 5.4。

### 2.11 `concept_fact` 的搜索与缓存（B 区）

- 目标与条目的 selector-normalized form 这个概念留着。给目标算 form 仍是一个有上限的单位：β-η、selector Simpset、β-η。
  目标先按它写出来的样子定键、匹配，"化成 form"是搜索里的一步（2.3，作者 2026-12-01 定）；条目照旧在进表时化成 form。
  今天之后还有一步"剥掉头上的截断"：对一般的谓词它没有了（视图留在项里，由视图的规则去走），对谓词 `concept` 它换成 2.3 的"`concept t` 的 form"。
  搜索的核心、消条件、一次调用的工作量上限照旧；架在表上的那一层随"目标先照它写出来的样子查表"改（2.3，1.20）；major 链上每层多一个目标、距离怎样算见 2.3。
- `match_rule` 里调 `Concept_Type.truncate_eq` 的那一支整个删去（作者 2026-11-30 03:35:39 UTC，5.7）：
  截断的各步由视图的规则接替；伸进参数里的接法，中间隔着视图的地方由 2.8 第 3 项加普通的同余接替；沿来源走的那一步与在 `super` 参数的键下的那次查找不留。
- **搜索碰不到、要用户自己接的**（作者已定 simp 把实例的视图化成来源，1.7；搜索里不按等式接，5.7）：
  这一列写的是补全方案（1.23）各步打开之前的情形。它打开之后，表里已存的规则与条目碰上五种等式时由 intro table 在 theory 层的补全补上，下面各项里"补不上""碰不到"的句子凡与它不一致的以它为准；
  仍不补的情形与各自的补救在它第 6 节第 6 项（证明里、上限与循环的边上、晚声明的普通 extraction rule 等）。
  目标照视图或实例项写的时候，第 1 项、第 2 项里的 `[concept_intro]` 规则、第 5 项、第 8 项，与第 3 项里写在实例的视图上的那一种，由"目标先照它写出来的样子查表"补上（2.3，1.20）；
  下面各项说的是目标到手时已写在来源上、或已被 simp 化成 form 的情形。
  1. 规则的结论里有一个常量站在变量之上，而变量代成实例项（或被 header 的 `where` 映射叶子、或整个节点的那种视图项）之后算 form 会改写它：
     视图（`finite_field ?F ⟹ cyclic_group (monoid.units (ring.monoid ?F))`，目标里那个位置已被化成 `monoid.units gf7.monoid`）、selector（`{monoid.one (group.monoid ?G)}` 在实例上化成给的值）、被映射的叶子、带 `rewrites` 等式的常量。
     规则与目标同在一个键下，查得到，但匹配时对不上。selector、`rewrites` 两种今天也一样。写在 concept 的块里、带六种声明之一（simp、iff、intro、elim、dest、concept_intro）的规则，在不带参数的全局实例上由自动导入的副本补上（concept E 核过）；
     在被 header 的 `where` 映射叶子或整个节点的那种视图项上，由声明 concept 时在视图处做的副本补上（结构项是视图作用在宿主的 schematic 变量上，E 区计划 2.5 与"导入处"的表），宿主是变量时也一样（concept E 2026-12-01 核过）；带参数的实例要先写 `import_concept`。
     节点的等式左边有两层以上的视图时（`GA: "'a group" where semigroup = SA`、`R: "'a ring" where add.monoid = M`）还有一种（第六轮评审查出的）：规则自己的结论不被改写，但由它经跨视图的 header 假设的规则推出、说在节点上的 fact 被节点的等式挪走。
     例：`X` 的 header 写 `M: "'a monoid" + R: "'a ring" where add.monoid = M`，`comm_group` 带 `cm: "comm_monoid \<S>"`（2.3），用户的 `[concept_intro] Q ?y ⟹ comm_group (ring.add ?y)`，`Q (X.R s)` 在手：
     经 simp 到的 `comm_monoid (X.M s)` 碰不到；照写出来的样子 `comm_monoid (group.monoid (ring.add (X.R s)))` 证得出。
     登记这条规则时的激活在 `ring.add ?y` 上，那里没有可改写的项；E 区只比规则自己的结论，所以写在块里也补不上。补全方案的 D1 打开之后补得上：concept B1 的原型证过这个例子（`concept_B_prototype/port/nodeeq1/REPORT.md` 例 (b)）。
     办法：把目标照写出来的样子交给方法 `concept_fact`；把 `comm_group (ring.add (X.R s))` 说出来、标 `[extract_concepts]`；或把规则写在 `X.R ?s` 上（`Q ?s ⟹ comm_group (ring.add (X.R ?s))`，登记时的激活经闸的预测存下 `Q ?s ⟹ comm_monoid (X.M ?s)`）。
  2. **写在 theory 层**（不在任何 concept 的块里）而陈述在视图上的 `[concept_intro]` 规则与 simp 规则：除下面的例外，它们不进体内 fact 登记表，导入不复制它们（E 区计划 5.3），所以在有来源的成员上、在有节点的等式的视图项上（宿主是变量时也一样），写成 form 的目标碰不到它们，不带参数的全局实例上也一样（`[concept_intro]` 规则对照视图写的目标照字面对得上；simp 规则不经搜索，照旧碰不到）。办法是把规则写进 concept 的块里。
     例外是一种形状的 `[concept_intro]` 规则【作者 2026-12-05 10:25:09、11:19:01 UTC 对 concept E：「赞同要做这个」「赞同按窄的形状做」】：第一条前提是 `C ?x`，结论的结构项里有 `?x` 的一部分（作用在 `?x` 上的字段，包括 parent 那一层、selector、被映射的叶子），而且那一部分上面还套着别的东西。
     这样的规则也记成 `C` 的表里的一行，由导入复制，与写在块里的一样（E 区计划 5.3"导入带来什么"里"theory 层写的 `[concept_intro]` 规则"一条）。例：theory 层写的 `ring R ⟹ group (units (ring.monoid R))`，导入 ring 时在 `int.ring` 上做出 `group (units int.monoid)` 的副本。
     形状不合的不复制：`cring R ⟹ ring R`（结论就是变量本身）、`ring R ⟹ monoid (ring.monoid R)`（结构项就是那一部分本身，实例上由来源自己的 fact 证得出，如 `monoid int.monoid`）。simp 规则不论形状都不复制。
     B 区为它留的钩子（`contrib/concept` `9910f97`，`Concept_Reasoner.Intro_Rule_Changed`，挂在 `register_rule` 的 theory 那一支上）与挂在钩子上做行的导入（E 区第一版，`7328b05`，测试 `tests/Import/Intro_Rows_Test.thy`）都已合入。
     补全方案（1.23）改这一项：theory 层的 `[concept_intro]` 规则不论形状都由 intro table 的补全补，窄形状的行随导入退下 concept intro rule 的副本而退下（它的 D11、D8）；
     theory 层只有一条 concept 前提、前提在变量上的 simp、intro、elim、dest、iff 规则记成 concept 的表里的一行，由导入复制（它的 D9）。各步打开之前照上面。
  3. 带条件的成员上，条件在算 form 时证不出，目标就留着视图，陈述在来源上的 fact 与规则对不上。作者的前提是 `concept _` 的条件都消得掉（03:22:39 UTC「我们假设 `concept _` 都能被消除」）；消不掉时用户先把条件给出来。
     激活时也一样（5.13 留下的那一种）：`P = t`、`q = t` 的 `t` 带条件、实例自己不带这个条件，而激活那一刻 `concept t` 还证不出，来源上就什么都不存；条件后来才有也不补。
     例：先 `assume a: "X (pq G H)"`，后 `assume b: "H ⊆ carrier G"`，之后 `comm_group (sub.group G H)` 碰不到。
     写在实例的视图上的 `comm_group (X.grp (pq G H))`：有了 `b`，它的 form 被挪到来源上，按 form 碰不到；但它照写出来的样子对得上视图的规则（2.3"目标先照它写出来的样子查表"），所以证得出（照写出来的样子交给方法 `concept_fact` 时；经 `simp`、`auto` 到的照旧证不出，同第 5 项末）。
     没有那一条的话，`b` 之前它由视图的规则证得出、多了一条假设反而证不出（第四轮评审的 D3）。
     办法：把 `t` 的条件写成实例的一条 `if`（C 区对 `P = t` 的建议）；或在条件有了之后把 parent 的结论说出来并交给包（`note X.grp[OF a, extract_concepts]`；`auto_concept_extraction` 默认关，不标的话钩子对这条 fact 什么都不做），钩子在当时的上下文里算它的 form、存在来源上。
  4. 来源与实例同类型的两个名字：`comm_monoid (sub.monoid A B)` 不再由 `sub.comm_monoid` 的规则自动得到（今天靠匹配时的转换得到，搜索计划 3.2）。它们是有意分开的两个结构（作者 03:22:39 UTC）。
     套在一个常量里面的同样（`group.center (sub.comm_group G H)` 之于 `group.center (sub.group G H)`）。
  5. **系统存下的带变量的条目**（查算法时查出的，比原来点名的宽；目标到手时已写在来源上或已被 simp 化成 form 时，今天证得出的目标会丢）：带结构参数的 family 成员、体内实例、带参数的全局实例在声明时由激活存下的，E 区在带参数的实例上做的副本，结构项把实例用在变量上的规则激活出来的。
     变量站在一个常量之下、变量代进去之后算 form 会改写那个常量时（上面第 1 项的几种），条目对不上；代进去之后的项只出现在目标里，没有哪一次激活见得到它，补不上
     （补全方案之下各组例子的去向见本项末）。例：
     - ocg 的块里 `concept_instance (in ocg) osub: ocg where comm_group = "sub H" … if subgroup: "sub H" for H` 声明时存下 `concept (osub ?S ?H) ⟹ comm_group (group.sub (ocg.comm_group ?S) ?H)`。
       `int_add.ocg` 接在 `int_add.group` 上时，`comm_group (osub int_add.ocg K)` 的 form 是 `comm_group (group.sub int_add.group K)`，按 form 碰不到；
       变量 `G` 上嵌两层的 `comm_group (osub (osub G K1) K2)` 的 form 是 `comm_group (group.sub (group.sub (ocg.comm_group G) K1) K2)`，按 form 同样碰不到。
     - group 的块里 `center: comm_group where group = "sub Z" if "sub Z"`（`Z` 用 `carrier` 写）存下的条目里有 `monoid.carrier (group.monoid ?S)`；
       在 `ring.add R` 上这个叶子被映射成 `monoid.carrier (ring.monoid R)`（2.8 第 2 项），`comm_monoid (group.center (ring.add R))` 按 form 碰不到。
     - refinement 的体内实例把整个宿主交给 major parent 那部分（group 的块里 `ab: comm_group where group = \<S> if …`）：宿主那个节点有来源时（`int_add.group` 接在 `int_add.monoid` 上），`comm_monoid (ab int_add.group)` 按 form 碰不到；
       体内实例在那个节点上不比宿主多说什么时没有损失。
     - 变量站在节点的等式左边那串视图里面、之后代成其余部分时：group 的块里 `ab` 存下的 `concept (ab ?S) ⟹ comm_monoid (group.monoid ?S)`，
       `comm_monoid (group.monoid (ab (group_hom.GA h)))` 的 form 是 `comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))`，按 form 碰不到。
     目标照视图或实例项写出来的时候，这一项由"目标先照它写出来的样子查表"补上（2.3，作者 2026-12-01 采用）；上面四组例子里的目标照这里写的样子到搜索手里时，都证得出。
     剩下的是目标到手时已经写在来源上、或已被 simp 化成 form 的情形。到手时已被 simp 化过的目标，条件在 simp 时证不出就留着视图，照旧证得出；
     所以同第 3 项里写在来源上的那一种一样，知道得多反而证不出。
     对剩下的这些，办法：目标写在实例所声明的 concept 上（`ocg (osub (osub G K1) K2)` 证得出：实例项本身不被改写），再按名字用视图的规则，或把它 `note` 时标 `[extract_concepts]`，激活时把 form 存下；
     或在块里写一条 lemma（`comm_group ?G ⟹ … ⟹ comm_group (group.sub ?G ?H)`）。
     补全方案（1.23）之下各组的去向。它的深度规矩：一条规则可以接着经过 concept 的等式，一旦用上一个实例的等式就停：
     - 最后一组（`ab` 在 `GA h` 上，节点的等式）由 D1 补上：存下的条目是激活存下的，不是由实例的等式补出来的，接节点的等式是第一步；concept B1 的原型在三个时刻都证过（`concept_B_prototype/port/nodeeq1/REPORT.md` 例 (a)）。
     - 第二组（`center` 在 `ring.add R` 上，映射的叶子）由 D2 补上（同一份报告例 (d)）。
     - 第一组的 `osub int_add.ocg K` 与第三组（`ab int_add.group`）第一步用的是实例的来源等式，归 D3（按深度规矩推的，concept B2 核过，审计小组的损失表 `concept_audit_2026-12-11/general_completion_rule/judge.md` 第 1 节同样归到来源等式；没有试过，D3 在原型上做时 concept B1 拿它们作测试）。
     - 第一组嵌两层的 `osub (osub G K1) K2` 是实例套在实例上，深度规矩不补，仍是损失（补全方案第 6 节第 1、2、6 项），办法照上面。
  6. 用户的规则结论在 major 链视图下面是变量（`Q ?G ⟹ comm_monoid (group.monoid ?G)`，5.11 之后可以登记）：给得出 `comm_monoid (group.monoid G)`，给不出 `concept G`（它的 base 事实头是变量，不进表）。
     今天这种规则登记不了，不是损失。办法：在证明里把 `comm_monoid (group.monoid G)` 说出来，标 `[extract_concepts]`。
     同一类的另一种，照旧不存【作者 2026-12-02 14:57:07 UTC 在 concept B1 的会话里：「赞同按你建议来」，concept 0 在它的转录里核过；建议是不存，代价它量过】：
     登记的规则是 `concept ?G ⟹ P ⟹ yg (mk.yg ?G)`，`mk.yg` 是把整个结构 `G` 当作字段 `g` 的值的实例，`yg` 的 header 说 `group g`。它带出两条：
     `concept ?G ⟹ P ⟹ group ?G` 说的是任意结构，不进表；`concept ?G ⟹ P ⟹ monoid (group.monoid ?G)` 带标记，视图的规则本来能从头一条够得着它，也不存。
     于是手里有 `concept K` 与 `P` 时，`yg (mk.yg K)` 证得出，`group K` 与 `monoid (group.monoid K)` 证不出。办法：把具体的 `yg (mk.yg K)` 标 `[extract_concepts]`。
  7. 1.17 的 base 事实带前提时 leap 总是 1（2.3），比今天那一行少 1，只差排序。
     节点的等式（5.17）上同样只差排序：经 simp 到的目标在右边的写法上，碰不到左边键下的视图的规则与跨视图的 header 假设的规则，只碰得到激活存下的条目；条目的标记由声明时的判断定，用户写在规则上的 `!` 不随过去。
     例：`[concept_intro!] P ?x ⟹ comm_group (group_hom.GA (f ?x))` 与不安全的 `W ?x ⟹ comm_monoid (monoid_hom.MA (group_hom.monoid_hom (f ?x)))`，照写出来的样子交给方法得 `P a`，经 simp 到的得 `P a ∨ W a`。
  8. `rewrites` 等式的左边是实例的应用（`int: comm_monoid rewrites e: "Units int.monoid = int_units"`，`Units` 是 monoid 的体内实例）：目标写成 `group (monoid.Units int.monoid)` 时照字面对上体内实例的规则（1.20）；
     到手时已是 `group int_units`（写在等式的右边，或已被 simp 化过）时，体内实例的规则在 `monoid.Units` 的键下碰不到。后一种今天也一样。
     这一项由"声明 `rewrites` 等式时补全"补上（2.3，作者 2026-12-01 14:40:02 UTC 定，已实现），证明里临时假设的规则除外。
     第 1 项与第 5 项里"带 `rewrites` 等式的常量"那一种同样由它补上；"视图作用于变量"那一种不在内，补全方案打开之前仍是损失。
     把陈述在视图上的 `[concept_intro]` 规则向前补全（第 1、2、5 项）的方向，原先留给 concept B1 与 concept E，现在由补全方案定了（1.23）；它各步打开之前上面各项的办法照旧。
  这几种不只出在搜索的匹配里，消条件里同样，规则留给变量的值也一样（`P (ring.monoid ?K)` 碰到手里的 `P int.monoid` 给不出 `?K`）：陈述在"视图作用于变量"上的 simp 规则或手里的 fact，对不上实例项已被挪到来源上的条件。
  用户的办法：按名字取等式（`[[concept_selector "…"]]`）自己改写；把规则写进 concept 的块里、给带参数的实例写 `import_concept`；或自己写一条 `[concept_intro]` 规则（如 `comm_monoid G ⟹ monoid (sub.monoid G H) ⟹ comm_monoid (sub.monoid G H)`）。
  自己写规则这个办法有一条限制（作者 2026-12-02 05:09:19 UTC 的决定带来的，他 2026-12-03 02:54:27 UTC 确认接受，2.3）：规则的前提若只是目标的另一种写出来的样子（form 与正在证的目标相同），它不起作用。
  所以对到手时已经是 form 的目标（第 5 项 `osub` 那种），不能靠"写一条把 form 引回视图写法的规则"；要写的是前提真的说别的结构的规则，或用前两种办法。照没化简过的样子交来的目标，仍由它照字面的那些步子证出。
- 缓存（concept fact cache 问的三点）：(a) 匹配只剩照字面一种，只做实例化与归结；`force_rules` 与缓存计划 4.8 可以去掉；
  (b) 类型层的缓存只存一种等式，"selector 读一个结构得到什么"，填它时不运行 simplifier、不起搜索，所以碰不到 `rewrites` 等式；缓存计划 4.2 的那条注与 4.9 的例外照此改
      （concept A1 2026-12-02，类型层新计划第 8 节；缓存的步数记账与"正在证的等式"的名单随之去掉，作者 12:17:57 UTC 交给它定、条件是说服一个 Opus agent，已做）；
  (c) 搜索与 selector Simpset 不新增从上下文读的东西。
  (d) 1.20 之后目标按它写出来的样子定键，按 form 定键的表改成按目标自己的命题定键；调用的缓存的键本来就是交给搜索的命题，不用改（2.3；搜索的新计划 4.3、4.6；concept A1 2026-12-01 已告诉 concept fact cache）。
- 激活（照 5.13 的裁定；代码归 concept B1，报告第 5 节列了各函数的改法）：
  - `declare_activation` 不再把声明时登记成规则的东西留在列表外。它的那次遍历存下走到的每一条；
    做好的列表再对着"声明在视图上登记的规则"打标记（视图的规则，major parent 的在内；跨 major parent 视图的 header 假设的规则，连同它跨的层数）。
    登记与打标记读同一个函数给出的这批规则，所以视图条目要在算列表之前登记。
  - 激活对带标记的条照 2.3 的那一句办：form 不同才存；被闸跳过的什么都不做（闸的写法在 2.3）。
    不带标记的条改成声明时登记成倒着用的规则，即 item rule（作者 2026-12-05 02:39:42 UTC，见文件头；做法在 `CONCEPT_ITEM_RULES_PLAN.md`）。
    已合入（`contrib/concept` `2131ab4`、`69a99c5`，2026-12-09；测试 `tests/Item_Rules`、`tests/Item_Values`）：item rule 给这一条打上标记，声明之外的激活于是跳过它，不化成 form、不存下；
    item rule 都有名字，与某条 header 假设存下的 fact 陈述相同的用那个名字，其余的合成 fact `C.item_rules`（公共文件术语表"系统生成的 concept intro rule 的名字"一行）。
  - 计数【作者 2026-12-05 04:26:44 UTC 在 concept B2 的会话里：「赞同计数改成"1 加真正化成形式或存下的项数"，两个默认值不动」，concept 0 在它的转录里核过；
    它取代他 2026-11-30 16:11:48 UTC 对 concept B1 的「定 每条 concept fact 数 1 加激活列表长度」】：
    每得到一条 concept fact，计 1 加这次激活真正化成 form 或存下的条数；被闸跳过的条不数。
    两个默认值后来改了：`concept_extraction_limit` 100、`concept_extraction_limit_in_nested` 50，此前 300 与 100
    【作者 2026-12-05 13:49:33 UTC 在 concept B2 的会话里「赞同」，concept 0 在它的转录里核过；`contrib/concept` `43ea2bf`】。
    "完整的列表"与"被截断的列表"的区分没有了。现行写法在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2、3 节。
  - 激活列表是什么【作者 2026-12-01 06:57:10 UTC 在 concept B2 的会话里：「赞同概念上可以把它们说成一件事：激活列表就是"定义给出的那些向前规则，预先算到头的结果"。实现上留着这张表」，concept 0 在它的转录里核过】：
    算一个 concept 的激活列表时，用户声明的向前用的规则不参与，列表算好之后不再变；那些规则在 fact 出现的地方起作用（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5）。
- 事实进入计划里两条不带截断的规则照旧，照项本身读（结构项的头是规则自己的变量的节点只放不激活：结论在 `monoid (group.monoid ?S)` 上的规则，那个节点照常激活；结论的结构项的头是 schematic 变量的不进表）。
  `[concept_intro]` 的拒绝另外也拒绝在 major 链视图下面是"schematic 变量作用在参数上"的结构项。

### 2.12 导入（E 区）

- major parent 的视图不是导入处【作者 2026-11-30 08:20:48 UTC「赞同 major parent 的视图不算导入处」，1.10；concept E 的提议】。它没有被映射的叶子，改写什么也不改，按现行判据本来就不产生没有名字的副本；
  但 `[concept_export]` 的 lemma 不看判据、在每个导入处都绑有名字的副本，那样 monoid 的每条这种 lemma 在每个后代的 `C.P ?S` 上都会多一份。
  E 区计划 11.1 里的 31 倍是旧设计（每条都复制）下量的。
- 导入于实例时，沿查找链取规则于 `V t`（2.3 的那串视图）。
- header 的 `where` 整个给出一个节点、而这一条有节点的等式时（2.8 第 2 项：右边的隐藏字段字面上是 `True`），那个视图处只在那个节点上（`N_p (C.q ?S)` 及其下面的层，连同这些层经视图到达的规则）不导入节点的 concept 及其祖先的声明，
  与实例的 `P = t` 同一条规矩（E 区计划 5.3，归 concept E）：节点的等式把节点化成右边，右边那个视图处的副本已管得到。
  视图自己的 concept、它与节点之间的各层、它在节点上的 refinement、节点之外的各处（如 `R: "'a ring" where add.monoid = M` 时 `ring.monoid (X.R ?S)` 上的 monoid）照导入；导入于实例、经这个视图递归时同样只略去节点上的那一段。
  没有节点的等式的（`cring` 的 `cm: "'a comm_monoid" where monoid = \<S>`）照今天全导入。用户看得到的：节点上那一段的 `[concept_export]` 有名字的副本（如 `group_hom.GA.monoid.…`）没有了，用右边那个视图处的（`monoid_hom.MA.monoid.…`）。
- 采纳 5.6 之后的范围：后代体内陈述在视图上的规则，在实例上只有经副本才对得上化简后的项。副本只给六种声明（simp、iff、intro、elim、dest、concept_intro）里通过判据的，和标了 `[concept_export]` 的；
  别的 lemma 在实例上要写 `r[of_concept "ring int.ring"]` 或 `[simplified]`。带参数的实例不自动导入，要用户写 `import_concept`。新设计下多出多少副本没有量过。
  写在 theory 层（不经任何 concept 的 target）的规则不进体内 fact 登记表，导入不复制它们；陈述在视图上的这种规则要写进 concept 的块里，才到得了实例上写成 selector-normalized form 的目标（照视图写的目标，`[concept_intro]` 规则照字面对得上，1.20；simp 规则不经搜索）。
  例外是 E 区计划 5.3 说的那种形状的 `[concept_intro]` 规则：记成 concept 的表里的一行，由导入复制（2.11 第 2 项；已合入，`contrib/concept` `7328b05`）。
  补全方案（1.23）改这两句：theory 层的 `[concept_intro]` 规则改由 intro table 的补全补、窄形状的行退下；theory 层的 simp、intro、elim、dest、iff 规则合它的形状的记成行（2.11 第 2 项末）。
  导入在 concept intro rule 上做副本的那部分分两步退下，块里用 `import_concept` 打开的体内实例处、实例上下文里与 `use_concept` 照旧做（它的 D8 与第 2 节表后）。
- `of_concept` 与副本登记表的键随 2.3 改为 `V t`。

### 2.13 给 extended cong 与 relation entailment 的答复

- 群 `G` 在 monoid 这一层的相等 relation 是 `mon.eq (group.monoid G)`，视图是一个普通的参数。实例上 `group.monoid int.group` 化成 `int.monoid`（5.6 取"都装"时），变量 `G` 上不动。
  带 `if` 的成员上这条等式带 `concept _` 条件（2.5），条件证不出时不改写；extended cong 要的"不带条件的标准形式"在这些地方只有 5.0 的第二种做法给得出。
- 条件 `monoid (group.monoid G)` 由 `group G` 经视图的规则得到（2.3），`concept_fact` 能证。
- extended cong 重新设计之后给 concept 各会话的清单（2026-12-02 转来，作者还没有批它的设计）：`extended_cong_redesign_2026-12-01/round2/final.md` 14.4，主要给 B 区与 E 区。
  与本文件相碰的两条：同一个 carrier 的各个视图要只有一个相等的项（它的第 11 条；5.17 的那条等式采用了，hom 层级里正好如此）；
  交给"证条件"的条件，结构项是不化简的原样（它的第 5 条），与"目标先照它写出来的样子查表"（1.20）相合。
  作者对 extended cong 定了一件关系到 concept 的库的事【2026-12-02 02:50:27 UTC 在会话 extended cong 里：「赞同要求对整个类型自反、传递」「实际上要求对所有的关系都假设自反、传递」，concept 0 在它的转录里核过】：
  凡是登记给 extended cong 的 relation，自反与传递要对整个类型成立，条件只能说 relation 的参数（如 `monoid M`），不能说被关联的两个项。
  所以 concept 的库里带下标的相等，在 carrier 之外也要自反、传递（例如 carrier 之外的元素只与自己相关）；HOL-Algebra 的 `equivalence` 那种（`x ∈ carrier S ⟹ x .= x`）登记不了。运算的同余规则仍可以带 `x ∈ carrier G` 这样的条件。
  这是对将来写库的要求，不改本文件的设计；本文件与各计划的例子里的 concept 没有相等这个字段。
- 留给 E 区的一项（extended cong 2026-11-30 提的，作者没有看过；它的报告 `cong_entailment_monotonic_discussion_2026-11-30.md` 第 6 节第 9 项）：
  relation 之间的蕴含规则（`[cong entailment]`）若写在视图上，如 `x =⇘group.monoid (sub.group ?G ?H)⇙ y ⟹ x =⇘group.monoid ?G⇙ y`，
  在 simp 已把视图化成来源的地方对不上（引擎拿规则去配的是结构参数已是 simp 标准形式的 relation）。
  一个结构与它自己的 parent 之间不需要这种规则（群上的 relation 就是 `mon.eq (group.monoid G)`）；剩下的是不同结构之间的（sub、商、积）。
  两条出路：这类规则写在标准形式上（`x =⇘sub.monoid ?M ?H⇙ y ⟹ x =⇘?M⇙ y`，与 simp 规则左边本来就要守的规矩相同）；
  或者导入时为 concept 的块里声明的 `[cong entailment]` 规则也做实例化、化简过的副本，像对同余规则那样。要不要后一条由 E 区定。

## 3. 作者提的三样麻烦各自的去向

| 麻烦 | 现在 | 照本设计 |
|---|---|---|
| `_scheme` 写法的区分 | `'a group` 只是没有扩展的群，要通用得写 `('a,'m) group_scheme` | 没有了。只有 `'a group` |
| `f int.group` 与 `f int.monoid` 不相等 | 同一个常量的两个类型实例，要靠每个常量自己的 truncate congruence rule 来接 | `f int.group` 是类型错误；`f (group.monoid int.group)` 与 `f int.monoid` 类型相同，由一条等式（不带 `if` 的全局实例上不带条件）和普通的同余接起来。simp 默认去接（1.7、5.6） |
| `concept_fact` 里对截断的匹配 | 剥截断、`truncate_eq`、谓词的 truncate congruence rule | 截断没有了：视图留在项里，沿 major 链往上由视图的安全规则一步一步走（2.3）；搜索里不再按等式接，今天"靠截断转换"的那一支整个删去（5.7）；正规化交给 simp；带条件的等式与今天是同一批（2.8）；要用户自己接的情形列在 2.11。靠截断转换做的事改由这几样做：激活列表里带标记的条（1.15、5.13）、说在视图上的条目的 base 事实（1.17）、跨视图的 header 假设的规则的三种标记（1.18）、concept 距离只数目标的项没有预设的那几层（1.19）、目标先照它写出来的样子查表（1.20）；代价见第 4 节第 2、5 条 |

没有消失的根子：同一个结构有几个名字（family 的成员、各种来源），这在任何设计下都有；例外是 hom 的层级：今天靠代入 row variable 只有一个项 `hom.A h`，hom 的层级里每层的视图是新多出的项，由节点的等式化成最下面那一层的写法（2.9；实例上再化成来源，2.5）。本设计去掉的是这些名字之间的等式改变类型；它们在隐藏字段不同处带条件这一点照旧（去掉它是 5.0 的第二种做法）。

## 4. 新增的代价

1. 项里带视图常量。major 链深 d 时，最远的字段外面套 d 个视图。打印隐藏之后（5.4）用户大多看不到（多态的位置、只出现在祖先位置下面的变量上照印）；匹配、化简、项的大小都要经过它们。
   藏起视图之后，规则因为视图对不上来源而用不上时，印出来的规则与目标里都看不到挡住匹配的那个视图（`CONCEPT_TAT_NOTES.md` 第 22 条）；要看时用 `show_concepts`。
2. simp 把实例的视图化成来源（1.7）带来的：后代体内陈述在视图上的 lemma 对不上实例上化简后的项，范围见 2.12：每个 family 成员、每个有来源的实例都如此，不只是今天的"整个视图由一个项给出"。
   祖先的 lemma 不受影响（直接用在来源上，`?M := int.monoid`）。写在 theory 层而陈述在视图上的 simp 规则在有来源的成员上碰不到；这样的 `[concept_intro]` 规则只对照视图写的目标碰得到，E 区计划 5.3 说的那种形状的除外，导入复制它们（2.11 第 2 项，1.20）；补全方案打开之后照 2.11 第 2 项末（1.23）。
   带条件的成员上，普通的 simp 每到一处就要为等式的条件起一次搜索。目标的 selector-normalized form 被挪到来源上的地方，搜索靠激活存下的 fact 接上（2.3、5.13），代价是激活列表变长（5.13）。
   经过 simp 的 fact 换了说的对象：`monoid (group.monoid (G.sub H))` 被化成关于来源的 `monoid (sub.monoid (group.monoid G) H)`，它带的是来源的隐藏字段，不再填得上 `concept (group.sub ?G ?H)`，xOF 在那里失败（化之前填得上）。
   `rewrites` 等式存下时参数被化过（2.8）；作者 2026-11-28 接受的那条限制（C 区计划 5.1 末尾）现在落到每一条经有来源的视图写出的 `rewrites` 等式上。
3. 每个要自己类型的子结构、每一层 hom 多一条声明（2.9）；hom 的各层里同一个结构有几个写法，simp 化成最下面那一层的（实例上再化成来源，2.5）；陈述在上层写法上的规则在那里只经块里带六种声明之一的、不起名的副本对得上（theory 层的、不带这六种声明的、按名字用的都对不上；theory 层写的、E 区计划 5.3 说的那种形状的 `[concept_intro]` 规则除外，2.11 第 2 项），块里的 simp 规则左边与 intro、elim、dest 规则要写在下层的写法上（2.9、2.11）。
4. 读取：对群 `G` 写 `monoid.Units G` 今天直接通得过类型检查，以后靠 D 区的那一步改写（5.4）；它不插的位置（`=`、容器、带 qualifier 的视图）要用户自己写视图。那一步做出来之前，祖先的字段在块外要写长的写法。
5. 搜索里每上一层 major 链是一次规则应用加一个目标，每次调用拿起的目标数随层数增长；一个视图上的所有目标共用视图常量这一个键。
   隔着 major parent 视图的安全规则变得与目标自己那一层的一样近（2.3 的例子）。
   目标先照它写出来的样子查表（1.20）：form 与它不同的目标多一步、多一个目标，记入 `concept_fact_goal_limit` 的目标变多；
   1.19 让不安全的用户规则用在预设了更强 concept 的项上少记一个 leap（2.3）。
   作者 2026-11-27 保留"不安全规则加 1"时用的例子（`comm_ring (zmod 4)`，`comm_ring` 与 `local_ring` 同类型）结果不变：那里的"下一层"是同一类型上的 refinement，中间没有视图，距离照旧（concept A1 在纸上核的）。安全规则会让搜索认定这条路：目标 `monoid (group.monoid G)` 只能靠用户的另一条规则证时，搜索先被引到 `group G`（对带 qualifier 的视图今天已如此）。
6. 类型层重写的量：`concept_type.ML` 当时 4197 行（`05cb50c` 是 4217 行）里约 1250 行删去、约 1200 行重写；`concept_intro_table.ML` 约 85 行删去；`concept_search.ML` 要改 leap（`Converted` 与"到得了"那一位随匹配只剩照字面而去）、`keeps`（1.19）与推导里目标的 form 字段（1.20）。
   （`concept_intro_table.ML` 2026-12-01 起叫 `concept_reasoner.ML`，结构 `Concept_Reasoner`，`contrib/concept` `40f3dd0`；作者 2026-11-30 15:26:28 定的名字。本文件与各份裁定里 `concept_intro_table.ML` 的行号指 `7230937` 及更早的那一份。）
   这是只读小组在 5.0、5.1 没定之前对着代码划的范围，不是实测；5.0 定了第一种做法，留下的代码比这个估计多。
   搜索与表这一侧后来又添了要改的：搜索里 major parent 当普通视图（concept A1 重写匹配与 leap 的表）、激活列表打标记（concept B1，5.13 的报告第 5 节列了各函数）。测试 theory 里凡写 `('a,'m) C_scheme` 的都要改（concept B1 那边约 9 个 theory、9000 行）。

## 5. 要作者定的

各点都已定，或已交给管那一区的会话；各点下面留着定之前的比较。

### 5.0 parent 节点的隐藏字段放在哪里【已定：取第一种，作者 2026-11-30 02:17:52 UTC「赞同沿用整个结构的隐藏字段」】

今天：一个结构只有一个隐藏字段，在 base 那一层；截断不动它，所以 `monoid.truncate G` 的隐藏字段还是 `G` 的；带 qualifier 的视图重建出来的值隐藏字段恒为 `True`。
major parent 改成视图之后，这个视图读出的值的隐藏字段是什么，有三种做法：

- **major 链的视图沿用整个结构的隐藏字段**（`concept (group.monoid x) = concept x`；带 qualifier 的视图照旧为 `True`）。这个视图就是"只截一层、类型写死"的截断。
  - 作者已定的东西全部照旧：`monoid (group.monoid S)` 给得出 `concept S`；无条件事实 `concept (C.q ?c)`（2026-11-17）对带 qualifier 的视图照旧；补强、assumption destruction、xOF 照今天穿过截断那样穿过 major 链的视图；
    `P = t` 只设置字段（2026-11-16）；family 里成员与来源之间的等式，隐藏字段不同处带 `concept _` 条件，`add_implication` 照旧（就是今天的截断等式）。
  - 得到的仍是这次改动的主体：类型不再改变，常量下面用普通的同余，`_scheme`、more 槽、truncate congruence rule 都没有了；不带 `if` 的全局实例上等式不带条件（`ring.monoid int.ring = int.monoid`）。
  - 得不到的：带 `if` 的成员、来源里含结构变量的成员上，等式仍带条件，要靠搜索证；extended cong 在这些地方拿不到不带条件的标准形式。
- **每个节点带自己的隐藏字段**（concept 0 在 2026-11-29 建议过的那种）。
  - 多得到的：family 的等式在带 `if` 的成员上也不带条件；带 qualifier 的视图上的等式去掉 `concept K`；视图背后的来源不再需要 `add_implication` 与多陈述的那一条。
  - 改掉的既有决定与新的代价：无条件事实 `concept (C.q ?c)` 不再成立（它是为用户设的：展开 parent 的谓词之后剩下的 `concept (C.q t)` 要有办法证）；
    `monoid (group.monoid S)` 不再给出 `concept S`，在变量上搭结构的 lemma 每个节点要多一条隐藏字段的前提；补强、destruction、xOF 到实例的 major 链视图为止（`monoid (group.monoid (G.sub H))` 带的是节点的隐藏字段，不是实例的条件）；
    搜索要能证 `concept (V t)`；被拆开的节点多存一个叶子。
- **每个视图重建出来的值隐藏字段都是 `True`**（今天带 qualifier 的视图的规则，用到 major parent 上）。
  - 得到的：`concept (C.q ?c)` 对每个视图无条件；等式至多带 `concept s` 一个条件，体内实例写 `P = \<S>`、带 `if` 的成员接在不带条件的来源上时不带条件。
  - 代价：每个谓词都要自己多一条 `concept S` 的合取（`monoid (group.monoid G)` 只由叶子决定，与今天不同）；补强、assumption destruction、xOF 都到 major 链的视图为止。5.3 只能取"只取字段"。
- concept 0 的建议：第一种。它正是作者 16:59:53 说的范围（顶层的等式本来就好办，麻烦在类型变了），既有决定不用动，改动最小。
  concept 0 在 2026-11-29 向作者和各会话建议过第二种；两轮评审查出它要改掉的既有决定比当时看到的多，所以改为建议第一种，把第二种作为可以再走的一步列在这里。

### 5.1 base 类型留不留【已定：不留，作者 2026-11-30 02:22:37 UTC「赞同不留，class 叫 concept，谓词沿用 concept」；下面是定之前的比较】

concept D 的小组裁定并实测（`ai-artifacts/concept_D_view_insertion_team_report_2026-11-29.md`，探针在 `concept_D_view_insertion_probes/judge/`）：
读取时插入视图由 D 区在 stage −200 做一步改写，两种做法下都一样写；那个小组当时还裁定 Isabelle 自带的 coercion 两种做法下都不该登记，
这一点后来由作者改定：major 链的视图登记成 Isabelle 的 coercion（5.4）。所以读取不再区分这两种做法，只看类型层自己的利弊。

- **留着**（作者 16:59:53 的话）：`'a group` 是 `'a group.extension concept_scheme` 的类型缩写，谓词 `concept :: 'e concept_scheme ⇒ bool` 仍是一个常量，隐藏字段仍只在 base 那一层（与 5.0 的第一种做法相配）；今天的代码留下的多。
  代价：要一条打印规则把内部类型印成 `'a group`；Isabelle 自己报的类型错误里出现层的构造子（`Clash of types "_ ring.extension" and "_ group.extension"`）。
- **不留**：每个存叶子的 concept 是一个自己的类型构造子，类型照本名印；`concept` 是一个 type class 的唯一操作，每个 concept 类型在 theory 层做一次 `instantiation`
  （不用单纯的重载，因为非 class 的常量在更具体的类型上不能有 code equation，`code.ML:678-686`，而 `concept` 今天有 code；探针 `probe/Class_Probe.thy` 测通）。
  代价：对一切 concept 类型说话的 lemma 带着这个 class 的 sort；`concept_instance x: concept` 取消；class 的名字要批；类型层在 `concept` 命令里做 `typedef` 与 `instantiation` 没有试过。
- 作者 2026-11-30 02:17:52 UTC 的倾向：「我感觉不留也可以，可以用 typeclass 去做：所有的 concept record 都实例化一个 typeclass concept which 只要求具有 `_constraint :: 'a => bool` 这一个字段」，并问哪样更好（他 02:22:37 定了不留，见标题）。
- concept 0 的建议（2026-11-30 改为"不留"）：读取不再区分两种做法之后，"不留"在用户看得见的地方都更干净：类型照本名印、不要打印规则；Isabelle 自己报的类型错误说的是 `group`、`monoid` 而不是 `group.extension`；
  "是不是 concept 的类型"就是 sort；库可以给某一个 concept 的类型单独做别的 type class 的实例（留着 base 时所有 concept 类型共用一个类型构造子，做不到）；extension 不留例外。
  代价在实现一侧：每个 concept 多一次 `typedef`（隐藏字段配上自己那一层）和一次 `instantiation`，类型层改得更多，而且要先在 concept 的树里做出原型才算数。
  （定了之后，类型层的存法改成每个拥有类型的 concept 一次 `typedef`，与今天每层一次相同，多的只是一次 `instantiation`；2.5 末"存法"。）
  名字：class 叫 `concept`、它的操作沿用现在的谓词名 `concept` 是可行的（探针 `probe/Class_Name_Probe.thy`）；因为 `concept` 是命令关键字，class 的名字在外层语法里要加引号（`instantiation … :: (type) "concept"`），项与类型里照写 `'a::concept`。

### 5.2 major parent 的视图常量叫什么【已定：`C.P`，作者 2026-11-30 02:24:52 UTC「赞同用 parent 的名字」】

- `C.P`：用 parent 的 concept 的名字，`group.monoid`、`ordered_group.group`，与 parent 的规则同名。代价：每个 concept 多一个不能用作字段名的名字（它的 major parent 的名字；命名规则 R5 把 major 链上所有 concept 的名字都算上，1.22）；
  报的是 R5 的那一句 `You cannot name a component as "group"⌂ as it clashes with …`（专题计划 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节），不是保留名的那一句。
- `C.super`：`group.super`。那时 `super` 是保留名，也是 `where` 里那个路径段（2026-12-09 起两样都不是，1.22）。印出来不如前者好读。
- 两种都只是常量的名字；视图在体内没有短名（2.2）。concept 0 的建议：`C.P`。

### 5.3 明写的整节点（`P = t`、`q = t`）：节点就是那个项，还是只取它的字段【已定：只取字段，不要末条的变体。作者 2026-11-30 12:28:17 UTC「确认 super = t 仍只设置字段，不要这个变体」】

作者 2026-11-16 的话是「我感觉 `super = sub H` 只是单纯设置字段的语义」，要继承 `t` 的条件就另写一条 `if`；WHERE 计划的表里 `P = t`、`others = t`、`= t` 都是"不带条件"，只有 `名字: "t"` 带。

这一点只在 5.0 取"每个节点带自己的隐藏字段"时才要定；5.0 取另外两种做法时只能是"只取字段"，他的话原样保留，没有可定的。

- **节点就是那个项**：节点的隐藏字段是 `concept t`。`group.monoid inst = t` 不带条件，带 qualifier 的视图也是（`group_hom.G (id_hom K) = K`）；
  `group inst` 里的 `monoid (group.monoid inst)` 就是 `monoid t`，所以 `t` 成立进入新结构的谓词，证明义务里要 `P t`。**这改掉上面那句话**，也改掉他 2026-11-17 接受的"整个视图由一个项给出的等式带条件"。
  refinement 的 concept 上、`P` 与它共用类型的 `P = t` 做不到这一点（2.5 的同类型情形），在那里仍只取字段，于是 `P = t` 有两种意思。
- **只取字段**：他的话不变；节点的隐藏字段是 `True`，等式是 `concept t ⟹ group.monoid inst = t`，`t` 的隐藏字段字面上是 `True` 时条件当场消掉。
- **两种写法各管一种**：`P = t`、`q = t` 取"节点就是那个项"，`others = t`、`= t` 认出的来源取"只取字段"。
- 5.0 定了第一种做法之后：只取字段，他 2026-11-16 的话不变。还剩一个可以另选的变体，他 2026-11-30 12:28:17 UTC 确认不要：让 `P = t`、`q = t` 把 `concept t` 也放进实例自己的隐藏字段。
  那样等式少一个条件 `concept t`（实例自己没有条件时就不带条件），但它等于替用户隐含地写了他规定要明写的那条 `if s: "t"`，改掉他的话。concept 0 的建议：不要这个变体。

### 5.4 读取时插入 major 链的视图、打印时隐藏

这一点归 D 区。concept D 的小组已经裁定并在 stock 的 HOL 上用模型实测（报告 `ai-artifacts/concept_D_view_insertion_team_report_2026-11-29.md`，给作者的八个问题在它的第 11 节；结果 `concept_D_view_insertion_probes/judge/RESULTS.md`）。下面是它的结论与作者此后的决定；细节以那份报告为准。

- **读取与打印的现行规则以 D 区计划 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 12.1 与 `concept_D_step_design_team_2026-11-30/round6/SPEC_v4.md` 第 3 节为准，本文件不重述。**
  读取是 D 区 stage −200 的检查里的一步改写，在类型推断之前，只沿 major 链插入视图；major parent 的视图另由类型层登记成 Isabelle 的 coercion（下一条）。
- **作者 2026-11-30 03:28:01 UTC 在 concept D 的会话里说的**（concept 0 在它的转录里核过）：「要自动插入视图。小组裁定的那一步要开。但若 Isabelle coercion 开启了，则基于 coercion 的也要开。你觉得如何？」concept D 赞同。
  2026-11-30 08:16:12 UTC 他在那边定了（concept 0 在它的转录里核过）：「我 fork 了，新的 agent "coercion" 正在修复 Isabelle 的 coercion 机制。你这边继续保留使用 Isabelle coercion 机制」。
  所以 major 链的视图登记成 Isabelle 的 coercion 是定下的，由类型层在声明 concept 时登记；Isabelle 的 coercion 机制本身由会话 coercion 去修。
  第一版就登记，不等它的新引擎【作者 2026-12-02 12:31:46 UTC 在 concept D 的会话里「第一版就登记」，concept 0 在它的转录里核过；concept D 建议的是等，他没有取】。
  后果（concept D 讲给他的）：在 coercion 开着的 theory（Complex_Main 及其上）里，新引擎做好之前，没写类型的约束变量可能被悄悄读成更弱的命题（下一条）；给用户的建议是 binder 上的结构变量写出类型，文案由 concept D 拟。
  要修的缘由（concept D 的小组实测）：视图登记之后，在 Complex_Main 上自带的机制会把一些文本悄悄读成更弱的命题，如没写类型的约束变量 `∀H∈S. units H = {} ⟶ H = K`（`S` 是群的集合）读成 `∀x∈S. units (g2m x) = {} ⟶ g2m x = g2m K`；带类型标注的约束变量由 D 区那一步先把 binder 上写的类型抄进类型槽，读对（D 区计划 12.1"binder 上写的类型"）。
  读法（concept D 的）：stage −200 的那一步改写总是开着；major 链的视图同时登记成 Isabelle 的 coercion（声明 concept 时由类型层调 `Subtyping.add_coercion`），`Concept.thy` 不去打开 `coercion_enabled`；
  开关开着的 theory（Complex_Main 之上的全部）里，自带的检查再补上那一步看不到的位置（类型要靠推断才知道的参数，如 `monoid.Units (id G)`）。细节以 concept D 的计划为准。
- 这一步只把错误变成读得通，可以晚加，不拖住别的；只有"两个 concept 之间的那串视图"这个函数从一开始就要（D 区的标记与下标、`where`、family 共用，2.3、2.6）。
  concept D 已把模型改成每个 concept 一个类型构造子、把 major parent 的视图登记成 coercion，按三种配置重跑过（D 区计划 12.1"这样定的后果"，`concept_D_view_insertion_probes/judge/RESULTS_Y.md`）。
- **这一步的规格**（concept D 报的）：经三轮（设计、对着实测的对抗评审、合并加独立核对）定稿，又经作者令做的一次安全性核对改了一款（3.3.6 第 5 步），
  现在是 `concept_D_step_design_team_2026-11-30/round6/SPEC_v4.md`（接替 `round4/SPEC_v3.md`，变更在同目录的 `CHANGES_v3_to_v4.md`；此前核对的裁定 `round4/SAFETY_RULING.md`），
  作者看过开销的数字之后批准【2026-12-03 06:09:35 UTC 在 concept D 的会话里「好的，批准这个了」，concept 0 在它的转录里核过；
  concept D 报的：HOL-Algebra 的 3036 条语句上，检查多 3% 到 4%、整次读入多 1% 到 1.5%、打印多约 10%】。此前的模型与 343 行测试在 stock 的 HOL 上测过（`round4/RESULTS_v3.md`）；设计写在 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 12.1。
  规格里讲复合的参数的两款（3.3.5、3.3.6）后来由第六轮的设计取代（下面"这一步自己读通复合的参数"一条）；对类型层、A 区、C 区没有影响。
  - concept D 照小组的意见、在作者给它的授权之下定了的几条（不写类型的变量、插入点、两条路到同一个祖先、`show_concepts`）见 D 区计划 12.1。
  - 打印的规则作者批了【2026-12-01 15:11:45 UTC 在 concept D 的会话里「批准打印规则」，concept 0 在它的转录里核过】：major parent 的视图只在"读印出来的文本会把它插回来"的地方隐藏；
    规则见规格 3.5 与 D 区计划 12.1。
  - 规格新添的两处提前返回（3.8，concept D 量过模型之后加的）：一批项里没有哪个头自己的类型或写出来的类型提到 concept 的类型时，那一步原样交回；项里没有 major parent 的视图常量时，隐藏原样交回。
    为前一处，类型层的"这个类型构造子是不是某个 concept 的"要是一次便宜的查表（按类型构造子的名字）；
    `SPEC_v4.md` 3.8 另把"每个常量的各个参数位置要哪个 concept、结果属于哪个 concept"算一次存进 theory 数据，读的也是这一样。
  - 这一步自己读通复合的参数（`monoid.Units (id G)`、`fst p`、`Gs ! i`、`if b then G else G'`）：对这个参数本身做一次不带 coercion 的普通类型推断，凡参数之外也管得着的类型都固定住
    【作者 2026-12-03 03:22:22 UTC 在 concept D 的会话里：「我的指令很明确。如果 the verification 通过了，就视为我给了确认。」，03:22:48「…通过了的话，我就已经给了确认，就不用再来烦我」，
    concept 0 在它的转录里核过；两个验证者都判通过，`concept_D_step_design_team_2026-11-30/round6/attack_r4_1.md`、`attack_r4_2.md`】。
    连同两点（concept D 03:21:30 UTC 讲给过他）：没声明类型、只在假设里说成群的结构不读（`group H ⟹ monoid.Units (if b then G else H)`，要写 `(H :: 'a group)`）；
    视图丢掉一个类型参数时，原版 coercion 下的读法从"两个类型参数并成一个"变成更一般的类型。
    现行文字是 `round6/SPEC_v4.md` 的 3.3.5、3.3.6。
    它会跑每个已登记的 typ check，所以类型层与 D 区登记的 typ check 不能有副作用。
  - 它对类型层的一条前提：一个存叶子的 concept，它的类型的拥有者与 major parent 的视图要在读它的 header 假设之前登记好，否则读 `assumes "comm_monoid \<S>"` 时还没有从新 concept 出发的那串视图。
    这与今天的次序相符（`concept_package.ML` 里先 `Concept_Type.declare`，再 `read_assumptions`），新设计照此：类型层在 `declare` 里定义类型与视图常量、登记 coercion。
  - A 区与 C 区不为它添函数：header 假设里的视图在 A 区普通的检查里补上；`where` 里整节点由后代类型的项给出，照 2.6 由类型层套上那串视图（`q = t` 也套，concept 0 在作者的委托之下定的，5.16；它就是 concept D 给作者的第 8 问）。

### 5.5 `C.equality` 的形状【已定：沿用批过的形状、去掉 `more`，挂 `[intro?]`（1.8）；下面是定之前的比较】

作者 2026-11-17 批的形状（A 区计划 3.3）：前提逐个列 major 链上每个带名字的字段、每个视图整体、最外一层的 `more`。
现在 major parent 自己成了视图，"major 链上的字段逐个列"与"视图整体比"这两条在它身上说法不一；`more` 的前提两种都没有了。

- 把 major parent 那部分作为一条前提 `group.monoid x = group.monoid y`：与别的视图一致；要逐个字段比时再对那一部分用 `monoid.equality`。
- 把整条链的字段逐个列出：一条定理直接到字段，前提多。这就是作者批过的形状去掉 `more` 那一条；major 链的视图在打印时隐藏（5.4），印出来与今天的例子只差那一条。
- concept 0 的建议（2026-11-30 改为后一种）：逐个列出。理由：它不改作者批过的形状；对用户来说 major 链上的字段仍是这个结构自己的字段（名字不加前缀地继承，视图隐藏）；
  要证两个结构相等时一步就到各个字段，前一种要沿链用 d 次。前一种的形状可以留在类型层内部作证明的中间步骤，不交给用户。

### 5.6 "实例的视图化成来源"装在两个 simpset 里，还是都不装【已定：都装，作者 2026-11-30 02:24:52 UTC「赞同 simp 把"实例的视图"化成它的来源」】

导入的副本必须是用户的 simp 化出来的那种样子（E 区计划 5.3），所以 selector Simpset 与系统的 simpset 要一致：2.8 第 3 项要么两边都装，要么都不装。

- **都装**（`ring.monoid int.ring` 化成 `int.monoid`）：等式不带条件或条件证得出的地方，每个结构一个标准写法；family 里低层成员上证的事实在高层成员上直接可用；extended cong 要它才能跨两种写法改写。
  今天截断的"沿来源走一步"已经是两边都装的，这是它的延续。
  代价是第 4 节第 2 条，以及 2.11 说的带结构参数的成员上的现象；`rewrites` 等式存下时被化过，印出来与用户写的不同（2.8）。
  变体：给带参数的实例也自动导入那些"副本里还留着实例常量"的规则。这改掉作者 2026-11-22 11:59 定的"带参数的实例不自动导入"。
- **都不装**：`monoid.Units (ring.monoid int.ring)` 与 `monoid.Units int.monoid` 在 simp 眼里是两个东西，关于 `int.monoid` 的事实用不到 `int.ring` 上，要用户按名字取等式来接；
  后代的 lemma 照写出来的样子对得上。它还撤掉今天系统 simpset 里对"整个视图由一个项给出"的改写（`concept_type.ML:2389-2400` 的 `add_selector_simproc`）。
- 两边都成立的：类型不再改变，每个节点一条等式取代了每个常量一条 truncate 规则。
- concept 0 的建议：都装。concept A1 同意（它 2026-11-21 定的"项保持用户写的样子"理由是改写改变类型，现在不成立）。

### 5.7 `concept_fact` 的搜索里留多少"按等式接"（2.3、2.11）【已定：三问都不做，作者 2026-11-30 03:35:39 UTC「确认三问都不做」；下面是定之前的三问】

今天搜索里的换算（靠截断转换）做三件事，现在各问一次：

1. **沿实例存下的那一个来源走一步**（2.3）。这是今天的做法原样留下的部分：每个实例一个候选，不用模式、不递归；等式带条件时条件成为多出来的前提（作者 2026-11-21 08:25 的规则）。
   - 留：来源与实例同类型的接法照旧（`comm_monoid (sub.monoid A B)` 由 `sub.comm_monoid` 的 intro rule 得到；`comm_group int_add.group` 由 `comm_group zadd` 得到），带条件的成员上条件一时证不出的情形照旧有答案。
   - 不留：上面这些都丢掉；这类目标只能靠用户自己按名字取等式。
   - concept 0 的建议：留。
2. **伸进参数里接**：同类型的成员套在一个常量里面（`group.center (sub.comm_group G H)` 之于 `group.center (sub.group G H)`）。今天靠 truncate congruence rule；以后中间隔着视图的地方普通的同余就够，中间没有视图的这一种接不上。
   - 做：要一条不带 truncate congruence rule 的新做法（等式两边同类型，用普通的同余，但搜索要在参数里找这样的成员）。不做：这种目标碰不到，用户按名字取等式。
   - concept 0 的建议：不做，等实际用到再说。
3. **按"实例的视图等于来源"反过来匹配**：规则的结论里视图作用在变量上，目标已化成来源（2.11 的第 1、2、5 种）。
   - 不做：块里的规则在不带参数的全局实例上由自动导入的副本补上；丢掉的是带参数的实例上没写 `import_concept` 时的这类规则、写在 theory 层而陈述在视图上的规则（任何实例上都碰不到，要把规则写进 concept 的块里；E 区计划 5.3 说的那种形状的 `[concept_intro]` 规则除外，2.11 第 2 项）、带结构参数的 family 成员上的那种情形。
     它去掉最后一处反过来按等式匹配，那是作者说的第一样麻烦的核心。
   - 做：2.11 里写的做法，有上限。更强，但 B 区三个会话都指出它比"查一张有限的表"复杂（带变量的模式、多个候选、递归）。
   - concept 0 的建议：不做。
   - 定了不做之后：2.11 第 8 项那一种（`rewrites` 等式的左边是实例的应用）由声明 `rewrites` 等式时的补全补上【作者 2026-12-01 14:40:02 UTC 定，2.3】；
     把陈述在视图上的 `[concept_intro]` 规则向前补全的方向，后来由补全方案定了（1.23；2.11 第 8 项）。

### 5.8 major parent 的视图不是导入处（concept E 的提议，2.12）【已定：不是。作者 2026-11-30 08:20:48 UTC「赞同 major parent 的视图不算导入处」】

- 是导入处：`[concept_export]` 的 lemma 在每个后代的 `C.P ?S` 上各多一份有名字的副本。
- 不是：与今天"major 链不用导入"一致；导入于实例时仍经 `V t` 取到祖先的规则。concept 0 的建议：不是。

### 5.9 `名字: "t"` 与 family 的类型规则

- 今天 `名字: "t"` 的结果类型取 `t` 的，family 之外可以比声明的 concept 宽（WHERE 计划第 3 节第 5 项）。没有 more 槽之后结果只能是所声明的 concept 的类型；`t` 是后代类型时套上视图。今天的那一条随 1.2 作废
  【已定，作者 2026-12-01 13:34:45 UTC「确认」，答的是"`concept_instance x: group where 名字: "t"` 的结果类型只能是所声明的 concept 的类型"；此前 2026-11-30 08:32:23 他问过「这是好事对吗？」，1.21】。
- 做法（照 1.21 的"意思不变"；第五轮评审补的；concept C 2026-12-02 对着它的流程确认了，它在本文件通过之后改 C 区计划 5.1 第 4 步、3.6 与 WHERE 计划里 `subog` 的例子）：命令照用户写的样子读 `t`，不给它期望的类型，所以 `t` 按它自己的类型读，D 区的那一步不在 `t` 外面插视图（`t` 里面照常）；
  `名字` 带来的条件是 `if 名字: "t"` 会说的那句话，从这样读出的 `t` 按头读出（WHERE 计划第 3 节第 5 项），如 `group (group.sub G H)`；之后类型层套上视图（2.6），来源是 `V t`，等式见 2.5。
  WHERE 计划第 3 节第 5 项"读 `t` 时把期望的类型定为成员的类型"随之作废：照那样读，D 区的那一步会在写出来的类型上插入视图，条件就照视图的头读成较弱的 parent concept。
  命令在阶段一之前把目标里的 `X` 换成 `V t`；顶上的目标 `D (V t)` 照今天顶上的 `D t` 处理（C 区计划 5.1 第 4 步"裸的 `P t`，顶上的目标 `D t` 也在内"：有可用的规则就留给阶段二），不照"`t` 外面套着视图路径"去构造。
  例：`concept_instance m: monoid where h: "group.sub G H" for G H`，目标 `monoid (group.monoid (group.sub G H))` 由视图的规则接到 `group (group.sub G H)`，就是 `h`，证明只写 `.`，与今天相同；照"套着视图路径"构造的话，幺半群的公理留给用户。
- `t` 是祖先的类型时是普通的类型错误（2.6）。今天 `t` 的 concept 可以是祖先，只要带着宿主的扩展、类型读得成（WHERE 计划第 3 节第 5 项「相同、后代、祖先都可以」）；
  这随 1.2 去掉的 `more = \<S>.more` 没有了：`subog: ordered_group where subgroup: "sub H"`（WHERE 计划第 3 节第 4 项与第 4 节的表、C 区计划 5.1 第 4 步的例子）里 `sub H` 是 `group.sub (ordered_group.group \<S>) H :: 'a group`，读不成；
  要写成 C 区计划 3.6 的样子：`group = "sub H"`、本层的叶子逐个写出、`if subgroup: "sub H"`（2026-12-01 已告诉作者）。
- 作者 2026-11-23 定的"family 的成员写 `名字: "t"` 时 `t` 的类型必须正好是成员的类型"，起因是 `more`。
  【已定，作者 2026-11-30 08:30:41 UTC「同意放开 family 里对 t 的类型的限制」】`t` 可以是成员的类型，也可以是 major 链上更靠后代的类型（套上视图）。
- family 的类型规则：作者同一时刻问「为什么还需要有这个规则？」。答：不需要单独立一条了，它就是隐含的 `P = a.P 参数` 的类型检查（2.7）；留着的只有"接哪个成员不看类型、对不上就报错不另找"与专门的报错文案。

### 5.10 要重新批的文案

凡引了 `('a, 'm) group_scheme`、`extension`、`more`、`truncate`、"part of a family" 的已批文案都要重拟，清单在 `inventory_plans.md` 与 `LOG.md`（concept C、concept D 补的）。设计定下之后逐条拟好报批。
没有一般的授权：作者 2026-12-02 06:56:52 UTC 对 concept A1 说的「用户可见的文字 / 全部交给你自决」只管它当时问的那两行 trace，
他 2026-12-03 08:29:40、08:31:36 UTC 在它的会话里说：「我何时允许你自决了？」「我只是授权了当时你问我的那个特定的问题，那不是一般的授权」（concept 0 在它的转录里核过）。所以重拟的每一句都逐句报批。
`[concept_intro]` 的两句拒绝文案现在在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.4（2026-11-28 09:15:34 批的），5.11 之后结论是 `C (V ?x)` 的规则照收，第二句只在结构项本身是变量时发，引号里不出现视图，句子不变；
B 区 fact 计划 10.1 里拿 `comm_group (group.truncate ?G)` 举的例子写不出来了，换例子即可。新添的那一种拒绝（在 major 链视图下面是"schematic 变量作用在参数上"的结构项，2.11 末条）的文案作者已批：
`A concept_intro rule cannot have a conclusion about a variable applied to a term other than bound variables. The ?f in your "mon (grp.mon (?f ?x))" must not be applied to ?x`
【作者 2026-12-02 12:09:48 UTC 在会话 concept B1 里写下这一句，后面说「批准」，concept 0 在它的转录里核过；填法在 B 区计划 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 9 节】。

### 5.17 hom 的层级里同一个结构有两个项【已定：加节点的等式。concept 0 定，作者 2026-12-02 03:10:56 UTC 委托「你自决」；第六轮评审（`review_design_ruling_6.md`）之后写进正文】

- 不加节点的等式时的后果两样（第五轮评审查出的，这一点的来由）：每一层里同一个结构有两个项（`group.monoid (group_hom.GA h)` 与 `monoid_hom.MA (group_hom.monoid_hom h)`），只按叶子接，simp 不把下层的常量作用在两者上的结果接起来；
  下层 concept 的 simp 规则在映射过的叶子上对不上。今天用 row variable 搭的层级都没有。它们不在作者 2026-11-29 17:06:18 确认的代价里（那时讲的是每层多一对名字）。
- **定了：加节点的等式，只给不需要条件的那种**【concept 0 定，作者 2026-12-02 03:10:56 UTC 委托：「你自决」（答的是"同态层级里是否采用'整个项相等'的等式并自动化简"）；照小组的裁定 `concept_no_extension_2026-11-29/node_equation_ruling.md`】：
  header 的 `where` 把一个整节点交给一个项、而那个项的隐藏字段字面上是 `True` 时，给一条不带条件的等式，从节点到那个项，放进 selector Simpset 与 simp，方向与叶子的等式相同。
  例：`group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`。hom 层级的每一条 `where` 都是这种。两边相等是因为叶子由 `where` 定成相同，隐藏字段都是 `True`（带 qualifier 的视图重建出来的值，2.5）。
  - 跟着定的（`node_equation_ruling.md` 第 4 节，concept 0 逐条向作者报过建议；其中"每一层各记一条来源"是第六轮评审改的）：5.13 的闸多一个条件（被激活的结构项里出现带这种等式的视图时，带标记的条也要化成 selector-normalized form；这个条件后来由闸的预测取代，2.3）；
    实例里整个带 qualifier 的视图由一个项给出时（`GA = K`、`MA = int.monoid`），节点的等式从这个视图下面化到的每一个节点，类型层各记一条来源（2.5）：
    `GA = K` 时 `MA (monoid_hom X)` 的是 `group.monoid K`，`SA (semigroup_hom (monoid_hom X))` 的是 `monoid.semigroup (group.monoid K)`，`hom.A (…)` 的是 `semigroup.carrier_struct (monoid.semigroup (group.monoid K))`；只记一层的话，下一层的节点的等式与它化不到一处；
    E 区在这种视图处只在那个节点上（`N_p (C.q ?S)` 及其下面的层）照 `P = t` 不导入节点的 concept 及其祖先，节点之外的各处照导入（2.12；`GA` 上按名字绑的 `[concept_export]` 副本随之没有）；不给搜索加"从等式右边倒回左边"的一步（那是把等式反过来用，5.7）。
  - 右边带条件的形状（`cring` 的 `cm: "'a comm_monoid" where monoid = \<S>`、右边是带条件的实例）先不加：它会把作者 2026-11-11 接受的两个名字并成一个，且 simp 每改写一处要起一次搜索。
- **2026-12-12 定的两处**（类型层计划第 13 节第 3、4 处）【concept 0 定，同一个委托；三个 Opus agent 各自研究、一个裁判对照代码核过，
  `concept_no_extension_2026-11-29/derived_open_points_2026-12-12/ruling.md`。代价【已知，暂未签收】：作者 2026-12-12 09:24:18 UTC 在会话 B3 里
  「我现在不是很想继续签收代价了，请把所有的代价都列为已知，暂不签收 / 然后我们的工作先继续进行」，concept 0 在它的转录里核过】：
  1. **节点的等式在声明时也封闭。**
     - 情形：header 的节点的等式，节点经过一个自己另有节点的等式的视图 `v`，停在 `v` 的那个节点上面。
       例：`gw = w: ordered_group + c: ee where v = w`；`D = G: "'a group" + h: "('a,'b) group_hom" where GA = G`（header 整个给出同态的一端的都是）。
       不补时同一个节点在变量上有两种化不到一处的写法：`ordered_group.ord (gw.w S)` 与 `ee.od (gw.c S)`；`group.monoid (D.G S)` 与 `monoid_hom.MA (group_hom.monoid_hom (D.h S))`。
     - 做法：用实例那边同一个推导步骤（2.5 末"派生"），给视图补一条节点的等式，把两个名字接起来，反复做到没有新的：
       `ee.od (gw.c ?S) = ordered_group.ord (gw.w ?S)`，`monoid_hom.MA (group_hom.monoid_hom (D.h ?S)) = group.monoid (D.G ?S)`。
       每条由已有的节点的等式组合证出，不读叶子；方向与别的节点的等式相同。
     - 同时收窄实例存来源的那条规矩（2.5 末"做出来的来源存不存"）：只补等式不收窄时，有的实例上的等式会多带一个条件，这是类型层代码评审当初不采纳补等式的理由。
       两样一起：没有哪条等式多带条件，几处少了条件（如 `he.o1`、`he.o2` 上的 `group_hom.GA (he.d …) = group_hom.GA Hm`）。
  2. **同一条路径上做出几条项不同的来源时，照今天的规矩存。**
     理由：simp 在这个节点的另一个名字上先用外层子句的来源，得到的就是存下的那一条；改存另一条，这个节点就有两种化简结果。
  - 代价【已知，暂未签收】：
    - 这类节点化简后是端点那边的写法（`group.monoid (D.G S)`）。写在下层同态写法上（`monoid_hom.MA ?h` 等）的 lemma，在那里只经导入与补全的副本对得上；
      按名字用、证明里手上的 fact 要写 `r[xOF …]` 或 `r[of_concept …]`。与上面加节点的等式的代价同一类。
    - E 区在补出的节点上不导入，由端点那边的副本管（`provided_nodes` 会列出它们）。
      concept E 2026-12-12 确认这正是 E 区计划 5.3 的规矩，别的不被排除；要的只是补出的节点的路径像写的节点那样记：带 qualifier 的视图用它的常量，major 链的视图标成 major 链的视图（`Concept_Type.major_view`）。
    - 一个实例用两个不同的项两次给出同一个节点时，这个节点本来就有两种化简结果；补的等式会改变它下层某个名字化到哪一种。少见。
    - 已有实例存下的来源有变化，没有等式丢失；像 `D` 这样的 concept 的实例，在同态视图上用参数给出一端时，每层多存一条用不到的来源（已证好）。
    - 第 2 处留下的损失：实例把同一块结构直接用参数给一次（`c.v = G`），又夹在外层子句里由逐字段抄出它的实例给一次（`c = ee.lf G H`）时，
      simp 把它化成逐字段的版本，已知 `concept G` 也证不出 `gw.w (gw.p4 G H) = G`，每个字段仍相同；办法是去掉多余的外层子句。几条项条件相同时由子句的次序定。
    - 原有的限制，不是这次加的：实例上带条件的来源，条件 simp 证不出时，挡住同一位置上的节点的等式；"每块结构只有一种写法"只在变量上与条件证得出的实例上成立。
    - 计算（估计，实现时量，与关掉时比，12 次取中位数）：声明这样的 concept，每层补一条等式，每条几微秒；声明实例时每层多推一两条来源，在已分出去的证明里证；
      补全的 D1 打开后，每条补出的等式与表里对得上的规则各补一次，每次 0.12–0.25 ms，对得上的规则 100 条时每个这样的 concept 约多 25–150 ms（猜的）。
  - 实现归 concept A1（类型层计划 6.5、第 7 节、第 13 节第 3、4 处）；要加、要翻的测试与各自要抓的变异在裁定第 6 节。
- 第五轮评审的建议是相反的：接受并写明，不在节点上加等式（理由：会让说在 `group.monoid ?G` 上的群的 lemma 在 `GA h` 上对不上，是拿一批对不上的 lemma 换另一批）。
- 小组查过（2026-12-01，三个检查者、concept E 与 concept A1 的答复、一个裁判；只读，没有跑），三个检查者与裁判都建议加：
  - "拿一批换另一批"不成立：说在 `group.monoid ?G` 上、写在块里、带六种声明之一的群的 lemma，由视图 `group_hom.GA ?S` 处的副本补上，宿主是变量时也一样（concept E 核的）；
    不加时对不上的那一批（monoid_hom 的 lemma 用在照 `GA` 写的项上，群的 lemma 用在照 `MA` 写的项上）没有任何副本补得上。
  - 激活列表是 concept 声明时算好的，`assume "group_hom h"` 时不多做事；列表变短：hom 塔里带标记的条 7、14、23、34 变成 5、8、11、14（手数的），一条 group_hom 的 fact 计入上限的数从 24 变成 12。
    这合作者 2026-12-01 14:53:52 的"尽量少用 concept extraction"。concept A1 主张"证出来绑名字、不自动用"，依据是激活时要多算；裁判照这一点没有采纳。
  - 对用户的代价：simp 之后看到的是最底下那层的写法（`MA h`）；写在 theory 层的、或块里不带六种声明的、说在 `group.monoid ?G` 上的 lemma，simp 之后在 `GA h` 上对不上；
    hom 的块里要挂 `[simp]` 的 lemma 左边得照底层的写法写（被映射的叶子本来就有这条规矩）；经 simp 到的目标碰不到"变量站在节点的等式左边那串视图里面、之后代成其余部分"的存下的条目（2.11 第 5 项变宽）；按名字用的 group 的 lemma、hom 的块里写在上层写法上的 intro、elim、dest 规则，对 simp 化过的项对不上（2.9）；
    节点的等式左边有两层以上的视图时，由变量站在里层视图之下的规则推出、说在节点上的 fact 被挪走（2.11 第 1 项）。后两样是第六轮评审查出的，2026-12-02 已告诉作者。
    这一列代价以补全方案为准（1.23）：写在 theory 层的 lemma 对不上、hom 的块里的规则要写下层写法，由它的 D1、D6、D7、D9 消掉（2.9 末）；
    经 simp 的目标碰不到存下的条目、两层以上的视图上被挪走的 fact，由 D1 补上（concept B1 的原型证过，例 (a)、(b)；2.11 第 1、5 项）；
    没挂任何声明的 lemma、按名字用原规则仍对不上。作者 2026-12-12 07:00:09 UTC 签的功能代价就是它第 6 节。

### 5.16 整个带 qualifier 的视图由后代类型的项给出时，类型层替不替用户套视图【已定：也自动套。concept 0 定，作者 2026-12-01 15:20:44 UTC 听了说明之后委托：「这个交给你自决了，如有需要可以 run Opus agent 讨论一下」；第五轮评审的 O1】

- 定的是下面的 (a)。理由三条：四种"整节点由一个项给出"的写法同一条规矩；它就是读取时自动插入视图的那种位置（位置要序、给的是格），取 (b) 反而要在这一处特意关掉插入、另做一次检查；
  它与作者 2026-12-01 15:11:45 批的打印规则配套（视图只在读回来会被插回去的地方隐藏：取 (a) 印 `ord = g`、读回来还是它；取 (b) 这一处要特例地印全）。
  没有另起 agent 讨论：第五轮评审的评审者、辩护者与裁判已各自看过这一点，裁判的建议相同。
- 例：`ordered_group` 的视图 `ord: "'a order"`，用户写 `where ord = g`，`g :: 'a lattice`。
- 作者 2026-11-21 02:55 的规矩（A 区计划 3.5）：项的类型要与视图的类型相同，转换由用户自己写，不写就是类型错误。定下的 (a) 改的就是这条规矩。
- 两种：(a) `q = t` 也自动套，四种"整节点由一个项给出"的写法（`P = t`、`名字: "t"`、family 的成员、`q = t`）同一条规矩，与他 2026-11-30 03:28:01 的「要自动插入视图」同向；
  (b) 留着他的规矩：`ord = g` 是类型错误，用户写 `ord = "lattice.order g"`。评审与 concept 0 的建议：(a)。它也是 concept D 给作者的第 8 问。

### 5.15 第四轮评审交给作者的三点与查算法的结果（裁定 `review_design_ruling_4.md`、`algorithm_check_ruling.md`，都在 `concept_no_extension_2026-11-29/`）【已定：作者 2026-12-01 06:36:16 UTC 定一点、委托两点（小组定了），12:50:20 UTC 定三点】

- 作者 2026-12-01 06:36:16 UTC 的答复：
  - 说在 major 链视图上的条目给不出 `concept u`：「补上」（已定，1.17，写在 2.3）。
    他接着问：「但这是否意味着设计中更大的问题？你跟各个 agents 好好讨论一下，最好 run Opus agent team 确认我们的算法，看是否有地方需要改进」。
  - 跨 major parent 视图的 header 假设的规则，leap 是哪一种：「交给你自决了，最好跟 agent concept A1 等讨论一下，你们自决。最好 run Opus agent team 去讨论确认」
    「为什么不能跟视图一模一样？为什么要特殊？」。候选：与视图的规则一样，不管目标的 concept 比结论弱几层 leap 都是 0；与 `[concept_intro!]` 的规则一样，弱几层 leap 是几。
    评审的例子：`comm_group` 有 `cm: "comm_monoid \<S>"`，用户有 `0 < ?n ⟹ group (sym ?n)` 与标 `!` 的 `?n ≤ 2 ⟹ comm_group (sym ?n)`，
    目标 `monoid (group.monoid (sym 3))`。前一种只给出 `3 ≤ 2`（假的），后一种给出 `0 < 3 ∨ 3 ≤ 2`，与今天相同。
  - 搜索计划 2.5 的相连的键去不去：「同样交给你和 agent team 自决了」。
- 做了的（2026-12-01）：问了 concept A1、concept B1、concept B2（答复原文在 `answers_of_sessions_2026-12-01.md`）；一个 Opus 小组查了整个算法并就后两点裁定
  （三个说明相同的检查者、一个综合、两个说明相同的攻击者、一个裁判；只读，没有跑任何东西）。
- **"是否意味着更大的问题"的答**：算法没有错，缺的是一条没写出来的不变式，现在写在 2.3 第一条，连同逐格的结果。按它查，靠存下补不上的损失比原来点名的宽（2.11 第 5 项；其中目标照视图或实例项写的，后来由 1.20 补上）；有六处读法要改成在视图下面读或沿 parent 边（2.3 第一条）。
  三个会话与三个检查者的结论相同：现在的形状（当普通视图、照字面匹配、向前补全）是对的。裁判补了一句：它不是唯一的形状（下面第 3 点）。
- **跨 major parent 视图的 header 假设的规则的 leap**：小组在他的委托之下定了（2.3）。五种主张在七个例子上逐个走过（裁定 5.2 的表）。concept A1 原来主张"一律 `d' + 1`"，读了裁定后接受并撤回：同类型时那一行要 1，是因为目标 `comm_monoid t` 并不预设 `ring t`；写在 `ring.monoid R` 上时视图已经预设了它，所以 `d'` 才对。
  concept B1 原来主张"一律 `d'`"，也接受。搜索里算 leap 的函数不用改（三种标记各自的数照旧），声明时定标记的判断归 concept B1。
  他问"为什么不能跟视图一模一样"，答：
  - 视图的规则可以跨过任何 concept 距离，因为它的前提就是那个项本身预设的：`ring.monoid R` 只能写在一个环上，关于它的任何目标都已经带着 `ring R`，视图的规则要的只是这个。
  - `cring` 的 header 假设的规则要 `cring R`，可同一个项 `ring.monoid R` 写在每一个环上，交换不交换都一样；在 `monoid (ring.monoid R)` 这样弱一层的目标上它要的比项预设的多，多出的正是 leap 数的；leap 取 0，评审的例子里用户会独自拿到假的 `3 ≤ 2`。
  - 所以它并不特殊：规则自己的项预设了前提时（拥有类型的 concept，如 `ocg`）它就是视图的规则；前提只对它自己的结论必要时（`cring`）它是 `[concept_intro!]` 的规则；concept 还要别的假设时它不安全。
- **相连的键**：小组在他的委托之下定了去掉（2.3"键"）。它收回他 2026-11-20 03:53 的「5. 赞同补上」，那一条的用途已随 1.9 消失。
- **作者 2026-12-01 12:50:20 UTC 把下面三点都定了**（原话在 1.18、1.19、1.20；写法在 2.3）：三点都照建议。下面是报给他时的说明。
  1. 偏离他 2026-11-30 09:11:56 的"安全"的一处：concept 还要别的假设时，那条规则记不安全。不这样，用户在 `fcring = ring + cm + fin` 上会独自拿到假的条件。建议：同意。
  2. 把 2026-11-21 07:22 的"实例造的结构上，实例所声明的 concept 及其祖先之间的层数不计"推到视图上：视图 `C.q w` 预设 `C w`，沿 parent 边推得出的也算预设的。
     它补上 2.3 里那处只差排序的不同；不安全的用户规则用在这种项上少记一个 leap，与他 11-21 对实例接受的同向。建议：同意。
     concept A1 赞成，并给了它的说法：leap 的表原来缺的就是"一个结构项预设了什么"这一个概念（实例项预设它所声明的 concept，视图 `C.q w` 预设 `C w`，以及它们沿 parent 边给得出的）；
     concept 距离数的是目标的项没有预设的那几层，`keeps` 读作"目标连同它的项预设的，给得出前提"。这样 2.3 第一条里那两处读法的修正（`keeps`、实例造的结构上的 concept 距离）是同一条规则，不是两处修补。
  3. **目标也照它写出来的样子查表**（查算法时一个攻击者提的；concept A1 2026-12-01 查过，是从代码推的，没有跑；作者采用了）：
     目标除了它的 selector-normalized form，也照它在 selector Simpset 之前写的样子查表、照字面匹配。不用任何等式去对别的条目，所以不是他在 5.7 否掉的三问之一。
     - 补上的：目标照视图或实例项写的时候，2.11 第 1、5 项与第 3 项里"写在实例的视图上"的那一种。
       例：`comm_group (osub (osub G K1) K2)` 照写出来的样子是 `comm_group (ocg.comm_group (osub (osub G K1) K2))`，对上 ocg 的视图的规则，接着证 `ocg (osub (osub G K1) K2)`；它是实例项、不被整个改写，osub 自己的规则用两次，到 `ocg G`。
     - 补不上的：目标照来源写的时候（或已经被 simp 化成了 form），陈述在"视图作用于变量"上的规则仍然对不上；它只试目标自己的两种写法，不把等式反过来用。5.13 的激活存下仍然要。
     - concept A1 查的结果：不用动搜索的核心（核心只按一个号认目标），改的是架在表上的那一层与 concept B1 的两个函数（`entries_for`、`match_rule` 要能拿目标写出来的样子）。两种做法：
       把目标写出来的样子并进它的键里（小改；同一个 form 由 k 种写出来的样子到达就展开 k 次、目标也数 k 次，带条件的解各找各的）；
       或把"化成 form"当成一步、不当成同一个目标（concept A1 建议这一种，作者采用的是它，写法在 2.3）：目标按它写出来的样子定键，form 与它不同时，除了照字面对得上它的规则，再多一步系统的、leap 为 0 的步子，唯一的前提是 form 那个目标。
       这样目标每一种写出来的样子都通到 form 那一个节点，它只展开一次，结果不依赖次序，带条件的解共用。代价：推导里目标不再带 form 这个字段、多出那一步（`Intro.Goal`、`goal_thm`、`map_derivation`、测试的打印），要与搜索的重写一起做。
     - 两种做法都要留意的（报给作者时的说法；其中第一条作者 2026-12-02 定了照旧按 form 认，见 2.3）：同一个 form 经另一种写出来的样子出现在自己下面时要按 form 认出来（现有的 `WAIT`）；键变多，记入 `concept_fact_goal_limit` 的目标变多；调用的缓存的键要跟着搜索的键走（要告诉 concept fact cache；后来查明调用的缓存的键不用改，要改的是按 form 定键的表，2.3）。
     - concept 0 的建议：采用，取后一种做法，由 concept A1 写进搜索计划的重写、经小组评审。理由：不采用的话，"子结构的子结构"这类今天证得出的目标会丢，而它正是各计划写子结构的标准写法（C 区 3.6 的 `subog H`）。

### 5.14 family 里是否给每个有类型的 concept 都建一个实例【已定：不建，现行规则照旧。作者 2026-11-30 09:31:53 UTC「好的，赞同你的建议。只要不建中间祖先 `group.monoid int.group` 的表达就是唯一的对吗？」】

- concept 0 的读法："你的建议"指 09:21 那一条的"保持现行规则"（09:29 concept 0 说过不再坚持、等讨论结果；他的后半句说的是"不建"）。已向他说明这个读法。
- 他问的那一句，答：对。没有 `int.monoid` 时，`int.group` 的幺半群部分只有 `group.monoid int.group` 这一个写法，没有等式把它化成别的项（2.8 第 3 项只在节点有来源时才有），印出来是 `int.group`；
  它的字段照旧化成给的值。用户自己先声明了 `int.monoid` 的话有两个写法，simp 把前一个化成 `int.monoid`（1.7），标准写法仍只有一个。
  5.13 的缺口出在节点有来源的地方：family 里接在别的成员上面的成员，以及由 `P = t`、`q = t`、`名字: "t"` 给出的节点；只有一个拥有类型的成员的 family 碰不到它。
- 下面是定之前的材料。

（作者 2026-11-30 09:19:55 UTC 问的）

- 现在的规定（作者定的，C 区计划 5.6）：一条命令只定义一个常量，`concept_instance int: group` 不顺手建 `int.monoid`（2026-11-14 废链常量）；
  family 的链只能在有了常量的点上分叉（2026-11-21"common base 必须有自己的常量"）；成员定义之后不得再补它的祖先（"不得插入祖先"）。
- 这个问题的历史（concept C 的记录 `concept_unary_C_probes/ancestor_constants_discussion_2026-11-21.md`，concept 0 读过）：
  作者 2026-11-21 先定了自动建（「采用只给 major 链上拥有自己类型的祖先建常量」「接受一条命令定义多个常量」），随即说「我现在有点不确定…带来的好处真的大于坏处吗？」；
  两个 Opus agent 对着 A 区、B 区的文件核过，concept A1、concept B、concept C 三方都建议不建；作者 07:04「好的，我们先按不自动建来讨论」，08:35「正式撤回定义成员时顺带定义祖先的常量」。
- 当时反对自动建的理由，新设计下各自的去向：
  - 每个 family 都会有 `monoid.Units int.ring` 与 `monoid.Units int.monoid` 这一对 simp 接不上的写法（核 A 区的 agent）。**simp 这一半没有了**：前一个读进来是 `monoid.Units (ring.monoid int.ring)`，`ring.monoid int.ring` 由 simp 化成 `int.monoid`（1.7）。
    搜索那一半还在，就是 5.13；而且化成来源本身有代价（说在视图上的 theory 层规则对这个成员不再触发，2.11 列的各种情形），建了祖先就落到几乎每个成员头上。
  - 自动建出的祖先，它的 concept 没有 truncate congruence rule 时证不出自己的 concept fact（核 B 区的 agent）。**没有了**：`monoid (ring.monoid int.ring)` 由视图的规则得到。
  - 每个成员在 B 区生成的东西（规则、存着的定理、destruction lemma、一次激活、表里的条目）按拥有类型的祖先的个数成倍增加（concept B）。**还在**。
  - 带 `if` 或带结构参数的成员：自动建出的 `sub.monoid G H` 参数是群、隐藏字段里是群的条件，名字与内容不符（concept A1）。**还在**。
  - 一条命令定义多个常量，推翻 2026-11-14 的"一条命令只定义一个常量"，结束提示的文案要重拟。**还在**。
- 对两种设计一样、所以不算理由的：兄弟 theory 合并时的冲突条件相同；带参数时先声明 `sub.group` 之后，monoid 那一层都已被它定死，事后的 `sub: ring` 两种设计下都被拒绝
  （差别只在报错：不自动建时是"common base"那一句，自动建时是点名用户没写过的 `sub.monoid` 的类型错误）。concept 0 第一次回答作者时把这一条当成了自动建独有的害处，是错的。
- 摆着的做法：照旧；每个拥有类型的 concept 都自动建；只对没有条件、没有结构参数的成员自动建；一律要求从浅到深声明（每个成员声明时，它下面拥有类型的各层都得已有成员）。
- 三个说明完全相同的 Opus agent 各自讨论的结果（作者定了之后回来的；报告 `concept_no_extension_2026-11-29/family_ancestors_1.md` 至 `_3.md`，只读文件、没有实测）：
  一个建议照旧，一个建议一律从浅到深，一个建议只对没有条件、没有结构参数的成员自动建；三个都认为"每个拥有类型的 concept 都自动建"不可取。没有哪一个指出照旧有走不通的地方。
  - 支持照旧的：照旧时，"视图化成来源"的各种代价与 5.13 的缺口只出在用户自己搭了几层的地方；另外三种做法下它们落到几乎每个下面有拥有类型的层的成员上。
    照旧接受"一律从浅到深"所接受的每一种声明次序、结果相同，后者只是多一条禁令。
  - 照旧的代价：只声明了 `int.group` 之后想加 `int.ring`，要回头把 `int.monoid` 定义在 `int.group` 之前（作者 2026-11-21 批过这句报错与 TAT 的"从浅到深"提示）。
  - "一律从浅到深"走不通的地方：底下那一层没有同样参数的自然实例的 family（群对正规子群的商：没有同样参数的"商幺半群"），用户被迫写一个名不副实的成员。
- concept 0 与 concept C 的看法：照旧。

### 5.13 激活时存下 selector-normalized form 被挪到来源上的 fact【已定：小组在作者的委托之下定，作者 2026-11-30 13:35:23 UTC 批准了方案与代价】

- 批准：作者在 concept B2 的会话里（concept 0 在它的转录里核过）2026-11-30 13:35:23 UTC「激活口子的裁决：代价批了」「激活口子的方案批准了」。
  下面"它改动的作者的既有决定"三条与别名那一点都在 concept B2 给他的报告里，随这次批准；别名那一点他没有单独说话。
  B 区的写法在 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.3"视图的 fact 留在激活列表里，带标记"一条与 `CONCEPT_FACT_ENTRY_PLAN.md` 2.2、2.3、3.5。

- 委托：作者在 concept B2 的会话里（concept 0 在它的转录里核过）2026-11-30 10:19:14 UTC「这个你启动 Opus agent team 讨论一下最佳方案是怎样的」；10:19:54「然后我交给 the team 自决了」；
  10:29:19「好的，我不反对，可以让小组从整体上看看能否优化整个设计与整个系统整体」。对 concept 0，10:30:26：「这个我不反对，B2 在走 Opus agent team 讨论了」。
- 裁定全文：`concept_view_facts_gap_report_2026-11-30.md`（三个设计、四个攻击、一个裁判、一个独立核对；只读文件与推理，没有跑任何东西）。规则写在 2.3，代码怎样改写在 2.11。
- 为什么走不通：一句关于结构变量的话（`ocg ?S ⟹ comm_group (ocg.comm_group ?S)`）有两个用法。倒着用，当规则照写出来的样子匹配，不用存；顺着用，结构知道了就存下一个实例。
  视图的 fact 当初一律选了倒着用（作者 2026-11-21 03:28）。simp 把实例的视图化成来源（1.7）之后，倒着用的规则碰不到已经写在来源上的目标（照视图写的目标照它写出来的样子对得上，1.20）；碰得到碰不到要到激活时才知道，所以这个选择从声明时挪到激活时。
- 批准之后收紧过一处（2026-12-02）：给出规则前提的那另一条也得只带前提 `C ?S`，报告 1.3 的归纳要它才成立（2.3；B 区新计划的评审查出的）。
- 报告 1.3 的不变式说的是被激活的那个项本身；条目里留着的变量日后代成别的项时它不管（2.3 第一条、2.11 第 5 项；查算法时查出的）。
  原先批的闸的理由（被激活的结构项与条目里没有实例常量、被激活的结构项里也没有带节点的等式的视图时，没有等式把视图整个改写）对一次激活成立，对存下的带变量的条目不够：被 header 的 `where` 映射的叶子与节点的等式在变量代成 `ring.add R`、`group_hom.GA h` 时也改写。
- 它与 concept 0、concept B2 原先的候选不同的三处：这些条留在同一张列表里打标记，不另设一部分；存不存比的是这一条整个的 form，不是"结构项的头挪没挪"
  （后者在来源同类型的成员上、在跨两层视图的 header 假设上会丢 fact）；这一条与被激活的结构项都不含实例常量时连实例化都不做（5.17 之后闸另加一个条件：被激活的结构项里也没有带节点的等式的带 qualifier 的视图；这两条条件后来都换成了快的那一步与预测，2.3）。
- **它改动的作者的既有决定**（小组在委托之下定的，已报给他）：
  - 2026-11-21 03:28「赞同视图的 fact 本身不进列表」：字面变了，视图的 fact 与跨 major parent 视图的 header 假设留在列表里、带标记。
    留下的实质：激活列表里的一条，它自己的规则照写出来的样子够得着的地方，永远不存；在变量上，这样的条什么都不存，除非被激活的结构项里有带节点的等式的带 qualifier 的视图（原先批的闸的第二个条件，今天由预测判，2.3 的例 3；5.17）。
  - 2026-11-23 09:38 对"初版维持 03:28、记成例外"的「可以」：收回。那个例外在视图等式的条件于激活时消得掉的地方都补上了。
  - 2026-11-20 16:53:37 对"只带一个 concept 前提的 intro rule 不进激活，仍放 intro table"的「赞同」里关于视图的规则的那一半：收窄。
    （裁定的报告里这一条的日期是 2026-11-21，有误。）视图的规则与跨 major parent 视图的 header 假设的规则，在列表里实例化之后是带标记的条，form 不同的地方顺着存下；
    规则本身照旧留在 intro table 里倒着用。用户自己的只带一个 concept 前提的 intro rule 不受影响。
- **代价**（报告 1.7；数字来自 2026-11-23 那两次用模型数的研究，照这个设计的读法；时间没有量）：
  - 列表变长：HOL-Algebra 译成 67 个 concept 后合计 22 条变成约 84 条（今天非空的 22 变 32）；`Padic_Field` 照计划的译法 0 变 26，把 sublocale 抄成 header 假设时 73 变 175，写成视图时 26 变 218（系到视图上的整块 `where` 有节点的等式，系到 `\<S>` 上的没有；没有节点的等式时 30 变 271）。
    为测试搭的复合结构（都落在今天是空的列表上；它们的整块 `where` 都系到带 qualifier 的视图上，有节点的等式）：`module_hom` 4 条，短正合列 7，短正合列之间的态射 19（另带一个 module 视图时 25）；
    长度 3、5、8 的链复形 10、16、25，它们之间的态射 23、37、58（链复形这两组是研究里"改写嵌套的视图项"那一栏的数，没有照定下的范围重跑）。没有节点的等式时依次是 6、23、69（89）与 30、56、95、89、159、264。
    （concept B2 向作者报代价时讲的是 HOL-Algebra 与 `Padic_Field` 的数，没有这一组；concept 0 2026-11-30 报评审结果时告诉了他 264 这个数，那是没有节点的等式时的数。）
    视图套视图、各层的下层结构不系在一起时随深度指数增长（2、6、14、30…，结构本身就有这么多不同的分量）；每层两个、由整块 `where` 系到带 qualifier 的视图上时是平方的（2、5、9、14…；没有节点的等式时同样指数增长）；2.9 的 hom 塔有了节点的等式之后是线性的（5、8、11、14，手数的；没有它时 7、14、23、34）。
    结构一层层成对地套、各层不共用时列表与时间按层翻倍（2、6、14、30），这一条作者签收了【2026-12-12 09:16:45 UTC 在会话 B3 里「第 6, 8, 9, 10 条签收」，第 8 条就是它；
    B3 09:05 UTC 的表第 8 行，09:13:36 UTC 用 hom、square、cube 讲过，并告诉他用 `where` 把相同的结构写成同一个时数会少；concept 0 在它的转录里核过】。
    他看到的只是条数，没有时间，也没有译本库的数。
    上面这些数都是带着 record extension 数的（major parent 不是视图），hom 塔的除外；取消之后每个结构项每层 major 链再多一条。
    取消之后的数：`concept_no_extension_counts_2026-12-02/report.md`（concept B2 的一个 Opus agent 把 2026-11-23 的 Python 模型改成本设计的规则；没有跑 Isabelle，没有评审，数的是条数、不是时间）：
    HOL-Algebra 的译本 207 条（上面的 84）；`Padic_Field` 写成视图时 722 条（同一译法带着 extension 时 210）；`module_hom` 10，短正合列 15，它们之间的态射 35；长度 3、5、8 的链复形 15、23、35，它们之间的态射 31、49、76。
    新添的几乎都带标记，在变量上一般不存；照当时的数法（1 加列表的条数）都计入上限：一条 ring 的 fact 计 4，`ses_mor` 的计 36，`padic_fields` 的计 179，单独一条就超过当时 `concept_extraction_limit_in_nested` 的 100。hom 塔手数的两组数它都算出相同的。
    2026-12-05 起数法改了，被闸跳过的条不数，两个默认值改成 100 与 50（2.11）；照新数法的数没有算过。
    仍要在第一个移植过来、带三层 hom 塔的库上数（concept B2 的计划里这样记着）。
  - 每次激活：在含实例常量的结构项上，每个带标记的条一次实例化、一次有上限的 selector Simpset、一次比较；别处（`assume "ring R"` 在内）没有；被激活的结构项里有带节点的等式的视图时（`assume "comm_group (group_hom.GA h)"`），同含实例常量时一样（这是原先批的闸下的代价；2026-12-05 修闸之后的做法与量到的时间在 B 区新计划第 7 节）。计数照 2.11（2026-12-05 改过：被闸跳过的条不数；两个默认值改成 100 与 50）。
  - 距离：带条件的实例上，存下的条目带着前提 `concept (x ?a)`，声明时的判断有之前是不安全的规则（+1），而变量上没被改写的视图上的同一个目标是 0；
    所以写在来源上的目标比旧的转换最好的情形远一步。前提只是充分的，这样算是对的；手里的 fact 通常当场消掉条件，很少决定结果（报告 1.6）。
  - 多出的条目：实例比它的来源多说了话的每个节点一条；别名的每个视图一条重复的；视图在声明时就挪动了的那些条，每次激活都存（节点的等式之下也有：节点上的 concept 比右边的说得多时，如 `ab_hom` 的 `comm_monoid (monoid_hom.MA …)`，变量上也存；没有节点的等式时这一条带标记、变量上不做）；激活说在有节点的等式的视图上的 fact 时，被挪动的带标记的条都存下（`assume "comm_group (group_hom.GA h)"` 存 `comm_monoid`、`semigroup`、`carrier` 三条，`group_hom h` 在手时后两种重复；`monoid` 那一条不在列表里，同一个结构项上的 `comm_monoid` 盖住了它）；带条件的 family 里有冗余的条目（不改变任何结果）。
- **仍然碰不到的**（报告 1.8；目标照视图或实例项写的时候，2.11 第 1 项、第 2 项里的 `[concept_intro]` 规则、第 5 项、第 8 项与第 3 项里写在实例的视图上的那一种由 1.20 补上，2.3）：来源的条件在激活那一刻证不出、后来才有的（2.11 第 3 项，连同办法）；陈述在视图上的用户规则（2.11 第 1、2 项，照旧）；系统存下的带变量的条目（2.11 第 5 项，照机制说，不只 family 成员：体内实例、带参数的全局实例、嵌套的、`ring.add R` 这种映射了叶子的视图上的，都在内）；
  来源省掉了一个参数的带条件实例；别名（有意分开的两个结构）；一种被接受的过时情形（带 `rewrites` 的 refinement 成员声明在它上面的成员之后）。
- **报给作者的**（报告第 4 节的八点，由 concept B2 报；concept 0 没有逐点核那份报告里是否八点都在）。其中与本文件的决定相碰的一点，concept 0 2026-11-30 另向他说过：别名会给出关于它来源的视图的 fact。
  `zadd: comm_group where group = int_add.group` 之后，`comm_monoid (group.monoid int_add.group)` 证得出（这个目标里没有 `zadd`），而 `comm_group int_add.group` 仍证不出。
  它是 1.7 的后果（别名的视图与来源的视图是同一个标准写法，simp 本来就这样用），是真的；但它把作者 03:22:39 说要整个分开的两个结构接上了一部分。

### 5.12 化完之后两边相同的 `rewrites` 等式【已定：发 warning 并忽略。作者 2026-11-30 10:44:45 UTC，文案是他给的】

- 用户在 `int.ring` 上写 `rewrites "Units int.ring = Units int.monoid"` 这样把两个成员接起来的等式，照 2.8 把左边的参数化过之后，两边成了同一个项。
- 作者定过（2026-11-20 15:18、16:01，C 区计划 5.1）：每条 `rewrites` 等式都登记为 simp；一个实例的全部等式按书写顺序绑成 `x.rewrites`，单条用 `x.rewrites(2)` 引用。
- 实测（concept 0，2026-11-30，stock Isabelle2026 的 HOL 会话，探针 `concept_no_extension_2026-11-29/probe/Refl_Simp_Probe.thy`，不提交；与 concept E 2026-11-22 测的一致）：
  `f a = f a` 登记为 simp 之后，simp 在含 `f a` 的目标上 3 秒不返回；带条件的 `Q ⟹ f a = f a` 在条件证得出时同样，证不出时正常返回；目标里没有这个项时正常返回。
  不登记、只由用户点名引用它时也一样：`simp only:` 引它、`unfolding` 引它，都 3 秒不返回。
- 所以这样的等式既不能登记为 simp，也不能留在 `x.rewrites` 里。三种做法：
  1. 声明时报错，让用户删掉这条等式。两条规定都原样保住。
  2. 收下但整条丢掉（不登记、不进 `x.rewrites`）。`x.rewrites(2)` 不再是用户写的第 2 条。
  3. 留在 `x.rewrites` 里、只是不登记为 simp（concept 0 原先的建议）。用户把 `x.rewrites` 交给 `simp only:` 或 `unfolding` 时不停机，不可取。
- **定了：发一条 warning，然后整条忽略，不报错**【作者 2026-11-30 10:44:45 UTC：「建议 The rewriting "Units int.ring = Units int.monoid" is redundant and thus ignored」
  「然后不报错，而是报警上述，然后直接忽略」；它取代他 10:43:13 的「赞同第 1 种」】。文案是他给的，逐字：
  `The rewriting "Units int.ring = Units int.monoid" is redundant and thus ignored`
  引号里是用户写的那条等式，照他写的样子。
- "忽略"的读法（concept 0 的，已向作者说明）：这条等式不登记为 simp，不进 `x.rewrites`，用户也没有它的证明义务。
  `x.rewrites` 里是留下的等式，仍按书写顺序，`x.rewrites(k)` 数的是留下的；一个实例的等式全被忽略时不绑 `x.rewrites` 这个名字（与没写 `rewrites` 子句的实例一样）。
  每条被忽略的等式各发一条 warning，发在那条等式的位置上。
- 判断在命令读各条子句时做，在陈述证明义务之前（warning 也在那时发）：两边头上那个常量的各个参数都照 2.8 化过之后，左右两边是同一个项（右边只为这个判断而化，存下的右边照写的留着）。
  例：`rewrites "Units int.monoid = Units int.ring"`（作者那条两边对调）的右边 `monoid.Units (ring.monoid int.ring)` 化参数后是 `monoid.Units int.monoid`，与左边相同，照样发 warning 并忽略；
  只化左边的话它登记为 simp，与 1.7 的视图等式来回改写，simp 不停。下面两点对两边都适用。
  它必须与最后存下的样子一致，为此有两点（concept C 对着它的流程提的，它实现）：
  - 化参数时用本实例的视图等式只带 `concept X` 一个条件的那个版本（`X` 是正在声明的实例；读子句时"实例成立则来源成立"的蕴含还没有交给类型层，但 `concept X` 已在上下文里）。
    否则带条件的 family 成员上，读子句时视图化不掉、看不出多余，存下时却成了两边相同。
  - 化参数用的 selector Simpset 是加进本实例自己的 `rewrites` 等式之前的那个。这样一条等式多余与否只看 theory 与这一条等式自己，不看同一个实例的别的等式。
- 用户给被忽略的等式起的名字（`rewrites e: …`）也不绑（concept C 补的）。

### 5.11 `[concept_intro]` 规则结论的形状【不用定了：搜索里 major parent 当普通视图处理（1.11）之后，这条限制不需要搬过来】

作者 2026-11-17 与 2026-11-21 定的：规则结论的结构项去掉外面的截断之后不得是变量（`… ⟹ comm_group ?G`、`… ⟹ comm_group (group.truncate ?G)` 都不许登记）。
截断没有了，后一种写不出来；前一种照旧不许。`… ⟹ monoid (group.monoid ?G)` 的头是常量 `group.monoid`，可以登记，与结论写在别的视图上的规则一样（2.3）。

## 6. 没有核实的

1. 类型层、`concept` 命令、reasoner、搜索、tactic 与 `concept_instance` 命令已照本设计写出，2026-12-04 合入 `contrib/concept`（`c4596d2`，concept A1、B1、C），之后又有许多次提交（到 `aa9363b`，2026-12-12）：
   闸修成现在的样子（`9a279bc`、`b4373ba`），两个默认值（`43ea2bf`），声明时给存下的条目定安全或不安全（`18b0ccf`），E 区要的钩子（`9910f97`），实例的上下文与名字的检查等；
   E 区的导入第一版（`7328b05`：`concept_import.ML`、命令 `import_concept` 与 `use_concept`，测试 session `Concept_Import_Test` 在 `tests/Import/`；还没有分情形的那一部分，E 区计划 11.5）；
   item rule（`2131ab4`、`69a99c5`，2.11）；xOF（`eec2535`，2.3）；块里声明的类型的短名（`f6ac124` 起）；`concept_fact` 整次搜索的缓存（`6d8054d`、`6ddbc4f`）；各区的测试 session（`tests/ROOT`）；
   `where` 左边的名字、命名规则与 `(no_type_reuse)`（`7c30518`，1.22）；base 换成 extended_cong（`7dce9df`，第 7 节）与导入 extended cong 的规则（`d83cffe`）。
   试到与没有试的见类型层计划第 13、14 节、B 区新计划第 16、17 节与 E 区计划。
   D 区读取的那一步在原型文件 `concept_notation.ML` 里提交了（`e73dc90`），还没有被 session `Concept` 加载。
   此前的探针：手写的 theory 里试过 class `concept` 与它的一个实例（`probe/Class_Probe.thy`）；
   concept A1 的探针（`concept_A_prototype/noext_probe/Storage_Probe.thy`，会话 HOL）在 theory 层的 ML 里做通了 `typedef` 之后接 `instantiation`、2.5 末的存法、实例的视图等于来源与 code，没有接 `concept_type.ML`。
2. 2.3 与 2.11 现在的文字：concept B1 对着它的代码核过 5.13 之前的那一版（"各句对得上"，是从代码推的，没有跑）；5.13 的裁定只读文件与推理，没有跑任何东西；
   搜索里 major parent 当普通视图之后各个例子的结果是 concept A1 在纸上核的。
3. D 区读取那一步：规格 `round6/SPEC_v4.md` 的模型与测试是在 stock 的 HOL 上用替身类型搭的，开销在 HOL-Algebra 的语句上量过，没有接 concept 的代码；
   新 coercion 引擎进补丁之前要补的在它的第 11 部分。
4. 第 4 节第 6 条的行数。
5. 新设计下自动导入实际多出多少副本。
6. 探针只在 stock 的 HOL 上用 `typedecl` 的假类型做的，没有碰 concept 的代码。
7. 查算法的裁定只读文件与代码、在纸上走例子，没有跑；跨视图的 header 假设的规则在声明时定标记的那个判断已写进代码（`concept_reasoner.ML` 的 `safety_on_views`），它在三种标记的例子上测过没有，本会话没有查。
8. 1.19 超出裁定 5.2 那几行的排序变化没有逐个走过；`concept_entailment` 里到谓词 `concept` 那一条的距离定在搜索的新计划里（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 2 节第 4 项与 5.2）：从拥有类型的 concept 算一层；refinement 经它的块，是它到那个 concept 的层数加一。
   "concept 距离只数目标的项没有预设的那几层"作为算法怎样读，那份计划的评审也更正过（数到的预设的 concept 要给得出目标的 concept）；它取代 2026-11-21 对实例项的那条公式（有两种情形结果不同，列在那份计划 5.2）：作者 2026-12-02 04:47:11 UTC 在 concept A1 的会话里把这一问交给它自决（「问题 A 交给你自决，最好 run Opus agent(s) 讨论一下」，concept 0 在它的转录里核过），它经两个 Opus agent 辩过之后定的。
   那份计划第 11 节另记着一种更根本的数法（没有采用，重写距离的代码时再看）。
9. 1.20 的做法作为搜索的新计划第 4 节经过一轮小组评审（2026-12-02），代码写在工作副本里、有测试（concept A1 报，搜索的新计划第 9、10 节）；目标写出来的样子与它的 selector-normalized form 不同的情形有多常见没有量。
   simp 交来的目标能不能经 Isabelle 的 congruence simproc（`Congproc`，在参数化简之前调）照写出来的样子交给搜索，没有查；改写规则的条件它帮不上。由 concept A1 在搜索的重写里看，采用前报作者。
10. 2.11 第 5 项的损失假定 `osub`、`center`、`ab` 的条件在算 form 时证得出，没有在真的证明上下文里核。
11. 节点的等式（5.17）：类型层的副本里已做出，用户的 simp、selector Simpset 与 attribute `concept_selector` 三处都给出它，实例上一层的来源也有测试（类型层计划第 14 节）。
    hom 塔的激活列表（`hom` 起往上）concept B1 在它的草稿代码上得到 2、5、8、11，与模型数的相合。
    还没有核的：它是否在 `concept` 命令里视图处的自动导入之前就在 selector Simpset 里；类型层是否拒绝被两条嵌套的 `where` 映射两次的叶子；实例上三层以上的来源；链复形的两组数在定下的范围里。
    concept A1 测出来、还没有补的两处，同一个节点在那里仍有两种化不到一处的写法（类型层计划第 13 节）：
    实例的子句给的不是整个视图、而是视图下面正好是节点的等式的那个节点时（`v.ord = int.order`），节点的等式化到的那个节点没有来源；
    header 的 `where` 用一条会被 parent 自己的节点的等式改写的路径写节点时（`where h.order = od`，`pl` 有 `lat.order (pl.h ?S) = pl.ord ?S`），这个 header 的节点的等式不触发，写成 `where ord = od` 就没有这个问题。
12. 给带前提的激活条目定安全或不安全的那个声明时的判断里"`E` 是 `E'` 或它的后代"跨视图时沿 parent 边读（2.3 第一条；不是激活列表里的一条"带标记"那件事）：是第二次复核之后照搜索的新计划第 11 节的提问添的读法，没有经评审。
    concept B1 已照它实现（`contrib/concept` `18b0ccf`，`premises_given` 用 `gives_along_parent_edges`），它的十九个 session 通过；有没有专门在跨视图的例子上测，提交说明里没有写。
13. 声明 concept 时那次遍历里，被补强换掉的条（换进来的 `D u` 给得出 `P (V u)`，`u` 是实例项）还留不留在激活列表里。2.3 的字面是留；B 区计划 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 7 节第 4 项：第一版照字面留。
    这样的条都含实例常量；原先批的闸对它们从不关上，留着就每次激活都要化成 form（模型数的：`ring_ideal` 的列表 146 条变 286 条，是照原先的闸数的）；现在的闸照预测判，`u` 有来源时照样化。
    concept 0 的提议（B 区计划第 7 节第 4 项记作候选）：只在类型层给 `u` 在 `V` 够得着的节点上记着来源时留，否则丢掉；理由是没有来源就没有等式能在激活时把 `V u` 挪走。它靠着"声明 `rewrites` 等式时补全"留着；没有在代码里走过。
14. （原先批的闸的两个漏处；2026-12-05 修闸之后由预测管，`9a279bc`。留着作记录。）闸的一个角落：`rewrites` 等式的左边不含实例常量、右边是带来源的实例常量时（`units G0 = int_u`，`G0`、`units` 是普通常量），激活 `G0` 上的 fact 时带标记的条被闸挡下，而它的 form 已挪到 `int_u` 的来源上。
    没有找到哪条规矩不许写这样的等式（迭代小组最后的裁决里另有一种候选的闸）。迭代小组提议给闸加第三个条件；它同时提议让闸管不带标记的条，那一半有反例（被 header 的 `where` 映射的叶子在变量上也改写），已告诉它。两件都随激活的做法一起定。
    已批的闸（只管带标记的条）在被映射的叶子上也漏：concept B1 2026-12-02 在移植上跑出来的（`concept_B_prototype/port/lists/Activation.thy`）。concept 0 此前论证过"带标记的条在这里没有事"，那是错的：
    叶子被映射到的值里有实例常量时（`concept 'a cfn = f :: "nat ⇒ 'a ring" + assumes "cring (f 0)"`，`zfn` 的 header 写 `q: "int cfn" where f = "λn. int.ring"`），`cfn.f (zfn.q z) 0` 化成 `int.ring`，
    `comm_monoid (ring.monoid (cfn.f ?S 0))` 的 form 因此挪到 `comm_monoid int.monoid` 上，而闸看不见。
15. 打标记的规则里"给出规则前提的那另一条也得只带前提 `C ?S`"（2.3）：漏洞与改法都是在纸面上推的，没有跑。

## 7. 与别的文件的关系、实施的次序

- 本文件经方案评审通过之后要改的计划（每个文件由它的维护会话改，改之前各自报作者）：
  - A 区声明计划：2.1（parent 边的定义）、2.2、2.6、第 3 节（3.1、3.3、3.5 的截断部分、3.7 整节、3.4 的类型打印）、4.1、4.2、10.1。
  - 类型层计划：由 concept A1 新写的 `CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md` 接替，`CONCEPT_OWN_TYPE_PLAN.md` 冻结；新计划 2026-12-02 经方案评审
    （裁定 `concept_type_layer_plan_review_2026-12-02_ruling.md`，"改完所列各处即通过"，已照改）。`CONCEPT_TRUNCATE_CONG_PLAN.md` 整份作废。
  - `CONCEPT_FACT_SEARCH_PLAN.md` 已冻结，不直接改：下面列的它的各节由 concept A1 新写的搜索计划 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 接替（2026-12-02 已有，它的第 4 节、5.2 的算法读法与 5.5 经过一轮评审）。
  - 搜索计划 2.1（family 共用的键）、2.2、2.4、2.5（相连的键、`super` 参数的键：去掉；类型层计划与 C 区计划里写这些连接的地方随之，concept C 的 `define_instance`）、3.1、3.2、
    4.2（"结构项的头"；leap 的表里跨视图的 header 假设的规则落在已有的三行里；concept 距离只数目标的项没有预设的那几层，`keeps` 同样读，1.19）；
    第 3 节与搜索的那一层（目标按它写出来的样子定键、"化成 selector-normalized form"是一步，1.20；解法表、`WAIT`、推导里目标的 form 字段）；
    `CONCEPT_FACT_CACHE_PLAN.md` 9.3（目标由 form 连同假设来认）与第 3 节的表；`WITH_CONCEPT_CACHE_PLAN.md` 里调用的缓存的键本来就是交给搜索的命题，不用改（搜索的新计划 4.6）；
    `concept_view_facts_gap_report_2026-11-30.md` 1.3 的不变式只管被激活的结构项（5.13）；`CONCEPT_B_FACT_PLAN.md`（7.3 视图的事实、10.1 的文案）；`CONCEPT_FACT_ENTRY_PLAN.md`、`CONCEPT_FACT_CONDITION_PLAN.md` 里 concept B2 在文件开头的注里列出的各处；
    `CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.1、2.3（"header 假设的规则不再进 intro table"一条：跨 major parent 视图的 header 假设除外，1.11）、
    2.5（四种情形的表第一行：原来的由视图的规则推得回来，不是由 `concept_entailment`；另加"说在 major 链视图上的条目也放 base 事实"，1.17）、第 4 节、6.1。
  - C 区：3.6、4.3、5.1、5.2、5.4、5.6、10.1、11.2；`CONCEPT_INSTANCE_WHERE_PLAN.md` 第 2、3 节、第 4 节的表与第 5 节里指向相连的键的那一行；C 区计划 5.1 第 7 步里写这些连接的一行；`CONCEPT_INSTANCE_CONTEXT_PLAN.md`；`CONCEPT_TAT_NOTES.md` 第 2、9、11 条。
    （concept C 2026-12-02 已照本文件改写这些，经一轮方案评审，没有提交。）
  - D 区：notation 计划 6.3、6.4、6.5、6.8、6.10、10.1；标记计划（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`）第 6 节与它讲类型怎样认同、讲 `more` 的两处。E 区 5.3、11.5。
  - 索引的术语表、第 10 节讲"例句里印出的类型"的一条与 `:188`、`:391` 两处；`CONCEPT_TAT_NOTES.md` 第 5、8、10、18 条（连同上面的第 2、9、11 条）。
  - `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 5.7（经过 concept fact 的循环，设计、没有实现）：第 2 条对结构项的头的条件里，"截断常量"改成 major 链的视图常量，头照项本身读（2.3 第一条）；
    第 1 条（化成 form 不会改动一圈里的任何 concept fact）与"仍由上限结束的"那一列，要加上在变量上也改写的两种：节点的等式，被 header 的 `where` 映射的叶子；
    `CONCEPT_AGENT_README.md` 第 1.3 节末条（例句里印 `C_scheme`）、第 8 节，与它讲本文件怎样通过的一句。
  - `WITH_CONCEPT_CACHE_PLAN.md` 4.2、4.8、4.9 与测试；`EXTENDED_CONG_PLAN.md` 5.2 里用 `mon_of G` 写的那个例子（那份文件里没有截断与 `C_scheme`；由 extended cong 重写那一节时换掉）。
  - 节点的等式（5.17）带来的：E 区计划 5.3（`P = t` 的规矩用到有节点的等式的 header 整节点 `where`，只在那个节点上，导入于实例、经视图递归时同样）；
    `CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.3（闸原先的第二个条件与它的理由，2026-12-05 起由预测取代，B 区新计划第 7 节；代价所取的读法，写成视图时的数，复合结构、指数形状与 hom 塔的数，两处 264，"今天没有"一句）；
    类型层计划（节点的等式由 selector simproc 合成；整个带 qualifier 的视图由一个项给出的实例上，节点的等式化到的每一层节点的来源）；A 区计划 3.5 第 1 条（整节点的映射另给节点的等式）；
    `CONCEPT_TAT_NOTES.md` 新添一条（hom 的块里 simp、intro、elim、dest 规则要写在下层的写法上；按名字用的上层 lemma 在 simp 之后对不上，2.9）。
  - 补全：声明 `rewrites` 等式时的补全已实现（作者 2026-12-01 14:40:02 UTC 定要做，设计在 `CONCEPT_FACT_ENTRY_PLAN.md` 2.5，代码归 concept B1）；
    其余补不补的问题都以补全方案 `CONCEPT_COMPLETION_PLAN.md` 为准（1.23），它的实施先后在它第 4 节（concept B1、A1、E、C 分做），各步测过、过了门槛才默认打开。
- extraction rule 与 `[concept_extraction]` 这套机制照留【作者 2026-11-30 14:29:24 UTC「确认 extraction rule 机制照留，只换掉用 sub C G G' 举的例子」，1.16】：
  B 区计划与测试里拿 `sub C G G'` 作例子的地方要换例子（`bspec`、`mp`、库或用户自己声明的结构之间的关系，如只管域的 `subfield K L`）。
  "规则结论的头可以是规则自己的变量"（当初为 `sub C G G' ⟹ C G` 里的 `C` 设的）照留不删。
- 代码的次序：concept A1 的那批（消条件在搜索的层里做、生效的假设、代码评审的修改、一次调用的工作量上限）已提交（`contrib/concept` `c82988f`）；
  concept B1 的那批也已提交（`40f3dd0`，2026-12-01）；assumption destruction 的停机也已提交并推送（`96e1a22`，2026-12-02：上限、新文件 `forward_loop_detection.ML` 里的循环探测、选项 `concept_extraction_limit_in_nested`）。
  类型层由 concept A1 写（作者 2026-12-02 07:02:36 UTC 指定，见文件头）；它与 reasoner、搜索、tactic、`concept_instance` 命令一起 2026-12-04 合入（`c4596d2`）。
- concept 的 base 已从 generic_mksimps 换成 extended_cong【作者 2026-12-02 08:08:23 UTC 在会话 relation entailment 里：「concept 会 rebase 到 extended_cong 上面」；
  2026-12-04 13:19:12 UTC 在 concept B2 的会话里先说「现在还不能换到 extended cong，那边还有严重的性能问题」；
  2026-12-11 11:04:48 UTC 在会话 extended cong 里：「现在换 base，让 concept 那边做」。三句 concept 0 都在转录里核过】。
  concept A1 做的：分支 `Isabelle2026/concept` 合入 extended_cong 的 `26e52a6`（`64ba2a0`），`contrib/concept` `7dce9df` 记下新 base，都已推送；它报九个测试 session 的输出与换之前相同。
  simp 的前提的缓存仍是那张至多 16 项的同步表（`concept_reasoner.ML` 的注释写着它顶替 `Generation_Cache`，B 区新计划里标明的偏离）；换成 `Generation_Cache` 归 B 区。
- 次序（第五轮评审给的）：先计划，再一次协同的改动（类型层、`concept_reasoner.ML`、搜索、测试 theory），再之后是 C 区、E 区、D 区。
  到 2026-12-09：计划都已改写、评审；协同的改动连同 C 区的 `concept_instance` 已合入（上一条），之后的提交见第 6 节第 1 条，E 区的导入第一版与 item rule（`CONCEPT_ITEM_RULES_PLAN.md`）在内；
  D 区读取的那一步在原型文件 `concept_notation.ML` 里提交了（`e73dc90`），还没有被 session `Concept` 加载。
  major parent 的视图在第一版就登记成 Isabelle 的 coercion，不等会话 coercion 的新引擎【作者 2026-12-02 12:31:46 UTC 在 concept D 的会话里「第一版就登记」，concept 0 在它的转录里核过】。
- 1.22 的专题计划 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md`（concept E 维护，2026-12-09 经方案评审）：各区的计划照它第 8 节改；
  代码照它第 9 节改【作者 2026-12-09 15:53:29 UTC 在会话 concept E 里「下令 where 左边的名字和命名规则由 A1 和 C 做，(no_type_reuse) 由 A1 做」，concept 0 在它的转录里核过】，
  已合入（`contrib/concept` `7c30518`，2026-12-10：`resolve` 认 major 链上的名字、`walk_path`、R1 至 R5、`(no_type_reuse)`）。
