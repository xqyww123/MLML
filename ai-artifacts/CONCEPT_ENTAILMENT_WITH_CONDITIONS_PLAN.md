# concept：`C ?S ⟹ P ?S ⟹ D ?S` 这样的引理倒着用（单独的计划，草稿）

由会话 concept B2 写、维护；代码归 concept B1（`concept_reasoner.ML`），搜索一侧归 concept A1（`concept_search.ML`）。
本文件只写现行的设计、没有定的、作者的决定；经过与讨论在下面列的目录里，不在这里。

**状态**：草稿，没有一处实现，没有为它跑过构建。方案评审过了（"照列出的改动改过之后成立"，没有一条意见推翻设计），列给本文件作者的改动都已照改
【作者 2026-12-06 08:00:02 UTC 在会话 concept B2 里：「如果需要跟我讨论的话请讲。如果不需要的话，请你自决」，说的是这些改动】。第 7 节各项作者都还没有定。

**来历与材料**（都不提交）：
- 作者 2026-12-05 06:09:01 UTC 在会话 concept B2 里：「对于你刚刚的那个场景，我可以决定：走后向作用的方式」。
  "那个场景"是 `fdc: domain ?R ⟹ finite (carrier ?R) ⟹ field ?R` 这样的引理向前用还是由搜索在目标处用。
- 头脑风暴小组：`ai-artifacts/concept_conditional_lemma_brainstorm_2026-12-05/`（五份各自的想法、比较、两份攻击、攻击之后的结论 `verdict.md`）。
- 方案评审：`ai-artifacts/concept_entailment_with_conditions_plan_review_2026-12-06/`（`brief.md`，两个评审与各自的辩护，裁判的 `ruling.md`）。
- 量过的只有不取的两种做法：`ai-artifacts/concept_B_prototype/port/forward2/REPORT.md`。
- 代码的行号指 `contrib/concept` 的 `a15ae59`（concept B2 2026-12-06 08:00 UTC 对着它核过下面引的函数的位置）。
  "search"是 `concept_search.ML`，不写文件名的是 `concept_reasoner.ML`。
- 每个说法标【读代码】、【量的】或【论证的】。

## 0. 用词

只用已有的词：术语表 `CONCEPT_PLAN_INDEX.md`；fact in hand、item rule、discharge at the match 的定义在 `CONCEPT_ITEM_RULES_PLAN.md` 第 0 节。这里要用的几个写法：
- **这类引理**：第一个前提是 concept fact `C ?S`，结论是 concept fact `D ?S`，说的就是同一个结构变量 `?S`，中间还带别的前提 `P ?S`。
  例 `fdc: domain ?R ⟹ finite (carrier ?R) ⟹ field ?R`；HOL-Algebra 的 `group_comm_groupI`、`cring_fieldI` 也是。范围是否放宽由作者定（第 7 节）。
- **两种 entailment**，照入口计划 3.5 的分法：定义给出的 entailment（concept 的声明写进 `concept_entailment` 的，如 `field` 到 `domain`），
  与用户登记的 entailment（恰好是 `C ?S ⟹ D ?S` 的引理登记成的；设计批了，没有实现）。
- **带条件的 entailment**：本文件对这类引理的一个描述的写法，不是术语表里的词；要不要收进术语表、用什么名字，由作者定（第 7 节）。
- **`X` 给出 `Y`**：`match_rule` 用的那个判断：`X` 就是 `Y`，或沿 entailment 从 `X` 到得了 `Y`（如 `field` 给出 `domain`、`ring`）。
  今天的代码只读定义给出的 entailment（`match_rule` 里的 1005 行）【读代码】；用户登记的 entailment 做出来之后两种都读（入口计划 3.5）。
- **`t` 上到得了的 concept**：在目标的结构项 `t` 上，下面两样给得出的 concept 的集合，一直加到不再增加为止：
  这个目标已经取到的条目里，对 `X t` 用 `match_rule` 对得上的 `X`；以及一条这类引理，它的前提的 concept 已在集合里、它的结论给出 `X` 时的 `X`。
- **条件**：一步的前提里不是 concept fact 的那些，由这次调用的 solver 关掉或留给用户；simp 里面 solver 就是整个 simplifier。
  一步的前提里是 concept fact 的，作为目标提出（"提出目标"），手上有 fact 给出时在匹配时当场闭合（discharge at the match）。
- **当场证完目标的一步**：不留目标、条件都关上的一步（`closes_at_once`，search 1733）【读代码】。
- **不留条件的搜索**：simp 的 solver 跑的那种搜索；一步有条件关不掉，这一步就丢掉。

## 1. 本质与作者的决定

- **本质**：这类引理不在 fact 出现时向前用，也不存任何东西。搜索问到一个目标 `G t`、引理的结论给出 `G`、引理的前提给不出 `G`、
  而且引理的前提的 concept 在 `t` 上到得了时，把引理原样当作这个目标的又一条规则去试。
- **例**：手上有 fact `domain R`，目标是 `field R`。`fdc` 的结论给出 `field`；`domain` 给不出 `field`；`domain` 在 `R` 上到得了。
  所以 `fdc` 作为一条规则对上 `field R`：前提 `domain R` 在手上，匹配时当场闭合，不作为目标提出；剩下条件 `finite (carrier R)`。
  solver 关掉它时这一步当场证完目标，排在最前；关不掉时，`concept_fact` 把它留给用户，simp 里这一步丢掉。
  目标是 `ring R` 时不试 `fdc`：`domain` 自己就给出 `ring`，证得出 `domain R` 就已经证得出 `ring R`。
- **作者定了后向**（上面那句）。他的理由【同一个会话，2026-12-05 06:02:47 与 06:03:47 UTC】：
  「向前用的话不会导致之前我们发现的 concept extraction 的严重性能问题吗（对不需要展开的环境也前向展开了）？」
  「你忘记了我之前说要非常谨慎用 concept extraction/前向规则吗？」
- **测量说的是什么**【量的，`port/forward2/REPORT.md`】：
  - 有 `domain` 的 fact、问 `field` 目标的那段证明：向前用 85.5 毫秒，在结论给出的每个目标上都试 85.9 毫秒，一样（110 行）；没有这条引理时 35.4 毫秒。
  - 向前用在别的几段量不出代价（7 行）；在结论给出的每个目标上都试，六段合起来 1.17 至 1.21 倍（99-103 行）。
  - 所以这次测量没有显出向前用更差。它几乎没有覆盖"手上有这类 fact、却用不到这条引理"的证明，那正是作者担心的情形。
    后向的理由是他的原则（入口计划 3.5"一般情况下后向优先"）加上这一类上论证的、没有量过的代价。本文件的做法本身也没有量过。

## 2. 哪些引理

- 这类引理（第 0 节）：结论与第一个前提说的是同一个结构变量，别的前提至少一个。
- 别的前提里有 concept fact 的，那个前提作为目标提出，与每条规则一样；所有别的前提都是 concept fact 时，这条引理就是用户写的 construction rule（第 7 节第 1 项）。
- 第一个前提是谓词 `concept` 的，收不收由作者定（第 7 节第 2 项）。
- 不在内的，各照已定的：恰好是 `C ?S ⟹ D ?S` 的登记成用户登记的 entailment；结论的结构项以常量开头的（`center_comm`）是 introduction rule；
  把一个构造拆开的（`pg: group (prod ?G ?H) ⟹ group ?G`）照旧向前用；结论不是 concept fact 的照旧。
- 照已批的表仍向前用、本文件接不住的一种：concept 前提写在结论的变量的视图上的引理（如 `comm_group (ring.add ?R) ⟹ monoid (ring.monoid ?R) ⟹ … ⟹ ring ?R`）。
  视图的规则对每个结构都对得上，第 3.2 节的检查拦不住它【论证的】（第 9 节）。
- 只在某些类型上成立的引理：`match_rule` 连类型一起匹配，可以收【读代码】。范围要不要照"前提的位置、带不带别的前提都不论"放宽，由作者定（第 7 节第 4 项）。

## 3. 做法

### 3.1 登记

- 记录是一条条单独的引理，每条是一个 `Intro.entry`：concept 是 `D`，来源是用户，安全标记照 `[concept_intro]`（不安全；`[concept_intro!]` 是用户标安全），位置是声明处。
  它是 theory 的数据，合并时按命题取并；不存链，不存依赖 entailment 的索引。
- 不放进 intro table：表按结论的结构项的头取条目，这类引理的头是 schematic 变量，表在那样的键上什么都不存（`schematic_key`，332-338；`insert_by`，614-615）【读代码】。
- 它与 entailment 的数据分开存：`concept_distance`、`qualifiers`、祖先的计算、声明 concept 时的激活、导入，都不读它。
- 两个 attribute 怎样收它由作者定（第 7 节第 3 项）。这种登记今天的代码里没有：用户登记的 entailment 是批了而没有实现的设计（入口计划 3.5，"第一版可以不做"那一句）。
- 删除：`[concept_intro del]` 与 `[concept_extraction del]` 都删得掉它、都算找到了。
- 什么都不存、不向前做，所以声明得晚时没有要补全的。和每条规则一样，一次搜索证出什么取决于在它之前声明了哪些规则（例：声明实例时判断宿主前提要跑一次搜索）。
- 导入（E 区）：块里的这类引理是 `C` 的表里的一行（E 计划约 180 行）；导入按已批的判据不声明它的副本，因为每个副本的结论都是 `D ?S` 的实例（约 303-314、365 行）；
  只有 `[concept_export]` 把一个有名字的副本放进 intro table，无害；导入不读这份记录。concept E 不用改什么。

### 3.2 搜索里

在搜索为目标 `G t` 造各步的地方（`steps`，search 1767-1911）【读代码】：
1. 目标不是从别的搜索取来的、也不是只经它的 form 去试的，才看这类引理。照今天造出取到的条目的各步。
2. 只在这些步里没有一步当场证完目标时（`at_once` 是空的，search 1908-1910），往下做。
   这不丢东西：搜索找到一个不留条件的解就停，其余的解都包含它（search 9-18）【读代码】。
3. 找出结论给出 `G`、前提给不出 `G` 的这类引理。前提给出 `G` 时，证得出前提就已经证得出 `G`，用不着条件。
   这一条在一种形状上会改生效距离（第 9 节），引理里都没有这种形状。
4. 算 `t` 上到得了的 concept（第 0 节）。对条目的匹配在关掉 trace 的上下文里做，与 discharge at the match 一样（search 1700），不打出"用不上"的 trace 行。
5. 前提的 concept 到得了的引理，用 `match_rule` 对 `G t` 匹配（照常打 trace），经 `rule_steps`（search 1814 起）变成步：
   discharge at the match、给变量找值、条件照次序关、不留条件的搜索里关不掉就丢，全都照每条规则的走。
   它的步与条目的步一起分成当场证完目标的（在前）与其余的，排在经 form 的那一步之前。
6. 写出来的样子与 form 不同的目标，两处都试：只有写出来的那个键之下的条目可能到得了 `C t`，只试 form 那一处会丢【论证的】。条件因此各关一次。

不改的：`match_rule`、搜索的内核、leap 的算法。
要改的【读代码】：
- `steps`（search 1767 起）。
- `has_applicable_rule`（search 1588）：一个函数给出"搜索在这个目标上能用的规则"（取到的条目加上通过上面检查的引理），`steps` 与它都读。
  这是 C 区已批的规矩（`CONCEPT_C_INSTANCE_PLAN.md` 242 行"按搜索计划有可用的规则就留给阶段二"）推到这类引理上；用户看得到的变化在第 6 节。
- 记录与它的合并；`check_rule`（1676）与 `refuse_extraction`（1755）照第 7 节第 3 项改；`register_rule`（4088，连同证明里的那一支）；`delete_rule`（4118）；
  `register_extraction`（1973）、`delete_extraction`（2002）、`check_extraction`（1944，它对工具的答案会变）。
- trace 里一行。

## 4. 不取的做法

1. **向前用**：第 1 节。
2. **在结论给出的每个目标上都试**（量过的那种）：环的两段证明慢到 1.54 与 1.61 倍，六段合起来 1.17 至 1.21 倍【量的，`REPORT.md` 99、108-109 行】。
   原因是引理在 `ring`、`cring`、`domain` 的每个目标上都被试、条件各关一次，而它在那里帮不上【论证的；这部分占多少时间没有量】。
3. **只在结论给出目标、前提给不出目标的地方试**（不看前提的 concept 到不到得了）：没有东西到得了 `domain t` 的 `field t` 目标上也白关一次条件。
   第 8 节的测量把它与本文件的做法放在一起比：两者花得一样时，"到得了"这道检查不值得，可以去掉。
4. **只在手上有 fact 给出前提的地方试**：时间上最省，但前提要经规则才得到时证不出、也没有提示（`field (rquot R I)` 证不出，而 `domain (rquot R I)` 证得出）。
5. **把引理与目标自己的条目接成一条规则**：不提出前提、少一个目标。问题有三：
   - 一步只有一个 leap，接成的一步给不出作者定的生效距离：`concept_fact (distance: 1)` 之下会在原样的引理成功的地方失败【头脑风暴小组读代码、手推】。
     要同样的数得改搜索的内核，或请作者为接成的步接受另一种量法。
   - 照写的样子它先关条目自己的条件、后关 `P`。
   - 它要在 `match_rule` 的约定、`has_applicable_rule` 里开例外，还要一次类型检查。
6. **登记时把一串引理接好存起来**：要存链、删一条时重算、证明成环无害；在目标处算到得了的 concept 用不着这些。

## 5. 代价【都是论证的】

- 每交一条 fact：没有。
- 没有一条这类引理的结论给出 `G` 的目标：查一次。`concept t` 这种 selector Simpset 的 solver 常问的目标上，一条引理都不试，因为每个 concept 都给出 `concept`；这次查要做成常数时间。
- 有候选的目标、且没有一步当场证完它时：
  - 取到的条目在关掉 trace 的上下文里匹配；
  - 每条被试的引理，每次搜索关一次 `P`；
  - 前提只在没有 fact in hand 给出时作为目标提出。
- simp 里面：每次调 solver 都是一次新的最外层搜索，`P` 每次都重关（search 2593、2998-3004、3045-3048 是那时读的行，评审读的是 `e755358`）。
- 另一步只靠提出目标才证得完目标时，`P` 也照样关一次：搜索进入一个目标时就造好它所有的步（search 37-41）。
- 写出来的样子与 form 不同的目标上，`P` 关两次（3.2 第 6 步）。
- 第 7 节第 1、第 2 项的那两种形状各有自己的代价，在那里写。
- 提出一个目标约 31 至 60 微秒，是推出来的数，没有量。

## 6. 用户看得到的变化与功能上的代价

对着今天提交了的代码（这类引理两个 attribute 都不收，用户自己 `rule fdc`）：
1. 这类引理可以登记了；`simp`、`auto`、`concept_fact` 在问到 `field R` 时用得上它。今天证得出的仍证得出，只有一种例外：
   多出来的工作让一次调用撞上它的上限（`concept_fact_goal_limit` 等；最外层的搜索在自己的计数上数，search 2994-3004 的 `run`）。
2. trace 与推导里出现这条引理；前提只在没有 fact in hand 给出时作为目标出现。
3. 给出的解会变，凡是多一条规则都会这样：
   - 距离相同的几个解并成"或"。例：`maximal_field` 与 `fdc` 都是规则时，`field (rquot R I)` 留下的条件可能从"`maximal I R`"变成"`maximal I R` 或 `finite (carrier (rquot R I))`"【论证的】。
   - 更近的解取代今天的；第一个解可以换。
4. `concept_instance`：`field u` 这样的义务，今天在第一阶段拆成公理，之后有这条引理可用就原样留给第二阶段，由搜索经引理去证；
   第二阶段证不出时，用户拿到的是原样的目标（3.2"要改的"，C 区已批的规矩）。
5. 实例声明时判断宿主前提要跑一次搜索，它的结果取决于这条引理是不是在实例之前声明的（与每条规则一样）。
6. 结构项是 schematic 的目标（`field ?X`）：这类引理不让搜索证出它，与在结论给出的每个目标上都试时一样；先 `rule fdc` 再 `concept_fact` 照今天。

对着向前用（没有提交的那种做法）的差别，要作者签收（第 7 节第 6 项）：
7. 两种做法里 `field R` 都不在手上：向前用时存下的是带条件的 `finite (carrier R) ⟹ field R`，在那个条件之下激活（入口计划 3.5 走一遍的例子）。
   差别很窄：`field` 的激活列表里没有一条已声明的规则够得着的那些条，向前用时带着条件存下了，倒着用时没有。

## 7. 要作者定的，与给作者看的

**要作者定的**：
1. **别的前提是 concept fact 的引理**。所有别的前提都是 concept fact 时，它就是用户写的 construction rule。
   - 例：bench 的 `comm_group` 是 `group` 加 `comm_monoid (group.monoid S)`（`Lib_Base.thy` 18 行）；
     用户的 `group ?G ⟹ comm_monoid (group.monoid ?G) ⟹ comm_group ?G` 正是它的 construction rule。
     它不留条件；凡是有东西给出 `group t`、又没有一步当场证完的 `comm_group t` 目标上，搜索都构造 `comm_group t`。
   - 这与已批的"`concept_fact` 从不构造"相反（搜索计划，见下面第 5 项列的各处）。
   - 两种做法：照每条规则一样把这些前提作为目标提出，代价量出来报他（方案评审的裁判建议取它：拒绝的话，移植来的 `cringI` 之类只能手用）；
     或者别的前提都是 concept fact 的引理拒绝，配一句新文案。
2. **第一个前提是谓词 `concept` 的引理**（如 `concept ?G ⟹ (结合律…) ⟹ … ⟹ monoid ?G`）。每个 concept 都给出 `concept`，所以 3.2 的检查对它不起作用，
   几乎每个 `monoid t` 目标上都要关一次那几条公理，就是量过的 1.5 倍的样子。裁判建议拒绝、配一句新文案，与 item rule 不收 `concept` 同理。
3. **两个 attribute 怎样收它**，连同改掉入口计划里与此相连的已批文字：
   - 照 3.1 两个 attribute 都把它登记成同一样东西；或者只有 `[concept_intro]` 收，`[concept_extraction]` 拒绝并指向它。
   - 两种都要改 `check_rule`。不同时改入口计划 3.6 的话，flex mode 下 `fdc [concept_extraction]` 会被向前用并报警（3.6 约 1368 行），与 2026-12-05 06:09 的决定相反。
   - 要一并改的入口计划文字：908 行"第一个前提是 concept fact 的引理……没有一条两个 attribute 都收"、972-973 行、999-1002 行的表、839 行给它的文案草稿、1403 行把 `fdc` 列为向前用的那句。
4. **范围**。裁判建议放宽成：结论是裸结构变量上的 concept fact、某个前提是同一变量上的 concept fact，不论那个前提排第几、带不带别的前提；登记成 entailment 的除外。
   例：只在 `int ring` 上成立的 `fin_domain ?S ⟹ field ?S`（它不是 entailment，照已批的表会成为向前用的规则）；
   前提换了位置的 `finite (carrier ?R) ⟹ domain ?R ⟹ field ?R`（今天是普通的 extraction rule，`[concept_intro]` 拒绝它）。
5. **改掉拦着这类引理的已批规矩**。他定后向时这些没有摆在他面前：
   - 2026-11-17 批的"结论的结构项不得是变量"，例子正是 `group ?G ⟹ (⋀x y. …) ⟹ comm_group ?G`（`CONCEPT_B_FACT_PLAN.md` 1227 行）；
     术语表"用户规则结论的形状"一行（`CONCEPT_PLAN_INDEX.md` 187 行）；`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 77 行。
   - "`concept_fact` 从不构造"（`CONCEPT_FACT_SEARCH_PLAN.md` 86、722 行；术语表 construction rule 一行，215 行）：只在第 1 项取"作为目标提出"时要改。
   - 入口计划的几处见第 3 项。
6. **第 6 节的功能上的变化**，签收不签收；第 7 项是对着向前用的那一条。
7. **文案**：trace 里的一行；第 1、第 2 项取拒绝时的文案；第 3 项改掉的那句草稿换成什么；证明里的声明不收时的文案（第 8 项）。照公共文件第 10 节拟，拟好单独报他。
8. **证明里面的声明**（`note … [concept_intro]`）收不收：用户登记的 entailment 也只在 theory 里登记；concept B2 的建议是这类引理也先只在 theory 里收。
9. **用词**：这类引理叫什么（第 0 节）。
10. **构建**：第 8 节的每一次测量都要他下令。

**给作者看的**（不用他定）：
11. 唯一的那次测量没有显出向前用更差（第 1 节"测量说的是什么"）；本文件的做法没有量过。
12. concept 前提写在视图上的引理照已批的表仍向前用，与"后向优先"不一致，没有写理由；本文件接不住它（第 2 节、第 9 节）。
13. 不用他定、照已批的规矩办的：`[concept_intro!]` 照登记的算安全；`has_applicable_rule` 看得见这类引理（第 3.2 节）。

## 8. 测量、测试与施工的次序

没有死门槛：量到的每个数都报作者【2026-12-05 11:12:05 UTC「无论如何最后都是要报告我让我决策的」】。
1. 在当时的 HEAD 上做一份测量用的拷贝，带一个开关，三种"在哪里试"：结论给出目标的每个目标；只在结论给出目标、前提给不出目标的地方；本文件的做法。
   在旧的拷贝（`port/concept.forward2`，早于 discharge at the match）上先跑一次确认原因可以省掉；要跑的话也只回答原因，并且数关条件的次数。
2. 库：`fdc`；照移植的写法写的 `group_comm_groupI`、`monoid_comm_monoidI`、`cring_fieldI`；`maximal_field` 登记成规则；每个目标的 concept 上几条这类引理。
3. 证明：
   - 已有的六段；已有的几段 item 的证明（`Bench_Steps.ML` 85-107 行，问 `field (dec.d9 D)`、`comm_group (twin.a T2)`、`field (rgraded.rcomp Rg 1)`）。
   - 新的：`comm_group G` 在手上、问 `comm_monoid (group.monoid G)`；只有 `group G` 时同样的目标。
   - 新的：经 `maximal_field` 的 `field (rquot R I)`。
   - 新的：手上有 `domain` 的 fact、问 `field` 目标、条件证不出（最坏的情形）。
4. 数：每条引理关条件的次数，分开数"引到一个证明的"与"没有引到的"；提出的目标；撞上限的调用。时间与目标数都报。
   基准是同一份拷贝、不登记这些引理。分类不用"用不到的证明"（照这个做法它按构造不花钱），用"试了而不需要的"。
5. 测试（每条写明它要抓到的变异），方案评审定的至少这些：
   - `fdc` 在 `field R` 上用上，在 `ring R` 上不试，有一步当场证完 `field R` 时不试；
   - 前提 `C t` 只经 item rule 才得到（这时前提作为目标提出，才抓得到"条件关不掉时不提出前提"的变异）；
   - 两条引理接成的链跨两个 theory（`ring R` 在手上，经 `L1: ring ?R ⟹ (乘法交换) ⟹ cring ?R` 与 `cring_fieldI` 证 `field R`）；
   - 写出来的样子与 form 不同的目标；
   - flex mode 下的 `[concept_extraction] fdc`；`[concept_extraction del]`；
   - 不打出"用不上"的 trace 行。
6. 次序：用户登记的 entailment 在本文件之前或一起做；否则会有一段时间 `fd` 被拒绝而 `fdc` 被收下。

## 9. 没有定的

- 关条件占那 1.5 倍里的多少，没有量；第 5 节的预计都没有跑。
- "前提给不出 `G`"那道检查在一种形状上会改生效距离【方案评审裁判第 6 节第 5 项，论证的】：一个 concept 经两条长短不同的 parent 路到 `G`
  （header 里 `assumes "D \<S>"` 的 refinement parent，搜索计划约 70-75 行），`D` 经短路、`C` 经长路时，`P` 关上、`C t` 之下的条目又留条件，
  经引理的路生效距离更小；跳过引理时，很紧的 `distance: n` 下可能失败。点名的引理里没有这种形状。
- concept 前提写在视图上的引理（第 2 节）怎样也倒着用。
- item rule 做进去之后，"这个目标已经取到的条目"里有 item rule；前提只经 item rule 才到得了的目标上这一步照样起作用【论证的】，测试要有这一例（第 8 节）。
