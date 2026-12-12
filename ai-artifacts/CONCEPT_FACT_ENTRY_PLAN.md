# fact 怎样进 intro table（B 区）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_B_REASONING.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

**本文件的地位**：会话 concept B2 维护；代码归 concept B1。
本文件只写现行的设计、没有定的问题与作者的决定；一个决定改了，就改这里的那一句。
- 标着【作者 时刻】并带原话的是他定的；标着【concept A1】【concept B1】的是那两个会话在他交给它们的范围里定的，或它们给的事实；
  标着【concept B】的是 2026-11-27 分开之前那个会话定的；标着【讨论小组的结论】的出自读代码的 Opus 小组；其余是本会话的设计。
- 会话定了、而他没有明说同意的，列在 3.3"没有定的"里标着"要作者确认"的各项。
- 标着"实测"的是跑出来的；讨论报告里的结论都是读代码推的。
- 提交过的代码与现行设计的差别只写在第 5 节。
- 2026-11-29 的方案评审（报告 `ai-artifacts/concept_entry_plan_review_2026-11-29.md`，不提交）找到的问题记在 3.3 第 4 项。
  它指出的文字修正里，concept B2 2026-11-30 15:59:34 UTC 列给作者的十处，他交给了本会话【15:59:49 UTC：「如果不需要跟我讨论的话我交给你了」】；
  这十处与其余不改设计的几处（计划的维护）2026-11-30 与 2026-12-01 做了。
  没有做的：校对清单里标着 low 的几处小项，与评审说的一处"指错文件的指针"（没有认出是哪一处）；
  列在 `ai-artifacts/concept_plans_proofread_2026-11-30/` 的 `final_batch_check.md` 与 `dec01_batch_check.md`（不提交）。
- 激活列表里带标记的条（视图的 fact；作者 2026-11-30 13:35:23 UTC 批的设计）在 defining-context 计划第 2.3 节
  "视图的 fact 留在激活列表里，带标记"一条；它落在本文件的三处是 2.2、2.3、3.5。

经过不在本文件里。作者的原话按题目的记录、各轮讨论与评审的往来、批文案的经过、施工的日志，
都在记录文件 `ai-artifacts/CONCEPT_FACT_ENTRY_LOG.md`（本文件 2026-11-29 改写之前的全文，节号是它自己的；
记录文件不提交，同样的全文是 MLML 提交 `af3b9eaf` 里的本文件）。

与别的文件的关系：
- 本文件取代 `CONCEPT_DEFINING_CONTEXT_PLAN.md`（下称 defining-context 计划）第 2.1 节讲钩子与 mask 细则的各条、第 8 节第 3、5、19 项，
  分册 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 2 节的"机制""对象"，
  和 `CONCEPT_B_FACT_PLAN.md` 7.1 里 `instance_entries`、`system_entry`、旧的 `add_system_entries`。
- 那几份文件里还有几处被本文件取代、而原处没有加注：defining-context 计划第 2.2 节"用户登记的、导入进来的带前提的规则……有 concept 条件的不激活"一条
  与"用 `Assumption.add_assumes` 假设它的各条前提"一句，第 4 节"代成别的，结果丢掉"一句，第 8 节第 17 项的后一半与第 18 项；
  `CONCEPT_B_FACT_PLAN.md` 10.1 里 `[concept_extraction]` 的各组拒绝文案（3.4 的九句取代它们）。
- assumption destruction 本身不在这里：拆与激活在 defining-context 计划第 2、4 节；怎样结束（上限与循环探测）在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md`。
- 那几份文件里说的"`note_thmss` 的钩子"一律读作 1.2 的钩子；"经过 `note_thmss`"读作"建了索引"。
- 走一步时消掉规则的条件：`CONCEPT_FACT_CONDITION_PLAN.md`（下称条件计划）。搜索的算法：`CONCEPT_FACT_SEARCH_PLAN.md`（下称搜索计划，归 concept A1）。
- **record extension 要取消**【作者 2026-11-29 在会话 concept 0 里，16:59:53 UTC：「我现在倾向于除了 concept 全部取消 extension」；
  17:06:18 UTC：「确认方向与第三节。我先睡了，请你继续，细节我明天敲定」】：除基础的 `concept` 之外，截断、more、`_scheme` 类型都去掉，major parent 变成一个视图。
  设计在 `ai-artifacts/CONCEPT_NO_EXTENSION_PLAN.md`（concept 0 维护；它的开头写着 2026-12-02 经方案评审通过），细节他 2026-11-30 定。
  本文件靠截断的地方：2.2 的第一处收窄（"结构项剥掉截断之后"）、3.1 的"头是 schematic 变量的不进表"、3.2 起因的例子。
  这几处不照本文件施工：B 区照那份设计的改写是 `ai-artifacts/CONCEPT_REASONER_NO_EXTENSION_PLAN.md`，这几处的去向列在它的第 14 节。
  `concept_condition` 本身留着：实例的 `rewrites` 等式也进 selector Simpset，可以带条件（C 区，还没有实现）【concept 0 2026-11-29 的更正】。
  所以 3.2 讲的那个过程仍有对象。他 2026-11-30 02:17:52 UTC 在会话 concept 0 里定了沿用整个结构的隐藏字段
  （「赞同沿用整个结构的隐藏字段」；那份设计原先的 5.3"每个 parent 节点存自己的隐藏字段"不做），selector Simpset 里带条件的等式还是今天的那些。
  这个过程不做带条件的改写，他 2026-12-03 确认了（3.2）。

术语只用已有的：concept fact、intro table（它的 theory 部分与上下文部分）、条目（intro table 的一项）、assumption destruction、
激活、激活列表、selector Simpset、simp 的本地假设、concept 前提。
- 不在这里重新定义的术语：结构项、截断、宿主、视图、family 成员、header 假设、子句、补强、节点、根、mask、tag，
  见 defining-context 计划第 0 节与 `CONCEPT_B_FACT_PLAN.md` 第 7 节；
  查找表、消条件、起作用的假设、condition solver、手上的 fact、"把一条前提告诉搜索"，见条件计划开头的术语；
  生效距离、方案、打平的解法、留条件，见搜索计划第 0 节。
- 一条 fact "有活"：assumption destruction 从它拿得出东西。
- "副本"只指导入做出的副本。一个会话还没有提交的那份代码叫工作副本。
- 会话的名字：concept B 是 2026-11-27 05:22 UTC 分成两个之前的那个会话；之后写代码的仍是它，现在叫 concept B1；
  它的一个 fork 写本文件，先叫 concept B discussion，现在叫 concept B2。
  别的会话：concept A1 管搜索与类型层，concept C 管 `concept_instance`，concept D 管 notation，concept E 管导入。

---

## 1. 证明里的 fact 怎样交给 assumption destruction

**本质**：Isabelle 给哪些 fact 按命题建了索引，我们就收哪些。这是选项 `auto_concept_extraction` 开着时的行为；2026-11-30 起它默认关（1.3）。

### 1.1 判据

- 交给 assumption destruction 的，是上下文按命题建了索引的 fact
  【作者 2026-11-27 01:54 UTC：「赞同判据从"带假设的定理"改成"建了索引的 fact"」】。
- Isabelle 只在陈述或证明里给记下的 fact 建索引；`by fact`、`‹…›` 就是靠这个索引找 fact 的。
  管这件事的是 Isabelle 自带的配置项 `inner_stmt`（`Proof_Context.is_stmt`）。
- theory 层与 local theory 的各个 level 上证的、记下的定理（`lemma`、`lemmas`、`declare` 等）不建索引，所以不收；它们只有写了 `[concept_intro]` 或 `[extract_concepts]`（1.3）才进表。
  `context … begin` 的 `assumes`、`notes` 除外（见下面"收的"）。

收的（实测，探针见第 5 节）：
- `assume`；`have`、`show` 的结果；`have … if` 的前提；`obtain`；`note`；`{ … }` 的结果；
- 陈述的 `assumes`、`if`、`notes`，`obtains` 的 `that`；`subgoal premises`；`case`；
- 带 attribute 的假设：收的是 attribute 作用之后的形式；
- 无名 `context assumes … begin` 的假设与它的 `notes`；声明 locale 时它的假设；
- 证明里 `interpret` 证出的 locale 谓词（如 `PL 12`）；
- 证明或陈述里点名的全局定理（`using`、`from`、`with`、`note`、`notes`）：只进这个上下文，不进 intro table 的 theory 部分
  【作者 2026-11-27 05:13 UTC：「好的，赞同照收」
  「接受每次 using、from、with 多一次便宜的判断（只看命题里有没有 concept fact）；真是 concept fact 的才拆」】。
  `using`、`from`、`with` 在 Isabelle 里本身各是一次名字为空的 `note_thmss`。便宜的判断里对得上 extraction rule 的命题也算有活。
  留多久（实测）：`using r` 把 `r` 记在目标的上下文里，只管这一步；`from r`、`with r` 与 `note r` 一样记在外面的上下文里，到这个证明块结束。
- concept 的块的 `C_axiom`（1.2）：它建了索引（concept A1 的测试量过 `by fact` 找得到它）；到钩子是由此推出的，没有单独测。

不收的（实测）：
- theory 层的 `lemma`、`lemmas`、`declare`、`definition`；`context … begin` 里证的 lemma；
- `interpretation`；证明里 `interpret` 带来的 locale fact；
- 普通 Isabelle locale 的假设（`context L begin` 里）：用户要用，就在证明里写 `note s` 或 `using s`；
- `also` 之后的 `calculation`；它被 `note`、`finally have` 记下时才收（这半句由 `note`、`have` 推出，没有单独测）；
- `include`、`includes` 的 bundle 带来的 fact。

### 1.2 机制

- Pure 里一个钩子 `Proof_Context.Indexed_Facts`（`Hooks` 的实例），在 `add_facts` 里建索引时调用
  【钩子的位置作者 2026-11-27 01:54 UTC 交给 concept B：「实现相关的你可以自决」】。
  交给它的是这条 fact 的各条定理（attribute 作用之后的），与已经记下它的上下文。它盖住 `note_thms`、`add_thms_lazy` 与 `{ … }` 出口的 `put_thms`。
- 同一条 fact 可以到钩子不止一次（实测）。
  - `have … if` 的前提在同一个上下文里到两次；第二次碰到表里一模一样的条目，什么都不做。
  - `{ … }` 的结果在块里到一次，`}` 之后在外层的上下文里再到一次。
    块里放进表的条目随块的上下文丢掉，外层的表里没有它，所以这一次照常拆、照常激活。
    块里有 `assume` 时，出口到钩子的是另一条带前提的命题（实测 `R 66 ⟹ R 67`）。
- Pure 另改一行【作者 2026-11-27 02:00 UTC：「在 Pure 里加一行」】：`Proof.global_goal` 的 after_qed 除了恢复命名方式，也恢复 `inner_stmt`。
  原版在证明开始时打开 `inner_stmt`，after_qed 只恢复了命名方式；原版里那一刻读 `inner_stmt` 的只有建索引那一处，所以看不出毛病。
  我们的 attribute 与钩子都读它：不补的话 `interpretation` 时 `[concept_extraction]` 误报"在证明里"（实测），
  钩子也会把 `interpretation` 在最内层记下的 locale fact 当作证明里的 fact 收进来
  （后一半是推的：2026-11-24 的探针量到那些 fact 建了索引；探针只在加了这一行之后跑过）。
- concept 的块的 `C_axiom` 在 `inner_stmt` 打开的状态下加，与 Isabelle 加无名 context 假设的做法相同。
- concept 一侧挂在钩子上的函数对交来的每一批定理做两件事：
  - assumption destruction：带 tag `concept_handled` 的放过；从命题上看得出拿不出东西的放过（便宜的判断，3.4）；其余交 `destruct_assms … In_Context`。
  - 进查找表：把每条 fact 连同从它拆出的结果的各种样子记下，给消条件用；concept fact 与带元层前提的不进（条件计划 4.3）。
  出错的那一条跳过，不让错误传进用户的证明。
- 证明里的 fact 或陈述的假设上写了 `[concept_intro]` 时，声明与钩子共用一个"收进一条 fact"的函数（`take_in`），
  所以这条 fact 与从它拆出的不带前提的 concept fact 成为这个上下文的 safe introduction rule。
  这样一条不带前提的 fact 的条目在证明里读成"系统安全、用户的"，不是用户写的"不安全"（实测：钩子按上下文的 fact 放，条目留较强的标记）；
  这类条目不带前提，搜索对它们怎样都不计距离。

### 1.3 默认不自动拆：选项 `auto_concept_extraction`、attribute `[extract_concepts]`、函数 `extract_concepts`

**本质**：一条 fact 进上下文时，包默认什么都不做。要它被拆、进表，得有人把它交给包：打开选项，在这条 fact 上写 attribute，或由代码调一个函数。
1.1、1.2 说的"收"是选项开着时的行为。
【作者 2026-11-30 直接对 concept B1，15:11:51 UTC：「或者我们默认把 auto_concept_extraction 关闭也行？我总觉得我们在本来标准行为可用的时候改变了 Isar 默认行为，不是很好？」；
15:16:15 UTC：「我最后一条的建议是 钩子留着，auto_concept_extraction 默认关，在 TAT 上不启用，Minilang 在 auto_concept_extraction 被关闭的时候，
通过自己的钩子，自己手动调用 contract extraction 你觉得如何？／我建议 [extract_concepts] 要加／Minilang 那里我会 fork 你去做，不用你去做」。
他这里的 contract extraction 就是 concept extraction：15:08:47 UTC 他写的是「contract extraction (aka. assumtion destruction)」。】

- 钩子（1.2）留着。
- **`auto_concept_extraction`**：配置项，**默认关**。
  名字与"做成配置项"是他早先定的，仍有效【2026-11-27 02:41 UTC：「建议名为 `auto_concept_extraction`」；02:58 UTC 对"做成配置项"：「可以」】。
  它是普通的配置项，theory 层的 `declare` 照惯例允许，不特别拦
  【2026-11-28 10:54:59 UTC 直接对 concept B1：「同意 theory 层 declare [[auto_concept_extraction = false]] 允许」】。
  实测：写在 `context begin … end`（不带 `fixes`、`assumes`）里面的 `declare` 是 theory 的声明，`end` 之后仍然有效。
  - 开着：与 1.1、1.2 写的一样，每条建了索引的 fact 进来时拆一次、进查找表。
  - 关着：钩子对一条 fact 什么都不做，证明体里 `have`、`obtain` 的结果也一样
    【他 15:16:15 UTC 的设计的直接后果；concept B1 15:18:10 UTC 与 18:02 UTC 对他说了】。
    例外有三处【concept B1 定（第三处是与 concept C 商定的），都对他说了，他没有反对，可以推翻】：
    - fact 上写了 `[concept_intro]` 或 `[extract_concepts]` 时，attribute 把它拆了；
      钩子在这条 fact 的各条定理都处理完之后，把这些定理与从中拆出的东西放进查找表【15:41 UTC、18:02 UTC 对他说】。
    - concept 的块里包自己放的那条假设 `C_axiom`（1.2）总是拆，不看选项：它是包自己的东西，不属于"改变 Isar 的默认行为"
      【16:22:19 UTC 对他说，带实测：在 `grp` 的块里，选项关着而不这样做时 `mon \<S>` 不为已知】。
      用户在块里自己写的 `assume`、`have` 与别处一样照选项。
    - 实例上下文（`context x`）里包自己绑的那条 `D t`（名字是 `<最后一节>_axiom`，如 `sub_axiom`）同样总是拆：照块的做法，只在这一次 note 前后把选项置开再复原
      【concept C 2026-11-30 16:25:06 UTC 提，concept B1 16:30:43 UTC 同意；写在 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节；
      concept B1 16:24:12、16:31:11 UTC 对他说了："负责实例的 concept C 也确认了，它的实例上下文照同样的写法做"】。
      假设下来的 `concept t` 不经钩子（`Assumption.add_assumes`），与选项无关。
      包里自己往上下文放 fact 的地方，已知的是这两处；没有人逐处查过还有没有别的。
    这三处之外的 fact，钩子什么都不拆，哪张表都不动。simp 的前提的缓存做出来之后，它在这里给 fact 留一个"还没拆"的登记，头一回有 simp 用到才拆
    【作者 2026-12-03 05:42:59 UTC 同意了这一处与"什么都不做"的差别；设计在 `CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 15 节第 4 项】。
  - 例【concept B1 改过的草稿上的测试 `Extract_Test.thy`】：选项关着，`have "grp H"` 之后表里没有 `mon H`；`have k [extract_concepts]: "grp K"` 之后有。
  - 手写 Isar 的用户要自动的行为，写一句 `declare [[auto_concept_extraction]]`。
- **attribute `[extract_concepts]`**：把所标的 fact 交给包，不看选项开没开；没有可拆的就什么都不做；选项开着时同一条 fact 不会被处理两遍。
  - 它的说明【作者 15:32:05 UTC 逐字定：「4. extracting the concept facts that follow from a theorem or lemma／就这么定」；
    它取代他 15:26:28 UTC 批的带 "of a proof" 的那一句】：`extracting the concept facts that follow from a theorem or lemma`
  - 用在证明里的 fact 与陈述的假设上：做钩子在选项开着时做的事（assumption destruction，与进查找表）。
  - 用在 theory 层的定理上【作者 15:26:28 UTC：「为什么不能支持 theory 上的 lemmas？例如 globally defined concept instances' lemmas？」；
    15:32:05 UTC 对"theory 层照这样支持"：「3. 好」】：定理在 theory 层被拆，拆出的 concept fact 的条目存进 theory，
    像 `[concept_intro]` 对它的规则拆出的东西已经做的那样（第 2 节）。
    例：声明了全局实例 `int_add` 之后写 `lemma evens_sub [extract_concepts]: "subgroup evens int_add"`，
    拆出的 `group (int_add⦇carrier := evens⦈)` 之类的 concept fact 存进 theory，之后每个证明里都可用。
    这个例子拆得出那一条，靠的是"子群自己是群"这种造了东西的引理被向前用；3.6 的 strict mode 下那种引理不是 extraction rule，这个例子就拆不出它，
    那时在目标处倒着证，条件 `subgroup evens int_add` 由下面说的 `[simp]` 给。
    与证明里的三点不同【concept B1 15:28 UTC 对他说的，他答的「3. 好」连着它们】：定理里不是 concept fact 的部分不记（theory 层没有查找表；要消条件用得上，照惯例标 `[simp]`）；
    存下的条目按声明处的上限定，撞上限时在声明处给 warning（被上限拦下的那部分存进 theory、后来接着做，3.3 第 4 项：第一阶段已提交，`9ca7614`）；locale 里的定理有与 `[concept_intro]` 相同的限制。
    theory 层的上限与撞上限时的那一行已在提交了的代码里（`contrib/concept` `96e1a22`；`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 讲代码状态的一节："每一处的上限（theory 层也有）"）。
  - 它与登记 extraction rule 的 `[concept_extraction]` 名字相近、作用不同；它在 theory 层不为防写混而报错。
- **ML 函数 `extract_concepts: thm list -> Proof.context -> Proof.context`**：调用方把 fact 交进来；处理过的不再处理，重复调用无害。
  它取代函数 `concept_extract`（不带 fact，处理钩子攒下的陈述里的假设）与攒 fact 的那份数据
  【作者 15:26:28 UTC：「提醒我一下 concept_extract 是什么？是重命名为 extract_concepts 了吗？」；15:32:05 UTC 对"由 `extract_concepts` 取代"：「2. 好」。
  被取代的函数与名字是他 2026-11-27 02:41 UTC 定的】。
- 选项不再区分陈述里的 fact 与证明体里的 fact，所以此前用来分开两者的 `inner_body` 的读法不再用【本会话由 concept B1 的通知推的，没有问它】。
- 陈述的假设上写了 `[concept_intro]` 时，attribute 当场把它拆，不看选项【作者 2026-11-28 13:15:43 UTC 直接对 concept B1，对"留着不动"：「好」】。
  原因：attribute 在钩子上的函数之前跑；它不先拆，自己放的那条条目就会把这条 fact 挡住、激活丢掉。
  代价（他这一句接受的）：TAT 对这样的陈述每次求值仍付这份工夫。
- 包的结构 `Concept_Intro_Table` 改名 `Concept_Reasoner`，文件 `concept_reasoner.ML`
  【作者 15:26:28 UTC：「这个 ML structure 是叫 Concept_Intro_Table 吗？我觉得不是很好，建议 Concept_Reasoner」；15:32:05 UTC：「1. 好」】。
  随 concept B1 那一批改了（`contrib/concept` `40f3dd0`，2026-12-01）。各份计划里还写着旧名字 `Concept_Intro_Table`、`concept_intro_table.ML` 的地方读作新名字。
- 撞上限的那行提示因此不说"用 `have` 证出来"，说的是用这个 attribute：`… prove the ones you need with the attribute extract_concepts`
  【作者 2026-11-30 15:54:48 UTC 定；`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 7 节】。

**TAT 与 Minilang**
- 起因没有变：TAT 对节点求值时只跑陈述、用 `sorry` 收下，从不跑证明；证明由 AoA 在求值存下的目标状态上另外构造。陈述里的假设若一进来就拆，每求值一次就白拆一次。
- TAT 上不启用这个选项【作者 15:16:15 UTC，上面的原话】。选项默认就是关的，所以 `TAT_Std` 里不用再关什么；
  他 2026-11-29 11:13:24 UTC 的"在 TAT 的 boot 阶段、the preliminary theory 中全部关闭"因此没有要做的事。
  他 11:21:17 UTC 的「让 TAT_Std 也导入 Concept」当时是为了让那句关掉选项的声明写得进去；这个理由没有了，
  现在 `TAT_Std` 仍要导入 `Concept`：为打开 strict mode 的那一句声明（3.6）。
- Minilang 在选项关着时，经它自己的钩子，在得到 fact 的各条命令之后调 `extract_concepts`。做法是作者提的
  【15:08:47 UTC 直接对 concept B1：「我说错了，我的意思是在 HAVE, OBTAIN 等之后加钩子，然后在 Concept 机制启用时（用 the ML compilation trick 去判定）
  去对每个 obtained fact 做 contract extraction (aka. assumtion destruction) 你觉得如何？」；15:16:15 UTC 定，上面的原话】。
  定理陈述自己的假设不是哪条 Minilang 命令得到的，要在证明开头交过来【concept B1】。
  `Intro` 也算得到 fact 的命令，AoA 自己插的与 agent 写的都算：它把目标的前提记成 fact，留下一个不带前提的目标
  【照他的「对每个 obtained fact」；缓存的方案评审的裁判指出计划没有写明，`ai-artifacts/concept_extraction_cell_review_2026-12-02/ruling.md` (D8)，不提交】。
  AoA 在 agent 见到一个目标之前、以及每一步成功之后，都自己插 `Intro`（那份裁决读的 `contrib/Isa-Mini` 的代码，本会话没有核）；
  所以在 AoA 的路径上，agent 见到的目标的前提都是交过来的 fact，`simp` 的处理器（第 4 节）见不到它们。
  这一侧由 concept B1 的一个 fork 做，不由 concept B1 做【作者 15:16:15 UTC】。给 fork 的几点【concept B1】：
  - Minilang 不导入 `Concept`，叫不出包的名字；用它现有的试编译的办法接，而且要在证明所在的 theory 里试（`Minilang.thy` 加载时看不见包的结构）。
  - Minilang 读选项：开着就不调（Pure 的钩子已经做了），关着才调。
  - 缓存的会话的提醒：`extract_concepts` 只能在 fact 进来的地方调，不能在 `with_concept_cache` 包着的那几处 `simp` 调用里面调（`WITH_CONCEPT_CACHE_PLAN.md`）。
- **`Define` 自己跑的两个 method 不经过 Minilang**（`Isabelle_Std/ML/TAT_Define.ML` 的 `close`：`lexicographic_order` 证 termination，`pat_completeness auto` 证完备性，
  失败了才把目标交给 AoA）。选项关着时，它们拿到的 concept fact 只来自 `simp` 自己收前提的那一路
  【concept B1 15:18:10 UTC 对他说了这个后果，他没有反对，定的是「在 TAT 上不启用」】。
  他 2026-11-29 12:46:38 UTC 的备忘仍在：「我能想到的需要注意的只是 Define 的 termination 的自动证明需要启用 concept_extraction 如果是 conditional definition 的话」；
  完备性那一个 method 是本会话读代码补上的。到时候怎样让这两个 method 用得上陈述里的 concept fact，没有定。
- TAT 别的证明都走 AoA【本会话读 `Isabelle_Std/ML/` 的各文件】：`Theorem`、`Typedef`、`Quotient_Type`、`Lift_Definition`、`Inductive` 的单调性引理，
  与 `Define` 那两个 method 失败之后的目标，都经 `TAT_Proof_Obligation`：构造走 `hammer_or_AoA'`，检查走 `Proof_Store_AoA.replay_record`。
  此外只有 Isabelle 各个包自己内部的证明（`datatype`、`record`、`inductive` 的单调性、`lift_definition`）；
  它们证的是包自己陈述的目标，本会话判断它们用不到陈述里的假设，没有逐个核。

没有实测、没有查的（都在 TAT、AoA、Minilang 那一侧）：
- 读代码的结论，没有在 Minilang 上跑过：Minilang 的各条命令用 Isabelle 的同一个函数把 fact 放进上下文（`Proof_Context.note_thmss`），所以它们的 fact 也经过 Pure 的钩子。
- Minilang 内部还有不该拆的 `note`（如试跑时放进去的临时 fact）；由 Minilang 自己的钩子来调，它才能只挑真正得到的 fact【concept B1 15:18 UTC 对他说的理由】。
- TAT 检查一条存下的证明时（`Proof_Store_AoA.replay_record`）是否也经过 Minilang 的那些钩子，没有查。

随 2026-11-30 的决定不再有的两个问题（方案评审 2026-11-29 找到的）：`TAT_Std` 里关掉选项连带成品构建时也关；AoA 怎样叫得出 `concept_extract`。
前一个随"`TAT_Std` 里不用关什么"没有了；后一个由"Minilang 经自己的钩子调 `extract_concepts`"取代。
成品文件里 `Define` 的两个 method 是裸的 `by lexicographic_order` 与 `by pat_completeness auto` 这一点仍在，归到上面 `Define` 那一条。
TAT 那一侧的备忘在 `ai-artifacts/CONCEPT_TAT_NOTES.md` 第 20、21 节。

---

## 2. 往 intro table 的 theory 部分写：只经一个函数

**本质**：先在"还没有这条 fact"的 theory 上把活算完，再把 fact 与结果一次写进去。"先登记还是先激活"的问题因此不存在。

这一个函数是下层私有的（`register_theory`）；2.2 的对外的函数都经它写。
【这是实现上的事，作者 2026-11-26 14:39:45 UTC：「赞同这是实现上的问题。建议过一轮 Opus 讨论小组」】

### 2.1 为什么

assumption destruction 碰到表里已有一模一样的条目，就不激活（theory 部分里那条的标记较弱时，只在上下文部分放一条标记较强的）。
所以先进 theory 部分、再去激活的话，下面两种的激活被挡掉：
- 不带参数、不带条件的全局实例（如 `zx : X`）：它的规则就是它的 fact `X zx`，`group (zx.quotient K)` 永远进不了表；
- 不带参数、不定义常量的 family 成员（如 `int.comm_monoid : comm_monoid int.monoid`）。

别的实例不丢：
- 带参数的：交去拆的 fact 里参数是固定的变量，规则里是 schematic 变量，不是同一条命题；
- 带条件的：交去拆的是 `of_concept`（`concept t ⟹ D t`），它带的前提与登记的规则带的前提不同，不是同一条命题。

### 2.2 接口【concept B 与 concept C 约定】

```ML
val fact_context: Proof.context -> thm -> thm * Proof.context
val add_instance_entries: Position.T -> {rule: thm, theorem: thm} -> theory -> theory
val add_system_entries: Position.T -> {rule: thm, safety: safety} list -> theory -> theory
```

两个函数的第一个参数是条目的位置，照这个文件里别的函数（`register_rule`、`delete_rule` 等）的样子单独写在前面
【concept B1 2026-12-05 的拷贝 `ai-artifacts/concept_B_prototype/port/concept.positions/`，评审 `ai-artifacts/concept_B_code_review_2026-12-05h/ruling.md` 的 P-1；
concept C 同意它那两行跟着改，concept E 已告知；已提交，`contrib/concept` `6da5d8d`，作者 2026-12-05 06:53:02 UTC 在会话 concept B1 里批】。位置怎样定是 concept A1 定的（`CONCEPT_FACT_CACHE_PLAN.md` 约 185 行）。

- `add_instance_entries`：`concept_instance` 在第 7 步唯一一次往 intro table 里写的调用（完整次序在 `CONCEPT_C_INSTANCE_PLAN.md` 5.1）；位置是实例名字的位置（`Binding.pos_of`）。
  - `rule` 是实例的 intro rule；`theorem` 是存着的 `x.of_concept`。不定义常量的成员，两个都是它的 fact。
  - 它登记这条规则（不把它当规则来激活），并激活这个实例。
  - 每种实例恰好给出一条规则；命令不需要从这次调用拿回任何东西。
- `add_system_entries`：concept E 每次导入通常调用它一次；表里有删除的行时，在每条删除之前各交一次，同一处的声明照行的先后生效【concept E 2026-12-05，它的方案评审】。
  一次调用的各条规则都在同一个 theory 上算，结果不随它们的先后变。没有 `activate` 标志：带不带前提、前提里有没有 concept 前提，一律拆、激活（3.1）。
  `safety` 是调用者给的标记，不再是 option（`contrib/concept` `18b0ccf`：声明时的判断只在化成 form 的条目上做，不由这个参数的 `NONE` 引出；concept E 给 `Safe_By_User` 或 `Unsafe`）。
  位置：concept E 给"做出这条副本的那条命令"的位置，合并 theory 时做的副本给 `Position.none`【concept E 2026-12-03 要的；上面的第一个参数】。
- **给导入的钩子**（已提交，concept B1，`contrib/concept` `9910f97`，只动 `concept_reasoner.ML`；评审 `ai-artifacts/concept_B_code_review_2026-12-06r/ruling.md`；
  测试 `ai-artifacts/concept_B_prototype/port/ehook/`，20 项检查）：
  `Concept_Reasoner.Intro_Rule_Changed`，Pure 的 `Hooks` 的一个实例（与 `Concept_Package.Declared` 同一做法），参数是一对 `Position.T * {rule: thm, safe: bool, delete: bool}`，
  state 是 theory；导入用 `Intro_Rule_Changed.add` 按一个优先级把自己挂上。
  参数是声明的位置、用户写的规则、它带不带 `!`（theory 层 `[concept_intro!]` 的副本要带原规则的 `!`）；登记时在 `register_rule` 的 theory 那一支、
  `register_theory` 之后调（`delete = false`）；删除时在 `delete_rule` 删得精确、该放回的条目放回之后调（`delete = true`），只在找到了这条规则、
  且这条规则自己的来源里有用户声明的（`user = true`）时调：导入删自己的副本也是对副本写 `[concept_intro del]`，那次删除不能当成用户在 theory 层删规则
  【concept E 要一个钩子带标志，不要两个；`safe` 与"全是系统的来源时不调"是它 2026-12-05 方案评审之后要的】。
  调的次数【评审读代码，测试钉住】：声明每作用到 theory 一次调一次；`context … begin … end` 块里的声明调一次；locale 或 class 里的规则每个 interpretation 调一次，
  已有的 interpretation 在声明处调（class 总有它自己的一个），以后的在 `interpretation` 命令处调，位置是 locale 里写 attribute 的那一行；locale 里写的删除同样。
  包自己往 theory 存一个 target 的 fact 时也调，concept E 靠 `Concept_Package.storing_target_facts` 认出来、不记行。
  证明里、陈述的假设上、系统与实例的条目（`add_system_entries`、`add_instance_entries`）、补全、theory 的合并、`[concept_extraction]` 都不调。
  用处：作者 2026-12-05 在会话 concept E 里定（10:25:09 UTC「好的，赞同要做这个」，11:19:01 UTC「赞同按窄的形状做」），
  第一个前提是 `C ?x`、结论的结构项在 `?x` 的一个部分上面还有东西的用户规则，也记成 `C` 的表里的一行，由导入复制（E 区计划 5.3"导入带来什么"）；
  导入不能被 reasoner 调，所以由导入把自己挂到这个钩子上。Isabelle 的 `Plugin`（HOL 的 typedef 用它）看过：它要 `local_theory`，这里是 theory 上的
  declaration attribute，导入在任何用户规则之前就挂上，用不着它跨合并补做的那一步，所以用 Pure 的 `Hooks`。
  删除也调：在 theory 层删掉一条记成行的规则，行与它到各处的副本都跟着去掉（E 区计划的"保持最新"）。
- 声明 concept 时，每个视图的规则与 fact `concept (C.q ?S)` 也经 `add_system_entries` 进表，位置是 concept 声明的位置；
  调用者是 intro table 挂在 `Concept_Package.Declared` 上的那个函数，在它做完激活列表之后【concept B1；concept A1 同意由这一侧调】。
  这样"视图的 intro rule 进表时结论也被拆、激活"由那一个登记函数对所有登记一并成立
  【作者 2026-11-27 05:14 UTC：「于是，视图的 intro rule 在声明进 the intro table 时其结论也会被 destruct 与激活，对吗？我认为这是好的」】。
- `fact_context ctxt th`：从给的上下文建临时上下文，固定定理自己的变量；实例的隐藏字段字面是 `True` 时消掉前提 `concept t`。
  其余前提不假设，带在定理上（3.1）。
  实例上下文（`context x`）拿它交回的定理，把上面留下的至多一条前提 `concept t` 假设下来、带 tag（defining-context 计划第 5 节第 1 项）；
  `fact_context` 自己不再假设。C 区计划 5.1 与 defining-context 计划第 2.4 节、第 5 节第 4 项里说它"把前提假设下来"的各处以这里为准。
- theory 层的 `[concept_intro]` 也只经那一个函数写，算法与 `add_system_entries` 相同。

**导出什么**【作者 2026-11-27 04:06 UTC：「A：挡，并且登记时全存。可以」】：
凡是拆了、激活了的，都导出这次拆放进临时上下文的 intro table 的全部条目，带着规则的前提。
【对激活列表里的条收窄成"导出这次拆真正存下的东西"：闸跳过的条不导出（item rule 计划第 14 节第 6 项，作者 2026-12-05 13:49:33 UTC 确认）】
- 为什么：一条规则进 theory 时把它的活做全、结果存全，之后任何地方再碰到一模一样的条目都挡，不丢东西（3.1）。
  这只在登记没有被 `concept_extraction_limit` 截住时成立：theory 层的登记 2026-11-29 起也受这个上限管（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节），
  被截住的登记只存下截住之前的东西，之后碰到一模一样的条目照样挡；被拦下的那一步存在 theory 里，碰到条目的遍历接着做它
  （3.3 第 4 项，第一阶段已提交，`9ca7614`；激活列表里被拦下的还补不回来）。
  存下的条目过时（2.3）是"挡了会丢东西"的另一种情形。两种都在 3.3 第 4 项。
- 登记规则、导入副本、声明实例三处用同一个函数、同一条规矩；带条件的实例声明时导出的也全存
  【作者 2026-11-28 14:08:25 UTC 直接对 concept B1，对这个读法：「第 5 条赞同你的意见」】。
- 声明实例时，实例的各个节点上由 parent 得出的结论（如由 `ocg int_add.ocg` 得到的 `comm_group int_add.group`）不另写代码去存：
  `add_instance_entries` 照旧激活实例的定理，是那次激活把列表里带标记的条在视图的规则够不着的地方存下
  （defining-context 计划第 2.3 节；作者 2026-11-30 13:35:23 UTC 批）。
- 它取代 defining-context 计划第 2.2 节"导出什么"里带前提的那一半。

对"全存"的两处收窄【作者 2026-11-27 06:04 UTC：「赞同这两处小改」】，三条路一样：
- **登记时规则自己的变量照证明里那样读**。说的是这样的节点：它的结构项剥掉截断之后，头是规则自己的一个变量（`fact_context` 把它固定了）。
  这样的节点放进临时上下文的表（它还可以用来证 selector 等式的条件 `concept K`），但不激活。
  证明里同一个节点的变量是 schematic 的，本来就不激活；所以激活的节点与证明里相同。
  存下的 selector-normalized form 可以比证明里的更规范，这是有意的：上一句说的"表里的这个节点能证掉条件 `concept K`"证明里做不到。
  例：规则 `r: P ?K ⟹ grp (sub ?K)`，拆 `sub K` 得到宿主 `mon K`（`K` 是规则自己的变量）；它放进临时的表、不激活，`mon` 的激活列表不为它算一遍、存下去。
  `X` 的块里的规则 `X ?S ⟹ comm_group (X.cen ?S)` 不由这一条管：前提带在定理上之后它的宿主是 `X S ⟹ X S`，由"产物是自己的 concept 前提时什么都不产出"先处理掉。
  后果：证明里拆同一条定理而没有碰到它自己的条目时（如 `using x.of_concept`，它不进表），结果会以别的形式再放一遍；多花的只是工夫。
- **规则自己那一条不随全存再导出一遍**：这次拆的根放进表的条目不导出。
  规则自己的条目本来就由登记放进表、带着登记时定的标记；不带前提的 fact 的根就是它自己；实例的根是它的 `of_concept`，不进表。
  这样用户写的 `[concept_intro]`（不安全）不会被悄悄抬成系统安全。

**产物是这条 fact 自己的某个 concept 前提时，这一步什么都不产出**
【作者 2026-11-28 15:40:08 UTC 直接对 concept B1，对"采纳这条规矩"：「赞同采纳这条规矩」；表述是 concept B1 的】：
拆一条带前提的 fact 时，产物若是这条 fact 自己的某个 concept 前提（或它的补强），这一步不放、不激活、不往下拆；进来的那条 fact 本身除外；各处一样。
- 怎样算"是自己的 concept 前提"：看这一步实际会放进表的每一条（补强之后的）。要放的每一条都被前提给回，才不放；有一条不是，就全放
  【concept B1 定；作者 2026-12-01 06:19:44 UTC 直接对 concept B1，对"按实际会放进表的东西来比"：「交给你自决了」】。
  例：`grp (fam.grp G H) ⟹ grp (nmo (fam.grp G H))`，拆 `nmo` 得到 `mon (fam.grp G H)`；它进表时被补强成 `grp (fam.grp G H)`，正是前提，所以不放。
  只按字面比的话它照常放，表里多出"在 `grp (fam.grp G H)` 之下有 `grp (fam.grp G H)`"与它带出的条目。两种读法下搜索证得出的东西一样。
- 它去掉两种登记时存下、却没有用处的条目：里层实例的 `of_concept`（登记 `concept (nw ?K) ⟹ grp (nc (nw ?K))` 不再存下 `concept (nw ?K) ⟹ grp (nw ?K)`，
  那是作者 2026-11-21 08:27 留在表外的）；经过子句回到自己前提的条目（`kc (mk ?t) ⟹ kc (mk ?t)` 与它下面的一切）。
- 还留着的一种：前提的 concept 的激活列表里已经带着的条（`kc ?K ⟹ grp (nc (tag ?K))` 存下 `kc ?K ⟹ grp (tag ?K)`）；等第一个真的库上量。
- "登记时先把 concept 前提交给 assumption destruction、只导出结论多出来的"不采纳。

### 2.3 存下的东西：只加不重做，intro table 由补全保持完整

- 补不补的问题以 `CONCEPT_COMPLETION_PLAN.md` 为准（作者 2026-12-12 07:00:09 UTC 签了它的代价）：intro table 的 theory 部分对后来的声明始终补全，只加，不重做激活。
  作者 2026-11-27 04:07 UTC 的「接受存下的东西会过时」对 intro table 反转（他 2026-12-12 03:09:59 允许）；对导入的副本、证明与那里列的例外仍然接受。
- 一条 fact 已经在 intro table 的 theory 部分里，后来的声明不重做它的激活
  【作者 2026-11-27 04:25 UTC：「是的 后来的声明不重做早先 fact 的激活」；补全只往表里加，不违反这一句】。
  例：`comm_monoid int.monoid` 已由更早的实例放进表；后来 `concept_instance int: comm_monoid rewrites e: "Units int.monoid = int_units"`
  的激活被跳过，`group int_units` 进不了表。
  激活存下带标记的条之后（defining-context 计划第 2.3 节），这个例子成了一种自然的声明次序的结果：
  有 `int.monoid`、`int.ring` 时声明 `int: cring`，它的激活就存下 `comm_monoid int.monoid`，于是上面那条后来的声明被挡。
  办法：带 `rewrites` 的 refinement 成员声明在它的节点之上的各成员之前。【裁决 1.6；报给了作者，他 2026-11-30 13:35:23 UTC 连同方案批了】
  声明时补全（2.5）做出来之后，这个例子在 intro table 上不再有损失：存下那条等式时，包为存着的 `group (Units int.monoid)` 补上 `group int_units`。
  E 区别的种类的副本（`simp`、`intro` 等）不补，上面的办法对它们仍然有用。
- 带前提的条目全存之后同样：登记之后，后来的 theory 又加了 extraction rule 或实例，早先存下的不更新。
- 激活列表只在声明 concept 时写一次（`declare_activation`），之后不改；concept 声明之后才声明的 extraction rule 不补进它的列表
  【作者 2026-11-29 10:18:31 UTC，对"后来声明的 extraction rule，要不要对早先的东西补做"：「赞同不补」】。
  补救：库里把 extraction rule 声明在用到它的 concept 之前。
- 向前用的规则从不进激活列表，不管它声明在 concept 之前还是之后：算列表时它们关着，它们在 fact 出现的地方起作用（3.5）。
- 补全的种类（`CONCEPT_COMPLETION_PLAN.md` 第 1 节）：向前作用的规则（3.5 的向前用的规则、规则 L、用户登记的 entailment）；五种会改写项的等式
  （`rewrites`，2.5 已做；节点的、映射的叶子的、实例的来源等式、selector 的值，照那份计划分步做）。都不重做早先的激活，只给早先存下的条目添新的条目。
  晚声明的普通 extraction rule 不补，是那份计划列的例外（上一条）。
  曾是候选的第三个例外（一条 `[concept_intro]` 的、结论是关系的引理登记时存下的东西由后来声明的 extraction rule 补全）没有对象了：
  `[concept_intro]` 不收这种引理，包不另存它（3.6"包不另存结论是关系的定理"）。
- 一个 `context … begin … end` 块打开时由它的 `assumes` 放进上下文部分的东西，不会补上块里后来声明的 extraction rule 的结果，向前用的规则在内（3.5"事实"）。

### 2.4 导入的副本的标记与位置（都定了）

- 导入的副本照原件的标记：不带 `!` 的交 `Unsafe`，带 `!` 的交 `Safe_By_User`（E 区计划"入口"一条，concept E 定；`7328b05`）；接口是 `safety`（`18b0ccf` 起不再是 option）。
  副本的位置定了：做出这条副本的那条命令的位置（2.2 的第一个参数，已提交 `6da5d8d`）。【2026-12-05 concept E 的方案评审指出此前这里写的"没有定"过时】

### 2.5 声明时补全：`rewrites` 等式改写掉的条目（已提交：`contrib/concept` `c4596d2`）

实现的状态【concept B1 2026-12-03 做的，2026-12-04 随落地提交（`contrib/concept` `c4596d2`）；
报告 `REPORT.md`、`REPORT_round2.md`、`REPORT_round3.md` 与测试在 `ai-artifacts/concept_B_prototype/port/fork_completion/`，都不提交】：
照下面的设计做了，只动 `concept_reasoner.ML`；它的 108 条检查与它的八套测试都过。没有新的用户可见文字。"把用户前提放在前面"的补法没有做（下面"补不到的"）。
给 C 区的入口是 `add_rewrite_equations: {conditioned: bool, equations: thm list} -> Context.generic -> Context.generic`：
`conditioned` 说命令有没有把实例的条件 `concept (c ?xs)` 留在等式前面；在 theory 上它放进 selector Simpset、记下、补全，在 local theory 的一个 level 上只放进那个 level 的 selector Simpset。
交来几条等式时，先全部放进 selector Simpset、全部记下，再对它们合起来扫一遍。
它跑出来两处要改设计的地方，都改了：合并时的增长（"怎样结束"）与结果随声明次序变（"三个时刻"）。

**本质**：一个实例声明了 `rewrites "l = r"` 之后，fact 与目标里的 `l` 处处被写成 `r`，而早先或别处存下的规则还写着 `l`，按 `r` 的头去查找不到它。
包在一条存下的条目与一条等式第一次碰面时，把条目在 `l` 处的那个实例化成 selector-normalized form（于是写着 `r`），存下一次。搜索不改。

**定了**【作者 2026-12-01 14:40:02 UTC 对 concept B2：「赞同做"声明时补全"／接受"证明里临时假设的规则不补"」】。
这是在他定"尽量少用 concept extraction"（3.5）之前十几分钟批的；在这条原则之下迭代小组的各版都保留它（3.5"迭代小组的结果"）。
- 来由：把向前用的规则收窄之后（3.5"代价"），theory 层的 `[concept_intro]` 引理在目标到达时已被等式改写的地方对不上。
- 设计出自一个 Opus 小组的报告 `ai-artifacts/concept_rewrites_completion_2026-12-01/report.md`（不提交；三个分析、三个攻击、一个裁判）第 0、2 节；
  每一条都是读代码或论证得来的，没有跑过；提交了的代码里还没有 `concept_instance` 与 `rewrites`。代码归 concept B1。
- concept B2 14:22:34 UTC 报给他的是：做法（下面的例子与三个时刻）、代价、它动的他的两条决定、补不到的、另一条路。他答的是上面两句。
  排在向前用的规则之后做（两者共用 theory 开头的那一步）是 concept B2 的建议，他没有单独说；次序归 concept B1。

**例**。库里有 `units_group [concept_intro]: monoid ?M ⟹ group (units ?M)`，登记在键 `units` 下。
整数的实例声明了 `rewrites e: "units int.monoid = int_units"`（`int_units` 是一个普通的常量）。目标到达时是 `group int_units`：
用户这样写的，或 `simp` 先改写了参数，或后来的实例的证明义务的第一阶段改写了它。今天按键 `int_units` 什么都找不到。
1. 条目里的 `units ?M` 与等式的左边 `units int.monoid` 合一，`?M := int.monoid`。
2. 实例是 `monoid int.monoid ⟹ group (units int.monoid)`；带着前提化成 form，成为 `monoid int.monoid ⟹ group int_units`。它与实例不同，所以存下，登记在键 `int_units` 下。
3. 目标 `group int_units` 照字面对上它；前提 `monoid int.monoid` 是整数实例自己的 fact。

**一次补全**【报告 2.1】。输入是 theory 部分的一条条目（哪一种都行：用户的规则、实例的规则、视图的规则、激活的结果、E 区的副本、fact）与一条记下的等式。
- 合一：把等式的变量改名分开；对条目的结构项里左边出现的每一个非空集合，一次与左边合一（高阶模式合一）。只匹配不够。几乎总是只有一处。
  **定了，已提交**（`contrib/concept` `a7ed22a`，作者 2026-12-05 01:36:25 UTC 批）【concept B2 2026-12-04 定，照同日代码评审 `ai-artifacts/concept_B_code_review_2026-12-04e/ruling.md` 的 B-3 里裁判提的放宽；告诉了作者】：
  一个集合里的每一处出现各与等式的一份自己的副本合一（副本之间变量不同），不再共用一个实例。simplifier 改写每一处时本来就各用规则的一个实例。
  提交了的代码是共用：`grp (gprod (units ?A) (units ?B))` 碰上 `units (zmod ?n) = nonzero ?n`，两处都选时只给 `grp (gprod (nonzero ?n) (nonzero ?n))`，
  两处的 `n` 不同的目标对不上。改了之后给 `grp (gprod (nonzero ?n) (nonzero ?m))`，原来的那一条是它的实例；集合的个数与代价不变。
  原来共用一个实例时合一失败的地方（`gprod (units (zmod 3)) (units (zmod 5))`），现在也有两处都选的那一条补全。
  **改了之后丢的一种**【改动之后的一次核对查出的（`ai-artifacts/concept_B_code_review_2026-12-04e/delta_check.md`），concept B1 2026-12-04 在两份代码上都跑了，属实
  （`ai-artifacts/concept_B_prototype/port/shared_copy_probe/`，不提交）；concept B2 定：接受，不为它另做一次共用实例的合一，告诉了作者】：等式带用户前提而不是实例的条件时（`prime n ⟹ units (zmod n) = nonzero n`），共用一个实例能让条目的一条前提同时管住两处，各用各的就不行。
  规则 `prime A ⟹ grp (gprod (units (zmod A)) (units (zmod B)))`：提交了的代码从"两处都选"还存下 `prime ?A ⟹ grp (gprod (nonzero ?A) (nonzero ?A))`，
  改了之后那一条不存（第二处的 `prime ?B` 不在前提里，化成 form 时只改写第一处）。这种等式是"补不到的"第一种里作者判为没有自然用例、不为它做补法的那一种。
- 实例化：等式的实例项 `t` 带条件时，在前面放一条前提 `concept t`，就是 E 区的副本在带条件的导入处带的那一条。
- 化成 form：带着全部前提（`Form.of_thm hold_premises`）。等式自己的用户前提只由这些前提来消；消不掉，等式不改写，什么都不存
  （他 2026-11-22 17:05 对 E 区的副本定的同一条）。
- 只在化成的 form 与实例不同时存。
- 登记：它自己的条目补强，带着前提（2.2）；结论不再拆开、激活（`CONCEPT_COMPLETION_PLAN.md` D17，打开前过那里列的三项测试）。补全出来的没有名字。
  已提交的代码（`c4596d2`）还照系统登记规则的规矩把结论拆开；改成不拆开随那份计划第 4 节第 0 步做。
- 标记：前面没有放前提的，用条目自己的标记；放了的，用声明时的判断给的标记，但不安全的条目补全出来的仍是不安全的。
  所以用户的不安全规则从不升成安全的；用户要自己的规则安全写 `!`（它带条件的补全仍由声明时的判断定）
  【作者 2026-12-07 09:21:24 UTC「不升」，答的是"用户标为不安全的规则，包自动造出的带条件的拷贝能不能被标成安全"；
  包自己登记的不安全条目的带条件补全也保持不安全：09:28:05 UTC「可以，维持」，答的是 concept B2 对他 09:21:46 UTC「你赞同吗？」的赞同与理由；
  裁判建议不升，concept A1 同意】。
  一句话的规矩：不安全的条目，补全出来的都不安全，多带一个条件不会让它变安全（不带条件的补全本来就沿用原标记）。
  带 `!` 的条目（`Safe_By_User`）带条件的补全仍由声明时的判断定，可以是 `Safe_By_System`（比原条目高），也可以是 `Unsafe`
  【作者 2026-12-07 11:32:21 UTC「按你建议来」，答的是"带 `!` 的条目，它的带条件拷贝照声明时的判断给 mark，你接受吗？"；
  升是包自己核过的，可靠；不取的是封顶到 `Safe_By_User`（要改那一行，功能上没有好处，只让这种补全多算 d′ 的距离）】。
  代价：包自己的不安全条目在某个实例上照判断其实安全的那种补全仍算不安全，用到它的那一步 leap 更大（搜索计划 5.4）：
  这一步留条件时生效距离更大；它的前提的距离也更大（`concept_search.ML` 的 `apply`），前提之下留条件的步跟着更大，
  前提也更早碰到 `concept_fact_max_search_distance`（下面"标记只在一处被读"一段）。
  所以变的是留条件的解的先后、在 `concept_fact (distance: d)` 的上限边上在不在范围内，以及碰到 `concept_fact_max_search_distance` 时找不找得到；
  离那个上限远时，不留条件的解与 `simp` 里的搜索不受影响。
  不取的：对包自己的条目的每份补全都重新判断（要把"原条目是谁登记的"沿着一层层补全传下去，还改掉"不带条件的补全沿用原标记"）。
  起因：补审（`ai-artifacts/concept_B2_code_review_coverage_2026-12-07/judge.md`）查出 `18b0ccf` 之后代码在放了前提时不看条目自己的标记（`concept_reasoner.ML` 第 4394 行），
  用户不安全规则的带条件补全可以存成 `Safe_By_System`。改法：`if conditioned andalso safety <> Unsafe then stored_safety thy rule else safety`；按 user 标志封顶的写法不用
  （补全存下时 user 为假，同一遍里又被补，只管得住一层）。
  代码还没有改（`7ac9f9f` 里仍是旧的那一行）：concept B1 在它的拷贝里改了，连同注释与测试一起报提交。

**三个时刻，各扫一遍**【报告 2.2】。一遍里存下的东西，这一遍接着对别的等式补，不对补出它的那些等式补
【concept B2 2026-12-03 定，改小组报告里"一遍里存下的东西，这一遍不再补"一句；concept B1 的拷贝跑出来的：
条目 `pa A ⟹ grp (gprod (units A) (center G))` 碰上 `units imon = int_units` 与 `center int_units = int_center` 两条等式，
写着两个右边的 `pa imon ⟹ grp (gprod int_units int_center)` 在"条目、e、f""e、条目、f"两种次序下存下，在"e、f、条目"下不存：
剩下的那一处要的是实例化，不是改写，下面"不同等式连成的链不需要递归"的论证管不到。改了之后四种声明次序与四种合并的方式存下的相同（测试钉着）。
它结束：沿着一串补全，"由哪些等式补出来"的集合严格变大，又是记下的等式的子集；一遍里见过的条目不再取】。
深度规则（`CONCEPT_COMPLETION_PLAN.md` 第 1 节第 4 条）收窄这一句：两个不同声明的等式不在一条规则的两个互不相干的变量上组合，
上面 `pa imon ⟹ grp (gprod int_units int_center)` 不再自动存，钉着它的测试要改（那份计划第 6 节第 1 项，作者 2026-12-12 07:00:09 签了）。
"与次序无关"有两处例外，都属于 2.3（存下的东西会过时）：两条等式连成链时（`units imon = int_units`、`center int_units = int_center`），
在第二条等式出现之前就补过的那些次序里多留一条照当时的 form 写的条目（`mon imon ⟹ grp (center int_units)`），写着两个右边的那一条四种次序下都有，目标都证得出；
补全出来的条目在拆的时候被 `concept_extraction_limit` 拦下时，结果随拦在哪里变。
第三处例外只在安全标记上【2026-12-03 最后一次代码评审的 F1-2；concept B2 定：记下，不改代码】：一条补全取它的条目在补的那一刻的标记，
条目的标记后来因为并进一条更强的而变强时，早先补出来的不跟着变；合并出来的 theory 与逐条声明的 theory 因此可以在更深一层的补全上标记不同。
它在早先补出来、此刻不再是直接的补全的条目上显出来，两条等式连成链时就有（不必是自己喂自己的等式）：
先 `[concept_intro]` 声明规则、再声明两条连成链的等式、再把规则重新声明成 `[concept_intro!]`，规则与它此刻直接的补全是安全的，早先的那一条仍是不安全的。
早先的那一条是哪一条看链的样子：第二条等式的左边要靠第一条的右边才出现时，是补全的补全；
第二条等式直接改写第一条的右边时，是照早先的 form 写的中间那一条（新的补全一步落在两次改写之后的 form 上）。
先 `[concept_intro!]` 再声明两条等式，各条都是安全的。
【论证的，没有跑：2026-12-04 的一次核对与 2026-12-05 的代码评审（`ai-artifacts/concept_B_code_review_2026-12-05g/ruling.md` 第 7 节）；仍不改代码。】
「删得精确」又添一种同样的情形【同一份裁决】：theory 层的一次激活碰到表里已有的条目、给它更强的标记时，这条条目早先的补全不跟着变
（例：不带前提的 fact 用 `[concept_intro]` 声明是不安全的，后来一条补全的激活碰到它，给的是系统标安全）。
标记只在一处被读：搜索里一步的 leap（搜索计划 5.4：系统标安全的是 0，用户标安全的是 `d'`，不安全的是 `d' + 1`）【读代码：`concept_search.ML` 的 `leap`】。
标记弱的那一边，用到这条补全的那一步 leap 更大：这一步留条件时它的生效距离更大，它的前提的距离更大，前提之下留条件的步的生效距离也跟着更大【论证的，没有跑】。
后果有两样。方案的先后会变，取到的可以是另一个方案，留给用户的条件随之不同。
撞到 `concept_fact_max_search_distance`（默认 100）或 `concept_fact_max_leaps`（默认 20）时，一个目标在一种声明次序下找得到、在另一种下找不到。
- 存下一条 `rewrites` 等式时。`Concept_Reasoner` 的一个函数是包把这种等式放进 selector Simpset 的唯一途径：
  它把等式放进 selector Simpset、记下等式、对整个 theory 部分扫一遍、把等式记成补全过的。实例的声明在它的第 7 步调它，仍在 `add_instance_entries` 之前。
- theory 层每次登记时。`register_theory` 的四个调用者经一个函数：它对新登记的东西按记下的等式扫一遍，与登记写在同一次里。
- theory 的开头（`Theory.at_begin`）。有 parent 记下了而不是每个 parent 都补全过的等式，对合并后的 theory 部分扫一遍。没有这样的等式时什么都不做
  （只有一个 parent 时没有；import 一个 theory 连同它的祖先时 Isabelle 只留一个 parent）。
  这一遍做完要在新的 theory 里记下"做过了"：`Theory.at_begin` 把登记的函数一遍遍地跑，直到没有一个再有事做（`Pure/theory.ML` 的 `perhaps_loop`），
  不记就永远不结束【concept B1 2026-12-03 做原型时读到并跑出来的：它的第一版挂住了】。
  theory 开头那一遍给出的要与逐条声明给出的相同（论证：每个 parent 对自己的等式是补全过的，第一轮把合并后的每条条目对每条待补的等式补，
  后面各轮把新存下的对全部等式补）。2026-12-03 的代码评审找到一种不相同的形状（`ai-artifacts/concept_B_code_review_2026-12-03c/ruling.md` 的 C-2，论证的）：
  一条条目在一个 parent 里是补全出来的、在另一个 parent 里是自己登记的，合并后它带着"由那条等式补出来"的记录，那条等式的一遍就跳过它；
  修法在"怎样结束"里（记录放进条目，自己登记的赢），做进了主拷贝【concept B1 2026-12-03 在改之前的代码上跑出这处毛病：
  那个 theory 里一个键下只有 1 条条目，逐条声明时是 4 条；改后两边都是 4 条，import 的次序对调也一样】。
  不经 theory 的开头而把两个 theory 并起来的函数（`Context.join_thys`）之后没有这一遍：早先的条目不对另一边的等式补，到下一个建在它上面的 theory 开头才补
  【concept B1 2026-12-03 测的；Isabelle2026 的 ML 里没有调用它的地方，所以不另做补救，concept B2 定】。
- 证明里没有时刻：上下文部分不补。

**记录**【报告 2.4；concept B1 2026-12-01 14:22:40 UTC 同意】：记下的等式（合并时取并）与补全过的等式（合并时取交），放在 `Static` 里，理由同 3.5"合并两个 theory 时"。

**怎样结束**【报告 2.3，论证的】：一遍的工作量是条目 × 等式 × 左边出现的非空集合，不递归。补全出来的照登记的规矩拆，受 `concept_extraction_limit` 管，撞上限的那一行照 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节印（登记时拆的每条规则各印一次）；
theory 开头那一遍用新 theory 的 `concept_extraction_limit`；补全出来的条目在拆的时候撞上限时，已有的那一行 warning 印一次，印在新 theory 的 `theory` 头那条命令上，
补全出来的条目本身照存【concept B1 2026-12-03 量到的现状；concept B2 定：就这样，不另拟文字；上限只在补全出来的条目讲的是有 destruction lemma 的实例时才计】。
这一段说的是已提交的代码；照 `CONCEPT_COMPLETION_PLAN.md` D17 补出来的不再拆开以后，补全不再受 `concept_extraction_limit` 管，这几行 warning 随之没有。
向前用的规则在 theory 开头的那一问仍归 concept B1（3.5）。
自己喂自己的等式（`units (mprod ?A ?B) = gprod (units ?A) (units ?B)`）每条条目只补一条。不同等式连成的链不需要递归：化成 form 时用上全部记下的等式，后来的等式的那一遍也扫得到补全出来的条目。
"只补一条"在一遍之内成立，跨 theory 的合并不成立【2026-12-03 的核查查出的，论证的】：theory 开头的那一遍扫的是合并后的 theory 部分，里面有这条等式早先补全出来的条目，
它们又带着等式的左边，于是再深一层；每经过一次这样的合并深一层，条目数大约翻三倍，结果随 import 的图变。
修法【同一份核查提的；归 concept B1】：每条补全出来的条目记下它是由哪些等式补出来的，一条等式的那一遍跳过由它补出来的条目。
这份记录是存下的条目的一个字段；记录为空就是"这条条目是自己登记进表的"。同一条命题的两条条目并成一条时（登记时、合并 theory 时），
有一边为空就为空，否则取并【concept B2 2026-12-03 定，照代码评审 C-2 的裁决；此前记录是另一张按命题查的表、合并时只取并，登记时的那一遍又不读它，
于是合并出来的 theory 与逐条声明的不同；做进了主拷贝】。
登记进来的一条规则是自己登记的，所以它对每条记下的等式都补，即使表里已有的同一条命题是补全出来的。
两条补全给出同一条命题时，留下的那一条取两者里较强的安全标记，与表里别处并两条条目时一样【同一次评审的 C-1：此前留的是按项的次序排在前面的那一条的标记】。
由一条补全出来的条目再补出来的，连同那一条的等式一起记【concept B1 2026-12-03 跑出来的：两条等式的右边各含对方左边的一个实例时
（`units (wrap H) = center H` 与 `center (gprod K (units M)) = units M`），只记最后一条等式，条目每合并一次多一条（3、4、5、6）；一起记之后是 3、3、3、3】。
在原型上跑过【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/completion_merge`，不提交】：theory A 声明一条规则与那条自己喂自己的等式，
B、E 各声明一条规则，C import A 与 B，D import C 与 E。带着 `gprod` 的条目数与最深的嵌套：有修法时 A、C、D 是 1、2、3 条，都只一层，每条规则恰一条；
没有修法时是 1、4、12 条，深到 1、2、3 层。theory 开头的那一遍也在这次运行里起了作用：没有它，C 里缺 B 的规则的那一条。

**补不到的**【报告 2.5；一个 Opus agent 2026-12-03 逐条核过，它的报告在 `ai-artifacts/concept_completion_unreached_check_2026-12-03/report.md`（不提交）】：
- 上下文部分：证明里假设的规则（`assume "⋀M. monoid M ⟹ group (units M)"`）与 simp 的本地前提。**他接受了**（上面）。
- 等式带用户前提，而这条前提不是条目自己的前提之一：等式不触发，什么都不存。不限于"只在证明里才成立"的前提：
  合一之后实例的参数还是 schematic 变量（`?M := zmod ?n`），化成 form 时手上只有条目自己的前提，selector Simpset 里又没有 theory 的改写规则，
  所以 `prime ?n` 这样的前提即使在 `7` 上是定理也消不掉。E 区的副本今天也这样。
  核查找到的补法（论证的，没有跑）：实例化那一步把等式的用户前提也放在前面，同已经放在前面的 `concept t` 一样，
  存下 `prime ?n ⟹ monoid (zmod ?n) ⟹ group (nonzero ?n)`，标记照声明时的判断。它改"一次补全"里"消不掉，等式不改写，什么都不存"那一句；
  E 区副本的规矩不动，于是补全出来的条目与副本在这一点上不同。
  **定了：这个补法不做，留着"消不掉就不存"**【作者 2026-12-03。08:44:08 UTC，对这一条与下一条：
  「第 1，2 种最好你先做个原型出来测试一下，如果相对时间增量在 5% 以内那我肯定是能接受的」；concept B1 的原型量过（下面）；
  他 09:41:07 UTC 问「…这样的 rewriting 有意义吗？…此时能化简什么吗？」；concept B2 答了并给他三条路（做补法；不做、留着；不支持这种写法），
  09:42:35 UTC：「建议不做，留着」】。
  依据：前提不是实例自己的条件的 `rewrites` 等式，在声明那一刻一处都化简不了（副本与存下的条目都改写不了），只在以后的证明里当一条普通的带条件的 simp 规则；
  自然的写法是把条件写成实例的 `if`，那时等式的前提是 `concept t`，设计里本来就放在前面。这种写法没有自然的用例（例子是 concept B2 编的；HOL-Algebra 里没有）。
  原型量到的【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/completion`，不提交】：补法证得出 `prime p ⟹ grp (nonzero p)` 与 `grp (nonzero 7)`，
  照"消不掉就不存"证不出；没有这种等式的库里两者干的活相同；声明等式时每条对得上的条目多约 0.2 毫秒（1、10、100 条：0.22 对 0.40、2.1 对 3.4、8.7 对 21.8 毫秒）。
- 经变量的视图（selector、被映射的叶子同样）写的规则，碰上视图已经化成来源的实例（`CONCEPT_NO_EXTENSION_PLAN.md` 2.11 第 1、2 项）。
  写在 concept 块里的规则，E 区在导入处做的副本字面上带着来源，副本进表之后补全够得着。够不着的：写在 theory 层的规则（TAT 自动登记的定理都是这种）；
  不是导入处的结构（`cring int.ring` 是当引理证出来的）；带参数的实例没有写 `import_concept` 时。用户的 `of_concept` 够得着。
  核查提的补法归 E 区：把这种 theory 层的规则也当作它的 concept 的表里的一行，导入照块里的 lemma 那样给它做副本。
  【作者 2026-12-03 08:44:40 UTC：「第二件让 E 去做吧」；原型与"相对时间增量在 5% 以内"的那一条同上。concept E 接了，由它带给他；在本文件这一条到此为止。】
- 右边整个是变量的等式：补全出来的是讲任意结构的规则，表不收。丢的是由 `G` 的部分的 fact 推出 `D G` 的目标，在手上关于 `G` 的 fact 给不出 `D G` 时；
  办法是把目标照没改写的样子交给方法 `concept_fact`。
- 自己喂自己的等式一步之外的。
- 等式的左边出现在 λ 之下、里面有被绑定的变量时。**`c4596d2` 不补；补法已提交**（`contrib/concept` `a7ed22a`，2026-12-05；
  作者当天 01:36:25 UTC 对这次提交：「1. 批准」；评审 `ai-artifacts/concept_B_code_review_2026-12-04e/ruling.md`；
  报告 `ai-artifacts/concept_B_prototype/port/binders/REPORT.md` 与 `port/next4/REPORT.md`，不提交；
  2026-12-03 代码评审的 C-3 查出代码跳过这种出现，而这张清单没有列它）。
  做出来之后跑到的【concept B1 2026-12-04】：selector Simpset 里有八条 congruence rule（`Ball`、`Bex`、`image`、`sum`、`prod`、`⟶`、`=simp=>`、`successively`）；
  在没有 congruence rule 的常量之下，它在 λ 之下恰好在条件对每个 `i` 成立时才改写，在 `image` 之下条件只在集合里成立时也改写（下面"仍然够不着的"）；
  左边的实例就是被绑定的变量本身时也补（`units (zmod i)` 给出 `(⋀i. concept (zmod i)) ⟹ … ⟹ grp (dprod ?I nonzero)`）；两边对不上时不补；
  没有出现在 λ 之下的地方，量不出时间的差别（约 2% 之内）。
  现状：条目 `(⋀i. i ∈ ?I ⟹ mon (?G i)) ⟹ grp (dprod ?I (λi. units (?G i)))` 碰上 `units imon = int_units`，不补；
  目标 `grp (dprod I (λi. units imon))` 的 form 是 `grp (dprod I (λi. int_units))`（selector Simpset 在 λ 之下也改写），这个 form 对不上条目；
  所以目标到达时已经写成 `int_units` 的证不出：用户这样写时；用 `simp` 时也是，因为命令把等式也登记成用户的 `[simp]` 规则，simp 先把目标改写了。
  照没改写的样子交给方法 `concept_fact` 时证得出（搜索先照写出来的样子用规则；评审者说这样也证不出，不对）
  【concept B1 2026-12-04 跑过三种写法，`ai-artifacts/concept_B_prototype/port/binder_probe/Binder_Probe.thy`，不提交】。
  要做的【concept B2 2026-12-04 定，照作者"有简单有效的补法就补"；他同一天 14:04:40 UTC 问「第一点有办法补吗？会难吗？对性能的代价高吗？」，答了他，他没有异议；
  两个 Opus agent 与 concept B1 各自读代码，结论一致，报告在 `ai-artifacts/concept_completion_under_binders_2026-12-04/`，不提交；都没有跑】：
  找"左边出现在哪"时不再跳过 λ 之下的出现，各带着它外面的 λ；合一时把出现与左边都套上这些 λ，等式的变量提到被绑定的变量之上（于是实例可以随下标变）；
  带条件的等式，条件照旧放在前面，只是对它提到的被绑定变量取全称（`⋀i. concept (zmod (?n i))`）。别的不变：化成 form 仍由 selector Simpset 做，结论没变就不存。
  这条前提正是包自己在那里改写目标的条件：外面的常量没有 congruence rule 在 selector Simpset 里时，包在 λ 之下只在条件对任意的 `i` 成立时才改写；
  条件只在下标集里成立的目标不被改写，原来的条目照样对得上。不复用 Isabelle 的 `subst`（一次一处、用更贵的合一、不让 simplifier 决定改不改写）。
  代价只在补全的那三个时刻；改动约 15 到 20 行，在找出现与合一的两个函数里。
  做了之后仍然够不着的【作者 2026-12-04 14:28:48 UTC 对这一种：「接受」】：左边在 `∀i∈I`、`∃i∈I`、`image`、求和、求积这些常量的函数体里
  （它们的 congruence rule 在 selector Simpset 里，改写目标时用得上 `i ∈ I`），而等式的条件只在 `I` 里成立：目标被改写了，
  补出来的条目带的前提是"对每个 `i`"，太强，用不上；要做对得让补全知道那一处 simplifier 假设了什么，要专门设计。不是 pattern 的出现也够不着（照今天跳过）。
  库后来为自己的常量声明的 `[cong]` 规则进不到 selector Simpset（它里面的 congruence rule 是包加载时从 Main 取的）：
  他 2026-12-04 14:04:40 UTC：「第二点我觉得可接受」。在这样的常量之下，条件只在下标集里成立的等式照上面说的不改写、不补。
- E 区别的种类的副本（`simp`、`intro`、`elim`、`dest`、`iff`）在等式出现之前做的，不重做。这是 E 区的事，作者在它的会话里定了（2026-12-02 02:26:42 UTC「支持不重判」）。
作者 2026-12-03 08:18:38 UTC 对第二至第五条各说了「接受」，并说要一个 Opus agent 核过"这些都合理，且没有简单的有效的补充方式"，「若确定如此，我批准」。
核查的结果：第四、五条成立（留着不补）；第二、三条各有一个补法（上面）。这两条他都定了：第二条不做（2026-12-03 09:42:35 UTC），
第三条交 concept E（08:44:40 UTC「第二件让 E 去做吧」），本节上面各自记着【2026-12-05 考古核出此前写成"等他再定"】。
补不到的地方，用户的办法是一行 `lemmas [concept_intro] = units_group[of_concept "monoid int.monoid"]`（`of_concept` 设计了，没有做），或把那条 fact 证出来。

**它动的他的决定**【报告 7.2；前两条 14:22:34 UTC 对他说了】：
- 2026-11-27 04:25 UTC「后来的声明不重做早先 fact 的激活」：第二个例外（2.3）。存下等式时与 theory 开头的那两遍给早先的条目添条目；登记时的那一遍只动正在登记的。
- 2026-11-28 他对 `int_units` 这类例子说的「好的，接受」（实例计划 5.1）：在 intro table 上这个损失没有了。
- 2026-11-20 16:53:37 UTC「赞同」（带一个 concept 前提的 `[concept_intro]` 规则不进激活）：字面仍成立，没有规则进列表，也没有规则用在进来的 fact 上。
  它的一条理由「按 `f` 查表没有匹配上的困难」在 `rewrites` 的左边改写掉 `f ?S` 的地方不成立，那里存的是规则的实例。这一条没有对他说。

**代价**【14:22:34 UTC 对他说了】：表变大（每补一条多存一条，它的结论还照登记的规矩拆开存下）；每声明一个带 `rewrites` 的实例扫一遍 theory 部分，
每次登记多一次查找，parent 的等式不一样的 theory 开头扫一遍；一个补全函数、`Static` 里三个集合、theory 开头多一步。没有 `rewrites` 等式的地方各只多一次查找。
量到的【concept B1 的拷贝，2026-12-03；CPU 时间，各次之间差 10% 到 30%】：每补一条 0.10 到 0.15 毫秒；交来一条等式而没有可补的 0.03 到 0.05 毫秒；
登记时有一条记下而碰不上的等式，量不出差别；theory 的开头只在有等式待补时才花时间，那时等式碰得上的每条条目都重补一次（约 0.12 毫秒一条，结果相同，表不长）。

**没有采纳的**【报告第 5 节】：什么都不做；只在声明等式时补（后声明的规则与并行的 theory 管不到）；搜索从等式的右边倒推一步到左边
（什么都不存，够得着证明里的规则；但要在搜索里用等式，每个目标多查一次，要倒着去试用户随手写的具体的右边如 `UNIV`、`{1, -1}`，连着两条等式时一步不够）；
把这类引理重新声明成向前用（他 13:32:08 UTC 定了继续报错）；激活口子的裁决第 8 节第 4 项的那个一般的机制（现在不做，本设计是它在 `rewrites` 这一栏的部分）。

**要跑才知道的**【报告第 9 节第 1 至 7 处】：跑过的两处：合并时的行为（原型的合并测试跑出条目在合并时增长，照它改了设计，上面"怎样结束"）；
带前提化成 form 消等式的用户前提（原型的 T4、T5：消不掉的不存，消得掉的存，`port/fork_completion/REPORT.md`）。
还没有记下答案的：这种形状有多常见、存多少（HOL-Algebra 的 `rewrites` 改写的都是字段或导出的运算，不是这种形状）；
模式合一对实例做出的左边（报告举的 `group.sub int.group ?H`）够不够；实例的规则补全出来的前提 `concept (monoid.Units int.monoid)` 能不能照字面查到；
simp 会不会把没改写过的左边交给 simproc；后来的、定义了自己常量的 family 成员照哪条导入的规矩（concept E 定）。

---

## 3. 带前提而结论是 concept fact 的 fact

分两种，看前提里有没有 concept 前提（什么算 concept 前提，照作者 2026-11-23 定的，defining-context 计划第 2.2 节）：
- 没有的，如 `P x ⟹ X (f x)`、`⋀i. i ∈ I ⟹ X (G i)`：一条带条件的 concept fact。
- 有的，如 `group ?G ⟹ comm_group (center ?G)`、`Y ?S ⟹ X (g ?S)`：一条规则，由一个结构造另一个结构。
  在 concept 的块里证的每条 `[concept_intro]` lemma（带着前提 `C ?S`）、带宿主前提的导入副本都是这一种。

### 3.1 方向

**两种都处处拆、处处激活**，证明里、theory 里登记、导入、声明实例都一样，与不带前提的 fact 同样对待，也计数。
- 没有 concept 前提的【作者 2026-11-27 04:12 UTC：「对于条件中不带有 concept facts 的 concept facts 我们始终可以安全地拆解与激活」】。
- 有 concept 前提的【作者 2026-11-27 06:04 UTC：「赞同有 concept 前提的 fact 也处处拆、激活；赞同这两处小改」
  「我 04:07 对另一种接受的代价，对这一种也接受」】。它改掉他 2026-11-22 03:57 的线（登记与导入时只进表）。
  会停、不会得出错的定理：登记时只把规则的结论拆一次、激活一次，没有哪一步把规则再用到别的 fact 上。把规则本身往前用是另一回事（3.5）。
- 各处的遍历对带前提的节点一样对待（证明里、内部调用、判断宿主前提、声明 concept、登记、导入、声明实例），带前提的激活结果也做它们的后续工作；
  否则同样两句话先后不同会得出不同的 fact。

**assumption destruction 拆的东西，前提带在定理上，不假设下来**：
- 每一步只读结论，在结论上做匹配、再复合；前提跟在后面带着走【讨论小组的结论；方向是作者 2026-11-26 11:41:57 UTC 的：
  「…我们始终只看 the conclusion 呀，直接用 RS 应该一切就都能解决了」】。
- 用的是匹配，不是 `RS` 的合一：合一会把 fact 自己的变量也实例化
  （fact `P ?K ⟹ sub group H ?K` 与规则 `sub group ?a (center ?b) ⟹ group (center ?b)`，`RS` 把 `?K` 换成 `center ?b`）
  【作者 2026-11-29 12:46:38 UTC：「没错是匹配，我只是把 RS 随口用了过来。抱歉是我的表述不准」】。
- 在 theory 里登记（`[concept_intro]` 规则、导入、实例）也带着前提走；那里只固定规则自己的变量（为了 2.2 的第一处收窄），
  实例在隐藏字段字面上是 `True` 时消去 `concept t` 的那一步保留
  【作者 2026-11-28 14:24:38 UTC 直接对 concept B1：「赞同把登记这条路也改成带着前提走，与今天定的那两件一起做。
  所以你现在同一个功能搞了好几个写法？这优雅性评审能通过吗？」；2026-11-29 06:13:05 UTC 对"统一成带在定理上"：「按你建议来」】。
- 算一个 concept 的激活列表也照此做：`declare_activation` 照登记规则的同一套遍历拆每条陈述的定理，前提 `C S` 带着
  【作者 2026-11-29 06:27:26 UTC 直接对 concept B1：「好」】。
  代价（他这一句批的）：一条不提 `S`、而 theory 里已经不带前提地有了的结果成为列表里的一条；这一条是对的，但没有用，每次激活多放一次。
- 规则的前提是 `⋀i. i < n ⟹ kc (F i)` 这类时，条件要在这样的假设之下证：由 condition solver 做，不在这一侧绕
  【作者 2026-11-29 06:13:44 UTC 直接对 concept B1：「反对。此时的问题是我们的 condition solver 的设计有缺陷，应该修复此缺陷而非绕过」】。
  条件计划第 2 节的设计（条件连同起作用的假设作为子目标交给 solver）就是这处修复；
  验收的例子是 concept B1 的 `ai-artifacts/concept_B_prototype/hook/probe_own/` 的 T9。
  它在 concept B1 的工作副本（`68505d2` 加停机的各步）上，证明里与登记时同样是 8 个条目【concept B1 2026-12-02 跑的；提交了的 `68505d2` 本身上没有跑】。
- 前提被假设下来的只有两处，都不是 assumption destruction 在拆带着它们的那条 fact：条目化成它的 selector-normalized form 时（下一条；只假设，不拆）；
  一次消条件里 solver 假设下来的前提（固定进 solver 的上下文并拆开，条件计划第 2 节，作者 2026-11-29 11:34:23 UTC）。
  本会话的读法：他 06:13:44 UTC 反对的是在 concept B1 这一侧就地绕过去；现在做这件事的是 condition solver。

**条目进表前化成它的 form 时，假设它自己的前提**【作者 2026-11-28 13:13 UTC：「赞同，要假设自己的前提」；
13:13:53 UTC：「而且这不就是 simplifier 的默认行为吗？会把前提加入进 the simpset 里」】。
条目进表前要把结论里的结构项用 selector Simpset 化成标准写法；这次化简在"条目自己的前提是 simplifier 手里假设着的前提"的上下文里做，
那些前提同时临时进那一次运行的查找表（函数 `hold_premises`；条件计划 4.3）。
- 例：条目 `P G ?H ⟹ comm_group (sub.group G ?H)`；要化 `sub.group G ?H` 得先知道它是合法的结构，而 `sub.group` 自己的规则说只有 `P G ?H` 成立时才是；
  假设上之后，里面的搜索碰到条件 `P G ?H`，它是一条起作用的假设，被消掉（条件计划第 2 节）。
- 它是对的：条目本来就是"在这些前提之下结论成立"，在同一个前提之下把结论换一种写法，前提仍留在条目上。
- 这里只是在前提之下化简结论，不是拆：前提里的 concept fact 只告诉搜索，什么都不拆。
- 代价，没有专门量：每条被假设的前提放一次、进一次查找表（进查找表的中位数约 0.14 毫秒）；只有带前提、结论会被 selector Simpset 改写的条目付
  【`ai-artifacts/concept_own_premises_design_report_2026-11-28.md`】。

**碰到表里一模一样的条目就挡**，带前提的条目也一样；规则进 theory 时把活做全、结果存全，所以挡了不丢东西（登记被上限截住时与存下的条目过时时除外，2.2、2.3）
【作者 2026-11-27 04:06 UTC：「A：挡，并且登记时全存。可以」】。
激活列表里闸跳过的条不在"存全"之内【他 2026-12-05 13:49:33 UTC：「…若是，我接受」】。
"是不是同一条"按整条命题认：`P ⟹ C t`、`Q ⟹ C t`、`C t` 是三条【讨论小组的结论】。
例：theory 有 `lemma r [concept_intro]: "r0 x ⟹ kc (mk x)"`；证明里 `assume "⋀x. r0 x ⟹ kc (mk x)"` 碰到 `r`，什么都不做，
它要的 `r0 ?x ⟹ grp (kk ?x)` 等已经随 `r` 的登记存在 theory 部分里。

**条目带什么标记**【concept B 的实现，由已定的东西推出，没有另报作者】：
- 不带前提的条目是系统安全；带前提的条目在运行时是不安全（`put_safety` 从 fact 算标记）。
  依据：作者 2026-11-26 11:30:43 UTC「赞同 进表当一条不安全的规则」；搜索计划 2.3：一条条目的前提只是充分的，除非声明时的判断说不是，而运行时没有那个判断。
  例：`assume "⋀i. i ∈ I ⟹ grp (F i)"` 放 `?i ∈ I ⟹ grp (F ?i)` 为不安全，在这个前提之下激活出的也是不安全；`assume "grp G"` 放 `grp G` 为系统安全。
- theory 层：登记时存下的条目带声明时的判断给的标记；concept A1 的那个判断写出来之前，带前提的先记不安全，不带前提的记系统安全（代码里的 `stored_safety`）。
  规则自己那一条留着用户给的标记（2.2）。
- 带前提的不挂 `[intro!]`【作者 2026-11-26 11:40:49 UTC：「[intro!] 可以不加」】。

**拆出的结果里，前提的变量在结论里不出现了的，留着，不丢；各处都不筛**
【作者 2026-11-27 05:05 UTC，对 `?i ∈ I ⟹ group K`：「也是很重要的，只要能证明 I 非空就能得到 `group K`」「我建议不丢弃。这样的条目要留着」；
05:13 UTC：「赞同"各处都不筛"，因为各处必须一样」「可以推翻 前提里的变量在化简后的结论里不出现的那种不进 intro table」】。
- 例：`assume "⋀i. i ∈ I ⟹ sub group (H i) K"` 拆一步得到 `?i ∈ I ⟹ group K`，它进表；搜索用它证 `group K` 时把 `?i ∈ I` 留给用户。
- 被推翻的是搜索计划 2.1 的那一条（例 `P ?a ⟹ lattice int.order`，现在进表）。
- "结论的结构项剥掉截断之后头是 schematic 变量的不进表"是另一条，不变。

接受了的代价【作者 2026-11-27 04:07 UTC：「接受表的大小」「接受构建时间」「接受存下的东西会过时」；06:04 UTC 对有 concept 前提的一种同样接受】：
- theory 部分变大（`concept_concept_premise_activation_discussion_2026-11-27.md` 引的评审模型里，一条登记存全之后从 1 条变成约 87 条或 141 条）；
  每条登记多做一次拆和激活；存下的会过时（2.3）。
- 这些代价都只关于 intro table：登记时的拆不起名字、不挂 `[intro!]`、不作 notation 的来源。真实的库上没有量过，在第一个移植过来的库上量。
- 讨论小组推过、没有人核的一条：目标的写法化简不动、而存的是化简过的写法时，对不上存下的条目。

**已知的限制：倒着搜索时目标成倍展开。不砍，由目标数上限封顶。**
【已签：作者 2026-12-12 09:22:53 UTC 在会话 B3「第 6 组代价全部签收」的第 2 行：两条规则的前提都比结论复杂时目标成倍增加、直到上限；证不出时单独调用 0.3 秒并提示，在 `simp` 里 0.5 秒、不提示；补救是不把这种规则登记给 `concept_fact`】
倒着用一条规则或存下的条目时，concept 前提成为新目标而不是条件，生效距离不涨，`concept_fact_max_leaps` 也不管；
管得住它的是深度上限 `concept_fact_max_search_distance`（默认 100）与一次调用的目标数上限 `concept_fact_goal_limit`（默认 10000，3.2）。
- 通常前提 `C ?S` 在光秃秃的变量上，倒着走的目标越来越小，没有事。
- 出事要两条这样的规则同时对得上一个目标：concept 前提说的项比结论的更大，如 `vv (up (up ?S)) ⟹ vv (up ?S)` 与 `vv (up (dn ?S)) ⟹ vv (up ?S)`。
  目标 `vv (up w)` 每层分出两个不同的目标，直到目标数上限把这次调用停下（那时有 warning 或报错，3.2）。只有一条时不翻倍，走到深度上限为止。
  自然的引理倒着用时目标变小；concept B1 的两套库与各套测试里没有一条这种形状的规则。
- 量到的【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/blowup/Blowup.thy`，一次构建，负载 1 至 4，不提交】：
  - 此前这里举的例子（`X` 的 header 假设 `Y (up (X.base S))`、实例 `xi` 把 `base` 设成 `S`，由它存下这种形状的条目）照原样造不出这种形状：
    实例的 selector 等式带条件 `concept ?x`，对规则的变量证不掉，存下的条目里字段没有被改写，目标对不上，立刻失败。
  - 把那两条规则手写成 `[concept_intro]`：证不出的目标搜到上限才放弃，每个目标约 31 微秒，与上限成正比
    （上限 100 时 2 毫秒，1000 时 25，3000 时 108，默认的 10000 时 312）；用户得到 `Tactic concept_fact gave up after searching 10000 goals (…)`。
  - 证得出的不受影响：需要的 fact 在第 1、3、7 层时 0、1、8 毫秒。
  - `simp` 里碰到这样一个证不出的目标：每次 simp 调用 488 毫秒，目标留着，不出声。
- **不砍，代价照付**【concept B2 2026-12-03 把量到的数与三条路报给作者：照付；倒着搜时不用"前提的结构项严格包含结论的结构项"的条目；
  用循环探测让每个循环在每条分支上只转一圈。他 09:33:28 UTC：「这种砍是安全的吗？会误杀吗？若安全，我赞同」；09:33:45 UTC：「我建议先不用循环检测了」】。
  两种砍法都会丢证得出的目标（前一种丢所有用到这种规则的，后一种丢要转两圈以上的），照他的条件都不取。
  循环探测要用在倒着搜索上，得先改它的核心（它把一段定理用归结合成一条规则，倒着的一步不是定理）；先不做（他的话，上面）。
  这一条此前不算他接受过的代价（他 2026-11-27 接受的是表的大小、构建时间、存下的东西会过时）。

### 3.2 针对 `concept _` 的过程，与搜索上定了的几条

**selector Simpset 里针对 `concept _` 的过程（`concept_condition`）。**
- 作者定过的【2026-11-27 03:20 UTC：「赞同允许条件，不另设 0 的限制」；03:14 UTC：「…simplifier 完美支持 conditional rewriting…我认为至少我们应该允许条件」】：
  它与别的 concept 目标同样处理：跑同一个搜索、用同样的上限；推导留条件时交回带条件的改写 `R₁ ⟹ … ⟹ (concept t ≡ True)`，条件由 simplifier 去证。
  他去掉的"0 的限制"就是"只接受不留条件的推导"。这个决定的代码从来没有做（第 5 节）。
- 起因的例子：`assume "⋀G H. P G H ⟹ W (sub.group G H)"` 激活出的条目停在 `monoid.truncate (sub.group ?G ?H)`，
  因为截断等式的条件 `concept (sub.group ?G ?H)` 只在 `P ?G ?H` 之下成立；目标 `Q (h (sub.monoid G H))` 对不上它。
- **带条件的改写不做，这个过程只在搜索不留条件时交回 `concept t ≡ True`**
  【已定：作者 2026-12-03 04:44:35 UTC：「concept_condition/concept_fact simproc 现在是不产出 conditional rewriting 的对吗？若是，我认为没问题」；
  此前 03:24:44 UTC：「我记得我们当时讨论过 concept_condition/concept_fact 这个 simproc 是不会留下条件的呀？」。
  代码是这样：两处登记用同一个函数，只调要求不留条件的搜索，证出就交回 `… ≡ True`（`concept_fact.ML` 的 `fact_proc`；
  提交了的代码、新类型层上的搜索、移植三份都核过）】。用户的 simpset 里 concept_fact 的 simproc 同样（条件计划 4.6）。
  字面上这就是他 03:20 去掉的那条限制。理由：他要的东西现在由消条件做到，并且做得更多。
  条目在自己的前提之下化成 selector-normalized form（3.1），里面的搜索把 `P ?G ?H` 这样的条件当场消掉，用的是系统的 simplifier 连同起作用的假设（条件计划第 2 节、4.2）；
  带条件的改写则把条件交给 selector Simpset 自己证，它从空的 simpset 起建，实例的普通 `if` 条件如 `closed` 它证不出。
- 带条件的改写多得出的只有一种【concept B1 2026-11-29 11:58 UTC；由两件实测的事推出，这个例子本身没有跑】：推导留下的条件带一个规则留下的变量。
  例：规则 `bar_at: x ∈ mon.carrier G ⟹ grp G ⟹ cgrp (bar G)` 留下 `?x ∈ mon.carrier G`；simplifier 手里假设着 `a ∈ mon.carrier G` 时，
  它证一条带条件的改写的条件会实例化 `?x`，消条件不实例化变量。
  照"实例化规则留下的变量"的设计（条件计划第 8 节第 3 项；已提交，`contrib/concept` `68505d2`）这一种也得到：实例化用的项可以来自 simplifier 手里假设着的前提，
  而且每个调用点都得到，不必为此另做带条件的改写。这个例子在提交了的代码上本会话没有跑。
  对提交过的代码没有损失（它从没有带条件的改写）。
- `concept_instance` 判断宿主前提的那一步仍要不留条件的推导（`search_unconditional`）。

搜索上定了的（搜索归 concept A1。搜索计划自 2026-11-26 冻结，它现行的计划是 `CONCEPT_FACT_CACHE_PLAN.md`，这几条在它的第 2 节与 9.8 里也记着）：
- 生效距离最小是 0 时也取"或"；有不留条件的方案就提前结束、只取它；队列里不留条件的分支优先
  【作者 2026-11-27 03:34 UTC：「赞同 距离 0 也取或，但如果有无条件的 solution 那么可以 early cut，于是在优先队列中，无条件会更优先一点」】。
- 不安全的规则继续加 1【作者 2026-11-27 06:04 UTC：「然后按这个方案来，我就不反对继续惩罚 unsafe rule 了」；"这个方案"是走一步时消掉规则的条件】。
  依据：去掉之后，一条只是充分的 `[concept_intro]` 规则在目标自己的 concept 上单独胜出，挤掉低一层的正确路线
  （报告 `ai-artifacts/concept_unsafe_penalty_discussion_2026-11-27.md` 3.1，例 `comm_ring (zmod 4)`）。`[concept_intro!]` 因此照旧有用。
- **数用户规则的上限 `concept_fact_user_limit` 整个删除**
  【作者 2026-11-30 02:22:02 UTC 在 concept A1 的会话里：「按你建议来吧，交给你自决了。但如果要取消的话，要完全删除，而非设置了之后报错」；concept A1 定为取消】。
  他此前定的"生效距离 0 上收集并列解法时，不受用户规则上限打断"（2026-11-29 11:01:55 UTC）因此不再有对象：打断收集的只剩目标数的上限。
- **一次调用的工作量由目标数的两个上限管**【方向，作者 2026-11-29 11:19:19 UTC：「先设计这个上限（代码评审一结束就起设计小组）」；
  各项，2026-11-30 02:22:02、02:46:43、02:57:12 UTC 在 concept A1 的会话里；设计、文案与实测在 `CONCEPT_FACT_CACHE_PLAN.md` 9.8，要点在条件计划 4.5】。
  - `concept_fact_goal_limit`（默认 10000）管整次调用，`concept_fact_condition_solver_goal_limit`（默认 1000）管一次消条件。
  - 整次调用到了上限：已有走完的方案就交回它，并发 warning 说收集并列的解法被打断、结果可能不是最弱的；没有方案就失败并报告。
    生效距离 0 上的收集被打断时同样发这句 warning。
  - 深度上限仍是 100：它让一条走不通的分支自己死掉、搜索转去别处
    【concept A1 实测，`ai-artifacts/concept_A_prototype/depth_probe/depth_probe.out`：一条绕圈的无条件规则在深度上限处死掉，搜索随后找到带条件的解法】。
  - 它要拦的一种【concept A1 实测，`ai-artifacts/concept_A_prototype/never_cut_probe/never_cut_probe.out`】：
    一个目标上有两条以上标了 `!`、留条件、各自造出新目标且永不闭合的规则时，工作量每多两层四倍
    （深度上限 6 / 10 / 14 / 18 时展开 127 / 2047 / 32767 / 524287 个目标）。
- **任何目标，只要它的第一个解法留了条件，就把打平的解法也记下；顶层与里面的目标一条规矩**
  【作者 2026-11-29 11:21:17 UTC，对这条建议：「赞同你的建议」】。
  内核里"第一个解法的生效距离大于 0"换成"第一个解法留了条件"。它取代他 2026-11-21 02:23 定的"第一个解法生效距离是 0 的目标不记别的解法"。
  例：`A` 在距离 0 上有两条 `!` 规则，条件 `c₁`、`c₂`；`B` 由一条不安全的规则证，条件 `c₃`；此前交回 `c₁ ∧ c₃`，现在是 `(c₁ ∨ c₂) ∧ c₃`。
  代价：方案数更容易到 `concept_fact_max_solution_number`；显示 n 个解法时建证明要走至多 2^(n-1) 遍。
- 队列的次序不改【作者 2026-11-30 02:57:12 UTC，对"深度上限保持 100；队列次序不变"：「按你建议来」】：按（生效距离、留条件的规则数、用过的规则数、进队先后）取，同一档之内一层一层走。
  生效距离 0 的一档要先走完才能交出距离 1 的解法：这出自结果的定义（搜索计划 4.2，取生效距离最小的解法），不是次序造成的。
  把"用过的规则数"提到"留条件的规则数"前面会破坏内核的不变式"一个目标的第一个解法就是最经济的"。

### 3.3 没有定的

1. （已定，3.2：`concept_condition` 不做带条件的改写，作者 2026-12-03 04:44:35 UTC。）
   它从 simproc 换成 selector Simpset 的 solver【作者 2026-12-03 05:44:26 UTC：「我跟 B1 都倾向于 solver」】：条件计划第 8 节第 6 项。
2. （不再有对象：它只在第 1 项定为仍做带条件的改写时才有。selector Simpset 证不了是"或"的条件，带条件的改写在那里会不出声地用不上。）
3. （了结了，没有丢东西。）视图被整块填成别的结构时，如 `assume "⋀K. P K ⟹ Z (z K)"`：
   为规则本身存下的条目里，变量之下的字段选择没有被改写，因为 `concept ?K` 对变量证不掉（关于 `?K` 的只有 `P ?K ⟹ group ?K`，结构项是 schematic 变量，不进表）。
   取消 record extension 之后跑过【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/item34/Item34.thy`，不提交】：
   `assume "⋀K. pz K ⟹ zc (zi.zc K)"`、extraction rule `pz K ⟹ group K`、手上 `pz L`，则 `group L`、`zc (zi.zc L)`、照写出来的样子的 `group (zc.base (zi.zc L))`
   都由 `concept_fact` 与 `simp` 证出；`pz M` 是目标的前提时同样；selector Simpset 在那里把 `zc.base (zi.zc L)` 改写成 `L`。
   它没有找到因此丢掉的目标：照字段选择写的目标字面上对得上那条条目，具体的结构上 `concept` 一证掉字段选择就被改写。
4. **被 `concept_extraction_limit` 截住的登记，在证明里补不回来**（2.2、3.1 的"挡"）：**方向定了，要补；第一阶段做了、提交了；第二阶段（激活列表）没有做。**
   - **现在的状态**：第一阶段（声明被拦下的工作，不含激活列表）已提交，`contrib/concept` `9ca7614`（2026-12-07，concept B1；已推送）。
     做成什么、测试与数在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节、5.4、第 8 节末与第 11 节。还留着的：
     - 激活列表里被拦下的工作（第二阶段）。它的设计要管到的一种形状（2026-12-07 的核查，`CONCEPT_ITEM_RULES_PLAN.md` 第 14 节第 2 项末条）：
       声明处被拦下的是一条就在实例项本身上的激活结果的"再往下的工作"，而那条有了 item rule、激活时被跳过，于是实例的 concept 的带别的前提的条哪里都做不出来；
     - 带变量的条目只在证明里碰得到；内部调用、simp 的处理器、判断宿主前提不收存下的工作；
     - 做过的一份工作不因后来添的规则重做；每个证明各把存下的工作接一遍；
     - 节点自己的一步顶替存下的工作时，那一步照节点自己的大小放行；新节点之下的产物可能再数一次（两处是代码上的事，concept B1 与 concept B2 认了，写在提交说明里）；
     - 不存链，接着做时循环探测从头起，一个循环可能多转一圈（作者接受了，下面第 5 项里同一类的那一条）。
   - 设计【2026-12-04】：一个 Opus 小组的定稿（三份设计、各一份攻击、一个定稿者；`ai-artifacts/concept_stopped_work_theory_level_design_2026-12-03/final.md`，
     不提交），concept B1 对着落地的代码评判为"接受，带八处改动"（同一目录的 `judgement_B1.md`）。
     做法一句话：声明被上限拦下时，被拦下的工作存进 theory（theory 部分的数据里多一个字段，由写 theory 部分的那一个函数写），记在它所属的条目名下，不存上限的值；
     以后一条交给包的 fact、或更晚的一个声明（补全的那几遍在内）碰到这样的条目时把它接过来，用证明里现成的代码接着做；证明里补出来的留在证明里，声明补出来的写回 theory。
     分两段做：先是声明被拦下的工作，后是被拦下的激活列表（那一半是新机制，没证实的说法大多在那里）。
   - 今天的丢失跑出来了【concept B1 2026-12-04，`ai-artifacts/concept_B_prototype/port/stopped_probe/`，不提交】：在上限 1 之下声明的 concept 的列表是空的，
     在上限 2 之下声明的 fact 只存下它自己；import 它的 theory 里把这条 fact 再交给包，上限 300 与 100000 之下都补不出该有的那条。
   - 第一段（声明被拦下的工作，不含激活列表）做成了测量用的拷贝并量了【concept B1 2026-12-04，`ai-artifacts/concept_B_prototype/port/stopped/REPORT.md`，不提交】：
     - 工作有尽头时补得回来：在低的上限下声明、在上限 300 之下把这条 fact 再陈述一次，theory 部分与在 300 之下从头声明的相同（48 行都相同，
       三个真实 theory 的版本也相同）；证明里在 300 之下把这条定理交给包也拿得全。今天的代码在其中 13 行（theory 层）与 23 行（证明里）缺命题。
     - 没有东西被拦下时没有代价：十三组测试开关前后 45 个输出文件相同；在变量上交 fact 0.997 至 1.013 倍；合并 theory 0.99 至 1.013 倍。
     - 例子库在默认上限下什么都不存；只有标得不好的那个库的声明会被拦下（13 个里 11 个，685 份工作），那里存下的工作一份也没有被接着做
       （再陈述时计数先被这条 fact 自己的第一段用完）。
     - "只在上限调高后才接着做"的数：一份没有尽头的工作，证明在库自己的上限 300 之下碰到它时，照这条规矩计 1、什么都不做，与今天一样；
       不要这条规矩则计 302、约是今天交一次 fact 的 6700 倍（0.126 毫秒变约 0.85 秒），每个这样的证明都印那句撞上限的话，
       每个更晚碰到它的声明也各做 302、往 theory 里再放 100 条无尽的链上的命题。有尽头的工作，不要这条规矩时当场补完（计 4），要这条规矩时调高上限之后才补。
     - trace 的那句草稿每碰到一条条目说一次：三种情形各 1 次，第四种 101 次；复数的那一句没有印出过。要不要改成一次遍历里每份工作只说一次，是他的事。
     - 设计要知道的【报告第 9 节】：带变量的 fact 的工作在 theory 层从不被接着做（声明的私有上下文把变量固定了，再陈述碰不到条目），只有证明各自接着做；
       留在一条 fact 自己第一段里的工作是多余的（之后本来就重做那一段）；同一个证明里把同一条 fact 再交一次，现在每次都遍历一遍，是今天 0.02 毫秒的 6.8 至 21 倍
       （这是"不印那句话"的代价）；更晚的声明碰到带约 100 个名字的一份工作时是今天 0.22 毫秒的 10 倍。
     - 没有量：激活列表的那一段；删除时把名字从存下的工作里拿掉；一次登记的几遍补全把同一份工作各起一次。
   - **他定了的是机制：从记下的中断点接着做**（11-22 10:02、11-24 03:21:54 的 frontier；11-30 15:48:29 批的就是 15:46:57 讲给他的那一种：
     "后来的一条 fact 用它自己的计数，可以做完早先一条 fact 留下的工作，不必等调大上限"；同一条 fact 再陈述时，同样的上限下什么都不做，调高上限后重做：11-22 13:21:05）。
     11-30 讲给他的例子里，证明里写 `have "X zx"`（库里被截住的那条声明本身）也用自己的计数接着做；11-22 那一句说的是同一个证明里的 `note z2 = z`。
     2026-12-05 07:51:00 UTC 他又说「我很早之前不是说过一种类似断点续传的思路吗？在中断点上继续啊」。
   - **不加条件**（设计小组 `final.md` 的 O1 不取）：后来的 fact 与更晚的声明碰到存着的工作，用自己的计数接着做，不看当前上限是否高于工作被拦下时的上限。
     O1 偏离他批的机制，他 2026-12-05 10:10:12 UTC 也说「此时不加条件是最自然的。要加条件的话，反而需要特殊处理直接声明和间接接触对吗？」。
     接受的代价：证明里接着做出来的只留在那个证明里，所以一份没有尽头的工作，每个碰到它的证明都从同一个中断点再做到自己的上限（上面的数：上限 300 下约 0.85 秒）；
     他 10:11:22、10:13:18 UTC 因此要量"一个合理的扩散一般是多少步"，也许调低 300（结束计划第 4 节）。
     量过【concept B1 2026-12-05，`ai-artifacts/concept_B_prototype/port/stopped_probe2/REPORT.md`，builds 1520 至 1522】：再陈述 P 时，
     工作停在 P 自己那一段里的（P 自己的实例项拆开、在拆出的东西上用 extraction rule），各种做法（今天的代码也是）都重做到新的计数；
     停在 P 的激活之下的（P 是那条声明本身），只有不加条件时接着做（计 4，一样不缺），加 O1 时要调高上限，今天的代码在任何上限下都不做。
     量出的两处毛病，concept B2 与 concept B1 修，不改他看得到的规矩：
     - 不加条件时，可能在什么都不缺的时候印撞上限的那一行（P 自己那一段重做时用光了计数，存着的那份工作还记着能接着做，开不了头）。
     - 存着的工作被别的路做完之后仍然存着，之后在更高的上限下再做一遍（计 8，对 6）。
     没有量：真正的 Isar `have P [extract_concepts]`（用的是 ML 里的 `extract_concepts`）；带变量的 fact；列表。
   - 新的一句 trace 文字批了（单数、复数各一句；一次拆 fact 最多印一次）【作者 2026-12-07 02:28:16 UTC 在会话 concept B1 里「批准」】；
     逐字的文案在 `CONCEPT_B_FACT_PLAN.md` 10.1 的 T6。
   - concept B2 定了的：那句撞上限的 warning 只在遍历真的到了上限的新地方印（声明或交 fact 时接着做列表的工作而又被拦下；concept 的块开头接着做而又被拦下），
     证明的上限不高于声明的上限、只是碰到了不许接着做的工作时不印（那时这句话不成立，而且每个交这种 fact 的证明都会印一遍）。
     同一步、同一条命题的两份存下的工作在 theory 里算一份。`[concept_intro del]` 把真的离开 theory 的条目的名字从存下的工作里拿掉（`9ca7614` 做了）。
   - 作者的决定：把证明里现成的那套机制接到 theory 层
     【2026-11-30 15:27:38 UTC：「我记得这个我们之前讨论过，而且我当时的意见是会记录每个 concept facts 展开的深度，这样在 concept_extraction_limit 改变后就能继续展开了，对吗？」；
     15:48:29 UTC：「好的，赞同交给 concept B1 把这套机制接到 theory 层。这应该是很自然的对吗？」】。
     那套机制是他 2026-11-22 10:02 提的（记下 frontier，再碰到时从 frontier 接着做），现在是"被上限拦下的工作记在条目名下、后来的 fact 碰到条目时接着做"
     （`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 10 节 4A.4、4A.5）。它没有管到 theory 层，是因为他定它的同一天 theory 层不设上限；
     2026-11-29 theory 层加了上限之后，那里被拦下的工作是丢掉的（那份文件第 4 节）。
   - concept B2 对他说的读法（不是设计）：被截住的声明把被拦下的工作随条目存进 theory；之后一条交给 assumption destruction 的 fact 碰到这样的条目时接着做，
     用它自己的计数。证明里补出来的只在那个证明里；theory 里后来的声明补出来的存进 theory。搜索时不补；只调高上限而没有 fact 碰到条目时也不补。
     `auto_concept_extraction` 默认关（他 2026-11-30 15:16:15 UTC 定的）之后，手写的 Isar 里普通的 `have` 不触发它。
     证明里补出来的不写回 theory，所以每个碰到那条条目的证明各补一次。
   - 【2026-11-30 concept B1 的说明，已由上面"现在的状态"与"设计"取代：第一阶段做了；带变量的条目只在证明里碰得到】concept B1 接下时说明了哪里简单、哪里要设计：
     - 简单的：theory 里不带变量的条目（常量上的 fact、实例）。被拦下的工作是封闭的定理，证明里的 fact 靠一模一样的命题碰到它，和现在一样。
     - 要设计的：带变量的条目（一条规则给出的），被拦下的工作要在碰到它的那个实例上接着做；合并两个 theory 时两边的记录怎样并；
       有了循环探测之后一项被拦下的工作存什么（它的链、被扣的规则）；补出来的东西放在哪里；声明时被上限停下的激活列表（它也是存下来的东西）。
     - 什么时候做：随停机方案的真实实现一起，不在它眼下那一批里。它把代价报给他。
     - 存下的条目过时（下面）：它目前看不在这套机制之内，设计时再看。
   下面是这个问题本身，与决定之前摆过的两种做法。
   方案评审 2026-11-29 找到（报告 `ai-artifacts/concept_entry_plan_review_2026-11-29.md` 的 C1，不提交）；13:28 UTC 对他说了，他 2026-11-30 12:32:28 UTC：「请讲一下」。
   - 它是两条决定合起来的后果：碰到一模一样的条目就挡、登记时全存（2026-11-27）；theory 层的登记也受上限管（2026-11-29）。
   - 登记被截住时只存下截住之前的条目。证明里写出同一条 fact，它被存下的条目挡住，不再激活；
     于是存下的条目的激活结果本该有的后续工作（接着拆它的结构项、补充激活）在证明里不做，证明里的上限调多高都一样【裁判从代码读出，没有跑】。
   - 证明里照样拿得到的：直接陈述的那条 fact 自己的结构项仍被拆一次（照证明里的上限），关系 fact 从不被挡。
     一条表里没有的 concept fact，用户证出来并交给包（标 `[extract_concepts]`，或选项开着），照常进表、激活；被挡的只是表里已经存着的那些条目自己。
     所以它与撞上限的提示里 `prove the ones you need with the attribute extract_concepts` 那句话（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 7 节）不矛盾。
   - 补救只有在那条声明之前调高上限，对库就是重建库；warning 只在建库时印一次，库的使用者看不到。
   - 存下的条目过时（2.3）是"挡了会丢东西"的第二种情形：存着的 `comm_monoid int.monoid` 挡住证明里的同一条 fact，`group int_units` 在那里也出不来。
   - 决定之前摆过的两种做法（裁判与 concept B2 当时建议第一种；他选的是把 frontier 的机制接过来，比第二种更近他原来的意思）：
     - 接受并写明，作为一条规矩"一个声明存下的东西，按声明处的上限定死"（激活列表已经是这样）。
     - 被截的登记的条目记着截住时的上限，证明里上限更高时不算挡。代价：存下的条目多一个字段、合并两个 theory 时多一条规矩，碰到这种条目又调高了上限的证明整段重做。
   - 裁判否掉的：给被截的登记的条目一个"不挡"的布尔标记（以后每个证明在同样的上限下重做同样的工作、再 warning 一次）。
5. **要作者确认**：concept B2 2026-12-02、12-03 定的几项，他没有答之前是本会话的决定：
   - "让搜索知道一条 fact"与"把它拆开"不分成两个入口（3.5"两个小组答了的"）。没有按时间量过。
   - 规则声明得晚时循环可能多转一圈：接受（3.5"结果随声明的次序变不变"）。2026-12-03 07:59:45 UTC 告诉他这一条改成"等测量"。
     同一类的另一处他接受了：theory 里存下的被拦下的工作接着做时循环探测从头起，一个循环可能多转一圈
     【作者 2026-12-07 02:27:29 UTC 在会话 concept B1 里「接受」；`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 5.4】。规则声明得晚的这一条仍等测量。
   - concept 的不带前提的 header 假设的结论不自动成为手上的 fact（条件计划第 8 节第 1 项）：**他确认了**（2026-12-03 07:59:15 UTC「好」）。
     他定了的是另一半：包给满足三个条件的 header 假设加一条 simp 规则（3.6）。
   - （不在此列：包不另存结论是关系的定理（3.6）。他 2026-12-03 06:58:25 UTC 同意：「好，赞同」。）
   - （了结了：倒着搜索时目标成倍展开。concept B1 量了，2026-12-03 报给他，不砍，代价照付；3.1 末。）
   - （不在此列：flex mode 下包不另外替用户登记别的东西（3.6）。他 2026-12-03 06:55:21 UTC 交本会话定：「你自决」；concept B2 定：保持。）
   - （不在此列：3.6 的检查的细则里问过他的三点。他 2026-12-03 05:42:59 UTC 把它们交给本会话定：「这个请你自决。我的原则很早以前就讲得很清楚了。」
     三点是：两个模式下都报错的范围；"第一个前提没有的项"怎样算，量词之下的子项在内；两个 attribute 同写时照样报。
     检查的其余判法是 concept B2 的设计，没有逐条经他批（3.6"检查"）；其中"结论只有三种"就是上面"包不另存"那一条，不在这次委托里。）
   - （不在此列：3.6 文案里的两处措辞。查出不止一个项时的复数句，他 2026-12-03 02:49:29 UTC 交给本会话想清楚：
     「请你自己好好想清楚！别给我制造思维负担好吗！」。方括号之外不加反引号，是本会话在他 01:45:54 UTC「中括号要加，反引号可加也可不加」之内取的。）

### 3.4 结论头上的 `⟶` 与有界量词：用带多个前提的 extraction rule 打开

**本质**：`⟶`、`∀i∈I` 不写死在代码里，各由一条 extraction rule 打开；规则多出来的前提留在拆出的结果上
【作者 2026-11-27 04:48 UTC：「我们需要一个通用的机制，你觉得这里适合一个 concept extraction rule `∀i∈I. P i ==> ⋀i. i ∈ I ⟹ P i` 吗？」；
他 05:05 UTC 接受了 concept B 列的第 1、2、4 条代价，05:13 UTC 对第 3 条（施工的先后）：「可接受」】。

extraction rule 的形状（改掉 defining-context 计划第 4 节"恰好一个前提"与表里末一种拒绝）：
- 第一个前提是拿来匹配进来的命题的那一个，按它用 Net 匹配。
- 后面可以再有前提；它们原样留在拆出的结果上，结果因此是一条带前提的 fact。
- 结论里的变量要出现在某一个前提里，不限于第一个。结论的头是变量时，仍须出现在第一个前提里。
- 两个以上前提不报错；没有前提报错
  【作者 2026-11-27 05:05 UTC：「接受这改了你 2026-11-21 批的形状，和报错文案里 "must have exactly one premise" 那一组：两个以上前提不再报错，没有前提仍报」】。
- 结论不是 HOL 命题的规则，声明时拒绝
  【作者 2026-11-27 08:31 UTC 直接对 concept B1：「check_extraction 可以直接拒绝结论不是 HOL 命题的规则，文案你来拟」】。
  这样"每条 extraction rule 的结论都是 HOL 命题"由构造保证。
- `[concept_extraction]` 只在 theory 里登记规则；在证明里写它报错 "Cannot declare a concept_extraction rule inside a proof context"。

怎样用：
- 用一条 extraction rule 时，规则的 schematic 变量的编号与 fact 的错开（`elim_first` 先把规则的编号抬到 fact 的最大编号之上再匹配）
  【作者 2026-11-27 05:13 UTC：「注意作用 extraction rule 的时候要设置 the schematic index，防止 schematic variables 重叠」】。
- extraction rule 的每个产物都留着，不管它是不是 concept fact（"规则的结论以它自己的变量为头时，产物不是 concept fact 就丢掉"的旧规矩去掉）
  【作者 2026-11-28 08:16:12 UTC 直接对 concept B1：「1. 去掉这条规则后依旧能保持停机吗？run an Opus agent (team) to verify，若通过，我接受」；
  评审的裁判判通过，报告 `ai-artifacts/concept_extraction_product_termination_review_2026-11-28.md`】。
  例：`assume "∀i∈I. ∀j∈J. grp (F3 i j)"` 与 `assume "∀i∈I. sub cgrp K (F4 i)"` 因此拆得出。
  验证时的一句提醒：会停不等于很快停，很久才做完的有限工作现在有更多规则集够得着（它由 `concept_extraction_limit` 管）。
- 两条规则由 `Concept.thy` 声明：HOL 的 `bspec`（`∀x∈?A. ?P x ⟹ ?x ∈ ?A ⟹ ?P ?x`）与 `mp`（`?P ⟶ ?Q ⟹ ?P ⟹ ?Q`）。
  `∀i<n. P i`、`∀i≤n. P i` 在 HOL 里是 `∀i. i < n ⟶ P i` 的写法，`∀` 打开之后由 `mp` 接着拆。用户自己的有界量词（如 `list_all`）由用户再声明一条。
- 例：`assume "∀i∈I. group (G i)"`。命题 `Ball I (λi. group (G i))` 对上 `bspec` 的第一个前提，
  结果是 `?i ∈ I ⟹ group (G ?i)`：一条没有 concept 前提的带前提的 fact，照 3.1 拆、激活。
- `bspec`、`mp` 的一步算一层，计入每条 fact 的上限（`concept_extraction_limit`）；`∧`、`∀` 仍写死在代码里，不算一层、不计数【作者 05:05 UTC：「2. 接受」】。
- 钩子上的便宜判断（1.2）：`⟶`、`Ball` 开头的命题都对得上规则，所以在项上把规则的结论代出来再往里看（深到 10 层，按 β-η 范式读），不做推理；
  否则证明里每条蕴含式都进遍历【作者 05:05 UTC：「4. 接受」；按 β-η 范式读是 2026-11-28 09:24:04 UTC：「便宜判断的那一个词的修补可以并入」】。
- 怎样停：在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md`（上限与循环探测；"一条链上只许变大一次"的检查 2026-11-29 去掉了；设计归 concept B1）。
- notation 一侧不用 extraction rule：它没有在项上拆的那一遍，notation 只来自用户写的标记
  （`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 第 1 节，作者 2026-11-27；会话 concept D 2026-12-02 确认）。

**拒绝的文案**【作者 2026-11-28 09:15:34 UTC 直接对 concept B1，对整套：「1. 批准」】。
规则本身不印，写 `your rule`【作者 08:26:23 UTC：「建议别把 the rule 全都答应出来，可能会很长」；用在哪些句子上，09:14:37 UTC：「交给你自决了」】。
这九句取代 `CONCEPT_B_FACT_PLAN.md` 10.1 里 `[concept_extraction]` 的各组文案。
下面是规则恰好一个前提时的各句。两个以上前提时：讲被匹配的那个前提的句子（第 4 至 7 句）里 `premise` 换成 `first premise`；
第 8 句里 `in the premise` 换成 `in the premises`。
1. `A concept_extraction rule must have at least one premise`
2. `A concept_extraction rule cannot have a conclusion that is not a proposition of HOL: "?x ≡ ?y"`
3. `A concept_extraction rule cannot have a conjunction as its conclusion. Split your rule into one rule for each conjunct`
4. `A concept_extraction rule cannot have a concept fact as its premise`
   原先后面还有半句 `The "grp ?G" in your rule is taken apart by concept instances`，删掉了
   【作者 2026-11-28 09:15:34 UTC：「…我还是看不懂你想说什么」；2026-12-03 01:45:54 UTC，对 concept B2"先把后半句删掉、只留前半句"的建议：「按你建议来」】。
   提交了的代码里还印着那半句，由 concept B1 删。
   向前用规则（3.5）做出来时这一句整个不再印：那时第一个前提是 concept fact 的引理要么被接受，要么得到 3.6"文案草稿"里的句子。
5. `A concept_extraction rule cannot have a conjunction as its premise. The "A ∧ B" in your rule is split before any concept_extraction rule is tried`
   （全称量词的一句同此，写 `a universal quantification`。）
6. `A concept_extraction rule cannot have a premise that fits any proposition. The ?P in your rule must not be a variable`
7. `A concept_extraction rule cannot have a premise that applies a variable to a term. The ?f in your rule must not be applied to "?g x"`
8. `A concept_extraction rule cannot have a conclusion containing a variable unconstrained in the premise: ?K`；
   多个变量时 `… containing variables unconstrained in the premise: ?K and ?L`。
9. 只在两个以上前提时：`A concept_extraction rule cannot have a conclusion starting with a variable unconstrained in the first premise: ?D`

`[concept_intro]` 的两句（它们取代 `CONCEPT_B_FACT_PLAN.md` 10.1 里那两句的措辞）：
- `A concept_intro rule cannot have a conclusion that is not a concept fact. The conclusion of your rule must have the form "concept_predicate structure"`
- `A concept_intro rule cannot have a conclusion about an arbitrary "grp" structure. The ?S in your "grp ?S" must not be a variable`

**向前用规则（3.5）做出来时要的三句**【出自小组的报告 `ai-artifacts/concept_forward_rule_shape_2026-12-01/report.md` 1.6】。
其中两句现在是 3.6"文案草稿"里的句子，照那里的为准，他批过：
- 取代上面第 4 句的那一句（第一个前提是 concept fact、结论是结构项头上是常量的 concept fact 的引理）：这种引理现在照两个模式；
  那一遍查出东西时（`center_comm` 的 `center ?G`）用 3.6 查出东西时的那一句，查不出时（`C ?S ⟹ D (C.q ?S)`）用 3.6 说形状的那一句。
- 结论是 concept fact、说的是第一个前提里没有的结构变量时印的那一句：两个模式下都报错，3.6 给它加了一句出路。
留在这里的一句是草稿，没有批，由 concept B1 做向前用规则时报给作者，可能改字。
它是 `[concept_intro]` 第二句的另一种样子，只在 theory 里、而且 `[concept_extraction]` 收得下同一条定理时印
（例 `pg: group (prod ?G ?H) ⟹ group ?G`，把一个构造拆开的。恰好是 `C ?S ⟹ D ?S` 的引理与 `fdc` 那一类两个 attribute 都收、做同一件事，不会得到它；
`fdc` 原是这句草稿的例子，作者 2026-12-06 13:03:39 UTC 定它两个 attribute 都收）。
要用户去标的 attribute 带方括号，照他对 3.6 的句子说的（2026-12-03 01:45:54 UTC「中括号要加」）：

`A concept_intro rule cannot have a conclusion about an arbitrary "group" structure. Please declare your rule [concept_extraction] to apply it to each fact that matches "group (prod ?G ?H)"`

（草稿的 `Please` 照作者 2026-12-05 05:18:55 UTC 定的规则"叫用户去做什么的那句以 Please 开头"补的，公共文件第 10 节。）

### 3.5 向前用规则

**本质**：一条关于 concept fact 的引理，倒着搜索用不了它（它的结论没有给搜索留下可查的键），包就在每一条它对得上的 concept fact 出现时向前用一步，
把结论加进来，再照常往下拆。例 `pg: group (prod ?G ?H) ⟹ group ?G`。倒着用得了的引理（`center_comm: grp G ⟹ cgrp (center G)`）该作 `[concept_intro]`，不向前用；
用户在 flex mode 下硬给它标 `[concept_extraction]` 时是报警、照他标的向前用（3.6）。

**原则：一般情况下后向优先，前向要有充分的理由**【作者 2026-12-05 06:09:41 UTC，在会话 concept B2 里，定下 `fdc` 这类引理走后向之后：
「大多数时候能后向作用一般是比前向作用要好的。当然可能会有特例，但这些特例一定会有充分的理由」】。
一般情况下，一样东西能在目标处由搜索用（后向），就优先后向，不在 fact 出现时向前做；前向也有用得对的时候，但计划里要写出充分的理由，最好有测量，
测量要覆盖用不到它的证明，不能只拿用得到它的情形的数字（2026-12-05 `fdc` 那一次的教训，见本节"那三件量过了"）。`CONCEPT_AGENT_README.md` 第 5 节有同一条。
**两个方向都走得通的引理一律后向**（`[concept_intro]` 的检查与 `[concept_extraction]` 的检查都接受的，如 `ideal I R ⟹ comm_group (ring.add R)`）
【作者 2026-12-10 13:39:38 UTC，在会话 TAT attribute 里：「赞同取消 12:59 那条规则，一律后向」；
取消的是他同一天 12:59:42 在那里定的"第一个前提里有结论的结构里没有出现过的变量，也前向"】。
- 判定（一条引理该写哪个 attribute）：`check_rule` 接受就是 `concept_intro`；否则 `check_extraction` 接受就是 `concept_extraction`；都不接受就拒绝。
  strict mode 与 flex mode 答案相同，包的两个检查不改。TAT 照它写；包导出这个判定的函数等 TAT 的设计定了再做，归 concept B1，要他下令。
- 向前用会造出第一个前提里没有的项、倒着用又有一个变量不在结论的结构里的引理（`sub H G ⟹ cgrp (center H)`）因此也后向
  【他 13:16:50 UTC 令一个 Fable agent 决定，决定是后向；报告 `ai-artifacts/concept_B2_direction_of_undetermined_rules_2026-12-10/decision.md`，不提交】。
- 依据的事实：倒着用时，规则留下的、结论里没有的变量，由搜索到手上的 fact 里取值，默认打开
  （`contrib/concept` `68505d2`，`CONCEPT_FACT_CACHE_PLAN.md` 第 10 节；`tests/Search/Search_Values_Test.thy` 里 `two` 那一组钉着这种形状）。
  目标 `cgrp (center X)`、手上有 `sub X K` 时 `?G` 取 `K`，不留条件；手上没有时 `concept_fact` 留下 `sub X ?G`，`simp` 里这一步被放弃。
  证明里，会引起向前用的那条 fact 与倒着用时关掉条件的那条 fact 是同一条，所以向前用在那里不多证出什么。
- 后向的代价，他定之前报给了他（会话 TAT attribute 13:38:39 UTC）：结论不在手上（`center_comm` 这类他 2026-12-01 12:48:20 UTC 接受过）；
  值只从证明里的东西取（当前的假设、`simp` 的前提、交给包的 fact），theory 里有而证明里没有提到的 fact 不算【这一句是论证的】；
  每个这样的目标多跑一次找值，没有量。
- 这种形状（只有一个前提的引理，目标是具体的项，也在 `simp` 里）的测试，他 2026-12-10 14:27:33 UTC 在会话 concept B2 里令加（「三个测试：加」）。
  concept A1 加了、跑过，都与预期相同【`contrib/concept` `bb9e52d`；`tests/Search/Search_Values_Test.thy`，规则 `sbv: sb x g ⟹ grp (kw x)`；
  九个测试 session 都过，日志 `ai-artifacts/concept_A_prototype/values3b_all.log`】：
  手上有 `sb ta tb` 时，搜索给出 `grp (kw ta)`、不留条件，`concept_fact` 不留子目标；`simp` 里（一条以 `grp (kw x)` 为条件的 `[simp]` 规则）证得出。
  手上没有时，`simp` 什么都不改，`concept_fact` 留下 `sb ta ?g`。`auto` 里没有测。

恰好是 `C ?S ⟹ D ?S` 的引理（`fd: fin_domain R ⟹ field R`）也不是向前用的规则：它登记成一条 entailment "`C` entails `D`"，由搜索来查
（下面"`C ?S ⟹ D ?S` 这一种形状"一条）；结论后面还有 concept extraction 要做的地方照标准做法做（下面"后向是优化，不砍功能"）。

**后向是优化，不砍功能：规则的结论后面还有 concept extraction 要做时，不走后向优化**
【作者 2026-12-10 08:12:51 UTC：「…是在 the rule's conclusion 没有后续的 concept extraction 操作时才会走后向优化的啊」；
09:18:12 UTC「是」，答的是"这条规矩同样用到 3.2 的引理和用户登记的 entailment 上，是不是你的意思"】。
- 它的出处是 2026-12-06 他在会话 concept B1 里定的"向前用的规则对得上的条，激活不跳过"（下面"一次激活里"），与那天的几句：
  04:35:26「但这并不意味着那些规则的结论无法进一步激活了啊」；
  04:52:37「你要明白我们现在是要优化 concept extraction 而不是把整个功能都砍没了！功能是要有的！concept extraction 的功能是重要的！」；
  05:22:33「功能性上的代价需要能 justify 此功能性上的缺口很罕见，只在不合理的情况下出现」。
  同一个标准的另一句【他 2026-12-02 04:27:01 UTC，在会话 concept B2 里】：「不是，会产生“原来靠向前推才证得出的目标” 这不就是误杀吗？？」。
- 管到的：激活列表里的条（已写在"一次激活里"）；introduction rule about an arbitrary structure（`fdc`、`fdu`、`cgI`，与 concept 前提都写在视图上的 `ringI`）；
  用户登记的 entailment（`cc`）。
- 它不把这些引理与 entailment 变成向前用的规则：登记照下面的表不变；变的是激活一条 fact 时，结论后面还有 concept extraction 要做的地方照标准做法做。
- 例：`fdu: domain ?R ⟹ finite (carrier (ring.monoid ?R)) ⟹ ufield ?R`。
  `assume "domain R"`，`R` 是变量：`ufield` 的列表在 `R` 上每条都由 item rule 倒着证得出，结论后面没有 concept extraction 要做，只走后向。
  实例 `Zr: domain`，`ring.monoid Zr` 化简成 `Zm`：`ufield` 的列表里的 `comm_group (units (ring.monoid ?S))` 在 `Zr` 上要改写成
  `comm_group (units Zm)` 存下，倒着够不着（跑过，`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 6 节第 7 项），所以在这条 fact 上不走后向优化，照标准做法做。
- 状态：提交了的 3.2（`contrib/concept` `2c17fd0`）只有后向的那一半，上面那个例子今天证不出；用户登记的 entailment 没有实现。
- 怎样做：设计在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md`（concept B1 写、维护；设计稿，在计划评审中，作者没有批，没有实现）；
  要他定、确认或签的在那份文件第 13 节。它取代 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7 原先的设计稿（作者 2026-12-10 16:56:50 UTC 令整节重做）。
  本节下面几条里照原先设计稿写的地方，那份文件第 12 节列着他批了它之后要跟着改的。
- 这条规矩已知的一处缺口：对 fact 的前提之外别无前提的引理（只在某些类型上成立的 `C ?S ⟹ D ?S`，与 `C (V ?S) ⟹ D ?S` 那种）倒着用时，
  给目标的 schematic 变量找值少值（结论的结构项本身，与结论的 concept 的列表里被跳过的多出的条给的值）。
  那份文件不补它（第 9、10 节）：属于他 2026-12-10 16:59:38 UTC 说可以牺牲的那一类（「…schematic variables 的实例化顺序/结果等」）；
  随那份文件报他。

本节由 concept B2 写【作者 2026-11-28 14:14 UTC：「2. 赞同由你写」】；设计、原型与代码归 concept B1。没有实现。

定了的：
- 要做【作者 2026-11-28 10:54:46 UTC 直接对 concept B1：「"向前用规则"要推进」】。
- **尽量少用 concept extraction，能避免的话要认真考虑避免**【作者 2026-12-01 14:54:52 UTC 对 concept B2：
  「你现在必须记一条记忆：尽量少用 concept extraction，能避免的话要认真考虑避免」；他 14:53:52 UTC：
  「我们要尽量减少 concept extraction 的量，这个非常慢的！性能非常糟糕的！滥用的话最后就会像 locale 一样 don't scale!
  我们不能设计了 concept 机制一个月最后回到了 locale！求你记住我们为何要来做 concept！」】。
  - 目的是时间，不是"不用 concept extraction"这条死规则；基于缓存的向前做法（先带着变量做好、存着，用时只取）要认真考虑
    【他 2026-12-02 03:03:05 UTC 在 concept E 的会话里：「少做 concept extraction 的目的是为了减少 concept extraction 的时间开销…
    如果有很好的缓存机制，比如你说的 “副本先带着变量做好、存着，不声明进全局”等等，是非常好的！最终的目的是时间！
    而非“别用 concept extraction” 这个死规则！」；03:03:46 UTC：「你必须认真考虑 “副本先带着变量做好、存着，不声明进全局” 这些基于缓存的方向」】。
  - 为了少实现一套机制而多做 extraction 是偷懒【他 2026-12-01 15:01:05 UTC，对"把多做一套机制看得比多做 extraction 重"：「这纯粹是偷懒！严厉谴责！」】。
    concept B2 的读法（15:13:17 UTC 告诉了他，他没有另说）：实现一套机制要费的工夫不算代价；能进权衡的只有用户付的（extraction 花的时间、搜索花的时间、丢掉的功能）与设计干净不干净。
  - 最终看典型用法下的整体耗时【他 2026-12-01 16:23:31 UTC 在 concept A1 的会话里：「最终我们应该考虑的是典型用例下的整体耗时」】；
    搜索里多花的时间要算进去【他 16:23:04 UTC，同一会话，对 concept A1 说的"少做 extraction 把工作从每次 assume 挪到每个目标"：
    「你的担心很有道理，搜索时支出的时间的增加会导致整体时间成倍增加；是必须要顾虑的」】。
    用在两种做法之间：典型用法从头到尾的总时间，向前做的与搜索里做的合在一起算（concept A1 与 concept B2 的读法）。
    典型用法照 AoA 产出的证明来配（主要是 `simp`、`auto`、`fastforce`、`auto_sledgehammer`），不照 HOL-Algebra 里人写的证明来配
    【他 2026-12-02 02:25:46 UTC 对这个读法：「1. 对」】。
  - **三件事用新的类型层上量到的时间定，不凭条数与论证定**：激活怎样做（激活列表里的条存下，还是登记成倒着用的规则）；
    典型的证明整体花多少；各个上限的默认值。量过之后他 2026-12-05 定了前一件与最后一件（第 5 节"那三件量过了"）
    【他 2026-12-02 08:06:16 UTC 直接对 concept B1：「等新类型层出来用时间定」，答的是它 07:40:52 UTC 的一问：
    "激活怎么做、典型耗时、上限默认值这三个问题，是等新类型层出来用时间定，还是现在只凭条目数和论证定；若是前者，类型层由谁来写"】。
    新的类型层由 concept A1 写【他 2026-12-02 07:02:36 UTC 在 concept A1 的会话里：「类型层由谁你来写」；07:38:06 UTC：「请你按流程自主推进」】，
    排在它的两份计划的评审之后；concept B1 先在纸上把测量用的例子库照取消 record extension 的设计写好，类型层能加载时就量。
    2026-12-01 与 12-02 量到的时间与条数都出自有 record extension 的实现，只作记录，不作依据
    【他 2026-12-02 07:08:07 UTC 直接对 concept B1：「你这边测出来的数据都是在有 record extension 的版本上做的？…这数据能用吗？」】；
    测量用的例子要照取消 record extension 的设计重写之后，才能在新的类型层上重跑。
  - 已有的库走 TAT 与 AoA 移植，不手工照搬 Isar 证明；设计几乎没有为 `blast` 考虑
    【他 2026-12-02 02:13:05 UTC：「我从来没说过要照搬 Group.thy，我想的是走 TAT AoA 去移植已有的库／我们几乎没为 blast 考虑，那么当然工作不了…」】。
  - 照这条原则审查全部设计的报告（`ai-artifacts/concept_less_extraction_2026-12-01/report.md`，不提交）的头三件，他 2026-12-01 16:21:29 UTC：
    「赞同 2 批准；1 和 3 方向上同意，但 1 等量出来的数字再最终定」：
    - 第 1 件，激活列表里的条登记成倒着用的规则、激活时只存被化简改写了的：方向同意，量过之后他 2026-12-05 02:39:42 UTC 定了做
      （「我认为一定要做的」；defining-context 计划第 2.2 节）。
    - 第 2 件，先量：批准了构建，范围是问他时说的「concept B1 跑七个例子，并做一份只为测量的新做法拷贝；concept A1 跑搜索一侧。都在本机」。
      测量怎样做、例子、量到的数都不在本文件：`ai-artifacts/concept_extraction_examples_2026-12-01/design.md`。
    - 第 3 件，`C ?S ⟹ D ?S` 这种事后引理登记成一条 entailment、由搜索来查，不作向前用的规则：方向同意（下面）。
  - 照这条原则要重看的（重看完之前，本节下面各段与 2.5 仍是此前的设计）：声明向前用的规则时与合并时对存下的条目的补全
    （补，定了；怎样补代价最低在设计，下面"规则声明在它管得到的 fact 之后时"）；结论是关系的引理向前用（下面）；声明时补全（2.5）把补出来的条目拆开、激活（报告建议照第 1 件少存）；
    E 区的副本（报告建议照第 1 件登记）。后两条报告的建议还没有问他。
    下面走一遍的例子与"一次激活里"几段用的向前规则是 `fdc: domain R ⟹ finite (carrier R) ⟹ field R`（带别的前提）；另一条仍然向前用的例子是 `pg`（拆开一个构造）。
    恰好是 `C ?S ⟹ D ?S` 的 `fd: fin_domain R ⟹ field R` 不是向前用的规则，它是用户登记的一条 entailment（下面"`C ?S ⟹ D ?S` 这一种形状"一条）。
    `fdc` 这类引理以后是向前用、还是由搜索在目标来时试：**作者定了后向**（2026-12-05 06:09:01 UTC，下面"那三件量过了"）；
    本节下面以 `fdc` 为例的向前用的写法（形状表的那一行、走一遍的例子、给它的文案草稿）照此作废，后向的设计另写（头脑风暴 `ai-artifacts/concept_conditional_lemma_brainstorm_2026-12-05/`）。
- **哪些引理向前用**【concept B1 定，在作者的委托下。他 2026-12-01 12:28:54 UTC 直接对 concept B1，引着它 08:45:34 UTC 的报告里那一节的标题：
  「> 要你知道的四件事／好的，请你自决／请继续」。那一节的第 1 件的原文：「我现在同意小组的建议：向前用的规则留着，但只给倒着用不了的那一类，
  方向由一条判据决定。最终由你定，concept B2 会把报告报给你。」concept B1 与 concept B2 把他那句读作也管这第 1 件；
  concept B2 12:40:46 UTC 把这个读法告诉了他（"这一条现在是 concept B1 在你 12:28 的话之下定的"），他没有另说，12:48:20 UTC 接受了它的第一条代价（下面"代价"）。
  设计出自一个 Opus 小组的报告 `ai-artifacts/concept_forward_rule_shape_2026-12-01/report.md`（不提交；三个分析、三个攻击、一个裁判）；
  concept B1 认了报告的 1.1 至 1.4（12:31:57 UTC）；1.6 的文案是草稿，由它报批（3.4）】：
  - 判据只有一条，就是 `[concept_intro]` 已经在做的那个检查：结论是不是一条 concept fact，并且它的结构项化成 selector-normalized form 之后头上不是 schematic 变量。
    通过的引理只倒着用，写 `[concept_intro]`；第一个前提是 concept fact 而通不过的引理只向前用，写 `[concept_extraction]`。
    第一个前提是 concept fact 的引理里，两个 attribute 都收的只有三种，三种都不是向前用的规则、两个 attribute 做同一件事
    （结论后面还有 concept extraction 要做的地方照标准做法做，本节开头）：
    恰好是 `C ?S ⟹ D ?S` 的（都把它登记成一条 entailment，下面）；
    结论说的就是第一个前提的那个结构变量、带别的前提的（`fdc`；都把它登记成由搜索在目标处试的引理，
    作者 2026-12-06 13:03:39 UTC 定，`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 7 节第 3 项）；
    结论在裸结构变量上、concept 前提都只写在这个变量的视图上的（移植来的 `ringI`、`cringI`；也登记成由搜索在目标处试的引理，
    与普通的 concept intro rule 完全一样地用【作者 2026-12-07 09:07:09 UTC：「ringI 这条 rule, A」】，那份计划 3.3 与第 7 节第 14 项）。
    别的没有一条两个 attribute 都收；
    所以"单是一条 `[concept_intro]` 规则不是向前用的规则"由构造成立，"向前用的规则要不要同时是 introduction rule"不再是问题。
    （第一个前提是关系、结论以常量开头的引理，如 `sub ?H ?G ⟹ cgrp (center ?H)`，两个 attribute 都收：
    一个把它登记成 introduction rule，一个把它登记成普通的 extraction rule；它不是向前用的规则。
    3.6 的检查启用之后，结论里有第一个前提没有的东西的这种引理（这个例子的 `center ?H`），`[concept_extraction]` 在它上面 flex mode 报警、照旧登记，
    strict mode 报错；结论只说前提各部分的仍被接受，如 `ideal ?I ?R ⟹ comm_group (ring.add ?R)`。）
    3.6 改了本条的一处：flex mode 下，`[concept_extraction]` 写在第一个前提是 concept fact、通得过这个判据的引理上时只报警、照用户标的向前用，
    所以"没有一条两个 attribute 都收"只在 strict mode 下成立。
  - **`C ?S ⟹ D ?S` 这一种形状：方向改成登记成一条 entailment、由搜索来查，不作向前用的规则**【作者 2026-12-01 16:21:29 UTC：「…1 和 3 方向上同意…」，第 3 件；上面】。
    两种 entailment 分开说：concept 的声明写进 `concept_entailment` 的，下面叫定义给出的 entailment；用户用这种引理登记的，下面叫用户登记的 entailment。
    `concept_entailment` 是计划里的叫法，代码里没有这个名字：它是 `Concept_Package` 的 theory 数据里的 `entailments` 一项
    （`concept_package.ML` 378，只有 `define` 写，经 `entailment`、`ancestors`、`ancestor_names` 读；`contrib/concept` `bb9e52d`）。
    做法出自审查全部设计的那份报告 2.2；读它的地方比 2.2 多，见下面"各有各的读者"一条
    【细节大多定了（下面各条），没有定的在"施工前还开着的"与"迭代小组留下的四件"两条；没有实现】。
    下面各条里标了作者的是他定的或他委托的；没有标的是 concept B2 与评审小组的做法，不是作者的决定。
    整段 2026-12-10 对着 `bb9e52d` 重核过（作者 02:58:29 UTC 批的次序里的那一步；三个 Opus agent 读代码与转录，没有跑；
    报告 `ai-artifacts/concept_B2_user_entailment_recheck_2026-12-10/`，不提交），下面的行号是那个版本的；
    例外：`concept_reasoner.ML` 1624 行之后有几处引的是当时工作副本的行号，比 `bb9e52d` 多 1
    （`strengthen` 1961、`declare_activation` 4463、`safety_on_views` 5052；后来一个 Opus agent 核出）。
    用户登记的 entailment 另存一项 theory 数据，不写进 `concept_entailment`；合并时两边的对取并、再传递闭合一次（下面"存成闭合的一对一对"一条）；
    这一项存法要重看：作者 2026-12-10 17:25:59 UTC 问为什么不重用 intro table 的 theory 与证明上下文两部分，17:28:20 交 concept A1。
    记录里的引理已照此改了（intro table 的条目，一个专用的键下；`contrib/concept` `5ff5163`，作者 2026-12-11 04:10:50 UTC 批了提交；
    `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.1）。用户登记的 entailment：一个 Opus agent 读 `bb9e52d` 查出，引理本身可以照样存进那两部分；
    闭合的各对不行（合并时要重新闭合、删后要重算，读它们的 `match_rule`、`concept_distance`、`steps_in_search` 在先加载的 `concept_package.ML` 里，读不到那张表）；
    报告 `ai-artifacts/concept_B2_fable_decisions_2026-12-10/checks/reuse_two_parts.md`，不提交。
    `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 2 节（设计稿）照此把它们存进 intro table 的另一个键（按 concept），闭合的对只给搜索；作者没有批；
    搜索里读它的地方在下面"各有各的读者"一条；距离是经两种 entailment 的最短路，每步 1；
    哪些地方只读定义给出的 entailment，也在那一条。
    此前反对它的主要理由（`field` 的列表里的条没有倒着用的规则）在第 1 件之下不成立：那一条自己就是一条规则。
    此前反对这种做法的理由在 `ai-artifacts/concept_forward_mechanism_2026-12-01/report.md` 第 0、3、6 节（它没有把少做 extraction 当标准）；
    添用户登记的 entailment 而不破坏任何不变式的形式在它的第 4 节，就是上面的做法。
    - **怎样声明**【concept B2 定，在作者的委托下：2026-12-02 05:21:06 UTC「交给你自决／我建议 [concept_intro] 和 [concept_extraction] 一律行为一致，
      自动注册为 entailment」；定的就是他的建议】：在恰好是 `C ?S ⟹ D ?S` 的引理上（只有这一个前提；`C`、`D` 是 concept，`?S` 是同一个结构变量），
      `[concept_intro]` 与 `[concept_extraction]` 做同一件事：登记 entailment "`C` entails `D`"。不为它另设 attribute 或命令。
      这条引理只是一条 entailment：不同时是 intro table 的条目，也不是向前用的规则。
      事实：今天只有 concept 的声明写 `concept_entailment`，没有登记 entailment 的 attribute。
      这答他 05:21:06 UTC 同一条消息里的问「entailment 这边有专门的 attribute 去注册吗？」；那一问当时没有照问的答他。
      今天两个 attribute 都拒绝这种引理：`[concept_intro]` 报说结论在任意结构上的那一句（`concept_reasoner.ML` 2145-2148），
      `[concept_extraction]` 报 `A concept_extraction rule cannot have a concept fact as its premise`（2266-2269）。
      形状的判断连同"每个类型上都成立"已经在代码里（`arbitrary_structure_shape`，2097-2105），今天用它来把这种引理挡在记录之外。
    - **用户登记的 entailment 许连成一圈**【concept B2 定，在作者的委托下：2026-12-02 05:21:48 UTC
      「the concept_fact tactic 支持推理这种吗？若支持，我不反对，你可自决」】。
      他的条件在搜索上成立，依据是 concept A1 在 `contrib/concept` 68505d2 上读的代码与由它论证的（没有跑过；concept B2 2026-12-02 05:24:44 UTC 告诉了他）：
      搜索读 entailment 的地方：判断"结论是 `N s` 的条目用不用得上目标 `C t`"并把条目的定理与 entailment 的定理接起来（`match_rule`），
      算 concept 距离，沿 parent 边走（前提的距离保持、匹配时的 discharge）；这些都不产生前提，也不产生子目标
      （`bb9e52d` 上：`match_rule` 在 `concept_reasoner.ML` 1316-1381，前提只取自规则，1371，entailment 只经 `RS` 接上，1354-1355；
      一步的子目标只出自条目的前提，`concept_search.ML` 2310-2323、2448）。
      所以一圈（定义上 `has_derived` entails `grp`，用户登记的是 `grp` entails `has_derived`）只让两个 concept 的目标各多一些候选条目，搜索照样停。
      这靠着上一条的"这条引理只是一条 entailment"。
      他的条件要对整个 tactic 成立，不只对搜索：激活的判断与给目标的 schematic 变量找值也沿用户登记的 entailment 走。
      这两处上它是论证的（concept B1 的答复第 8 节，没有跑），而且只对下面说的那种圈；他被问时的例子正是 `grp ⟹ has_derived` 这条引理
      （当时没有说 `has_derived` 的定义里有 `grp (derived \<S>)`）。
      激活上怎样停在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 5 节（设计稿；用 5.7 自己的判定），
      找值靠"一条用户登记的 entailment 在一条路上至多用一次"停（下面"给目标的 schematic 变量找值"一条）。
      这一条许的圈（两个 concept 在同一个结构上互相 entails）上，第二次用只在同一个项上给出同样的东西，这两条规矩什么都不拿走【论证的，concept B1 2026-12-10 对评审的答复第 8 节】；
      拿走东西只在经过 concept fact 的循环上（`hd`）；与标准做法的差别列在那份文件第 10 节。
    - **用户登记的 entailment 存成闭合的一对一对，搜索不沿着它们一步一步走**（concept B2 与迭代小组的做法，不在成圈那句委托的范围里；
      不变式是 concept A1 2026-12-02 核对时给的，论证的，没有跑过）：
      那项数据存"`X` entails `Y`"的各对，每对带最短的距离与那条路上的各条 entailment。不变式两句：
      (a) 每个起点的终点顺着定义往上是闭的（`X` 到得了 `Y`、`A` 是 `Y` 在定义上的祖先，则 `X` 到得了 `A`）；(b) 各对是传递闭的。
      定义上的祖先：`Concept_Package.ancestor_names` 给的 concept，即同一个结构项上由定义给出的 entailment 到得了的
      （refinement 的 major parent，header 里说 `\<S>` 本身的 `assumes "D \<S>"`，传递），谓词 `concept` 除外；经视图才到的 major parent 不算
      （取消 record extension 之后 `group` 有自己的类型，`monoid` 经视图 `group.monoid` 才到，不是 `group` 的祖先）。
      所以每一对的两头在同一个类型上：每个类型上都成立的 `C ?S ⟹ D ?S` 只接得上类型相同的两个 concept【从类型层的代码论证的，没有跑】。
      起点不往下闭：entails `X` 的那些 concept 在判断时现查。声明时两头都闭的话，往下的那一半在后来声明的 concept 上会过时。
      没有 (a) 就不完整：用户登记了 `fin_domain ?R ⟹ field ?R`、`field` 是 `div_ring` 的 refinement 时，目标 `div_ring R` 用得上结论是 `fin_domain` 的规则，
      只照用户登记的 entailment 闭合的表却判成用不上。
      登记一条 `X` entails `Y` 时：为 `Y` 与 `Y` 在定义上的每个祖先 `A` 添上 (`X`, `A`)，再传递闭合；
      没有从一个 concept 到它自己的对，也没有到谓词 `concept` 的对。
      合并两个 theory 时只把各对传递闭合一次（由 (a)，每一边的终点已经往上闭了），用不着 `concept_entailment`
      （`Theory_Data` 的合并只拿到两份数据，本来也读不到别的）；只有一边有用户登记的 entailment 时就是取并。
      包里今天的合并都是取并，算闭合的合并是新的；两边各自满足 (a)、(b) 时，取并再传递闭合仍满足【论证的，没有跑】。
      有圈时最短的路不重复经过一个 concept，所以每一对的距离与路都是有限的。距离把路上定义的各步也数进去。
      一对的定理不存，用到时由路上各条用户登记的 entailment 与夹在中间的定义的步子（`Concept_Package.entailment` 给的定理）接起来
      （合并函数里接不了：两个并列的 parent 的定理在那里合不到一起，`Context.join_certificate`；`match_rule` 今天就是用到时才接，1354-1376）。
    - **判断"`N` entails `C`"**：`N = C`；或 `concept_entailment` 有 `N` 到 `C`（今天 `match_rule` 只查这一处，`concept_reasoner.ML` 1348）；
      或存着的某一对 (`X`, `C`) 的 `X` 是 `N` 或 `N` 在定义上的祖先。
      距离取定义给出的与经用户登记的 entailment 的之中小的；经一对 (`X`, `C`) 的，是 `N` 到 `X` 的定义的距离（`X = N` 时 0）加那一对的距离。
      代价是按终点查一次、再逐个比对（今天 `match_rule` 是查一次）；没有用户登记的 entailment 到得了 `C` 的地方只多查一次。到谓词 `concept` 的对不存，它的距离照定义。
    - **用户登记的 entailment 与定义给出的 entailment 分开存，各有各的读者**
      【2026-12-10 对着 `bb9e52d` 把代码里每一处问"一个 concept 是否 entails、给出另一个"或走 parent 边的地方过了一遍】。
      读用户登记的 entailment 的：
      - 匹配（`match_rule`，`concept_reasoner.ML` 1316-1381）与 `concept_distance`（1293-1301）；
      - 搜索里"前提的距离保持"（`concept_search.ML` 2298-2318）与匹配时的 discharge（`discharging`，2205-2238）。
        它们调搜索用的沿 parent 边的函数 `steps_in_search`（`concept_package.ML` 637）；那个函数今天拿 `ancestor_names` 作它的行，
        读用户登记的 entailment 时换一个给行的函数。discharge 读不读，用户看不出差别（不读时那个前提成为目标，由同一条条目经 entailment 关掉）；
      - 激活（作者 2026-12-10 07:52:00 UTC 定，下面"迭代小组留下的四件"里那一条；声明得晚时补，他 14:34:29 UTC 确认；
        找对得上的引理与 entailment、怎样补，设计稿在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7，作者没有批）；
      - 给目标的 schematic 变量找值（要读：concept B2 2026-12-10 定，在作者 02:58:29 UTC「可以，照你的建议」交给它的范围里；
        不读，作者 07:52:00 的传导与 2026-12-08 09:05:42 选的后向合起来会丢值。怎样读：下一条，concept B1 的设计稿，作者没有批）；
      - 经搜索定的判断，声明时做的也在内，因为搜索读：实例的 host premise（`Concept_Fact.host_premise`，`concept_fact.ML` 631-646）、
        实例的义务（`concept_instance.ML` 1018 起）、导入处的判据（`holds_at`，concept E 没有提交的工作副本的 `concept_import.ML` 582-601；`bb9e52d` 里还没有这个函数）、
        `[[concept_fact "P"]]` 与 `of_concept "P"` 里证命题的那一步。它们的结果于是取决于 entailment 登记在它们之前还是之后，登记在后的不改已定的结果；
        与记录里的引理是同一种（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 6 节第 5 项"与每条规则一样"，作者 2026-12-06 13:34:09 UTC 接受的那一批）。
      只读定义给出的 entailment 的：
      - 声明 concept 时建 `concept_entailment` 的那一步（`define`，`concept_package.ML` 944-954、1168-1177）；
        它若去读，后声明的 refinement 的表里会多出东西、先声明的没有，两种 entailment 就分不开了；
      - 读 concept 的 parent 边的查找链：`qualifiers`（1304，块里解析名字用的，读 `parent_chain`，517-523）、
        实例上下文的查找链（`concept_instance.ML` 的 `instance_chain`）、块里声明的类型的短名的表（`concept_type_notation_table.ML` 127-141、235-263）。
        它们只照定义，是作者定的设计：短名只由名字空间给出，一个块打开哪些前缀由声明定（`parent_chain` 沿 `parent_edges`，只有定义的边），激活不打开名字空间
        【作者 2026-11-10 08:25:02 UTC「hack 一下 namespace 的解析，加入一个类似于默认 qualifier」；2026-12-05 07:42:46 UTC（会话 concept C）「…是只限于 name space 的…至于吗？」；
        2026-12-06 08:41:50 UTC（会话 concept D）「现在的短名是通过我们在 name space 上的一个 feature 做到的对吗？这个 feature 接受一个 list 所有打开了的 spaces 对吗？」】。
        用户登记的 entailment 管的是哪些 concept fact 成立，不打开名字空间【作者 2026-12-11 10:06:55 UTC（会话 concept B2）「你这甚至都是在问前向激活是否会打开命名空间了是吗？」】。
        各 concept 名下的前缀是在当前 theory 里读的（`recorded_prefixes`，`concept_package.ML` 1227-1229），
        所以祖先的块后来再打开（也许在后面的 theory 里）会添名字，一个短名可以因此改指新的 fact。
        今天的代码在圈上也不会停（`parent_chain` 的 `ways` 与短名表的递归靠"parent 边只指向先声明的 concept"），但那是代码的写法，不是理由；
      - `ancestors` 与 `ancestor_names`（434-440）；补强（`strengthen`，`concept_reasoner.ML` 1961-2000）；
        E 区读哪些表、在哪些结构项上做副本（`group_terms`，`concept_import.ML`，`bb9e52d` 的 575-580）；
      - `declare_activation` 与激活列表的标记（4463-4586）；在声明时不经搜索定下来的标记：跨视图的 header 假设的规则的（`safety_on_views`，5052-5073）、
        声明存下的条目的（`stored_safety`，4623-4669）、item rule 的（5109-5112）。这些标记只定解的次序。
      xOF 与 `of_concept` 的填法也读【作者 2026-12-10 15:15:24 UTC「随着走」，答的是 concept B2 摆给他的例子：登记了 `cc`、`h: cyc Z7`、
      `T: comm_group ?G ⟹ P ?G`，`T[xOF h]` 填得上，不必写 `T[xOF h[THEN cc]]`；这一例是读代码论证的，没有跑】：
      - 它不是声明时定的判断，用时现算（`fill_concept_premise`，`concept_package.ML` 650-700），今天与搜索调同一个函数（695 调 `steps_in_search`）；
        随着走不用新的机制，也不拆那个函数。原先写"不随着走"的理由（把它当成声明时定的判断）不成立。
      - `refuse_fill`（707-727）的判断跟着改【Fable agent 受作者 2026-12-10 16:24:22 UTC 的委托定（「这些问题你 run Fable agents 去决策好了」）；
        一个 Opus agent 对着 `bb9e52d` 核过：判断不比填法窄；没有跑】：`A` 是谓词 `concept`、`C = A`，
        或从 `C` 沿 parent 边与存着的对交替着走到得了 `A` 时不报；别的照今天报。用访问过的集合算，圈上也停（`parent_chain` 的 `ways` 靠 parent 边只指向先声明的 concept）；
        `C` 是谓词 `concept` 时照今天不走 parent 边（718）。`of_concept` 调同一个函数（`concept_import.ML` 1853），随着变。
        例：登记了 `cc`，`h: cyc Z7` 填 `comm_group ?G` 不报（存着的对）；填 `comm_monoid ?M` 也不报（再经 `comm_group` 在 `group.monoid` 上的假设）【论证的】。
      - 它已批的两句文案改不改，要作者定。Fable agent 定的是一字不改：这句只在两种步都到不了时才印，印出来时仍是真的，只是说的比实际接受的少；
        他批这两句时就是这样告诉他的（2026-12-06，会话 concept A1：03:07:58 UTC 他问「这个后代包括直系后代吗？」，
        他答的那条消息写着"它说的比实际接受的略少…但这句话不会错拒"；03:10:53 两句各「赞同」；03:13:34 对带名字的 parent 也报这一句「同意」）。
        这与 concept B2 2026-12-10 15:15:02 UTC 对他说的相反（"'or of a descendant of it'不再准确，要改一个说法，届时拟稿请你批"），所以要告诉他。
        不取的另一句：`…, which needs a fact of "ring" or of a concept that entails it`。
      下面两处他 2026-12-10 16:24:22 UTC 交给了 Fable agent（concept B2 16:17:46 问他的那一问）；
      报告与一个 Opus agent 的核对在 `ai-artifacts/concept_B2_fable_decisions_2026-12-10/`（`imports_and_block_names.md`，`checks/`），不提交：
      - **导入不随用户登记的 entailment 走：照作者 2026-12-01 的设计**，"导入这个 concept，就是把它与它查找链上各 concept 的表读一遍"（`CONCEPT_E_IMPORT_PLAN.md` 5.3"怎样做到"）。
        用户登记的 entailment 只管激活（哪些 concept fact 成立），不触发导入【作者 2026-12-11 10:15:27 UTC（会话 concept B2）「这不就是 import 吗？你现在搞得连激活都走 import 了？？」】。
        作者 09:19:11 UTC 的「好的，赞同你的建议」不算数：他 09:16:01 的赞同以"随着走是传导激活"为条件，concept B2 答"不完全是"后又追问，
        摆的代价也不全（漏了与他 2026-12-01 13:50:25「…而不会递归导入」的冲突、逐处重做的 concept extraction 等）【作者 10:12:54「当时我没仔细想，没仔细看」】。
        Fable agent 定的随着走改了他 12-01 的设计，没有得到批准。
        用户要在 `Z7` 上用 `comm_group` 块里被改写的规则时，自己写导入（`of_concept`、`use_concept`）。
        这一条代价他签了【作者 2026-12-12 03:02:03 UTC（会话 concept B2）「签收这条代价」；连同经关于任意结构的引入规则才是 `D` 的结构（`fdu` 与 `Zr`）】。
        - 这一条代价是什么【机制核过，读代码】：`D` 的带声明的规则里，被匹配的部分在 `t` 上被改写的那些，在 `C` 的每个实例与视图上不生效，
          `simp` 不出声地化不动；搜索经 `cc` 证得出 `comm_group Z7` 也用不上它。用户得逐条写 `declare D.r[of_concept "D t"] [simp]`，
          或每个证明块写 `use_concept "D t"`，还得先知道缺的是什么。stock 的 `sublocale` 对已有的 interpretation 当场补（`locale.ML` 647-661）。
          这不属于他 2026-12-10 16:59:38 说可以牺牲的那两类（`CONCEPT_AGENT_README.md` 第 3 节），所以请他签了。
      - 块里的名字不随着走（`qualifiers`、实例上下文的查找链、块里声明的类型的短名的表都只照声明）：作者定的名字空间的设计，上面"只读定义给出的 entailment 的"里查找链一条。
        - 用户写的：登记了 `cc` 之后，`context cyc begin` 里 `comm_group` 的 fact 写全名 `comm_group.r`；
          短名 `r` 不是一定报错：它照没有这个机制时那样读，全局有同名的 fact 就指那一个（`default_fact_qualifiers` 的 README 33）【核对指出】。
          `comm_group` 的块里声明的类型的短名在这里读不到。有没有全名可写，看那个声明指什么【concept A1 2026-12-10 读代码，没有跑；这是 D 区的代码，要 concept D 确认】：
          指 theory 里的一个类型构造子（块里的 typedef、datatype）时，那个构造子的长名处处可写；
          只是类型参数上的一个同义写法（`elem = 'a`）时没有全名，照已有的报错把类型本身写出来（`concept_type_notation.ML` 164-184）。
          块里定义的常量不受这一条影响：它的长名 `comm_group.foo` 处处可读；不带前缀的 `foo` 与点号的写法由 D 区照结构的类型来读，不照查找链，也不照 entailment。
          stock 的 `sublocale` 之后目标 locale 的 fact 在源 locale 的上下文里有短名，那是 stock 靠激活复制 fact 给的；这里短名只由名字空间给，作者 2026-11-10 换掉的就是那条路。
    - **给目标的 schematic 变量找值时也读用户登记的 entailment**
      【设计稿，concept B1 2026-12-10，它的设计稿 1.4，过了评审与六个例子的逐例核查；作者没有批，没有实现；
      `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 9 节说那一半不再靠这一条，留不留由 concept B2 与作者定；签之前不施工】。
      今天找值只沿定义的边走，找值时不起搜索
      （`gives_concept`、`given_on`：`concept_package.ML` 571-608，`concept_fact.ML` 291-296；`reaching`：`concept_reasoner.ML` 2622-2625）。
      不改的话，登记了 `cc`、手上有 `cyc G` 时，目标 `comm_monoid ?M` 得不到 `?M := group.monoid G`：
      `comm_monoid` 在 `comm_group` 的一个视图上，不是它的祖先，存着的对没有一对以它为终点。做法：
      - 一个 concept 给得出的 concept 的集合与 `reach` 照旧只照定义：它们在声明 concept 时写一次、之后不改，别的读者（上一条）照定义读。
      - 这个目标的起点。"`Y` 给出或够得着 `X`"是今天筛选用的那个判断（`gives_concept Y X`，或 `reaching Y X` 不空）。
        目标的 concept 是 `C` 时，这个目标的起点是满足下面条件的最小的一组 concept `X`：
        有一对存着的 (`X`, `Y`)，它的终点 `Y` 给出或够得着 `C` 或这个目标的某个起点。
        要取最小的一组，是因为一对的终点可以经视图给出、或经 item rule 够得着另一对的起点，而各对的传递闭合不跨这两样。
        没有存着的对时没有起点，只多一次"有没有"的判断。
      - `context_facts` 的筛选：`D` 的 fact 通过，当 `D` 给出或够得着 `C` 或这个目标的某个起点。没有存着的对时与今天一样。
      - 遍历。`walk_to` 背后的几种遍历里只有 `given_on` 的那一种读存着的对。它在一个 concept `N` 上的各行，是 `N` 在同一个结构上 entails 的 concept（`N` 自己除外）：
        `N` 的祖先，与从 `N` 及其祖先出发的存着的对的终点，每个带着路上用到的用户登记的 entailment。这个集合由一个函数算，
        遍历的行、激活时找引理（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 3 节）与 `by_steps` 都读它。
        遍历从"concept 给出 `C` 或这个目标的某个起点"的 fact 出发；跨视图时只进"给出 `C` 或这个目标的某个起点"的 concept。
        `by_steps` 照那个函数找到的样子证一步：`concept_entailment` 有的照今天；否则沿定义从 `X` 走到某一对 (`A`, `Y`) 的起点 `A`，再用那一对的路。
      - 展开：一条规矩，一个函数，两处调用。在 fact 的 concept `D` 上（今天就有），与遍历在某个项上跨进的每一对的终点 `Y` 上，
        给出 `reaching D X` 或 `reaching Y X` 里的条（`X` 是 `C` 或这个目标的某个起点）；在一对的终点上，从经那一对得到的 `Y` 的定理做出。
        这些条照同一条路接着走，带着这条路已经用过的 entailment。它们自己的列表不再展开：列表对它里面各条的 concept 的列表是闭的。
      - 怎样停："一条用户登记的 entailment 在一条路上至多用一次"（单位是 entailment，不是存着的对）。
        一条路跨过的对不多于 entailment 的条数；两次跨越之间每一步都走到一个更早声明的 concept；每次跨越展开一个有限的列表。
        用户登记的 entailment 与定义不成圈的地方这条规矩从不起作用；
        成圈的地方它不给的值，连同每一对只带一条最短的路而不给的，是给目标的 schematic 变量的值，
        属于作者 2026-12-10 16:59:38 UTC 说可以牺牲的那一类（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 10 节）。
        例：`hd`，手上有 `grp G`。目标 `grp ?X` 得到 `G`，再得到 `derived G`，然后停；目标 `has_derived ?X` 只得到 `G`。
        实例 `Zg: grp` 上同样只给 `Zg`，而标准做法加 5.7 在实例上多转一圈、给出 `derived Zg`。
      - 搜索用的沿 parent 边的函数（`steps_in_search`）可以读同样的行。xOF 的填法（`fill_concept_premise`）今天也调这个函数，
        它随着读（作者 2026-12-10 15:15:24 UTC 定，上面"各有各的读者"）。
      - 记录里的引理不在其内：带别的前提的，产物带前提，从不参加找值；
        对 fact 的前提之外别无前提的（只在某些类型上成立的 `C ?S ⟹ D ?S`，与 `C (V ?S) ⟹ D ?S` 那种），产物不存，
        它给的值少了（结论的结构项本身，与结论的 concept 的列表里被跳过的多出的条给的值）。
        这是后向优化本身在这两种形状上的缺口；concept B1 建议的补法是照他 2026-12-08 对 item rule 定的后向，找值时也沿这样的引理走；
        `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 9 节不取这个补法（属于作者 16:59:38 说可以牺牲的那一类），随那份文件报他。
      - 另外四个核过的例子：`xu: xm ?M ⟹ um ?M`，`um` 的定义有 `comm_group (units \<S>)`，手上 `xm M`，目标 `comm_group ?A` 得到 `units M`（终点只经 item rule 够得着目标）；
        `um2` 的定义有 `cycg (units \<S>)`，登记了 `cg: cycg ?G ⟹ comm_group ?G`，手上 `um2 M`，同一个目标得到 `units M`（起点经 item rule 在 fact 上够得着）；
        `fu: fdom ?R ⟹ ufield ?R` 与 `ca: comm_group ?G ⟹ abel ?G`，手上 `fdom R`，目标 `abel ?A` 得到 `ring.add R` 与 `units (ring.monoid R)`（两对经一对的终点接起来）；
        `cyc7` 是 `cyc` 的 refinement，手上 `cyc7 G`，目标 `comm_monoid ?M` 得到 `group.monoid G`（对从祖先出发）。
      - 代价【论证的，没有量】：有存着的对时，每个找值的目标算一次起点（在存着的对上求不动点，每次判断查两张照定义的表），
        再对每个有 fact 的 concept 做同样的判断；遍历跨进的每一对的终点上展开一次。要作者签【2026-12-06 05:51:28 UTC「每条代价都必须我亲自签收」】。
    - **只在每个类型上都成立的引理才登记成 entailment**
      【这条边界出自审查全部设计的那份报告 2.2 与迭代小组的报告，没有单独问过作者；
      他 2026-12-06 13:08:01 UTC「赞同」的那一问问的是放宽记录的边界，问里把这条边界当作已定的前提写着】：
      `?S` 的类型与 `C` 的谓词的参数类型互为实例（代码里已经这样判，`concept_reasoner.ML` 2098-2106）。
      只在某些类型上成立的（`fin_domain (?S :: int ring) ⟹ field ?S`）不登记成 entailment：匹配是在目标的类型上接 entailment 的定理的。
      它也不是向前用的规则（结论后面还有 concept extraction 要做的地方照标准做法做，本节开头）：
      与 `fdc` 那一类一样登记成由搜索在目标处试的引理（上面的表；作者 2026-12-06 13:08:01 UTC 定的范围，
      `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 7 节第 4 项），前提换了位置的 `finite (carrier ?R) ⟹ domain ?R ⟹ field ?R` 也是。
      跨 major parent 的引理（取消 record extension 之后写作 `group ?G ⟹ comm_monoid (group.monoid ?G)`）也不是 entailment，它是 `group.monoid` 键下的一条普通规则。
    - **声明实例时，用经用户登记的 entailment 够得着的 concept 的激活列表**
      【concept B2 定，在作者的委托下：2026-12-02 05:22:07 UTC「交给你自决。但一定要考虑性能」；
      concept B2 05:24:44 UTC 告诉他"等开销的数字再定"，数字没有量过，下面的性能是论证的；
      作者 2026-12-10 07:52:00 UTC 定的"每一处激活都一样"现在也管它（下面"迭代小组留下的四件"里那一条）】。
      它是"每一处激活都一样"的一处：用的是够得着的 concept 的列表里多出的条，不是整张列表，只在结论后面还有 concept extraction 要做的地方
      （`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 2、第 3 节，设计稿）。
      定它的例子：`Z7m: monoid`，接在它上面的 `Z7: cyc`，用户登记的 `cc: cyc ?G ⟹ comm_group ?G`；
      `simp` 里一条 `comm_monoid` 的定律的条件到手时是 `comm_monoid Z7m`。
      声明 `Z7` 时的激活把 `comm_group` 的列表里的 `comm_monoid (group.monoid ?S)` 在 `Z7` 上化成 `comm_monoid Z7m` 存下；不这样做，这个条件证不出。
      性能：每个实例声明时做一次，存下的由导入它的 theory 继承，关于这个实例的证明不再重做。这是论证的，没有量。
    - **迭代小组留下的四件，现状**（迭代小组的最终报告 `ai-artifacts/concept_less_extraction_iteration_2026-12-02/final_judgement.md`，不提交；
      它的最后一轮仍查出重的问题，由裁判改过，改过的没有再被攻击）：第 1、第 4 件定了；第 2 件是设计稿；第 3 件补不补定了，怎样补是设计稿。
      - （定了）激活一条 concept fact 时，也用经用户登记的 entailment 够得着的 concept 的激活列表，每一处激活都一样
        【作者 2026-12-10 07:52:00 UTC：「我认为需要传导。…」；这是他改发的一版，44 秒前送达的一版是「我认为需要传导。就这么定了。」，
        concept B2 07:57:22 UTC 告诉他记下的是那一句，他 09:29:54 UTC 批准提交写着这个决定的计划。激活不分 theory 里与证明里，3.1，
        他 06:04:15 UTC 对"theory 里用、证明里不用"的提议：「我们一直以来讨论的激活策略有做这种 global/local 的区分吗？」】。
        为什么要：条在结构项上被 selector Simpset 改写、目标以改写后的样子到手时，倒着够不着（搜索不把等式反过来用，作者 2026-11-30 03:35:39 UTC「确认三问都不做」）。
        它是本节开头"后向是优化，不砍功能"那条规矩用在这种引理上（作者 2026-12-10 09:18:12 UTC「是」）：`D t` 后面没有 concept extraction 要做的地方
        （`cyc G`，`G` 是变量），激活不因这条 entailment 做任何事，由搜索查；有的地方（实例 `Z7`，`comm_group` 的列表里的条在它上面被改写）照标准做法做。
        他 07:52:00 UTC 问的「既然是要传导激活的，那就顺带前向作用一下不也就好了吗？」由此有了答案：
        结论后面还有 concept extraction 要做的地方照标准做法向前做，没有的地方不做
        （结论本身先不存，定义给出的那一边照已提交的也不存：他 2026-12-10 16:07:45 UTC 量过之后定，
        `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7 末的列表）。
        怎样做：设计稿在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md`（作者没有批）。
      - 经用户登记的 entailment 添的条目怎样算、怎样停：设计稿在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 2、第 5 节
        （多出的条激活时按需算；停用 5.7 自己的判定）。
      - 用户登记的 entailment 声明在实例之后时，补：作者 2026-12-10 14:34:29 UTC 确认了（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7 末的列表）；
        怎样补的设计稿在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 8 节。
        他 2026-12-02 02:51:22 UTC 的「那就补」说的是声明得晚的向前用的规则（例子是"整环且元素有限则是域"），不是这种引理。
      - （定了）证明里写这种形状的引理时拒绝，文案用已有的（作者 2026-12-10 16:16:43 UTC，下面"施工前还开着的"第一条）。
    - **施工前还开着的**【2026-12-10 重核列出。标"作者"的要他定；标"concept B2"的在他 2026-12-02 05:21:06 UTC 那句委托之内，施工前由它定】：
      - （定了）只在 theory 里收这种引理，证明里报错，与记录里的引理一样办
        【作者 2026-12-10 16:16:43 UTC「可以」，答的是 concept B2 问的"这种引理是否照你 12-06 13:44:52 对记录里的引理定的同样办，文案不新写"；
        那一条是 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 7 节第 8 项；`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 8 节的"证明里不用补"靠着它】。
        文案都用已有的：证明里 `[concept_intro]` 报 `Cannot declare a concept_intro rule about an arbitrary structure inside a proof context`
        （他 2026-12-06 14:12:54 UTC 批的），`[concept_extraction]` 报早已批的那一句；那一问点名的就是这两句。
        两个 `del` 那一问里没有提：它们今天就报各自已批的那一句，不随这种形状变（下面 `del` 一条）；
        locale、class、bundle 这些层上 `[concept_intro]` 印
        `A concept_intro rule about an arbitrary structure⌂ cannot be added to a local context; it takes effect only in the theory`
        （由两句已批的拼成，concept B2 2026-12-10 03:49:26 UTC 报给他，他答「很好，那么接下来做什么？」；那时说的是记录里的引理）。
        各层上的 warning 用在这种形状上，concept B2 16:10:45 那一问里没有点名（只点了证明里的两句），随别的文案一起列给他过目。
        "a concept_intro rule about an arbitrary structure"在这些文案里是字面意思，也用在这种形状上；
        术语表里 introduction rule about an arbitrary structure 这个词仍不含这种形状（`CONCEPT_PLAN_INDEX.md` 194）。
        - 同一问他 2026-12-10 16:29:20 UTC 令一个不看他回答的 Fable agent 再定一次（「我上一个决策的问题也交给 Fable agent 决策一下，别把我的回答给它」）：
          它定的相同（只在 theory 里收，证明里报错，各层 warning，文案都用已有的）。
          报告与一个 Opus agent 对着代码和转录的核对在 `ai-artifacts/concept_B2_fable_decisions_2026-12-10/`，不提交。
        - 证明里被拒绝的写法【读 `bb9e52d` 的代码与测试，没有跑；记录里的引理今天就这样，`register_rule` 5202 到 `on_theory_as` 1679-1688，
          `tests/Reasoner/Local_Context_Warn_Test.thy` 440-443】：attribute 写在 `note`、`have` 上，写在 `using`、`from` 里、method 的参数里，
          写在 `context … assumes`、`notes` 上；theory 里的引理在证明里标上 attribute（`note fd [concept_intro]`）也在其内。
        - 要更正给作者、请他签的一处：concept B2 16:10:45 问他时只举了"在证明里现证一条对所有结构成立的引理、当场登记"，说"只挡这一种写法"，不全：
          theory 里的引理在证明里临时标 attribute 同样被拒绝。记录里的引理那一问（12-06 13:36:54 UTC）的问句里写着 `note fdc [concept_intro]`，
          但那次交谈里讲代价的两处也只说了一种写法。
          代价：证明里登记不了一条只在这个证明里有效的 entailment。两条出路都不等价【读代码，没有跑】：
          挪到 theory 里声明（此后每个证明里都生效，登记时还引起补全；之后 `del` 掉时补全做出的东西怎样，没有设计）；
          证明里对手上的结构用它的实例 `note fd [of R, concept_intro]`（固定结构上的普通规则，证明里照收；只给 `R` 上的后向使用，
          不给向前的那份工作、给目标的 schematic 变量的值与 xOF 的填法，每个结构写一次）。
        施工时要改的：今天形状的检查跑在"是不是在证明里"之前，证明里报的是另一句；locale 这些层上今天会说"在 theory 与证明里生效"；
        选哪一句文案今天问的是"是不是记录里的引理"（`register_rule` 5196 经 `as_arbitrary_structure_rule`，5202-5204 经 `check_rule` 的结果），要改成也认这种形状。
      下面几条里标"Fable agent 定"的，是作者 2026-12-10 16:24:22 UTC 交托的那个 agent 定的（「这些问题你 run Fable agents 去决策好了」）；
      报告 `ai-artifacts/concept_B2_fable_decisions_2026-12-10/declaration_side_open_points.md`，一个 Opus agent 对着 `bb9e52d` 与转录的核对在 `checks/`，都不提交。
      - 块里的名字不随着走：作者定的名字空间的设计（同一处）。
      - xOF 随着走之后 `refuse_fill` 已批的两句改不改（上面"各有各的读者"）。作者。
      - 登记一条定义已经给出的 entailment（`field ?R ⟹ domain ?R`）：报警、忽略，什么都不存【Fable agent 定；文案要作者逐字批，没有批】。
        - 判断：`C = D`，或定义上 `C` entails `D`（到谓词 `concept` 的也在内），就是 `concept_reasoner.ML` 1284 的 `entails`，不另写。
          定义给出的 entailment 在声明 concept 时定下、之后不变，所以这个判断不随登记与合并的先后变。
        - 照他对多余的 `rewrites` 等式定的办（2026-11-30 10:44:45 UTC，会话 concept 0：「然后不报错，而是报警上述，然后直接忽略」）。
          核对指出与它相左的一条：他 2026-12-02 的原则（3.6："证明得了拒绝不是误杀的，两个模式下都拒绝、报错"）照字面读，这里该报错。两条摆给他。
        - "忽略"：不进登记过的各条，不添任何一对，距离照定义的；对它写 `del` 报 `Not a declared … rule:`。
          所以定义上隔两层以上的（`D` 是 `C` 的祖先的祖先），登记了也不把距离缩成 1；要告诉他。
        - 用户已经登记过的同一条再登记一次：不出声，一个命题只有一条（与 `join_entries` 并同一命题的两条一致）。
          登记过的各条经传递已经给出的一条（有 `A ⟹ B`、`B ⟹ C`，再登记 `A ⟹ C`）：照收、照存、不出声，那一对的距离取小的；
          它算不算多余会随登记与合并的先后变，删掉别的一条之后它还得在。
        - warning 只在登记作用到看得见的 theory 时印。文案的两个提案，两个 attribute、两种模式同一句：
          `Your rule⌂ is redundant and thus ignored, as "field" already entails "domain"`（agent 的；`C = D` 时印成 `"field" already entails "field"`）；
          `The rule "field ?R ⟹ domain ?R"⌂ is redundant and thus ignored`（照他那句 `The rewriting "…"⌂ is redundant and thus ignored` 的样子）。
          核对查出的：已批的文案里 `your rule` 只出现在拒绝文案的句中，没有在句首或 warning 里用过；用户可见的文字里还没有 "entail" 这个词
          （他自己提过用它：2026-11-26 06:43:16 UTC「…改成 "its concept does not entail the goal" 不比你这个清晰吗？」）；逗号后的 "as" 是新的写法。
      - `[concept_intro del]`、`[concept_extraction del]` 删一条登记过的 entailment：照包里别的 `del` 办，没有新文案【Fable agent 定；核过】。
        - 登记过的各条另存，按引理陈述的命题认；哪个 attribute 登记的不论，两个 `del` 都删得掉。删后各对由剩下的各条重算，只有删除付这个代价。
        - 没找到时照今天印 `Not a declared concept_intro rule:`（或 `concept_extraction`），什么都不改（`note_deletion`，1716-1725）。
          没找到的有：只由别的各条经传递给出的一对；被当作多余忽略的那一条；定义给出的 entailment。
        - 合并：登记过的各条取并，另一边还有时它回来，与 `simp del` 一样（他 2026-12-03 02:58:32 UTC「按你建议来」，3.6）。
          它已经让激活存下的条目不撤（2.3）；由登记过的各条算出的（各对，带着变量算好的东西）重算。
        - 证明里与 local context 里两个 `del` 今天就报各自已批的那一句（`concept_reasoner.ML` 1664-1670、1679-1688），不随这种形状变。
      - `[concept_intro!]` 写在这种形状上：照收，与不写 `!` 完全一样，不出声，没有文案【Fable agent 定；核过】。
        `!` 只定规则自己存进表里的那一条的标记；这种引理不存条目。entailment 只有距离，定义给出的也没有标记，每步 1。
        不拒绝也不报警：`!` 是用户声明"前提也能由结论推出"，包不核对；为一句可能是真话的声明报错是给这种形状开特例。
        没有做的：让带 `!` 的一步不计距离，那是新的设计元素，要作者定。
      - 等长的最短路取哪一条（合并的结果不能随 parent 的次序变）；数据放在 `Concept_Package`（`steps_in_search` 在那里读，它先加载）；
        存引理写出来的样子还是它的 form。concept B2 与施工的 concept B1。
      - `check_extraction` 对这种形状答"接受"；`tests/Reasoner/Arbitrary_Structure_Rules_Test.thy` 里 `fd` 那一行的预期跟着改。
      - 登记 `fd` 之后 `concept_instance` 第一阶段的一处变化【Fable agent 核为属实，一个 Opus agent 对着代码复核；读代码，没有跑】，要作者定一处：
        - 变化：第一阶段对另一个结构上的义务问 `has_applicable_rule`（`concept_instance.ML` 1046-1052；`concept_search.ML` 2086-2108），
          它经 `match_rule` 认"条目的 concept entails 义务的 concept"。`match_rule` 读用户登记的 entailment 之后，
          用户的规则 `mkfd: P ?x ⟹ fin_domain (mk ?x)` 在义务 `field (mk a)` 上就算可用。
          `P a` 关不上时 `field (mk a)` 原样留给用户，不再是 `field` 在 `mk a` 上的各条公理；`P a` 关得上时义务证掉；
          那条是实例自己的带 `if` 的规则时留下的是 `P a`；`mk a` 的声明的 concept 就是规则的 concept、规则又带 `!` 时留下的也是 `P a`。
          `fin_domain` 在定义上就是 `field` 的 refinement 时，今天的行为与此相同。
        - 管它的规矩：有可用的规则就交 `concept_fact`，证不出就原样留下（作者 2026-11-20 03:53 UTC，会话 concept A1；
          item rule 让可用的规则变多时他照留：2026-12-05 16:18:14 UTC「第 7 件接受」，2026-12-09 02:16:55 UTC 在会话 concept C 里
          「这个是我们最初定下来的东西，你为什么又要拿出来讨论？」）。
        - 要他定的：他 2026-12-07 04:45:34 UTC 对记录里的引理把这条规矩收窄成"只认带 `!` 的"（「好的，赞同只考虑带 ! 的」），
          理由之一是不带 `!` 的、不等价的引理会把证得出的公理换成证不出的义务。`fd` 本身就是不带 `!` 的、不等价的引理，是它让 `mkfd` 变得可用；
          那条收窄管不管这里，没有问过他。Fable agent 的读法是不管（对上的是 `mk` 自己键下、结论以常量开头的规则，C 区计划 5.1 第 4 步）。
        - 要拿回公理：声明实例之前对 `fd` 或那条规则写 `del`。
      - 测试的清单在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 8 节第 10 项；此前哪份计划里都没有。
  - **怎样声明**【作者定】：向前用的规则用 `[concept_extraction]`【2026-12-01 12:39:27 UTC，对"向前规则用哪个 attribute 声明"：「赞同 [concept_extraction]」】；
    `[concept_extraction]` 写在本该是 introduction rule 的引理上时报错并提示改用 `concept_intro`，不悄悄把它登记成 introduction rule
    （3.6 照他 2026-12-02 的原则改了一处：这处报错只在 strict mode 下；flex mode 下是报警、照用户标的向前用，仍不悄悄登记成 introduction rule）
    【他同一条问：「且 `[concept_extraction]` 会自己决定是作为前向规则还是不需要，普通的 intro rule 即可，对吗？」；
    12:48:20 UTC，对"报错并提示（concept B2 的建议），还是自动登记成 intro rule"：「按你建议来」】。
    `[concept_extraction]` 自己分得清的只是：第一个前提是 concept fact 的是向前用的规则，不是的是普通的 extraction rule。
    这处报错他后来又定了一次，仍是报错
    【13:32:08 UTC，引着 concept B2 13:17:34 UTC 那张表里"第一个前提是 concept fact，结论以常量开头（grp G ⟹ cgrp (center G)）"一行：「好的，那就继续报错」。
    concept B2 读作它取代他 13:28:45 UTC 的「定，两个 attribute 可以同写；同写时不报」，13:32:51 UTC 把这个读法告诉了他，他没有另说】。
    【2026-12-05 考古核出的一处（`verdict.md` 第 27 条）：那时"取代"的理由是再没有一条引理两个 attribute 都收；
    2026-12-03 改成 flex mode 之后，两个都收的引理又有了（flex mode 下 `[concept_extraction]` 报警、照写的用），「同写时不报」的情形回来了。
    这一处由 3.6"没有定的"第 3 项了结：两个 attribute 同写在一条检查不接受的引理上时照样报警或报错，一条规矩，没有特例
    （concept B2 在作者 2026-12-03 05:42:59 UTC 的委托下定，3.3 第 5 项）。】
  - **结论不是 concept fact 的那一种允许向前用**【concept B2 定，在他的委托下：12:39:27 UTC「允许是好的，但我担心有代价。我交给你自决了」；
    定在第二个小组的报告之后，报告的建议相同，concept B1 没有异议；13:40:53 UTC 连同下面的代价报给了他】。
    代价：这种引理的结论里造了新结构、又有 extraction rule 把它变回前提那个 concept 的 fact 时，转一圈被扣，带循环的 warning
    （`fr: grp ?G ⟹ sub cgrp (center ?G) ?G` 配上 `e: sub ?C ?H ?G ⟹ ?C ?H`：得到 `sub cgrp (center G) G`、`cgrp (center G)`、`grp (center G)`，在那里 `fr` 被扣）。
    这与他 13:32:08 UTC 定报错的 `center_comm` 是同一种循环；区别在退路：`center_comm` 有 `[concept_intro]` 这一种更好的写法，结论是关系的引理没有。
    拒绝它的话，用户要为每个构造、每条由它推出的关系各写一条 `[simp]` 引理（如 `normal_sub (center G) G`）【第二个小组的攻击 3 第 5 节，论证的】。
  - 向前用的引理的结论因此是两种之一。
    一种是 concept fact，说的是第一个前提的结构项里的一个结构变量，而那个项是一个构造（把构造拆开，`pg: group (prod ?G ?H) ⟹ group ?G`）。
    说第一个前提的那个项自己的（`fdc`、`fd`）与 concept 前提都只写在结论的变量的视图上的（`ringI`）不是向前用的规则
    （结论后面还有 concept extraction 要做的地方照标准做法做，本节开头），见下表。
    另一种不是 concept fact（`grp ?G ⟹ normal_sub (center ?G) ?G`）；它的产物由 extraction rule 接着拆。
  - 各种形状在两个 attribute 下：

    | 引理（除末行外第一个前提都是 concept fact） | `[concept_intro]` | `[concept_extraction]` |
    |---|---|---|
    | 结论是 concept fact，结构项以常量开头（`center_comm`、`units_group`、`C ?S ⟹ D (C.q ?S)`） | introduction rule，照旧 | strict mode 拒绝，文案说出 `concept_intro`；flex mode 报警、向前用（3.6） |
    | 恰好是 `C ?S ⟹ D ?S`（`fd`） | 登记成一条 entailment（上面） | 登记成一条 entailment（上面） |
    | 结论是裸结构变量上的 concept fact，某个前提是同一个变量上的 concept fact，上一行之外的（`fdc`；前提排第几、带不带别的前提不论） | 登记成由搜索在目标处试的引理 | 同左，做同一件事 |
    | 结论在裸结构变量上，concept 前提都只写在这个变量的视图上（`ringI`、`cringI`） | 登记成由搜索在目标处试的引理，与普通的 concept intro rule 一样用 | 同左，做同一件事 |
    | 结论是 concept fact，说第一个前提里的一个结构变量的一部分（把一个构造拆开，`pg`），上一行之外的 | 拒绝；在 theory 里文案提示 `concept_extraction` | 向前用 |
    | 结论不是 concept fact（`grp ?G ⟹ normal_sub (center ?G) ?G`） | 拒绝，已批的文案 | 向前用；3.6 的检查不接受的，flex mode 报警、strict mode 报错 |
    | 结论是 concept fact，说一个第一个前提里没有的变量（`grp ?G ⟹ iso ?G ?H ⟹ grp ?H`） | 拒绝，已批的文案 | 拒绝（新文案） |
    | 第一个前提不是 concept fact（`sub ?C ?H ?G ⟹ ?C ?H`） | 照旧 | 普通的 extraction rule；3.6 的检查不接受的，flex mode 报警、strict mode 报错 |

  - 结论以常量开头的引理倒着用就够：搜索按那个常量找得到规则，每一层都证得出（`cgrp (center (center G))` 由 `center_comm` 用两次证出，不转圈，没有 warning）；
    规则登记时结论已经被拆过一次，结论的列表给出的东西带着规则的前提存下了（2.2），所以结论的部件也证得出。
  - 新的一处拒绝【concept B1】：结论是 concept fact 时，它的结构项头上的变量必须出现在第一个前提里；
    否则产物的头是 schematic 变量、被丢掉，规则永远给不出东西。把关系写在前面的 `iso ?G ?H ⟹ grp ?G ⟹ grp ?H` 是普通的 extraction rule，照旧。
  - 放过的一个角落：结论的结构项应用了一个来自第一个前提的变量（`grp (mk ?F) ⟹ grp (?F 0)`）。`[concept_intro]` 拒绝它；向前用时没有拒绝它的理由。
    所以"向前用的规则从不造出结构项"不成立，本节不这样说。
  - 在 concept 的块里：`lemma (in fin_domain) fd [concept_extraction]: "field \<S>"` 登记到 theory，导出成 `fin_domain ?S ⟹ field ?S`；
    它恰好是 `C ?S ⟹ D ?S`，所以登记成一条 entailment（上面），对搜索与激活相当于事后证明的 `sublocale fin_domain ⊆ field`；
    导入不随它来：导入只读查找链上的表，`C` 的实例不因此得到 `D` 的规则的副本（E 区计划 5.3"导入带来什么"）。证明里写 `[concept_extraction]` 照旧报错（3.4）。
    E 区不抄 `[concept_extraction]` 的规则；导入经 `add_system_entries`，向前用的规则在那里本来就起作用。
  - 激活不跳过向前用的规则对得上的条（下面"一次激活里"；作者 2026-12-06 08:02:45 UTC 确认）。2026-11-28 那版设计里层次上的检查留着（下面）；声明规则时补全存下的条目的两步都留着；计数与循环照 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节、5.7。
  - 没有采纳的（各自的反例在第一个小组的报告第 4 节）：什么形状都可以由用户选成向前用（本节此前的设计：`center_comm` 向前用只给一层，
    每条 `grp` fact 上一条关不掉的 warning，下一层不在手上）；只收"结论就是前提的结构项"（`pg` 与结论是关系的引理两个 attribute 都不收）；
    由 `[concept_intro]` 自己认形状（结论不是 concept fact 的仍要 `[concept_extraction]`，向前用的规则于是有两个入口）；
    不要向前用的规则、让用户往 `concept_entailment` 里添 entailment（上面"`C ?S ⟹ D ?S` 这一种形状"一条）。
- 声明这样一条规则时，已经存下的条目要补上它的结果
  【作者 2026-11-28 10:54:46 UTC 直接对 concept B1（与"要做"同一条消息）：「为这类规则放宽 11-27 04:25 的「后来的声明不重做早先 fact 的激活」」；
  2026-12-02 02:51:22 UTC 他又定了要补（下面"规则声明在它管得到的 fact 之后时"），怎样补在设计】。别的东西仍照 2.3：存下的不重做。
- 怎样不让它不停（2026-11-28 那时的例子是 `grp G ⟹ grp (center G)`；这条引理现在只作 `[concept_intro]`）由小组迭代设计，他不逐项定
  【作者 2026-11-28 11:07:11 UTC，对"一条链上这类规则至多用一步"：「我感觉代价有点大，对功能性是有影响的；但我不确定。我不是很想做决定，
  我建议你启动 Opus agent team 去迭代设计与讨论，寻找最佳最优雅的方案」】。
  它并进了 assumption destruction 怎样结束的设计，归 concept B1。结果在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 5.7：
  向前用的规则的步进循环探测的一段，转回自己身上的规则只转一圈；"一条链上这类规则至多用一步"不做。
  它的代价他批了【2026-12-01 05:52:59 UTC 直接对 concept B1，原话在那份文件 5.7】。
  规则的范围收窄之后，典型的循环是"规则加上列表里的一条"：`hd: grp G ⟹ has_derived G`，`has_derived` 的定义给出 `grp (derived \<S>)`；
  `assume "grp G"` 得到 `has_derived G` 与 `grp (derived G)`，探测在那里扣下 `hd`，`has_derived (derived G)` 不在手上，有一条 warning；
  要下一圈，把 `grp (derived G)` 交给包【concept B1 2026-12-01 08:45:34 UTC 报给了他，他 12:28:54 UTC 交给它自决】。
  `has_derived (derived G)` 证不证得出，看用户有没有给这一圈写倒着用的规则：没有时证不出；
  有 `dr [concept_intro]: grp ?G ⟹ grp (derived ?G)` 时每一层都证得出：登记 `dr` 时它的结论被拆、向前用的规则开着，`hd` 在那里存下 `grp ?G ⟹ has_derived (derived ?G)`
  【第二个小组的报告第 3 节，论证的；concept B1 2026-12-01 13:41:23 UTC：照它读是对的，要 5.7 的条件 3 照它当时的裁定改（那份文件 5.7），
  做 5.7 时是必过的测试；没有跑过】。
- **概念上可以把激活列表与向前规则说成一件事：激活列表就是"定义给出的那些向前规则，预先算到头的结果"。实现上留着列表**
  【作者 2026-12-01 06:57:10 UTC：「赞同概念上可以把它们说成一件事：激活列表就是"定义给出的那些向前规则，预先算到头的结果"。实现上留着这张表」】。
- **激活列表不因用户声明的向前规则而变**【concept B2 定，在他的委托下：2026-11-30 15:53:26 UTC「> 激活列表不因向前用的规则而变／交给你自决了，最好 run Opus agent team 讨论」。
  依据是一个 Opus 小组（三个分析、三个攻击、一个裁判）的报告 `ai-artifacts/concept_forward_rule_list_report_2026-11-30.md`（不提交）：
  三个分析与裁判一致，concept B1 的看法相同。
  他 2026-12-01 06:57:10 UTC，引着"算一个 concept 的激活列表时，要不要把'向前用的规则'的结果也算进表里"：「那么按你提议的这个概念来」。
  concept B2 把这一句读作"列表只收定义给出的，用户声明的向前规则不算进列表"，06:58:18 UTC 把这个读法告诉了他；
  他 07:16:03 UTC 引着这个读法：「好的」】。
  （"定义给出的"在这里包括 header 的假设经声明 concept 时看得见的普通 extraction rule 拆出来的，2.3；不包括的只是向前用的规则的结果。）
  它与他 2026-11-21 09:44 的一句话字面上不合：「确认：定义 concept 时，header 里每条 assumes 都走 assumption destruction，用当时看得见的 extraction rule；
  走到的 concept fact 进激活列表…」。向前用的规则现在也用 `[concept_extraction]` 声明，先于 concept 声明的那些字面上在"当时看得见的 extraction rule"之内。
  照上面的读法，那句里的"extraction rule"不包括向前用的规则。`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 5.7 靠着这个决定（列表里的一条是一条固定的定理）。
  - 一个 concept 的列表在声明它时算一次，算的时候向前用的规则关着；之后不改：后来声明这样的规则时不改，两个 theory 合并时也不改。
    登记记录里的引理或用户登记的 entailment 时也不改【作者 2026-12-10 15:16:16 UTC 在会话 concept B1 里「第二层不做」；
    `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7 末的列表】。
  - 关掉它们的是遍历的一个参数，只在 `declare_activation` 里设；就是激活口子的修补给那次遍历加的那一个（defining-context 计划第 2.3 节）。
    所以"列表不取决于向前用的规则"在唯一写列表的地方由构造成立。
  - 规则在 fact 出现的地方起作用（下面"一次激活里"）。
  - 理由：这类规则无论如何要在 fact 出现时用，有两种情形列表管不到。
    规则声明在 concept 之后时，它不补进早先的列表（2.3）。
    规则只对得上实例上的 form 时，列表里的条在变量上对不上它：`pg: group (prod ?G ?H) ⟹ group ?G`，`X` 的列表里是 `group (X.P ?S)`；
    到了实例 `x0`，`X.P x0` 化成 `prod G0 H0`，才对得上【那份报告的例子用的是一条结论以常量开头的规则，它现在只作 `[concept_intro]`；concept B2 换成了这一条】。
    既然 fact 出现时的那一步少不了，再把结果写进列表就是第二套机制（声明规则时与合并时补全每张列表、每张抄了它的列表、每条按旧列表存下的条目），用户什么都不多得；
    写进去的条目要么是重复的，要么让循环多转一圈；列表还会取决于规则与 concept 谁先声明。

事实：
- 只在一个证明里有效的向前用的规则不存在：`[concept_extraction]` 只在 theory 里登记规则（3.4）。
  所以一个证明里规则是固定的，证明里的每条 fact 都出现在它看得见的每条向前用的规则之后，上下文那一部分从不需要补全；
  声明一条向前用的规则时已有的"早先的 fact"只有 theory 里存下的条目。
  例外是 `context … begin … end` 这样的块：块里声明的规则登记到背景 theory（`register_extraction` 在 local theory 的各个 level 上什么都不做），
  块打开时由它的 `assumes` 放进上下文部分的东西不会补上这条规则的结果
  【方案评审读代码；concept B1 2026-12-10 跑出来了，构建 2733：块里从假设证出 `mon M` 并声明成 `[concept_extraction]` 之后，
  块的余下部分里目标 `mon M` 证不出，把假设再交一次就证得出】。
  补还是不补，作者 2026-12-10 16:36:08 UTC 交给一个 Fable agent 定，代价由他签；与记录里的引理、用户登记的 entailment 的同一个口子一起定
  （Fable agent 的报告与代价在 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 8、第 13 节，作者没有看过）。
- 一个 concept 的激活列表只在它声明时写一次（2.3）。他 2026-11-20 16:53:37 UTC 的「赞同」（带一个 concept 前提的 `[concept_intro]` 规则不进激活）
  照字面成立：`[concept_intro]` 规则不进列表，也不是向前用的规则；
  激活一条 fact 时，结论后面还有 concept extraction 要做的地方照标准做法做（本节开头，作者 2026-12-10 定）。向前用的是 `[concept_intro]` 收不下的引理。

**设计**【没有实现。委托给 concept B2 的是两问：上面"列表变不变"，与结论不是 concept fact 的引理要不要向前用（上面）。
规则在哪里起作用、声明时与合并时怎样补全，出自 2026-11-30 那份关于列表的报告，属于 concept B1 的设计：
循环裁决以它为底（裁决 2.3 的第 3 处缺口）；它写在这里，concept B1 没有另说。
怎样数、怎样停归 concept B1（`CONCEPT_DESTRUCTION_ENDING_PLAN.md`）。下面的代价，除了收窄的第一条（他 12:48:20 UTC 接受），作者还没有批】。
施工不等新类型层、reasoner、搜索的协同提交，在 concept B1 的移植上做【concept B1 2026-12-03：挡着它的只有它的时间】，分四块：
- 在一条 concept fact 上用规则，连同计数与上限（下面"一次激活里"）：不缺什么。先做成一份测量用的拷贝，带三个开关
  （列表里的条存下还是登记成倒着用的规则；用哪个上限、数什么；`fdc` 这类引理向前用还是由搜索在目标来时试），量"迭代小组的结果"里要问作者的三件。
  【三件都量过、他 2026-12-05 都定了：登记成规则（02:39:42）、新数法（04:26:44；默认值 13:49:33 降到 100 与 50）、`fdc` 后向（06:09:01）；
  下面"那三件量过了"。】
  没有下一块时，经过规则的循环由上限结束。
- 经过 concept fact 的循环探测（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 5.7）：设计与代价都定了；它的条件 1 要 concept A1 的类型层添一个函数
  （化成 form 会不会改一条 concept fact，现在与以后各轮），做到时向它要。5.7 留给运行定的七处、与"规则声明得晚多转一圈"的那一例，那时跑。
- 恰好是 `C ?S ⟹ D ?S` 的引理登记成 entailment：细节大多定了（3.5 那一条），没有实现；在那之前这种引理照今天拒绝。
  它在倒着用的引理（`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.2）之后紧接着单独做，先对着当时的代码重核设计；做完之前不发布（那份文件第 8 节第 6 项，作者 2026-12-10 定）。
- 规则声明得晚时的补全：怎样补是候选（下面），第一版照此前的做法做在一个开关后面。
  设计稿另有一条补全的规矩，管记录里的引理与用户登记的 entailment：`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 8 节（作者没有批）。
它在 concept B1 的队列里排在 simp 的前提的缓存、检查的收尾之后。

走一遍的例子【报告第 0 节的例子，那里用的是 `fd`；concept B2 2026-12-03 换成仍然向前用的 `fdc`，各步的产物因此多带一个前提；论证的，没有跑】。
`domain` 与 `field` 是同一个类型上的两个 concept，谁也不给出谁；`fdc [concept_extraction]: domain R ⟹ finite (carrier R) ⟹ field R`；
concept `od` 给 `domain` 加了字段，所以有自己的类型，它的 parent 是视图 `od.domain`，列表里有带标记的一条 `domain (od.domain ?S)`。
1. 声明 `fdc`：它的结论说的是 `?R`，一个 schematic 变量，搜索没有键可以找到它，所以它是向前用的规则。
   写成 `[concept_intro]` 会被拒绝，文案提示 `[concept_extraction]`（3.4 末的那一句草稿）。
2. 证明里 `assume "domain R"`（交给了包）：`fdc` 对上，产物是带前提的 fact `finite (carrier R) ⟹ field R`；它作为带前提的条目进表（3.1），
   在这个前提之下用 `field` 的列表激活。目标 `field R` 由它证出，留下条件 `finite (carrier R)`，消条件时当场证。
3. 声明 `od`：算它的列表时向前用的规则关着，列表里没有 `field` 的东西。登记它的视图规则 `od ?S ⟹ domain (od.domain ?S)` 时向前用的规则开着，
   `fdc` 做出条目 `od ?S ⟹ finite (carrier (od.domain ?S)) ⟹ field (od.domain ?S)`，存下。`fdc` 若声明在 `od` 之后，声明 `fdc` 时的补全存下同一条。
4. 证明里 `assume "od S"`：带标记的条在闸后面，不实例化，`fdc` 什么都看不见。目标 `field (od.domain S)` 仍证得出：
   它的键是 `od.domain`，照字面对上第 3 步存下的条目，前提 `od S` 在手上，`finite (carrier (od.domain S))` 留作条件。它证得出，但不在手上。
5. 实例 `x0 : od` 接在 family 成员 `zp : domain` 上，`od.domain x0` 化成 `zp`：激活 `od x0` 把带标记的条实例化、化成 `domain zp`，
   它是一个节点（存不存都是）；`fdc` 在那里做出 `finite (carrier zp) ⟹ field zp`，连同它的列表存下。
   目标 `field (od.domain x0)` 化成 `field zp`，表里有那一条，留下条件 `finite (carrier zp)`。
6. `fdc` 声明在 `x0` 之后时，声明 `fdc` 的补全在存下的 `domain zp` 上做出同样的东西。

**一次激活里**（各处一样）。对一条放进表的、新的 fact `C t`，`C` 的列表的每一条：
- 不带标记的条：照旧；它的结果是一个节点。
- 带标记的条，快的那一步与闸都不跳过的（reasoner 计划第 7 节"闸"；已提交，`contrib/concept` `b4373ba`）：实例化、化成 form。
  存不存照 defining-context 计划第 2.3 节的比较；不管存不存，它化成的 form 是一个节点。
- 带标记的条，被快的那一步或闸跳过的：什么都不做，它不是节点，向前用的规则看不见它。
  `b4373ba` 起，这一条或 `t` 里有实例常量不再让闸一律不跳过；只有快的那一步不跳过写着实例常量的条（reasoner 计划第 7 节第 6 项）。
  **向前用的规则因此要两样东西，与它一起做出来**（它没有提交，提交了的闸里没有这两样）：
  声明时的补全，是硬要求；向前用的规则对得上的条，激活不跳过（下面"这一处由作者给的规矩定"）。
  【补全：作者 2026-12-06 05:20:48 UTC 在会话 concept B1 里「好，赞同」，答的是 concept B1 带着跑出来的例子提的
  "闸照旧跳过这些条；向前用的规则在它们上面的效果靠声明时的补全，补全是向前用的规则的硬要求，两样一起做出来"；
  其中"闸照旧跳过"后来对向前用的规则对得上的条换成了不跳过。本会话在它的转录里核过。
  05:21:39 UTC：「最后报告给我代价和收益，除此外的细节就交给你自决了」（交 concept B1）】
  - 有补全、或向前用的规则声明在那个 concept 之前（登记视图的规则时就得到）时：结论是 concept fact 的规则，它的结论在被跳过的条上证得出而不在手上
    （上面例子的第 3、4 步；论证的，要跑才定）；结论是关系的规则，存下的只是 extraction rule 从那条关系接着拆出来的 concept fact，
    关系本身既不在手上也证不出（搜索不证关系）【第一个小组的报告 5.4 第 3 项，论证的】。
    没有补全时，经视图得到的 fact 上向前用的规则不起作用。
  - 跑出来的【concept B1，`port/lookp/forward_loss/REPORT.md`，测量拷贝 `port/concept.forward2`，builds 1601 至 1604；本会话没有重跑】。
    库里先声明 concept `ring`，再声明 `cg_relk [concept_extraction]: comm_group G ⟹ relk G` 与 `relk_ex [concept_extraction]: relk G ⟹ kc G`：
    - 交 `ring R`，目标 `kc (ring.add R)`：作者 2026-11-30 批的闸之下证不出，没有闸时证得出。所以这个口子早于 2026-12-05 的两处改动。
    - 交 `wrap (mk.wrap R)`，同一个目标：批的闸之下证得出，第二处改动之后证不出。
    - 同样形状的 concept 声明在规则之后：闸之下证得出（登记视图的规则时存下了）。
    - 手工做补全（规则之后把 `ring ?S ⟹ comm_group (ring.add ?S)` 再登记一次，约 1 毫秒）：上面每个目标在每种闸之下都证得出。
    - 补全之后仍没有的：关系本身不在查找表里；以它为前提的目标证得出，但留着那个前提。
      【作者 04:42:17 UTC：手上的 fact 用来消 concept intro rule 的前提，「其实不是特别重要」；
      04:41:27 UTC：关系的目的是之后从中抽取 concept fact，重要性等同于 concept fact】
      例【concept B1 跑的，同一份报告】：目标 `group (qq (ring.add R))` 经 `rels (cn G) G ⟹ group (qq G)` 证到只剩那条关系；
      `rel2 H G ⟹ relk G ⟹ kc H` 之下交了 `rel2 H (ring.add R)`，目标 `kc H` 证到只剩 `relk (ring.add R)`。
    - **这一处由作者给的规矩定**【2026-12-06 06:13:28 UTC 在会话 concept B1 里；本会话在它的转录里核过】：
      「我认为"声明时把两条规则接成一条，登记成向前用的规则"如果你 run an Opus agent (team) 能证明是安全的不丢东西，那么我是可以接受的；
      否则建议闸不跳过这样的条」。
      - 规矩里的"接成一条"：把带标记的条 `C0 ?S ⟹ D (u ?S)` 消解进向前用的规则 `F` 的第一个前提，得到 `C0 ?S ⟹ B1′ ⟹ … ⟹ Q′`，
        声明时登记成一条向前用的规则，激活 `C0 t` 时照常用。concept B1 手工试过的就是这一种（视图的规则接上 `F`）。
      - **验证的小组判：不能证明安全**【concept B1 起的 Opus 小组，`ai-artifacts/concept_forward_derived_rules_2026-12-06/ruling.md` 第 1 节；
        三个辩护都认了第一条理由；读代码与论证，没有跑】：
        - 接成的规则用在这一条在 `t` 上的实例上，标准做法用在这一条的 selector-normalized form 上。两者只在激活跳过了这一条、它的前提链上又没有化成 form 而变了的条时相同。
        - 所以在实例的项上、在闸化成 form 的条上，它把标准做法的工作再做一遍：多给对的 fact、计数多、可能先撞上限。
          **跑过了**【concept B1，build 1662，`port/lookp/forward_loss/REPORT.md` 4b、4c 节；本会话没有重跑】：实例的项 `od x0.od` 上，
          没有接成的规则时标准做法与闸都是 3 批、7 个产物、计数 26、不留工作的最小上限 24；手工加上 `cg_relk` 接成的规则后 5 批、12 个产物、计数 30、最小上限 28，
          多出三条标准做法不给的关系（如 `relo x0.od`）。所以上限在 24 到 27 时，标准做法做完，接成的规则做不完。
        - 前提链上有一条化成 form 而变了时它会丢东西：裁判论证的，跑的时候没有出现（build 1663，`ring (kk.r X)` 的例子三种写法下都证得出，只多一条没化简的关系），所以只算论证的。
        - 要它准确，就得把它绑在激活自己的记录上，再加一份单独存的状态、它的删除、合并、过滤与循环检测，靠手工保持一致：安全与干净不能兼得。
      - **所以照规矩的后半句：激活不跳过向前用的规则对得上的条**（裁判第 5 节的写法）：
        - 快的那一步、闸、item rule 都不跳过这样的条：某条向前用的规则照测量用的拷贝里 `batch_of` 查规则的方式（直接或经 entailment）对得上这一条在 `t` 上的结论。
        - 结论在激活为这一条记下的项上读：闸读它的标记的视图套在前提的记录上；快的那一步与 item rule 读这一条在 `t` 上的实例。
        - 这样的条照标准做法实例化、化成 form、用向前用的规则。
        - **作者确认了**【2026-12-06 在会话 concept B1 里：07:59:16 UTC 问「你决定了“向前用的规则对得上的条，激活不跳过”了吗？」；
          concept B1 答是，并说明四点：它属于向前用的规则的设计、今天的闸里没有它；它改了 05:20:48 那一句；补全仍要做；代价当时还在量。
          他 08:02:45 UTC 答「很好，还有什么需要我回答/决策的问题吗？」，concept B1 当即说它把这句当作确认，他没有异议。本会话在它的转录里核过】。
      - 它只对向前用的规则对得上的条取代上面 05:20:48 批的"闸照旧跳过这些条"，以及 concept B1 此前定的
        "为向前用的规则放松闸（把这样的条实例化成一个不放进表的节点）不做"。
        声明时的补全仍是硬要求：theory 部分存下的条目没有证明去激活它们【裁判第 6 节第 5 项】。
      - **代价量过了**【concept B1 的一个 agent，`port/lookp/d1/REPORT.md`；测量用的拷贝 `port/concept.forward3`（`forward2` 加一个开关），
        builds 1670 至 1683，都在本机量；concept B1 对着输出文件核过主要的数，报了作者；本会话读了报告，没有重跑】：
        - 功能：252 行、四种闸的设置下，打开之后手上的关系、证出的目标、条目、批数、产物、计数都与不设闸相同。
          只有登记的条那 16 行不同：那里"不设闸"本身不是标准做法，打开之后与标准做法存下的样子相同。
          裁判的两个例子：`reln X` 在手上、`kq (kk.M X)` 证得出，没有接成的规则那种多出来的没化简的关系；`od x0.od` 上什么都不跳过，计数与最小上限同标准做法。
        - 时间随库里向前用的规则对不对得上而定。有规则对得上的库（`gcar`、`gcen` 经 `comm_group → group` 对上 `comm_group (ring.add R)`）：
          六段证明各交一次 fact，合计 4.47 变 5.39 毫秒（1.20 倍；不设闸是 5.88），其中"有限整环"那一段 0.13 变 0.86 毫秒（不设闸 1.19）；
          整段证明里，只有每次调用都由 simp 把 fact 拆开的那种写法慢 7%（两次构建都是），别的写法在离散之内。
        - 有规则挂在那个 concept 上、但没有一条对得上的库（每条被跳过的条多一次查找），与没有向前用的规则的库：都在离散之内。
        - 没有定下来的：开关关着时这份拷贝比 `forward2` 慢不慢（量到 +3% 至 +8%，而同一份拷贝两次构建之间就差到 9%）。
          没有覆盖的：快的那一步与提交了的闸本身（拷贝里两样都没有，它的"new"用的是提交了的闸的预测）、上限、补充激活。
      - 本节末尾"没有定的"里那一问（前提里写着 selector Simpset 会改写的常量的规则要不要也对着化成 form 之前的实例匹配）照旧没有定【裁判第 6 节第 1 项】。
      - 他同时说明【同一条】：「我说脏是担心现在整个优化，concept extraction 整个系统变脏了」。
    - 把一个构造拆开的规则（`group (gprod ?G ?H) ⟹ group ?G`）不受闸影响，有闸没闸都用上。
  - 这几例是补全的测试。没有跑的：补全的代码（手工挑的是那一条；真正的补全要自己找出所有对得上的 concept intro rule）、它在一个库里的代价、
    theory 合并时的补全、第一处改动（测量拷贝里没有它）。
  - 他定这件事时的原则【04:52:37 UTC】：「我们现在是要优化 concept extraction 而不是把整个功能都砍没了！功能是要有的！」
    所以用户的规则给得出的东西丢了，不是可以拿去换时间的代价。
  - 他把细节交 concept B1 自决时给的标准【05:22:33 UTC】：「功能性上的代价需要能 justify 此功能性上的缺口很罕见，只在不合理的情况下出现」。
- 每个节点上，对得上的那一批向前用的规则都用，产物是下一轮第一阶段的节点。表里已有一模一样的条目的节点不做这一批（那条条目已经得到过它们）；
  一次遍历的根是例外，它总是做（那份文件 5.7 的修补；根是用户再要一次这条 fact 的结论的地方）。
- 一批只在有规则对得上时才开始；没有规则对得上的列表里的条什么都不开始，它的代价只是列表条数里的那一条。
- 不放进表的节点不是新的种类：关系 fact 本来就是节点而从不是条目。
- 算列表之外，向前用的规则还在两处关着：selector Simpset 里面；落在一条登记的规则自己的变量上的 fact。
- 声明 concept 时登记的各个视图（2.2）经 `add_system_entries` 进表，那里向前用的规则开着：
  条目 `od ?S ⟹ finite (carrier (od.domain ?S)) ⟹ field (od.domain ?S)` 存下，不管 `fdc` 声明在 `od` 之前（登记时得到）还是之后（声明规则时补上）。
- 层次上的检查（2026-11-28 那版设计的，留着）：一条规则不用在 fact `D′ t` 上，若它的结论是同一个结构项上的 `E t`，而 `E` 就是 `D′` 或 `D′` 的祖先。
  没有它，`fdc: domain R ⟹ finite (carrier R) ⟹ field R` 会在每条 `field t` 上放一条更弱的 `finite (carrier t) ⟹ field t`，并在它之下把 `field` 的整张列表再激活一遍。
- 用户登记的 entailment 够得着的 concept 的列表也用（作者 2026-12-10 07:52:00 UTC 定，上面"迭代小组留下的四件"里那一条）；记录里的引理也一样（09:18:12 UTC）。
  怎样用（只用多出的条，照上面几条办；12-06 那条规矩推到它们对 fact 的前提上）：
  `CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 3.7 第 1、第 4 点，设计稿，作者没有批。

**规则声明在它管得到的 fact 之后时，给已存的条目补上它的结果：定了**【作者 2026-12-02 02:51:22 UTC：「那就补」】。
设计稿另有一条补全的规矩，管记录里的引理与用户登记的 entailment：`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 8 节（作者没有批）。
怎样补代价最低，小组的报告回来了（裁判的报告 `ai-artifacts/concept_late_rule_completion_2026-12-02/report.md`，不提交）；它的建议是候选，没有定：
- 他问的"扫库是不是扫 intro table、能不能用索引加快"：是对 intro table 的 theory 部分走一遍；不用索引。
  看一条条目的 concept 对不对得上只是一次查表；原先贵的是每条对得上的条目上各做一次完整的拆与激活。建议去掉那份工作，而不是把条目找得更快。
- 声明一条向前用的引理时，带着它自己的变量、把前提挂在上面，把它拆一次；搜索用得上的结果存成带着引理前提的规则，只存一次
  【他 2026-12-02 03:03:46 UTC「副本先带着变量做好、存着，不声明进全局」与 02:40:10 UTC「你就增加了一条新的 rule 而已，直接作用就好了」，报告引的】。
- 之后每条它对得上的存下的条目只做实例化：把引理其余的结果代入、化成 form、存下，不遍历、不激活。
  fact 登记在引理之后时、theory 开头各 parent 不同时，做的是同一个实例化；theory 开头读各 parent 就知道哪条条目缺哪条引理，不要"记录取交"。
- 结论是 concept fact、说的就是 concept 前提的那个结构变量的引理（`fdc`；HOL-Algebra 的 `group_comm_groupI`、`cring_fieldI`）：报告建议根本不向前用，
  由搜索在目标问到结论的 concept 时试它；什么都不存、不补，声明的先后不起作用。代价：它的结论在证明里从不在手上（`simp`、`auto` 经 simproc 够得着，`blast` 不行）。
  理由的例子：`group_comm_groupI` 若照补全做，每条存下的 `group` 条目上多一条带条件的 `comm_group t`，此后每个 `group t`、`monoid t` 的目标都要为那个交换性条件跑一次 simp。
- 丢的一种：声明在这条引理之后的 extraction rule 进不了这条引理的结果，登记在两者之后的 fact 上也一样。
- 它要问他的两件（实例化式的补全改他 2026-11-27 06:04 的一处；`fdc` 这类引理不向前用）并进了下面"迭代小组的结果"，在新的类型层上量过之后问。
  【第二件他定了：后向（2026-12-05 06:09:01 UTC）。第一件：补全必须做、与向前用的规则一起做出来，他 2026-12-06 05:20:48 UTC 确认了
  （上面"一次激活里"）；怎样补代价最低仍是候选，细节他交 concept B1 自决、要它最后报代价和收益。
  2026-12-10 起，这类引理在结论后面还有 concept extraction 要做的地方照标准做法做（本节开头）；
  它声明得晚时的补全见 `CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 8 节（设计稿，作者没有批）。】
下面三段是此前的设计，定下新的之前不动。

**声明一条向前用的规则时**（补全存下的条目）：
- 在一次 `register_theory` 调用里做完，算在调用之前的 theory 上（2.1）。
- 每条存下的条目，它的 concept 是规则的前提的 concept 或其下的 concept、它的 fact 对得上规则的前提：做出产物，在这条条目的 `fact_context` 里拆，用全部规则，链上先放着这条新规则。
- 每条存下的条目，它的 concept 的列表里有这条规则对得上的带标记的条：把这些条在这条条目上实例化、化成 form，作为不放进表的节点，在那里用规则。
  激活口子的小组要的"也够得着没有存下的带标记的条"（裁决 1.6 与第 4 节第 7 项）由这一步做到。命题相同的只做一次。
- 放进表的都存下，带着来源条目的前提。
- 计数：规则够得着的每条存下的条目一个计数。warning 是每条条目一条还是每次声明一条，concept B1 定。被上限拦下的，归"theory 层被拦下的工作"的设计（3.3 第 4 项）。

**合并两个 theory 时**：
- 列表：什么都不做。一个 concept 只在一个 theory 里声明，列表从不改写，各个 parent 手里是同一张。规则取并，条目照旧合并。
- theory 开头的一个钩子（`Theory.at_begin`）为每个 parent 的条目补上别的 parent 的向前规则的结果；做的是声明规则时的同一件事。
  它读一份记录："哪些向前规则的结果，每条存下的条目都已经得到过"：声明时加进规则的键，合并时取交。记录里有了全部规则，钩子就什么都不做。
  这份记录放在 intro table 的 theory 部分的那同一个值（`Static`）里，由写那一部分的那一个函数写（2.1、2.2）；`Static` 的合并是一个函数：条目取并，记录取交
  【concept B1 2026-12-01 14:22:40 UTC 的裁定；设计的，没有跑过】。
  它不能是自己的一项 theory 数据：Isabelle 合并一种数据时只看存着这种数据的 parent，只有一个 parent 存着时原样取它的值、不调合并函数
  （`Pure/context.ML` 的 `merge_data`；"声明时补全"的小组读出来的，concept B1 读了同样的几行）。
  下面的例子里 B 从没写过这种数据，C 会原样拿到 A 的记录，钩子什么都不做，`finite (carrier zb) ⟹ field zb` 永远做不出来。
  放在 `Static` 里时：存着条目的 parent 都带着记录，参加取交；没有 `Static` 的值的 parent 没有条目，没有东西要补，原样取另一个 parent 的值是对的。
  例：A 有规则 `fdc`，记录 {`fdc`}；B 有 `zb`，记录 {}；C 取交得 {}，开头的钩子对每条条目用 `fdc`（A 的条目上得到的是已经存着的），再把记录置成 {`fdc`}。
  先例：Isabelle 的 `Plugin`，与内核在 `Theory.at_begin` 里补全 class relation 的做法。
  - 删掉一条规则时，它的命题也要从这份记录里去掉【concept B1 的计划评审 2026-12-10 查出，`plan_review_ruling.md`，不提交；读 `bb9e52d`，没有跑】：
    今天 `unregister_theory` 原样留着记录（`completed = completed`，`concept_reasoner.ML` 963-965）。
    例：A 里删掉 `fdc` 之后又存下条目，B 仍有 `fdc` 与记录 {`fdc`}；C 合并时 `fdc` 照 `simp del` 的规矩回来，记录取交仍有 `fdc`，
    钩子什么都不做，A 在删掉之后存下的条目永远得不到 `fdc` 的结果。照已定的"那就补"（作者 2026-12-02 02:51:22 UTC），去掉那一项，钩子就补上。
- 不在合并时补的话：C 导入 A（规则 `fdc`）与 B（实例 `zb : domain`）；`finite (carrier zb) ⟹ field zb` 在哪个 parent 里都没有存下，
  C 里的目标 `field zb` 证不出，除非用户把 `domain zb` 再交给包一次（遍历的根总是做那一批向前用的规则，上面）
  【那份报告的例子用的是一条结论以常量开头的规则，它现在只作 `[concept_intro]`；concept B2 换成了这一条，论证的】。

**结果随声明的次序变不变**。自己会停、没有碰到上限的运行：不变，下面头四种除外。碰到上限或有循环被剪时：可以变。哪里都不会存下错的 fact。
- 实例处的形状：先于实例声明的规则的产物带着实例的 `of_concept` 的前提，后于实例声明的带着实例的条件；两者都对。
- 普通的 extraction rule 后声明不补（2.3）：`fr: grp G ⟹ sub cgrp (center G) G` 与 `e: sub ?C ?H ?G ⟹ ?C ?H`，次序 `zx`、`fr`、`e` 永远不存 `cgrp (center zx)`。
- 存下的条目过时的那一种（2.3 的 `int_units`）：存下的一个产物可以挡住后来的 family 成员。
- `concept_instance` 判断宿主前提用的是那一刻的规则：后来的向前规则本可让某条宿主前提变得多余，那条前提仍留着。
- 碰到上限时：声明规则时的补全是每条存下的条目一个计数，实例自己的那次运行是每条陈述一个计数，所以"规则后声明"可以存得更多。
- 有循环被剪时：存下的条目不带链，从一条向前规则造出的条目起做的补全可以多转一圈。
  例【concept B2 推的，小组没有走过这个例子】：`hd: grp G ⟹ has_derived G`（列表里有 `grp (derived ?S)`）先于实例 `zx`，
  `ho: grp G ⟹ has_opp G`（列表里有 `grp (opp ?S)`）后于它。声明 `ho` 时从存下的 `grp (derived zx)` 起补全，那次遍历的链上只有 `ho`，不知道 `grp (derived zx)` 是 `hd` 造的；
  于是 `hd` 在 `grp (opp (derived zx))` 上被当成第一次用，比两条规则都先声明多存 `has_derived (opp (derived zx))` 与 `grp (derived (opp (derived zx)))`。
  接受它【concept B2 2026-12-02 定；要作者确认，3.3 第 5 项】：多出来的是正确的 fact，只多这一圈（那次补全自己的循环探测在下一圈扣下规则；论证的，没有跑过）；
  要去掉它，每条存下的条目都得带着造出它的那条链，存的与合并的都变多，而结果随次序变的情形上面本来就有四种。
  怎样补代价最低的设计（下面"迭代小组的结果"）若让存下的条目带上别的东西，这一条随之重看。
所以哪份计划都不该不带这些限定地说"结果不随次序变"。

**代价**【没有量】：
- 每次激活，每个结果查一次有没有对得上的向前规则。一条只做弱化的规则（`cgrp G ⟹ kc G`）在每条对得上的 fact 上付一批与一个产物；写进列表的话只是列表的一条。
- 每声明一条这样的规则：从它够得着的每条存下的条目起各做一次遍历，外加把每条存下的条目的列表里相关的带标记的条实例化、化成 form。激活口子的裁决要求先数这一项。
- 每个 theory 开头的钩子：各 parent 一致时便宜；parent 的向前规则不同时，等于为每个 parent 的条目各做一次声明的工作。`Static` 里多一份记录。
- 上面随次序变的各种。
- 第二个小组点出的三条【它的报告 8.4，论证的；没有请他批】：
  这三条在它的报告里是用 `fd: fin_domain R ⟹ field R` 讲的；`fd` 现在登记成 entailment，下面换成向前用的 `fdc` 来讲【concept B2】。
  - 没有带向前规则的遍历跑过的地方，`fdc` 这种规则的结论证不出：前提之下化成 form 时与 selector Simpset 里面（向前用的规则在那里关着）；
    被 theory 层上限拦下的工作里还没有被接着做的那些（3.3 第 4 项：第一阶段已提交，激活列表里的那一半没有做）。
  - 带条件的产物（一条结论是 `domain (quot ?R ?I)` 的 `[concept_intro]` 规则登记时，`fdc` 在它的结论上做出一条结论是 `field (quot ?R ?I)` 的条目）
    把规则的那些条件直接记成 `field` 的条件，`domain` 到 `field` 的那一步不计进 leap；
    带条件的方案的排序因此可以与他的「每一个 gap 都是一个 leap」（搜索计划）有出入。
  - xOF 不会用一条 `domain` 的 fact 去填 `field` 的前提；用户写 `[OF fdc[OF h fin]]`。
- 把向前用的规则收窄到"倒着用不了的引理"让用户少得到的（第一个小组的报告 5.4）。
  这一收窄放宽了他 2026-11-29 06:25:09 UTC 的「停机检查尽力而为但不能牺牲功能」（那份报告 5.2）；"这是放宽那一句"对他说了（2026-12-01 14:01:12 UTC），他没有另说。
  - 结论以常量开头的引理从不给出手上的 fact：它的结论不是 `blast`、`auto` 的 safe introduction rule；用户要它在手上时，把它陈述出来并标 `[extract_concepts]`。
    作者 2026-11-28 08:51:53 UTC 说过向前用 `grp G ⟹ grp (center G)` 这类规则「很强大」，同时要求拦住它无意义的循环；照现在的设计它不能向前用，那个循环也就不会有。
    **他接受了**【2026-12-01 12:48:20 UTC：「接受结论以常量开头的引理（center_comm 这类）不会自动在手上」】；他 13:32:08 UTC 定回继续报错之后，这条代价仍在。
  - theory 层的这类引理若写在视图上，或写在某个实例的 `rewrites` 等式会改写掉的常量上，在 form 挪动的实例上对不上
    （`units_group` 在有 `units int.monoid = int_units` 的实例上证不出 `group int_units`）。concept 的块里的引理由 E 区在自动导入处抄，不受影响。
    `rewrites` 的这一种他没有接受，2026-12-01 14:40:02 UTC 定了做声明时补全（2.5）；做出来之后它没有了，证明里假设的规则除外。
    写在视图上的那一种：形状在 2.2"用处"说的窄形状之内的（如 `ring R ⟹ group (units (ring.monoid R))`），记成 concept 的表里的一行、由导入复制（钩子 `9910f97`，导入 `7328b05`）；
    窄形状之外的仍要等激活口子的裁决第 8 节第 4 项那个没有定的方向。
    声明时补全做出来之前，它比报告写的窄：作者 2026-12-01 12:50:20 UTC 在会话 concept 0 里定了「采用目标也按它写出来的样子查表」
    （`CONCEPT_NO_EXTENSION_PLAN.md`；通知 `ai-artifacts/concept_no_extension_2026-11-29/notice_7.txt`）。
    所以目标照原样写成 `group (units int.monoid)` 时按 `units` 查得到规则，证得出；
    对不上的只剩目标到达时已经是改写后的样子：用户直接写 `group int_units`，或它是 simp 已经化简过的一个条件。
    在 `simp`、`auto` 里条件到达时通常已经被改写，所以在起了别名的实例上这是常态，不是少数情形。
  - 被激活跳过的条上：结论是 concept fact 的规则，结论证得出而不在手上；结论是关系的规则，那条关系既不在手上也证不出（"一次激活里"）。
  第一条他接受了（上面）。第二条的 `rewrites` 那一种他没有接受，定了做声明时补全（2.5）。
  第三条 2026-12-06 问了、定了（"一次激活里"）：补全是向前用的规则的硬要求；向前用的规则对得上的条，激活不跳过，照标准做法做，所以那里不再有这一条。
  经过列表条目的循环只转一圈（上面 `hd`）是 concept B1 报给他的，他 12:28:54 UTC 交给它自决。

2026-11-28 的那版设计（报告 `ai-artifacts/concept_forward_rule_composition_design_2026-11-28.md`）里留下来的只有框架：
向前用的规则是 concept fact 上的一步；声明时与合并时补全存下的条目；层次上的检查。
它的"一条链上至多一步"的标记、规则形式上的检查、存下的条目的那个字段都不做（它们拒掉规则本来给得出的推导，与作者 2026-11-29 06:25:09 UTC 的"不牺牲功能"不合）。

**列表里的条与向前用的规则，在 assumption destruction 里哪里一样、哪里不一样**
【出自上面的设计与 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节、5.7】：
- 一样的：都在一条 concept fact 出现时起作用；都计数（一次激活数 1 加真正化成 form 或存下的条数【作者 2026-12-05 04:26:44 UTC】；
  一批向前规则数 1，每个产物的激活照同样数；表里已有它的条目的 concept fact 只数 1，`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 2 节的第五处细则）；
  两种步都进循环探测的一段。
- 不一样的，都出自"列表是预先算到头的"：列表的结果不再激活，规则的产物是一条全新的 fact；到了上限整张列表照样用完，规则的一批可以被拦下；
  探测到循环时列表里的条从不被扣、从不被问，规则可以被扣；后来声明的规则给存下的条目补结果，列表从不改。
- 闸：带标记的条被激活跳过时不实例化，向前用的规则看不见它；所以向前用的规则对得上的条激活不跳过，存下的条目上的效果靠声明时的补全
  （两样都是作者 2026-12-06 定的，上面"一次激活里"）。

**迭代小组（"尽量少用 concept extraction"）的结果**（八版，最终报告 `ai-artifacts/concept_less_extraction_iteration_2026-12-02/final_judgement.md`，不提交）。
它每一轮都还查出重的问题，最后一轮的由裁判改过、没有再被攻击；所以除了上面"`C ?S ⟹ D ?S` 这一种形状"一条里写成定了的各点，下面都是候选：
- 【这一条的三件 2026-12-05 都定了，见下一条；还没有问的只剩"向前用的规则声明得晚时怎样补"。】此前写的：新的类型层上量过之后要问他的三件：激活怎样做（列表里的条存下，还是登记成倒着用的规则；闸用已批的还是换成更细的判断）；
  计数改不改成"1 加化成形式或放进去的条数"，连同两个上限的默认值；`domain R ⟹ finite (carrier R) ⟹ field R` 这类引理是向前用、还是由搜索在目标来时试。
  与这三件一起问的还有一件，它不靠测量拷贝的三个开关量：向前用的规则声明得晚时怎样补，
  因为下面那一条的候选（只做实例化）改他 2026-11-27 06:04 UTC 的一处决定（上面"规则声明在它管得到的 fact 之后时"一段的末条）。
- **那三件量过了，他都定了**（2026-12-05，各条下面）【concept B1 2026-12-04，在落地的代码上，`ai-artifacts/concept_B_prototype/port/forward2/REPORT.md`，不提交；
  测的是手写的六段证明与造出来的宽结构，没有真实大小的库，也没有 AoA 写的证明】：
  - 激活怎样做：列表里的条登记成倒着用的规则时，交 fact 的那一步快一倍（六段合计 4.3 变 2.1 毫秒），但 fact 在上下文里的整段证明慢 5% 到 6%，
    因为搜索走过的目标多到 1.9 倍（403 变 758）；只有 fact 是每个目标的前提、从不登记时快 10%。concept B2 据此建议照旧存下。
    **作者定：登记成倒着用的规则，一定做；怎样做先研究、单独写成计划、走方案评审、再实现**【2026-12-05 02:39:42 UTC，原话在 reasoner 计划第 7 节"六项的状态"第 1 项】。
  - 计数：今天的材料上两种数法都远到不了上限（最大的一例按列表数 20、按化成 form 的条数 16），没有差别；
    差别只在列表有上百条的 concept 上（造出来的 164 条的列表：按列表数 165、按化成 form 的条数 41；它上面的一条关系按列表数会在嵌套的上限 100 处被拦下）。
    数字指向：改成"1 加化成 form 或放进去的条数"，默认上限才不会拦下宽的结构。
    **作者定：改成"1 加真正化成形式或存下的项数"，两个默认值不动**【2026-12-05 04:26:44 UTC，原话在 reasoner 计划第 7 节"六项的状态"第 3 项】。
  - `domain R ⟹ finite (carrier R) ⟹ field R` 这类引理：由搜索在目标来时试，六段证明合计慢到 1.17 至 1.21 倍，
    讲环而手上没有 `domain` 的 fact 的两段慢到 1.54 与 1.61 倍（每个讲环的目标都多一条候选）；向前用时除了有 `domain` 的 fact 的那一段之外量不出代价。
    这组测量只覆盖对向前用有利的情形：六段里只有一段手上有 `domain` 的 fact，而那一段需要这条引理；手上有很多 `domain`、却不需要 `field` 的证明，
    库里有很多这样的引理，`group_comm_groupI` 那样在每条 `group` 的 fact 上挂一条带条件的 `comm_group` 的，都没有量。
    **作者定：后向，不向前用**【2026-12-05 06:09:01 UTC，在会话 concept B2 里，此前他问向前用会不会在不需要的地方也展开（06:02:47、06:03:15、06:03:47 UTC）：
    「对于你刚刚的那个场景，我可以决定：走后向作用的方式」】。怎样后向（键、`C t` 作为目标提出还是只从 fact in hand 闭合、每个目标的代价、丢什么）在设计：
    头脑风暴 `ai-artifacts/concept_conditional_lemma_brainstorm_2026-12-05/`，回来后照 item rule 的计划那样单独写、走方案评审。
    2026-12-10 他定：后向是优化，结论后面还有 concept extraction 要做的地方照标准做法做（本节开头；`CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md` 第 7 节第 31 项）。
  - 向前用的规则与闸【同一次运行里测的】：带标记的条被闸跳过时不化成 form，向前用的规则看不见它（这是已知的）；在变量上哪种闸都跳过。
    闸去掉已批的第一条条件（这一条与被激活的 fact 的结构项里都没有实例常量）之后，实例上也跳过：规则 `comm_group ?G ⟹ relc ?G`、fact `wrap (mk.wrap R)` 时，
    `relc (ring.add R)` 在已批的闸与"留着第一条"之下在手上，去掉之后既不在手上、也证不出。这条条件已经去掉（`contrib/concept` `b4373ba`）；
    向前用的规则没有提交，它落地时这个后果由"向前用的规则对得上的条，激活不跳过"管（"一次激活里"）。
- 声明时补全（2.5）：保留（各版都保留；定它的例子在报告第 5 节）。
- 向前用的规则声明得晚时怎样补（上面"规则声明在它管得到的 fact 之后时"）：候选是声明时带着变量把它拆一次、存着，每条对得上的条目只代入并过闸激活；
  后来的 extraction rule 或用户登记的 entailment 够得着它的遍历时重拆一次；theory 开头读各 parent 来补，取代"记录取交"。
  设计稿另有一条补全的规矩，管记录里的引理与用户登记的 entailment：`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 8 节（作者没有批）。

**concept B2 2026-12-02 定的**（3.3 第 5 项列着；其中 header 假设那一条他 2026-12-03 07:59:15 UTC 确认了；头一条出自 `ai-artifacts/concept_relation_facts_redesign_2026-12-02/report.md` 第 5 节，不提交）：
- "让搜索知道一条 fact"与"把它拆开"不分成两个入口。本会话原先对他说这一条到时请他定；答案写在给他的汇报里（2026-12-02 14:56:14 UTC），他没有答。
  交给包的每个入口都把 fact 拆开；只放不拆的只有包内部化 form 时用的 `put_premise`（它只放 concept fact，不是给调用者的入口）。
  没有哪个调用者要一个"只让搜索知道、不拆"的入口：拆一条 fact 花多少由规则决定，检查接受的 extraction rule 拆出的东西受形状限制
  （结论只说第一个前提已经含有的，3.6）。flex mode 下带着报警登记的规则不受这个限制，那是用户看着报警自己选的，由上限与循环探测结束。
  simp 每次调用把它假设的前提重拆一遍，这一处要做缓存（作者 2026-12-03）：`CONCEPT_REASONER_NO_EXTENSION_PLAN.md` 第 15 节第 4 项。
- 规则声明得晚时循环可能多转一圈：等测量（上面"结果随声明的次序变不变"里的那一条；3.3 第 5 项）。
- concept 的不带前提的 header 假设的结论不自动成为手上的 fact（条件计划第 8 节第 1 项）。
  包给满足 3.6 三个条件的 header 假设加一条 simp 规则，由 simplifier 用；这一半是作者定的（3.6"包不另存结论是关系的定理"末条）。
  要某条 header 假设向前给出结论的人给它标 `[concept_extraction]`，它就是本节的一条向前用的规则，3.6 的检查照样管它。
- 用户把造新结构的引理标成 `[concept_extraction]` 时包怎样查出来、怎样提示，TAT 怎样引导：写在 3.6（检查的各条判法、查出之后怎么办、文案草稿）。

没有定的：
- 上面的代价。
- 向前用的那一批规则做细设计时，要对照会话 concept 0 的算法核对裁决 2.3 的那张表逐格核
  （`ai-artifacts/concept_no_extension_2026-11-29/algorithm_check_ruling.md`，不提交；表的行是系统倒着用的各种陈述，列是各种改写，
  每格说两者碰到一起时结果对不对）【会话 concept 0 2026-12-01 08:32:31 UTC 的提醒；归 concept B1】。
- 小组读不出来、没有人定的【那份报告第 7 节】：合并处的钩子用哪个 `concept_extraction_limit` 的值、warning 印在哪里、被上限拦下的工作怎样；
  前提里写着 selector Simpset 会改写的常量的规则（`grp (X.G ?S)`）要不要也对着条目化成 form 之前的实例去匹配（激活口子的裁决要为这类规则建一份索引）
  【这一问的一个情形作者 2026-12-10 16:15:19 UTC 定了"现在就补"：concept 前提只写在部分上的引理，那个部分在实例上被改写时；设计在做，
  答到哪里随那项设计，`CONCEPT_ENTAILMENT_WITH_CONDITIONS_FORWARD_HALF_PLAN.md` 第 6 节（设计稿）】；
  `concept_instance` 判断宿主前提时用不用向前规则；声明规则时的工作量、真实的库上后声明的规则多出多少条目，都没有量。
- 第二个小组读不出来的【它的报告第 10 节】：上面 `dr` 的补救要跑一次才定（做 5.7 时的测试）；那一批匹配规则的前提时要查 sort
  （`fdf` 在 `int ring` 上什么都不该给；做那一批时的一个单元测试，concept B1 记下了）；
  让用户登记 entailment 能补的那些损失在实际使用里有多常见、五种形状的引理各有多少，没有人数过。
- 一个没有定的方向（小组留给 concept B1 与 concept E，现在不问作者；裁决第 8 节第 4 项）：把这份设计做成也补全陈述在视图上的 `[concept_intro]` 规则的那一个机制，
  这样 E 区在实例处做的 `[concept_intro]` 副本与 `import_concept` 对 intro table 的那一半以后可以去掉。
  它要改作者的三条决定（2026-11-20 16:53:37 UTC 对用户的规则；2026-11-22 11:30、11:59 对 `[concept_intro]` 那一类，这两个时刻照裁决写，
  原话在 E 区的会话里，本会话没有核；2026-11-27 04:25 对这些规则），代价不知道。
  攻击定下的几条要求【裁决第 8 节第 4 项】：向前用的规则仍是遍历里的步子，这样循环探测看得见它；声明规则时与合并 theory 时都要补；
  是一个机制，不按时间与 E 区分成两半；也要用在没有存下的带标记的条的实例上；
  凡是前提的变量落在 selector Simpset 会改写的常量之下的规则都要建索引（`rewrites` 的在内）。
  声明规则时的那一半还得读一份"每个实例的各个视图节点"的记录，只读存下的条目做不到。
- 对用户说的话：3.4 留着的那一句草稿与循环提示的新例子（`hd`），由 concept B1 做向前用规则时报给作者；trace 的文案；
  选项的文档里要说向前用的规则用 `concept_extraction` 声明
  （现在定下的文档只讲眼下要实现的部分，这一句等向前用的规则做出来时补；`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 6 节第 3 项）。
- 激活口子的裁决第 8 节第 4 项的方向（上面"一个没有定的方向"一条）现在与两个 attribute 对得上：在那个机制里，向前用的规则的结果总是存下，
  陈述在视图上的 `[concept_intro]` 规则只在化简与实例化不可交换的地方才存（裁决的原话：One framework, two storage policies）。

### 3.6 `[concept_extraction]` 标在检查不接受的引理上：strict mode 与 flex mode

**本质**：包在声明处判断一条引理该不该向前用。判出不该的，在 strict mode 下报错、不登记，在 flex mode 下报警、照旧向前用。
两个模式的名字照作者的叫法。flex mode 是默认；TAT、AoA 和建在迁移库上而没有切回去的 theory 在 strict mode 下。
原则【作者 2026-12-02，原话在下面"各类引理的待遇"】：证明得了拒绝不是误杀的，两个模式下都报错；
证明不了的，包不替用户定，flex mode 下只报警，用户看见了就知道了。
`center_comm` 一类因此在 flex mode 下只报警、照用；这改掉他 2026-12-01 13:32:08 UTC 的「好的，那就继续报错」。
本会话 2026-12-03 把这一处从头讲给他，他 07:52:56 UTC：「第一件交给你自决」；concept B2 定：保持。
实现的状态【concept B1 2026-12-03】：检查（`check_extraction`）写在它的移植里（`ai-artifacts/concept_B_prototype/port/check_concept/`，不提交），
带着批过的文案，过了它的 35 个例子；代码评审的裁决是照列出的改动改完后接受（`ai-artifacts/concept_B_check_review_2026-12-03/ruling.md`，不提交）。
提交了的代码里没有。

**检查**【设计。出自合并小组最终设计的第 1 节（`ai-artifacts/concept_relation_and_label_joint_2026-12-02/joint_final.md`，不提交）；
concept B2 改了三处：结论只有三种（下面"包不另存结论是关系的定理"）；每条引理都走同一遍（那份设计让第一个前提与结论都是 concept fact 的引理只照 3.5 的表）；
提示哪一种改用 `[concept_intro]` 自己的判据（那份设计是在带结构的原子命题里查出造出来的项才提示它）。
那一遍的第 4 步里标着【concept B2 补】的三处是那份设计没有写到的情形。各条判法没有逐条经作者批】：
- 本质：extraction rule 把一条 fact 拆开，所以它的结论只许说它的第一个前提已经含有的东西。
  在结论里查的那一遍只读引理的文字（β-η 范式），不做推理，不拆规则的前提，不找循环。
  要化出结论的 selector-normalized form 的有两处（下面的第 1 步与选提示），照 `[concept_intro]` 的 `check_rule` 跑一次 selector Simpset。
- 它排在 3.4 的九句拒绝之后，只在 theory 里做（证明里写 `[concept_extraction]` 本来就报错）。次序与结果：
  1. 先看结论是不是这样的：它自己，或只隔着 `∀`（照遍历的做法只打开 `∀`），是一条 concept fact，
     这条 concept fact 的结构项化成 form 之后头上是一个变量，而这个变量不在第一个前提里：
     它或是后面某个前提里的 schematic 变量，或是结论自己的 `∀` 绑定的（`sg ?J ?G ⟹ ∀K. group K`）。
     是的话两个模式下都报错（下面"证明得了、两个模式下都报错的"）。
     隔着 `⟶` 或 `∀x∈A` 的不在这一步里，由下面那一遍判：后面的前提的变量被查出，照两个模式；被绑定的变量不算查出，接受。
     这一步的范围是 concept B2 照裁决第 2 条的提议定的；裁决把它交给作者定，他把检查的细则交给本会话定（2026-12-03 05:42:59 UTC，原话在 3.3 第 5 项）。
  2. 否则得到三种结果之一：
     - 接受：照用户标的登记，是 extraction rule、向前用的规则还是一条 entailment，照 3.5 的表。
     - 不接受，提示改标 `concept_intro`。
     - 不接受，提示 Isabelle 自己的办法，即把它当普通的引理用：标 `[simp]`，或按名字用、配 `OF`。
     后两种照两个模式。所以除了第 1 步那一种，没有一条判法在 flex mode 下拒绝什么。
- "`[concept_intro]` 收它的形状"下面用两次，指 `[concept_intro]` 的 `check_rule` 不因形状拒绝这条引理，直接调 `check_rule` 的那两处来问：
  结论是 concept fact；它的结构项化成 form 之后，头上不是 schematic 变量，去掉外面 major parent 的视图之后也不是一个变量作用在项上。
  form 是带着规则自己的前提化出来的【concept B1 的提醒】。这就是 3.5 说的那一条判据。
- 不接受的条件有两个，满足一个就不接受：
  - 下面那一遍在结论里查出了第一个前提没有的东西。
  - 第一个前提是 concept fact，而 `[concept_intro]` 把它收作 introduction rule（3.5 的表的第一行）。这种引理本该标 `[concept_intro]`。
    两个 attribute 做同一件事的两种（恰好是 `C ?S ⟹ D ?S` 的，与 `fdc` 那一类）不在其内：它们不走这个检查，两个模式下都不报错、不报警。
    那一遍在这种引理上查不出东西的例子：`C ?S ⟹ D (C.q ?S)`（结论说的是前提的结构的一个字段或视图），
    `grp (center ?G) ⟹ cgrp (center ?G)`（结论的结构项就写在前提里）。
- 提示哪一种：`[concept_intro]` 收它的形状的，提示 `concept_intro`；别的提示 Isabelle 自己的办法。
  所以提示不会指向一个因形状不收这条引理的 attribute。
  提示得不够好的一种：结论打开之后里面才是 concept fact 的，如 `normal ?N ?G ⟹ (P ?G ⟶ group (sub ?G ?N))`，得到的是 Isabelle 自己的办法；
  更合适的写法是把 `P ?G` 挪成前提再标 `concept_intro`。文案不为它另设一句。
  同样提示得不够好的一种【裁决第 2 条记的代价】：结论隔着 `⟶` 或 `∀x∈A` 才是一条 concept fact、它的结构是后面某个前提的变量的，
  不在第 1 步里，所以得不到"把含这个变量的前提挪到前面"那一句，得到的是 Isabelle 自己的办法。
- **在结论里查第一个前提没有的东西，这一遍怎样走**：
  1. 打开结论：`⟶`、`∧`、`∨`、`¬`、`∀`、`∃`、`∀x∈A`、`∃x∈A` 一层层打开，剩下一个个原子命题；量词绑定的变量此后算被绑定的变量。`⟷` 不打开。
     `∀x∈A. P` 打开成原子命题 `x ∈ A` 与 `P`【concept B1 实现时的读法，concept B2 同意】；`∃x∈A. P` 照同样的办【concept B2 补】。
  2. 映射属于一个集合，读作一个关系：`t ∈ c a₁ … aₙ` 里 `c` 是一个不是字段也不是视图的常量、`t` 是函数类型时，
     读作头是 `c`、参数是 `t, a₁, …, aₙ` 的原子命题。例：`?h ∈ hom ?G ?H` 读作"`hom` 在 `?h`、`?G`、`?H` 之间成立"，`hom ?G ?H` 不算造出来的项。
  3. 头是变量的原子命题不往里看（`mp` 的 `?Q`，`bspec` 的 `?P ?x`，`sub ?C ?H ?G ⟹ ?C ?H` 的 `?C ?H`）。
  4. 头是常量的原子命题，它的每个参数从外往里走。走到一个子项 `t`，下面各条从上到下看，照第一条对得上的办：
     - `t` 是第一个前提的子项，或不含变量（`{}`、`Z7`），或就是一个被绑定的变量：`t` 与它里面的都不算。
       "不含变量"指既没有 schematic 变量、也没有被绑定的变量【concept B2 补：那份设计没有说被绑定的变量算不算】。
       `t` 在量词之下、第一个前提里的那个子项也在量词之下时，两边只比被绑定的变量各站在哪里，不比它们的名字
       【concept B2 定，照裁决 S5 的建议，在作者的委托下（3.3 第 5 项）；concept B1 的移植里做了】。
       例：`∀x∈?H. stab ?G x ⊆ ?K ⟹ ∀x∈?H. subgroup (stab ?G x) ?G` 的 `stab ?G x` 算第一个前提的子项，这条引理被接受。
       依据【裁判论证的，没有跑】：这样的结论不带第一个前提没有的常量，产物长不大。
     - `t` 是字段或视图恰好作用在它的结构上（`carrier ?G`、`ring.add ?R`）：`t` 不算，接着走那个结构。
     - `t` 是 `?F u₁ … uₖ`、`?F` 是第一个前提的变量（`?h (one ?G)`）：`t` 不算，接着走每个 `uᵢ`。
       只有一种 `uᵢ` 不走：`t` 是结构项（它的类型是某个 concept 的结构类型）、`uᵢ` 不含第一个前提的变量。它是一族结构的下标，
       如 `fam ?F ?I ⟹ ?i ∈ ?I ⟹ group (?F ?i)` 的 `?i`。
     - `t` 是一个被绑定的变量作用在参数上（`∀f∈hom ?G ?H. f (one ?G) = one ?H` 的 `f (one ?G)`）：`t` 不算，接着走各参数【concept B2 补】。
     - `t` 是第一个前提没有的变量，或这样一个变量作用在参数上（`?h (one ?G)` 而 `?h` 不在第一个前提里）：查出，查出的是这个变量，算一个项【后一半 concept B2 补】。
     - `t` 是字段作用在它的结构之外还有别的参数上（`mult ?G ?x ?y`），或是一个 λ 抽象：查出。
     - `t` 的头是别的常量：它是造出来的项，查出（`sub ?G ?H`、`normalizer ?G ?H`、`?h ` carrier ?G`；含被绑定的变量的 `i + 1` 也是）。
     查出的子项不再往里走。文案只说查出了一个项还是几个项（变量也是项），不把它们列出来（下面"文案草稿"）。
  5. 什么都没查出：这一遍通过。
- 例（合并小组设计 1.3 的表照三种结论改过；论证的，没有跑过）：
  - 接受：`normal ?N ?G ⟹ group ?G`；`normal ?N ?G ⟹ subgroup ?N ?G`；`ideal ?I ?R ⟹ normal ?I (ring.add ?R)`；`bspec`、`mp`、`sub ?C ?H ?G ⟹ ?C ?H`；
    `group_hom ?G ?H ?h ⟹ ?h ∈ hom ?G ?H`；`group_hom ?G ?H ?h ⟹ ?h (one ?G) = one ?H`；上面那条族的引理；
    第一个前提是 concept fact 的 `pg`（3.5），与 `group ?G ⟹ subgroup (carrier ?G) ?G`。
    （`fd`、`fdc` 与 `ringI` 不走这个检查：两个 attribute 把它们登记成 entailment、由搜索在目标处试的引理，3.5。）
  - 不接受、提示 `concept_intro`：`sg_group: subgroup ?H ?G ⟹ group ?G ⟹ group (sub ?G ?H)`；`center_comm: grp ?G ⟹ cgrp (center ?G)`。
  - 不接受、提示 Isabelle 自己的办法：`subgroup ?H ?G ⟹ group ?G ⟹ subgroup (normalizer ?G ?H) ?G`；`grp ?G ⟹ normal_sub (center ?G) ?G`；
    `ghom ?G ?H ?h ⟹ subgroup (?h ` carrier ?G) ?H`；`incl_subgroup`（`?I`）；
    `exact_seq (?G # ?K # ?l, ?g # ?q) ⟹ exact_seq (?K # ?l, ?q)`（查出的是 `(?K # ?l, ?q)`：`exact_seq` 的参数是一个 pair，这个 pair 是 `Pair` 造的）。
- 给工具用的导出函数与 attribute 走同一段代码：对一条引理答出第 1 步的报错（或 3.4 的九句之一），或第 2 步的三种结果之一，连同文案。
- 检查与文案一起启用了（`c4596d2`，下面"没有定的"第 2 项）。

**查出之后怎么办**【已定：作者 2026-12-02 12:24:13 UTC：「否则，我建议只是报警，但在 TAT 中是报错且拒绝。可以给 TAT 事先留好进行这种检查的接口。
例如一个 configuration option 用于切换 concept flex mode 或者 strict mode，然后让 TAT 工作在 strict mode 下，此时你这里就是报错」。
"否则"说的是他当天令启动的一个新的评委没有被"报错、不给 flag"说服（12:21:15 UTC「…你能说服了 Opus agent 评委吗？现在就启动一个崭新的评委」，
12:22:17 UTC「如果新启动的 agent 被说服了我就接受，采纳你的建议」）；评委的裁决是它对工具成立、对人不成立
（`ai-artifacts/concept_extraction_refusal_judge_2026-12-02/ruling.md`，不提交）】：
- 包有一个 configuration option，两个模式。**flex mode**：声明处报警，引理照旧向前用。**strict mode**：声明处报错，什么都不登记。
- 默认是 flex mode【12:27:17 UTC，对本会话的"默认是宽松模式"（本会话当时把 flex mode 写作宽松模式，把 strict mode 写作严格模式）：「1. 没错」】。
- TAT 与 AoA 在 strict mode 下工作【TAT 是上面 12:24:13 的原话；AoA 是 12:27:17 UTC，对"AoA 在哪个模式下工作"：「2. 那肯定是 strict 啊！…」】。
- strict mode 在 TAT 的 preliminary theory 里用一句声明打开【12:27:17 UTC：「4. 在 boost strap theory 上设」。它答的是本会话 12:25:38 UTC 的第 4 点：
  "TAT 怎样设这个模式：从外面设，还是在迁移出的 theory 里写声明。写声明的话，导入这个库的所有 theory 都会带上严格模式。这一点由我和 TAT 那边定，倾向从外面设"】。
  他说的 "boost strap theory" 读作 `contrib/Theory-Agent-over-Trees/Isabelle_Std/TAT_Std/TAT_Std.thy`，是本会话的读法
  【12:29:05 UTC 连同下面三个后果告诉了他，他没有另说】：
  - AoA 经 TAT 工作时从 `TAT_Std` 继承 strict mode。
  - 迁移出的库也建在 `TAT_Std` 上，所以库和导入它的 theory 都是 strict mode；人要 flex mode，在自己的 theory 里写一句声明切回去。
  - `TAT_Std` 为这句声明要导入 `Concept`（`CONCEPT_TAT_NOTES.md` 第 20 节里"不必为此导入"一句随之改了）。
- 代价：
  - 迁移出的库里，检查不接受的引理不向前用，所以合并小组设计第 6 节列的损失在这种库上的证明里照样出现；
    人把某条引理再声明成向前用，要先切回 flex mode，换一句报警【本会话 12:25:38 UTC 对他说了】。
  - 建在迁移库上的人默认在 strict mode 下，自己标错时读到的是报错；`TAT_Std` 导入 `Concept` 给不用 concept 的 forest 带来多少开销，没有量过
    【评审的裁判指出；本会话 13:28:57 UTC 报给了他】。
- TAT 保证每个 forest theory 都在 strict mode 下，不论它导入什么【要求是 concept B2 定的，在作者的委托下（原话在下面"各类引理的待遇"）；
  评审的裁判建议相同，是它的第二问】。怎样做到归 TAT concept
  【作者 2026-12-03 05:00:48 UTC：「这个你交给 TAT concept agent 去做。我建议用 begin_theory 等 hooks 设置」；concept B2 当天转给了它】。
  依据是他 12:24:13 的"在 TAT 中是报错且拒绝"与 12:27:17 的「2. 那肯定是 strict 啊！…」：TAT 的 theory 不许因为导入了什么而落到 flex mode。
  起因【本会话核过 `Pure/context.ML`、`Pure/config.ML` 与 TAT 的 `model.py`】：Isabelle 算一个 theory 的 parent 时丢掉被别的导入包含的导入；
  一个 configuration option 在合并时取第一个 parent 明写的值。所以只靠 `TAT_Std` 里那一句，一个 forest theory 的第一个或唯一的 parent 是
  一个人写的、明写了 flex mode、建在迁移库上的 theory 时，它就是 flex mode，工具标错的引理只得一句报警。
  此前想的办法是 TAT 在每个 forest theory 的 `begin` 之后写一句声明；TAT 今天做不了
  【会话 TAT concept 2026-12-02 读 TAT 的代码：forest theory 的头部是一整段、到 `begin` 为止，写出的文件与求值用的是同一段，`begin` 之后没有位置】。
  他建议的办法是 theory 开头的钩子。**定了的做法**【作者 2026-12-03 05:31:44 UTC 在会话 TAT concept 里，对它的设计：
  「strict mode 那个设计（由 TAT 自己的 begin_theory 给每个 forest theory 打开 concept_strict_mode）同意」；本会话在它的转录里核过】：
  钩子是 TAT 自己的 `begin_theory`，每个 forest theory、也只有 forest theory 从那里开始；plugin `Isabelle_Std` 登记把 `concept_strict_mode` 打开的设置。
  它只在 TAT 求值时起作用，写出的文件里不加一行；人写的 theory 照 Isabelle 平常的继承；`TAT_Std` 里那一句留着。
  文件里不用加一行的依据【concept B2 在检查的代码里核过，concept B1 的移植】：这个选项只在两处被读，
  theory 层声明 `[concept_extraction]` 时不被接受的引理报错还是报警，与给工具用的函数的文案里的 `cannot`/`should not`；
  所以在 strict mode 下求值成功的 forest theory 里只有被接受的声明，构建时在 flex mode 下读它，登记的东西相同，也不印报警。
  以后若有别处读这个选项，这条依据要重看。TAT 挪到 Isabelle2026、选项提交之后由 TAT concept 做。
- 选项的名字：布尔选项 `concept_strict_mode`，默认 `false`（flex mode）；`declare [[concept_strict_mode]]` 切到 strict mode
  【已定：他 2026-12-03 05:00:48 UTC，对本会话草拟的 `concept_strict`：「2 批准，但建议叫 concept_strict_mode」；
  草拟是他 2026-12-02 12:27:17 UTC 交的：「3. 请你草拟」】。
- 给 TAT 留的接口：他说的是这个 option。合并小组设计里给工具用的那个导出函数（对一条引理答出检查的结论：该标哪个 attribute，或都不合适；连同文案）照留
  【concept B2；12:25:38 UTC 对他说了"照留，它就是给 TAT 留的接口的另一半"，他没有另说】。

**本节改的决定**（照合并小组设计的检查列，检查的各条判法逐条批时这张单子随之变；原话在所指的地方）：
- 2026-11-22 02:58 UTC「是的上面四样撤掉」里的"结论里不许出现实例常量"（DC 计划第 4 节"声明时的检查"一块开头）：
  检查给 extraction rule 的结论加上另一种限制，不许有常量在第一个前提的东西之上造出来的项。不含变量的项（实例常量在内）与"把变量作用在参数上"仍许。
- 2026-11-23 04:31 UTC「好」（"结论比前提小"的检查不加，bypass 标记不做；DC 计划 4A.1）：现在加的是只读文字的另一种检查。
  他当时不加的理由是那项检查会拒掉 `sub group ?H ?G ⟹ sub group (?G.normaliser ?H) ?G`；这条引理现在也不被接受：flex mode 报警、照旧向前用，strict mode 报错。
  他 2026-11-21 15:56 提的强行声明的 flag，本节的设计里没有；要不要，他没有单独说【concept B2 的读法：不加。人的出路是 flex mode；工具正是要被挡住的】。
- 2026-11-29 04:03:35 UTC「…就所有用户 rule 都进行拆解，只使用宽度限制来约束停机」与 06:25:09 UTC「…停机检查尽力而为但不能牺牲功能…」（结束计划第 1 节）：
  strict mode 下有些用户的规则在声明处被拒绝。flex mode 下因为这个检查被拒绝的只有向前用永远给不出东西的那一种（下面"证明得了"）。
- concept B1 在他 2026-11-30 12:31:35 UTC「交给你自决了」之下定的"声明一条 extraction rule 时不拆它的前提，不给 warning，也不给诊断"（结束计划第 4 节）：
  声明处现在有报警或报错。声明时仍不拆规则的前提、不找循环。
- 3.4"extraction rule 的形状"里的"结论里的变量要出现在某一个前提里，不限于第一个"：只出现在后面的前提里的变量不被接受
  （下面 `incl_subgroup` 的 `?I`）；flex mode 报警，strict mode 报错。
- 3.5 的"第一个前提是关系、结论以常量开头的引理…两个 attribute 都收，照旧"【concept B1 在他 2026-12-01 12:28:54 UTC 的委托下定】：
  其中结论里有第一个前提没有的东西的，`[concept_extraction]` 在它上面 flex mode 报警、strict mode 报错。3.5 的那一句与表的末行已照此写。
- 3.5 的"结论不是 concept fact 的那一种允许向前用"【concept B2 在他 2026-12-01 12:39:27 UTC 的委托下定，没有实现过】：
  检查不接受的，flex mode 下带着报警向前用，strict mode 下报错（下面"各类引理的待遇"）。
- 3.5 的"`[concept_extraction]` 写在本该是 introduction rule 的引理上时报错并提示改用 `concept_intro`"【他 2026-12-01 12:48:20、13:32:08 UTC】：
  strict mode 下照旧；flex mode 下改成报警、向前用，因为证明不了拒绝它不是误杀（下面"各类引理的待遇"）。
  3.5 的"第一个前提是 concept fact 的引理没有一条两个 attribute 都收"因此只在 strict mode 下成立。

**各类引理的待遇**：
- **原则**【作者 2026-12-02。14:46:22 UTC：「我给你的建议是，warning 的话用户就已经看见了，就已经知道了。我建议你别死脑经！」；
  14:47:26 UTC：「除非你 100% 肯定且可以证明不会误杀，不要自以为是替用户做决定！」；
  14:48:41 UTC：「但如果你能证明这不是误杀，这个检查是安全，就一定要做！要拒绝！要报错！」；
  14:49:03 UTC：「我说的很清楚了。你自己看着办，不要像墙头草一样。你是有智能的！」。
  起因是评审的第一问（第一个前提是 concept fact、又不被接受的引理是不是两个模式下都报错）：他 14:43:39 UTC 把它交给本会话
  （「交给你自决了，我觉得我的态度已经很明确了，你自己好好想想我的态度，自己好好思考，你是有脑子的！」），本会话先定成都报错，他用上面几句纠正】：
  - 证明得了拒绝不是误杀的，两个模式下都拒绝、报错。
  - 证明不了的，包不替用户定：flex mode 报警，照用户标的登记；strict mode 报错（TAT 与 AoA 是工具，见上面"查出之后怎么办"）。
  - 误杀指：用户这样标有一种正当的用法，照报错的提示改过之后得不到。
  下面各条是 concept B2 照这条原则落实的。
- **证明得了、两个模式下都报错的**：
  - 3.4 的九句拒绝（不成形的声明：没有前提、结论不是 HOL 命题、结论是合取、前提对得上任何命题等），与在证明里写 `[concept_extraction]`。照今天。
  - 结论是 concept fact、而它的结构项头上的变量不在第一个前提里的（`grp ?G ⟹ iso ?G ?H ⟹ grp ?H`）：产物的头是 schematic 变量，不进表，
    这条规则向前用永远给不出东西；把关系写在前面（`iso ?G ?H ⟹ grp ?G ⟹ grp ?H`）就是一条被接受的 extraction rule（3.5）。
    第一个前提是关系时同样成立【concept B1 2026-12-02 读移植的代码并跑过，`ai-artifacts/concept_B_prototype/port/corner4/Head.thy`，不提交】：
    `sg ?J ?G ⟹ iso ?G ?K ⟹ group ?K` 配上交过来的 `sg J G`、`iso G K`，`group K` 没有条目，查找表里只有那两条关系，`concept_fact` 与 `simp` 都证不出；
    把含 `?K` 的关系写在前面（`iso ?G ?K ⟹ sg ?J ?G ⟹ group ?K`）就存下 `sg ?J G ⟹ group K`，两个都证出。所以这一种不分第一个前提是什么，都报错。
    fact 在 theory 层交过来时同样【concept B1 跑过，`ai-artifacts/concept_B_prototype/port/corner4/Head4.thy`，不提交】。
    结论只隔着 `∀` 才是这样一条 concept fact 的也在这一种里，结构是结论自己的 `∀` 绑定的也在内：遍历在有节点之前就把 `∀` 打开，
    产物的结构项头上是 schematic 变量，什么都不放，查找表也不收 concept fact 与带前提的部分，没有规则看得见它
    【检查的代码评审的裁判读代码得出，`ai-artifacts/concept_B_check_review_2026-12-03/ruling.md` 第 2 条，不提交；
    结构被结论的 `∀` 绑定的一例 concept B1 跑过：`sg J G ⟹ ∀K. group K`，`corner4/head2.out`，声明不报什么，没有条目，`concept_fact` 与 `simp` 都证不出】。
    第一个前提是 concept fact 的要等向前用的规则做出来才跑得了。
    **隔着 `⟶` 或 `∀x∈A` 的不在这一种里**：有别的规则去接 `⟶` 或 `∀x∈A` 的产物时，产物给得出东西
    【同一份裁决论证的；concept B1 2026-12-03 跑了它点名的三例，在没有检查的代码上，各一次，
    `ai-artifacts/concept_B_prototype/port/corner7/Head6.thy` 与 `corner4/Head5.thy`，不提交】：
    - `fam ?F ?I ⟹ isos ?F ?K ?I ⟹ ∀i∈?I. group (?K i)` 的产物是一条关系，另一条规则 `B: ∀i∈?I. group (?F i) ⟹ group (DirProd ?I ?F)` 接得住它：
      交过来 `fam F0 I0` 之后存下 `isos F0 ?K I0 ⟹ group (DirProd I0 ?K)`，`concept_fact` 与 `simp` 证出 `group (DirProd I0 K0)`；只有 `B` 时什么都没有。
      配一条检查接受的规则（结论里是 `ring.add`）时同样：存下 `⟦isosr F1 ?K I0; ?i ∈ I0⟧ ⟹ comm_group (ring.add (?K ?i))`，目标证出。
    - `grs ?S ⟹ ∀K∈?S. group K`（"`?S` 是一族群"）配上作 `[concept_intro]` 的 `B`：交过来 `grs S0` 之后 `Ball S0 group` 进查找表，
      `concept_fact` 与 `simp` 证出 `group (DirProd S0 (λK. K))`；只有 `B` 时证不出。
    - 同样的结论写成 `∀i. i ∈ ?I ⟶ …`、`∀K. K ∈ ?S ⟶ …` 时：这三例里产物进了查找表（`?x ∈ S0 ⟶ group ?x`），但目标没有证出，条目也没有存下。
    所以隔着 `∀x∈A` 的，拒绝会丢掉今天证得出的目标，不是误杀就证明不了，照两个模式。
    隔着 `⟶` 的在这三例里什么都没给出；三个例子不是证明，它也留在照两个模式的一边。
- **证明不了、照两个模式的**：检查不接受的其余一切引理。例如下面三种：
  - 第一个前提不是 concept fact 的。它今天就是向前用的，拒绝它会丢目标。例：`sg_group: subgroup ?H ?G ⟹ group ?G ⟹ group (sub ?G ?H)`；
    结论里有第一个前提没有的变量的 `incl_subgroup: subgroup ?J ?G ⟹ subgroup ?I (sub ?G ?J) ⟹ subgroup ?I ?G`；
    前提里没有结构的 `exact_seq (?G # ?K # ?l, ?g # ?q) ⟹ exact_seq (?K # ?l, ?q)`；
    同态的像 `ghom ?G ?H ?h ⟹ subgroup (?h ` carrier ?G) ?H`（在 simp 已经改写了 `carrier` 的实例上倒着对不上，评委的例子）。
  - 第一个前提是 concept fact、结论不是 concept fact 的（`grp ?G ⟹ normal_sub (center ?G) ?G`；写在 concept 的块里、结论里有第一个前提没有的变量的引理，
    导出之后如 `comm_group ?G ⟹ subgroup ?A ?G ⟹ normal ?A ?G`）。向前的产物进查找表，证条件时用得上；证明不了它没有正当的用法。
    3.5 的"结论不是 concept fact 的那一种允许向前用"因此在 flex mode 下不变。
  - 第一个前提是 concept fact、结论是结构项以常量开头的 concept fact 的（`center_comm: grp ?G ⟹ cgrp (center ?G)`）。
    改标 `[concept_intro]` 之后这条结论不再自己在手上；要它在手上才行的用法（由它再向前拆出的关系进查找表；给 `blast` 当见证）得不到，
    所以证明不了拒绝它不是误杀。这改他 2026-12-01 12:48:20、13:32:08 UTC 定的"报错并提示改用 `concept_intro`"：
    strict mode 下照旧报错；flex mode 下改成报警、向前用【concept B2 照上面的原则定；这一处改动报给了他】。
  后两种的向前用靠 3.5 的向前用规则，它没有实现；在那之前今天的代码拒绝一切第一个前提是 concept fact 的引理
  （"cannot have a concept fact as its premise"）。代价是 3.5 记的：这样的引理向前用会转一圈被扣，带循环的 warning。
- 报警与报错的文字说出更合适的办法：`concept_intro`，或 Isabelle 自己的办法（`[simp]`，证条件是 simplifier 的事；按名字用）。
  提示哪一种照上面"检查"里的判据，句子在下面"文案草稿"。
- 此前"两类"的写法（他 12:52:12 UTC 对它说「我不反对，但建议进一步深思，建议 run Opus agent team；如果你认为你深思够了，我不反对通过此议案」）
  与评审对它的裁决（`ai-artifacts/concept_strict_mode_review_2026-12-02/ruling.md`，不提交）由上面的原则取代。
  裁决里仍然用得上的：它的第二问（上面 TAT 一条）；它查出的事实（今天的代码怎样对待第一个前提是 concept fact 的引理）。
- flex mode 下包不另外替用户登记别的东西【concept B2 定；作者 2026-12-03 06:55:21 UTC 交它定：「你自决」】。
  两种用法都要的人把两个 attribute 同写；这只对 `[concept_intro]` 今天收的引理成立（结论是结构项以常量开头的 concept fact，如 `sg_group`）。
  结论是关系的引理与结论里有新变量的引理，`[concept_intro]` 今天不收。
- 检查接受的：两个模式下照今天收。结论是关系、没有造东西的引理在内【作者 13:25:32 UTC，对本会话 13:23:48、13:24:41 UTC 的建议
  （`[concept_extraction]` 只收结论里有 concept fact 的引理，结论是关系的由用户标 `[simp]`、`[intro]`）：
  「不是。…`normal ?N ?G ⟹ subgroup ?N ?G` 用户想标注 [concept_extraction] 的话是合理的是可以的啊」】。

**关系之间的蕴含（`normal ?N ?G ⟹ subgroup ?N ?G` 这样的引理）：证条件是 simplifier 的事**【已定：作者 2026-12-02】：
- 证一个不是 concept fact 的条件（如 `subgroup t u`）是 condition solver 的事。它的引擎是 Isabelle 的 simplifier（先在手上的 fact 里查，再 `asm_full_simp_tac`），
  不是 `concept_fact` 的搜索【13:20:41 UTC：「condition solving 用的是什么引擎？跟 concept_fact 有半毛钱关系？」】。
- 所以这样的引理要在证条件时起作用，用户标 `[simp, intro]` 就够
  【13:22:05 UTC：「既然是用 simplifier，你把 `normal ?N ?G ⟹ subgroup ?N ?G` 注册成 simp, intro 不就够了吗？」】。
  condition solver 读的是 `[simp]`：它用的 simpset 出自上下文的 simpset。手上的 fact 怎样进这一步定了：
  此前是给每条 fact 加一条规则 `F ≡ True`，作者 2026-12-03 否了这种规则（条件计划第 8 节第 7 项），08:46:21 UTC 批了替代的做法（条件计划 4.2）。
  `[intro]` 它不读，那是给用户自己的 `auto`、`blast` 用的。
- 包不为关系之间的蕴含加表：那不归 `concept_fact` 管
  【13:04:38 UTC：「关系之间蕴含甚至连 concept intro rule 都不是，你是要扩展 the concept_fact engine 吗？」；
  13:21:09 UTC，对"在 concept 包里加一张表记关系之间的蕴含、这种引理不再向前用"：「…这他妈都不是同一套引擎负责的东西」】。
- 用户把它标成 `[concept_extraction]` 也合理，照收（上面"检查接受的"一条里他 13:25:32 的话）。
  两种标法各归各的引擎：`[concept_extraction]` 让 assumption destruction 向前用它，`[simp]` 让 simplifier 证条件时用它；用户可以只标一种，也可以都标。
  包不为这种引理另加东西，也不禁它【这两句是 concept B2 13:26:05 UTC 对他说的，他没有另说】。
- 他的批评【12:50:57 UTC，对"声明晚了要不要补全"那一问的问法】：「首先你这里再次犯了过度依赖 concept_extraction 的错误！」。
  本会话由此的读法【13:26:05 UTC 对他说了，他没有另说】：证条件是 simp 的事，设计不该靠某条引理被向前用来保证它。
- 把这个道理推到别的结论是关系的引理上（造了东西的，如 `subgroup ?H ?G ⟹ group ?G ⟹ subgroup (normalizer ?G ?H) ?G`），是本会话推的，不是他说的；
  包为它们做不做事在下一段。

**包不另存结论是关系的定理**【concept B2 提的；作者 2026-12-03 06:58:25 UTC 同意：「好，赞同」。
他先问 06:57:49 UTC「啥意思？你要替用户自动标记 `[simp]`？」，本会话答：不是，包什么都不替用户标，用户要它在证条件时起作用就自己写 `[simp]`；
对这类引理包不造任何额外的机制，只在用户把它标成 `[concept_extraction]` 时照已批的文案提示】：
- 合并小组的设计里有一块不做：`[concept_intro]` 也收结论是关系、造了东西的引理；包带着变量存一份这种定理，证条件时由一个 simproc 去查；
  后来声明的 extraction rule 补全存下的东西；每来一条 fact 把对得上的存下的定理代入。
- 依据是他上面的话：证条件是 simplifier 的事，Isabelle 自己的 `[simp]` 就管它，不归 `concept_fact`，包不为它另造机制。
- 所以检查的结论只有三种：extraction rule；`[concept_intro]`（结论是造出来的结构上的 concept fact，如 `sg_group`）；
  都不是，照 Isabelle 自己的办法（`[simp]`、`[intro]`、`OF`）。`[concept_intro]` 照今天，不收结论不是 concept fact 的引理。
- 量到的【concept B1；取消 record extension 的设计上，它的移植加 concept A1 的搜索；一个 24 条引理的库，40 个目标各用 `concept_fact`、`simp`、`auto`，
  共 120 次，一次运行；结果在 `ai-artifacts/concept_B_prototype/port/abuse/out/` 的 `run26_facts`、`run27_both`，不提交】：
  结论是关系的引理只标 `[simp]`、结论是造出来的结构上的 concept fact 的标 `[concept_intro]`、结论是前提各部分上的 concept fact 的标 `[concept_extraction]`，
  证出 106 次；24 条全标 `[concept_extraction]` 是 87 次，时间是前者的二十多倍。没证出的 14 次里 11 次是 `concept_fact` 用在关系的目标上（它不管）；
  另 3 次是同一个目标 `giso G K h ⟹ group G`，把结论是前提各部分上的关系的引理同时标 `[concept_extraction]` 就证出。
- 这次运行没有覆盖的【concept B1】：simp 改写了实例的字段之后才碰到的条件（上面同态的像那一条；`[simp]` 也对不上，要 `OF` 或把引理写进 concept 的块里）；
  前提里有结论没有的变量的关系引理（simp 规则给不了值，按名字用）；带别的前提的 `sub`。
  全局 `[simp]` 在大的 simpset 里会不会拖慢或转圈，由写库的人负责，和平常用 Isabelle 一样；没有量过。
- 这个决定丢掉的一种功能（前提里有结论没有的变量的关系引理：不做的那一块用得上它，当时的 `[simp]` 用不上），由替代 fact 规则的做法补上了：
  引理标 `[simp]`，它的条件由 HOL 的 solver 拿手上的 fact 合一去证（下面"没有定的"第 8 项）。
  concept B1 的库里 13 条结论是关系的引理有 2 条是这一种（`exact2_left: exact2 D G A g i ⟹ ghom G D g` 与 `exact2_right`），
  它的 40 个目标没有一个碰到它们，所以那次运行对这一种什么都没有说【concept B1 2026-12-03】。HOL-Algebra 里的计数与分类在第 8 项。
- concept 自己的 header 假设（`ring_ideal` 的"`I` 是这个环的理想"）：**包自己给它加一条 simp 规则 `C ?S ⟹ 假设 ≡ True`**，写 concept 的人不用标
  【已定：作者 2026-12-03 02:12:58 UTC 在会话 concept B1 里，对它的问「包自动加这一条，范围照上面两个条件，同意吗？我建议同意。」：「同意」；
  提议是他自己的，2026-12-02 16:03:09 UTC 在同一会话里：「建议只自动加 `the_fact ≡ True` 是否更安全一点？也能达到同等效果？」；
  本会话在 concept B1 的转录里核过这两句】。
  - 范围是三个条件：导出之后这条假设除了 `C ?S` 没有别的前提；它不是 concept fact；它里面出现结构 `?S`。
    自己带前提的假设（`x ∈ I ⟹ x ∈ carrier` 作全局规则会在每个"属于 carrier"的地方被试）留给写 concept 的人。
    第三个条件【已定：他 2026-12-03 02:34:37 UTC 在同一会话里：「> 加第三个条件，陈述里要出现结构／好」；本会话在它的转录里核过】：
    只说类型的假设，如 `assumes fu: "finite (UNIV :: 'a set)"`，它的规则 `fz ?S ⟹ finite (UNIV :: ?'a set) ≡ True` 对得上任何类型的 `finite UNIV`，
    拖慢不相干的目标（concept B1 量的，`ai-artifacts/concept_B_prototype/port/corner6/Type_Only.thy`，一次运行：
    `finite (UNIV :: 'b set)` 从 149 微秒到 507，`finite (UNIV :: nat set)` 从 154 到 217）。这样的假设要规则的话由写 concept 的人标 `[simp]`。
  - `[intro]` 不自动加【已定：他 2026-12-03 02:15:04 UTC 在同一会话里，对 concept B1 的问「不自动加 `[intro]`，同意吗？我建议同意，
    因为证条件用不着它，而代价会落在所有人的 `blast` 和 `auto` 上。」：「同意」；本会话在它的转录里核过】。要 intro 规则的人自己标 `[intro]`。
    concept B1 对他说的代价是论证的，没有量。
  - 限度与跑过的【concept B1 对他说的；concept A1 2026-12-03 在它带这条规则的拷贝上跑的，`ai-artifacts/concept_A_prototype/noext_derived/` 的
    `Command_Test.thy` 末节，不提交】：假设是等式（`mult one one = one`）时，这条规则只证这条等式，不拿它改写（`P (mult one one) ⟹ P one` 证不出）；
    `∀x. x ∈ sel ⟶ x ∈ carrier` 与 `∀x∈sel. mult x one ∈ carrier` 这样的假设 simp 证得出；
    写 concept 的人自己再标一遍 `[simp]` 时两条规则相同，包在不印 warning 的上下文里加它的那一条，用户看不到"重复的改写规则"；
    字段被改写过的实例上对不上，随 E 区的导入合上了（下面"没有定的"第 5 项）。
  - 实现：已提交，`contrib/concept` `c4596d2` 起包在 `define` 里加这条规则（`concept_package.ML` 的 `proved_by_simp`），读它的 `header_rules` 是 `00ec74c` 加的。
  量到的【concept B1，新类型层加搜索，`ai-artifacts/concept_B_prototype/port/abuse/blocks_header/`、`blocks_header2/` 与
  `out/run32_header/`、`out/run34_header2/`，不提交】：没有这条规则时，这条关系与靠它的三个 concept fact 的目标，在块里、作为 simp 的前提、
  交给包之后，三种情形下都证不出；有了之后 `simp` 与 `auto` 四个全证出，`concept_fact` 证出三个 concept fact 的目标。开块的时间没有差别。
  没有采用的两种【concept A1 提过，concept B1 反对，concept A1 同意不做】：开块时把每条 header 假设交给包；为原子的 header 假设在激活列表里加一条。

**文案草稿**【concept B2 拟，照公共索引第 10 节的规则；逐句由作者批。他 2026-12-03 01:40:13 与 01:45:54 UTC 批了两种第一句、两种第二句、
两个模式下都报错的那一句，05:00:48 UTC 批了结构是结论自己的 `∀` 绑定时的那一句，原话在各条里。
不是他逐字批的有两处，各条里标着：查出不止一个项时的复数句（他 02:49:29 UTC 交本会话想清楚）；方括号之外不加反引号
（在他 01:45:54 UTC「反引号可加也可不加」之内）。两处都不等他确认，原话在 3.3 第 5 项末】：
- 报警与报错是同一句，只差一个词：flex mode 的报警写 `should not have`，strict mode 的报错写 `cannot have`（与 3.4 已批的九句同一种句式）。
  理由：flex mode 下这条规则登记了，说 `cannot` 不是实情。下面各句写的是报警的样子。
- 每条文案两句：第一句说查出了什么，第二句说更合适的办法。规则只有一个前提时 `its first premise` 换成 `its premise`。
- 第一句，那一遍查出了东西时【已批：他 01:40:13 UTC「1. 批准。此时不需要重复 the term. 直接 "A concept_extraction rule should not have a conclusion
  containing a term that its first premise does not contain."」】。查出的子项不列出来：
  `A concept_extraction rule should not have a conclusion containing a term that its first premise does not contain`
  - 查出的东西不分种类，都叫 term：造出来的项、字段作用在别的参数上、λ 抽象、第一个前提没有的变量
    【他 2026-12-03 02:50:38 UTC：「variable 难道不是 term 吗？你这样 a variable and a term 不很奇怪吗？」】。
  - 所以第一句只有两个样子，照查出的子项的个数取：一个时就是他批的那一句，不止一个时 `… containing terms that its first premise does not contain`。
    什么都不列。复数的这一句是 concept B2 定的，他没有逐字批
    【他 2026-12-03 02:49:29 UTC，对"查出变量、或不止一个东西时是不是同样不列"这一问：「请你自己好好想清楚！别给我制造思维负担好吗！」】。
- 第一句，那一遍没查出东西、不接受只因为第一个前提是 concept fact 而结论是结构项头上是常量的 concept fact 时（如 `C ?S ⟹ D (C.q ?S)`，一个前提）
  【已批：他 01:40:13 UTC「2. 批准」】：
  `A concept_extraction rule should not have a concept fact as its premise and a concept fact about the structure "C.q ?S" as its conclusion`
- 第二句，两种里取一种【已批：他 2026-12-03 01:45:54 UTC「3. 批准 Declare your rule `[concept_intro]` instead. 中括号要加，反引号可加也可不加／
  Use your rule as an ordinary lemma instead: declare it `[simp]`, or use it by its name with the attribute OF」；
  头一种后面不跟解释是他 01:40:13 UTC 定的：「Declare your rule `[concept_intro]`. 就够了不需要后面的解释」】：
  - 提示 `concept_intro` 时：`Please declare your rule [concept_intro] instead`
  - 提示 Isabelle 自己的办法时：`Please use your rule as an ordinary lemma instead: declare it [simp], or use it by its name with the attribute OF`
  【两句开头的 `Please`：作者 2026-12-05 05:24:06 UTC 对 concept B2 列的四句「可以，四句照右边改」；出自他 05:18:55 UTC 在会话 concept D 里定的规则
  "叫用户去做什么的那句以 Please 开头"（公共文件第 10 节）。本块下面的例子与 `Move …` 那一句同样改了；代码里还是旧的，没有改】
  方括号照他说的加在"要用户去标的 attribute"上；反引号不加（Isabelle 的输出里它不是标记）【concept B2 取的，他说可加可不加】。
  句首的 `A concept_extraction rule` 照他批的第一句，不带方括号。
  提示 Isabelle 自己的办法的这一句不细分：说得更具体的句子在有些引理上是错的。等式标了 `simp` 是拿它改写，不是证它；
  有前提的变量不在结论里的引理，simp 只在自己的前提里恰有一条对得上时才给得了那个变量值；
  同态的像那一条在 simp 改写了 `carrier` 的实例上标 `simp` 也对不上，要 `OF`。
- 拼起来的两个例子（印出来各是一行，两句之间一个句号，行末没有句号）：
  - `sg_group`：`A concept_extraction rule should not have a conclusion containing a term that its first premise does not contain. Please declare your rule [concept_intro] instead`
  - `subgroup ?H ?G ⟹ group ?G ⟹ subgroup (normalizer ?G ?H) ?G`：第一句同上，
    第二句 `Please use your rule as an ordinary lemma instead: declare it [simp], or use it by its name with the attribute OF`
- 两个模式下都报错的那一种【已批：他 01:45:54 UTC「4. 批准」】（结论或只隔着 `∀` 的那条 concept fact，结构项头上的变量不在第一个前提里），
  写 `cannot have`，后面有一句出路：
  `A concept_extraction rule cannot have a conclusion about a structure unconstrained in the first premise: ?K. Please move a premise that contains ?K to the front`
  （结论的变量必在某个前提里，3.4 第 8 句保证，所以总有这样一个前提可挪。挪过之后的规则从头再判一遍，可能得到 3.4 的一句拒绝或这里的一句报警。）
  这个变量是结论自己的 `∀` 绑定的时候，没有名字可印，也没有前提可挪：第一句到 `first premise` 为止，第二句换成"当普通的引理用"那一句
  【已批：他 2026-12-03 05:00:48 UTC，对这一句：「1 批准」；concept B2 拼的，两半各是他此前批过的句子】：
  `A concept_extraction rule cannot have a conclusion about a structure unconstrained in the first premise. Please use your rule as an ordinary lemma instead:`
  `declare it [simp], or use it by its name with the attribute OF`（印成一行）
  规则只有一个前提时（`sg ?J ?G ⟹ ∀K. group K`），这一句里的 `the first premise` 换成 `the premise`，照 3.4 的规矩。
  带 `?K` 的那一句用不着这一条：`?K` 是后面某个前提的变量，规则至少两个前提。
- strict mode 的报错里不提 `concept_strict_mode` 这个 option（那时的草稿名是 `concept_strict`）【他 01:45:54 UTC：「赞同strict mode 的报错里提不提选项 concept_strict」，
  concept B2 读作赞同它"不提"的建议，回他时说了这个读法】：读报错的多半是工具，提了等于教它关掉；人从文档知道。
  代价：建在迁移库上的人读到报错时，从文案里看不出切回 flex mode 这条出路。

**`[concept_extraction]` 的 `del`**，像 Isabelle 的 `[simp del]`
【已定：作者 2026-12-03 02:58:32 UTC，对 concept B2 的建议（下面头三点，建议同意）：「按你建议来」；新评委的裁决末尾提过】。
- 规则只在 theory 里，`del` 去掉命题相同（不计变量的名字）的那些；与 `simp del` 一样，合并进一个还有这条规则的 theory 时它会回来（两种 import 的次序都测过）。
- 这条规则已经存下的结果不跟着撤（2.3）。
- `[concept_intro del]` 先只做 theory 层：证明里与 local theory 的各个 level 上要另加一个"删掉的命题"的集合，每个目标查条目时都要读它【concept B1】，没有设计。

实现的状态【concept B1】：已提交（`contrib/concept` `c4596d2`，2026-12-04）；报告 `REPORT_round2.md` 与测试在 `ai-artifacts/concept_B_prototype/port/fork_del/`，
都不提交；评审过（`ai-artifacts/concept_B_code_review_2026-12-03d/ruling.md`）；五句文字作者批了（本块末）。
下面各条是 concept B2 2026-12-03 照「像 `[simp del]`」与"只在证明了失败时报错"定的，告诉了作者：
- **`[concept_intro del]` 去掉什么**：声明这条规则时包为规则自己放进 theory 部分的全部条目（它的陈述、补强放的 base 事实与补强另添的那一条），谁放的都去掉；
  theory 里没有这条规则的主条目时什么都不去掉（免得删一条没声明过的定理时不出声地去掉别的规则的条目）。
  别的来源给出同一条命题的条目跟着没了，与 `simp del` 碰上两条定理给出同一条改写规则时一样；系统的条目（实例自己的、视图的）只能由用户再声明成用户的规则才回来。
  补全也一样：从被去掉的条目够得着的一条补全跟着没了，即使一条留下的条目也补出它、或拆开时也给出它；把那条留下的条目再声明一次它就回来。
  规则被拆开时给出的东西照留（2.3）。
- **它的补全也去掉**（2.5）：被去掉的条目的补全、以及由那些补全再补出来的，靠"由哪条条目补出来"的记录去找，不重算。
  一条补全同时又是自己登记进表的（有人声明过它，或系统为实例、视图放的；它"由哪些等式补出来"的记录为空）时留着不去掉：
  `simp del` 也不去掉另外声明的一个实例。
  补全是规则自己的条目换了等式的另一边写，用户没有声明过它、也没有别的办法删它；补全被拆开时给出的东西照留。
  "给出的东西"只指激活真正存下的条目（如一个 concept 讲另一个结构的假设）；此前经视图的规则从补全证出的目标随补全一起证不出了。
  删掉之后才声明的等式不把规则带回来；规则再声明一次时，它对记下的每条等式的补全都重新有【concept B1 的测试 `port/fork_del/Del_Rewrites.thy`】。
- **删一条当前没有声明的规则**：warning，什么都不改；只在 Isabelle 自己会印这类 warning 的地方印（locale 被激活时不印）。
  与 `simp del` 不一样的三处【最后一次代码评审查出，concept B2 定：接受、列在这里；包拿到的只有 theory，不改 Pure 修不了】：
  ML 里直接对 theory 调 `Attrib.global_notes` 时我们印、`simp del` 不印；locale 里的定理在一个实例都没声明过它的地方再删一次，我们每个 interpretation 印一次、
  `simp del` 印一次；theory 层的 `unbundle b`、`open_bundle b = …` 我们印、`simp del` 不印。
  写在 locale 里的一次删除对每个 interpretation 各作用一次，为了后几次不重复印，theory 里有一份只在这一个 theory 之内有效的记录（下一个 theory 开头清空）。
- **在证明里、或写在语句的假设上**：报错，因为这次删除确定做不成。只在用户自己写在那里时报；locale 被激活时带进来的声明与删除（证明里的 `interpret`）什么都不做、也不出声
  【代码评审之外的一次核对查出、concept B1 跑出来的：此前证明里 `interpret` 一个存着 `[concept_extraction]` 声明的 locale 会报"Cannot declare … inside a proof context"而失败，
  提交了的代码里也是；修法对添加与删除的四种写法都用：只在 `Context_Position.is_visible ctxt` 时报错】。
  bundle 由证明里的 `include`、`including` 带进来时，带着的 `[concept_extraction]` 的声明或删除、`[concept_intro del]` 不生效（locale 被激活时同样）；
  此前 `including` 一个带 `[concept_extraction]` 的 bundle 会报"Cannot declare …"。不生效的地方怎样报，见下面"local context 里的声明"。
- **local context 里的声明：不生效，不想办法让它生效；在哪里出声照作者 2026-12-07 改了的要求重定（下面"作者改了要求"）**【作者 2026-12-05：04:59:13 UTC「那我建议直接放弃 bundle，主要以合理的方式报错/报警就好」；
  05:10:07 UTC，对 locale、class、locale 的假设上的同类失效"也照 bundle 办吗"：「照 bundle 办，只报 warning」；
  05:15:43 UTC「我觉的就不要分了，就说不能在 the local context 下添加就行了？」；05:19:58 UTC 对下面四句文字：「可以」】。
  - 用词：local context 指 theory 与证明之外的上下文：一个 local theory 的各个 level（Isabelle 的词，`Local_Theory.level`：local theory 里叠着的一摞上下文，
    最底下的 level 1 是 target 的上下文，每嵌套一个不带名字的 `context … begin` 再压一个），locale、class 打开时的上下文，`includes` 带进 bundle 的那个上下文。
  - 不生效的几处【头脑风暴 `ai-artifacts/concept_context_declaration_brainstorm_2026-12-05/verdict.md`，不提交】：`[concept_intro]` 写在 bundle 里、
    由 `context includes b` 或 `lemma includes b` 带进来时（concept B1 2026-12-04 跑过，`ai-artifacts/concept_B_prototype/port/last_look/Bundle_Probe.thy`，不提交；
    Isabelle 的 `[simp]` 在这里生效，证明里的 `including b`、theory 里的 `unbundle b` 登记）；locale 里声明的规则在 locale 内部（读代码）；
    写在 locale 假设上的 `[concept_intro]` 在 locale 内部（读代码）；class 里声明的规则在 class 内部
    【跑过：concept B1 2026-12-05，在 `6c5cbbe` 上，`ai-artifacts/concept_B_prototype/port/class_probe/`，不提交：`context cls begin … end` 与子 class 的块里都证不出；
    theory 里经 class 的 interpretation 证得出（`'a::cls` 上、`instantiation nat :: cls` 之后的 `nat` 上），没有 instance 的类型上证不出；今天这里不印 warning】。
  - 不取的：推迟到第一次用时再做的登记（头脑风暴排第一，时间没有量，攻击查出六处要修）；整张表改成 `Generic_Data`（慢 4 到 6 倍，
    证明上下文里的一份是建它那一刻的拷贝，只写进 theory 的东西到不了已经打开的 level）；Pure 的 bundle 代码里加记号。
  - 四句文字【已批，作者 05:19:58 UTC】：
    `A concept_intro rule⌂ cannot be added to a local context; it takes effect only in the theory and in proofs`
    `A concept_extraction rule⌂ cannot be added to a local context; it takes effect only in the theory`
    `A concept_intro rule⌂ cannot be deleted in a local context; the deletion takes effect only in the theory`
    `A concept_extraction rule⌂ cannot be deleted in a local context; the deletion takes effect only in the theory`
    它们取代下面"写在还没有 interpretation 的 stock locale 里"那两句（与 `concept_extraction` 的两句）。
  - **作者改了要求（2026-12-07，会话 concept B2）：不生效的注册不许不出声**。下面"机制""印在哪里""做法"三条照这个要求写：
    09:35:21 UTC「那我的意思是对任意在 local context 下的 concept_extraction 等注册都 warning，不区分是否是来自 bundle」；
    09:35:46 UTC「我说的 local context 还包括 proof context 例如 lemma 开启的」（他这里说的 local context 比上面"用词"一条宽，包括证明的上下文）。
    起因是代码评审指出的 locale、class 里写 `unbundle b` 不出声（下面"印在哪里"的 N8 一行），他 09:31:04 问「为什么不 warning？能 warning 一下不挺好的？」。
    09:39:07 UTC「我的意思是至少 warning, 但 error 也是可以的」：要求是"不生效的注册不许不出声"，报错也算出声；所以证明里用户自己写的照旧报错。
    **用哪一种定了**【09:42:45 UTC「可以的，按你建议来吧」，答的是"一律 error 有问题，建议除证明里直接写的那一处外都用 warning"；
    他先问过 09:39:25「我认为一律 error 也不错，但不确定会不会有问题，你觉得呢？」】：证明里用户自己直接写的报错（今天就是），其余各处 warning。
    一律报错的两处问题：locale、class 里直接声明在 interpretation 处是生效的，报错等于禁止这种写法；bundle 那几处报错会让整个 bundle 在 local context 里
    用不了（别的声明也带不进来）。
    （当时报给他的第三处"包分不开 bundle 的作用与 locale 被重新打开、被 `interpret`"不对，见"机制"一条；前两处已足以支持这个决定。）
    那时不出声、照这个要求该出声的：`context includes b`、`lemma includes b` 与带 `opening` 的几种写法、locale 与 class 里的 `unbundle b`、证明里的 `include b` 与 `including b`。
  - **机制**【concept B1 的三个只读小组，`ai-artifacts/concept_local_context_warnings_every_place_2026-12-07/` 的 `verdict.md`、`general_verdict.md`、`most_general_verdict.md`，不提交】：
    - 包分得开的：Isabelle 的 `really` 标志在 locale 被激活、被 `interpret` 时是关的，所以这些重复与 bundle 的作用分得开。
    - 包分不开的只有一种：bundle 由 `includes`、`opening` 带进 local theory 的那一次作用，与 local theory 在它存着的各层上下文上重复声明的作用。
      两者的可见性、`really`、`redeclaring`、level、bottom locale 完全一样【跑过：`ai-artifacts/concept_B_prototype/port/lwarn_probe2/probe2.out` 第 27 行对第 10 行】。
    - 不改 Pure 能出声的三组：locale、class 里的每条声明（今天就是）；locale、class 里面的 `unbundle b`、`open_bundle b`，恰一次（`redeclaring` 加 `really`）；
      证明里 `include b`、`including b` 带进来的只在 theory 里生效的三种声明。
    - 不改 Pure 出不了声的六处：`context includes b`、`lemma includes b`、`context L opening b`、`locale … opening b`、`class … opening b`、locale 里面的 `context includes b`。
      要它们出声，`context begin … end` 与 locale 里普通的、生效的声明就会被误报。
    - **不改 Pure 时这六处不出声，作者签了**【2026-12-07 13:08:51 UTC 在会话 concept B1 里「好的，我签字，下面六处不出声」；本会话在它的转录里核过】。
      这是一处功能代价，偏离他 09:35:21 的「不区分是否是来自 bundle」。
    - **改 Pure 的通用做法：作者认为是好主意，要写专项计划、走方案评审**【同一会话，都核过：
      11:30:52「改 Pure 的话可以做成一个通用的机制吗？我不愿意为了一个特定的，只为这个特定的报警，而去改 Pure」；
      13:09:23「有尽可能通用的改 Pure 的方法吗？例如假设类似功能会在未来被别人需要」；
      14:01:06「我认为这是一个好主意，需要写专项计划文件，走方案评审」】。
      形状（`most_general_verdict.md` 1.1）：Pure 在每次施加声明时说明两件事。
      一是这次替谁施加：调用方自己、bundle 单独带进这个上下文、重新激活存着的声明、试算后丢弃，共四种（把没有导出的 `really` 扩成四种）。
      二是这个上下文是不是 local theory 为各层存着的上下文之一。约 30 行、4 个 Pure 文件；有了它六处都出声。
      专项计划写成了（`CONCEPT_LOCAL_CONTEXT_WARNING_PLAN.md`，concept B1 写、维护，不提交），评审过一次（`concept_local_context_warning_plan_review_2026-12-08/`）。
      之后作者让一个 Fable agent 把他在这件事上的决定重查了一遍、由它定（2026-12-08，在会话 concept B1 里；裁定在那个评审目录的 `decision_recheck.md`），计划照它重写了：
      Pure 只留第一件（这次替谁施加，四种），第二件与第三件都去掉；
      他自己提过的几处都出声；一个 locale 存着的声明在某一层被激活的几处（局部的 interpretation、sublocale、subclass、import、重新打开）不出声，作为代价。
      【以上据 concept B1 2026-12-08 的转述，concept B2 没有核它的转录。】重写后的计划还要过一次窄的复审。
      它通过之后取代这一项的"机制"部分；通过之前这一项照这里写的，按"六处不出声"，concept B1 不实现、不提交。
    - 不改 Pure 的做法有一处误报要修：import 在证明里重放（`use_concept`）一条删除时会报。
      修法：`concept_reasoner.ML` 导出一个组合子，设包自己的一个标志、跑、复原；`concept_import.ML` 的 `apply_steps` 用它包住重放的 fold，`set_visible_generic false` 照留。
      包见到这个标志就不出声。不用关掉 `really` 的修法：证明里 `interpret` 要印（下一条），关掉 `really` 的重放会被当成 `interpret` 而误报。
      `concept_import.ML` 是 E 区的文件，concept E 同意了这个修法。
    - **证明里 `interpret` 一个存着只在 theory 里生效的声明的 locale：印 warning，定了**。它不是用户直接写的，属于他 09:42:45 定的"其余各处 warning"
      【他 2026-12-07 14:58:45 UTC 在会话 concept B1 里，对"建议不印"的回答：
      「为啥不印呢？印 warning/error 有什么坏处吗？我之前不都已经决策过了吗？怎么又拿出来？」；本会话在它的转录里核过】。
      不能报错：报错会让这个 locale 在证明里用不了。文字用上面四句，不新拟（他 09:35:46 说 local context 包括 proof context）。
      `interpret` 的作用是 locale 激活，`really` 是关的。不改 Pure 时它能不能与 partial evaluation、method closure、import 的重放分开而不误报，concept B1 在核；
      分不开就是一条新的功能代价，要报他。改 Pure 的通用形状里包的判据原来对"重新激活存着的声明"一律不出声，专项计划要照这一条改。
    - **`[extract_concepts]`、`[concept_import_simp]` 也算这里说的注册，照同一条规则出声**（concept B1 对照他 09:35:21 的「concept_extraction 等注册」判断，concept E 同意）：
      - `[extract_concepts]` 生效与不生效的地方同 `[concept_intro]`：theory 与证明里生效，level 上不生效（`concept_reasoner.ML` 4810 行一带）。
        level 上印 `An extract_concepts fact⌂ cannot be added to a local context; it takes effect only in the theory and in proofs`。
      - `[concept_import_simp]` 只在 theory 里生效（`concept_import.ML` 485-491 行一带），同三种只在 theory 里生效的声明：
        证明里用户直接写的报错，句子同今天的 "Cannot declare/delete a … rule inside a proof context"；其余各处印 warning，句子用上面四句里 concept_extraction 两句的句式，名字换成 concept_import_simp。
        判断复用 concept B1 的 `on_theory`，不另写。
      - 这几句不另报批：句式他定过【2026-12-05 05:15:43 UTC「就说不能在 the local context 下添加就行了」与 05:19:58 批的四句；
        他 2026-12-07 15:05:32 UTC 在会话 concept B1 里「不是，这些文案我之前都定过啊，你怎么又让我定？」；本会话在它的转录里核过】。
  - **印在哪里**（不改 Pure 时；warning 都用上面四句文字）：
    - locale、class 里声明或删除这样的规则处，每次都印，不管有没有 interpretation；写在 locale 假设上的，印在 locale 声明处
      【作者 2026-12-07 06:53:26 UTC 在会话 concept B1 里「可以」，答的是「warning 照刚才那样简化，只在 locale 和 class 里印、用上面那四句文字，可以吗？」；
      本会话在它的转录里核过。"只在 locale 和 class 里"后来被他 09:35 起改了的要求放宽，这一行没有变】。
    - locale、class 里面的 `unbundle b`、`open_bundle b`（裁定表的 N8）：恰印一次。它是引出改要求的那一处。
    - 证明里 `include b`、`including b` 带进来的只在 theory 里生效的三种声明：印。带进来的 `[concept_intro]` 在证明里登记，不印。
    - 证明里用户自己直接写的只在 theory 里生效的声明：报错（今天就是）。
    - 证明里 `interpret` 一个存着只在 theory 里生效的声明的 locale：印（定了，"机制"一条；不改 Pure 时做不做得到还在核，下面的判据还不包括它）。
    - "机制"一条的六处：不印（作者签了）。Isabelle 的 `[simp]` 在 `includes` 处是生效的，用户在这六处得不到提示。
    - theory 里与 `context … begin … end` 块里普通的声明不印，照旧登记。
  - 做法（不改 Pure 时，`verdict.md` 第 2 节的 (A)，包里约 15 行，取代今天的 `warn_uninterpreted`）：一条判据，`really` 开着，并且照所在的地方再看一样。
    在 level 上：最底下的 target 是 locale 或 class（`Named_Target.bottom_locale_of`），并且可见或带 `redeclaring`（N8 靠 `redeclaring` 恰印一次）。
    不在 level 上：不可见（证明里的 `include`、`including`）。
    `really` 单独读作 `Context_Position.is_really_visible (Context_Position.set_visible true ctxt)`（Pure 的签名没有导出 `is_really`）。
    不要"theory 登记过哪些规则"的记录，不看假设、是不是陈述，没有每条声明上的代价要量。
  - 行为不变：locale 里声明的规则在 interpretation 处照样登记（文字里的"in the theory and in proofs"包括 theory 里的 interpretation 与证明里的 `interpret`）；
    `context fixes x assumes A [concept_extraction]` 维持今天的报错。
  - concept B1 的拷贝里做的是改要求之前的"只在 locale 与 class 里印"，过了代码评审（`ai-artifacts/concept_B_item3_code_review_2026-12-07/ruling.md`），没有提交；
    上面的三个判据还没有实现（新的测试取代 `Locale_Warn.thy`），等专项计划定下来。
  - 不取的认法【一个只读的 Opus 小组的裁定 `ai-artifacts/concept_local_context_warnings_mechanism_2026-12-06/verdict.md`；
    concept B1 的探测 `ai-artifacts/concept_B_prototype/port/lwarn_probe/REPORT.md`，builds 1802、1810】：
    - 查一份"这个 theory 登记过哪些规则"的记录、定理带着假设时不查：有假设的 locale 里每条定理都带着假设，locale 的 warning 全没了；
      那份记录也分不开 `context includes b` 与重新打开的 `context L begin`。
    - 看 level、看是不是陈述（concept B1 照探测提的）：在 theory 里的 `unbundle b`、`open_bundle`、局部的 `interpretation` 处误报。
    - Pure 的 `Bundle.apply_bundle` 置一个标志，包据此在带进 bundle 的地方也印（小组推荐的）：作者不改 Pure（上面 06:49:16 的话）。
  - concept B2 定的一处（照他 2026-12-05 05:10:07 的话办，2026-12-06 报了他）：三种只在 theory 里起作用的（`[concept_extraction]`、两种 `del`）
    写在 locale 或 class 的假设上，今天报错，改成照这一条只印 warning；读 locale 或 class 的声明时那一次作用什么都不做，warning 由 locale 自己的那次声明印
    （裁定 2.4 的 `is_stmt` 那一行与 2.7 第 4 点）。上面"在证明里、或写在语句的假设上：报错"一条因此有这一个例外。
    那一行的条件是"不是证明的 body、且 level 为 0"（`not (Variable.is_body ctxt) andalso Local_Theory.level ctxt = 0`）：直接开在 theory 上的证明
    （`instance`、HOL 的 `specification`、`old_rep_datatype`）里都是 body，照旧报错【同一份代码评审的 C1：先前的条件"statement mode 且 level 0"
    把这些证明里的报错也吞了；concept B1 在它的拷贝里改了（没有提交），测试是 Del_Test2 第 15 节】。
- **写在还没有 interpretation 的 stock locale 里**（这一条与本块末它的两句文字，由上面"local context 里的声明"取代；改之前代码照这一条）：warning，不报错。那里什么都没删；之后在 theory 里做 interpretation 时，这次删除作用在整个 theory 上，
  与 Isabelle 的 `declare r [simp del]` 写在 locale 里一样（那里一声不吭）；没有证明了的失败。给 warning 是因为它在 locale 里面完全不生效，而 `simp del` 在里面立刻生效。
- **顺带的写法**：`[concept_extraction add]`、`[concept_intro add]`、`[concept_intro add!]`，与不写 `add` 同义（用的是 Isabelle 现成的 `Attrib.add_del`）。
- **规则的键**：键里的序号是那个 theory 里第几次声明，删掉过的也算在内（此前是"还在的规则的个数"，删一条再声明一条会与别的规则撞键）。
- 没有管到的：规则的 form 因为后来的 selector 等式变了时，删除照今天的 form 去找；块自己的上下文里的条目删不了（没有设计的那一部分）。
  前一种里用户看到的【最后一次代码评审的 D-5，论证的】：规则陈述在一个具体的项上、声明之后才来了一条改写这个项的 `rewrites` 等式时，
  等式带条件：什么都没删，印"Not a declared concept_intro rule:"，而这条规则是声明过的（这句话在这里不成立）；
  等式不带条件：不出声地只删掉补全，规则自己照当时的 form 存下的那一条留着，以后的等式还会再补它。属于 2.3（存下的东西会过时）。
  这一处连同那句文字，随五句文字一起报作者。
- 留着的条目的标记【同一次评审，concept B2 定：接受、列在这里】：一条留着不删的条目若曾与被删的规则的条目并过，它带着并进来的较强的标记留下
  （`c1 [concept_intro]` 与 `pa [concept_intro!]` 的一条补全是同一条命题时，删掉 `pa` 之后 `c1` 仍是安全的）；要撤回得为每个来源各记一个标记。
- 五句文字【已批；concept B1 起草，一个 Opus agent 校过，报告 `ai-artifacts/concept_del_texts_check_2026-12-03/report.md`，不提交】：
  `Not a declared concept_extraction rule:` 与 `Not a declared concept_intro rule:`（定理印在下一行）
  【作者 2026-12-04 13:19:12 UTC：「一、删一条当前没有声明的规则／批准」】；
  `Cannot delete a concept_extraction rule inside a proof context` 与 `Cannot delete a concept_intro rule inside a proof context`
  【他 13:19:12 UTC 先问「这里为什么要报错？」，concept B2 答了（这次删除确定做不成，而后面的证明照"它已经删掉了"写；与他 2026-11-24 对添加形式定的报错同理）；
  13:34:00 UTC：「好的赞同报错」。concept B2 把它读作两句文字一并批了，回他时说了这个读法】；
  `Deleting a concept_extraction rule⌂ inside the locale "L" takes effect only where the locale is interpreted`，`concept_intro` 同样的一句
  【他 13:19:12 UTC：「批准。但这个我感觉可有可无。交给你自决了」；concept B2 定：这句 warning 留着】。
  这两句（与添加时 `A … rule⌂ declared inside the locale "L" takes effect only where the locale is interpreted` 两句）由上面"local context 里的声明"的四句取代，
  作者 2026-12-05 05:19:58 UTC 批的；改之前代码里是这几句。
- **删得精确：做了，已提交**（`contrib/concept` `6c5cbbe`，2026-12-05；作者当天 01:44:23 UTC 对这次提交：「1. 批准。没做代码评审的话做一下」，评审见下）
  【作者 2026-12-04 13:19:12 UTC 问：「你如何确定一个补全的确只是从 the deleting target 中补全出来的？万一是从别的 rule 上补全出来的呢？」；
  concept B2 答：现在确定不了，从被删的规则够得着的补全照删，即使一条留着的规则也补出它（上面"补全也一样"一句）；
  他 13:34:00 UTC 问代价，之后：「好的，支持这个方向。具体请你 run Opus agent team 讨论后自决」】。
  **定了的设计（concept B2 2026-12-04 在小组之后定；`6c5cbbe` 实现了它，在那之前的代码照上面各条）**：小组的定稿在
  `ai-artifacts/concept_exact_deletion_design_2026-12-04/final.md`（三份设计、各一份攻击、一个定稿者；不提交；都是读代码与论证，没有跑）。
  - 一条规矩：一条条目留着，当且仅当有留着的东西放它（一条仍然声明着的规则、一次激活、一条留着的条目的补全）；留下时它恰好是这些各自放的东西并起来的样子。
  - 记录：theory 部分在每条条目旁边记它的各个来源连同那个来源放的东西；来源有三种：一条规则的声明（按它陈述的命题认，用户的与包登记的都算）、
    某条条目的补全、被拆开时给出的（激活的结果与 `[extract_concepts]` 放的，删除从不撤，2.3）。它取代"每条条目补出了哪些条目"那份记录。
  - 删除：去掉候选（被删规则自己的条目，连同由它们一路补出来的），再把候选之外的来源在这些地方放的东西照登记的规矩放回去、重新补全。
    于是另一条规则也放的条目、留着的条目也补出的补全都留下；彼此补出而外面没有来源的一对一起去掉；留下的条目的安全标记、等式记录、定理都是准的。
  - 规则按它陈述的命题找（与 `[concept_extraction del]` 一样），不照它今天的 form 找：上面"没有管到的"里"form 变了"那一种、连同那句 warning 在那里不成立的情形，随之没有了；
    删一条没声明过、只是 form 与某条已声明规则的条目相同的定理，改成报 warning、什么都不删（今天不出声地删）。
  - 包登记的规则（实例的、视图的、导入的副本）照今天仍可以用 `[concept_intro del]` 删，与 `simp del` 能删任何人声明的规则一样；
    `[extract_concepts]` 放的东西算"给出的"，对那样的定理写 `[concept_intro del]` 报 warning、什么都不删。五句文字不变。
  - 做出来并量了【concept B1 2026-12-04：评判 `judgement_B1.md`（接受，机制上七处改动），拷贝 `ai-artifacts/concept_B_prototype/port/concept.exact`，
    报告 `port/exact/REPORT.md`，不提交；它的测试都过，只有"另一条规则也放的 base 事实"那一例照新规矩翻过来】。相对已提交的代码：
    登记都在 5% 之内（100 条规则 +1.1% 至 +2.6%；往一万条的表里加 100 条 fact +4.7%）；查目标与搜索不变（+0.3%、0.0%）；
    合并 theory：表小、或两个 parent 的条目是同一份对象时在 ±2% 至 +5.7%；两个 parent 各有 5000 条不同的 fact 时 +35.7%（70.5 变 95.7 毫秒），
    两个 parent 各自登记了同样的一万条 fact 时 +54.4%（99.6 变 153.8 毫秒），因为多出来的那张表与条目的表键相同，合并时每个键比两遍；
    一次删除扫一遍来源：一千条 0.08 至 0.29 毫秒，一万条 0.8 至 1.1 毫秒（今天 0.06 至 0.09 毫秒）；theory 的数据大 12% 至 21%。
  - 所以大表的合并过不了 5% 这条线（出自作者 2026-12-03 08:44:08 UTC 对两种补全修法的话；他 2026-12-05 11:12:05 UTC 定不设死门槛、量到的都报他）。concept B2 2026-12-04 定：设计不变，把来源并进条目所在的那一张表（不再另开一张同键的表），重做重量；
    仍过不了就退回只管补全的那一半（靠已有的记录倒着查，不加新记录），并告诉作者。
  - **第二版过了线**【concept B1 2026-12-04，拷贝 `port/concept.exact3`（在修退步与 λ 之下补全的那两处改动之上），报告 `port/exact/REPORT_round2.md`，不提交；没有评审】：
    来源与条目放在 theory 部分的同一张表里（一条条目只有一个来源时不重复存任何东西，有几个来源时存各自放的）；条目的类型、上下文部分与等式记录照已提交的样子不动。
    相对已提交的代码（新旧各建三次、交替，取最小）：登记 -1.6% 至 +2.0%；合并 theory 每一行在 -1.0% 至 +1.3% 之间，
    两个大的：各有 5000 条不同的 fact +0.6%（第一版 +35.7%），各自登记了同样的一万条 +1.3%（第一版 +54.4%）；查目标与搜索 -0.9% 至 +1.3%。
    线之外的两项：一次 `[concept_intro del]` 扫一遍 theory 部分，一万条 0.72 至 0.95 毫秒、一千条 0.08 至 0.28 毫秒（今天 0.06 至 0.09 毫秒），只有删除付；
    theory 的数据大 7.2%（一万条 fact）至 16.3%（一百条规则连同补全）。
    放回去的那一步被上限拦下的情形造得出来（上限设成 0 再删）：那句撞上限的话在删除处恰好印一次。
  - 评审过【2026-12-04，`ai-artifacts/concept_B_code_review_2026-12-04f/ruling.md`：改完所列各处即可通过】。查出一处缺口，比这次改动早：
    theory 层的一次激活碰到 theory 里已经有的条目时，不算这条条目的来源（激活只交出当时表里没有的东西）。于是删掉最先放这条条目的那条规则时，
    它跟着没了，虽然给出它的那次激活、或那条 `[extract_concepts]` 声明还在；声明的次序倒过来就留着【论证的，没有跑】。
    例：先 `[concept_intro]` 声明 `imon_mon`，再对它写 `[extract_concepts]`，再 `[concept_intro del]`：`mon imon` 没了；先 `extract` 后 `intro` 再删则留着。
    concept B2 定：theory 层的遍历把它碰到的每条条目都记成"给出的"来源，碰到的与新放的一样；这样那条规矩在两种次序下都成立，
    "挡了不丢东西"（3.3 第 4 项里他接受挡的理由）也仍然成立，同一条命题先 `intro` 后 `extract` 与反过来时标记不同的毛病一并没有了。
    concept B1 做并重量；登记、合并、查目标过不了 5% 时，退回"接受并列出这种丢失"，那时本文件讲激活交出什么的两句要改，并告诉作者。
    做出来并量了【concept B1 2026-12-04，拷贝 `port/concept.exact4`，报告 `port/exact/REPORT_round3.md`，不提交】：原先量的各行（登记、合并、查目标）都在 +1.2% 之内。
    登记给一条已有的条目更强的标记时，这条条目当作新的补全一遍，它直接的补全因此带上更强的标记，与已提交的代码一样【concept B1 加的；评审裁定：对、需要、干净】。
    核对过【2026-12-04 一个 Opus agent，`ai-artifacts/concept_B_code_review_2026-12-04f/x1_check.md`】：没有查出缺陷，证明里面的行为没有被碰到。
    小组评审过【2026-12-05，作者当天 01:44:23 UTC 批准这次提交时说「没做代码评审的话做一下」；`ai-artifacts/concept_B_code_review_2026-12-05g/ruling.md`】：
    代码不用改，测试文件补两处后可以提交；裁判自己核了证明里面的行为与已提交的代码相同。
    核对要的一个测试与一行代价补上了，代码一个字节没有动【concept B1，报告的最后一节】：碰到的条目在表里自己就是声明过的、并带着等式的记录时，
    它照记录里的等式补全，两种声明次序下存下的相同（225 项检查）；同一条规则重新声明成更强的标记时与已提交的代码同价（+0.2%），标记相同时便宜四分之一。
    补法起作用的那种登记另量了：一条 fact 被拆开时给出的条目是表里已有的。已提交的代码把这样的条目略过，所以那种登记比"给出新条目"的便宜；
    现在它与给出新条目的一样贵，不会更贵：100 条 fact，20.7 毫秒变 24.2 毫秒（+16.6%），每条碰到的条目多约 880 字节的 theory 数据；
    给出新条目的登记 24.2 对 24.4 毫秒（+0.7%）。这一行按字面过了 5%，作者接受【2026-12-05 01:36:25 UTC，对"这一行接受吗"：「4. 接受」】。
  - 删除时放回去的那一步是一次普通的登记，照登记那样说话：被上限拦下时在删除的命令处印那句撞上限的话（那时它成立，也说明了为什么少了东西），
    循环的 warning 可以重复印【concept B2 定；concept B1 的拷贝原先把这一步做成不出声的】。放回去的那一步里的激活不是浅的（量到的：与第一次登记差不多贵），只是删除时的代价。

**没有定的**（各项的编号不改，定了的留一行）：
1. （文案：见上面"文案草稿"；不是他逐字批的两处不等他确认，依据在 3.3 第 5 项末。）
2. （定了，已启用：随取消 record extension 的实现一起提交，`c4596d2` 的 `check_extraction` 与选项 `concept_strict_mode`。）
   先只管第一个前提不是 concept fact 的引理；第一个前提是 concept fact 的引理照旧拒绝，到 3.5 的向前用规则做出来时才换成两个模式的做法。
3. （concept B2 定）两个 attribute 同写在一条检查不接受的引理上时照样报警或报错（`[concept_intro, concept_extraction]`，
   或已经标了 `simp` 的引理再标 `concept_extraction`，那时文案提示的办法用户已经做了）：一条规矩，没有特例；文案里的 `instead` 说的正是去掉这个标记。
4. AoA 不经 TAT 单独跑时不经过 `TAT_Std`（它的 REPL 会话建在 `Minilang_AoA` 上）。只在 AoA 在 theory 层声明 `[concept_extraction]` 时才有关系
   （证明里这个 attribute 在任何模式下都是报错）。
   读过了，它不这样做，这一项现在没有对象【会话 TAT concept 2026-12-03 读 `contrib/Isa-Mini`（`eb8d4ee`）的 `Agent/` 与 `library/`，没有跑】：
   Isa-Mini 里没有出现 `concept_extraction`、`concept_intro`、`extract_concepts`；Minilang 与 agent 每一处用 attribute 都是在证明的上下文上
   （`Attrib.attribute ctxt`、`Attrib.eval_thms ctxt` 等），没有往 theory 或 local theory 里存定理的地方。Isa-Mini 以后若在 theory 层声明东西，这一项要重看。
5. 包给 header 假设自动加的那条 simp 规则，在 selector Simpset 改写了字段的实例上对不上（规则的左边不再匹配）：**已合上，随 E 区的导入**
   【作者 2026-12-03 06:07:35 UTC，对"等导入，还是先做一个临时的补法"：「等导入。马上就会做的！」】。
   - 合上它的代码：`contrib/concept` `7328b05`（导入）与 `c20e5db`（删除够到副本）；测试在 `tests/Import/Import_Test.thy`，"An equation of rewrites; the rules for the assumptions of a header"一节。
   - concept B2 对着本项读过代码（2026-12-07）：规则是 concept 的一行、带 header 标记、随视图传下去；带前提的副本照下面强的判据（`Concept_Package.left_shows_instance`）才声明。
   - concept E 照 concept B2 要的补了四条测试并跑过：实例上 `simp` 证得出 `good {0..5} 0`（`good {0..6} 0` 证不出作对照）；视图处带前提的副本；
     不带参数、带 `if` 条件的实例上的副本（前提里没有 schematic 变量，照样声明）；删除。第四条查出 `7328b05` 的删除够不到副本，`c20e5db` 修了。
   - 下面各条是合上之前的设计与讨论，留作这一项的依据。
   - 跑过了【concept A1 2026-12-03，它带这条规则的拷贝，`Command_Test.thy`；concept B1 转述】：
     `rp int.rp ⟹ rel (rp.sel int.rp) (rp.monoid int.rp)` simp 证不出。写 concept 的人自己在 header 假设上标的 `[simp]` 有同一个缺口。
   - 终稿【concept B2 2026-12-03 起的小组：三份设计、两份攻击、裁判；`ai-artifacts/concept_header_rule_at_instances_design_2026-12-03/final.md`，不提交；
     读代码与各计划论证的，没有跑；它靠的 E 区的导入只有设计、没有代码】：
     - 本质：这条规则就是包替写 concept 的人在 header 假设上写的 `[simp]`，所以走 concept 的每条 `[simp]` 规则走的那条路：
       记成这个 concept 的"体内 fact 登记表"的一行，由 E 区的导入抄到每个视图与实例上，抄的时候照那里 simp 看到的写法改写过
       （`CONCEPT_E_IMPORT_PLAN.md`）。这是 Isabelle 在 `interpretation` 的 `rewrites` 之下重放 locale 的 note 的 concept 版；不另造机制。
     - 谁做什么：concept A1 添一个读的函数（终稿叫它 `Concept_Package.header_rules: theory -> string -> thm list`，一个 concept 得到了这条规则的各条定理）
       与下面第三个测试的判据；E 区的钩子在每个 concept 声明时把它们记成行，导入照常抄；`concept_instance`、`add_instance_entries`、
       intro table、激活列表、查找表、搜索、2.5 的补全都不动；B 区与 C 区什么都不用建。
     - 哪些副本被声明成 simp 规则，三个测试：导入本来的判据（副本的左边不是原来那一行左边的实例才声明）；导入本来的排除（两边相同的不声明）；
       新的一条：带前提的副本，它的左边得仍然定得住那个前提（"里面出现结构"那个条件搬到副本上；取哪种写法见下面"终稿 C(a) 节列的四件"第二条）。不带前提的副本总是声明。
     - 带参数的实例与体内的实例，副本要在 `import_concept`、`use_concept` 之后才有，与别的每一行一样（作者 2026-11-22 的规矩，终稿引的 C 区与 E 区计划）。
     - 例（终稿 B3，从头走了一遍，带七个目标）：不带参数的实例 `m5`（`carrier = {0..5}`）上得到封闭的副本 `good {0..5} 0 ≡ True`，
       今天证不出的 `good (carrier …) (one …)` 化成它之后证出；视图 `twin.snd ?S` 上得到带前提 `twin ?S` 的副本，那里没有实例，此前的候选什么都给不了。
     - 代价：HOL-Algebra 的九个 locale 若是 concept，得到这条规则的 header 假设共 6 条（其中 3 条原来就标着 `[simp]`）；
       一个不带参数的实例上 1 到 5 条封闭的副本，声明时合计不到 1 毫秒；封闭的副本在不相干的目标上的开销在波动之内（一次运行）。
   - 终稿 C(a) 节列的四件：
     - 这个设计本身（规则成为登记表的一行，随导入抄到各处）：照做；不做临时的补法（作者，上面）。
     - 包加的这条规则在实例上的副本，左边看不出是哪个实例的，不成为 simp 规则。
       【作者 2026-12-03 06:15:53 UTC：「我一开始说的不是只是至多 `xxxxx \<equiv> True` 这种吗？是不一样对待的啊」；
       06:18:04 UTC：「我觉得禁止也是可以的啊」；06:19:47 UTC，对 concept B2 又来问这一点：
       「这不是最早是 concept A 提出的吗？我不是早就允许了吗？？你怎么又提出来？？？」】。
       他说的"早就允许了"指哪一句，他没有说。concept B2 的读法：指他 2026-12-03 02:34:37 UTC 批的第三个条件"里面出现结构"
       （上面"包不另存结论是关系的定理"末条）用在副本上；这是读法，不是他的原话。
       例：带参数的实例 `mn n`（`carrier = {0..n}`）上，副本 `concept (mn ?n) ⟹ P {0..?n} ≡ True` 不声明成 simp 规则：
       它的左边 `P {0..?n}` 里看不出 `mn`，`simp` 会在每个 `P {0..k}` 上试它，每试一次要证一次 `concept (mn k)`。
       "左边看不出是哪个实例"的精确判据是 concept B2 照终稿的强的写法定的，不是他的原话：
       带前提的副本，前提里的每个 schematic 变量，项的与类型的，都得出现在左边一个类型属于某个 concept 的子项里，才声明；
       不带前提的副本总是声明。它只管包加的规则；写 concept 的人自己写的 `[simp]` 照导入自己的判据（归 concept E）。
       这条判据的一处边界【concept A1 2026-12-06 提，它的代码评审的裁判判过；concept B2 同意，告诉了作者】：前提里一个 schematic 变量都没有的副本照它是声明的。
       例：不带参数、带 `if` 条件的实例 `p` 上的 `concept p ⟹ finite {0..5} ≡ True`。前提自己写明了是哪个实例，`simp` 不用去找结构项，
       只在 `finite {0..5}` 出现的地方证一次 `concept p`；写 concept 的人自己在同一条假设上写 `[simp]` 得到的也是这条规则。
       所以 header 行要带一个标记，随视图的导入传给由它做出的行；判据里的那个判断由包给（concept A1，放在 `about_structure` 旁边）。
       规则的形式不变，仍是作者定的 `C ?S ⟹ 假设 ≡ True`，副本是 `[前提 ⟹] 假设在那里的写法 ≡ True`：它只证这条假设，不拿它改写。
     - 后来的 `rewrites` 等式之后，已经做出的副本不重做：这是 E 区的事，不归本计划。
       作者已定【2026-12-02 02:26:42 UTC，在 concept E 的会话里：「支持不重判」】；见 E 区计划"保持最新"。
       设计小组读 E 区计划时查出的一处已交给 concept E，由它在自己的计划里改：
       它那句"同一个 family 里后声明的成员带来的等式不会丢"有一种情形不成立（例子在终稿 A9 与 concept E 的阅读第四条）。
     - 字段的值 simp 还会接着改写时副本对不上（`carrier = "set [0, 1, 2]"`，目标被 simp 化成 `{0, 1, 2}`）：导入抄的每个副本都这样，
       不是这条规则特有的。这是 E 区的事，不归本计划【concept B2 2026-12-03 交给 concept E，它接了】。
       定了：作者 2026-12-05 05:25:57 UTC 在会话 concept E 里批了 `[concept_import_simp]`（E 区计划"做副本时多用的化简规则"），导入做的每个副本都经它。
   - concept E 对着它的计划读过终稿【2026-12-03，全文在同一目录的 `reading_by_concept_E.md`，不提交】：合得上导入的设计，没有破绽；
     header 规则是一行普通的 simp 行，抄副本的函数不用新情形，它只在自己的 concept 声明时进表。它提的几点（头两点随作者定的"禁止"有了答案，见上；E 区自己的几点归 concept E）：
     - 第三个测试若只管"header 行的副本"，这个标记得随视图的导入传给由它做出的行（`ring` 的 `add` 视图把 `monoid` 的 header 行变成 `ring` 的一行），终稿没有写。
     - 弱的那种写法不是 header 行独有的：前提里有左边没有的 schematic 变量的 simp 副本，不管原来是谁写的都当不了改写规则。
       concept E 打算把它放进导入对每条 simp、iff 行的判据；那样取弱的写法时 E 区不要标记、不要特例。
       强的写法它不会用在写 concept 的人自己写的行上；所以选强的就是给"不是写 concept 的人写的规则"另立一条规矩，E 区要多一个传下去的标记与从判据里调包的一个判断。
     - 终稿的 `fu` 一例是 E 区自己的规矩的口子（只带 `if` 的实例算不带参数、自动导入；多态的那种得到对得上每个类型的副本，写 concept 的人自己标的 `[simp]` 也一样）。
       concept E 打算在"哪些实例自动导入"那里堵上：结构项带 schematic 类型变量的带条件实例算带参数的，要与 concept C 商定。
       那样在每个自动导入的地方强弱两种写法结果相同，作者要选的只关系到用户自己打开的地方。
     - "已做的副本不重做"丢的比 E 区计划里那一句说的宽，这一点对；但他 2026-12-02 定「支持不重判」之前，计划里写着 family 的那种情形，
       他面前也有"漏 0、过时 0 到 4"的测量。终稿建议的那一遍只补一半：它重做存着的副本，找不到"原来没有副本、等式之后才需要"的行；
       要补全得把受影响的地方的各行重新实例化，合并 theory 时也要跑。concept E 自己的建议是保持"不重做"，照他批过的补救（先声明带等式的成员）。
     - 字段的值 simp 还会改写时副本对不上：对，导入抄的每个副本都这样；后来由 `[concept_import_simp]` 补上（上面）。
     - 关掉一条 header 规则：在 concept 的上下文里写 `declare (in C) a [simp del]`（或在块里），它去掉包加的那一条与各处的副本；
       在 theory 层写 `declare C.a [simp del]` 只去掉一般的那条、够不着副本，与 concept 的每条规则一样（E 区计划 5.3"保持最新"）。
       条件是 `Simplifier.mksimps` 从这条假设做出的正是 `A ≡ True`：`¬ P` 做出 `P ≡ False`，合取每个合取项一条，这样的假设 `simp del` 关不掉包加的规则。
       **不另加机制**【作者 2026-12-07 07:48:22 UTC「可以」，答的是"不另加机制，可以吗？"】：这是 Isabelle 里 `simp del` 本来的意思；包加的规则只把假设本身证成 `True`。
       【concept E 2026-12-07 测的，`tests/Import/Import_Test.thy`：`7328b05` 里删除只去掉一般的那条、副本都留着（副本挂在带 `≡ True` 的命题下）；
       `c20e5db` 在 `noted` 里补了 `header_deletions`，删除照 simplifier 的样子够到副本】。
     - 导入的状态：已提交（`contrib/concept` `7328b05`，删除够到副本是 `c20e5db`），缺口合上了（本项开头）。
       作者 2026-12-03 06:07:35 UTC：「等导入。马上就会做的！」。
       它要先有提交了的新类型层、包的钩子与块里的 note、`add_system_entries`、`concept_instance` 的第 7 步。
   - 只有跑了才定的（终稿 D 节五项）：端到端已由 concept E 的四条测试跑过（本项开头）；带前提的副本在不相干的目标上的开销、条件会不会嵌回同一个目标，没有跑。
   - 不取的，各有定它的例子：
     - 此前的候选（声明实例时在 `add_instance_entries` 里把规则在实例上再加一次；concept B1、concept C、concept A1 商定的）：视图上什么都给不了；
       它是 E 区之外的第二个抄副本的地方，要自己的筛、自己的"已有"测试、给 2.5 的登记。它多得的只是带参数的实例上自动有副本。
     - 为原子的 header 假设在激活列表里加一条：激活只写 intro table，关系哪里都不留；每次激活都要付。
     - 查找表【concept A1 2026-12-03 读代码】：只有证明里的那一部分（`Lookup` 是 `Proof_Data`）；加 theory 部分的话每次最外层的搜索都要加它的全部规则。
     - 在 header 假设的头常量上挂一个 simproc、化过之后问 `concept_fact`：`good {0..5} 0` 里没有结构可问。
     - 头一个目标来时才做：simproc 只能给手上那一项一条等式，证明写不进 theory。
6. （`del`：已定，见上面"`[concept_extraction]` 的 `del`"。）
7. （定了：concept B2 在作者的委托下，3.3 第 5 项。）结论自己的 `∀` 绑定的变量当结构的规则：
   只隔着 `∀` 的（`sg ?J ?G ⟹ ∀K. group K`）在"两个模式下都报错"的那一种里【concept B2 定，照他的原则；concept B1 跑过这一例：声明不报什么，没有条目】；
   隔着 `⟶` 或 `∀x∈A` 的（`grs ?S ⟹ ∀K∈?S. group K`）不在，那一遍接受它（上面"证明得了"一段）。
   文案在"文案草稿"里，他 2026-12-03 05:00:48 UTC 批了（问他时写明了这种引理两个模式下都报错）；
   被绑定的变量在 β-η 范式里没有名字（`∀K. group K` 就是 `All group`），所以不印名字。
8. "包不另存结论是关系的定理"丢掉的那一种功能（前提里有结论没有的变量的关系引理，上面那一段末条）：**由替代 fact 规则的做法补上了。**
   "包不另存"这条决定本身作者 2026-12-03 06:58:25 UTC 同意了（上面那一段）。这种引理的条件怎样证掉，随"替代 fact 规则的做法"定了
   （条件计划 4.2；作者 2026-12-03 08:46:21 UTC：「好，按你建议来」）：用户把引理标 `[simp]`，它的条件由 HOL 自己的 solver 拿手上的 fact 合一去证，
   结论里没有的变量由合一得到值。量到的【concept A1 2026-12-03】：`img` 的两种写法（两条 fact 只在手上；又是起作用的前提）都消掉。
   下面数出的 185 条没有逐条跑。
   - 数过了【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/count/`（`count.out`、`count_list.out`），Isabelle2026 的 HOL-Algebra，不提交】：
     7667 条定理里，结论是关系（HOL-Algebra 的常量作用在两个以上参数上、类型是 `bool`）而且有前提的 1089 条；其中前提里有结论没有的变量的 185 条。
     这 185 条里有 interpretation 重复出来的，不同名的 125 条。没有跑过证明，所以不知道用户的目标碰到其中多少。
   - 185 条按名字与形状粗分【concept B2 读了全部 185 条，分法是近似的】：
     - 约 106 条是链式的：传递、congruence、单调，前提里有一个中间项（`iso_incl_trans: ?A ≲ ?B ⟹ ?B ≲ ?C ⟹ ?A ≲ ?C`、`divides_trans`、`le_cong_l`）。
       它们不适合自动用：倒着用时中间项没有界，标 `[simp]` 时证条件会再套自己。Isabelle 里本来就按名字用（`trans`、`also`、`OF`）。
     - 约 29 条只有一个前提，结论说的全是前提里的东西（`group_disjoint_sum ?G ?A ?B ⟹ subgroup ?A ?G`、各 locale 的 `axioms`）。
       它们向前用，检查接受；写成 concept 的话是 header 假设。没有丢东西。
     - 约 25 条沿同态或从外面的结构搬过来（`subgroup_img_is_subgroup: group_hom ?G ?H ?h ⟹ subgroup ?I ?G ⟹ subgroup (?h ` ?I) ?H`，缺的是 `?G`）。
     - 约 20 条是"存在一个……"的引入规则（`dividesI: ?c ∈ carrier ?G ⟹ ?b = ?a ⊗ ?c ⟹ ?a divides ?b`、`is_isoI`、`finite_dimensionI`）。
     - 5 条别的。
   - 后两种（约 45 条，不同名的 37 条）是这个决定真正碰到的。这是这种形状的引理的条数，不是 concept 规则的条件用得到它们的次数；后者没有量。
     这些引理自己里面没有 concept fact，不归 `concept_fact` 的搜索管；它们与包的接点只有一处：搜索用到一条带关系条件的规则
     （如 `subgroup ?S ?H ⟹ group ?H ⟹ group (subgrp ?H ?S)`）时，那个条件交给 simplifier 证，simplifier 可能要用到它们。
     它们标 `[simp]` 时缺的只有一样：前提里那个多出来的变量的值。
     那条给出值的 fact 是 simp 假设下来的前提时，solver 拿它定出值，规则用得上；它只在查找表里时用不上，因为查找表里的 fact 在 solver 那里只是
     改写规则 `F ≡ True`，改写只做匹配，定不了变量。不做的那一块是在 fact 交过来时就把存着的定理代进去，所以它用得上。
   - 所以缺口在 condition solver，与条件计划第 8 节第 7 项的第二问是同一个：手上的 fact 能不能作为假设下来的前提交给 solver。
     根源是手上的 fact 在消条件时只是改写规则 `F ≡ True`。作者 2026-12-03 05:53:15 UTC 给的方向是去掉这种规则、改用 solver（条件计划第 8 节第 7 项）：
     solver 靠合一，`group_hom ?G H h` 这样的条件从手上的 fact 得到 `?G` 的值，这两种引理标 `[simp]` 就该够用【论证的】。
     concept A1 的对比运行里有这一例（`img` 的两条 fact 只在手上）。它合上了，这一项就没有了；没有合上，再回头比别的做法
     （当初不做的那一块：fact 交过来时把存着的定理代进去；什么都不加、fact 没有递进来时按名字用）。
     验收的例子：`subgroup_img_is_subgroup` 标 `[simp]`，`group_hom G H h` 与 `subgroup I G` 只在手上、不是目标的前提，条件 `subgroup (h ` I) H` 要消得掉。
     今天的代码上跑过了【concept B1 2026-12-03，`ai-artifacts/concept_B_prototype/port/img/`，一次运行，不提交】：两条 fact 交给了包而不是目标的前提时，
     `concept_fact` 把这个条件留下，`simp` 与 `auto` 不动；两条 fact 用 `using` 递进来时 `simp` 与 `auto` 证出。缺口就在这里。
     【2026-12-05 考古核出（`verdict.md` 第 24 条）：本项讲的"只是改写规则 `F ≡ True`"是 2026-12-03 的代码；作者同日 08:46:21 UTC 批了替代的做法，
     见条件计划 4.2，以那里为准。】

---

## 4. simp 的本地假设

处理器与 mask 的来历在 `CONCEPT_B_FACT_PLAN.md` 7.1"simp 的本地假设"。本节是现行的设计，已提交（`8086e4c`）；消条件里的做法除外（见"处理器在三种地方的做法"与第 5 节）。

### 4.1 要解决的毛病

- "拆过了"的记录不分前提，表里同一条命题只留一条条目。两条前提说同一条 concept fact 时，第二条被跳过；
  只有第二条前提能用的那一刻，由这条 fact 再推一步才有的东西（祖先、`concept K`、激活的结果）查不到。
  例：`⟦grp K ∧ P (mult K (one K) x); grp K ∧ y ∈ B⟧ ⟹ C` 用 simp，化简第一条前提时要 `mon K`。
- 一条前提后面的部分用不上它自己前面的部分。
  例：`grp G ∧ cgrp (subg G (core G))`，第二部分里的 `core G` 要靠第一部分的 `grp G` 才化得开。

### 4.2 做法

【concept B 定；作者 2026-11-27 01:49 UTC：「这是实现上的事情，你自己决定吧，最好跑 Opus agent team」】
没有采用的："每条含 concept fact 的前提一小份表"【作者同一条：「我觉得太笨。你搞这么多表出来，最后查表的时候要怎么搞？…」】。
依据的报告：`ai-artifacts/concept_simp_premises_one_table_discussion_2026-11-27.md`。

- intro table 的上下文部分仍只有一张。不给每条前提另开一套记录，也没有第二张表。
- 一条命题的条目里放的是下面两种之一，不会两种并存：
  - 一条不带 mask 的定理：来自 theory、证明上下文自己的 fact、证明里的登记；
  - 每条给出这条命题的前提各一条定理，照前提给出的先后排，各带那条前提的 mask。mask 就是作者定的那个闭包，原样不动。
- 条目只有一个安全标记：各次放进来的里最强的。
- 条目此刻可不可用，是各条 mask 的"或"；交出去的是此刻在场的那条前提的定理。
  每个析取支各带一条定理，因为假设着第一条前提的定理不能在只有第二条前提在场的地方交出去。
- "拆过了"的记录照同样的形状：一条到处能用的，或每条前提各一条。
- 处理器拆一条前提的各部分时，这条前提自己算在场。这样一条前提后面的部分用得上它前面的部分。
- 一条定理或一条记录，只在"表里已有的没有一条在这次调用里用得上"时才加。
  所以同一条前提收两次什么都不多；两条前提说同一条 fact 时，第二条不跳过，照常拆，定理并进同一条条目。mask 之间从不比较。
- 一次遍历只有一个 mask，它写的东西都带这个 mask。
- 同一次 simp 里，被上限拦下的工作，后一条前提碰到时不接着做【concept B 定；作者 2026-11-27 04:06 UTC：「交给你自决了。准许写入计划」】。
  带 mask 的调用开始时没有被拦下的工作，结束后把上下文里原有的原样放回。
  它改掉 defining-context 计划 4A.5 里"这次调用的后一条前提碰到它时，接着做前一条前提记在它名下的工作"对 simp 的那一半。
- 带前提的本地假设，处理器也拆，与证明里的 fact 同样对待（3.1）
  【作者 2026-11-27 05:05 UTC，对"simp 的本地假设带前提时，处理器拆不拆"：「赞同你的建议」；建议是改成拆。它改掉他 2026-11-18 定的"不拆"】。

处理器在三种地方的做法：
- 用户的 `simp`（与 `auto`、`clarsimp`）里：前提里有活的部分带着这条前提的 mask 拆；不带假设的定理放过；默认规则照留。
- 一次消条件里：solver 假设下来的前提同样固定进上下文并拆开（条件计划第 2 节；作者 2026-11-29 11:34:23 UTC）。
- 本包自己算 selector-normalized form 或样子的地方（selector Simpset 算一个 form；钩子算一条 fact 在查找表里化简后的样子）：只把前提告诉搜索，不拆
  （条件计划第 2 节；concept B1 定；作者 2026-12-03 06:54:36 UTC 接受了，条件计划第 8 节"作者接受了的"）。

查表时交出哪一条：
1. 只有此刻能用的定理参加：theory 的、证明上下文自己的，以及前提在场的那些。
2. 不带 mask 的先于带 mask 的；theory 的与证明上下文自己的之间照现在的次序。
3. 只有前提的定理能用时，取前提给出的先后里的第一条。
4. 安全标记取 theory 条目与上下文条目里较强的；上下文条目的标记只在它有能用的定理时算数。

例：`⟦grp K ∧ x ∈ A; grp K ∧ y ∈ B⟧ ⟹ C` 用 simp。
化简第一条前提时交出第二条的定理；化简第二条时交出第一条的；到结论处两条都在场，交第一条的。

已知的：
- 两条前提说同一条 fact 时，它被拆两次。合成一次是以后量过再说的优化。
- 仍然漏的一种：一条前提的结构项要靠另一条前提才化得开时，它的条目停在收进来那一刻的写法上。
  例：`⟦grp G; cgrp (subg G (core G)) ∧ x ∈ A⟧`，第二条前提的条目里留着 `core G`。
- 要照着做的 simplifier 的行为（读过 `raw_simplifier.ML` 的 `mut_impc0`、`mut_impc`）：
  `simp`、`auto`、`clarsimp` 用的 mutual 方式下，这一层的前提先按原样全收进来，每收一条调一次处理器，然后才逐条化简；
  某条被改写了，改写后的形式再收一次。

---

## 5. 代码的状态（2026-12-05 10:24 UTC；只说 concept B1 管的代码，搜索一侧见条件计划第 9 节）

**2026-12-02 时提交了的**（`contrib/concept`，当时 HEAD `834a9db`，此后的提交见本节下面两块；`05cb50c` 是 concept C 的 `concept_instance` 命令，
`e9f068f` 是 concept A1 对条件的 solver 的六处改动，见条件计划第 9 节）：
- Pure 的钩子与那一行：concept 的私有树 `66b51ce`。`C_axiom` 的加法：`a4a860d`。
- `8086e4c`：挂在钩子上的函数；带前提的 fact 往下拆、激活，各处不筛；
  extraction rule 的新形状与 `bspec`、`mp`；theory 层只经一个函数写（`register_theory`、`fact_context`、`add_instance_entries`、`add_system_entries`）；
  simp 的处理器与 4.2 的条目；`take_in`。
- `b588dfe`：3.4 的拒绝文案；extraction rule 的每个产物都留着；便宜判断按 β-η 范式读。
- `f08eeb9`：查找表（条件计划 4.3）。
- `c82988f`（2026-11-30，concept A1 搜索一侧的那一批，经 concept B1 同意改了它的两个文件）【它的提交说明；后三样 2026-11-30 校对时读提交了的代码核过，没有跑】：
  目标数的两个上限、删掉 `concept_fact_user_limit`（3.2）；消条件用的 simpset 不再删本包的 simproc 与处理器；标记 `making_form`，算 selector-normalized form 或样子时处理器只告诉、不拆；
  一次消条件里 solver 假设下来的前提被拆开（4.2）；`concept_condition` 明写它的 `closing`。`7230937` 只改 `concept_search.ML`。
- `40f3dd0`（2026-12-01，concept B1 的那一批）【各条是它 08:33 UTC 报的；本会话只核了这个提交在树里、文件已改名，没有读它的代码】：
  - 结构改名 `Concept_Reasoner`，文件 `concept_reasoner.ML`。
  - 1.3 的各条：选项 `auto_concept_extraction` 默认关（`Concept_Package.auto_extraction`）；函数与 attribute `extract_concepts`，theory 层的定理在内；
    concept 的块总是拆自己的那条假设。
  - 登记这条路带着前提走；激活列表照 `C S ⟹ …` 带着前提算（此前两份代码在 13 个 session、127 个 concept 声明、155 个条目上逐项比对，每一份列表都一样）。
  - "产物是自己的 concept 前提时什么都不产出"，按实际会放进表的东西比（2.2；`given_by_premise`）。
  - 视图的规则在声明 concept 时登记（它实测：有 fact `kv2 svv` 时证得出 `kc (kv2.vw svv)`）。
  - 条目在自己的前提之下化成 form（`hold_premises`，做的先后由测试钉住）。
  - assumption destruction 拆出来的结果进查找表、concept fact 不进；查找表做样子时与搜索取 simpset 时都调 `Concept_Type.contextual_simpset`
    （上下文的 simpset；在 selector Simpset 的一次运行里面，是最外层那次运行换掉的那一个），所以两处用的是同一个 simpset（条件计划 4.3）。
  - concept_fact 的 simproc：一个有自己名字的 simproc，不设自己的 simplifier 步数上限，步数记在它所在的那次化简上（条件计划 4.5 末、4.6）。
  - 测试九套；21 处故意改错里 20 处被具名的检查抓到；测试照例不提交。代码评审与复评在 `ai-artifacts/concept_B_batch_review_2026-11-30/`；
    评审之后它自己定的、不需要跟作者讨论的改法，他交给了它【2026-11-30 15:54:48 UTC 直接对 concept B1：「> 代码评审后我自己定的那几处改法／不需要跟我讨论的我就交给你了」】。
- `68505d2`（2026-12-02，concept A1 搜索一侧的那一批：实例化规则留下的变量、条件的 solver 的加强；条件计划第 9 节）【它的提交说明；本会话没有读它的代码】：
  经 concept B1 同意，`Concept_Reasoner` 多出 `lookup_candidates`、`fact_parts`、`instantiate_matched`；查找表存的东西没有变。
- `96e1a22`（2026-12-02，concept B1：assumption destruction 怎样结束）【它的提交说明与报告；本会话只核了提交在 origin 上、动的是哪三个文件、各处的上限在代码里】：
  对一串步子的检查（`Concept_Check`）、它的第二遍与放到一边的 fact 去掉，每条 extraction rule 在对得上的地方都用；
  每一处都有上限，theory 层在内；内部调用读新选项 `concept_extraction_limit_in_nested`；
  循环探测在新文件 `forward_loop_detection.ML`（结构 `Forward_Loop_Detection`）。设计与状态在 `CONCEPT_DESTRUCTION_ENDING_PLAN.md`（第 11 节）。
- `834a9db`（2026-12-02，concept B1）：被拦下的工作把比较用的键存在记录里，遍历收尾不再重算；只动 `concept_reasoner.ML`，结果不变
  【它的报告；本会话只核了提交在 origin 上、动的是哪个文件】。

**提交了的代码与现行设计的差别**：
- `concept_condition` 只在搜索不留条件时交回。这不再是代码与设计的差别：作者 2026-12-03 04:44:35 UTC 定了它不做带条件的改写（3.2），
  他 2026-11-27 03:20 UTC 定的带条件的改写从来没有做。
- 3.2 定了、提交了的代码里没有的【2026-11-30 校对读 `c82988f` 的 `concept_search.ML`】："每个目标都记打平的解法"（代码只在距离大于 0 时记）与距离 0 上收集并列的解法
  （代码在第一个距离 0 的解法处停下）。
- 头是 schematic 变量的 concept fact：代码里哪里都不放（遍历把它当作什么都没有，登记时不导出，`[concept_intro]` 拒绝），而搜索仍为每个目标取那个"每个目标都取"的键；
  `CONCEPT_B_FACT_PLAN.md` 与搜索计划里说这样的 fact 放在那个键下。哪一边过时，concept B1 与 concept A1 做取消 record extension 的设计时定【concept B1 2026-12-01】。

**2026-12-04 的落地**（`contrib/concept` `c4596d2`，concept B1 提交并推送；作者同日 14:28:48 UTC 对落地的申请：「批准你自决在合适的实际提交并推送一次」，
"实际"当是"时机"，时机交给了 concept B2，它定当时就做）：
- 取消 record extension 之后的 reasoner 与 fact 文件，连同 2026-12-03 做的各块：simp 的前提的缓存、两处 solver、规则的键、locale 里的 warning、
  两个上限选项的说明作 ML 注释、声明时补全（2.5）、实例化目标的 schematic variables、两个 `del` 形式（3.6）、证明里 `interpret` 被误报错的修复。
  concept A1 的类型层、包、搜索与 concept C 的实例命令在同一个提交里。
- 四次代码评审的裁决在 `ai-artifacts/concept_B_code_review_2026-12-03b/`、`concept_B_code_review_2026-12-03c/`、`concept_B_code_review_2026-12-03d/`（不提交）。
- 落地里没有的：向前用规则（3.5，只有测量用的拷贝）；闸的修法（reasoner 计划第 7 节，后来提交了，下面）；theory 层被拦下的工作接着做（3.3 第 4 项；第一阶段后来提交了，`9ca7614`）；
  `del` 删得精确（3.6）与 λ 之下的补全（2.5），这两样后来提交了（下面）。

**2026-12-05 的提交**（`contrib/concept`；HEAD `fdc864b`）：
- concept B1 提交并推送的前三个，作者当天 01:36:25 UTC 批准前两个，01:44:23 UTC 批准第三个：
  - `6d3c248`：修落地里的一处退步，simp 从带量词的前提证不出 concept fact（条件计划第 8 节第 6 项）。
  - `a7ed22a`：等式的左边出现在 λ 之下时的补全（2.5）。
  - `6c5cbbe`：`[concept_intro del]` 删得精确（3.6）。评审的裁决在 `ai-artifacts/concept_B_code_review_2026-12-04e/`、`…2026-12-04f/`、`…2026-12-05g/`（不提交）。
- `6da5d8d`（concept B1；作者 06:53:02 UTC 在它的会话里批准）：系统做出的条目带位置（2.2 的两个签名），四句文案以 "Please" 开头（3.4 等处）。
- `cc6eb7e`（concept A1，搜索一侧）：距离 0 上并列的解法也收集，有界；目标数的上限拦下搜索时报出可能循环的规则
  【它的提交说明；本会话没有读它的代码。下面"差别"里"距离 0 上收集并列的解法"一条由它做了】。
- `c45fdec`（concept B1；作者 10:14:50 UTC 在它的会话里批准）：包化成 form 时，不安全的 solver 不收结论里有 schematic 变量的子目标（条件计划）。
- `7111672`（concept A1，搜索一侧；本会话只读了提交说明）：包在外面的条件，不管前提用哪种写法都闭合。
- `9a279bc`（concept B1；作者 12:18:06 UTC 在它的会话里「批准提交与推送」）：闸的修法（预测、第一条条件照留、前面加快的那一步；reasoner 计划第 7 节）
  与新数法连同第二个计数器（结束计划第 2 节）；concept A1 的类型层 `concept_type.ML` 在同一个提交里。看过：`concept_B_code_review_2026-12-05l/`。
- `43ea2bf`（concept B1；作者 16:18:51 UTC 在它的会话里「批准 "尽量不提前停 + 默认值 100/50"的提交与推送」）：两个上限的默认值 100 与 50（结束计划第 4 节），
  一步开始前看的估计数更贴近真正要化成 form 的条数（结束计划第 2 节）；只动 `concept_reasoner.ML`。看过：`concept_B_code_review_2026-12-05m/`、`…2026-12-05n/`。
- `fdc864b`（concept A1 与 concept B1 合在一起；作者 16:28:36 UTC 在会话 concept A1 里「批准两次提交」）：item rule 计划第 13 节的第 1、第 2 步。
  搜索一侧，规则的 concept 前提由手上的 fact 给出时在匹配处闭合（discharge at the match）、当场关上目标的步排在前面；
  本区的 `concept_reasoner.ML` 里是读"一个键上不带前提的条目"的 `entries_without_premises`（经 `entries_at`，不排序）与导出的 `discharge_prems`。
  看过：`concept_discharge_code_review_2026-12-05/`（搜索一侧）、`concept_B_code_review_2026-12-05o/ruling_B_step1.md`（本区的四处）。

**2026-12-06 的提交**（`contrib/concept`；HEAD `b4373ba`）：
- `b4373ba`（concept B1；作者 07:57:26 UTC 在它的会话里「1. 批准提交」，08:24:07 UTC「可以推送到 origin」）：快的那一步不跳过的带标记的条都由闸的预测判；
  已批的第一条条件只剩快的那一步里"写着实例常量的条不跳过"（reasoner 计划第 7 节第 6 项）；只动 `concept_reasoner.ML`。
  看过：`concept_B_code_review_2026-12-05o/ruling_A_gate_inst.md`、`concept_B_code_review_2026-12-06p/`。

**还没有做的**：
- Minilang 一侧（经自己的钩子调 `extract_concepts`，1.3）：由 concept B1 的一个 fork 做，还没有做。
  TAT 现在在 Isabelle2025-2 上，concept 只在 2026 的私有树上能跑，TAT 那一侧随它移植到 2026 做。
- 向前用规则（3.5）；Sledgehammer trigger 的登记。
- 测试：`concept_premised_destruction_discussion_2026-11-26.md` 7.3 的第 5、8、9 项（上限与复用；"拆过的命题"那张表的键与共用的计数；带前提的实例条件）
  与 7.4 的随机测试。这是 2026-11-27 07:12 UTC 的状态，之后补了哪些以 concept B1 的为准。
  另缺一个测试：2.2 第一处收窄里"节点的头是规则自己的变量"这个判断起决定作用的例子（方案评审 2026-11-29 要的）。
- 一处没有人查过的：extraction rule 的每个产物都留着之后，在刻意造的规则集里会不会丢掉此前做得出的一条推导（完备性的事，不是停机的事）。

探针与报告（都不提交）：
- 探针 `ai-artifacts/concept_unary_B_probes/entry_hook/`：哪些 fact 建索引（`index_probe.out`）；哪些到钩子（`domain_probe.out`）；
  到钩子时 `inner_body` 与 `inner_stmt` 的值（`body_probe.out`）；加了 Pure 那一行之后 `interpretation` 不再误报（`leak_probe_after_pure_patch_2026-11-27.log`）。
  2026-11-24 用 attribute 量两个配置项的那一次：`ai-artifacts/concept_unary_B_probes/attr_levels/RESULT.md`。
- concept B1 的测试（照例不提交）：`ai-artifacts/concept_B_prototype/hook/` 下的 `Hook_Test`、`Intro_Table_Test`、`Fact_Test`、`Lookup_Test`。
- 讨论报告，都在 `ai-artifacts/`：`concept_fact_entry_hook_discussion_2026-11-26.md`、`concept_registration_and_activation_order_discussion_2026-11-26.md`、
  `concept_premised_destruction_discussion_2026-11-26.md`、`concept_simp_premises_discussion_2026-11-26.md`、
  `concept_identical_premised_entry_discussion_2026-11-27.md`、`concept_simp_premises_one_table_discussion_2026-11-27.md`、
  `concept_concept_premise_activation_discussion_2026-11-27.md`、`concept_forward_rule_activation_discussion_2026-11-28.md`、
  `concept_forward_rule_composition_design_2026-11-28.md`、`concept_stored_twice_question_2026-11-28/`。
