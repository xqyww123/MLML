# concept 设计计划，A 区：concept 的声明【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_A_DECLARATION.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

本文件由冻结的主计划 `CONCEPT_UNARY_PLAN.md` 拆出（2026-11-19，作者下令拆分），只记 A 区的设计：第 2 节、3.1 至 3.5、3.7、4.1、4.2、第 8 节，以及第 10、11 节里属于 A 区的条目。

- **节号沿用主计划的**，所以在一个文件里不连续。各处写的"见 5.3""7.1"指的仍是同一个节号；它现在在哪个文件，查 `CONCEPT_PLAN_INDEX.md` 开头的表。
- 每条标 **【已定】**（作者已批）或 **【提案】**（写这一条的会话提出、作者尚未表态）。"作者"指项目所有者。词义以 `CONCEPT_PLAN_INDEX.md` 第 0 节的术语表为准。
- 形如 `<!-- 冻结主计划 … 第 N–M 行 -->` 的注释标明它后面那一段来自冻结主计划的哪几行。对照工具 `concept_plan_split/audit.py` 靠它定位，不要删。
- 拆分时只删去了历史记录（某一条以前怎么写、哪天改过、评审与校对的经过、划掉的文字）和已作废的设计。留下来的句子除少数几处外没有改写；改过的（删掉划掉的部分后重新接上的句子、补的项目符号与句末标点、改短的标注）和手写加进去的指路行，都逐条列在对照工具的输出里。删掉的内容都还在冻结的主计划里。
- 2026-12-09 照 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 8 节改了本文件（2.1 的 `(no_type_reuse)`、2.2、2.4、2.5、2.6 的 R1 至 R5、3.2、3.4、3.5 改写、3.7 第 1 条、10.1 的文案与 10.2）；代码还没有照它改，作者还没有下令实现。
- A 区另有一份专题文件，本文件不重复它的内容：
  - `CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md`：类型那一层（concept 的类型用 typedef 自己实现），照不带 record extension 的设计。文中说的"类型层计划"指它；"类型那一层"指它所描述的那一层实现。
    它接替 `CONCEPT_OWN_TYPE_PLAN.md`（冻结，下面叫"旧类型层计划"）。文中写成"类型层计划 0.1 第 N 项""类型层计划 3.1"到"3.15"的引用都是旧类型层计划的节号（新文件没有这些节号）；它们现在算不算数，查新文件第 12 节。
  - `CONCEPT_TRUNCATE_CONG_PLAN.md`（truncate congruence rule）随设计整份作废。
- A 区的评审记录（不提交）：第一轮报告 `concept_unary_partition_A_review_2026-11-16.md`，裁定时的对话 `concept_unary_partition_A_review_dialogue_2026-11-17.md`；复审报告 `concept_unary_partition_A_rereview_2026-11-17.md`，复审之后的对话 `concept_unary_partition_A_rereview_dialogue_2026-11-17.md`（复审之前那段对话在 `concept_unary_partition_A_followup_dialogue_2026-11-17.md`）。文中的"A 区评审 A⟨n⟩""复审 R⟨n⟩"指这两轮评审的意见编号。

---

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 121–250 行 -->
## 2. concept 的定义

### 2.1 header 语法 【已定】

本节照不带 record extension 的设计（`CONCEPT_NO_EXTENSION_PLAN.md`，下面叫"设计"）：每个拥有类型的 concept 有自己的类型（3.7 第 1 条），没有 `_scheme`，没有 more 槽；major parent 经它的视图到达。类型怎样写在 3.7，类型那一层在 `CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md`（下面叫"类型层计划"）。

```
concept ('a, 'b) C = "'a Base"
  + c1: "'b Parent1" where p = t  q = u
  + c2: "'a Parent2"
  + x :: T + y :: U (infixl "⊕" 65)
  + assumes ax [simp]: "…" and bx: "…" and cm: "comm_monoid \<S>"
```

- 【已定，作者 2026-11-12；2026-11-16 改】`+` 后面每一项是 `name (":" | "::") Type [mixfix]`，只有第一项可以是裸 `Type`（major parent）；`:` 与 `::` 同义；冒号右边一律按**类型**读：类型构造子是某个 concept 的（`'a group`、`nat monoid`）就是带 qualifier 的 parent，后面可跟 `where`；不是（`'a set`、`'a ⇒ 'a`、`'a group list`）就是一个字段（叶子），可跟 mixfix。`fixes` 关键字去掉。一个字段想装一个群（`K :: "'a group"`）在这个规则下一定成为 parent。一项是不是 parent 按用户写的类型名认（3.7 第 3 条）：经用户自己的 `type_synonym` 写出来的不算，那是一个普通字段。
  读 header 的顺序【已定，作者 2026-11-12 提出、确认】：先把 `+` 项里的字段和 qualifier fix 成变量来解析 `assumes`，header 处理结束时导出成 `\<S>` 的成分，体内是名字类 key（2.2）；
  继承来的字段导出成经 major 链的视图读出来的项，群的 `carrier` 是 `monoid.carrier (group.monoid \<S>)`（设计 2.2）。
  `assumes` 与 `where` 右边还要能写 `\<S>` 本身（`comm_monoid \<S>`、`monoid = \<S>`），所以类型那一层先按 `+` 项造出类型、再 fix `\<S>` 来读它们；类型只依赖 `+` 项，不依赖 `assumes`，这个先后没有循环（实现细节，我自决）。
  类型的拥有者与 major parent 的视图也在造类型的这一步登记好：读 header 假设时 D 区的那一步要靠它们补上视图（设计 5.4；代码里就是先 `Concept_Type.declare`、再 `read_assumptions` 这个已有的次序）。
- parent 写**类型**，带类型参数；parent 的类型参数可以实例化（`"nat monoid"`、`"'a list monoid"`），sort 由类型那一层的声明入口检查（旧类型层计划 3.11 的 `Ill-sorted type …` 一句，照旧有效，类型层计划第 12 节）。
  类型里没有 `_scheme`，没有 more 槽（3.7 第 1 条）：`'a group` 是群自己的类型，写在哪里都是一个意思，lemma 语句里也一样。
- 第一项不带 qualifier 的是 major parent；第一项就带 qualifier 则这个 concept 没有 major parent（如 group_hom）：它的谓词以 `concept \<S>` 开头（2.2），它的类型是它自己的类型构造子
  【设计 5.1；作者 2026-11-30 02:22:37 UTC「赞同不留，class 叫 concept，谓词沿用 concept」。此前是"major parent 隐含为 base concept `concept`"（作者 2026-11-17），base 的类型不留之后不再这样说】。
- 带名字但类型不是 concept 的项（字段）后面跟 `where`、带 qualifier 的 parent 后面跟 mixfix，要读完类型才看得出，读完后报"Bad syntax"（10.1）；parent 不接受 mixfix，要符号就在体内用 `notation`（作者 2026-11-17「A9.1 赞同你的建议」）。
- 读 header 时固定成变量的，除了 `+` 项自己的字段和 qualifier，还包括 major chain 继承来的字段（2026-11-17 补，A 区评审 A5）。**继承来的字段包括 major chain 祖先的视图名**（如 `ordered_group` 的后代里写 `where le = ord.le`，`ord` 可用）【已定，作者 2026-11-18「同意」；原型实现时我按"对用户视图就是字段"这样读，报告后作者同意】。评审 A5 留下、归 D 区评审的一条【提案；我向作者说过要记这一条，内容没有讨论过】：读 header 里的项（`assumes`、`where` 右边）时，stage −200 的 notation check 看得到哪些 candidate，计划没有说，例如 monoid 的 `assoc` 里自己字段的 mixfix `*`、继承来的符号。裁判给的草案：读任何 header 项之前，命令先由 `+` 项建好 C 的 static notation table，`\<S>` 算作 C 的一个 `Context` 级、depth 0 的结构；`where` 右边在由命令的 context 派生的 context 里读，所以只有当时已有的条目适用。A 区的原型可以只用字段名和 selector 写，不被这一条挡住。
  【读 header 里的项时，不带下标的符号与名字怎样读，归 D 区；现在的设计在 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`：
  只由写出来的标记决定（第 1、4 节）；concept 的块自己的结构 `\<S>` 排在标记之后（4.1 第 5 项）；header 里哪些假设给 notation 见它的 4.6。
  上面草案里"`\<S>` 算作 C 的一个 `Context` 级、depth 0 的结构"（priority），与此后写过的 contextual notation table（由命名 target 在块打开时放一条来源），都已作废。】
- **header 里固定成变量的只是"在新 concept 的表里，这个名字指的正是它"的字段与视图**【已定，作者 2026-11-22 12:36 UTC「按你建议来」；它收窄上一条】。
  - 上一条说 major chain 继承来的每个字段、每个祖先的视图名在 header 里都固定成变量。作者 2026-11-22 定了常量覆盖必须被接受（后代可以用同一个名字盖住祖先的；2026-11-27 起只有拥有自己类型的后代可以，
    `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 6.1 末段，下例的 `ordered_group` 拥有类型），两者相抵：
    例：先有 `definition (in ordered_group) carrier`，再写 `concept 'a og2 = "'a ordered_group" + assumes a: "𝟭 ∈ carrier"`。
    照上一条，header 里的 `carrier` 是固定的字段，导出成 `monoid.carrier (group.monoid (ordered_group.group \<S>))`；在 og2 的块里，`carrier` 是 `ordered_group.carrier \<S>`。同一个名字在 header 里与块里指两样东西。
  - 这与作者 2026-11-22 08:41 UTC 对 concept D 定的那条相抵（「赞同 (a)」，(a) 是"读 header 用的表，就是这个 concept 定义完之后的表"；concept A1 在它的转录里核过）。
  - 改成：header 里只固定这样的字段与视图——在新 concept 的 static notation table 里，这个名字指的正是它；其余的不固定，经表读；被盖住的字段要用就写长名（如 `monoid.carrier \<S>`）。
    这是 concept D 2026-11-22 11:35 UTC 提的要求（D 区文件 6.10 的 (7)），concept A1 12:1x UTC 报给作者并建议同意。
  - 哪些名字"表里指的正是它"，由 D 区的建表函数给出（读 header 之前，用 major parent 与自己的字段、视图算的那张表）。
    代码还没有改：类型层的 `reading_context` 现在照上一条固定全部，等 D 区的函数做出来再接；没有名字被盖住时两种做法结果相同。
- **"本结构还满足另一个 concept"用 `assumes` 写**【已定，作者 2026-11-16「我建议把这种语法改为 `concept 'a cring = "'a ring" + assumes cm: "comm_monoid \<S>"`」】：`concept 'a cring = "'a ring" + assumes cm: "comm_monoid \<S>"` 只是一条假设，无常量、无新的视图、不导入。
  `\<S>` 是一个环，`comm_monoid` 说的是幺半群，所以它读进来是 `comm_monoid (ring.monoid \<S>)`（`ring.monoid` 是 major parent 的视图，由读取时的那一步补上，设计 5.4），
  生成 parent 规则 `cring.cm : cring ?S ⟹ comm_monoid (ring.monoid ?S)`（名字就是这条 `assumes` 的名字，2.2）。
  此前这里还写着"不往 static notation table 加条目"，2026-11-21 改：作者 2026-11-20 16:11 对 concept B 提出并表的顺序（那条消息以「你觉得如何？」结尾），concept B 报了读法后作者 16:24「确认」，直接说 `\<S>` 的假设的 concept 的表也并进来，排在视图之前
  （「最优先的是 the major parent 然后是 assumptions 中直接描述 \<S> 的，然后是视图，然后是其余的 assumptions」；全文与例子在 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 6.1）。
  并进来的方式随设计 2.10：major parent 的表与它的视图复合之后并进来（表里的 `e` 成为 `λ\<S>. e (C.P \<S>)`），连名字一起；parent 边的 concept 的表与它那串视图复合，同样连名字。归 D 区。
  先后与冲突现在照 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 4.6、6.3、6.5，不再是"先并的赢"：major parent 与说 `\<S>` 的假设之间不排先后；
  拥有自己类型的 concept 自己的声明按 key 顶替并进来的条目；说 `\<S>` 的两个来源带进同一个符号而意思不同时，声明处不拒绝，用到时报歧义。它们之后才是视图，再后是说别的结构的假设。
  **header 里的一条合取 `D u`，`D` 是 concept，`u` 是 `\<S>` 外面套着零个或多个 major 链的视图，是一条 parent 边**（设计第 0 节）：`concept_fact` 沿它推、查找链认它（它的 fact 在块里不预先放、不挂 `[intro!]`，2.3）；别的形状（`comm_monoid \<S> ∧ P`、`group (\<S>.sub H)`）是普通假设。
  `u` 就是 `\<S>` 时（`D` 与本 concept 同一个类型），它是 `concept_entailment` 里的一条 entailment。
  `u` 套着视图时（上面的 `cring.cm`），它的蕴含作为一条规则放进 intro table，记在视图常量名下，标记在声明时定【设计 2.3；作者 2026-11-30 09:11:56 UTC「确认第 3 点，赞同进表」】；登记归 B 区。
  写的 concept 不在 major 链上时由类型检查拦下：`order \<S>` 写在有序群之外的结构上类型就通不过，报 stock 的 "Type unification failed"（作者 2026-11-16「赞同直接用 Isabelle 的类型错误」；实测它会列出两个冲突的类型以及算子和操作数的类型，探针 `ai-artifacts/concept_unary_partition_A_probes/Type_Error_Probe.thy`）。于是**只有 major parent 不带名字**。对照：带 qualifier 的 `cm: "'a comm_monoid" where monoid = \<S>` 是一个普通视图，有常量 `cring.cm`、自动导入，不搞特殊；右边的 `\<S>` 是后代类型，类型那一层替它套上视图，读作 `monoid = ring.monoid \<S>`（类型层计划 6.2）（后果：comm_monoid 的 lemma 在 `cring.cm \<S>` 上复制一份，去重认不出，作者 2026-11-11 接受）。两种写法的对照写进 TAT 使用说明（`ai-artifacts/CONCEPT_TAT_NOTES.md` 第 4 条，作者「记一笔，之后给 TAT 的使用说明中要给这个例子」）。
- **针对带 qualifier 的视图的假设就是一条普通的 header 假设**【已定，作者 2026-11-21 09:44 UTC 对 concept B；concept A1 2026-11-22 在它的会话转录里核过原话】。
  作者原话：「确认：定义 concept 时，header 里每条 assumes 都走 assumption destruction，用当时看得见的 extraction rule；走到的 concept fact 进激活列表，并作 notation 并表的来源；拆不动的照旧丢掉」。
  其中"并作 notation 并表的来源"这一半已被取代：现在只有整条就是 `C K` 的 header 假设给 notation，不为 notation 做 destruction
  （`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 4.6，作者 2026-11-30）；进激活列表的一半不变（归 B 区）。
  例：`ordered_group` 有视图 `ord: "'a order"`；设 `total_order` 是 `order` 的一个 refinement（与 `order` 共用类型），header 里再写 `assumes tot: "total_order ord"`，读进来是 `total_order (ordered_group.ord \<S>)`。
  它的结构项是带 qualifier 的视图项 `ordered_group.ord \<S>`，不是 `\<S>` 套着 major 链的视图，所以不是 parent 边，属于"说别的结构的"那一种 header 假设（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 0 节）。
  生成的东西与别的 header 假设相同：全局形式 `ordered_group.tot: ordered_group ?S ⟹ total_order (ordered_group.ord ?S)`；这条 concept fact 进激活列表；它整条是 `C K`，所以给 notation，归"说别的结构的假设"，只并符号、不并名字（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 4.6）。
  不往 intro table 放 `ordered_group ?c ⟹ total_order (ordered_group.ord ?c)` 这样的规则：header 假设的蕴含不进 intro table（作者 2026-11-20 15:43 UTC 对 concept B，同一文件 2.3）。
  说 major 链视图的假设（`D (V \<S>)`）不在此列：它是 parent 边，照上一条进表。
  hom 的层级不再靠带扩展的视图上的假设搭（原来这里的例子 `semigroup (hom.A \<S>)`）：每一层自己声明视图并映射到上一层（设计 2.9）。
- `where` 只能跟在带 qualifier 的 parent 后面，违反时报"Bad syntax"（10.1）。跟在不带名字的 major parent 后面的，由语法拦下；跟在带名字的字段后面的，语法上和 parent 分不开，读完类型后才报（本节前面"带名字但类型不是 concept 的项"那一条，2026-11-17）。
- **`where` 各项之间只用空格分隔**【已定，作者 2026-11-16「where 的分隔符统一用空格我觉得就够了」】，header 与 `concept_instance` 一样；每项是"路径 `=` 一个项"，不加引号的项只能是单个词，所以没有歧义，列表在遇到 `+`、`if`、`for`、`assumes`、`begin` 等关键字时结束。`if` 子句、`assumes` 之间仍用 `and`。
- `where` 的 LHS 是点分路径，从该 parent 的根出发，段是字段名、它内部 parent 的 qualifier 或所在节点 major 链上一个 concept 的名字（3.5）；可以落在叶子，也可以落在整个子视图（整视图映射展开成逐叶子映射）。沿路径往下，major 链上的名字那一段沿 major 链走到那个 concept。
  落在整节点上、而右边的隐藏字段字面上是 `True` 时，节点本身另有一条等式（3.5 第 1 条；类型层计划第 7 节）。
- `where` 的 RHS 是项，可用 major chain 的字段、本 header 自己的字段（写在后面也行，header 整体读）、**在它之前**的 non-major parent 的视图，以及 `\<S>`；不能引用在它之后的。**RHS 的类型是 LHS 节点的类型，或 major 链上更靠后代的类型**；后一种由类型那一层套上从它的类型到节点的类型的那串视图，没有这样的一串就是普通的类型错误（设计 2.6；类型层计划 6.2）。
  这取代作者 2026-11-21 02:55 对 concept A1「是的」的规矩（整个视图由一个项给出时，项的类型要与视图的类型相同，转换由用户自己写）；`q = t` 的这一种由 concept 0 在作者 2026-12-01 15:20:44 UTC 的委托之下定（设计 5.16）。
  整个节点被给出时，每个叶子 ℓ 取 `P.ℓ` 作用在套上视图之后的项上，直接用 selector 读【已定，作者 2026-11-16「那其实我们甚至不套也行，反正最后都是各个 selector 去读取对吗？」；他说的"不套"指不套截断，现在后代类型的项先由类型那一层套上视图】。例：`cm: "'a comm_monoid" where monoid = \<S>`，就是 `monoid = ring.monoid \<S>`。major 链上的名字不是项，只是 LHS 的路径段（3.5）。
- `assumes`、attribute 写法同 locale（`fixes` 已并入 `+` 项），只有一处不同：**header 的 `assumes` 一律必须有名字**【已定，作者 2026-11-16「定下」；与 4.1"`if` 子句必须命名"一致】，不写名字由语法拦下、报"Bad syntax"（10.1）。代价：不能再写只要 attribute、不要名字的 `assumes [simp]: "…"`。重名报 10.1 那句。`assumes` 里可以直接写结构项作命题（`assumes sub: "\<S>.sub H"` 读作 `group (\<S>.sub H)`），并自动展开该实例的 `if` 子句（`sub.closed` …），见 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 2、3 节。
- **每个 `assumes` 子句可以带自己的 `for`**【已定，作者 2026-12-12 09:16:45 UTC 在 B3 的会话里「第 2 条就这么定了」；
  答的是 B3 的问话：加上可选的 `for`、没声明的变量照旧当作"对所有的"（B3 的建议），还是没声明就报错；B3 已把这个读法告诉作者】：
  - header 可以有几个 `assumes` 子句；一个子句末尾可以写 `for`：`assumes a: "P x" and b: "Q x" for x :: 'a`，这个子句各条命题里的 `x` 是同一个变量、同一个类型。
  - `for` 可写可不写。没声明的变量照旧在各条命题里各自全称封闭，所以两条命题里同名的未声明变量各自推断类型；locale 里是一起推断的。要同一个类型就写 `for`。
  - 还没有定、由 concept A1 拟稿过评审后报作者的：语法（`for x and y` 的 `and` 与命题之间的 `and`；几个 `assumes` 子句怎样连）、`Bad syntax` 的文案与例子。排在完成计划 concept A1 的几步之后。
- 【已定，作者 2026-11-16「批准"不提供给 major parent 的字段改名的 syntax"」】major parent 的字段名原样继承，header 不提供给它们改名的 syntax（stock locale 的 `locale add_monoid = monoid add zero for add … and zero …` 那种写法没有对应物）。想要别的符号就在体内用 `notation` 命令加（2.5），标识符仍是原来的字段名。理由（我的分析）：只换名字的子 concept 是 refinement，与 parent 共用类型，dot_syntax 按类型选字段，新名字会对 parent 的每个结构都合法；同一个常量有两个名字，打印时印哪个要看上下文；最需要加法名字的 ring 的加法是视图 `add`，用不着改名。

- 【已定，作者 [4112]】`ord: 'a order where carrier = carrier` 是一个优先级更高的整体：`where` 比 `+` 结合得紧。

- **选项 `(no_type_reuse)`**【已定，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节；作者 2026-12-09 10:32:06 UTC「`concept (new_type)` 会让人误解，建议 `concept (no_type_reuse)` 你觉得如何？」「赞同 默认不变」；11:08:51 UTC「5. 确认」】：
  括号选项紧跟命令名，在类型参数之前，照 Isabelle 的 `typedef (overloaded)`、`record (overloaded)`：`concept (no_type_reuse) 'a topology = "'a set carrier_struct" + assumes …`。
  - 效果：有 major parent、没有新叶子的 concept 写了它，就成为拥有类型的 concept（3.7 第 1 条），现有对拥有类型的 concept 的规定全部适用，不另设规定（2.2 "类型"）；它不是 refinement。
  - 写在本来就拥有类型的 concept 上（有新叶子，或没有 major parent）：接受，不起作用，不出声。不写时一切照旧。
  - 不给继承来的字段改名（本节前面"不提供给 major parent 的字段改名的 syntax"照旧）：想要自己的字段名，就给它自己的字段。
  - 括号里读一个名字再与 `no_type_reuse` 比，不把它设成关键字；写了别的词是 concept 命令已批的 `Bad syntax` 那一段（10.1），没有新文案。

### 2.2 生成物

对 `concept 'a ordered_group = "'a group" + ord: "'a order" where carrier = carrier + assumes mono: …`：

- **类型**【已定；设计 2.1，作者 2026-11-29、2026-11-30】：`'a ordered_group` 是一个自己的类型，由类型那一层做一次 `typedef` 得到（类型层计划 2.1）。它的一个值是一个 `'a group` 加上自己的叶子；这里自己的叶子只有 order 没被映射的那个（`le`）。
  拥有类型的 concept 才有新类型：存新叶子的、没有 major parent 的、写了 `(no_type_reuse)` 的（3.7 第 1 条）。有 major parent、没有新叶子（只加假设，或 non-major parent 全部叶子都被映射）又没写 `(no_type_reuse)` 的是 refinement，沿用 major parent 的类型，名字是它的类型缩写（见 2.4）。
  写了 `(no_type_reuse)` 的：表示类型只有 major parent 的值这一个分量，类型照本名打印（`'a topology`）；有 major parent 的视图常量与 `C.equality`，它的实例定义自己的常量（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节第 3 条）。
  代价：major parent 的一个结构不能直接当它的结构用，要经 `concept_instance` 声明一个实例【作者 2026-12-12 09:12:14 UTC 在 B3 的会话里签收，B3 第 5 组第 4 条】。
- **谓词**【已定；2026-11-17 作者定 concept 不注册成 locale，A1】：concept 命令自己定义谓词，不经过 stock 的 locale 机制，也不登记进 Locale 表：

  ```
  ordered_group S ≡ group (ordered_group.group S) ∧ order (ordered_group.ord S) ∧ ⟨mono⟩
  ```

  每个 parent、每条 `assumes` 是定义式里的一个合取分量，按 header 的顺序；`assumes` 里的 `⋀`、`⟹` 写成 `∀`、`⟶`。major parent 的分量写在它的视图上（设计 2.4）。
  没有 major parent 的 concept，第一个分量是 `concept S`（如 `monoid S ≡ concept S ∧ …`）。refinement 的 major parent 与它同一个类型，分量里没有视图：`comm_group S ≡ group S ∧ ⟨交换律⟩`。块里怎么打开见 2.3，命名 target 见第 9 节。`print_locales` 里因此看不到 concept（作者接受）；`interpretation` 一类命令以 concept 为目标时得到 stock 的 `Undefined locale`（作者同日「确认删掉 A12」；这里的 A12 是 10.1 报错文案的编号，不是评审意见 A12）。

  结构 `\<S>` 的类型是 `'a ordered_group`。群的 lemma `group ?S ⟹ …` 用在有序群 `O` 上，代入的是 `?S := ordered_group.group O`（设计 2.2）。
- **体内短名**【已定；2026-11-14 改】：字段 `carrier`、视图 qualifier `ord`、体内 definition 的短名**不是 abbreviation**，是本 concept 的 static notation table 里的名字类条目（`carrier ↦ monoid.carrier (group.monoid (ordered_group.group \<S>))`、`ord ↦ ordered_group.ord \<S>`），由 6.1 的名字类 trigger 解析。
  经 major parent 进来的名字都这样与它的视图复合（设计 2.10）；major parent 的视图自己没有短名。
- **视图**【已定；2026-11-11 边界后由类型那一层的声明入口定义，不再是 concept 命令自己 `definition`】：`ordered_group.ord`，见 3.3、第 9 节。
  major parent 也有一个视图常量，名字用 parent 的名字：`ordered_group.group :: 'a ordered_group ⇒ 'a group`【设计 1.6、2.2；作者 2026-11-30 02:24:52 UTC「赞同用 parent 的名字」】。
  它没有 qualifier、没有短名、不是点号字段；读取时自动补上、打印时隐藏（D 区）；不算导入处（E 区）。
- **parent 规则**【已定；2026-11-11 改；名字作者 2026-11-16 定】：`ordered_group S ⟹ group (ordered_group.group S)`、`ordered_group S ⟹ order (ordered_group.ord S)`，是谓词定义式的 parent 分量拆出的普通引理，不挂 attribute；`concept_fact` 沿它推祖先 fact。
  major parent 的规则与带 qualifier 的 parent 的规则形状相同（设计 2.4）；在搜索里它们都是记在视图常量名下的、系统加的安全规则（设计 2.3，归 B 区）。不再有 deriving rule 登记。construction rule 的 parent 前提都在视图上，refinement 的 major parent 与同类型的 parent 边除外（它们直接说 `\<S>`）。
  包里每条合取分量的种类（`concept_package.ML` 的 `kind`）随之：拥有类型的 concept 的 major parent 那条合取是 `View`。
  `View` 带的是视图常量与 parent 的 concept（`View of string * string`），不带 qualifier：是不是 major parent 的视图问类型层（`Concept_Type.major_view`）。
  带着常量，是为了"视图上登记的规则"那一张表（`view_rules`，搜索计划第 9 节）直接从分量读出每条规则跨过哪个视图，不用另从类型层的视图列表按次序去对；
  refinement 的 major parent 那条说的是结构自己，仍是 `Major`，是 `concept_entailment` 里的一条 entailment（类型层计划第 5 节）。
  没有 major parent 的 concept 的第一条 `concept S` 也是 `Major`，指谓词 `concept`。
  是 parent 边的 `assumes`（2.1）种类是 `Edge`，带着它那串 major 链视图的常量（先作用的在前）：直接说 `\<S>` 的是空的一串，套着视图的不是空的；别的假设是 `Plain`。
  代码里：`kind = Major of string | View of string * string | Edge of string * string list | Plain`【concept A1 定，2026-12-02；已告 concept B1、concept C】。
  - **名字**：和 destruction lemma（4.1）、`assumes` 的全局形式同一种取法，"所有者加分量名"。视图的 parent 规则叫 `C.q`，`q` 是视图的 qualifier：`ordered_group.ord : ordered_group ?S ⟹ order (ordered_group.ord ?S)`【作者「赞同视图用 qualifier（ordered_group.ord）」】；它和视图的常量同名，fact 与常量是两个名字空间；取名的方式和 4.1 的糖 `if G : "'a group"` 得到 `sub.group.G` 相同。没有名字的 parent 叫 `C.⟨parent 的 concept 名⟩`：`ordered_group.group`、`cring.ring`【作者「赞同没有名字的 parent 的 parent 规则用 parent 的 concept 名」】，读法同 `int.group`（"有序群是群"）；这条规则与 major parent 的视图常量同名，fact 与常量是两个名字空间。没有 major parent 的 concept 没有这条规则：它的定义式里的 `concept S` 对应 `concept_entailment` 里到谓词 `concept` 的那一行，不起名，没有 `monoid.concept`（作者 2026-11-17，4.1）。2.1 改用 `assumes` 写"本结构还满足另一个 concept"之后，没有名字的 parent 只剩 major parent；parent 边的 `assumes` 给出的 parent 规则就叫那条 `assumes` 的名字（`cring.cm`）。保留名 `ambient` 不借来用：它指子结构所在的另一个结构，而 major parent 的结论说的是同一个结构；一条 `ordered_group (G.sub H)` 可以按实例和按谓词两个方向拆，前一个方向已占 `ambient`。这些名字和体内 lemma、`assumes`、体内实例的裸名 fact 同在 `C.` 名字空间里，重名在声明处报错（10.1）。
  - **系统登记进 intro table 的规则都有名字**【索引"系统生成的 concept intro rule 的名字：2026-12-09"一行；作者 2026-12-09 在 concept C 的会话里定，取名由 Fable agent 受托定】：
    除上一条的几种，每个带 qualifier 的视图的 `concept (C.q ?S)` 叫 `C.q.concept`（`ring.add.concept`，块里 `add.concept`），一个视图一条定理；
    item rule 与某条 header 假设存下的 fact `C.a` 陈述相同的仍叫 `C.a`，其余照激活列表的次序合成一个 fact `C.item_rules`，没有就不绑（由 B 区在 `register_item_rules` 之后绑）。
    A 区导出一个入口，在一个已声明的 concept 的名字下存一个 fact（与 `equality` 一样地绑，不经 notes、不挂 attribute），`C.q.concept` 与 `C.item_rules` 都经它；`item_rules` 是保留名（10.1）。
    导出的是：入口 `Concept_Package.note_fact`（在声明 concept 的 theory 里调）；保留名 `Concept_Package.item_rules`，B 区绑时用它，不另写字符串；
    `Concept_Package.view_facts` 给出各视图的 `q.concept` 与定理 `concept (C.q ?S)`，A 区从它绑，B 区登记 intro table 时也换成用它，同一条定理只在一处推出（不存进 concept 的记录：类型层的 `concept_eq` 现推即得）。
    A 区这部分已写，两轮评审通过（`ai-artifacts/concept_sysnames_review_2026-12-09/`，不提交），已提交并推送（`contrib/concept` `ce7b373`）；签名已告 concept B1、concept C（2026-12-09）。
  - **不绑 `C.axioms`**：同一条定理不绑两个名字；而且 stock 只在 locale 有 import 时才绑它（`expression.ML:762-779`；探针 `ai-artifacts/concept_unary_partition_A_probes/Axioms_Probe.thy` 实测：parent 写成 `assumes` 的 locale 没有 `.axioms`，写成 import 的有）。
  - **只在全局有名字**：concept fact 进入上下文时，assumption destruction 不把祖先的 fact 逐条拆出来；祖先的 fact 由 `concept_fact` 按需推（7.3）：同一个类型里沿 `concept_entailment`，跨类型沿视图的规则，每过一个视图一步（设计 2.3）。assumption destruction 按结构项的头常量找规则、结构项是变量就停，parent 规则不进它。这一条说的只是 assumption destruction；concept 的块打开时把祖先与视图的 fact 声明为 `[intro!]`、但不起名，是另一件事，见 2.3。
  - **生成**【2026-11-17 随 A1 定下】：concept 命令定义谓词之后，按定义式的合取分量拆出每条 parent 规则，和 `ordered_group.mono` 这类 `assumes` 的全局形式同一种做法（stock 的 `def_pred` 拆分量的那一段可作参照，`expression.ML` 的 `def_pred`；探针 `Defining_Facts_Probe.thy`、`Ordered_Group_Mock.thy` 实测了对应的形状）。
- **concept 自己的定义性 fact**【已定，作者 2026-11-16】：只有定义式 `C_def`，由 concept 命令定义谓词时得到（2026-11-17 起不经 locale 层，A1）。形状：`ordered_group ?S ≡ group (ordered_group.group ?S) ∧ order (ordered_group.ord ?S) ∧ ⟨mono 的内容⟩`（探针 `Ordered_Group_Mock.thy` 测的是 major parent 的分量还写作 `group ?S` 时的形状），分量按 header 的顺序，`assumes` 里的 `⋀`、`⟹` 在这里写成 `∀`、`⟶`。
  - **不绑裸名的 iff**（作者「当然不绑裸名的 iff」）：实例的 iff 是推出来的定理、本来没有名字，所以绑到裸名上（5.2）；concept 的 iff 就是它的定义式，名字照 Isabelle 的惯例是 `_def`。
  - **不绑 `C.intro`**（作者「其实如有可能的话我不是很想绑定 C.intro，因为 C_def 在我们的 xOF 下已经具有 C.intro 的功能了」「确认不绑 C.intro」）：intro 方向的那条定理由 concept 命令从定义式证出，只放进 construction table 作 construction rule 的来源（7.3），不给名字。
  - 用户要 intro 方向时：`C_def[xOF …]`（第 9 节；xOF 接受 `≡`），或直接 `unfolding C_def`（作者 2026-11-16 问「用户可以直接 unfold 对吗？」，是：目标变成那个合取）。
  - 隐藏字段只经谓词 `concept` 读（4.1）。`concept` 是 type class `concept` 的操作，在每个 concept 的类型上定义为读这个类型的隐藏字段【设计 2.1；作者 2026-11-30 02:22:37 UTC】；
    这些定义式和其余 selector 的定义式一样封掉（作者 2026-11-17「赞同把 concept_def 封掉」；现在每个类型一条，类型层计划 2.3）。
    其余 concept 的定义式经 major parent 那个分量间接要求它：没有 major parent 的写 `concept S`，如 `monoid S ≡ concept S ∧ ⟨monoid 的公理⟩`；后代经 `monoid (group.monoid S)` 要求它，major 链的视图不动隐藏字段（`concept (group.monoid S) = concept S`，设计 2.5）。用户看到的 `C_def` 因此都读得回去。
- **assumes 的全局形式**【已定】：header 里带 attribute 的 assume 以全局形式加 attribute，如 `ordered_group S ⟹ … [simp]`。
- **不是 concept fact 的 header 假设，包自动给它登记一条 `≡ True` 的 simp 规则**
  【已定，作者 2026-12-03 02:12:58 UTC 在 concept B1 的会话里：「同意」，答的是 concept B1 的问话「包自动加这一条，范围照上面两个条件，同意吗？」；
  做法是他自己 2026-12-02 16:02:59 UTC 提的：「建议只自动加 `the_fact ≡ True` 是否更安全一点？」；concept A1 2026-12-03 在那个会话的转录里核过这两句原话】：
  - 对 concept `C` 的一条 header 假设，包往 theory 的 simpset 里加规则 `C ?S ⟹ 这条假设 ≡ True`，写 concept 的人什么都不用标。三个条件都满足才加：
    导出之后除了 `C ?S` 没有别的前提；它不是 concept fact；结构 `?S` 出现在这句话里
    （第三个条件：作者 2026-12-03 02:34:37 UTC 在同一个会话里，「> 加第三个条件，陈述里要出现结构 ／ 好」；转录里核过）。不满足的由写的人自己写 `[simp]`。
  - 例：`concept 'a ring_ideal = "'a ring" + I :: "'a set" + assumes iI: "ideal I (ring_ideal.ring \<S>)"` 得到 `ring_ideal ?S ⟹ ideal (ring_ideal.I ?S) (ring_ideal.ring ?S) ≡ True`。
    规则 `ideal ?I ?R ⟹ ring ?R ⟹ ring (rquot ?R ?I)` 用在 `ring (rquot (ring_ideal.ring J) (ring_ideal.I J))` 上留下的条件 `ideal (ring_ideal.I J) (ring_ideal.ring J)`，于是由 simplifier 证掉。
  - 对一条关系，它就是 `[simp]` 生成的那一条。对一条等式不同：`≡ True` 只证这条等式本身，不拿它去改写别的项。
  - 包只加这一条 simp 规则，不给 header 假设自动加 `[intro]`；要 intro 规则的人自己在假设上写 `[intro]`
    【已定，作者 2026-12-03 02:15:04 UTC 在同一个会话里：「同意」，答的是「不自动加 `[intro]`，同意吗？」；转录里核过】。
  - 实现在 `concept_package.ML` 的 `define` 里：对每条导出后只有 `C ?S` 一个前提、结论又不是 concept fact（`Concept.is_concept_prop`）的假设，把 `C ?S ⟹ 假设 ≡ True` 加进 theory 的 simpset。
  - `Command_Test` 里"等式不拿去改写别的项"那条检查（`rp X ⟹ P (mult one one) ⟹ P one` simp 证不出）在去掉 `monoid.unit` 的 simpset 里测。
    `monoid.unit` 自己就把 `mult one one` 改写成 `one`（simp 的 handler 给出 `monoid (rp.monoid X)` 之后）；证出它的是这条，不是那条等式（`concept_A_prototype/intro_dup/test/simp_rewrite.*.10.out`）。
  - 规则经 Isabelle 给 theory 加 simp 规则的那条路进 simpset（`Simplifier.map_simpset`，它在 theory 上本来就不印"重复的规则"）。
    在副本 `noext_derived/` 里：代码评审没有接受第一版（下面 meta 层等式的那一条），照裁定改过，测试与九个变异都过（`Command_Test` 末节，`derived29.log`）；改过的部分送回去再看一次，看过才并入工作副本。
  - concept B1 列出而没有跑过的四种，跑的结果，都不要求改那两个条件：
    - 写的人自己又在同一条假设上标了 `[simp]`：两条规则相同，simplifier 本来要印 `Ignoring duplicate rewrite rule`；包的那一条加在不印警告的上下文上，用户看不到这句（去掉这一点的变异体印出这句，被测试抓到）。
    - 假设是一条等式（`mult one one = one`）：simp 证得出这条等式本身；`P (mult one one) ⟹ P one` 证不出，即没有拿它改写。
    - 假设的头是全称量词或有界量词（`∀x. x ∈ sel ⟶ x ∈ carrier`、`∀x∈sel. mult x one ∈ carrier`）：simp 都证得出。
    - 实例的字段被 selector Simpset 改写之后规则的左边对不上：证实了，`rp int.rp ⟹ rel (rp.sel int.rp) (rp.monoid int.rp)` simp 证不出；与自己写 `[simp]` 时相同，作者定这一条时已被告知。
  - **假设写成 meta 层的等式时的读法**【类型层与包的代码评审 2026-12-03 查出；已定，作者 2026-12-03 对 concept A1："> header 假设写成 ≡ 时加不加 simp 规则 ／ 按你建议来"，建议就是下面"现在的做法"】：
    `assumes u: "mult one one ≡ one"`（`&&&` 同理）。包一直接受这种写法，谓词的定义里把它写成 HOL 的 `mult one one = one`。
    "`C ?S ⟹ 这条假设 ≡ True`"照字面是 `(mult one one ≡ one) ≡ True`，不是一个命题；第一版代码在这里抛出 ML 异常，声明失败。
    现在的做法（评审建议的读法，不给作者的三个条件添条件）：先把结论化成 HOL 的公式，得到的规则与 `assumes u: "mult one one = one"` 的那一条相同，`rm ?S ⟹ (mult (one ?S) (one ?S) = one ?S) ≡ True`。
    没有采用的另一种读法：这种假设不加规则。测试 `rm`（`≡`）与 `rm2`（`&&&`）；去掉化成 HOL 公式那一步的变异体抛出原来的异常，被抓到。
  - 第三个条件为什么要有：假设里不出现结构时，规则的 `?S` 只在前提里。例：`concept 'a fz = c :: "'a set" + assumes fu: "finite (UNIV :: 'a set)"`，只说类型的一句话，
    规则会是 `fz ?S ⟹ finite (UNIV :: ?'a set) ≡ True`，左边对得上任何类型的 `finite UNIV`。
    concept B1 2026-12-03 跑了（它的 `port/corner6/Type_Only.thy`，一次运行，41 次取中位数）：这条规则有用（有 `fz X` 作前提时 `finite (UNIV :: 'a set)` 证得出，没有它证不出）；
    代价落在与 `fz` 无关的目标上（`finite (UNIV :: 'b set)` 由 149 微秒变 507，`finite (UNIV :: nat set)` 由 154 变 217），每个这样的 concept 多一条；假设里有结构的规则在这些目标上不花时间。
    副本里照第三个条件改了（`about_structure`），`fz.fu` 不进 simpset 有断言，去掉这个条件的变异体被抓到（`derived25.log`）。
- **激活列表**【已定，作者 2026-11-20 15:43 对 concept B；2026-11-20 16:45 UTC 改写本条】：
  声明 concept 时，把 header 里的 concept 假设拆开得到的 concept fact 记成这个 concept 的激活列表。
  一条 concept fact `X t` 进 intro table 时（上下文里的 assumption destruction，以及声明 `concept_instance` 时），把列表对 `t` 实例化、化简，结果也放进 intro table。
  它取代的是本条 2026-11-20 08:56 的写法（给每条 header 假设写一条规则 `X ?S ⟹ …` 进 intro table），那种规则不再生成。
  机制与作者的原话在 concept B 维护的 `CONCEPT_DEFINING_CONTEXT_PLAN.md`，以那份文件为准（激活列表怎样算在它的 2.3，由 concept 命令在定义时算出；声明 `concept_instance` 时做什么在它的 2.4）；
  搜索怎样用这些条目在 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 2 节。
  列表里也留着视图的 fact 与跨 major parent 视图的 header 假设，带标记（设计 2.11、5.13）。
  激活这一部分（设计 2.3、2.11、5.13）照设计现在写的留着，由新类型层上量到的时间定【作者 2026-12-02 08:06:16 UTC 在 concept B1 的会话里：「等新类型层出来用时间定」，设计文件头】；concept B2 迭代小组的结果在那之前是候选。
- **selector 用 concept 名限定**【已定】：带名字的字段由类型那一层以 `Sign.qualified_path true` 声明成常量 `C.f`（3.4、第 8 节），所以限定是强制的；用户永远只写 `\<S>.carrier`，由 dot syntax 按类型挑。
  major 链上祖先的字段只经视图到达：`monoid.carrier (group.monoid G)`，`monoid.carrier G` 是类型错误；点写法因此要按类型沿 major 链去找（设计 2.10，归 D 区）。
- **concept_instance 结束时的提示**【已定，作者要求；2026-11-16 作者「要的」，三段文案批准】：先清楚地说有没有定义新常量，再说证明了哪条 concept fact。定义了常量时，常量那一行照 stock `consts` 输出的格式（名字 `::` 带引号的类型，缩进两格）；没有定义时说明原因。逐字（引号里填实际的名字、类型和命题；带前提的实例印出裸名上那条 iff 的完整命题）：

  ```
  Defined the new constant
    int.group :: "int group"
  Proved the concept fact
    int.group: group int.group
  ```

  ```
  Defined the new constant
    group.sub :: "'a group ⇒ 'a set ⇒ 'a group"
  Proved the concept fact
    group.sub: group (group.sub ?S ?H) ⟷ group ?S ∧ (∀x y. x ∈ ?H ⟶ y ∈ ?H ⟶ x * y ∈ ?H) ∧ … ∧ ?H ⊆ carrier
  ```

  ```
  Defined no new constant: comm_monoid shares the type of monoid, so the existing int.monoid is used.
  Proved the concept fact
    int.comm_monoid: comm_monoid int.monoid
  ```

  第三种只在 family 里出现：已有一个类型相同的祖先实例时不定义新常量（2.4），fact 名 `int.comm_monoid` 按 family 的命名（作者「int.comm_monoid 可以的」）。只写 "Proved the concept fact"，不写 "registered"（作者「`Proved the concept fact` 就够了」）。这些输出将来经化简或重写后交给 TAT（`CONCEPT_TAT_NOTES.md` 第 3 条）。
  第三种的理由从 "has no components beyond those of monoid" 改成 "shares the type of monoid"：有了 `(no_type_reuse)`，没有新字段的 concept 也可能拥有自己的类型【作者 2026-12-09 16:47:34 UTC 在 concept C 的会话里：「好的，赞同」】。

### 2.3 打开 concept 时不激活 【已定】

【2026-11-20 08:56 UTC，concept A1 按 B14 的裁定改】打开 concept context 时放进上下文、挂 `[intro!]` 的 fact 现在只有 `C_axioms` 一条；下面"打开 concept context 时"那一条已照此重写，它后面几条里说到"这些原子 fact"的地方也跟着改了。
依据与作者的全部原话在 concept B 维护的 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 3 节"打开 concept 的块"（那份文件 2026-11-21 整份重写过，此前这里指的是它的第 2 节）。
"opening the defining context of a concept"这个术语已退役：作者 2026-11-20 15:59 对 concept B 提出不再另有这种机制、一切统一为 assumption destruction（那条消息以「你觉得如何？」结尾），concept B 报了读法后作者 16:11「确认」。
**本节标题里的"激活"是旧的意思**：不像 locale 那样给 lemma 造本地副本。它与那份文件 2.2 的"激活"（把激活列表实例化后放进 intro table）不是一回事；后一种在打开块时照常发生（`C_axiom` 这条假设走标准的 assumption destruction，最后一步就是它）。

任何上下文里用的都是全局形式，所以不需要 locale 式的激活。导入只由用户写 `import_concept` 触发（5.3）。

【已定，作者 2026-11-10】**声明块里也只用全局形式**：块里的 `assoc` 就是 `group ?S ⟹ …`，不再像 stock 那样把导出的定理导回成 `\<S>` 固定、前提 `COMP` 掉的本地形式（`generic_target.ML:307-352`）。理由：light locale 本来就定了重开 concept context 不重新激活，导回形式只在声明块里存在，块与重开的块行为不一致；统一为全局形式后两者完全相同。后果，作者接受：`by (rule assoc)` 要改成 `by (rule assoc) (rule group_axiom)`（2026-11-23 改名之前写的是 `group_axioms`），概念前提 `group \<S>` 固定留作一个新增子目标（7.2）。块里的 note（2026-11-17 起是 concept target 自己的 `notes` 操作，第 9 节）退化为"全局 note，加把同一个 thm 对象在块里 note 一次"：后者只为 attribute 在块里生效（`Proof_Context.transfer` 不合并 generic data，theory target 也要 `standard_notes` 到各层，`generic_target.ML:407`），不是副本；在块里 note 的那一次不带名字，短名由查找链解析（2.6"块里的定理怎样存"）。

【已定；作者 2026-11-10 定了"上下文里的 concept fact 一律 `[intro!]`"、11-11 去掉 `[simp]`；放哪些 fact 的清单 2026-11-19 至 11-20 改小】
**打开 concept context（声明块与重开）时，上下文里只放本 concept 自己的 `C \<S>` 一条，它声明为 `[intro!]`。**
- 【实现，concept A1 2026-12-07】登记成 safe introduction 的是 reasoner 的 `take_in`：块的 fact 总被拆开（块里强制打开拆开），拆的时候第一层不带前提的 concept fact 都登记，块的 fact 本身是根节点、不受上限影响。
  块不再另给它挂 `Classical.safe_intro` 属性：两处都登记时每次进块都出 warning "Ignoring duplicate safe introduction (intro!)"（concept D 2026-12-07 报）。实例上下文本来就只靠 `take_in`。
  代码评审 `wf_c5bca049-63e`：读代码在三种进块的方式下、不论 `auto_concept_extraction` 与 extraction 上限怎样设都对。
  证据已补（探针 `concept_A_prototype/intro_dup/test/`）：六种进块的情形修复后都没有 warning、修复前都有；完整的块测试修复后全过，修复前停在查到这条 warning 的检查上。
  已提交 `contrib/concept` `7405b98`（作者 2026-12-07 批准；与 tidy 注释同一个提交），同日推送（origin `c20e5db..7ac9f9f`，连同 concept C 的 `7ac9f9f`）。
- 不再预先放、也不挂 `[intro!]` 的（此前都在清单里）：
  - major parent 及更远的祖先的 fact（在有序群的块里是 `group (ordered_group.group \<S>)`、`monoid (group.monoid (ordered_group.group \<S>))`、`concept \<S>`）；
  - 2.1 的 parent 边的 `assumes` 的 fact（`D \<S>`，或 `D` 说在 `\<S>` 的 major 链视图上）；
  - 视图的 fact，连同视图的祖先与两层视图的；
  - header 里说别的结构的 concept 形状的假设的 fact（如 `sub: "\<S>.sub H"` 的 `group (\<S>.sub H)`），以及从它往下拆出的 concept fact。
- 它们用到时由 `concept_fact` 推出。前三类沿 parent 规则与视图的规则；最后一类靠激活：`C \<S>` 这条假设进表时，`C` 的激活列表对 `\<S>` 实例化后的结果也进表（本文件 2.2"激活列表"；`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 2 节）。
  作者 2026-11-20 15:59 对 concept B 还定了：不再另有"打开 concept 的块"这种机制，一切统一为 assumption destruction（concept B 转告，细节在 `CONCEPT_DEFINING_CONTEXT_PLAN.md`）。
- 作者的原话（都是对 concept B 说的；逐类的对照见 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 3 节）：
  - 2026-11-19 10:40：「不再提取 major parents 的祖先（例如 monoid \<S>、concept \<S> 这些），也不再将其注册到 intro!」；10:54：「我赞同读法一」，读法一是连 major parent 那一层也不放。
  - 11-19 16:23，说视图的 fact：「赞同不放。这样 concept context 下的行为跟 assumption destruction 下的行为更统一」。
  - 11-20 05:33：「"赞同不放"也包括 cm: "comm_monoid \<S>" 这一类」。
- 此前"这几类都由块打开时算好的一个 morphism 逐项套用全局规则得到"的那一步（作者 2026-11-17 提的做法，分册第 2 节末条、第 9 节）整个去掉，已经没有东西要套。
- 接受的代价：上面这些 fact 不挂 `[intro!]`，`blast`、`fast`、`safe` 关不掉它们；`concept_fact`、`simp`、`auto` 照常。
- **名字只给本 concept 自己那一条：`C_axiom`**（如 `ordered_group_axiom`），即打开时假设的 `C \<S>`；其余一律不起名，由 `concept_fact` 从 intro table 推出（2026-11-20 起它们不在上下文里，也不挂 `[intro!]`）
  - 【名字 2026-11-23 改：作者 16:14 UTC 在 concept B 的会话里提议、16:30 UTC 对 concept A1 定「group_axioms 要改名 group_axiom」；此前叫 `C_axioms`。
    代码与测试当天已改（`concept_package.ML` 里拼名字的那一处）。本文件与别的文件里带日期的旧注、引的作者原话、探针的记录仍写旧名，没有逐处改。
    实例上下文里那条假设的名字（"实例名最后一节加 `_axioms`"，如 `sub_axioms`）归 C 区，concept B 已请 concept C 对齐。】
  - 【作者 2026-11-17「赞同保留 ordered_group_axioms」，其余不起名、挂 `[intro!]`；作者问"这些始终可以通过 concept_fact 证明得到对吗"，是：都从 `C_axioms` 沿 parent 规则、视图的 intro rule 推出（搜索写在 `CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md`，它接替冻结的 `CONCEPT_FACT_SEARCH_PLAN.md`；这几种情形各写一个测试的事见 11.2）】。
- 这些不起名的 fact 照样能交给 Sledgehammer：trigger 用 parent 规则的名字和 `C_axiom` 拼名字表达式，如 `ordered_group.ord[OF ordered_group_axiom]`（7.1），`concept \<S>` 经后备 attribute `[[concept_fact "concept \<S>"]]` 交出（7.1 `name_of` 一条；作者 2026-11-18 在 B 区会话里批准，并令转给本会话改 2.3、4.1），通往它的 parent 规则仍不起名。
- 打开它的是 concept 自己那种命名 target（第 9 节）：固定 `\<S>`、假设 `C_axiom`、不激活任何东西
  （这里的"激活"也是旧的意思，不给 lemma 造本地副本，见本节标题下的说明；`C_axiom` 这条假设照常走 assumption destruction，它的最后一步是新的意思的激活）。
- `C_axiom` 是不含变量的原子 fact，`intro!` 在逻辑上安全，进 `safe0_netpair`（`classical.ML:324-328`），safe 阶段按匹配、不限次、不消耗预算；`auto`、`blast`、`fast`、`force` 的非 safe 阶段对它们改用合一（`classical.ML:633-643`），会把目标里的 `group ?S` 以 `?S := \<S>` 关掉，这是 stock 行为，报告 (D4) 已裁定为正常；`blast` 的 `lim` 只在引起实例化时扣分（`blast.ML:966-977`）。
- **不挂 `[simp]`**：simp 一侧全部交给 `concept_fact` simproc（7.1），它按需从这些 assumption 推出 `C t`，不需要静态 simp 规则。
- `rule assoc` 留下的 `group \<S>` 由 `concept_fact`、`simp`、`auto` 关掉；在 group 自己的块里也可以 `rule group_axiom`。在 ordered_group 的块里，群的 lemma 用在 `ordered_group.group \<S>` 上，留下的是 `group (ordered_group.group \<S>)`，写 `concept_fact` 或 `ordered_group.group[OF ordered_group_axiom]`。
- 效果上 `blast`、`fast`、`safe` 关得掉的是挂了 classical 属性的：`C_axiom`（2026-11-20 起只有这一条，祖先与视图的 fact 归到下面"关不掉"的那一类），以及实例的 intro rule（5.2：没有 `if` 子句的实例挂 `[intro!]`，带 `if` 子句的实例那条不带名字的拆前提规则挂 `[intro]`；`safe`、`clarify` 只用 `[intro!]` 的，`blast`、`fast` 与 `auto` 的搜索阶段两种都用）；关不掉需要经 parent 规则推导的（`monoid (ring.monoid int.ring)`），这是接受的
  - 【上文"不含变量的原子 fact"说的是块里的 fact，不是实例的规则】。
- parent 规则不挂任何 attribute（术语表）。

### 2.4 哪些东西做 concept 【已定】

- **concept 只给结构**：有成分（尤其函数类型的成分）、要在其上发展 background theory、要有专属的 notation、实例是有名字的对象。monoid、group、ring、module、group_hom（态射带函数成分 `h`，作 concept，两个群都是 non-major parent，没有 major parent，2.1）。
- **结构之间的关系怎么写，三条路**【已定，作者 2026-11-12】：
  1. **从属构造**——由一个宿主和参数造出来的结构：子群、正规子群、理想、商群、商环。写成宿主体内的带参数实例，`concept_instance (in group) sub: group … for H`、`normal: group … if … and conj: … for H`、`(in ring) ideal: comm_group … if … and l_closed: … and r_closed: … for I`、`quotient`。"H 是 G 的子群"就是 `group (G.sub H)`（4.3 据此关闭）。作者原话：「sub, normal 我认为并不是关系，而是从属函数，于是定义为了 concept_instance」。
  2. **结构之间的关系，双方平等，关系自身带实体**——同态、同构、嵌入，实体是那个映射。写成 concept：典型地没有 major parent，每一方是一个视图，映射是字段。例：`concept ('a, 'b) group_hom = G : "'a group" + H : "'b group" + ι :: "'a ⇒ 'b" + assumes hom: … and into: …`；嵌入 `concept ('a, 'b) group_emb = "('a, 'b) group_hom" + assumes inj: "inj_on ι G.carrier"`，以 group_hom 为 major parent、只加一条假设——"无继承"是典型情形不是规则，继承由内容决定【我的补充，作者 2026-11-16「确认 2.4 里你补的一句」】。箭头唯一（没有自己的数据）的关系也按本条写，无害；"G 能嵌入 H"写 `∃ι. group_emb (emb G H ι)`，`emb` 是带全部 `if` 条件的全局带参数实例，按 4.1 它是 iff。范畴比喻（作者）：结构是对象、二元关系是箭头，带数据的箭头是本条。
  3. **plain definition**（作者原话）：指的是通常以多个 concept 对象为参数的谓词，而且满足一条硬条件：在这个谓词之下不会有需要当作 local theory 来对待的东西——没有要在它的上下文里陈述的 lemma，没有作为一个 locale/module/local theory 的需要。一旦需要上下文，就按第 1 或第 2 条写。`Units`、`center` 这类在某个 concept 体内 definition 出来的导出常量不属于这一条，它们是那个 concept 的内容，谈它们的 lemma 就在那个 concept 的上下文里。
  整个设计不用 stock locale（同节下一条）。
- **子结构关系由带参数的实例导出**【已定，作者 2026-11-12，见 4.3】：`subgroup H G` 就是 `group (group.sub G H)`。
- **每个拥有类型的 concept 都有自己的类型**（存新叶子的、没有 major parent 的、写了 `(no_type_reuse)` 的，3.7 第 1 条），哪怕只有一个字段（单变量特例取消；函数类型的单变量会重新带回 schematic 函数头）。
- 【family 的继承按 major 链上的节点定（作者 2026-11-21 05:05 对 concept C，C 区 5.6；那里写的"record 的层"现在读作 major 链上的节点），沿用的对象是覆盖那个节点的最先定义的成员；
  接在哪个成员上先按 concept 与 family 定，不看类型，定了之后类型对不上就报错，不换一个成员（作者 2026-11-21 05:34 及其后对 concept C）。
  接在成员 `a.P` 上就是隐含的只沿 major 链走到 `P` 的子句 `P = a.P 参数`；成员的参数是结构时，类型那一层给每个参数套上它自己的那串视图（设计 2.7；类型层计划 6.2）。类型对不上的报错文案 `Cannot define … Check your type declarations` 在 C 区，例子随设计 5.10 重拟。】
- 【2026-11-21 同日，作者对 concept C 定了 family 里"新成员可以接在哪一层上"的整条规则（08:04、08:19、08:37，concept A1 在它的会话转录里核过；规则与报错文案在 C 区 5.6，以那里为准）。落在本文件的是：
  - 定义成员时不顺带定义祖先的常量（作者 06:38 定过顺带定义，08:37「正式撤回定义成员时顺带定义祖先的常量」）。一条命令至多定义一个常量。
  - 新成员要接到 family 里已被覆盖的某一层上时，那一层必须有自己的常量，即类型正好到那一层的那个成员；没有就报错，要用户先定义它（08:04「赞同第三种情形也报错」）。
    例：已有 `int.group`、没有 `int.monoid`，再写 `concept_instance int: ring` 报错，要先定义 `int.monoid`。
  - 只沿 major 链走的子句（如 `monoid = t`）给出的层上也不能再分叉（08:04「赞同 super 给出的层上也不能分叉」，当时这种子句写作 `super = t`）。
    一处例外（10:40「为什么算错？何理由？」，concept C 撤回原来的"也报错"后 11:01「好」）：新成员的这种子句（含隔层的）给的正是本 family 那一层自己的常量、作用在这个成员自己的参数上时，
    与不写这条子句完全等同，照普通的沿用处理。其余"给出的层已被本 family 覆盖"的报错，如 `Cannot define "int.ring"⌂ with "monoid = int_mult.monoid". The monoid part of "int.ring" must be "int.monoid"`（文案在 C 区）。
  - 只加假设的成员，带不带 `if`，都要求拥有它类型的那个成员先存在（07:27「赞同问题一的报错」，08:19「赞同不带 if 的只加假设的成员也报错」）。
    带 `if` 的定义自己的常量（如 `sub.comm_monoid G H`），字段沿用同一层的那个成员，`if` 存在它自己的隐藏字段里；不带 `if` 的不定义常量，只证一条 lemma 并登记进 intro table：
    `concept (frac.ring ?D) ⟹ field (frac.ring ?D)`，全局不带参数时前提消掉（10:40「赞同你的建议」）。
    经过：11:01 作者定过带 `if` 的也不另造常量，11:38 推翻：「很好，我之前的决策错了。sub.monoid 跟 sub.comm_monoid 不能是同一个常量」
    「如果用户不想要一个新的常量，应该自己去写 `comm_monoid G ==> monoid (sub.monoid G H) ==> comm_monoid (sub.monoid G H)`」。
    所以 family 里可以有两个类型相同的常量（带 `if` 的只加假设的成员与它的来源）。它们之间的等式 `X = s` 不进 selector Simpset，simp 不用它改写【作者 2026-11-30 03:22:39 UTC；类型层计划 6.4】。
  - 后果：family 里被沿用的成员恒是那一层自己的常量，是新成员真正的祖先实例。上面说的"不必是祖先实例"不再出现。】
- **refinement concept**（不拥有类型、与 major parent 共用类型；不写 `(no_type_reuse)` 时就是只有 major parent、没有新叶子的）没有自己的类型，它的名字是 major parent 的类型的缩写（3.7 第 1 条）。`concept_instance int: comm_monoid` 在 `int.monoid` 已存在时不定义新常量，只证明并登记 `comm_monoid int.monoid`【已定，作者 2026-11-14】；
  `int.monoid` 不存在时报错，要用户先定义 `int.monoid`【已定，作者 2026-11-21 08:19 对 concept C，见上一条；2026-11-14 定的是这时定义常量 `int.comm_monoid`】。要 comm_monoid 的 lemma 副本另写 `import_concept int.comm_monoid`（5.3）。
- 单变量 concept 的谓词收的是这个 concept 的类型的值，不能写 `assumes "finite_set carrier"` 去断言字段性质；对值断言性质用 definition。

- 【已定，作者 [2226]】concept 不能以 stock locale 作 parent（「这个 concept 无法打开已有的 locale」）。
  反过来 locale 也不能以 concept 作 parent。两样都是代价，作者 2026-12-12 09:12:14 UTC 在 B3 的会话里签收（B3 第 5 组第 1 条）。

### 2.5 体内声明 【已定】

- `definition double where …` 生成全局常量 `monoid.double`，第一个参数是 `\<S>`，导出 `monoid.double ?\<S> ?x = …`，**无 concept 前提**：它和 `datatype`、`codatatype`、`record`、`primrec`、`primcorec` 及 BNF 家族其余声明命令（`datatype_compat`、`copy_bnf`、`bnf`）在 concept target 下都包在 `global_form` 里跑【已定，作者 2026-11-11】，判据是"证明全由包或内核生成、用户插不进 fact"。
  - `fun`、`function`（`termination` 由用户证）、`inductive` 一族（`monos`）、`typedef`（非空证明）、`free_constructors`、`lift_definition`、`lemmas`、`declare` 不包，规则照常带 `C ?S`。
    - 对 `lemmas`、`declare` 这半句的准确说法（2026-11-23，`CONCEPT_BLOCK_NOTES_PLAN.md` 评审通过后补）：它们重新登记的定理，前提 `C ?S` 带且只带一次；
      本来就不依赖块的定理不带（块里 `declare group.assoc [simp]` 登记的就是 `group.assoc` 本身）。规则在那份文件第 3 节。
  - **`fun`、`inductive` 定为不包**【已定，作者 2026-11-16「我建议 fun 和 inductive 定下来不包」】。
  - 讨论中查明的事实（我读的源码，未实测）：`fun` 的两段自动证明用的是上下文的规则集（`fun.ML:154-165`：模式完备性是 `auto_tac ctxt`，终止性是上下文的 `termination_simp` 加 `auto`），concept 的公理经上下文里带 hyp 的 `C \<S>` 就可能被用上（例：欧几里得整环体内 `gcd` 的终止性靠公理 `norm (a mod b) < norm b`），在 `global_form` 下用上就报错（`global_form` 计划 §3.6），所以此前说 `fun`"用户插不进 fact"不对；`inductive` 的证明都是 forked 的（`Goal.prove_sorry`、`Goal.prove_future`，`inductive.ML:400、427、471、548、769`），"先包着跑、失败再不包"对它不成立，错误到 join 时才出现。
  - 不包之后规则多一条前提 `C ?S`，`induct`、`cases` 对它的识别和 `consumes` 计数由 Pure 那部分已有的机制处理（第 9 节）。
  - stock locale 一字不改【已定，作者 2026-11-11】。
  - **怎么判断"在 concept 下"**【已定，作者 2026-11-14】：不是消费者去认 concept，而是 `global_form` 受一个**开关**控制——`Config.declare_bool` 建的布尔 Config（不走 `Attrib.setup_config_bool`，用户没有 attribute 可写），concept target 的 `setup` 里设为真（`Local_Theory.init` 是 `thy |> setup |> init_target`，`reset`、`end_nested` 回到的都是 setup 之后的 target context，所以每一层都看得到、跨 `end_nested` 不丢，`local_theory.ML:167, 416-420, 452-456`）；实例上下文（分册第 1 节）同样设；`Local_Theory.global_form`、`global_form_result` 开着才取假设、关着恒等，不另加无条件版本。
    - 消费者因此不认识 concept，入口处一行无条件的 `Local_Theory.global_form`。
  - **九个入口全部并进 `global_form` 这个 feature**【已定，作者 2026-11-14】：`definition`（`Pure.thy`）、`record`（`record.ML`）、`datatype`（`bnf_lfp.ML`）、`codatatype`（`bnf_gfp.ML`）、`primrec`（`bnf_lfp_rec_sugar.ML`）、`primcorec`（`bnf_gfp_rec_sugar.ML`）、`datatype_compat`（`bnf_lfp_compat.ML`）、`copy_bnf`（`bnf_lift.ML`）、`bnf`（`bnf_def.ML`）；入选判据就是上面那条"证明全由包或内核生成、用户插不进 fact"，作它的 README 的一句话。
    - **2026-11-23 实现时的改动**（做法、实测与讨论在 `contrib/global_form/ai-artifacts/GLOBAL_FORM_PLAN.md` 第 8 节，以那里为准；下面引的作者的话是他 2026-11-23 对 concept A1 说的）：
      - 清单现在是六个：`definition`、`datatype`、`codatatype`、`primrec`、`datatype_compat`、`copy_bnf`。
      - `bnf` 拿掉【已定，05:25 UTC「赞同 bnf 从清单里拿掉」】：它的各条公理由用户证。`lift_bnf` 本来就不在清单里，同理。
      - `primcorec` 拿掉【已定，05:25 UTC「primcorec 不留」】：互斥条件不平凡而定义又不是顺序式时，它用上下文的 `auto` 去证，与 `fun` 被排除的理由同类。
      - `copy_bnf` 留着【已定，05:25 UTC「copy_bnf 留在清单里」】。它对块里 `typedef` 出来的类型会失败（实测）；随下一条，块里不再有这种类型。
      - `record` 的那一行不在 `global_form` 里：在那棵树里 `record` 还是 theory 层的命令，没有可包的地方；做 `localized_record` 时加在那里
        【作者 04:2x UTC「写 memory 记一下，之后做 local record 的时候要包」】。
      - **块里（concept 的块、实例上下文）的 `typedef` 不被支持：只写进文档，代码里不拦**【已定，作者 05:25 UTC：
        「既然如此，建议禁止在 concept (instance) context 中写 typedef，因为这是无意义的」；05:3x UTC 对"怎样禁止"：「我建议 做法二：只写进文档，代码里不拦」「因为 local theory 下的 typedef 本身就不合理」】。
        "既然如此"指 concept A1 报的事实：块里的 `typedef`，集合不能提到 `\<S>`，类型参数不能是块里固定的类型变量，集合里的类型变量又必须都是类型参数，所以它定义的类型与块无关（实测，2.6 的记录）。
        它取代上面"`typedef`（非空证明）…不包，规则照常带 `C ?S`"里 `typedef` 的那一半：代码上仍是不包、带前提，只是这种用法不被支持。
        写了会怎样：`typedef` 本身成功，定理带 `C ?S`；之后同一个块里对它写 `copy_bnf` 会失败（并行时是 theory 末尾不带位置的 `future_result: bad hyps`）。
        给用户的话（concept A1 定：作者 2026-11-23 10:03 UTC「交给你自决了」；写进用户文档讲块的那一节，那份文档现在还没有）：
        > Inside a concept block or an instance context, `typedef` is not supported. A type cannot depend on the structure of the block, so nothing is lost by writing the `typedef` before the block.
      - **判据的措辞**【作者 05:25 UTC：「你可以自决」；concept A1 定】：
        一个命令在 `global_form` 之下运行，当且仅当它不向用户要证明，它的证明也不去上下文的规则集里找 fact（如 `auto`、`simp` 用上下文的 simpset）；
        它用到的 fact 只有描述它所处理的类型的那些（typedef 的定理、登记的 BNF、datatype 自己的规则）。入选之后，交给它一个依赖块的假设的这类 fact，属于不支持的用法（不检查）。
        - 照这句：`bnf`、`lift_bnf`、`typedef`、`function` 的 `termination` 向用户要证明；`fun`、`primcorec`、`inductive`（`monos`）去上下文的规则集里找；所以都不入选。
        - 清单以作者定的为准。这句话之下有一处已知的出入：`copy_bnf` 对 quotient 类型走的那条路用到上下文的 simpset（讨论里核查的一方读源码得的，`bnf_lift.ML` 约 1649、1779 行；没有量）。
    - 那边计划的「只碰 Pure、对 HOL 零改动」「消费者只有 local_datatype 的 datatype/codatatype」要改；它的测试在自己的树上用 `tests/` 里只供测试的命令开开关、stock locale 下跑；按第 9 节的新链，local_datatype 排在 global_form 之后，它将来合并 base 时会在 `bnf_lfp.ML`、`bnf_fp_def_sugar.ML` 碰到一行冲突。
  - 实现时通知 global_form 与 local_datatype 两边的 agent（作者 2026-11-14）。
- `notation t (infix "+")` 往本 concept 的 notation table 登记；拥有自己类型的 concept 可以覆盖已有 key，refinement 只能新增 key（本条末）。`t` 可以是复合项：ring 体内 `notation add.mul (infix "+")` 的意思是把 `+` 绑定到 `magma.mul (ring.add \<S>)` 这个复合项（作者 2026-11-15 的说法；`add.mul` 先由 `add` 解析成视图项、再由 dot_syntax 取 `.mul`，解析没有问题；这种 notation 怎么打印回 `+` 见 6.4"打印"）。
  refinement（与 major parent 共用类型的 concept）可以新增 key，不能把它拿到的 key 绑到别的项，那样的声明报错
  【作者 2026-11-27 采纳"同一个 record 类型上，符号与短名必须一致"，`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 6.1 第 1 条；
  它改掉他 2026-11-15「依旧允许 refinement concepts 声明任何的 notations，包括 override」里"包括 override"的部分，同文件 6.6】。
  检查由 D 区提供的函数做，A 区的命令在写下一条绑定的地方调它：header 里的 qualifier；块里的 `definition`、`abbreviation`（含包生成的常量）、`notation`；块里声明的实例名（同文件 6.4）。集成 D 区时接。
  header 只是带进来的冲突（parent、假设、视图带进同一个 key 而意思不同）不在声明处拒绝，用到时才报（同文件 6.5）。
  带下标的写法 `x *⇘G⇙ y` 按 `G` 的类型读，不读 concept fact（同文件 4.4、6.3）；同一个类型上碰到两个意思时报歧义。
- `concept_instance x: D where … for a: A`【已定，作者 2026-11-10】定义**一个**全局常量 `C.x :: C ⇒ A ⇒ D`，隐含 `for \<S>` 和 `if "C \<S>"`；结果的类型是所声明的 concept `D` 的类型，没有 more 槽可继承（设计 1.2）；登记 dot 访问 `c.x` 表示 `C.x c`（走 dot_syntax 的字段登记表；`c` 的类型是 `C` 的后代时要按类型沿 major 链去找，设计 2.10，归 D 区）；把裸名 fact `C.x` 绑定为实例的 iff（5.2，作者 2026-11-16 改；此前绑的是分开前提的 intro rule，它现在只在 intro table 里；祖先不静态绑定，由 `concept_fact` 推）；除此之外不定义别的常量、不绑定别的 fact、不导入。`x` 不得与 C 的 notation table 里已有的任何标识符重合，重合报错；从祖先继承来的名字也算，后代不能重新定义祖先已有的体内实例名，要换一个名字（3.6，作者 2026-11-16）。这句话现在只对 refinement 成立；拥有自己类型的后代可以重新定义祖先的名字（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 6.1；检查是上一条说的 D 区的函数）。`concept_instance (in C) x: …` 与之等价，是在体外定义带参数实例的推荐写法；TAT 的节点给 `in` 一个字段。每个 `concept_instance`（体内的、全局带参数的、全局不带参数的）自动得到一个可打开的上下文，证明结束后用 `context C.x begin … end` 打开；`concept_instance` 命令本身只交证明目标，不带 `begin`（2026-11-18 改，C 区评审 C1，作者在 concept C 的会话里「C1 赞同评审建议」，我在它的会话记录里核对过；细节见 5.1），见 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节【已定，作者 2026-11-12；2026-11-17 起它与 concept 的块是同一种命名 target，不再是 light locale，A 区评审 A1，第 9 节】。体内实例 `where` 没给的字段**一律报错**，不继承 `\<S>` 的同名字段【已定，作者 2026-11-14，否决 11-12 的继承提案：按名继承等于假定 `\<S>` 与结果 concept 是同一个 concept，`concept_instance (in ring) ideal: comm_group where carrier = I for I` 按名字拿到的 `mult` 是乘法、要的是加法】；4.3 的 `sub` 例子因此写全 `mult = mult  one = one  inv = inv`（右边是体内字段的短名，不需要只沿 major 链走的子句）。文案待拟（10.2）。【拆分时加的指路：这句文案已定（作者 2026-11-18），在 C 区文件第 10 节"实例没给全字段"一条。】
  【2026-11-23：上一条里"隐含 `if "C \<S>"`"现在是有条件的。用户写的条件已经推得出 `C \<S>` 时，它不再列进实例的条件，隐藏字段里也不存；推不出时照旧。
  这是 concept C 定的（C 区文件 5.2"体内实例的宿主前提"，判断怎么做也在那里），它偏离 2026-11-10 的这一句，作者 2026-11-23 11:56 UTC 对 concept A1：「2. 接受」。
  `for \<S>`、常量的类型与参数（宿主仍排第一）都不变。】
- （本节讲 non-major parent 的 lemma 在 `concept` 声明时自动导入的那一条，在 E 区文件的 2.5。）

### 2.6 `concept` 命令与它的块：实现时定下的各点（2026-11-22）

来由：作者 2026-11-22 08:36 UTC 把 `concept` 命令的设计交给 concept A1，条件是「要进行充分的 Opus agent team 讨论与评审」。
交的范围：命令层的设计（作者 08:36:45 UTC「后面命令层的设计交给你…」），包括实现中新冒出来的用户可见文字，由 concept A1 定、事后向作者报告（concept A1 08:35 UTC 那条消息的第 3 项问的就是这个）；已批的报错文案不动。
没定的设计列成六处，每处开一个讨论小组（三个提示词相同的 Opus 各自作答，一个只比较异同）。结果在 `concept_A_prototype/discussion_T1_result.json` 至 `discussion_T6_result.json`（不提交）。
下面标【concept A1 定】的是小组一致或多数、concept A1 照此定下的，作者可以推翻。
2026-11-22 10:2x UTC 报给作者定的四处，作者 10:57 UTC 都答了，各处已写明他的原话（一个名字下几个命题；同名常量的打印；动 Isabelle 的源码；命令结束时印什么）。
本节与命令的代码 2026-12-06 一起送了对抗评审（`concept_command_code_review_2026-12-06/ruling.md`）：标【concept A1 定】的各处站得住；本节照裁定改写过，只讲现在的设计。

**语法**（讨论 T1）【concept A1 定】
- `assumes` 前的 `+` 必须写。2.4 里 `group_hom` 的例子少写了这个 `+`，是笔误。
- 现在的代码只认一段 `assumes`，在最后；各条用 `and` 连。它后面只能是 `begin`。
  作者 2026-12-12 已定可以有几段、每段带自己的 `for`（2.1"每个 `assumes` 子句可以带自己的 `for`"一条）；语法待 concept A1 拟稿过评审。
- 2.1 说 `where` 的列表"遇到 `assumes` 结束"，那是 `concept_instance` 的情形；header 里 `where` 之后要先有 `+`。
- 只有一个 major parent、别的都没有的 header 合法：`concept 'a C = "'a group"` 得到 `C_def: C ?\<S> ≡ group ?\<S>` 与 parent 规则 `C.group`，不造新的一层（不写 `(no_type_reuse)` 时；写了它就造一层，2.1）。
- 没有 `=` 的 header、`=` 后面直接写 `assumes` 的 header 都是 Bad syntax。
- 类型参数照 `record` 的写法（`Parse.type_args_constrained`）：可以带 sort，可以一个都没有；全部明写。
- 一条命令，关键字种类 `thy_decl_block`，`begin` 可有可无，像 `locale` 那样走 `Toplevel.begin_main_target`，只能写在 theory 层。
- `begin` 之前的 `opening ⟨bundle⟩` 先不做，以后加不改变已经接受的文本。
- `where` 的路径只收标识符；右边恰好一个 token。项的名字带点、或是空串 `""` 时报 Bad syntax。
- `\<S>` 加进保留的字段名，沿用已批的 `Illegal component name "\<S>" in concept "foo": this name is reserved`。保留的字段名现在是 `others` 与 `\<S>`；`super` 不再保留（3.5）。
- **命名规则 R1 至 R5**【已定，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 2 节；作者 2026-12-09 11:08:51 UTC「1. 确认。错误文案中要提醒用户可以尝试加 `_struct` 后缀来 deconflict」（R1 至 R3）；
  11:24:23 UTC「赞同 where 左边也认更远祖先的名字」（R4、R5 随它）；11:52:17 UTC「确认，请重写计划并送评审」；12:30:51 UTC「好的，我赞同继续要求不冲突」】。比的都是不带限定的名字（`Long_Name.base_name`）：
  - R1：字段不能叫它所在的 concept 的名字（`concept 'a carrier = carrier :: "'a set"` 报错）。
  - R2：concept 不能叫它沿 major 链继承来的任何一个字段的名字（`concept 'a mult = "'a semigroup" + …` 报错）。
  - R3：concept 不能叫 `others`。
  - R4：concept 不能与它 major 链上的任何一个 concept 同名（`concept 'a group = "'a Lib.group" + …` 报错）。
  - R5：字段不能叫它 major 链上任何一个 concept 的名字，经 refinement 才到得了的也算（`concept 'a X = "'a comm_monoid" + monoid :: 'a` 报错）。
  - 合起来保证一个节点的字段与它 major 链上各个 concept 的名字两两不同（3.5 的段因此只指一样东西）。都在声明任何常量之前查；文案在 10.1。
  - 例子里 major 链顶上那个 concept 改叫 `carrier_struct`（只是例子里的名字，系统只在 R1、R2 的报错里拿 `_struct` 后缀举例）。
- 每个带名字的项，语法上都收"类型、可选的 mixfix、可选的 `where`"；读完类型才知道它是字段还是 parent，那时报 2.1 说的两种 Bad syntax。
- Bad syntax 的 `⌂` 指向读不下去的那个最小结构的第一个词，或能读的部分结束之后的那个词（10.1）。解析器照这条规矩留着，不改成"指向出错的那个词"：
  那样 `⌂` 会离开最常见的几种笔误——无名的 `assumes "x = x"`（`⌂` 留在那个命题上）、`where` 右边写了几个词、`where` 的一条少写了右边【concept A1 定，2026-12-06 代码评审 R2-1】。
- **一个假设名下可以写几个命题，写法仍同 locale**【已定，作者 2026-11-22 10:57 UTC：「我感觉一个名字下写几个命题（assumes ax: "A" "B"）是可以被允许的」「(is …) 应该也是无害的？」】。
  讨论小组三个都建议只收一个命题，作者没有采纳。
  - `assumes ax: "A" "B"`：`A`、`B` 各是谓词定义式的一个合取分量，按书写的先后；fact `C.ax` 是两条定理（各自的全局形式），`ax` 的 attribute 作用在这两条上。
  - `(is …)`：语法上照 locale 收（`Parse.propp`）。stock 的 locale 声明自己就不许它，报 `Illegal term bindings in context element`（`expression.ML` 的 `no_binds`，concept A1 核过源码）；
    header 照 locale，报的是 stock 的这一句。这半句是 concept A1 对"写法同 locale"的读法，已在答复里告诉作者。

**header 的假设怎样读**（讨论 T2）【concept A1 定】
- 没有 fix 的自由变量全称封闭。先后照 `Specification.read_multi_specs` 的做法：每个命题各自 parse、各自封闭（按第一次出现的先后，最先的在最外），然后全部命题一起做一次类型检查。
  与 locale 的一处差别：两个命题里同名的自由变量各自定类型（locale 在检查之后才封闭）。`_` 当作不起名的全称变量。
- 各项的类型（major parent 与各个带名字的项）一起读一次，照 record 读字段的做法：写在一个类型里的 sort 对别的类型同样成立；各读各的话，后读的会把 sort 盖掉【2026-12-06 代码评审的 R2-5】。
- concept D 要在"封闭之后、一起检查之前"插一步（把记号表建好放进 context，D 区文件 6.9），所以命令照那个函数的三步自己写，不整个调它。
  这一步的内容随 D 区文件 6.9 的改写而变：header 的 notation 只来自整条是 `C K` 的假设，不搜索、不做 destruction；合取里面的 `C K` 报警或报错
  （`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 4.6），判定是包导出的 `Concept_Package.conjoined_concept_facts`（`9618164`，与 C 区的 `rewrites` 前提共用）。
  集成 D 区时命令照封闭之前的样子调它（封闭加的 `⋀` 底下它不看），照那两节接；现在命令还没有调它。
- 假设里写了正在声明的 concept 自己的名字时报错，否则它会被悄悄封闭成一个变量（文案在 10.1"header 的假设读不下去时的三句"）。
- 不是 concept 类型参数的类型变量，在定义谓词之前报出来，不让内核去拒绝（同在 10.1 那一组）：
  - 用户明写的（`∀f :: 'b ⇒ 'b. …`）：沿用类型层 3.11 第 3 句，单复数照算。
  - 类型推断留下的（`fin: "finite UNIV"`）：`⌂` 指假设的名字，指出该标类型的项。
- 把 `\<S>` 用在别的类型上，得到的是 Isabelle 自己的 `Type unification failed`。
  用在 major 链上祖先的 concept 的位置上不算错：`comm_monoid \<S>` 在环的 header 里读作 `comm_monoid (ring.monoid \<S>)`，视图由 D 区读取时的那一步补上（设计 5.4）；
  那一步做出来之前要自己写出视图，不写就是上面那个类型错误。
- 写不成 HOL 公式的命题（如 `PROP P`、`OFCLASS(…)`）报错（文案在 10.1 同一组）。
- schematic 变量是 Isabelle 自己的 `Unbound schematic variable: ?x`。不提 `\<S>` 也不提任何字段的命题照收。
- **parent 边的形状**（2.1）：读完之后整条假设恰好是某个 concept（不是 base `concept`）的谓词作用在 `\<S>` 上，或作用在 `\<S>` 外面套着一串 major 链视图的项上。`D \<S> ∧ P`、说带 qualifier 的视图的 `D (C.q \<S>)` 都是普通假设。
  同一个 `D` 已经是祖先、或同一条边用两个名字各写一次，都接受、不出声；各自有自己的合取分量与全局形式，用到"第一条"的地方取书写在先的。
  这条边的 fact 被 attribute 改写过时（如 `[simplified]`），蕴含用改写之前的定理。存下的蕴含只有步数与定理两样，不记各步规则的名字：没有谁读它（`name_of` 2026-11-25 起不拼 OF 链）【2026-12-06 代码评审 R2-3】。
  `concept_entailment` 里只有作用在 `\<S>` 自己上的边；套着视图的边交给 B 区登记成 intro table 的规则（2.1），交过去的同样是改写之前的蕴含【concept A1 定，2026-12-02】。
- **谓词的定义式与全局形式**：每条封闭好的假设各自用 `Object_Logic.atomize` 化成 HOL 的公式，作一个合取分量；合取右嵌套（不用 stock `def_pred` 的平衡合取，四个分量起它会印成 `(A ∧ B) ∧ C ∧ D`）。
  全局形式是用户写的命题原样、前面加前提 `C ?\<S>`，由 atomize 的那条等式换回来，不做 rulify：用户写成 `∀x. P x ⟶ Q x` 的，全局形式里仍是这个样子。
  印出来的 schematic 变量是 `?\<S>`；本文件别处写的 `?S` 是简写。
- **名字**：与 parent 规则重名、或在拥有类型的 concept 里叫 `equality`，报 10.1 的 A7；重复报 A11。字段的名字、concept 自己的名字、`intro`、`axioms`、`C_axiom`（2026-11-23 改名之前是 `C_axioms`）都不拦。
- **名字相撞时怎么办，归成一条规则**【已定，作者 2026-11-23 09:36 至 10:03 UTC，逐点答的；文案在 10.1"名字相撞"一组】：
  系统替用户造的名字被再用一次时报错；用户自己写的名字之间相撞，照 Isabelle 平常的规矩，至多给一个 warning。
  系统造的名字指：第一个不带名字的 parent 的规则（`C.⟨它的 concept 名⟩`）、类型是 concept 的字段 `q` 的规则（`C.q`）、`C.equality`、
  major parent 的视图常量（名字也是 `C.⟨major parent 的 concept 名⟩`；拥有自己类型、有 major parent 的 concept 才有，2.2）、
  合成名（major 链上两个及以上视图的一串，名字是最外层视图的，如 `group.semigroup`；类型层计划"合成名"一条，`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.1）。常量 `C.truncate` 随截断没有了。
  concept 来源的常量都在必选的 qualifier 之下，裸短名够不着：上面的 major parent 的视图常量与类型层造的其余常量（类型层计划第 10 节），
  块里定义或缩写的常量（`definition`、`abbreviation`、`fun` 等凡经块的"定义常量"入口的；`block_naming` 的 `Name_Space.mandatory_path`）。
  D 区的名字退路靠这一点（作者 2026-12-05 批，D 区文件 6.1"名字类 trigger"后果第 3 条；这条前提是那里的第 5 条），concept D 与 concept A1 商定以后保持。
  下面的例子里 `ordered_group` 的第一个 parent 是 `group`，它有一个类型是 concept 的字段 `ord`。
  - header 的假设叫 `group`、`ord` 或 `equality`：报 A7（上一条，原来就有）。
  - header 里的字段叫 `group`：报错，R5 那一句（10.1）。
    类型是 concept 的字段会造出与第一个 parent 的规则同名的规则。
    类型是普通类型的字段会造出常量 `C.group`，它与 major parent 的视图常量 `ordered_group.group` 同名：major parent 的名字不能作这个 concept 的字段名，这是设计 5.2 取 `C.P` 这个名字时列明的代价，R5 把它扩到 major 链上所有 concept 的名字
    【作者 2026-11-30 02:24:52 UTC「赞同用 parent 的名字」】。
    此前类型是普通类型的字段叫 `group` 不拦，理由是它那时不与任何东西相撞（作者 2026-11-23 09:53 UTC「只拦真正相撞的」）；这条原则没有变，变的是现在它真的相撞。
  - 拥有自己类型的 concept 里，类型是 concept 的字段叫 `equality`：报错，同一句式的第二句（作者 10:03 UTC 批）。类型是普通类型的字段叫 `equality` 同样不拦。
  - 声明这个 concept 的 theory 里，块里的 lemma 叫 `group`、`ord` 或 `equality`：全名就是那条规则的全名，报 A7。
  - 别的 theory 里重开的块里，lemma 的名字与声明时造出的任何一条定理相同（第一个 parent 的规则、类型是 concept 的字段的规则、`equality`、header 里用户写的假设）：
    全名不撞（带那个 theory 的名字），lemma 照常存下，此后短名读成新的这一条；给一个 warning，不拒绝（作者 09:36 UTC「这里我建议是报警」）。
    warning 只在上下文可见时印，照 Isabelle 印 warning 的惯例。
    strict mode（`concept_strict_mode`）下改为报错、拒绝这个名字，句子是 warning 那句加 A7 的第二行（10.1）【作者 2026-12-06 10:12:21 UTC「批准。块里的 lemma 也照此报错」】。
  - 声明这个 concept 的 theory 里，块里的 lemma 与 header 里用户写的假设同名：全名相撞，得到 Isabelle 自己的 `Duplicate fact declaration`，不另拟文案
    （作者 09:36 UTC「这个你最多给个警报」；这里全名相同，存不下去，所以连 warning 也轮不到）。
  - 体内实例（`concept_instance (in C) x: …`）的名字照块里的 lemma 办，它的 fact 存在 `C.x`（10.1 A7 的标题本来就列了体内实例名）：
    声明这个 concept 的 theory 里，`x` 是系统造的规则的名字时报 A7，在证明之前；与 header 里用户写的假设同名时，存 fact 时得到 Isabelle 自己的 `Duplicate fact declaration`。
    别的 theory 里同名的，与 lemma 一样：flex mode 给那句 warning，strict mode 报错【作者 2026-12-06 10:00:33 UTC：「这个很好，且在 strict mode 下要报错拒绝此命名」】。
  - 不是 family 成员的实例（体内的与 concept 外的都算），用户写的名字是某个 concept 的名字时一律拒绝，在证明之前报错（10.1），不管两者有没有关系，宿主 concept 自己的名字也算
    【作者 2026-12-06 10:00:33 UTC「我的建议是 "concept_instance (in comm_group) group" 这种实例名跟 concept name 相同的应该被拒绝」；
    10:06 UTC「你就直接说出来"你不能把 an instance 命名成另一个 concept 的名字"就行了，不用管这些情况，哪怕 monoid 跟 comm_group 一点关系都没有也不准」；
    10:12:21 UTC 文案「批准」，并问「但这个仅针对于非 family 对吗？」，concept A1 答：是】。
    family 的成员不查：用户写的是 family 的名字（`concept_instance int: …`），成员的名字 `int.group` 由系统用 family 与 concept 拼成。
    family 自己的名字是某个 concept 的名字时，`concept_family` 同样拒绝（`check_family_name`，10.1）【作者 2026-12-06 约 10:46 UTC「好的，赞同」】。
    所以上面 A7 与 warning 两条，对实例只剩不是 concept 名的那些名字：类型是 concept 的字段的规则（`ordered_group.ord`）、`equality`、header 里用户写的假设名。
  - 别的 theory 里的块里，lemma 与另一个 theory 的块里证的 lemma 同名：这是查找链本来的用法（本 theory 的在前），不出声。
  - 拥有自己类型、有 major parent 的 concept 的块里定义或缩写一个与 major parent 同名的常量（`ordered_group` 的块里 `definition group`、`abbreviation group`、`fun group` 等凡经块的"定义常量"入口的）：
    它的全名就是视图常量 `ordered_group.group`，报错，10.1 的常量那一句【concept A1 照本条的规则定，2026-12-02】。
    与一个合成名同名的常量（`ring` 的块里 `definition monoid`，全名就是合成名 `ring.monoid`）同样拦，用同一句（作者 2026-12-06 批，10.1）。
    体内实例（`concept_instance (in ring) monoid: …`）的常量也在 concept 的名字下面，同样拦、同一句；它不经块的"定义常量"入口（实例命令自己往 theory 里定义），
    所以包导出这道检查 `Concept_Package.check_constant: string -> binding -> Proof.context -> unit`（concept 名、用户写的 binding、上下文），
    块的两个入口与实例命令的 `read_spec`（有宿主 concept 时）各调一次【2026-12-06 代码评审的 R3-1；concept C 同日同意在它的文件里加这一次调用】。
    不拦的话，在另一个 theory 里重开的块里会悄悄接受，此后用户写的 `ring.monoid` 读成块里的那个常量（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.1）。
    这一句原来管的是块里叫 `truncate` 的常量（作者 2026-11-23 09:57 UTC「赞同拦下 abbreviation truncate」）；系统的 `C.truncate` 没有了，块里叫 `truncate` 的常量不再拦。
    不拥有自己类型的 concept（如 `comm_group`）没有 major parent 的视图常量，它的块里照常可以。
    concept 自己各个部件的常量同样拦、同一句：字段的 accessor（`monoid.carrier`）、带名字的 parent 的视图常量（`holder.part`）；
    块里的定义与体内实例都拦。不拦的话，后面的 theory 里同名的常量悄悄遮住它，此后写着它的项意思都变了（concept C 实测：`(in holder) part: monoid …` 之后 `holder.part` 读成新实例的常量）
    【作者 2026-12-06 约 12:27 UTC「同意拦下，批准沿用那句文案」】。
  - 实现：前两种报错在 `declare` 里、读完各项的类型之后查；lemma 的两种在块存 fact 的入口（`notes`）开头查；常量的在块的 `foundation` 与 `abbrev` 两个入口开头查。
    实例与 family 的命令在 C 区，它们不经块的入口，所以包导出四道检查，都在证明之前调：
    `check_constant: string -> binding -> Proof.context -> unit` 与 `check_fact_name: string -> binding -> Proof.context -> unit`（concept 名、用户写的 binding、宿主 concept 的块），
    `check_instance_name: binding -> Proof.context -> unit`、`check_family_name: binding -> Proof.context -> unit`。
    实例命令的 `read_spec` 对不是 family 成员的实例先调 `check_instance_name`，有宿主 concept 时再调 `check_constant` 与 `check_fact_name`；`concept_family` 调 `check_family_name`
    【concept C 2026-12-06 查出、要，签名它同意】。包这一边与本节的改动一起提交，C 区的调用随它自己的提交。
    `check_fact_name` 是块里那道检查的单个名字的版本（块的 `notes` 对每个 fact 调它）。
    strict mode 的开关 `concept_strict_mode` 声明在包里（`Concept_Package.strict_mode`），B 区的 `Concept_Reasoner.extraction_strict` 就是它【concept B1 同意，2026-12-06】。

**同名的 locale**（讨论 T3）【concept A1 定】
- 声明 concept 时不为同名的 locale 发 warning（公共文件第 9 节留的那个问题）。不改 Isabelle 的源码，不 hide stock 的名字，不绑占位的 fact。
- concept 有自己的名字空间（kind 是 `concept`）。`context C begin`、`(in C)` 的名字先在里面解析；认不得的名字原样放过，由 Isabelle 当 locale 去解析，所以既不是 concept 也不是 locale 的名字得到的仍是 `Undefined locale`。
- 查找链上有哪些 concept：本 concept，然后是沿 parent 边（2.1）到得了的各个 concept，**每个排在它所有祖先之前**：按到它最长的那条路分层，同一层按 header 的书写先后
  （第一层是本 concept 的 header 的先后，往后是上一层的先后、再各自 header 的先后）。E 区要的正是"每个 concept 排在它所有祖先之前"（E 区导入计划 5.3"副本的登记"，作者 2026-12-02 的裁定：两条有名字的副本重名时短名归更具体的 concept）。
  例：`comm_group2 = "'a group" + assumes cg: "comm_group \<S>"` 的链是 `comm_group, group, monoid`；`X = "'a cmon" + assumes s: "semigroup \<S>"`（`cmon` 经 `mon2` 到 `semigroup`）的链是 `cmon, mon2, semigroup`。
  不按最短的路：那样 `X` 里直接写的 `semigroup` 会排到它的后代 `mon2` 前面；不按名字：那样声明它的 theory 的名字会决定次序【concept A1 定，2026-12-06 代码评审 R1-5】。
  parent 边在这里是 major parent（拥有类型的 concept 经它的视图，refinement 直接）与是 parent 边的 `assumes`（说 `\<S>` 自己的与套着 major 链视图的都算）；带 qualifier 的视图不算，谓词 `concept` 不算。
  它不从 `concept_entailment` 读：那张表只有同一个结构项上的 entailment（`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md` 第 2 节第 4 项），群到幺半群不在里面，而群的块里要读得到 `monoid` 的 lemma 的短名【concept A1 定，2026-12-02】。
- 查找链里放的是带 theory 名的完整前缀，不放裸的 qualifier。否则块里的短名会抓到 stock locale 的同名 fact（`monoid` 的块里 `intro` 会读成 `Groups.monoid.intro`）。
- 链上每个 concept 放的是"声明它、开过它的块的各个前缀"，由命令记下：concept 声明时，块一打开时（不论块里存的是 fact、bundle、attribute 还是 method）。
  实例另在自己的名字下记它存 fact 的前缀（声明结束时），供实例的上下文的查找链用；它不往所声明的 concept 名下记。
  别的 theory 里重开的块存的东西，全名带那个 theory 的名字（`T2.monoid.foo`）
  【块打开时记：concept B3 的 `contrib/default_fact_qualifiers/ai-artifacts/BUNDLE_ATTRIBUTE_METHOD_NAMES_PLAN.md` 第 7 步，作者 2026-12-12 05:23:54 UTC 把它交给 B3 自决；原先只在块存 fact 时记，只存 bundle 或 `named_theorems` 的块因此不进后来的块的查找链】。
  不采用"一律挂在 concept 的全名下"：两个互不 import 的 theory 各证一条同名的 lemma 时，合并会报重复。一个 concept 的各个前缀的先后：
  - 当前这个块的前缀恒在、恒在最前，不等它存下第一条 fact（否则别的 theory 里第一次打开的块读不到自己刚证的 lemma；一个 theory 在两种 naming 下都存过时，也不会读到另一个前缀下的同名旧 lemma）；
  - 其余的，存它的 theory 的 ancestor 多的在前（这个数在存前缀时一并记下），再按名字（互不 import 的 theory 之间没有别的先后）。
  - 前缀取自 target 给块里的 fact 起名用的那个 naming（theory 的 naming 加 concept 这一段）：theory 的 naming 多一段路径时（`setup ‹Sign.mandatory_path "alg"›`），块里的 fact 叫 `T.alg.C.foo`，前缀也是 `T.alg.C`。
  【concept A1 定，2026-11-23，代码评审 `review_concept_package_1` 至 `_3` 的 K1、K2、L1、M1，已报作者】
- 要知道的后果：
  - concept 叫 `order`、`ring`、`lattice`、`field` 时，`context order begin` 打开的是 concept 而不是 type class（class 也是 locale）；要 class 写 `context Orderings.order begin`。
  - concept 的 fact 盖住 stock 的同名 fact（如 `order.trans`）；concept 没有而 locale 有的带前缀的名字（`monoid.intro`、`monoid.left_neutral`）在 theory 层仍读成 locale 的定理。
  - 与 Main 的常量同名的谓词（`monoid`、`group`、`semigroup`、`comm_monoid`）在目标里印成带 theory 名的长名 `Lib.monoid G`
    （实测，探针 `concept_A_prototype/Name_Print_Probe.thy`；设 `names_unique = false` 后印成 `monoid G`、Main 的那个印成 `Groups.monoid`）。
    **先接受**【已定，作者 2026-11-22 10:57 UTC：「赞同先接受」】。
  - 作者同一条消息另要一个新功能，为 concept 让路：
    「我们需要一个额外的 ML 命令与 configuration option 开关来禁用已有的 locales，hide 它们的存在，且令之后 typeclass 自动构建的 locales 也被隐藏。以此来为 concept 系统让路。
    这个功能我决定 fork 你的 session 去派你的 fork 去做」。它不归本会话做，由作者 fork 出的会话做；公共文件 11.5 里"在 TAT 里禁用整个 locale 系统"那一条与它有关。

**块里的定理怎样存**（讨论 T4）
- **方案在 `CONCEPT_BLOCK_NOTES_PLAN.md`**（2026-11-22 写，2026-11-23 03:29 UTC 评审通过；作者 2026-11-22 10:57 UTC 同意动 Isabelle 的源码：「赞同。我交给你去自主设计，但要把方案写到单独一个文件里走评审」）。
  `notes` 与 `declaration` 的细节在那份文件第 3 节、第 6 节；它要的四处 Isabelle 源码改动在私有树里；"第一条前提正是块的假设时先消掉"定为不做（那份文件第 11 节）。
- 块里按名字拿到的是全局形式，所以 `lemmas bar = foo`、`declare foo [simp]` 交去存的定理已经带着前提，照 stock 的导出会再贴一遍（`C ?S2 ⟹ C ?\<S> ⟹ …`）。
  所以 `Local_Theory` 有一个通用的标记"这条命令只是重新登记已有的定理"，`lemmas`、`declare`、bundle 设它；带着它来的定理，没有 hyps、或只有块的假设一条 hyp 的，原样存（有那条 hyp 的先把它变回前提，再只把固定变量泛化），
  其余照 stock 导出（规则在那份文件第 3 节第 3 步）。前提带且只带一次，本来不依赖块的定理不带（块里 `declare group.assoc [simp]` 登记的就是 `group.assoc` 本身）；
  这改了 2.5"`lemmas`、`declare` 不包，规则照常带 `C ?S`"的字面意思。
- 【concept A1 定】`notes` 交回给调用方的是本地形式，与 stock 相同。`Specification.theorem` 会拿交回的定理再记一次总名，`fun`、`inductive` 等包拿交回的定理接着算，交回全局形式两者都会坏。
- 【concept A1 定】attribute 在块的上下文里（带查找链）用 `Attrib.partial_evaluation` 算一次。改写定理的那部分（`OF`、`of`、`rule_format`…）作用在证出来的本地陈述上、导出之前，
  所以 `lemma foo [OF bar]: "A ⟹ B"` 里 `OF` 填的是 `A`，与 locale 相同；声明性的那部分（`simp`、`intro`…）作用在存下的全局定理上，theory 一次、块的每一层各一次。
  声明性的 attribute 的参数（项、fact）照 declaration 的办法经 `block_morphism` 送到它作用的那一层：到 theory 时块里固定的 `\<S>` 成了 `?\<S>`，在块的各层仍是固定的 `\<S>`，与 locale target 用导出 morphism 变换 attribute 相同
  【concept E 2026-12-05 读代码发现原先没有变换（例：extended_cong 的 `[cong "eqs \<S>"]` 存进 theory 时关系仍是 Free）；已提交 `7a615fe`，`Command_Test` 末节钉着】。
  header 假设上的 attribute 同样：参数在固定了 `\<S>` 的上下文里读，经导出 morphism 存进 theory，那里是 `?\<S>`，与定理一致【2026-12-06 代码评审 R3-2】。
- 【concept A1 定】块里不用本地名字把全局定理记一次：短名由查找链解析到 `C.foo`。2.3 与公共文件第 9 节说的"在块里再 note 一次"只是"让 attribute 在块里生效"。
- 【concept A1 定】嵌套的无名 `context fixes … assumes … begin` 里，按名字拿到的也是全局形式（那一层的假设成了前提）；`end` 之后相同。
  **初版不支持块里嵌套的无名 context**【已定，作者 2026-11-22 15:42 UTC：「我建议初版先不支持嵌套 context，这些设计请保留，之后再考虑激活」】：
  关于它的设计与实测保留在 `CONCEPT_BLOCK_NOTES_PLAN.md` 第 7 节，初版不激活。concept A1 的读法（等作者纠正）：指块里再写的任何无名 `context … begin`；代码里不检查、不报错，文档里写明不支持。
- `declaration` 操作：包数据不重放（作者 2026-11-22 13:01 UTC）；搬定理用上面同一条导出规则；
  **每个 declaration 都照样抄进 theory，也进块的每一层**，与 stock 的 theory target 相同【已定，作者 2026-11-22 16:00 UTC：「是的，我建议 全部照样抄进 theory。」】。
  后果（细节在 `CONCEPT_BLOCK_NOTES_PLAN.md`）：块里 `datatype`、`primrec` 的 code 设置进 theory，块关了之后 `value`、`export_code` 可用（实测）；
  块里 `named_theorems`、`attribute_setup`、`method_setup` 起的短名只在定义的块里认，之后写 `C.foo`【作者同一条：「可接受」】；
  `inductive_cases`、`inductive_simps` 在块里不能用，记作初版的已知限制【作者 16:01 UTC：「记一下吧，之后可以考虑修复以支持 concept」】。
  bundle 的名字同样只在定义的块里按短名认，别处写 `C.b`【作者 16:16 UTC：「赞同同样接受，不另做处理」】。
- **块里按名字取到的仍是全局形式，短名长名都一样**（2.3）。要本地形式时用户手写 `foo[of_concept _]`（E 区的 attribute，`_` 指块自己的结构）
  【作者 2026-11-22 16:06 UTC「我建议取消 in_concept 改为 `of_concept _`」，16:08 UTC「我提议取消短名自动 of_concept 而是要求用户手写 of_concept / 短名还是走 global form」】。
  xOF 与 `of_concept` 完全一样（作者 2026-11-23 16:14 至 16:23 UTC）；两者都不做 case 分解：导入不做【作者 2026-12-12 03:48:09 UTC 在 concept E 的会话里选方案一，E 区计划 5.3】，用模式写的字段值在结果里原样留着。
  `of_concept` 的参数是一个 concept fact 的项：作者 2026-11-23 16:30 UTC 对 concept E：「没错，r[of_concept "P"] 就是：先用 concept_fact 证出 P，再照 xOF 的做法用这条 fact 去填 r 的第一条 concept 前提」
  （细节在 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 与 E 区文件 5.3）。
- **函数包的数据只在定义函数的块里可用，而且中间不能隔带 `(in …)` 的命令**（带 `(in …)` 的命令会让块从 theory 重建；`CONCEPT_BLOCK_NOTES_PLAN.md` 6.2）：
  - `fun` 的自动终止性证明在定义函数的块里照常。
  - **`termination` 必须写在定义函数的那个块里**（作者 2026-11-22 13:01 UTC：「可接受，termination 必须在同一个块里去做。」；
    16:00 UTC：「可以假设 termination 总是在 function 之后，总是在一个块中」）；别处写属于不被支持的用法，不检查、不报错（实测：抛内部异常）。
  - **`fun_cases` 离开定义函数的块对块里的每个函数都不能用**，不用 `\<S>` 的也是（实测）；用到 `\<S>` 的函数在定义的块里也不能用（stock 的 locale 同样）。
    【作者 2026-11-23 02:21 UTC：「接受 fun_cases 的限制比我说的大」】
- `declare [[…]]` 走的是 `notes`，对整个 theory 生效，块关了还在。
- 接受并写进文档的一处：块里 `lemma foo` 证完时 Isar 印的是本地的陈述，`thm foo` 给的是全局形式（改它要动 Pure 的 `specification.ML`）【作者 2026-12-12 05:15:28 UTC 在 B3 的会话里签收】。
- 不做（2026-11-22 定，`CONCEPT_BLOCK_NOTES_PLAN.md` 第 11 节）："待存的定理第一条前提正好是块的假设时，先把它消掉再导出"。
  它管的只是两种少见的写法（用户自己把 `C \<S>` 写进陈述；`[OF …]` 里用全局形式），这两种各有不用它的写法；重开的块里的 `termination` 已定为不支持。

**填 concept 前提的那一步**（xOF、`of_concept`、导入共用；`rule_attributes.ML` 还没有写进 `contrib/concept`，整个文件归 concept A1，concept B1 2026-12-09 确认它那边不调用它）。concept A1 与 concept B、concept E 对过的约定：
  - xOF 填完 concept 前提之后的那一段（用 selector Simpset 改写、含 `rewrites` 等式）不另写，调 E 区"做副本的函数"；改写经类型层的入口 `Concept_Type.selector_simplify`。
  - 那个函数由 E 区提供，收的是规则与用来填的那条 concept fact，不是填完之后的定理：它自己填、再改写。
    xOF 交给它的规则是其余位置都已填好的那一条（用户只给这一条 concept fact 时就是原规则），所以改写只在最后做一次（公共文件第 9 节"几条 fact 一起给时怎样填"，2026-12-09）。
  - 那个函数先查登记表，有存着的副本时可能交回存着的那条，别的情形现做；什么时候交回存着的，归 E 区定，在 E 区文件 5.3"`of_concept` 的细节"第 2 步
    【concept E 定；作者 2026-12-02 11:00:22 UTC 对它的建议：「你的想法不错，交给你自决」】。
  - 填前提那一步是匹配并沿 parent 边换谓词（规则的第一条 concept 前提可以是 `concept (group.sub ?G ?H)`），不是只代入一个结构变量。
    同一个类型里沿 `concept_entailment`；跨类型时，结构项外面那串视图由类型那一层的函数给，谓词沿登记在视图上的规则走（设计 2.3 讲 xOF 的一条；类型层计划第 5 节）。
    填 `concept (…)` 前提时用 `concept (V t) ≡ concept t` 把结构项头上的 major 链视图全部去掉，再不改写地匹配；
    前提的参数是变量（`concept ?S`）时去到变量的类型为止：是 sort `concept` 的类型变量时全部去掉（`?S := t`），是某个 concept 的类型时，填进去的是结构外面套上从它的类型到那个类型的那串视图（设计 2.3）。
  - 函数放在谁的文件里、加载的先后：与 concept E 商定（2026-12-05，E 区计划方案评审的 C7；作者 2026-12-05 准写进本计划）。
    做副本的函数在 E 区的 `concept_import.ML`（ML 的 structure `Concept_Import`），加载在 `concept_instance.ML` 之后，各触发处经 Pure `Hooks` 调它。
    xOF 经 Pure 的钩子 `Concept.Copy_Rule` 调到它（arg 与下面 `Fill_Premise` 的相同，state 是规则；没有登记、或交不出东西时照 `OF` 原样填）；
    登记在这个钩子上的函数调 E 区导出的 `Concept_Import.copy_at: Proof.context -> {first: bool} -> Position.T -> int -> thm -> thm -> thm option`
    （上下文、文案用哪种说法、fact 写在哪里、前提的序号、规则、fact；有存着的副本就取回，没有就现做，填不上时调 `refuse_fill` 再交 `NONE`），
    登记的几行由 concept A1 写在 `concept_import.ML` 末尾、以 diff 交 concept E 过目，随 xOF 一起提交【concept A1 与 concept E 2026-12-09 商定，取代 12-05 的 `Instantiation_Rewrite` 加参数；作者 2026-12-09 02:43 UTC 听过之后「按你建议来」】。
    存着的副本只在 `i` 是规则的第一条 concept 前提时取（登记表按规则的命题存，存的副本填的都是第一条 concept 前提）；这个判断与 `copy_at` 的其余改动由 concept E 做。
    钩子的形状变了，由 concept A1 通知 Minilang Upgrading，并同时改了 `CONCEPT_PLAN_INDEX.md` 第 9 节与 11.5 记的形状。
    Minilang 的那份 xOF 看不到 session `Concept`，所以填其余每条 concept 前提那一步也要经 Pure `concept.ML` 的一个入口
    （concept A1 与 concept E 商定；作者 2026-12-05：实现上的事两边自决）：另一个 Pure `Hooks` 实例 `Concept.Fill_Premise`，
    arg 是 `{context, fact, i, pos}`（i 是要填的那条 concept 前提的序号，pos 是用户写那条 fact 的地方，给报错的 `⌂`），state 是定理；规则只作 state 传（2026-12-09 代码评审后去掉了 arg 里的 `rule`），xOF 以规则本身为初始 state，用 `invoke_until_success` 调它，
    fallback 是 xOF 自己的填法，与 `OF` 一样填（没有登记、或登记的函数交回原样时走它）；它填不上时的报错由 xOF 的报错参数给（公共文件第 9 节"移植时处理的四样依赖"；session `Concept` 的两句文案在 10.1，作者 2026-12-09 批）。
    session `Concept` 在它上面登记的函数调 `Concept_Package.fill_concept_premise`，填得出就 `raise Success`；登记的几行在 `concept_package.ML`，紧挨 `fill_concept_premise` 与 `refuse_fill`。
    填不上时谁报错（concept A1 与 concept E 商定，2026-12-05）：前提与 fact 都是谓词为常量的 concept fact、而 fact 的 concept 既不是前提的 concept 也不是它的后代时，
    登记的函数报 A 区的那一句（文案在 10.1）；其余情形交给 fallback。`Copy_Rule` 上登记的函数照同样的条件报同一句（经 `copy_at`）。
    这里的后代只沿 major parent 往下数，隔几代都算，细化也算；带名字的 parent（`ordered_group` 里的 `ord: "'a order"`）不算，`ordered_group G` 填不进 `order ?S`（填的那一步只沿 major parent 的视图走，`Concept_Type.under_views_to`）。
    带名字的 parent 那种情形照样报这一句【作者 2026-12-06「同意」】：按这里后代的意思它是对的，且比 `OF` 的报错多说出前提要什么样的 fact。
    `r[of_concept "P"]` 填它的第一条 concept 前提，只在上面同一个条件下报同一句（前提的说法换成 the rule's first concept premise）；
    其余填不上的情形与 xOF 一样交给 `OF`。只看 `NONE` 不够：concept 有关系而结构项对不上、证出来的 fact 带条件，这两种时候 `fill_concept_premise` 也交 `NONE`，那一句给的原因就是假的。
    `r` 根本没有 concept 前提时只有 `of_concept` 碰得到（xOF 那时只用它自己的填法），报 10.1 的另一句。
    两句都由包里导出的函数报，钩子上的函数与 `of_concept` 都调它，文案只有一处：
    `Concept_Package.refuse_fill: Proof.context -> {first: bool} -> Position.T -> int -> thm -> thm -> unit`（上下文、是不是 `of_concept` 的说法、fact 写在哪里、前提的序号、规则、fact），
    该报时报错，不该报时什么都不做，调用方在填的那一步交回 `NONE` 之后调它；`Concept_Package.no_concept_premise: Proof.context -> thm -> 'a` 报没有 concept 前提的那一句。
    `refuse_fill` 里"不是后代"的判断比字面窄一点：fact 的 concept 沿 parent 边（查找链用的那种，上面"查找链上有哪些 concept"一条）到得了前提的 concept 时不报。
    到得了而仍填不上的是结构项对不上，那一句的原因对它是假的；带名字的 parent 不是 parent 边，所以照上面报。
    `⌂` 要的位置是用户写那条 fact 或那个参数的地方：xOF 的由钩子的 `pos` 给（concept E 2026-12-06 同意）；`of_concept` 的位置由 E 区从 attribute 的参数取。
    状态：包里的三个函数已提交，`contrib/concept` `00ec74c`（2026-12-06，作者批准；测试 `concept_A_prototype/e_iface/Interface_Test.thy`，代码评审 `concept_e_iface_and_texts_code_review_2026-12-06/`）。
    Pure 的三个钩子（`Concept.Fill_Premise`、`Concept.Copy_Rule`、`Concept.Iff_Premise_Count`，公共文件第 9 节）已商定、还没有做：concept A1 做，随 `rule_attributes.ML` 一起；做好时通知 Minilang Upgrading（2026-12-09 它不在运行）。
  - 填 concept 前提那一步（导入填第一条，xOF 填它填的每一条）归 concept A1：
    `Concept_Package.fill_concept_premise: Proof.context -> int -> thm -> thm -> thm option`（上下文、前提的序号、规则、fact），放在 `concept_package.ML` 的 `by_steps` 旁边。
    同一个类型里沿 parent 边换谓词用 `steps_in_search`（item rules 第 2 步加的，`contrib/concept` `fdc864b`）加 `by_steps`，不另写一条走法；
    跨类型的视图用类型层的 `Concept_Type.under_views_to`（`views_to` 建在它上面），`concept (V t) ≡ concept t` 用 `Concept_Type.concept_at`（建在 `concept_below_views` 上）；
    规则的变量与填进去的那条定理的变量由 `Concept_Type.match_at` 分开。`by_steps` 会给 fact 的变量换编号，所以读出的项、变量的分开都取自真正填进去的那条定理。
    代码评审 `concept_fill_step_code_review_2026-12-05/`；已提交 `00ec74c`。导入自己在 session `Concept` 里，直接调这一步。

**target 自己的 `define` 与 `abbrev`**（2026-11-23）【concept A1 定；实测，`concept_A_prototype/command_dev/build17.log`；2026-12-06 代码评审核过：复用 stock，只省 stock theory target 的那两件】
- 做法：复用 stock 的 `Generic_Target.define` 与 `Generic_Target.abbrev`，只换其中"在 theory 里落地"的那一步：
  定义走 `Generic_Target.background_foundation`，abbreviation 走 `Sign.add_abbrev`（用用户写的 print mode）；
  stock 的 theory target 接着做的两件不做：给块的各层加短名的缩写，给 theory 声明 mixfix。新常量的参数照 stock 的规则（算参数的就是 stock 的那段代码）。
- 与公共文件第 9 节"`define`"一条的关系：那里关心的是 stock 把新名字绑成本地的固定变量、会抢在名字类条目之前被解析。
  那个本地的名字只活到这条命令结束：每条命令结束时工作 context 被复位（读源码，`Target_Context.switch_named_cmd` 交回的收尾函数是 `Local_Theory.reset`）。
  所以不必为了去掉它而重写 `define`；已定的性质"声明块与重开的块行为相同"成立。
  实测：`definition dbl …` 之后，同一个块里与重开的块里 `dbl` 都读成一个没有固定的自由变量，`pointed.dbl \<S>` 读得到；`abbreviation sq` 同样。
  同一条命令之内（如 `function` 交给用户证的目标里）新名字是本地变量，这与 stock 的每一种 target 相同，各个包也只在这种形状下被用过。
- 钩子 `Concept_Package.Defined`：块里每定义或缩写一个没有 concealed 的常量调一次，给出是谁的块（`whose`：concept 的块，或实例上下文）、用户写的 binding 与 mixfix、"常量作用在它的参数上"这个项。
  登记块里的短名与 dot 访问的一方（notation 那一层、dot_syntax）挂在它上面；本文件 2.2、公共文件第 9 节说的"登记什么"由它们照做。
  - 是不是 concealed 按常量在名字空间里的登记判：函数包是用 context 的命名把内部常量设成 concealed 的，binding 上看不出来（读源码，`function_core.ML`）。
  - 实测交来的：`definition dbl`、`definition two`（带着 mixfix）、`abbreviation sq`；`fun pw` 交来 `pw_sumC`、`pw_dom`、`pw`（`pw_graph`、`pw_rel` 是 concealed 的，不交）；`inductive ev` 交来 `ev`。
    这与公共文件第 9 节里作者看过的那份清单（`fun` 带来 `pow_dom`、`pow_sumC`）一致。
- mixfix 不在 theory 里声明，只交给钩子；没有人挂在钩子上时它不起作用（下面"块里别的操作"里"mixfix 写在块里的 `definition`、`abbreviation` 上"一条）。
- 没有人挂在钩子上时，块里定义的常量只能写长名 `C.d \<S>`。`termination` 因此写成 `termination "C.f \<S>"`（实测通过）；
  `CONCEPT_BLOCK_NOTES_PLAN.md` 的探针里 `termination q1` 能写短名，是因为探针用的是 stock theory target 的 `define`，它给块加了缩写。
- 实测通过的（真正的 `concept` 块里）：`definition`、带 mixfix 的 `definition`、`abbreviation`、`fun`、`function` 连同 `termination`、`inductive`，以及用到 `pw.simps` 的一条 lemma。
- **2.5 的 `global_form`**：开关与 2.5 定的入口里的六个在 `global_form` 的树里（它的提交 `5a9a011`），经 base 的链到 concept 的树
  （作者 2026-11-23 11:46 UTC 下令把 `generic_mksimps` 的 base 换成 `global_form`，11:20 UTC 许可 concept 的树合并 `generic_mksimps`）；哪些入口做了、`record` 等 localized_record，见 2.5。
  - **concept 的 target 在 `setup` 里把开关打开**（`contrib/concept` `336d26f`）：`Config.put Local_Theory.global_form_enabled true`，设在 target 自己的上下文里，所以块的每一层、重开的块都有它。
    不设不行：合并之后 `Local_Theory.global_form_result` 只在开关开着时才把假设放到一边，而块存定理（`notes` 的 `export`）与 declaration 的 morphism 都靠它；
    不设时"重新声明的 fact 按原样存"那条路失效（实测：bundle 里装的不再是规则本身）。
  - 效果（实测，真正的 `concept` 块里）：`definition` 的定义定理不带块的前提（`pointed.dbl ?\<S> ?x = …`，`pointed.two = 2`）；
    `datatype`、`primrec` 存下的定理也不带（`pointed.tr.inject`、`pointed.sz.simps`）；代码生成器在块外跑得动它们（`lemma "pointed.two = 2" by eval`）。
    `fun`、`function`、`inductive`、`typedef` 不在那六个入口里，存下的定理照旧带 `C ?\<S>`（2.5 的判据）。
  - 一处使用上的不便，随"没有人挂在钩子上"而来：`datatype` 的构造子在块里也只有长名，同一个块里接着写的 `primrec` 要写 `sz pointed.tr.Lf = 0`。D 区挂上 `Defined` 之后才有短名。

**块里别的操作**（讨论 T5，三个一致）【concept A1 定】
- `abbreviation`：成为一个全局的 abbreviation 常量 `C.sq`，参数照 stock 的规则（右边用到的固定变量，块里就是 `\<S>`），用用户写的 print mode；块里不留本地的 abbreviation。
- **块里对 stock locale 的 `interpretation` 照 stock**：到块结束为止的本地 interpretation，不用写代码，也不为它改 Isabelle 的源码
  【已定，作者 2026-11-22 13:41 UTC：「允许，把上面这一处记成已知的例外」；三条路里他取的是"允许并记作例外"】。
  - **已知的例外**（探针 `concept_A_prototype/block_interp_probe/`）：这样的 interpretation 若证明没有用到块的假设，它的定理再经 `lemmas`、`declare` 或 bundle 登记时，
    存成什么样子取决于 interpretation 的那条证明有没有并行跑：并行跑的存成带前提 `C ?\<S>` 的，没有并行跑的存成不带前提的。两种都是正确的定理。
    量过的是批量构建：默认设置下那条证明并行（带前提）；`parallel_proofs=0` 与单线程 `threads=1` 下不并行（不带前提）。打开 proof terms 时也不并行（读源码）。
    例：`interpretation n: loc id`，`lemmas t = n.f_twice` 存成 `mono ?\<S> ⟹ id (id ?x) = ?x` 或 `id (id ?x) = ?x`。
  - 不受影响的（实测，三种设置下相同）：证明用到块的假设的 interpretation，定理再登记后恰带一条前提；用 interpretation 的定理证出来的 lemma 恰带一条前提；块重开之后这些定理不在了。
  - **哪一边不被支持**【已定，作者 2026-11-22 14:33 UTC】：
    「不能接受 parallel_proofs=0 指的是，我们必须允许用户开或者不开 parallel_proofs，必须支持。但不使用 G \<S> 的 interpretation 是不被支持的，只是代码里我们不做检查也不写报错」。
    所以：证明并行与不并行两种运行方式都必须支持；不被支持的是"证明不用块的假设的 interpretation"这种用法，代码里不检查、不报错。
  - **要明确告诉用户**【作者 2026-11-22 13:42 UTC：「可以在某处明确告知用户，不利用 C \<S> 的 interpretation 会有问题，强烈不建议这么做」】：
    写进用户文档讲块的那一节（文档还没有）。不做运行时的 warning：并行证明的结果带着全部假设，从定理上看不出证明用没用到块的假设，
    而且块里的 `interpretation` 不经过 target，要拦就得加上面取消的那处源码改动。
    文字（`C` 到时换成文档里例子的 concept 名）【concept A1 定，2026-11-22 16:06 UTC，作者 16:05 UTC「交给你了，请你自决」；逐字报给了他】：
    > Inside a concept block, an interpretation whose proof does not use the assumption of the block is not supported. It is neither checked nor reported.
    > When a fact of such an interpretation is declared again by `lemmas`, `declare` or a bundle, the stored theorem may or may not get the premise `C ?S`,
    > depending on how the proof of the interpretation was run (for example, in parallel or not).
    > Write such an interpretation outside the block, or use `interpret` inside a proof; a lemma proved from its facts is not affected.

    取舍：什么不被支持，照作者 14:33 UTC 的原话（"不用块的假设的 interpretation"），没有采用评审建议的更宽的说法（"块里 interpretation 的定理一律不要再登记"）；
    后果那一句不提 `parallel_proofs` 这个设置，只说"取决于那条证明怎样跑的"：决定结果的是那条证明有没有并行跑，而这在默认设置下也因前端而异
    （读源码，没有量：批量构建里整条证明并行；编辑器里只有直接接在目标后面的 `by` 并行；经 Isa-REPL 执行的命令从不并行），举"并行与否"为例（这一点量过）；
    末尾加了量过的一句：用它的定理证出来的 lemma 不受影响。
  - 没有采用的第三条路（实测可行）：登记时给 interpretation 的每条定理补上 context 的全部假设作 hyps，两种构建就都存成带前提的；它要在 Isabelle 的源码里加一处扩展点。
- 块里的 `global_interpretation` 与不带名字的 `sublocale` 报错（在它们的证明结束时报，与 stock 的 `Not possible in locale target` 同一个时刻）：
  `global_interpretation cannot be used in concept "monoid"` / `Please use interpretation instead, whose facts last until the end of this context, or write global_interpretation outside the concept`；
  `sublocale cannot be used in concept "monoid": a concept is not a locale` / `Please use interpretation instead, whose facts last until the end of this context`
  【句首的 "Please"：作者 2026-12-05 05:43:42 UTC 对 concept A1 的清单「批准 "Please"清单其余 5 句」，照公共文件第 10 节"叫用户去做什么的那句以 "Please" 开头"】。
- **块里的 `simproc_setup` 尚不支持**【已定，作者 2026-11-22 15:56 UTC：「明确写为 concept 尚不支持」】，文档里明确写。
  concept A1 的读法（等作者纠正）：与 `interpretation` 那条、嵌套 context 一样，代码里不检查、不报错。
- stock 里五处问"当前的 target 是 theory 还是 locale"的代码，在 concept 的块里都按"两者都不是"；其中 `time_fun`（`HOL/Library/time_commands.ML`）在块里不能用，记作已知的限制，写在块外可用【作者 2026-12-12 05:24:10 UTC 在 B3 的会话里签收】。
- 块里别的要自己开块的命令（`instantiation`、`class`、`locale`、嵌套的 `concept`、有名字的 `context D begin`）得到 stock 的 `Bad context for command`。
- 块里的 `typedef` 不被支持（2.5，作者 2026-11-23），下面是写了之后的又一个后果，不另作处理。
  它存下的 `type_definition_w` 照 stock 的导出带着块的假设当前提，所以接着要原样的 `type_definition` 的包用不了：`setup_lifting type_definition_w` 报 "Unsupported type of a theorem. Only Quotient or type_definition are supported"
  【会话"Pure 加局部类型缩写" 2026-12-05 实测；concept A1 2026-12-07 在已提交的代码上重测，探针 `concept_A_prototype/typedef_probe/`】。
  对照 stock 的 locale（实测）：在 locale 里按名字拿到的是带 hyp 的定理，`setup_lifting`、`lift_definition` 在 locale 里能用；出了 locale，lifting 存下的 Quotient 定理带着 locale 的前提，theory 层的 `lift_definition` 报 `dest_Trueprop` 失败。
- mixfix 写在块里的 `definition`、`abbreviation` 上：交给 notation 那一层；它没加载时不起作用。
- header 里字段的 mixfix 读了就丢、不起作用，写在里面的 `\<index>`、`(structure)` 现在也不报：照作者 2026-11-11 的决定，字段的 mixfix 只进 D 区的表（D 区文件 6.2），
  集成 D 区时在类型层声明类型之前交给它（D 区文件 6.9 的 H1.7 (i)、H1.8 A-6）；它不经 `Declared`，也不进 `Concept_Type.Field`【2026-12-06 代码评审 R1-6，只补记】。

**打印**（讨论 T6）
- 【concept A1 定】target 的 `pretty` 照 `Locale.pretty_locale` 的版式印三行（名字的引号是 stock `Attrib.pretty_binding` 加的，2026-11-22 12:12 UTC 报过作者）：
  `concept ordered_group` / `  fixes \<S> :: "'a ordered_group"` / `  assumes "ordered_group_axiom": "ordered_group \<S>"`。
  D 区的符号列表集成 D 区时在这里接，形状由 D 区定（D 区文件"打印符号列表"的落点）；现在没有这个钩子。
  `concept` 命令结束时、`context C begin` 时、`print_context` 时印它；`lemma (in C)` 不印。header 的假设不列在 `assumes` 下面，免得被读成块里的本地假设。
- `concept` 命令结束时除这三行外还印新常量的清单【concept A1 定；作者 2026-11-22 10:57 UTC：「我交给你自主决定了」；讨论小组三个意见不一：不印、印常量清单、再加类型与 fact 名】。
  措辞照 2.2 `concept_instance` 的那一句，每个常量一行、格式照 stock 的 `consts` 输出；只列用户写得出的名字：先谓词，再 major parent 的视图与各个合成名（拥有类型的 concept 才有），再按 header 的先后列字段、带名字的 parent 的视图
  【concept A1 定（这张清单是作者上面那句话交给它定的）：major parent 的视图 2026-12-02 列进来；合成名 2026-12-06 列进来（代码评审 R1-3），与拒绝同名常量的那道检查取自同一个函数 `Concept_Type.reserved_view_names`；合成名是缩写，类型照 `Consts.type_scheme` 印】。
  ```
  Defined the new constants
    ordered_group :: "'a ordered_group ⇒ bool"
    ordered_group.group :: "'a ordered_group ⇒ 'a group"
    ordered_group.monoid :: "'a ordered_group ⇒ 'a monoid"
    ordered_group.ord :: "'a ordered_group ⇒ 'a order"
    ordered_group.norm :: "'a ordered_group ⇒ 'a ⇒ real"
  ```
  只有一个常量时是 `Defined the new constant`。印不印照 stock `definition` 的开关（`show_results`），不看是不是交互模式。不列 fact：`print_theorems` 列得出。
- 按需打印一个 concept 的命令（`print_concept`）三个小组成员都认为该有，印什么意见不一；原型里先不做。

**与别的会话约定的实现安排**（不是设计决定；2026-11-22 concept B、C、D 都同意，已报作者）
- 原型阶段各会话各写各的文件，稳定后再照公共文件第 9 节合并。`concept_package.ML` 放 `concept` 命令、每个 concept 的数据（谓词、定义式、各条规则、construction rule、`concept_entailment`）与命名 target；
  后来加进来的：实例的 fact（4.1）、填 concept 前提的那一步（上面"填 concept 前提的那一步"）、`left_shows_instance`（`CONCEPT_BLOCK_NOTES_PLAN.md` 6.1）。
- 它紧跟 `concept_type.ML` 加载；命令在几个时刻调 `Hooks` 的实例，别的会话的文件加载时往上登记，没加载时是恒等。
- **命名 target 由一个 `block` record 做出，concept 的块与实例上下文共用**（实现层面，concept A1 定，2026-12-05 应 concept C 之请；照公共文件"A 区与 C 区的分界"第 1、2 点与实例上下文分册第 1 节"同一种命名 target"）。
  record 的各项：是谁的块（`whose`：某个 concept 的块，或某个实例的上下文，带它的名字）；名字的各段（`path`）；打印用的名字；固定的变量；假设与块的 fact；块自己的前缀之后的前缀链（`chain`）；`global_interpretation` 与 `sublocale` 的两句报错（整句）。
  记前缀用的键、`place`、打印的关键字、查不查 concept 的登记表，都由 `whose` 推出，不另给，所以写不出自相矛盾的 record（短复看 `concept_block_target_short_look_2026-12-05/short_look.md` 第 2 条）。块自己的前缀（本 theory 里的那一个，再是记在它名下的）由 target 放在最前面。
  假设与块的 fact 两种：concept 的块照原样，把 `C_axiom` 当 statement 的 fact 假设进来、拆开；实例上下文给一条规则，至多一个前提：有前提时把前提当假设、不拆，规则的结论当块的 fact 记下、拆开；先 declare 规则的命题，没有参数的实例的类型变量因此在上下文里固定。每个块都有它的 fact。
  另导出 `parent_chain`（沿 parent 边到达的 concept，每个排在它所有祖先之前，见上面"查找链上有哪些 concept"）与 `recorded_prefixes`（记在某个 concept 或实例名下的前缀），实例上下文的前缀链要用；
  以及唯一的写入处 `record_prefix`（在本 theory 的 naming 下按名字记一段路径的前缀）：concept 声明、块打开时（target 的 `setup`）都经它记，`concept_instance` 存实例的 fact 时也经它记（concept C 2026-12-05 查出原先实例声明时存的 fact 不记前缀，后来的 theory 里 `context group.sub` 的 `closed` 会解析成 `monoid.closed`）。
  测试：`Command_Errors_Test` 末两节钉 concept 块里两句报错与块打印出来的样子（在改之前的字节上也得同样几行）。
  只有 concept 的块（`whose` 是 `Concept_Block`）查 fact 名与常量名（`registered`）。两种块都调 `Defined`，带着 `whose`；听的一方按它分开，实例上下文的常量记进 D 区的实例表。
  所以实例上下文分册第 1 节"实例上下文不写 concept 的登记表"由听的一方保证【concept C 2026-12-05 定钩子带上"是谁的块"；作者 2026-12-07「等我自己那个小测试过了，可以提交」】。
  已提交 `contrib/concept` `080217e`（只有 `concept_package.ML`），已在 origin 上。小测试 `concept_A_prototype/defined_whose/test/Defined_Whose_Test.thy` 没有提交。
  实例上下文那一份 record 由 concept C 在 `concept_instance.ML` 里做；它的关键字、名字与报错提示是用户可见文案，由 concept C 提、作者批。已提交：`7a615fe`（record 与 target），实例一侧 concept C 的 `e755358`。
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 252–350 行 -->

---

## 3. parent 模型

### 3.1 major parent：经视图到达 【已定；设计 1.1、2.2，作者 2026-11-29 16:59:53、17:06:18 UTC】

concept 不用 record extension。有 major parent `P` 的 concept `C`，它的一个值里存着一个 `P` 的值（类型层计划 2.1）；取出这个值的常量是 major parent 的视图 `C.P`，如 `group.monoid :: 'a group ⇒ 'a monoid`。
major parent 及其整条链的 lemma 经视图用在 `\<S>` 上：`monoid ?S ⟹ …` 用在群 `G` 上，代入的是 `?S := group.monoid G`，零复制。major parent 的视图不算导入处（设计 1.10）。

### 3.2 non-major parent：一律平坦化为匿名叶子，一律经视图访问 【已定】

concept 的一个值就是它的参数表（相当于 locale 的参数表；concept 自己不是 locale，2.2）：major parent 的值整个存作一个分量，其余全是叶子。

- non-major parent 只有一种机制。"不带 `where`" 是"一个叶子都没被映射"的特例，parent 的全部叶子照存，视图照样由投影重建。
- 【已定，作者 2026-11-11】带 qualifier 的 parent 一律是视图、不搞特殊，哪怕它的字段全取自 `\<S>` 的一个 major 链视图（`cm: "'a comm_monoid" where monoid = \<S>`，就是 `monoid = ring.monoid \<S>`，有常量 `cring.cm`、自动导入）；"只是对 `\<S>` 的一条 assumption"这件事由 2.1 的 `assumes cm: "comm_monoid \<S>"` 表达。当初"同一结构两个名字、恒等视图占全量复制 96%"的顾虑作者知情、接受。
- parent 自己已经平坦化，它的叶子是"它的 major chain 字段 加 它的 non-major parent 的叶子"，所以子 concept 的平坦化只做一层，不递归。
- 每个 concept 的**布局表**记"叶子 ↦ 来自哪个 parent 的哪条路径"。`where a.b.carrier = carrier` 由 parent 的布局表查出是哪个叶子，不存它、投影里填 `\<S>.carrier`。
- 嵌套深度任意的映射都允许（树模型：从根到每个被映射节点的脊被拆开重建，脊外整块存）；平坦化后"重建"只需重建 parent 自己的 major chain（parent 的 constructor 沿它的 major chain 一层套一层，类型层计划第 3 节）。
- 共享字段也可以用 `assumes` 等式（公理式等同，存拷贝）；映射是定义式等同（不存拷贝）。两者由写 concept 的人选。等式方向惯例【已定，作者 [2397] 赞同】：限定名一侧写左边，主 record 一侧写右边，这样 simp 总是往主 record 归一。

### 3.3 视图（投影）【已定】

本节说带 qualifier 的 parent 的视图。major parent 的视图是另一回事：它不重建，只取出存着的那个分量，隐藏字段不动，`concept (C.P R) = concept R`（3.1、4.1；类型层计划第 3、4 节）。

`C.q R` 用 parent 的 constructor 沿 parent 的 major chain 重建：被映射的节点填子 concept 的项，其余填匿名叶子的访问项，重建出来的值的隐藏字段是 `True`（4.1）。定义**折叠**，不做 simp。类型 `C.q R :: 'a P`，P 的 lemma 以 `?S := C.q R` 用上。

围绕视图，concept 命令还生成：

1. 每个被映射节点一条映射等式（朝子 concept 的形式）；2026-11-17 起不预存，由 selector simproc 在遇到 `P.f (C.q S)` 时现场合成（5.2）。**没被映射的叶子没有任何 simp 规则**：它唯一的形式是视图形式 `P.le (C.q S)`，给规则会暴露匿名表示、制造两种形式。
   **节点的等式**【设计 2.8 第 2 项、5.17；concept 0 定，作者 2026-12-02 03:10:56 UTC 委托「你自决」】：header 的 `where` 落在整节点上、右边的隐藏字段字面上是 `True` 时，节点本身另有一条不带条件的等式，朝右边改写，
   如 `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`；同样由 selector simproc 现场合成。右边是 `\<S>` 套着视图或带条件的实例时没有这条，只按叶子接。细节在类型层计划第 7 节。
2. 用户可见的相等定理 **`C.equality`**【名字作者 2026-11-17「赞同名字叫 C.equality，赞同每个拥有类型的 concept 绑一次」】：`C x ⟹ C y ⟹ x.f = y.f ⟹ … ⟹ x.q = y.q ⟹ … ⟹ x = y`。前提逐个列 major chain 上每个带名字的字段、每个带 qualifier 的视图整体（视图的匿名叶子由此包含进来）；没有 `more`
   【设计 1.8；作者 2026-11-30 02:49:49 UTC「赞同 C.equality 沿用批过的形状、去掉 more」】。隐藏字段不在其中，由 `C x`、`C y` 保证两边都为真（见 4.2）。
   挂 `[intro?]`，不挂 `[intro]`、`[intro!]`【作者 2026-11-30 02:41:25 UTC「赞同 `[intro?]`」；它取代此前的"不挂 attribute"】。refinement 与 parent 共用类型，用 parent 那条（比较两个交换群用 `group.equality`）。
   它由类型那一层交来的相等推出（类型层计划第 9 节）。例：

   ```
   ordered_group.equality:
     ordered_group x ⟹ ordered_group y ⟹
     monoid.carrier x = monoid.carrier y ⟹ monoid.mult x = monoid.mult y ⟹ monoid.one x = monoid.one y ⟹
     group.inv x = group.inv y ⟹ ordered_group.ord x = ordered_group.ord y ⟹ x = y
   ```

   这是印出来的样子：字段里的 major 链视图打印时隐藏，项里是 `monoid.carrier (group.monoid (ordered_group.group x))`。
3. notation table 条目：`q ↦ C.q \<S>`，parent 的符号类条目复合其上；parent 的**名字**（字段、体内 definition、它自己的视图与实例）都不进表，`q.f` 由 dot_syntax 在视图项上选（6.2、6.3；2026-11-14 改字段，2026-11-15 作者定带前缀的名字一律不进表）。
4. `concept_instance … where q = int.P` 糖的抽取逻辑（5.4）。右边是 major 链上后代的类型时类型那一层套上视图；`C.q` 下面有节点的等式时，实例在它化到的每个节点上各记一条来源（类型层计划 6.2、6.4、6.5）。

### 3.4 匿名叶子的存储

【已定，作者 2026-11-11】concept 的类型不用系统的 record 包，由类型那一层用 `typedef` 自己实现；计划在 `CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md`，以它为准。作者定过、现在仍算数的：
采用 typedef 做法；`Abs`、`Rep` 的名字彻底解析不到；带名字的叶子的 accessor 定理不挂 `[simp]`、只在内部用（2026-11-17）；拒绝未使用的类型参数；两个入口的边界（第 9 节）；不交出原始 accessor 定理；包内证明不用系统 simplifier。
概要：每个拥有类型的 concept 一次 `typedef`，表示类型是"major parent 的值 × 各个叶子"（写了 `(no_type_reuse)`、没有新叶子的，只有 major parent 的值这一个分量），没有 major parent 时第一个分量是隐藏字段（`bool`）；类型的名字就是 concept 的名字，没有 `C.extension`、`C_scheme`；
每个 concept 一个 constructor 常量，藏着，一个结构的规范项是沿 major chain 一层套一层的 constructor；带名字的叶子声明常量 `C.f`（`Sign.qualified_path true`，2.2 的强制限定由此得到），匿名叶子的 accessor 藏着，访问项经 ML 的 info 交还；
major parent 的视图 `C.P` 就是第一个分量的 accessor；隐藏字段由谓词 `concept` 读，它是 type class `concept` 的操作，每个 concept 的类型是这个 class 的实例（4.1）；
不生成 update、make、fields、extend、cases、induct、split，第 8 节的 term check 不再需要。

更早已否决的做法：按 qualifier 拼叶子名（`ord_le`，有歧义且撞用户字段）；带点的字段名 `ord.le`（record 包丢弃 binding 的 qualifier，`record.ML:1962-1963, 2063`，裸名带点不是 identifier）。

**类型的打印**【设计 2.1、5.1；作者 2026-11-30 02:22:37 UTC】：每个拥有类型的 concept 的类型是它自己的类型构造子，照本名打印，没有打印规则；Isabelle 自己报的类型错误里说的也是 `group`、`monoid`。
- refinement 的名字是类型缩写，Isabelle 印的是展开之后的类型：`'a comm_group` 印成 `'a group`，`natm` 印成 `nat monoid`【作者 2026-11-16：不带新叶子的 concept 印成拥有类型的那个 concept 的名字；现在说 refinement（写了 `(no_type_reuse)` 的照本名打印）】。
- 此前"按类型模式找该印哪个 concept 的名字"的那一套（作者 2026-11-18、2026-11-21）说的是 `C_scheme` 的类型，随它没有了对象（类型层计划第 11 节）。

### 3.5 `where` 左边：major 链上的名字 【已定；`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 3、4 节】

**段**【作者 2026-12-09 11:08:51 UTC「2. 确认」（用名字取代原来的 `super`）；11:24:23 UTC「赞同 where 左边也认更远祖先的名字」；11:52:17 UTC「确认，请重写计划并送评审」】：
在一个节点上，它 major 链上任何一个 concept 的名字（不带限定）是 `where` 左边的一个路径段，指这个节点里那个 concept 那部分。
- 直接的 major parent 的名字：那个 concept 拥有自己的类型时，是这个节点经它 major parent 的视图看到的节点：`ordered_group` 的节点 `n` 的 `group` 是 `ordered_group.group n`。
  它是 refinement（不拥有类型、与 major parent 共用类型）时，是整个节点，按 major parent 的 concept 看，不加视图。
- 更远的祖先的名字是沿 major 链连着走几步：`ordered_group` 的节点上 `monoid = t` 与 `group.monoid = t` 是同一个意思。从一个 concept 到它的 major parent 算一步，那个 concept 是 refinement 时也算。
- 经 refinement 才到得了的那一层，段两个名字都认：`X = "'a comm_monoid" + …` 的节点上 `comm_monoid = t` 与 `monoid = t` 指同一部分；项里只有 `X.comm_monoid`。
- 没有 major parent 的 concept（如 order）的节点上没有这样的段；写了就是"没有这个 component"那一句，不单设文案【作者 2026-11-17「我认为第二点可以这样定了」；文案与字段清单的列法见 10.1】。
- 段可以出现在路径任何位置（`a.b.monoid`、`a.group.c`）。
- 2.6 的命名规则 R1 至 R5 使一个节点的字段与它 major 链上各个 concept 的名字两两不同，所以先查哪一种段结果都一样。
- `super` 不再特殊：不是路径段，也不再是保留的字段名；写了就是"没有这个 component"那一句。
- 例：`concept 'a cring = "'a ring" + cm: "'a comm_monoid" where monoid = \<S>`。comm_monoid 是 monoid 的 refinement，`cm` 这个节点的 `monoid` 是整个节点、按 monoid 看；
  右边的 `\<S>` 是环，类型那一层替它套上视图，读作 `ring.monoid \<S>`，与节点逐叶子对上。

**只沿 major 链走的路径**：每一段都沿 major 链走、没有一段是字段的路径。它管到哪里，看沿 major 链走了几步，不看写了几段。
几条这样的子句值相同时，记作来源的是步数最少的那条（走到的 concept 离节点自己的 concept 最近，它管的节点最多），与书写的先后无关；步数相同（`monoid = t` 与 `group.monoid = t`）时取先写的（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 3 节第 3 条）。

**这些段只在 `where` 左边，不是项**【已定，作者 2026-11-16；项的写法不变：2026-12-09 11:47:31 UTC「然后 term language 不变，还是用 `group.semigroup`」】。
作者 2026-11-16 定这一条时的原话：「直接不允许用户在 RHS 写 super，而是写 `... where super = \<S>`」；随后「那其实我们甚至不套也行，反正最后都是各个 selector 去读取对吗？」。
做法：`where` 右边的类型是左边节点的类型，或 major 链上更靠后代的类型，后一种由类型那一层套上视图（类型层计划 6.2），所以 `where monoid = \<S>` 与 `where monoid = group.monoid \<S>` 读出同一个项；整个节点被给出时每个叶子 ℓ 取 `P.ℓ` 作用在套上视图之后的项上，直接用 selector 读（2.1；作者说的"不套"指不套截断）。
major 链上的名字不能在右边裸写：右边裸写的 `monoid` 仍只是谓词。
节点的 major parent 那部分作为项，用户写得出来：就是 major parent 的视图，如 `ordered_group.group \<S>`，或更远一层的合成名 `group.semigroup G`，而且这是它唯一的写法；它没有短名，不能写 `monoid⇘G⇙`。

**major parent 的视图接替了截断**【设计 1.2、2.2；作者 2026-11-29 17:06:18 UTC】。用户可见的 `C.truncate`、统一规则 `C (P.truncate t) ⟷ C t`、truncate congruence rule 都没有了；把一个群当幺半群用，写 `group.monoid G`（读取时由 D 区补上）。随之：
- major 链的视图不动隐藏字段：`concept (group.monoid G) = concept G`，在 selector Simpset 里朝右改写（类型层计划第 4、8 节）。
- **实例的视图等于它的来源**：实例在 major 链的某个节点上有来源时（family 里所接的成员，只沿 major 链走的子句 `monoid = t` 的 `t`），它到那个节点的视图等于来源，如 `ring.monoid int.ring = int.monoid`。
  这条等式由 selector simproc 从实例的记录现场合成，装进 selector Simpset 与系统的 simpset【作者 2026-11-30 02:24:52 UTC】，不绑到 Facts 名字空间。陈述与证法在类型层计划 6.4。
  - family 里的来源怎样找【作者 2026-11-21 05:05 对 concept C；C 区 5.6】：沿新实例的 major 链从它自己的节点往祖先那一侧找，第一个已被 family 的成员覆盖的节点 `L`，覆盖 `L` 的成员里最先定义的那个。
    作者 2026-11-21 08:37 定的规则之下（2.4 的注），它恒是 `L` 自己的常量。
  - **带什么条件，看隐藏字段，不看有没有 `if`**：等式两边各带一个条件 `concept X`；哪一边的隐藏字段字面上是 `True`（全局不带 `if` 的实例、带 qualifier 的视图节点），那一边的条件当场消掉。
    体内实例的隐藏字段从不是 `True`（C 区 5.2"体内实例的宿主前提"；作者 2026-11-23 11:56 UTC）。
  - **存着"实例成立，则它的来源成立"这条蕴含时，只带实例那一个条件**【已定，作者 2026-11-21 07:32「赞同你的建议」】。
    体内实例写只沿 major 链走、右边是 `\<S>` 的子句（如 `group = \<S>`）时，命令把 `concept (实例项) ⟹ concept S` 交给类型层；它由实例的 `ambient`（4.1）接上宿主谓词到 `concept` 的蕴含得到，不给用户添义务。
    family 里交的是"后代成员成立，则被它沿用的成员成立"。两处的入口都是 `add_implication`。
    例：`dual` 是 ordered_group 体内的实例，写 `where group = \<S>`，来源是 `ordered_group.group \<S>`：
    `concept (ordered_group.dual S) ⟹ ordered_group.group (ordered_group.dual S) = ordered_group.group S`；
    family 里：`concept (sub.group G H) ⟹ group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`。
    没有这条蕴含的，两边各带各的条件：`group = t` 而 `t` 不是宿主（3.6 的 `subog`）。命令还没把蕴含交进来之前（声明进行到一半时），等式也是两个条件的。
  - 来源在声明实例时记进实例的记录；记的是来源那个节点上的一条，更深的节点由普通的同余得到（等式两边是同一个类型）。
    一步一步接得到更深的节点：`int.group` 到 `int.monoid` 再到 `int.semigroup`；某个实例在那个节点上没有来源时停在那里，如 family 里没有 `int.semigroup` 时的 `monoid.semigroup int.monoid`。
    family 在中间一层没有成员时，来源隔着两层，等式直接到那个节点（设计 2.5）。
  - 来源与实例同一个类型时（带 `if` 的只加假设的成员与它的来源）等式是 `X = s`，simp 不用它改写【作者 2026-11-30 03:22:39 UTC】；用户按名字拿它的办法见下面 `concept_selector` 的第 3 种写法。
- 祖先的 fact 经视图的规则得到：`monoid (ring.monoid int.ring)` 由 `ring int.ring` 一步得到；它的结构项被 simp 化成 `int.monoid` 之后由 `monoid int.monoid` 得到（设计 2.3）。

**凡是走 simproc 的等式都必须有对应的 fact trigger**【作者 2026-11-18「没错，任何走 simproc 的，都必须有 fact trigger 对应」】。这是一般的规矩：5.2 的 selector simproc 与它的 trigger（`concept_selector`）、节点的等式、实例的视图等于来源的等式都在内。

**`concept_selector` 的三种写法**（都是按名字拿 selector simproc 合成的等式，右边再由 selector Simpset 化简，见第 2 种）：
1. 挂在 fact 上：`h[concept_selector f]`，意思是 `[[concept_selector "f t"]]`，`t` 是从 `h` 读出的结构项。
   `f` 的位置上可以写 major parent 的视图：`int.group[concept_selector group.monoid]` 给出 `group.monoid int.group = int.monoid`
   【concept A1 定，2026-12-02，照这种写法的意思读；此前这个位置上可以写截断，作者 2026-11-21 03:27「monoid.truncate 也是一个 selector」】。
2. 把项直接写进去【已定，作者 2026-11-21 03:27「赞同新增"把项写进去"这种写法」】：`[[concept_selector "monoid.carrier (group.monoid (ring.add R))"]]`。
   它返回 selector Simpset 的 simproc 在这个项上给出的那条等式（连同它的 `concept _` 前提），写法与 `[[concept_fact "P"]]` 是同一种。结构项上没有现成的 concept fact 可挂时（`R` 是变量）用它。
   - 等式的右边再由 selector Simpset 化简，不另外假设什么，前提照留；所以要化简几步才读到值的字段也是一条等式【作者 2026-12-10 13:24:00 UTC「批准」；类型层计划第 13 节原来的一问】。
     例：`m.of G H` 整个取自 `group.sub G H`，`[[concept_selector "monoid.carrier (m.of G H)"]]` 给出 `monoid.carrier (m.of ?G ?H) = ?H`；只给 simproc 那一步时是 `… = monoid.carrier (group.monoid (group.sub ?G ?H))`。
   - 理由：Sledgehammer 的 trigger 用这种名字交等式；只交那一步时，带参数的实例上第二步从来交不出（trigger 后几轮只把选择子直接套在新出现的实例上，配不出"选择子隔着视图套在实例上"的项；实测，2026-12-10）。
     没有采用的：定义实例时存化简后的值（要改 C 区存值的地方，存下的只是那一刻的化简结果，带前提的"视图等于来源"那一步也接不上）；trigger 一步一步跟（每步一条 fact，各自过 MePo 的门槛、占名额，ATP 与 metis 还要自己接起来）。
   作者批这种写法时的例子是 `[[concept_selector "monoid.mult (monoid.truncate r)"]]`；截断没有了，例子换成上面这个。
3. 把一个实例自己写进去，拿它与同类型的来源之间的等式【concept A1 定，2026-11-22 07:28 UTC，作者把它交给 concept A1 在讨论团队之后自定】：
   `[[concept_selector "sub.comm_monoid G H"]]` 给出 `concept (sub.comm_monoid ?G ?H) ⟹ sub.comm_monoid ?G ?H = sub.monoid ?G ?H`。
   - 规定：先看 simproc 给不给；simproc 什么都不给，而这个项是一个实例、它与它的来源同一个类型时，给它与来源之间的等式；两样都没有才报错。simp 仍然不用这条等式改写。
   - 方向：成员在左，来源在右（一个来源可以有几个类型相同的成员，来源当不了名字）。作者 2026-11-21 11:38 写的是 `sub.monoid G H = sub.comm_monoid G H`，左右相反。
   - 不限于 family：靠只沿 major 链走的子句取来源的实例同样；来源的类型更靠后代时，右边是套上视图的来源。
   - 类型比来源的节点更靠后代的成员，等式在它的视图上（`group.monoid (fx.group G H) = …`）；把成员自己单独写进去没有等式，报下面那一句。
   - 没有采用的：instance 命令为这条等式另绑一个 fact 名（C 区 5.2 规定命令不另绑名字）；不给名字（用户每次要用 `C.equality` 自己证，Sledgehammer 拿不到）。
- **trigger 交给 Sledgehammer 的名字一律用第 2 种写法**（把项写进去），不用挂在 fact 上的第 1 种【作者 2026-12-10 11:03:36 UTC「赞同甲」；取代他 2026-11-17 03:14:06 UTC 批的 `int.group[concept_selector monoid.mult]` 这种名字】。
  - 理由：第 2 种对每个候选项都写得出；第 1 种要先找到一条有名字、结论正好是这个结构项的 concept fact，经视图的项还要拼 parent 规则链，证明里固定的变量的假设没有名字时写不出。代价只是名字长一些。
  - 项用 `Roundtrip_Syntax.string_of_term` 印，没有读得回来的文字时不交这条候选；attribute 读第 2、3 种写法里的项时先用 `Roundtrip_Syntax.read_term`，读不出再用系统的读法。
  - 与 `[[concept_fact "P"]]` 同一种做法，两边共用类型层的 `text_of`（在 schematic mode 下印，上下文绑定的变量改开下标）与 `read_text`；这两个函数原是 `concept_fact.ML` 的 `name_of`、`read_prop` 里的代码，挪过来时 concept B1 同意。
- simproc 在所给的项上什么都不给时的报错【已定，作者 2026-11-21 03:35「批准文案」】：`No selector equation for "monoid.mult G"`（引号里是用户写的那个项）。
- 挂在 fact 上的写法从那条 fact 里读不出结构项时的报错【concept A1 定，2026-11-22 07:17 UTC】：两行，逐字在 10.1"`concept_selector` 挂在读不出结构项的 fact 上"一条。
- 挂在 fact 上的写法里，selector 与那条 fact 的结构项类型对不上时【concept A1 定，2026-11-22 07:28 UTC】：不另设文案，也不借用 `No selector equation`，报的就是 Isabelle 自己的类型错误。
  `f t` 照 Isabelle 读一个应用那样做类型检查，所以同一个错误在两种写法下报的是同一段话。`No selector equation for "…"` 只用于类型通、但没有等式的项，如 `h[concept_selector group.sub]`。
  - 理由：作者在同类情形三次选了 Isabelle 自己的类型错误：header 的 `assumes` 类型不对的（10.1 末尾）；`CONCEPT_INSTANCE_CONTEXT_PLAN.md` 里的「此时直接复用 Isabelle 原本的报错不好吗？为什么要新造？」；整个视图由一个项给出、而项的类型与视图的类型之间没有一串 major 链视图接得上时（作者 2026-11-21 02:55；后代类型的项现在由类型那一层套上视图，设计 5.16）。
  - 随之：用户给 selector 写的类型标注算数；报错里说的类型是 concept 自己的名字（`group`、`ordered_group`）。

**与别处的关系**
- "两个结构相等"用 `C.equality`（3.3）；视图项与别的结构项一样用。
- 导入：`import_concept` 的参数是实例的路径；副本里实例的视图在有来源时化成来源；C 区 5.6 的两条（"不得插入祖先"；"common base 必须有自己的常量"）保证来源一经定下就不变。导入的其余部分照设计 2.12，归 E 区。
- 与 5.1、5.6 定义实例流程的相互作用：正在声明的实例，它的视图等于来源的等式从常量定义出来那一刻起就在 selector Simpset 里；阶段一底下的 `concept (V X)` 就是 `concept X`（设计 2.7；C 区 5.1）。

**`where` 里这些段的两种用法**（header 与 `concept_instance` 两处都照此；除了这一段的写法，`where` 的语义一处不变，`others = t` 也不变）
1. header 的 `where`，左边：从该 parent 的根出发的路径，段是字段名、该 parent 内部视图的 qualifier、或 major 链上的名字；落在叶子是单叶映射，落在整节点（含 major 链上的名字所指的那部分）展开成该节点下每个叶子的映射；右边的隐藏字段字面上是 `True` 时，节点本身另有一条等式（3.3 第 1 项）。
   右边：见 2.1（字段、在前的视图、`\<S>`；类型是左边节点的类型，或 major 链上更靠后代的类型，后一种由类型那一层套上视图）；整节点按叶子用 selector 读。视图的定义就是每个字段的值（3.3）。
2. `concept_instance … where monoid = t`（左边是只沿 major 链走的路径）：`t` 是已有实例时（`monoid = int_mult.monoid`）：从该节点起（含）不在当前 family 下新定义实例；
   实例到该节点的视图等于 `t`（`ring.monoid int.ring = int_mult.monoid`，本节前面"实例的视图等于它的来源"），祖先 fact 经它得到，这些节点的声明不再导入；
   该节点的 `q.A` 若已存在则报错【2026-11-21 作者对 concept C：`t` 正是 `q.A`、作用在这个成员自己的参数上时不报错，与不写这条子句等同，见 2.4 的注】。
   2026-11-16 起 `t` 可以是任何结构项，类型是那个节点的类型或 major 链上更靠后代的类型（后一种由类型那一层套上视图）；并推广到带参数的实例（3.6 "分开写"）。
   这样的子句只设置字段，不带 `t` 的条件【作者 2026-11-30 12:28:17 UTC「确认 super = t 仍只设置字段，不要这个变体」；此前 2026-11-21 03:35 对 concept A1：「赞同不管，super = t 照旧」】；等式带什么条件照本节前面的规矩。
   它走到的那个节点就是结果所属 concept major 链上那个 concept 的那部分。隔层给（ordered_group 上的 `monoid = t`）时中间的节点仍按常规新建。
   这是这些段剩下的唯一跨 qualifier 用途：同 family 里祖先实例已存在时，没给的字段本来就沿用（5.6）；体内实例未给字段一律报错（2.5），右边也不需要它们。

**这些段不是项**（作者 2026-11-16 定"不是项"，2026-12-09 定项的写法不变）。当初不让它作项，是怕它成为同一个结构的第二个名字：那时 ordered_group 体内的 `center` 是 `group.center \<S>`，经这一段会是 `group.center (group.truncate \<S>)`，两者相等而不是同一个项。
现在 ordered_group 体内的 `center` 就是 `group.center (ordered_group.group \<S>)`，经 major parent 的视图是唯一的写法。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 376–453 行 -->
### 3.7 类型怎样写 【照不带 record extension 的设计，`CONCEPT_NO_EXTENSION_PLAN.md` 2.1；作者 2026-11-29、2026-11-30】

这一节原来讲 row variable 与类型缩写的读法（2026-11-19、2026-11-21）。设计撤掉了 more 槽、`C_scheme` 与视图的 row variable（设计 1.2），那些规定随之没有了对象；逐条的去向在类型层计划 `CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md` 第 11 节。现在的规定只有下面五条。

1. **concept 的类型。** 每个拥有类型的 concept `C` 有一个自己的类型，名字就是 `C`，类型参数就是声明的那些：`'a group`、`('a,'b) group_hom`。没有 `C_scheme`，没有 more 槽，没有 row variable。
   拥有类型的是：存新叶子的 concept、没有 major parent 的 concept、写了 `(no_type_reuse)` 的 concept（2.1）。
   refinement 是不拥有类型、与 major parent 共用类型的 concept（不写 `(no_type_reuse)` 时，就是有 major parent、不存新叶子的 concept）【`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节第 6 条】。
   它的名字是它 major parent 的类型的缩写：`'a comm_group` 就是 `'a group`。以代入了类型的 concept 作 major parent 而不加叶子、也不写 `(no_type_reuse)` 的（`natm = "nat monoid" + assumes …`）同样是 refinement。
   - 任何位置都可以写它，意思都一样。`lemma fixes G :: "'a group"` 说的是所有的群；有序群要用在群的 lemma 上，就经它的视图 `ordered_group.group O`（读取时怎样补上视图归 D 区，设计 5.4）。
   - 类型照本名打印，没有打印规则（3.4 末尾）。
   - hom 的层级不靠代入 row variable 搭：每一层有自己的类型，自己声明视图并映射到上一层（设计 2.9）。
2. **`_`。** concept 这一层不为 `_` 加任何规则；用户自己明写 `_` 时是 Isabelle 原来的行为【已定，作者 2026-11-21 02:45 UTC「很好。这些相关的也全部移动到 TAT 层面」】。
   为 `obtain`、`define` 改 Pure 的那处改动连同它的报错文案已撤掉【作者同日「确认撤掉obtain、define 那处 Pure 的改动和它的报错文案」】；`consts`、`datatype`、`typedef`、`record` 对 `_` 的报错不改。
3. **header 里的 parent。**
   - **每个 `+` 项指的是哪个 concept，按用户写的类型名认，不按展开之后的类型认**【实现；评审 `wf_cdfbbd33-fa9` 的修改意见，2026-11-21】。
     命令读类型时不展开类型缩写（`Proof_Context.read_typ_abbrev`，record 包读 parent 也是这样）；写出来的最外层类型构造子是某个 concept 的名字时，这一项说的就是那个 concept。
     例：`"'a comm_group"` 说的是 `comm_group`，不是 `group`，尽管两者展开之后是同一个类型。展开之后再认就只认得出拥有这个类型的 `group`，交换律丢了。
     后果：用户自己起的 `type_synonym` 在 header 里不指任何 concept，和 record 不接受 synonym 作 parent 一样；写在 major parent 处报错，写在带名字的项上按 2.1 读作普通字段。
   - major parent 写它的类型，与 record 的 parent 写法相同：`concept 'a group = "'a monoid" + …`。类型那一层为它定义视图 `group.monoid :: 'a group ⇒ 'a monoid`（类型层计划第 3 节）。
   - major parent 处写了不是 concept 类型的类型（包括用户自己的 `type_synonym`）报错【已定，作者 2026-11-21 07:22「赞同」；concept A1 提的】，文案在 10.1。
   - 视图（带名字的 parent）写它的类型：`ord: "'a order"`。
4. **`concept_instance`。** 目标处写 concept 连同它的类型参数。`for` 子句、`if K: "…"` 里的类型照写的读。
   `for` 变量不写类型时照 Isabelle 原来的行为推断【已定，作者 2026-11-21 02:55「赞同 for 变量不写类型时照 Isabelle 原来的行为」】；现在由 C 区的命令连同 `where` 的各条一起推断（设计 2.7）。`where` 里没有 `more = …`。
   节点由一个项整个给出时项的类型可以是什么、`名字: "t"` 的结果类型，在类型层计划 6.2。
5. **TAT。** concept 的设计里原则上不做取巧的检查，这类检查挪到 TAT 的接口层【已定，作者 2026-11-21 02:45 UTC「原则上我们不再在 concept 的系统设计上做 hack，而是把类似的检查移到 TAT 上」】。
   此前要 TAT 做的"哪些位置必须写全""恰好这个结构还是任意扩展"与类型的 JSON schema 里的 `extension` 没有了对象；`CONCEPT_TAT_NOTES.md` 第 11 条随设计第 7 节改。

---

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 454–492 行 -->
## 4. `_constraint` 与相等

### 4.1 `_constraint` 【已定】

**谓词 `concept` 与隐藏字段**【设计 2.1、2.5、5.1；作者 2026-11-30 02:17:52 UTC「赞同沿用整个结构的隐藏字段」、02:22:37 UTC「赞同不留，class 叫 concept，谓词沿用 concept」】：
每个结构有一个隐藏的 `bool` 字段（下文仍叫它 `_constraint`），存在这个结构自己的类型里；没有共同的 base 类型。读它的是谓词 `concept`，不另设叫 `_constraint` 的常量
（作者 2026-11-17：「那么 concept 谓词本身就是对所隐藏的 _constraint 的 selector 对吗？于是我们真的不需要 _constraint 常量，也不需要写冗长的 Rep 表达式对吗？」，我答是）。
`concept :: 'a ⇒ bool` 是 type class `concept` 唯一的操作；每个 concept 的类型由 `concept` 命令做成这个 class 的实例，在这个类型上 `concept` 定义为读它的隐藏字段（类型层计划 2.3）。
此前的做法是所有 concept 共同继承一个 base concept `concept`、类型缩写 `'e concept_scheme`（作者 2026-11-17）；base 的类型不留之后不再这样做。
`concept` 同时是命令关键字与 class 的名字：项和类型里照写 `concept`、`'a::concept`；外层语法里要这个 class 的名字的地方加引号（`instantiation … :: (type) "concept"`；探针 `concept_no_extension_2026-11-29/probe/Class_Name_Probe.thy`）。
- 每个 concept 谓词都要求 `concept S`，即要求这个字段为真（2.2）：没有 major parent 的 concept 的谓词以 `concept S` 开头；有 major parent 的经 `P (C.P S)` 要求它，major 链的视图不动隐藏字段，`concept (C.P S) = concept S`。
- 判断一个类型是不是 concept 的类型：看它是不是 sort `concept`。对一切 concept 类型说话的 lemma 写 `'s::concept`。"这个类型构造子归哪个 concept"是类型那一层的一次查表（类型层计划第 5 节）。
- 由此消除了评审 A2 指出的三个问题：声明叫 `_constraint` 的常量会触发 "Legacy feature! Bad name binding"（`binding.ML:199-201`）；root 的 `C_def` 里会出现读不回去的项；用户展开定义式时卡在这一项上。第三个问题对视图项当时其实没有消除（A 区复审 R3）：展开 `order_def` 后留下的 `concept (ordered_group.ord t)`，在上下文里没有 `ordered_group t` 时没有任何用户够得着的办法证；2026-11-17 作者定在声明视图时往 intro table 登记不带前提的 `concept (C.q ?c)`（7.3），由 `concept_fact` 关掉。
- `concept` 在每个类型上的定义式封掉（作者 2026-11-17「赞同把 concept_def 封掉」；那时只有一条，现在每个类型一条，同样封，类型层计划 2.3）。
- `concept` 不作 dot 字段，不进 static notation table 的名字类 key，从一个 concept 到它的那条蕴含不起名（作者 2026-11-17 逐条赞同；这条蕴含现在是 `concept_entailment` 里每个 concept 到谓词 `concept` 的那一条 entailment）；`concept \<S>` 经后备 attribute `[[concept_fact "concept \<S>"]]` 交给 Sledgehammer（7.1 `name_of` 一条；作者 2026-11-18 在 B 区会话里批准，并令转给本会话改）。
- 不能以 `concept` 为目标定义实例：`concept` 不再是一个有类型的 concept，`concept_instance x: concept` 取消（设计 2.1、5.1；此前允许，作者 2026-11-17「虽然毫无意义但是也无坏处呀」）。
- `concept t` 的等式（全局实例与视图 `= True`，带参数实例 `= ⟨if 合取⟩`）只在定义该实例或视图时由命令自己的证明用（义务里由它在上下文里记下 `concept X`，5.1、5.6；iff 与 destruction lemma；视图的 intro rule；视图那条另得出 intro table 里不带前提的 fact `concept (C.q ?c)`（2026-12-09 起这条 fact 叫 `C.q.concept`，2.2），7.3，复审 R3），不放进任何 simpset、不起名，保存在每个实例的内部 ML 记录里以备将来使用（作者 2026-11-17「建议还是把 `concept instance = ...` 的化简式留在内部的对每个 concept instance 的 ML 记录里，万一未来要用」）。不给用户绑结论为 `concept X` 的 lemma，要时由 `concept_fact` 推出（作者「赞同维持现状」）。
  major 链的视图上的那一条 `concept (C.P t) = concept t` 不属于这一类：它不读存着的值，在 selector Simpset 里，朝右改写（类型层计划第 4、8 节）。

这个字段里填什么（即 `concept t` 等于什么）：

- 全局实例的常量：`True`，`concept int.group = True`。
- 带参数的实例：`if` 子句的合取（含参数的 concept fact），如 `concept (group.sub G H) = (group G ∧ closed ∧ one_in ∧ inv_closed ∧ subset)`。
- 带 qualifier 的视图重建的节点：`True`，`concept (ordered_group.ord S) = True`。major parent 的视图不重建，隐藏字段就是整个结构的：`concept (ordered_group.group S) = concept S`。
- 体内实例【2026-11-23 加；concept C 定，C 区文件 5.2"体内实例的宿主前提"；作者 11:56 UTC 对 concept A1 接受了它偏离此前原话的三处】：
  存的是**实例的前提表**各条的合取，只有一条时就是那一条。这张表是用户写的各条条件照书写的先后（`名字: "项"` 带的各条在前，然后各条 `if`）；
  用户写的条件推不出宿主谓词 `C \<S>` 时，最前面加上它，推得出时不加。没有条件的体内实例存的就是宿主谓词。
  上一行 `group.sub` 的例子属于推不出的情形（它的条件都不是 concept fact），所以最前面有 `group G`。
  推得出的例子：`normal`（`where subgroup: "sub N" if conj: …`），存 `concept (group.normal G N) = (group (group.sub G N) ∧ (∀x h. …))`，没有 `group G`。
  裸名上的 iff、intro table 里实例自己的规则、xOF 的位置，都照同一张表（下面各条）。

效果：每个带参数实例的 intro rule 成为 iff，`group (group.sub G H) ⟷ group G ∧ closed ∧ …`。
- **2026-11-21：destruction lemma 的前提写成 `concept (实例项)`，每个实例另存一条 `concept (实例项) ⟹ D (实例项)`**【已定，作者 2026-11-21 03:34 UTC 对 concept B，concept A1 在它的会话转录里核过；全文在 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.5】。
  作者原话：「我认为根本上在于 group.sub.closed 等最初导出时就应该写成 `concept (G.sub H) ⟹ closed 那条条件`」「当然 `concept (G.sub H) ⟹ group (G.sub H)` 这种 rules 也可以存起来」。
  存的那条定理叫 `实例名.of_concept`，如 `group.sub.of_concept`，自己不进 intro table（作者 2026-11-21 08:27 对 concept B：「建议 group.sub.of_concept」「实例存着的那条定理按你建议来」；机制在 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.5）。
  - 下面两条里的 `group.sub.closed: group (group.sub ?G ?H) ⟹ closed`、`group.sub.ambient : group (group.sub ?G ?H) ⟹ group ?G` 现在是
    `group.sub.closed: concept (group.sub ?G ?H) ⟹ closed`、`group.sub.ambient : concept (group.sub ?G ?H) ⟹ group ?G`。
    起因：手上只有这个子结构的幺半群那部分的 fact 时（现在写作 `monoid (group.monoid (G.sub H))`），按 group 陈述的引理用不上；每个 concept 都蕴含 `concept`，major 链的视图又不动隐藏字段，所以写成 `concept (…)` 之后手上是哪个 concept 的 fact 都拆得动。
  - `concept (group.sub ?G ?H) ⟹ group (group.sub ?G ?H)`（`D` 是声明实例时写的 concept）由 `concept_instance` 命令在证明结束时做出来（隐藏字段的等式给出各条 `if`，再接实例自己的规则），
    命令做出之后把它连同各条 destruction lemma 交给 `Concept_Package.add_instance_facts` 存下，按实例常量的名字取（`Concept_Package.instance_facts`）；
    类型层自己做不出它，因为它没有关于谓词 `D` 的事实。它的名字是 `实例名.of_concept`（见上）。结论进 intro table 时据它补强（设计 2.5：补强穿过 major 链的视图；机制归 B 区）。
    【2026-11-24 改：此前这里写的是"存进类型层的实例记录"（concept A1 2026-11-21 说的）。concept C 2026-11-24 问存放处，建议仍放类型层的实例记录；
    concept A1 定为放 `Concept_Package`：类型层不认识 `concept` 之外的谓词，`ambient` 与 `of_concept` 是谓词层的定理、类型层自己不用，而 `Concept_Package` 本来就按 concept 存谓词层的规则。
    作者 2026-11-24 08:05 UTC 对这一件：「交给你自决了」。代码在 `contrib/concept` 的 `5eef770`：
    `type instance_facts = {destructions: (string * thm) list, of_concept: thm}`，`destructions` 里 `ambient` 第一（有的话）、其余照声明的先后，名字是各条条件的名字。】
  - 实例上下文里真正假设的是 `concept (\<S>.sub H)`，名字 `sub_axioms` 绑的是由它推出的 `group (\<S>.sub H)`（作者 2026-11-21 05:35 对 concept B；`CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 5 节），
    所以块里证的 lemma 导出后前提是 `concept (group.sub ?S ?H)`，与 destruction lemma 一致。
  - xOF 随之一般化（作者 2026-11-21 05:09、05:22 对 concept B；填的那一步是 `concept_package.ML` 的 `fill_concept_premise`，xOF（`rule_attributes.ML`）经 Pure 的 `Concept.Fill_Premise` 调它，2.6）：前提的头是 concept 谓词 `D`、给的 fact 的头是另一个 concept 谓词 `C`、`concept_entailment` 说 `C` 蕴含 `D` 时，
    先把 fact 变成 `D t` 再照常填，如 `group.sub.closed[xOF s]`，`s` 是 `group (G.sub H)` 或 `comm_group (G.sub H)` 都行。
    "`C` 蕴含 `D`"沿 parent 边读（设计 2.3）：同一个类型里沿 `concept_entailment`；跨类型时结构项外面那串视图由类型那一层的函数给，谓词沿登记在视图上的规则走，
    如 `monoid.assoc[xOF g]`、`g: group G`，填进去的是 `?S := group.monoid G`。填 `concept (…)` 前提时用 `concept (V t) ≡ concept t` 把结构项头上的 major 链视图全部去掉，再不改写地匹配：
    手上是 `monoid (group.monoid (G.sub H))` 时照样填得上 `concept (group.sub ?G ?H)`。
    前提的参数是变量（`concept ?S`）时去到变量的类型为止：是 sort `concept` 的类型变量时全部去掉（`?S := t`），是某个 concept 的类型时，填进去的是结构外面套上从它的类型到那个类型的那串视图（设计 2.3）。
    只走"后代填祖先"这一个方向（「确认只走"后代填祖先"这一个方向」）；前提的谓词是变量时照 OF 原样合一（「确认前提的谓词是变量（?C ?G）时照 OF 原样合一」）。
- `if` 子句**必须命名**，由语法拦下、报"Bad syntax"（10.1，作者 2026-11-16 定并进 Bad syntax）【已定，作者 2026-11-12】；重名报 10.1 那句"The name … is already used by another assumption"；每条生成一条 destruction lemma，名字是实例 qualifier 加子句名：`group.sub.closed: group (group.sub ?G ?H) ⟹ closed`，全局带参数实例同理 `sub.group.closed`。
- 隐含的宿主前提也绑：`group.sub.ambient : group (group.sub ?G ?H) ⟹ group ?G`，名字始终是 **`ambient`**【已定，作者 2026-11-14；数学里子结构所在的结构叫 ambient，OOP 的 receiver/enclosing instance 是同一概念，`outer` 与分册第 2 节的文本"外层/内层"打架、不用】；`ambient` 因此是 `if` 子句的保留名，用户写 `if ambient: …` 报 10.1 那句。`implications` 不再是保留名：2026-11-23 起没有东西绑这个名字（本文件"assumption destruction 一个名字都不绑"那一条的决定）；一个实例保留的名字就是它绑的那几个，清单在 C 区的计划里。
  `rewrites` 也是保留名（2026-11-21）：一个实例的 `rewrites` 等式另绑成一个 fact `rewrites`（`int.group.rewrites`、体内 `group.sub.rewrites`），全文在 E 区文件 5.3。
  化完之后两边相同的等式发 warning 并忽略，不在这个 fact 里；全都被忽略时不绑这个名字【设计 5.12；作者 2026-11-30 10:44:45 UTC；归 C 区】。
  作者 2026-11-21 02:17 UTC 对 concept maintain：「赞同rewrites 作保留名，用户起同名时报错」（concept A1 在它的会话转录里核过）。
  `rewrites` 是关键字，用户要加引号才写得出 `if "rewrites": …`（concept maintain 在 stock Isabelle2026 上测的）。
  【2026-11-23（C 区文件 5.2"体内实例的宿主前提"）：`ambient` 在体内实例上永远有，名字与陈述不变（`concept (C.x ?S ?a) ⟹ C ?S`），在各条 destruction lemma 里排第一。
  宿主谓词在实例的前提表里时，它是隐藏字段等式的一个投影（与此前相同）；不在表里时，先由隐藏字段等式取出用户写的各条条件，再接判断交回的那条定理 `w₁ ⟹ … ⟹ wₙ ⟹ C ?S`。
  `实例名.of_concept` 的陈述不变；它的做法是把证出的 `D X` 的每条前提经陈述它的那条 destruction lemma 换成 `concept X`（`C ?S` 经 `ambient`）。】
- 这批 destruction lemma 按 `concept_instance` 命令定义出的常量的名字索引，是 assumption destruction（分册第 2 节）的全部规则来源；视图没有 destruction lemma。
- 5.2 的糖 `if G : "'a group"`（`'a group` 是群自己的类型，说的是所有的群，3.7）展开成带名子句 `if G: "group G"`，destruction lemma 叫 `sub.group.G`；用户自己写了同名子句报重名【已定，作者 2026-11-12】。
- **iff 绑定到实例的裸名上**【已定，作者 2026-11-16「我建议只绑 group.sub…把 iff 绑到 group.sub，不再绑 group.sub.iff」】：`thm group.sub` 是 `group (group.sub ?G ?H) ⟷ group ?G ∧ (∀x y. x ∈ ?H ⟶ y ∈ ?H ⟶ x * y ∈ ?H) ∧ … ∧ ?H ⊆ carrier`。
  - 右边是宿主前提加各条 `if` 子句按声明顺序的合取，子句里的 `⋀`、`⟹` 写成 `∀`、`⟶`，也就是本节 `_constraint` 存的内容（这个形式作者 2026-11-16 确认：「确认实例 iff 的确切形式」）。
    【2026-11-23 改：右边是实例的前提表各条的合取（本节"这个字段里填什么"的"体内实例"一行），所以"宿主前提"那一项只在用户写的条件推不出它时才有。
    例 `normal`：`group (group.normal ?G ?N) ⟷ group (group.sub ?G ?N) ∧ (∀x h. …)`，手写时是 `group.normal[xOF s c]`（此前是 `[xOF g s c]`）。
    这偏离 2026-11-16 确认的形状里"宿主前提"那一项，作者 2026-11-23 11:56 UTC：「1. 接受」；xOF 少一个位置：「3. 接受」。
    保留的：声明的先后、`∀`/`⟶` 的写法、"也就是本节 `_constraint` 存的内容"、不挂 attribute、绑在裸名上。
    同一段声明在内容不同的 theory 里可以判出不同的结果（判断用的是声明那一刻 theory 里登记着的规则），两种都正确；是哪一种看 `thm C.x`。
    xOF 的位置照存下的这张表：用户写的某条条件本身是合取时，不能按 `∧` 拆 iff（那样位置比表里的条数多）。
    `rule_attributes.ML` 看不到 session `Concept`，条数经 Pure 的钩子 `Concept.Iff_Premise_Count` 取（公共文件第 9 节，2026-12-09 定）；还没有写。】
  - 只有带前提的实例有（体内实例、全局带 `if` 的实例）；没有前提的实例裸名上仍是原子 fact。
  - **不挂任何 attribute**（作者「不挂 [simp]，iff 不挂任何 attribute」）：挂 `[simp]` 会把假设里的 `group (G.sub H)` 改写成合取，而 assumption destruction 与 intro table 都靠这个形状
    （此前这里还列着 notation 的来源；现在 concept fact 不是 notation 的来源，`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 第 1 节）。
  - 不另绑 `.iff`，`iff` 因此不是保留名。细则见 5.2。日常仍用 destruction lemma。
- `_constraint` 的 selector 就是谓词 `concept`（本节开头），不作 dot 字段、定义式封掉。`_constraint` 不拆分（5.2）。
- 代码生成（concept record 会话 2026-11-11 实测，测的是带 record extension 的表示；现在的存法没有重测，原因没有变）：带参数实例把条件存成数据，生成代码严格求值，条件含对无限 carrier 的量词时构造值即抛 `Match`，全局实例不受影响。
- **带参数实例不给 code equation**【已定，作者 2026-11-16「赞同你的建议」】：`if` 条件是证明时要尽的义务，不是运行时要做的检查，存成数据是为了证明；而且体内实例的条件里有宿主的 `group G`，要算它谓词本身就得可执行（我的推断，未实测）。
  - 不给的后果：代码生成器在生成时就报没有 code equation，是静态、明确的错误；字段等式照样由 selector simproc 给出（5.2），证明不受影响；全局实例照样可算。
  - 以后若要让它可算，可试把它也声明为 code generator 的构造子、以字段等式作 code equation，使条件只在取 `_constraint` 时才算（未验证，现在不做）。

### 4.2 相等 【已定】

`C x ⟹ C y ⟹ (除 `_constraint` 外全部字段相等) ⟹ x = y`，可证（两个为真的命题相等）。绑定为 `C.equality`，挂 `[intro?]`，前提里没有 `more`；形状与例子见 3.3 第 2 条（作者 2026-11-17、2026-11-30）。自实现表示下（3.4）：typedef 自动登记的 `Abs_cases`、`Abs_induct` 用 `Induct.cases_del`、`induct_del` 撤掉，构造子与 `Abs`、`Rep` 解析不到（已定，作者在 concept record 那边批的：`CONCEPT_OWN_TYPE_PLAN.md` 0.1 第 9、10 条）；record 包的 `equality`、`cases`、`induct` 不再存在。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1480–1490 行 -->
## 8. 对 record 包的要求与封锁

本节的标题是用 record 包那时起的；concept 的类型现在由类型那一层用 typedef 自己实现（3.4），没有截断与 extension。

- 【已定】封死清单：构造子、`make`、`fields`、全部 `<field>_update`，以及 `(| … |)` 和 `(| := |)` 两种 notation，对 concept 的类型一律对用户封死（带具体字段内容的值只有两个来源：`concept_instance` 定义的常量及其应用、`concept` 命令定义的视图，第 1 节）。
  清单里原有的 `extend` 与 `truncate` 随 extension 没有了对象。`_constraint` 的 selector 就是谓词 `concept`（4.1），不作 dot 字段，定义式封掉。
- 【已定】selector 的 concept 名限定强制：自实现表示下带名字的叶子声明为常量 `C.f`，`Sign.qualified_path true`（3.4）；不再碰 `record.ML:2062`。6.5 里"record 自己的 selector 由 record 包登记到 dot_syntax"不再成立，带名字的叶子由类型那一层在声明时登记到 dot_syntax 的字段登记表（2026-11-16 起，第 9 节）；谓词 `concept` 不登记（作者 2026-11-17，4.1）。
  一个字段只登记在拥有它的那个 concept 的类型上；后代的结构上写点号要按类型沿 major 链去找（设计 2.10，归 D 区）。
- 【2026-11-11】表示改为 typedef 自实现（3.4），本节的"要求"变成对那套实现的要求：构造子、update、make、`(| |)` 这个 notation 根本不生成；`Abs`、`Rep`、typedef 的全部 fact、每个 concept 的 constructor、`concept` 在每个类型上的定义式以受限 binding（`Binding.restricted`，新 scope）彻底解析不到（代价：打印成 `??.` 开头的全名，作者已接受；2026-11-16 起实例常量与视图常量的定义式也封掉，正常使用中不再因展开定义式而看到它，第 9 节）；typedef 自动登记的 `Abs_cases`、`Abs_induct` 用 `Induct.cases_del`、`induct_del` 撤掉（已定，`CONCEPT_OWN_TYPE_PLAN.md` 0.1 第 10 条）；record 包的 equality 和 Ctr_Sugar 都不涉及 concept 类型，5.3 case 分解里"因 `hide_const` 自动排除"的理由改为"concept 类型从不登记到 Ctr_Sugar"。另：不做代码生成设置时 quickcheck 对 concept 变量不可用（缺 `full_exhaustive` 实例），nitpick 正常；实例的代码生成已定：全局实例给 code equation，带参数的实例不给（4.1，2026-11-16）。
  quickcheck 不可用（目标里有 concept 类型的变量时报 `No type arity … :: full_exhaustive`）是代价，作者 2026-12-12 09:12:14 UTC 在 B3 的会话里签收（B3 第 5 组第 3 条）。
- 【已定，作者 2026-11-14；2026-11-16 改】封死清单上的东西（构造子、`Abs`、`Rep` 等）在 typedef 自实现下由类型那一层以 `Binding.restricted` 让它们解析不到，不加 term check。系统自己在 ML 里构造不受影响。

---

## 10. 用户可见文案（本文件只收 A 区的）

### 10.1 已定

对所有文案都适用的两条规则（例句里印出的类型、句末不带句号）在 `CONCEPT_PLAN_INDEX.md` 第 10 节。notation 解析的文案在 D 区文件，`concept_fact` 的在 B 区文件，实例专有的三条（实例的 `where` 路径找不到字段、实例没给全字段、在 family 里插入祖先）与字段值不一致那一句在 C 区文件。`⌂` 表示附位置（`Position.here`）。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1628–1645 行 -->
2026-11-11/12 批准的三条里现在还有两条，逐字（引号里填实际名字）：

```
The parent type "'a list" of concept "foo" must be a concept type, such as "'a group"
```

（major parent 处写的不是 concept 的类型名时报，用户自己的 `type_synonym` 在内；3.7 第 3 条。
作者批的原句是 `The parent type "('a, 'm) group_scheme" of concept ordered_group must be a concept type without "_scheme", such as "'a group"`，它还管"写成 `C_scheme`"的情形；
`C_scheme` 没有了，句子里说 `_scheme` 的半句去掉，concept 的名字照公共文件第 10 节加上双引号【concept A1 拟，2026-12-02；已批，作者 2026-12-03 08:33:57 UTC 对 concept A1："> 两句还没批、但代码已经在印的 ／ 都批准"】。）

```
The name "ambient" is reserved and cannot be used as the name of an assumption
```

（`implications` 不再保留：没有东西绑它了（2026-11-23 的决定，见上面"隐含的宿主前提也绑"那一条）。`rewrites` 保留（4.1，2026-11-21）：`if` 子句叫 `rewrites` 时用同一句换名字；
`rewrites` 等式叫这个名字时用 `The name "rewrites" is reserved and cannot be used as the name of a rewrite equation`；
两句作者 2026-11-21 02:38 UTC 都批了（对 concept maintain：「1. 批准」「2. 批准」，concept A1 在它的会话转录里核过），逐字记在 E 区文件 10.1。2026-11-16：句末 "an if clause" 改为 "an assumption"，作者「赞同10.1 保留名那句里的 "if clause" 改成 "assumption"」，与 A11 那句的叫法一致。）

第三条 `Illegal concept name "ring_scheme": names ending with "_scheme" are reserved for the scheme types of concepts` 去掉，以 `_scheme` 结尾的 concept 名不再拒绝：这条检查是由 `C_scheme` 推出的（旧类型层计划 3.4「`C_scheme`【已定】：普通类型缩写。因此 concept 名不许以 `_scheme` 结尾」），随 `C_scheme` 作废（设计第 1 节第 2 项，作者确认；类型层计划第 11 节）。

用词规则【已定，作者 2026-11-11】：面向用户的文字不出现 view、mapping 这类内部词，带 qualifier 的 parent 对用户就是一个带 component 的 record，`where x = t` 说成"给出 parent 的某个 component"。
面向用户的文字里，计划中文说的"字段"一律叫 `component`，不叫 `field`【已定，作者 2026-12-06 约 02:00 UTC：「我在 TAT 中的设计已把 field 统一命名为了 component 请统一改」；
随后「确认 把 field 统一改成 component，只改单词」】。本节各句已照改，代码与测试也已照改（`contrib/concept` `a15ae59`），别的区各自列它们的句子报作者。

下面第一条说的"上面这句"，指 D 区文件第 10 节里"体内 definition 的名字与本 concept 的 static notation table 里已有的标识符重合"那一条的文案（`The name "double" is already bound to monoid.double in concept monoid` 等三行）。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1734–1799 行 -->
**header 里的字段名、parent 的 qualifier 也不许与 major chain 继承来的名字重合**，用上面这句（带中间那句）【已定，作者 2026-11-18「赞同你的建议」；原型代码评审 `wf_0f8cd71e-123` 的意见】。继承来的名字指 major chain 上所有祖先的字段和带名字的 parent。例：`concept 'a foo = "'a group" + carrier :: "'a set"` 报三行：
`The name "carrier" is already bound to "monoid.carrier" in concept "monoid"` ／ `Concept "foo" inherits this name and cannot define it again` ／ `Please use a different name`（名字的双引号 2026-12-02 补，见 10.1 末尾的清单；句首的 "Please" 作者 2026-12-05 05:43:42 UTC 批）。此前代码只查 header 各项之间的重名（3.11 第 8 句）：与继承名重名时，有的报 Isabelle 内部的 "Duplicate fixed variable(s)"，有的被接受，但路径解析和读右边对同一个名字指谁不一致。实现上两处共用一张名字表。

【2026-11-23 12:11 UTC 作者再次确认这一条：「赞同 A 区照旧不许同名」「字段不能放开」。
起因：他 2026-11-22 在 concept C 的会话里定了"常量覆盖必须接受"，说的是体内的 definition；concept C 的讨论小组把"header 的字段也可以与祖先的同名"推成它的一个后果，
D 区文件 6.10 的 (6) 一度照此写了"三行文案撤掉，连同它在 header 字段上的用法"（`concept_package.ML` 第五次评审指出两份计划对不上）。concept D 确认那半句不是作者的话，已收回。
所以：常量覆盖只管体内的 definition 与体内实例的名字，并且现在只有拥有自己类型的 concept 可以做（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 6.1 末段）；
header 的字段名与带名字的项的名字照本条查，三行的那句照旧用。】

**A 区的报错文案【已定，作者 2026-11-16，逐字】**。引号里的名字、项、类型填实际的；`⌂` 同上。

**语法错误一律报 "Bad syntax"，并给出正确写法的例子**（作者「我建议类似这种情况直接统一报错：Bad Syntax, 然后把正确的语法实例给出来」；首句措辞作者定；例子里一律印真实的条件，作者「必须的」；末尾提示保留，作者「留吧，挺好的」）。实现：在命令的解析器外面包一层，解析失败时换成这段文字；`⌂` 指向读不下去的那个最小结构的第一个词，或能读的部分结束之后的那个词
（例：无名的 `assumes "x = x"` 指向那个命题；位置由测试按行号钉着；理由在 2.6"语法"末条；2026-12-06 代码评审 R2-1）。`where` 跟在不带名字的 parent 后面、无名的 `if` 子句、无名的 header `assumes` 都由语法拦下，归这一句（作者「A2、A10、A13 都并进 "Bad syntax"」）。**2026-11-17 加两种**（A 区评审 A9.1，作者「A9.1 赞同你的建议」）：带名字但类型不是 concept 的项（字段）后面跟了 `where`；带 qualifier 的 parent 后面跟了 mixfix。这两种要读完类型才看得出是字段还是 parent，所以不是解析器拦下的，而是读完类型后由命令报同一句，`⌂` 指向那个 `where` 或那个 mixfix（位置是我定的实现细节）。parent 不接受 mixfix，要符号就在体内用 `notation`（2.1）。

**2026-11-23 放宽"一律"**【已定，作者 08:18 UTC「按你建议来」，答的是 concept A1 报的代码评审 `review_concept_package_1` 的 K5，裁判与 concept A1 的建议相同】：
- 报 `Bad syntax` 的是 concept 命令自己的语法出的错：`=`、项与项之间的 `+`、名字后面的 `:` 与 `::`、`where` 与它的各条、`assumes` 与 `and`、假设的名字等。
- Isabelle 自己的子语法内部出的错保留 Isabelle 自己的报错：mixfix 标注、类型参数里的 sort、attribute 的参数、`(is …)`。
  理由：那些报错指得出错在子语法里的哪一处；换成 `Bad syntax` 加一个 concept 的例子，用户反而看不出错在哪里。
- `and` 之后少了名字的假设属于前一种，报 `Bad syntax`（K5 本身：此前只有第一条假设少名字时报 `Bad syntax`，后面的报 `Outer syntax error`）。

```
Bad syntax⌂. The correct syntax of concept is:
  concept 'a ordered_group = "'a group"
    + ord: "'a order" where carrier = carrier
    + norm :: "'a ⇒ real"
    + assumes mono: "x ⊑⇘ord⇙ y ⟹ x * z ⊑⇘ord⇙ y * z"
The parent has no name; every component and every assumption has one
```

【2026-11-23 11:11 UTC 作者「#1 批准」：末行随"parent 只指第一个不带名字的那一项、带名字的项都叫字段"的用词改成上面这样
（公共文件术语表前"parent 与字段（field）两个词的分工"）。此前是 `The first parent has no name; every later parent and every assumption has one`。】

```
Bad syntax⌂. The correct syntax of concept_instance is:
  concept_instance int: group where carrier = "UNIV"  mult = "(+)"  one = "0"  inv = "uminus"
  concept_instance (in group) sub: group
    where carrier = H  mult = mult  one = one  inv = inv
    if closed: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H" and one_in: "𝟭 ∈ H"
    for H :: "'a set"
Every if clause has a name
```

`import_concept`、`concept_family` 和两个 `print_…` 命令同样格式，各给一行例子（例子由我拟，格式同上）。

header `where` 左边的路径找不到字段（A3，作者改定的措辞）：

【2026-11-23 11:06 UTC 作者「批准 #2」：这一句头上的 `The parent` 改成说字段的那个词（今天是 `The component`），随"带名字的项都叫字段"的用词。下面各例都已照改；
实例的 `where` 用的是同一个函数，所以实例里带路径的那一句同样以 `The component` 开头（C 区文件第 10 节的例句由 concept C 改）。】

```
The component ord: "'a order" of concept "og" has no component named "foo"⌂
Its components are "carrier", "le"
```

（本节凡是印字段、concept、实例名字的地方，2026-12-02 起名字都在双引号里；哪几句补了引号，列在 10.1 末尾的清单里，等作者过目。）

第二行的清单怎么列【已定，作者 2026-11-17「赞同 清单只列真正的字段，super 单独用半句说明它指什么」；末尾的半句 2026-12-09 12:09:00 UTC 改定「第一句文案批准」（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节）】：
只列真正的字段，即这个 parent 的字段（含它从 major chain 继承来的）和它自己的带名字的 parent 的名字。major 链上的名字不进清单，因为它只是其中几个字段的合称（`g: "'a group"` 上的 `monoid` 就是 `carrier`、`mult`、`one` 那一部分），并排列出来会被读成另一个字段。
清单只有一个字段时第二行用单数 `Its component is "carrier"`（作者 2026-11-18「好」，单复数按个数算）。parent 的 concept 有 major parent 时，清单后面加半句，说它的 base 叫什么（直接的 major parent 的名字）：

```
The component g: "'a group" of concept "X" has no component named "foo"⌂
Its components are "carrier", "mult", "one", "inv"; its base is named "monoid"
```

单数时是 `Its component is "carrier"; its base is named "carrier_struct"`。
parent 的 concept 没有 major parent 时没有这半句。用户写了 `super`（它不再是路径段，3.5），或在没有 major parent 的 concept 的节点上写了一个 concept 的名字，就是同一句、名字填用户写的那个，不单设文案（作者 2026-11-17「我认为第二点可以这样定了」，3.5）：

```
The component ord: "'a order" of concept "og" has no component named "super"⌂
Its components are "carrier", "le"
```

`concept_instance int: monoid where super = …` 是同一种情形，用下面实例的那一句。

**结构一个字段都没有时**【已定，作者 2026-11-18「赞同你的建议」】：第二行写 `It has no components`；这个结构的 concept 有 major parent 时照上面加半句，写 `It has no components; its base is named "foo"`。header 与实例相同。
作者批这一条时的例子是以 base concept `concept` 为目标的实例（`The concept "concept" has no component named "foo"⌂` ／ `It has no components`）。
`concept` 不再能作实例的目标（4.1），而 header 的 `=` 后面不能直接写 `assumes`（2.6），现在找不到一个字段都没有的 concept；这一句留着，等有这样的 concept 时再举例。

**路径不止一层时**【已定，作者 2026-11-18「按你建议来」】：`The component ` 后面写走到出错那个结构为止的完整路径，冒号后面是那个结构的类型，第二行列的是同一个结构的字段，所以两行永远说同一个结构。例：`v: "'a ordered_group" where ord.foo = …` 报

```
The component v.ord: "'a order" of concept "X" has no component named "foo"⌂
Its components are "carrier", "le"
```

`v: "'a group" where monoid.foo = …` 报 `The component v.monoid: "'a monoid" of concept "X" has no component named "foo"⌂`，第二行列 monoid 的字段。路径只有一段时就是上面已批的例句；实例里同样（下面实例的那一句：路径第一段就找不到时是 `The concept "group" has no component named "foo"⌂`，C 区文件第 10 节）。

（实例的 `where` 左边路径找不到字段、实例没给全字段、在 family 里插入祖先这三条文案，在冻结主计划里排在这里，现在在 C 区文件第 10 节。）

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1840–1942 行 -->
`where` 左边的路径落在 parent 已经自己用一个项定死的位置上【已定，作者 2026-11-18「批准这一句」；原型实现时由我拟】。例：`concept 'a og2 = "'a group" + ord: "'a order" where carrier = "UNIV"` 之后，`concept 'a foo = "'a group" + x: "'a og2" where ord.carrier = carrier`。
header 里路径前面接上用户在这条命令里给这个 parent 起的名字 `x`，成为从新 concept 算起的一条路径；`by` 后面是定死它的那个 concept
【作者 2026-11-18「这里第一个 og2 是不是应该写 x?」；2026-12-06 约 02:10 UTC 问"改成 The component "x.ord.carrier"⌂ 是否更好"，concept A1 答好，并建议实例里不合成，作者「赞同你的建议」】：

```
The component "x.ord.carrier"⌂ is already specified by "og2" itself as "UNIV"; it cannot be specified again
```

实例的 `where` 里同一句保留 `of`、不合成：实例名本身带点（`int.group`），合成之后分不清实例名到哪里为止：
`The component "ord.carrier"⌂ of "int.group" is already specified by "og2" itself as "UNIV"; it cannot be specified again`（实例的文案归 C 区）。

**经整个节点碰到被定死的字段时同样报这一句**【已定，作者 2026-11-18「赞同 (a)」；原型代码评审 `wf_0f8cd71e-123` 的意见】：`x: "'a og2" where ord = o` 给整个 `ord`，其中 `ord.carrier` 已被 og2 定死，报的仍是上面那句，句中点名被定死的字段 `ord.carrier`，`⌂` 标在用户写的 `ord = o` 那一处。规则：`where` 不论直接写到被 parent 定死的字段、还是经整个节点写到它，一律报错；header 与实例相同。实现上两种写法走同一个检查。

`where` 右边的类型和字段的类型不符（A4，header 与 `concept_instance` 共用）。major 链上的那部分整个由一个项给出、类型不符时用同一句，不设变体；原来专为 `super` 设的那一句取消
【作者 2026-12-09 12:09:00 UTC「第二句建议把 The part 改成 The component 你觉得好吗？」，12:41:12 UTC「改法都同意」；`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节】。**`of` 后面写用户在这条命令里给它起的名字**【已定，作者 2026-11-18「好」；起因是作者问下文"已被 parent 自己定死"那句"这里第一个 og2 是不是应该写 x?"】：header 里这个名字是 parent 的 qualifier，接在路径前面，成为从新 concept 算起的一条路径（下面例子里 `og`、`subog` 是 qualifier，`ord.le` 是这个 parent 里的路径）；
实例里保留 `of` 加实例的名字（实例名带点，合成之后分不清名字到哪里为止）【作者 2026-12-06 约 02:29 UTC「赞同」，与"已被定死"那一句同一规矩】：

```
The component "og.ord.le"⌂ expects type "'a ⇒ 'a ⇒ bool", but the assigned value "λx y. x" has type "'a ⇒ 'a ⇒ 'a"
```

```
The component "g.monoid"⌂ expects type "'a monoid", but the assigned value "carrier" has type "'a set"
```

实例里：`The component "ord.le"⌂ of "int.group" expects type …`、`The component "monoid"⌂ of "int.group" expects type …`（同一个函数 `wrong_type` 报；实例的文案归 C 区）。

（整个节点由一个项给出时，项的类型是 major 链上更靠后代的类型不算不符：类型那一层替它套上视图（类型层计划 6.2）；这一句只在没有这样一串视图时报。）

【2026-11-23 07:47 UTC 作者「> give 的自查 / 按你建议来」：句里的 `the given value` 改成 `the assigned value`。
起因是他 07:37、07:42 UTC 的话：「你为什么总喜欢说 "give" 这里恰当吗？」「别的你用 "give" 的地方也要自查一下，我一直都觉得很怪了」。给字段写值，英文说 assign（他 11-18 批的那句就是 `The assignment of the field …`，今天说 `component`）。
类型层 3.11 第 10 句里的 `2 given, 1 expected` 不改（说的是写了几个类型参数，他同意）。】

`where` 右边用了排在后面的 parent、用了没有定义的名字（A5，作者的措辞）：

```
The assignment of the component "ord.carrier"⌂ uses "add", which is not defined yet. Please move "add" before "ord"
```
（"Please"：作者 2026-12-05 05:43:42 UTC 批。）

```
The assignment of the component "carrier"⌂ uses undefined constant "foo"
```

A5 管的是读完之后仍是自由变量的名字。带点的标识符（如拼错的 `int.ordr`）读的时候就按常量解析，不会成为自由变量，不归 A5：没有同名字段登记时保留原版的 `Undefined constant`，有同名登记时用 dot_syntax 第 1 步的文案。依据是已有的两条裁定：6.1（没有带点的名字类 key；long identifier 优先于 dot-access），dot_syntax 计划 §1（作者 2026-10-31 批准）。

`where` 右边有类型没定下来【已定，作者 2026-11-18】。例：`ord = "undefined"`、`carrier = "{x. card {} = 0}"`：

```
The assignment of the component "ord"⌂ needs a type annotation on the term "undefined"
```

```
The assignment of the component "carrier"⌂ needs type annotations on the terms "{}", "[]"
```

- 句子是作者改的（「建议 The assignment of the field "ord"⌂ needs a type annotation on the term "undefined"」）。
- 点哪些项【作者「赞同」】：每个没定下来的类型变量只点一个项，取类型最小的那个；并列时取先出现的（"并列取先出现的"是我定的，作者批的规则里没有这半句，11.2）；标注了它，同一个类型变量的其余项也就定了。`{x. card {} = 0}` 点 `{}` 而不点 `card`；`SOME r. …` 点 `r`。
- 单复数按点出的项数算；第二句是两个互不相干的类型都没定下来的情形（`{x. card {} = 0 ∧ [] = []}`）。
- 什么算没定下来：读完右边后，不在被定义常量的类型里的类型变量；与内核拒绝定义式的判据相同，所以这一类输入不会再走到内核。实例与 header 共用这道检查。
- **什么算"一个项"**【已定，作者 2026-11-18「可以」；第五次代码评审 `wf_93ba60c7-e54` 指出只按最小的构件（单个常量、单个变量）找时，点出的东西用户在自己写的式子里找不到】：
  - 数字字面量整个算一个项，照用户写的样子印：`{x. 2 = 2}` 点 `"2"`（此前点 `"numeral"`），`{x. - 2 = 2}` 点 `"- 2"`（此前 `"uminus"`），`{x. card {2} = 1}` 点 `"2"`（此前点藏在 `{2}` 里的 `"{}"`）。
  - 语法分析器自己起的变量名不点：`{x. card {y | y. y = y} = 0}` 点 `"y"`（此前点内部名字 `"uu_"`）。只有别的项都没有那个类型变量时才退回去点它，保证这类输入仍在这里报错、不落到内核（这个退路是我定的，11.2）。
  - 不处理的一种【作者同意暂时不管】：列表、集合的枚举写法里藏着的常量。`{x. length [of_nat 1, of_nat 2] = 2}` 仍点藏在 `[…]` 里的 `"[]"`。要管它得改成点一整个子项，另行设计。
- **这个功能单独做成一个接口，供别的包复用**【作者 2026-11-18「这个功能实际是通用的，你应该单独拉出一个接口来以供以后的别人复用」】：结构 `Undetermined_Types`，独立文件 `contrib/concept/undetermined_types.ML`，不依赖 `Concept_Type`。
  - `to_annotate 已定下来的类型变量 项`：返回该标注的项。
  - `message 上下文 项的列表`：返回 `needs a type annotation on the term "…"` 或复数句，主语由调用方自己接在前面。
  - 放在 concept 的包里、一个专门的文件【已定，作者 2026-11-18「我建议还在 concept 的包里但可以放一个专门的文件里」】。
- 两个印出来一样的项（`{x. card {} = 0 ∧ card {} = 0}` 的两个 `{}`，类型互不相干）：按项而不是按印出的字符串去重，印 `needs type annotations on the terms "{}", "{}"`【已定，作者 2026-11-18「按你建议来就好。我觉得问题不大」；第五次评审要作者定的第 2 条】。这是把"单复数按点出的项数算"照字面实现。此前按字符串去重，结果随打印方式变（交互时两个、批处理时一个）。

`where` 右边用了正在声明的这个视图自己的名字【已定，作者 2026-11-18「赞同。建议文案中强调循环引用」，措辞作者选了与 A5 同句式的一版】。例：`ord: "'a order" where carrier = "order.carrier ord"` 用 `ord` 自己定义 `ord` 的字段：

```
The assignment of the component "ord.carrier"⌂ uses "ord" itself, which is a circular reference
```

右边用到一个 parent 的名字时按它的位置分三种：排在当前视图前面的照常放行；就是当前视图的报这一句；排在当前视图后面的报上面 A5 的第一句。

保留名用作字段名或 parent 的名字（A6；沿用类型那一层已批的句子，扩到 parent 的名字——对用户，带名字的 parent 就是一个字段）：

```
Illegal component name "others" in concept "foo": this name is reserved
```

保留的字段名现在是 `others` 与 `\<S>`（`others` 是作者 2026-11-22 07:06 定的：「28. 保留的字段名，与 more、super 一样」，`CONCEPT_INSTANCE_WHERE_PLAN.md` 第 2 节；`\<S>` 见 2.6）。
`super` 不再保留：它不再是路径段（3.5；`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节"不用新拟的"，句子不变，只剩这两个名字）。
`more` 与 `truncate`（后者是 2026-11-18 加的）是为 more 槽与 `C.truncate` 保留的，随这两样作废（设计第 1 节第 2 项，作者确认；类型层计划第 11 节），不再保留。这一句管的是字段和 parent 的名字。
major 链上的 concept 的名字也不能用作字段名，报的是下面 R5 的那一句，不是这一句。

块里的 `definition`、`abbreviation`、体内实例的名字与系统给这个 concept 的常量同名时报错。系统给的常量现在是 major parent 的视图 `C.⟨major parent 的名字⟩`，拥有自己类型、有 major parent 的 concept 才有（2.6"名字相撞时怎么办"）。一行：

```
The constant name "group" is already bound to the constant ordered_group.group
```

- 句子是作者 2026-11-23 09:57 UTC 为块里叫 `truncate` 的常量定的：「"The constant name "truncate" is already bound to the constant monoid.truncate." 就够了」，同一条消息「赞同拦下 abbreviation truncate」。行末不带句号。
  `C.truncate` 没有了；这一句现在用在 major parent 的视图常量上，句子不变，换的是名字【concept A1 拟，2026-12-02；一句批过的话用到新的情形上；已批，作者 2026-12-03 对 concept A1："> 两句还没批、但代码已经在印的 ／ 都批准"】。
  也用在合成名上（`ring` 的块里 `definition monoid`：`The constant name "monoid" is already bound to the constant ring.monoid`）【作者 2026-12-06「批准」】。
  也用在 concept 自己的字段与带名字的 parent 上（后面的 theory 里 `holder` 的块里 `definition part`、`(in holder) part: …`：`… already bound to the constant holder.part`）【作者 2026-12-06 约 12:27 UTC「同意拦下，批准沿用那句文案」】。
- 理由：这是一次真的重名（`ordered_group` 的块里 `definition group` 的全名就是 `ordered_group.group`），不是保留字段名那一种；不处理的话用户看到的是 Isabelle 内部的重复声明报错。
  别的 theory 里重开的块里同样报（那里全名不撞，不报的话会被接受，此后 `group` 在块里指谁就乱了）。
- 不拥有自己类型的 concept（如 `comm_group`）没有 major parent 的视图常量，块里可以照常定义与 major parent 同名的东西。块里叫 `truncate` 的常量不再拦。

名字和 parent 规则重名（A7；header 的 `assumes` 名、体内 lemma 名、体内实例名；2026-11-17：体内 `lemma equality` 与 `C.equality` 重名也用这一句，这是我提 `C.equality` 时附带说的，作者批的是名字与"每个拥有类型的 concept 绑一次"，对这一点没有单独表态）：

```
The name "group" is already bound to the fact ordered_group.group: ordered_group ?S ⟹ group ?S
Please use a different name
```
（"Please"：作者 2026-12-05 05:43:42 UTC 批。）

（例子里那条 fact 的项是 `ordered_group ?S ⟹ group (ordered_group.group ?S)`；major parent 的视图印不印出来照 D 区的打印规则，设计 5.4。）

A7 管到哪里【2026-11-23，随 2.6"名字相撞时怎么办"写准】：header 的假设名、声明这个 concept 的 theory 里块里的 lemma 名与体内实例名，与系统造的规则
（第一个 parent 的规则、类型是 concept 的字段的规则、`C.equality`）全名相同时报这一句。别的 theory 里的块里的同名 lemma 不报这一句，报下面的 warning。

**命名规则 R1 至 R5 的句子**【已定，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节；R1 至 R4 作者 2026-12-09 11:20:34 UTC「批准 规则一二三」，对 R4 那一句「批准」；
R5 作者 12:30:51 UTC 拟，concept E 建议句末的 concept 名加引号、三种情形统一用它，作者 12:41:12 UTC「赞同三种统一用这一句」；规则在 2.6】

R1，字段与它所在的 concept 同名（第二行的名字是 concept 名加 `_struct`）：

```
You cannot name a component as "carrier"⌂ as it is the name of the concept itself
Please use a different name for one of them, for example "carrier_struct" for the concept
```

R2，concept 与继承来的字段同名（第二行的名字是 concept 名加 `_struct`）：

```
You cannot name a concept as "mult"⌂ as it inherits a component of this name from the concept "semigroup"
Please use a different name, for example "mult_struct"
```

R3，concept 叫 `others`：

```
Illegal concept name "others"⌂: this name is reserved
```

R4，concept 与它 major 链上的 concept 同名：

```
You cannot name a concept as "monoid"⌂ as this name is reserved for its monoid part
Please use a different name
```

R5，字段与 major 链上的 concept 同名，三种情形（直接的 major parent；经视图到达的祖先；经 refinement 才到达的祖先）用一句：

```
You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of "X"
```

它取代此前前两种情形用的两句已批文案：`… as it is reserved for the base of the concept "bigroup"`（作者 2026-11-23 定，2026-12-06 改成 `as it is reserved` 的形式）与 `… as it is reserved for the monoid part of the concept "ring"`（合成名那一句，作者 2026-12-06 约 02:00 UTC 拟）。

**名字相撞的另一句**【已定，作者 2026-11-23，逐字；规则在 2.6"名字相撞时怎么办"】：拥有自己类型的 concept 里，类型是 concept 的字段叫 `equality`（作者 10:03 UTC「批准」）：

```
You cannot name a component as "equality"⌂ as it is reserved for a fact of the concept "bigroup"
```

`item_rules` 在每个 concept 里都是保留名，不论这个 fact 有没有绑（2.2）【第二个 Fable agent 受作者 2026-12-09 02:54:45 UTC 的委托定，「之后不用知会我」；都是已批的句子填上这个名字，只有末句的 "a theorem" 是新填的】：

```
The name "item_rules" is reserved and cannot be used as the name of an assumption
You cannot name a component as "item_rules"⌂ as it is reserved for a fact of the concept "twin"
The name "item_rules" is reserved and cannot be used as the name of a theorem
```

- 第一句给 header 假设；第二句给类型是 concept 的分量（与 `equality` 同一处检查，但不论 concept 有没有自己的类型）；类型是普通类型的分量叫 `item_rules` 照收，常量与 fact 是两个名字空间。
- 第三句给块里的 lemma 与在 concept 里声明的实例（`check_fact_name`）。第一句与第三句由包里导出的一个函数 `Concept_Package.check_reserved_name` 出，C 区的 `check_reserved` 也调它。

字段或 qualifier 用了一个合成名时（2.6"名字相撞时怎么办"、`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.1），报的也是 R5 那一句：合成名的末段就是 major 链上一个 concept 的名字。
R5 把那一处检查的单子扩成 major 链上所有 concept 的名字（含经 refinement 才到达的），原来的合成名那一句随之取消。

- 【`equality` 那一句：2026-11-23 11:06 UTC 作者把 base 那一句里的 `a parent` 改成说字段的词（今天是 `a component`）；`equality` 的那一句由 concept A1 照样改，报了"同样改"，他没有另说；
  2026-12-06 作者说「"monoid" 出现两次不觉得啰唆吗？尽量不要重复给信息」，concept A1 照此改成 `as it is reserved`，作者「批准」。】
- `⌂` 放在第一个引号里的名字之后、指向 header 里那个名字（最初是 concept A1 加的；作者 2026-11-23 11:06 UTC 自己写的句子里已经带着它）。
- 检查的范围（2.6"名字相撞时怎么办"）：
  - R5：字段叫 major 链上任何一个 concept 的名字一律拦，不论它的类型是 concept 还是普通类型。前两种情形里，类型是普通类型的字段造的常量与 major parent 的视图常量或合成名同名（设计 5.2）；
    经 refinement 才到达的那一种不撞常量，拦它是为了 `where` 左边的段只指一样东西（3.5）。
  - `equality` 那一句：只拦类型是 concept 的字段；类型是普通类型的字段叫 `equality` 不拦，没有变。

别的 theory 里重开的块里，lemma 的名字与声明时造出的一条定理相同（warning，不拒绝；作者 09:57 UTC「批准」）：

```
The theorem name "group"⌂ hides the existing fact ordered_group.group⌂
```

- 第一个 `⌂` 指向新 lemma 的名字，第二个指向被遮住的那条 fact 声明的地方。
- 作者 09:36 UTC：「且记一下：TAT 也要报警」，记在 `CONCEPT_TAT_NOTES.md` 末尾。
- 别的 theory 里的体内实例名同样用这一句【作者 2026-12-06 10:00:33 UTC「这个很好」】。

strict mode 下，同一种情形（块里的 lemma 与体内实例）报错、拒绝这个名字【作者 2026-12-06 10:12:21 UTC「批准。块里的 lemma 也照此报错」】：

```
The theorem name "ord"⌂ hides the existing fact ordered_group.ord⌂
Please use a different name
```

不是 family 成员的实例，用户写的名字是某个 concept 的名字（体内的与 concept 外的都算，与宿主有没有关系都不管；规则在 2.6"名字相撞时怎么办"）
【作者 2026-12-06 10:12:21 UTC「批准」；句子照他 10:06 UTC 的「你不能把 an instance 命名成另一个 concept 的名字」】：

```
You cannot name an instance as "monoid"⌂ as it is the name of a concept
```

family 的名字是某个 concept 的名字（C 区的 `concept_family` 调包里的 `check_family_name`）【作者 2026-12-06 约 10:46 UTC「好的，赞同」，concept A1 的建议：
有 concept `ring` 时 `concept_family ring` 的成员 `ring.monoid` 与拥有类型的 `ring` 的视图常量 `ring.monoid` 同名，与实例名那条是同一种毛病】：

```
You cannot name a family as "ring"⌂ as it is the name of a concept
```

假设重名（A11，作者「name "closed" has already been used in another assumption: <expression>」的改写；实例的 `if` 子句与 header 的 `assumes` 共用；第二个 `⌂` 指向先用了这个名字的那一条，糖 `G : 'a group` 生成的情形由此自然说明）：

```
The name "closed"⌂ is already used by another assumption⌂: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H"
```

```
The name "G"⌂ is already used by another assumption⌂: "group G"
```

先用了这个名字的那一条在一个名字下写了几个命题时，照书写先后用逗号隔开（`assumes a: "x = x" "y = y" and a: "z = z"`）
【作者 2026-12-06 10:12:21 UTC 在两种印法里选「(b)」；另一种是照 header 里的样子用空格排开】：

```
The name "a"⌂ is already used by another assumption⌂: "x = x", "y = y"
```

header 的假设读不下去时的三句【concept A1 定：作者 2026-11-22 08:36 UTC 把命令层的设计、连同实现中新冒出来的用户可见文字交给它（2.6 开头）；讨论 T2；10:19 UTC 逐字报给作者；2026-12-06 代码评审核过】。
假设里写了正在声明的 concept 自己的名字（否则它会被悄悄封闭成一个变量；句式照上面"用了正在声明的这个视图自己的名字"那一句）：

```
The assumption "a"⌂ uses "ordered_group" itself, which is a circular reference
```

类型推断留下了不是类型参数的类型变量（`fin: "finite UNIV"`）；后半句由 `Undetermined_Types.message` 给出，几个项时是 `needs type annotations on the terms …`；`⌂` 指假设的名字。
用户明写的类型变量不用这一句，用类型层 3.11 第 3 句 `Extra type variable 'b in concept "foo": every type variable must be a type parameter of the concept`：

```
The assumption "fin"⌂ needs a type annotation on the term "UNIV"
```

写不成 HOL 公式的命题（如 `PROP P`、`OFCLASS(…)`）：

```
The assumption "a"⌂ is not a formula of HOL: "PROP P"
```

`interpret`、`interpretation`、`global_interpretation`、`sublocale` 以 concept 为目标（A12）：**这句文案删去**【作者 2026-11-17「确认删掉 A12」】。concept 不注册成 locale（第 9 节），这些命令按名字找 locale 时找不到，得到 stock 的 `Undefined locale: "ordered_group"`，这句话本身是准确的；不为一句报错去碰 `Locale`。（2026-11-18 更正：只在没有同名的可见 locale 时如此，`monoid`、`group` 等与 Main 的 locale 同名，见第 9 节"作者确认的后果"一条。）

`obtain`、`define` 的类型里写了 `_` 而本语句没把它定下来时的那句报错（作者 2026-11-19 批过），连同 Pure 的那处改动，已撤掉，不再有这句文案
【作者 2026-11-21「确认撤掉obtain、define 那处 Pure 的改动和它的报错文案」；3.7 第 2 条】。

`concept_selector` 挂在读不出结构项的 fact 上（3.5；例：`refl[concept_selector monoid.mult]`）
【concept A1 定，2026-11-22 07:17 UTC。作者同日的原话：「按你建议来，建议单独 run Opus agent team 讨论，讨论后自主决定」。
讨论团队 `wf_04c73b54-486` 的三个 agent 给出的文字逐字相同，结果在 `concept_A_prototype/discussion_Q2_result.json`。原型已照此实现并测过】：

```
Not a concept fact: "?t = ?t"⌂
The expected form is "C t", such as "group int.group"
```

- `⌂` 指向用户写 `concept_selector` 的地方。
- 引号里是那条定理的陈述，照 Isabelle 显示定理的样子印：schematic variable 带问号，上下文固定的变量不带。
  A7、B 区的各句、stock Isabelle 拒绝一条定理时的报错都这样印。
- 第二行是固定的文字。写 `C t` 而不写 `C ?t`：`t` 可以是任何结构项，包括 `int.group` 这样的常量，写成 `?t` 会让人以为必须是变量。
- 加第二行的理由：只有第一行时用户知道错了、不知道该写什么
  （作者对 C 区一稿文案的批评：「用户看了你这个报错根本不知道要怎么办啊，不可操作啊」）；形状不对的报错怎样拟，作者 2026-11-21 06:17 定过：一句话说出应有的形状、加一个例子。
- 第二行说的比实际接受的少，不会错拒：带前提的 fact、实例的 iff（`C t = _`）也接受；
  谓词不查是不是 concept 的谓词，只要它的最后一个参数是结构。fact 在这里只用来带出结构项，它是否成立不被用到。

一条 fact 填不上规则的 concept 前提（2.6；例：`ring.foo` 的第一条 concept 前提是 `ring ?R`，`g` 是 `group G`）
【作者 2026-12-06 对 concept A1：「赞同」两句；文案小组 `concept_fill_error_texts_2026-12-06/` 拟、裁判推荐的写法】：

```
"group G"⌂ cannot fill the premise, which needs a fact of "ring" or of a descendant of it
```

`r[of_concept "group G"]` 的那一句：

```
"group G"⌂ cannot fill the rule's first concept premise, which needs a fact of "ring" or of a descendant of it
```

- xOF 的 fact 带不带名字都印它的陈述（`ring.foo[xOF g]` 印 `"group G"`），照上面 `concept_selector` 那句的印法；`⌂` 指向用户写那条 fact 的地方。
- of_concept 印用户写的项，`⌂` 指向它。of_concept 那句点明"第一条"，因为 of_concept 总是挑第一条 concept 前提。
- 没有第二行：用户可以换 fact，也可以换规则，第二行只能替他挑一个。
- descendant 只沿 major parent 数（2.6）。fact 的 concept 只把前提的 concept 当作带名字的 parent 时（`ordered_group G` 对 `order ?S`）也报这一句【作者 2026-12-06「同意」】。
- descendant 说的比实际接受的少，不会错拒：header 里假设了 `comm_monoid (ring.monoid \<S>)` 的 concept 不是 `comm_monoid` 的后代，它的 fact 也填得上。

`r[of_concept "P"]` 的规则根本没有 concept 前提（例：`refl[of_concept "group G"]`）【作者 2026-12-06 自己给的句子：「建议："The rule "?t = ?t" has no concept premise at all"」】：

```
The rule "?t = ?t" has no concept premise at all
```

- 印规则在 of_concept 作用时的陈述，不印规则名：`ring.foo[xOF r, of_concept "ring S"]` 里原来的 `ring.foo` 有 concept 前提，是 `xOF r` 把它用掉了。
- 照作者的原句，这一句没有 `⌂`。

xOF 自己的两句（session `Concept` 的 attribute 交给 `rule_attributes.ML` 的报错参数，公共文件第 9 节"移植时处理的四样依赖"；Minilang 那份照旧用它自己的文案）【作者 2026-12-09 对 concept A1：第一句「可以」；第二句先嫌"有点重复"（草稿里规则与前提各印一次），改成下面只印前提的写法后「可以」】：

给的 fact 比规则能填的位置多（例：`TrueI[xOF TrueI]`；`r[xOF a b c]`，`r` 至多填 2 个）：

```
xOF is given 1 fact, but the rule "True" takes none
xOF is given 3 facts, but the rule "A ⟹ B ⟹ C" takes at most 2
```

- 位置包括结论里能读成前提的 `∀`、`⟶`，所以说 "takes at most"，不说 premises（`∀x. P x ⟶ Q x` 没有 `⟹` 前提，却填得了一个）。fact 的个数按单复数算；位置是 0 时说 none。
- 印用户写的那条规则（iff 也照原样印），不印名字。没有 `⌂`。

一条 fact 填不进它的位置（例：`monoid.r_one'[xOF gz h3']`，`h3' : 3 ∈ UNIV`，规则那一处写的是 `carrier`）：

```
"3 ∈ UNIV"⌂ cannot fill premise 2, which is "?x ∈ monoid.carrier ?S"
```

- 动词与上面已批的那句一样用 cannot fill；印 fact 的陈述，`⌂` 指向用户写它的地方。
- 不印整条规则：用户写 `r[xOF …]` 时手上只有这一条，要比的是那个位置要什么。前提照 xOF 读成的规则印（iff 已变成规则的样子），位置照它数，`_` 也算一个位置。
- concept fact 对上 concept 前提而 concept 对不上时，报的是上面已批的那句，不是这一句。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1961–1964 行 -->
作废、不再需要文案的（2026-11-16）：裸类型 parent 带新字段（A1，裸类型写法已取消，类型检查自然报错）；`super` 用在不允许的地方（A8，`super` 不是项）；`super` 消不掉（A9，同上）；`global_form` 下结果带 hyps（`global_form` 的计划定了不检查，由内核报错）；header `assumes` 写成 `order \<S>` 这类类型不对的，用 stock 的 "Type unification failed"。

**已批文案里补了双引号的清单**【作者过目并批准，2026-12-03 对 concept A1："> 七句只加了双引号、没改字的 ／ 都批准"；依据：`CONCEPT_PLAN_INDEX.md` 术语表前"已批文案里该补双引号的地方"一条，作者 2026-11-23「好」：A 区与类型层的由 concept A1 照他定的读法补，改过的列成表】。
（表里"现在"一栏是补引号那一次的结果；2026-12-06 起这些句子说 `component`，header 里有两句改成合成路径，现行的写法以 10.1 各句为准。）
2026-12-02 补的，都只加引号、不改字；`⌂` 在后引号的后面；"the monoid part"这种说法里的 concept 名不加；`名字: "类型"`、`名字 :: 类型` 左边的名字不加（照作者 2026-11-23 02:39、02:52 UTC 对 concept C 定的读法，C 区文件第 10 节开头）。代码与测试已照改，在类型层的工作副本里。

| 哪一句 | 原来 | 现在 |
|---|---|---|
| `where` 的路径找不到字段，第一行（header 与实例共用） | `… of concept og has no field named foo⌂`；`The concept group has no field named foo⌂` | `… of concept "og" has no field named "foo"⌂`；`The concept "group" has no field named "foo"⌂` |
| 同上，第二行 | `Its fields are carrier, le`；`Its field is carrier`；`…; super stands for its monoid part` | `Its fields are "carrier", "le"`；`Its field is "carrier"`；`…; "super" stands for its monoid part` |
| 字段给了两次 | `The field carrier of ord is specified twice⌂` | `The field "carrier" of "ord" is specified twice⌂` |
| 字段已被 parent 自己定死 | `The field ord.carrier⌂ of x is already specified by og2 itself as "UNIV"; …` | `The field "ord.carrier"⌂ of "x" is already specified by "og2" itself as "UNIV"; …` |
| `where` 右边类型不符（A4）两句 | `The field ord.le⌂ of og expects type …`；`"super"⌂ of subog stands for its group part, …` | `The field "ord.le"⌂ of "og" expects type …`；`"super"⌂ of "subog" stands for its group part, …` |
| 与沿 major 链继承来的名字重名（三行） | `… is already bound to monoid.carrier in concept monoid` ／ `Concept foo inherits this name …` | `… is already bound to "monoid.carrier" in concept "monoid"` ／ `Concept "foo" inherits this name …` |
| 块里不能用的两个命令 | `… cannot be used in concept monoid` | `… cannot be used in concept "monoid"` |

前两行在 C 区文件第 10 节里本来就是带引号的写法（作者 2026-11-18 批、2026-11-23 定引号），header 与实例由同一个函数印，这次是把 A 区这边对齐过去；concept C 2026-11-23 问过第二行要不要照它的写法，这里答了：照它的。
实例那几句（字段没给全、family 合并时的报错）代码里也缺引号，已照 C 区文件第 10 节的原文对齐，它们本来就是批过的带引号的写法，不在这张清单里。
没有补的：句末或冒号前、没有断句歧义的名字（`already bound to the fact ordered_group.group: …`、`hides the existing fact ordered_group.group⌂`、`already bound to the constant ordered_group.group`），作者 2026-11-23 02:52 UTC「没有断句歧义的地方不需要加引号」。

### 10.2 待提

A 区原先待批的文案两处（都在 10.1）已批【作者 2026-12-03 对 concept A1："> 两句还没批、但代码已经在印的 ／ 都批准"】：parent 类型那一句的改写（`The parent type "'a list" of concept "foo" must be a concept type, such as "'a group"`）；块里常量重名那一句用到 major parent 的视图常量上。
2026-12-06 作者定的（各句已在 10.1 原处改好；代码与测试已照改，`contrib/concept` `a15ae59`）：`field` 一律改称 `component`，只改单词；"reserved for" 的三句不重复名字（`… as it is reserved for …`）；
合成名的那一句；块里常量重名那一句用到合成名上。header 的 `where` 里三种句子改成从新 concept 算起的一条路径，实例里不合成：
- `The component "x.ord.carrier"⌂ is already specified by "og2" itself as "UNIV"; it cannot be specified again`（实例：`… "ord.carrier"⌂ of "int.group" is already …`）；
- 3.11 第 11–13 句"给了两次"：`The component "ord.carrier"⌂ is specified twice`；两处写法不同时 `by` 后面的路径同样从新 concept 算起：
  `The component "og.carrier" is specified twice: by "og.carrier" and by "og.ord.carrier"⌂`【作者「1. (a)」「2. 赞同你的建议」】；
- A4 两句：`The component "og.ord.le"⌂ expects type …`、`"subog.super"⌂ stands for its group part, …`【作者 02:29 UTC「赞同」】。
2026-12-09 照 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节改的文案（都已批，都在 10.1 原处）：R1 至 R4 四句；R5 一句，取代 `reserved for the base of …` 与 `reserved for the … part of …`（合成名那一句）两句；
"没有这个 component"第二行末尾的半句改成 `its base is named "…"`；`super` 类型不符的那一句取消，统一用 `The component … expects type …`；保留名的清单去掉 `super`。
A 区现在没有待批的文案。
本段末尾列的其余几处是随对象作废或只换了例子里印的类型，不在待批之列。2.5 说的"体内实例 `where` 没给的字段"的文案已定（作者 2026-11-18），在 C 区文件第 10 节"实例没给全字段"一条。header `where` 两条路径解析到同一叶子的三句已批，在旧类型层计划 `CONCEPT_OWN_TYPE_PLAN.md` 3.11 第 11–13 句，现行的写法照上面一条。
2026-12-02 照设计改动的文案（都在 10.1）：parent 类型那一句去掉说 `_scheme` 的半句；`_scheme` 结尾的 concept 名那一句去掉；`super` 类型不符那一句的例子印 `"'a group"`；
"一个字段都没有"那一句现在没有例子；块里常量重名那一句用在 major parent 的视图常量上；保留的字段名里去掉 `more` 与 `truncate`。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1969–1972 行 -->

---

## 11. 待定问题（本文件只收 A 区的）

### 11.2 已问、作者未答

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2013–2041 行 -->
- **A 区现在没有等作者答的问题**（2026-12-02）。
  这里原有两条 2026-11-19 至 2026-11-22 的待定事项（"随 3.5 开头（放开 `truncate`）与 3.7（row variable 与类型缩写）而来的"13 项），说的是截断、more 槽、row variable 与类型缩写的读法；
  它们随不带 record extension 的设计没有了对象，已从本文件删去，各项的去向在类型层计划第 11 节。其中仍算数的几件都已写在别处：family 里新成员接在哪个节点上（2.4 的注）；针对带 qualifier 的视图的假设（2.1）；`[[concept_selector "<项>"]]`（3.5）；`for` 变量不写类型（3.7 第 4 条）；`where` 右边类型没定下来时点哪个项（10.1 A5 之后）。
- **dot_syntax 会话交来的六件，由 concept 一侧定**（2026-11-18 收到；它说所有者同意由它发这份交接，并说所有者裁定"light-locale 已经被全线废除"；调研全文 `contrib/dot_syntax/ai-artifacts/step1/CONCEPT_MIGRATION_RESEARCH_2026-11-18.md`；dot_syntax 计划从此只讲原版构造，concept 块里的行为由 concept 一侧说明与测试）。**何时定**【作者 2026-11-18「同意」我提的安排】：第 1–4 件在实现 concept 自己的命名 target 时一起定、一起测；第 5 件在做 `global_form` 的 `record` 入口时与 localized_record 一起定；第 6 件留到 D 区。六件的内容本身都还未定：
  1. concept 的块（声明块、重开的块）与实例上下文里写 `declare [[dot_syntax]]`、`declare [[dot_field …]]` 作用到哪里。按本计划 `notes` 的做法（全局 note 一次、块里再 note 一次，2.3、第 9 节）推断是"整个 theory 与导入者，块关了还在"；全局那份 note 上的 attribute 是经导出 morphism（`\<S>` ↦ `?S`）还是原样作用，没写；dot_syntax 的复制规则（它的计划 6.4）会丢掉 theory 层那份仍提到 `\<S>` 的登记。
  2. concept 自己登记的字段与体内 definition 的 dot 访问（6.5、第 9 节"登记什么"）走 target 的哪个操作（`declaration`、`background_theory`，还是块打开之前），这决定块里何时能用 `G.double`。
  3. 用户在 concept 块里自己写 `[[dot_field …]]` 算不算支持：块里的 `double` 是名字类条目的键，不是常量名，`[[dot_field double]]` 多半解析不了。
  4. 嵌在 concept 块里的 `context notes [[attr]] begin … end`：原版机制与 target 无关，应当同样限定在嵌套块内，要测。
  5. 块里的 `record`：本计划要它在 `global_form` 下跑（2.5），dot_syntax 说 `global_form` 现在没有 `record` 的入口；dot_syntax 的 record 钩子对这种 record 登记什么也没人定（块测试归 localized_record）。
- 第 6 件（dot_syntax 的引擎闸）在 D 区文件 11.2。
- 【2026-11-22：上面六件里的前五件推后到启用点号写法的时候】作者 2026-11-22 在会话 concept D 定了原型阶段先不启用 dot syntax
  （07:50 UTC「确认不启用，但让它跑完，通知 agent concept A B C」；concept A1 在 concept D 的转录里核过）。
  所以实现 concept 的命名 target 时不定这几件；原型里结构与字段写带层名的常量。公共的说明在 `CONCEPT_PLAN_INDEX.md`"实施方式"之后的一段。
- B 区文件 11.2 里要 A 区跟着改或一起定的：
  - 【2026-11-20 08:56 UTC】下面这一条的前半已了结：2.3 的正文已按 B14 最后定下的结果改了（只放 `C_axioms` 一条），B14 现在写在 `CONCEPT_DEFINING_CONTEXT_PLAN.md`，不在 B 区文件 11.2。
  - B14 一条里作者已定的第 (7) 项（打开块时登记哪些 fact）与本文件 2.3 现在写的清单不一致，2.3 的正文尚未按它改；第 (9) 项引的作者原话只说 notation table。B14 一条在主计划冻结之后还在变：它"未定的"里列的几件（视图自己的 parent 与两层视图的 fact 进不进 intro table、挂不挂 `[intro!]`；这个过程的名字）作者 2026-11-19 冻结之后在会话 concept B 里陆续在定，第 (7) 项也会跟着改，都以 B 区文件为准（写这句话时 B 区文件尚未写入；作者那些话由 concept B 导出在 `concept_unary_partition_B_owner_messages_2026-11-19_after_fork.md`）。其中名字已定，与 2.3"打开时不激活"的措辞不再打架：作者 2026-11-19 11:25 UTC「建议改名为“opening the defining context of a concept” 你觉得如何？可以简称 opening the defining context」，concept B 请作者确认后 11:33 UTC「1. 确认」（拆分者在 concept B 的转录里核过这两句）。
  - B19（selector simproc 消条件的第 1 步是否去掉，作者未答；要改的文字在 5.2、5.3、第 9 节）。
  - "`truncate` 放给用户之后 B 区要跟着定的三件事"随截断与统一规则 `C (P.truncate t) ⟷ C t` 一起了结：统一规则的位置由 intro table 里视图的规则接替（设计 2.8）；名字表达式 `[[concept_selector "<项>"]]` 照留（3.5）。
  - 一条转给 A 区的实现要求（`concept_selector` 交给 Sledgehammer 的等式要先自己消掉 `concept K` 这类条件）。
    它与 3.5 说的"`[[concept_selector "<项>"]]` 返回等式连同它的 `concept _` 前提"不矛盾（2026-11-21 注，concept A1 的读法）：
    attribute 返回的是 simproc 给出的原样；trigger 把它交给 Sledgehammer 之前先试着消掉这类条件，消不掉的才留着。
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2052–2057 行 -->
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2058–2058 行 -->
- 2026-11-17 裁定 A 区评审时我向作者答应、留给后面做的事：
  - （这一条下面关于 `concept_fact` 的核对清单与测试在 B 区文件 11.2。）
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2064–2065 行 -->
  - 实现 xOF 用的三个 Pure 钩子（`Concept.Fill_Premise`、`Concept.Copy_Rule`、`Concept.Iff_Premise_Count`；2026-12-09 取代 concept A1 2026-11-17 向它预告过的 `Concept.rewrite_instantiated`）时通知 "Minilang Upgrading" 会话（第 9 节、11.5）。
  - 原型里要验证或测的：`concept` 作命令关键字、作 class 的名字与作项里的名字不冲突（4.1；class 那一半探针试过）；每个 concept 一次 `typedef` 加一次 `instantiation` 的耗时，与代码生成（类型层计划 2.1、2.3、第 14 节）；selector simproc 缓存的命中率与合成耗时、`concept_selector` 经 `Attrib.multi_thm` 的路（5.2）；stock 的 theory target 确实把 fact 导出成全局形式（第 9 节）。
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2193–2195 行 -->
- 作者 [3916] 的 equality iff 备选形式、[3206] 的"希望某种模板"判据，原话待从 transcript 誊入（2.4、4.2、5.2）。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2198–2198 行 -->

### 11.5 未讨论

下面各条在冻结主计划里是 11.5 中一条已划掉的总条目（"引擎挂在哪些 tactic 里"）的子条目，这里只收其中属于 A 区的。最后两条是其下"还没做的（2026-11-11）"那一串里属于 A 区的两项，那一串的开头在 `CONCEPT_PLAN_INDEX.md` 11.5。同一串里"作者 2026-11-12 一条被重写的消息里的语法设想（`for G :: group` 取代糖、实例项作 parent），重写版未保留，是放弃还是待议"一项在 C 区文件 11.5，其中"实例项作 parent"与本文件 2.1 有关。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2224–2227 行 -->
  - `interpret`、`interpretation`、`global_interpretation`、`sublocale` 都不得以 concept 为目标【已定，作者 2026-11-11】，用户只用 `concept_instance`。2026-11-17 起这由"concept 不是 locale"自然得到：这些命令得到 stock 的 `Undefined locale`（2026-11-18 更正：同名的可见 locale 存在时，如 Main 的 `monoid`，作用在那个 locale 上，第 9 节），不另设文案（第 9 节、10.1）。
  - `global_form` 的结论（作者 2026-11-11）：**真的从 `Assumption` 数据里取出、清空、放回**，不是 flag。我先前"flag 加 note 时查 hyps"的设计有大问题：`Goal.future_result`（`goal.ML:140-145`）把全部 assumption 经 `Thm.assume` 重新放进 forked 结果的 hyps，所以 fork 的证明在 flag 下必错；清空之后 `Goal.future_result` 什么都不打包，真用了假设 fact 才在 `Thm.future_result` 上报 "bad hyps"，同步与 fork 行为一致。清空之后 stock 的导出机制（`thm_definition`、`standard_morphism`）自己给出全局形式，`concept_notes` 不需要特殊路径（`concept_notes` 是 light_locale 的函数名；2026-11-17 起 concept 的 target 写在 HOL 一侧，它的 `notes` 直接用 theory target 的导出，第 9 节），只加一处 note 时结果带 hyps 的报错。签名照 `redeclare_result`：`global_form_result: (local_theory -> 'a * local_theory) -> local_theory -> 'a * local_theory`、`global_form: (local_theory -> local_theory) -> local_theory -> local_theory`，不复用 `redeclaring`。单独 feature、单独计划（已由作者 fork 的会话承接）；consumer 侧与范围见 2.5、第 9 节；用户级命令对：作者未答，待定。API 名 `Local_Theory.global_form_result`、`global_form` 是我拟的，归那边计划，作者未批。
  - 查找链【已定，作者 2026-11-11「要做的」】：术语表；单独 feature `default_fact_qualifiers`，已发 release 1（细节见术语表）。为什么要它：stock `thm_definition`（`generic_target.ML:307-352`）把导出的定理导回成 `\<S>` 固定、前提 `COMP` 掉的本地形式，那只在声明块里存在；2.3 定了块里也只用全局形式之后，祖先的 fact 在子 concept 块里、以及重开的块里的一切 fact，都只有限定名可写（README 让用户写 `LF.foo`），查找链给它们短名而不复制。
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2249–2249 行 -->
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2253–2254 行 -->
  - 类型层计划（`CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md`）评审通过后，照它再核一遍本文件的 3.3、3.4、4.2、第 8 节（2026-12-02 已照设计改过一遍）；5.3、6.5 在 C、D 区的文件里。此前记的几点（6.5 的登记分工 2026-11-16 已改：字段与视图由类型那一层登记；5.3 里"因 `hide_const`"的理由改为"concept 类型从不登记到 Ctr_Sugar"；quickcheck 不可用的问题；实例的代码生成 2026-11-16 已定，4.1）。
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2257–2260 行 -->
  - 2026-11-16 起 concept record 的工作归本会话，下列各点改为本会话实现类型那一层时照办：
    simpset 归它（5.3，含 `Minimal_SS` 实现与实例的视图等于来源的等式）、未给字段一律报错（2.5）、header `+ name : Type` 新语法对它声明入口输入的影响、`_constraint` 叠层（2026-11-16 定：用只沿 major 链走的子句（当时写作 `super = t`）"分开写"，一个字段就够，3.6）、链常量作废与 family 里实例的视图等于来源的等式（5.6）、带 qualifier 的视图的 `_constraint` 不装 `C c`（7.3）；
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2263–2263 行 -->
