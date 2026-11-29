# fact 怎样进 intro table（B 区，2026-11-27 起的现行写法）

本文件只写**现行的设计**和**还没有定的问题**。
经过、评审的往来、被否掉的做法不写在这里；它们在各份讨论报告和旧文件里。
一个决定改了，就改这里的那一句，不在后面追加一段。

与旧文件的关系：
- 本文件取代 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 2.1 节讲钩子与 mask 细则的各条、第 8 节第 3、5、19 项，
  分册 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 2 节的"机制""对象"，
  和 `CONCEPT_B_FACT_PLAN.md` 7.1 里 `instance_entries`、`system_entry`、旧的 `add_system_entries`。
- assumption destruction 本身（拆、激活、停机、上限）不在这里，仍以 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 2、4、4A 节为准。
- 旧文件里说的"`note_thmss` 的钩子"一律读作 1.2 的钩子；"经过 `note_thmss`"读作"建了索引"。

术语只用旧文件已有的：concept fact、intro table（它的 theory 部分与上下文部分）、assumption destruction、
激活、激活列表、selector Simpset、simp 的本地假设、concept 前提。"副本"只指导入做出的副本。

本文件引的讨论报告都是读代码推出来的，没有人跑过程序；实测的地方都写明"实测"。

---

## 1. 证明里的 fact 怎样交给 assumption destruction

**本质**：Isabelle 给哪些 fact 按命题建了索引，我们就收哪些。

### 1.1 判据【已定】

- 交给 assumption destruction 的，是上下文按命题建了索引的 fact。
- Isabelle 只在陈述或证明里给记下的 fact 建索引；`by fact`、`‹…›` 就是靠这个索引找 fact 的。
- 管这件事的是 Isabelle 自带的配置项 `inner_stmt`（`Proof_Context.is_stmt`）。
- theory 层与各层 local theory 上证的、记下的定理（`lemma`、`lemmas`、`declare` 等）不建索引，所以不收；
  它们只有写了 `[concept_intro]` 才进表。`context … begin` 的 `assumes`、`notes` 除外（见下面"收的"）。

收的（实测，探针见第 6 节）：
- `assume`；`have`、`show` 的结果；`have … if` 的前提；`obtain`；`note`；`{ … }` 的结果；
- 陈述的 `assumes`、`if`、`notes`，`obtains` 的 `that`；`subgoal premises`；`case`；
- 带 attribute 的假设：收的是 attribute 作用之后的形式；
- 无名 `context assumes … begin` 的假设与它的 `notes`；声明 locale 时它的假设；
- 证明里 `interpret` 证出的 locale 谓词（如 `PL 12`）；
- 证明或陈述里点名的全局定理（`using`、`from`、`with`、`note`、`notes`）：只进这个上下文，不进 intro table 的 theory 部分。
  【这一处改了旧写法"theory 级无 hyps 的定理不算"。它由判据推出；
  已定，作者 2026-11-27 05:13 UTC：「好的，赞同照收」
  「接受每次 using、from、with 多一次便宜的判断（只看命题里有没有 concept fact）；真是 concept fact 的才拆」。
  怎样到钩子的：`using`、`from`、`with` 在 Isabelle 里本身各是一次名字为空的 `note_thmss`
  （`proof.ML` 的 `gen_using`、`gen_thmss`）。
  便宜的判断里对得上 extraction rule 的命题也算有活（他同一条消息问的，1.2）。
  留多久【实测，concept B 2026-11-27 05:24 UTC，开发副本】：`using r` 把 `r` 记在目标的上下文里，只管这一步，
  这一步证完，外面的上下文里没有它；`from r`、`with r` 与 `note r` 一样记在外面的上下文里，到这个证明块结束。
  （concept B 05:08 UTC 对作者说三种都"等于写了 `note r`"，对 `using` 说长了；concept B discussion 向他更正。）】

收的（由别的测量推出，没有单独测）：
- concept 的块的 `C_axiom`（1.2）。
  concept A1 2026-11-27 02:06 UTC 来信说它的测试量过这条 fact 建了索引（`by fact` 找得到它，`a4a860d`）；到钩子是由此推出的。

不收的（实测）：
- theory 层的 `lemma`、`lemmas`、`declare`、`definition`；`context … begin` 里证的 lemma；
- `interpretation`；证明里 `interpret` 带来的 locale fact；
- stock 的 locale 的假设（`context L begin` 里）：用户要用，就在证明里写 `note s` 或 `using s`；
- `also` 之后的 `calculation`；它被 `note`、`finally have` 记下时才收（这半句由 `note`、`have` 推出，没有单独测）；
- `include`、`includes` 的 bundle 带来的 fact。

### 1.2 机制【实现】

- Pure 里一个钩子 `Proof_Context.Indexed_Facts`（`Hooks` 的实例），在 `add_facts` 里建索引时调用。
  交给它的是这条 fact 的各条定理（attribute 作用之后的），与已经记下它的上下文。
  它盖住 `note_thms`、`add_thms_lazy` 与 `{ … }` 出口的 `put_thms`。
- 同一条 fact 可以到钩子不止一次（实测）。
  - `have … if` 的前提在同一个上下文里到两次；第二次碰到表里一模一样的条目，什么都不做。
  - `{ … }` 的结果在块里到一次，`}` 之后在外层的上下文里再到一次。
    块里放进表的条目随块的上下文丢掉，外层的表里没有它，所以这一次照常拆、照常激活。
    块里有 `assume` 时，出口到钩子的是另一条带前提的命题（实测 `R 66 ⟹ R 67`）。
- Pure 另改一行【已定】：`Proof.global_goal` 的 after_qed 除了恢复命名方式，也恢复 `inner_stmt`。
  - 原版在证明开始时打开 `inner_stmt`、把命名方式换成局部的；after_qed 只恢复了命名方式。
  - 原版里那一刻读 `inner_stmt` 的只有建索引那一处，建出的索引随命令结束丢掉，所以看不出毛病。
  - 我们的 attribute 与钩子都读它，所以要补上：否则 `interpretation` 时 `[concept_extraction]` 误报"在证明里"，
    钩子也会把 `interpretation` 在最内层记下的 locale fact 当作证明里的 fact 收进来
    （后一半由 2026-11-24 的探针量到那些 fact 建了索引推出；探针只在加了这一行之后跑过）。
- concept 的块的 `C_axiom` 在 `inner_stmt` 打开的状态下加，与 Isabelle 加无名 context 假设的做法相同。
- concept 一侧挂在钩子上的函数：带 tag 的放过；从命题上看得出 assumption destruction 拿不出东西的放过；
  其余交 `destruct_assms … In_Context`；出错的那一条跳过，不让错误传进用户的证明。

### 1.3 陈述了而不马上证的 lemma（TAT）【做法与两个名字作者 2026-11-27 定；管到哪里由 concept B 定；一处没有定】

- 起因：TAT 对节点求值时只跑陈述、用 `sorry` 收下，从不跑证明；证明由 AoA 在求值存下的目标状态上另外构造。
  陈述里的假设若一进来就拆，每求值一次就白拆一次。
- TAT 的求值走 ML 接口，直接调 `Specification.theorem_cmd`（`lemma` 命令调的也是它），不经 Isar 文本
  （TAT 的 `docs/node_classes/THEOREM.md` 第 6 节）。Isar 文本只是写进 theory 文件的那一份。
- `auto_concept_extraction`（名字是作者起的）：一个配置项，默认开。
  关着的时候，陈述里的假设不拆，原样存着，随这条 lemma 的目标状态带着。
  TAT 在 ML 里对传给 `Specification.theorem_cmd` 的上下文关掉它。
  【作者 2026-11-27 02:58 UTC 对"做成配置项，由 TAT 在 ML 里关"：「可以」。】
- 它只管陈述里的 fact；证明里出现的 fact 不受它影响，一律立刻拆。
  这样 AoA 只在开头调一次 `concept_extract`，不用每一步之后都调。
  【concept B 定；作者 2026-11-27 02:58 UTC 对这一处：「交给你自决了」。】
- `concept_extract`（名字是作者起的）：一个 ML 函数，把存着的假设取出来拆掉。
  AoA 开始证这条 lemma 之前调它。已经拆过的不再重复：再调一次什么都不做。
- 【实现】存着的假设放在证明上下文的数据里。

陈述里的 fact 与证明里出现的 fact 怎样分开：
- 靠 Isabelle 的配置项 `inner_body`（`Variable.is_body`），钩子被调用时读它。
  `Proof.generic_goal` 在建好目标时把它设成"是"，`notepad` 开头也设；陈述是在这之前记下的。
- 它是"否"的：陈述的 `assumes`、`if`、`notes`，`obtains` 的 `that`；
  `context assumes … begin` 的假设；这种 context 里的 lemma 的 `if`。
- 它是"是"的：证明里的 `note`、`using` 等点名的定理、`have` 的结果、`have … if` 的前提、
  `{ assume … }`、`obtain`、`subgoal premises`、`case`，与 `notepad` 里的。
- `context assumes … begin` 的假设与 lemma 的假设在 `inner_body` 上分不开；
  所以 `auto_concept_extraction` 关着时打开这样的 context，它的假设也存着不拆。
- 实测两次：2026-11-24 用一个 attribute 在原版上；2026-11-27 在钩子被调用的那一刻、在 concept 的私有树上。

**TAT 怎样关它：在 TAT 的 boot 阶段、在 the preliminary theory 里全局关掉，由 AoA 自己调 `concept_extract`**
【作者 2026-11-29 11:13:24 UTC：「TAT 是要在全局关闭 auto_concept_extraction 然后让在 AoA 自己调用是吗？那样的话，应该在 TAT 的 boot 阶段，
the preliminary theory 中全部关闭」】。不按陈述逐条关，也没有"恢复"这一步。TAT 那一侧的代码还没有做。
- 那个 theory 是 `Isabelle_Std/TAT_Std/TAT_Std.thy`（它自己写着"the theory every theory of a forest imports"，已经有一句 `declare [[typedef_overloaded]]`）【读 TAT 的代码】。
- **`TAT_Std` 导入 `Concept`，那句声明写在它里面**【已定，作者 2026-11-29 11:21:17 UTC：「让 TAT_Std 也导入 Concept」】。
  还做不了：TAT 现在在 Isabelle2025-2 上，concept 只在 2026 的私有树上能跑；随 TAT 移植到 2026 做。下面是定这一条时的事实与没有选的两条路。
- 这句声明只在选项存在的 theory 里才写得进去，而 `TAT_Std` 只导入 `Minilang_AoA`，不导入 `Concept`
  【实测，concept 的私有树，没有构建：在只建在 Main 上的 theory 里写这句声明报 `Undefined attribute`，在建在 `Concept.Concept` 上的 theory 里被接受】。
  三条路：`TAT_Std` 导入 `Concept`（一行声明，但 TAT 从此依赖 concept 与它的私有树）；concept 把这个选项做成系统选项，由 TAT 的 boot 按名字关（要改 concept，没有试过）；
  另设一个同时导入两者的 theory。另：TAT 现在还在 Isabelle2025-2 上，concept 只在 2026 的私有树上能跑。
- AoA 该在哪里调 `concept_extract`【读代码】：`contrib/Isa-Mini/Agent/agent_server.ML` 的 `hammer_or_AoA'`（存下的目标进 AoA 的入口，`aoa` 方法与 TAT 的证明构造都经过它）；
  TAT 的证明检查绕过它（经 `Proof_Store_AoA.replay_record`），要另调。AoA 同样不导入 `Concept`，有同样的"选项不存在"的问题。
被取代的做法（对传给 `Specification.theorem_cmd` 的上下文关掉、after_qed 里恢复）的实测，留作事实【concept B 2026-11-27 05:24 UTC，开发副本上的 `Hook_Test.thy`；用 ML 调 `Specification.theorem_cmd`，
上下文是 `Named_Target.theory_init thy |> Config.put auto_extraction false`】：
- 值在陈述的假设被记下时还在：`grp G` 存着没有拆；在目标的上下文上调 `concept_extract` 之后拆了。
- 证完之后（`Proof.global_skip_proof`），证明交回的 local theory 里这个配置项**仍是关的**，不会自己恢复。
  补法（实测）：`theorem_cmd` 的 after_qed 参数给 `K (Config.restore auto_extraction lthy0)`，证完之后就恢复成开的。
  TAT 现在给的是 `K I`（它的 `THEOREM.md` 第 6 节），所以 TAT 要改成给这样一个 after_qed。
  在 theory 层 TAT 证完就离开这个 local theory，后面没有东西受影响；在以后的 Context、Locale 节点里才要紧。
  嵌套的 target 没有测。

Minilang 与 AoA 记下的 fact 进不进索引【concept B discussion 读代码，2026-11-27 08:32 UTC；没有实测】：进。
- Minilang 的状态从一个 Isar 证明状态起步（`contrib/Isa-Mini/library/proof.ML` 的 `INIT'` 取 `Proof.context_of`），
  而 Isabelle 给每个证明状态的上下文都打开了 `inner_stmt`（`Proof.init_context` 里的 `set_stmt true`）。
- Minilang 记 fact 的九处都调 `Proof_Context.note_thmss ""`，与 Isar 的 `note`、`have` 是同一个函数，所以建索引、到钩子。
- 要量的一处：Minilang 有七处 `Variable.set_body false`，把 `inner_body` 设回"否"。在那些上下文里记下的 fact
  会被当成陈述里的 fact；`auto_concept_extraction` 关着（TAT 的情形）时它们存着不拆，
  与"AoA 只在开头调一次 `concept_extract`"对不上。那七处是什么场合、会不会真的出问题，没有查、没有测。
- AoA 与 Minilang 的代码里现在没有任何地方调 `concept_extract`（搜过 `contrib/Isa-Mini`）；AoA 那一侧还没有做。

已定【作者 2026-11-28 10:54:59 UTC 直接对 concept B1：「同意 theory 层 declare [[auto_concept_extraction = false]] 允许」；
concept B2 在它的 transcript 里核对过】：在 theory 层写 `declare [[auto_concept_extraction = false]]` 照普通配置项的惯例允许，不特别拦；
之后这个 theory 里每条 lemma 的陈述都不拆。代码本来就是这样，不用改。
（concept B 2026-11-27 02:43 UTC 向作者说过这个打算，当时他没有答。）
与它有关的一条实测（同上）：写在 `context begin … end`（不带 `fixes`、`assumes`）里面的这句 `declare` 是 theory 的声明，
`end` 之后配置项仍是关的。

---

## 2. 往 intro table 的 theory 部分写：只经一个函数

**本质**：先在"还没有这条 fact"的 theory 上把活算完，再把 fact 与结果一次写进去。
"先登记还是先激活"的问题因此不存在。

这一个函数是下层私有的（登记的讨论报告 6.2 里叫 `register_theory`）；2.2 的三个对外的函数都经它写。

### 2.1 为什么

assumption destruction 碰到表里已有一模一样的条目，就不激活
（theory 部分里那条的标记较弱时，只在上下文部分放一条标记较强的）。
所以先进 theory 部分、再去激活的话，下面两种的激活被挡掉：
- 不带参数、不带条件的全局实例（如 `zx : X`）：它的规则就是它的 fact `X zx`，`group (zx.quotient K)` 永远进不了表；
- 不带参数、不定义常量的 family 成员（如 `int.comm_monoid : comm_monoid int.monoid`）。

别的实例不丢：
- 带参数的：交去拆的 fact 里参数是固定的变量，规则里是 schematic 变量，不是同一条命题；
- 带条件的：登记的规则带前提，交去拆的 fact 不带前提。

### 2.2 接口【concept B 与 concept C 约定】

```ML
val fact_context: Proof.context -> thm -> thm * Proof.context
val add_instance_entries: {rule: thm, theorem: thm} -> theory -> theory
val add_system_entries: {rule: thm, safety: safety option} list -> theory -> theory
```

- `add_instance_entries`：`concept_instance` 在第 7 步唯一一次往 intro table 里写的调用。
  - `rule` 是实例的 intro rule；`theorem` 是存着的 `x.of_concept`。不定义常量的成员，两个都是它的 fact。
  - 它登记这条规则（不把它当规则来激活），并激活这个实例。
  - 每种实例恰好给出一条规则；命令不需要从这次调用拿回任何东西。
  - 第 7 步的完整次序在 `CONCEPT_C_INSTANCE_PLAN.md` 5.1。
- `add_system_entries`：concept E 每次导入调用它一次；声明 concept 时视图的 fact `concept (C.q ?c)` 也经它进表。
  一次调用的各条规则都在同一个 theory 上算，结果不随它们的先后变。没有 `activate` 标志：
  带不带前提、前提里有没有 concept 前提，一律拆、激活（3.1）。
  `safety` 给 `NONE` 时，安全标记由声明时的判断定。
- `fact_context ctxt th`：从给的上下文建临时上下文，固定定理的变量；
  实例的隐藏字段字面是 `True` 时消掉前提 `concept t`，其余前提假设。
- theory 层的 `[concept_intro]` 也只经那一个函数写，算法与 `add_system_entries` 相同。
- 导出什么【已定，作者 2026-11-27 04:06 UTC：「A：挡，并且登记时全存。可以」】：
  凡是拆了、激活了的，都导出这次拆放进临时上下文的 intro table 的全部条目，带着规则的前提；
  临时上下文假设不假设东西都一样。
  - 它取代 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 2.2 节"导出什么"里带前提的那一半
    （"只导出结论自己那一两条表项的激活结果"，concept B 2026-11-23 定的）。
  - 为什么：一条规则进 theory 时把它的活做全、结果存全，之后任何地方再碰到一模一样的条目都挡，不丢东西（3.1）。
  - 带条件的实例声明时导出的也照此全存【作者 2026-11-28 14:08:25 UTC 直接对 concept B1 确认：「第 5 条赞同你的意见」；
    concept B1 的意见是确认这个读法：登记规则、导入、声明实例三处用同一个函数、同一条规矩，代码自 `8086e4c` 起就是这样】。
- 对"全存"的两处收窄【已定，作者 2026-11-27 06:04 UTC：「赞同这两处小改」；
  出自讨论报告 `concept_concept_premise_activation_discussion_2026-11-27.md` 第 2.1 节】：
  - **登记时规则自己的变量照证明里那样读**：结构项（剥掉截断之后）的头是 `fact_context` 固定下来的规则自己的变量的节点，
    放进临时上下文的表（它还可以用来证 selector 等式的条件 `concept K`），但不激活。
    证明里同一个节点的变量是 schematic 的，本来就不激活；这样 theory 里存的等于证明里会拆出来的。
    例：`X` 的块里的 `X ?S ⟹ comm_group (X.cen ?S)`，拆 `X.cen S` 得到宿主 `X S`；它放进表、不激活，
    `X` 的激活列表不再被算出来、存下去。对没有 concept 前提的那一种同样生效。
  - **规则自己那一条不随全存再导出一遍**：这次拆的根放进表的条目不导出。
    规则自己的条目本来就由登记放进表、带着登记时定的标记；不带前提的 fact 的根就是它自己；实例的根是它的 `of_concept`，不进表。
    这样用户写的 `[concept_intro]`（不安全）不会被悄悄抬成系统安全。它偏离"全存"的字面，不丢东西。
  这两处对登记规则、导入副本、声明实例三条路一样。
- **登记这条路也改成带着前提走**【作者 2026-11-28 14:24:38 UTC 直接对 concept B1：「赞同把登记这条路也改成带着前提走，与今天定的那两件一起做。
  所以你现在同一个功能搞了好几个写法？这优雅性评审能通过吗？」；它 14:26 UTC 转来】。
  事实（concept B1 读 `f08eeb9`）：进到证明里的带前提的 fact，拆的时候前提一路带在定理上（每一步匹配结论再组合；他 2026-11-26 11:41 UTC 的
  「直接用 RS 应该一切就都能解决了」，匹配代替合一）；但在 theory 里登记（`[concept_intro]` 规则、导入、实例：`activation_entries` 经 `fact_context`）
  仍是固定变量、在临时上下文里**假设**前提、把结论当不带前提的 fact 拆、再导出。那是 2026-11-23（实例）留下的，2026-11-27 保留时没有报给他。
  改法：登记也带着前提走（那里只需要固定规则自己的变量，为了"规则自己的变量上的 fact 只放不激活"那处收窄；
  实例在隐藏字段字面上是 `True` 时消去 `concept t` 的那一步保留），与当天定的两件一起做
  （条目在自己的前提之下化成形式；那些前提在那次化简期间进查找表），这样"假设前提"只在一处有。
  他第二句的责备成立：一件事有两种写法，过不了优雅性的评审，这次改动把它去掉。concept B1 用"改前改后 theory 里存下的东西"对比来核对，有差别就报给他。
- 两处收窄之后还剩的三种【已定，作者 2026-11-28 15:40:08 UTC，见本条末；他 06:04 UTC 让讲过一遍】：
  【concept B1 2026-11-28 14:26 UTC 的更正，作者 14:23:45 UTC 抓到的两处】激活并不给出 `monoid (ring.add R)`
  （一个 concept 的激活列表不收：同一个结构上它经祖先已经给出的 fact、视图的 fact、列表里已有更低的 concept 的 fact 的那个结构上的 fact）；
  "每条这样的规则再存一遍"不对：theory 那一部分一条命题只留一个条目，相同的会并掉。
  这一项准确的说法：`Y ?S ⟹ D u` 这样的条目，前提的 concept 的激活列表里已经带着；intro table 靠比命题看不出来，因为激活列表是另一处存放。
  每条这样的命题只存一次。作者同一条里问：把要存的每个条目与前提的 concept 的激活列表比一比（并丢掉重言式），
  能不能不拆前提就去掉这三种。查的结果与他的决定在下面。
  **查的结果**【concept B1 2026-11-28 15:02 UTC 报；两个只读的 Opus agent 各自独立，答卷在 `ai-artifacts/concept_stored_twice_question_2026-11-28/`；
  它们的例子 concept B1 都跑了，`hook/probe_kinds/Kinds_Probe.thy`，在 `5f7d979` 上】：
  - "又存了一遍"这个说法不准：相同的命题存的时候会并掉；这些条目多数在表里别处并**没有**（第一种在激活列表里，搜索从不读它；
    第二种是有意不进表的；第三种哪里都没有），而且每一组不同的前提各存一套。
  - 第三种不只是重言式：实例 `nm` 带条件 `kc (mk t)`，登记 `kc (mk ?t) ⟹ grp (nm ?t)` 存下 9 个条目：规则本身、`kc (mk ?t) ⟹ kc (mk ?t)`、另外 7 个；
    后 8 个正是 fact `kc (mk ta)` 单独在上下文里给出的全部。同一条规则多一个前提 `r1 ?t` 又多存 9 个。
  - 第二种：登记 `concept (nw ?K) ⟹ grp (nc (nw ?K))` 存下 `concept (nw ?K) ⟹ grp (nw ?K)`，即 `nw` 的 `of_concept`，
    而作者 2026-11-21 08:27 是把它留在表外的。
  - 第一种不需要视图：`kc ?K ⟹ grp (nc (tag ?K))` 存下 `kc ?K ⟹ grp (tag ?K)`，它是 `kc` 的激活列表里的一项。
  - 同一个目标带不带第三种条目搜索，结果相同。
  - **已定**【作者 2026-11-28 15:40:08 UTC 直接对 concept B1，对"采纳这条规矩"：「赞同采纳这条规矩」；它 15:40 UTC 转来；下面的表述是 concept B1 的】。
    两个 agent 各自建议、concept B1 也建议的那条规矩：拆一条带前提的 fact 时，产物若是这条 fact 自己的某个 concept 前提
    （或加强之后的它），这一步什么都不产出（不放、不激活、不往下拆）；进来的那条 fact 本身除外；各处一样；
    与"登记这条路也带着前提走"一起做（它要读定理上的前提）。它去掉第二、三种连同它们下面的一切；
    第一种（前提的 concept 的激活列表里的项）留作残余，等第一个真的库上量；"先拆前提"仍不采纳。
- **代码里的一处缺口**【concept B1 同一条；早已定的事没有实现，不用问作者】：视图的规则在 `5f7d979` 上并不在 intro table 里
  （`add_system_entries`、`add_instance_entries` 在 `contrib/concept` 里没有调用者）。上下文里有 fact `kv2 svv` 时 `concept_fact` 证不出 `kc (kv2.vw svv)`。
  concept B1 问了 concept A1：是否由它在 `Concept_Package.Declared` 上的函数里登记每个视图的规则与 fact `concept (C.x ?c)`。
  这样作者 2026-11-27 05:14 的那句（视图的 intro rule 进表时结论也被拆、激活）就由那一个登记函数对所有登记一并成立。
  【concept B1 2026-11-28 15:09 UTC，工作副本里写好了，没有提交】调用者是 intro table 在钩子 `Concept_Package.Declared` 上的那个函数
  （concept A1 同意由这一侧调）：它做完激活列表之后，经 `add_system_entries` 登记每个视图的规则与 fact `concept (C.q ?S)`。
  【它实测】theory 里有了 `concept (kv2.vw ?S)`、`kv2 ?S ⟹ kc (kv2.vw ?S)`，以及因为每次登记都拆结论而来的 `kc` 在视图上的列表项（都在 `kv2` 之下）；
  有 fact `kv2 svv` 时 `concept_fact` 证得出 `kc (kv2.vw svv)`。12 条检查通过。
  前提推得出、但不在规则自己的变量上的东西仍被再存一遍。
  经过视图的（`Y ?S ⟹ comm_group (X.cen (Y.x ?S))` 把 `X` 的列表在 `Y.x ?S` 上再存一遍，它本来在 `Y` 的列表里）；
  里层实例的 `of_concept`（`group.sub` 的实例上下文里关于 `center` 的 lemma 存下 `group.sub.of_concept`）；
  经过子句的重言式（`Y (up ?S) ⟹ Y (up ?S)`）。它们只多花工夫，证明里拆同一条定理也产生它们。
  可以再加的一步：登记规则、导入副本时先把 concept 前提自己交给 assumption destruction，再拆结论，只导出结论多出来的。
  代价：推翻"登记时前提不拆"（旧文件第 2.2 节，concept B 2026-11-22 的设计）；每次登记多一趟遍历；声明实例那条路用不了；
  theory 里存的比证明里拆出的略少。讨论小组与 concept B discussion 建议现在不加，等旧文件那个探针比过"前提拆"与"不拆"再定。

### 2.3 存下的东西会过时【已定：接受】

- 一条 fact 已经在 intro table 的 theory 部分里，后来的声明不重做它的激活。
  【作者 2026-11-27 04:07 UTC：「接受存下的东西会过时」；04:25 UTC 对"后来的声明不重做早先 fact 的激活"：「是的」。】
  例：`comm_monoid int.monoid` 已由更早的实例放进表；
  后来 `concept_instance int: comm_monoid rewrites e: "Units int.monoid = int_units"` 的激活被跳过，
  `group int_units` 进不了表。
  带前提的条目全存之后同样：登记之后，后来的 theory 又加了 extraction rule 或实例，早先存下的不更新。
- 激活列表也是这样：只在声明 concept 时写一次（`declare_activation`），之后不改；
  concept 声明之后才声明的 extraction rule 不补进它的列表（旧文件第 2.3 节的"限制"）。
  **不补做，已定**【作者 2026-11-29 10:30:46 UTC，对"后来声明的 extraction rule，要不要对早先的东西补做"：「赞同不补」；
  他 2026-11-27 05:16 UTC 问过，concept B 当时建议不补做】。补救是库里把 extraction rule 声明在用到它的 concept 之前。
  例外只有向前用的规则（3.5：声明时对已经存下的条目补上它的结果，他 2026-11-28 10:54:46 UTC 定的）。
- 【没有定，在讨论；concept B1 2026-11-28 08:57 UTC 转来，作者直接对它说的】第一个前提是 concept fact 的 `[concept_extraction]` 规则：
  作者 08:28:44 UTC：「此时直接把此 rule 的结论加入到 the concept 的激活列表中可以吗？有意义吗？会好吗？」
  concept B1 提醒他 2026-11-21 16:31、16:53 的决定（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.3 末项：
  带一个 concept 前提的 `[concept_intro]` 规则不进激活；他当时「赞同」），并建议不做。
  作者 08:51:53 UTC：「具体的代价是什么呢？我们可以对 concept intro table 中的已有条目进行补充激活。请顺着这个思路启动
  an Opus agent team 讨论一下看看是否有望支持，`grp G ⟹ grp (center G)` 之类会导致停机的必须被考虑。我感觉这个功能还是很强大的，
  也许还是可以讨论一下？也许用已有的 assumption destruction 策略还是可以保持停机的？也许我们需要一个检查这种朴素递归的方法？
  也许是用 size？或者别的更有效的方法？当然我们现在有宽度限制，停机本身应该是不难的，但我希望还是能阻止一些类似于
  `grp G ⟹ grp (center G)` 的无意义的循环？」
  讨论小组 08:55 UTC 起跑（concept B1 起的）：Workflow `wf_0b9cb20a-d46`（三个任务相同的设计者、三个审查者、一个报告者；Opus，只读）。
  brief `ai-artifacts/concept_forward_rule_activation_discussion_brief_2026-11-28.md`；
  报告将是 `ai-artifacts/concept_forward_rule_activation_discussion_2026-11-28.md`。
  它若被采纳，会连带回答上一项（后来新增的要不要补做激活）。
  **讨论回来了**【concept B1 2026-11-28 10:07 UTC 转来；讨论里没有人跑程序；什么都没有定】：
  报告 `ai-artifacts/concept_forward_rule_activation_discussion_2026-11-28.md`（设计与审查在 `ai-artifacts/concept_forward_rule_discussion_2026-11-28/`）。
  它的回答：可以支持，但有限制。它建议的形状：
  - 第一个前提是 concept fact 的 `[concept_extraction]` 规则，成为 assumption destruction 在一条 concept fact 上的一步，与实例的 destruction lemma 并列；
  - 激活列表**不动**（算列表时这类规则关着）；
  - 新加一条运行时的检查"一条链上这类规则至多用一步"（记录里一个标记；一个审查者提的，没有人审过）；
  - 声明这样一条规则时，把已经存下的条目用它补全（每条存下的条目加一个布尔字段）；合并进来的 theory 由 `Theory.at_begin` 补全。
  它说声明时的检查与按 size 的度量都行不通：`grp G ⟹ cgrp (center G)` 与 `grp G ⟹ grp (center G)` 的递归形状相同（`cgrp` 在 `grp` 之下）。
  它的 7.1 节列了 14 项要作者定的；concept B1 在向他报。
  **作者定了两件**【2026-11-28 10:54:46 UTC 直接对 concept B1；concept B2 在它的 transcript 里核对过】：
  - 「"向前用规则"要推进」。讨论报告里的这个功能要做。它只在报告的意义上重开他 2026-11-21 16:53 的「赞同」：
    向前用是每条规则用一个 attribute 各自选的；单是一条 `[concept_intro]` 规则仍然不向前用【后半是 concept B1 的读法】。
  - 「为这类规则放宽 11-27 04:25 的「后来的声明不重做早先 fact 的激活」」。所以对这类规则，声明时把已经存下的条目补全
    （报告的 2.6 节，它 7.1 节的第 10 项）。别的东西仍照本节上面的规矩：存下的不重做。
  还没有定的：这类规则向前能接多远（报告第 7 项"一条链上这类规则至多用一步"，他 10:54 UTC 问「是什么意思？这里"链"是什么？」，
  concept B1 在答；还是允许不同的规则接起来）；报告的其余各项（前提与结论的形状、向前不意味着向后、算列表时这类规则关着、
  用 `Theory.at_begin` 加一份记录来合并、两处写明的缺口、对用户说什么）。
  关于"一条链上这类规则至多用一步"【concept B1 2026-11-28 11:12 UTC 转来】：它向作者讲了"链"是什么、这条检查的意思与代价
  （两条这类规则不能向前接起来；同一条命题因来路不同而被区别对待；不告诉用户；有三种情形仍会多走一层；没有人审过）。
  作者 11:07:11 UTC：「我感觉代价有点大，对功能性是有影响的；但我不确定。我不是很想做决定，我建议你启动 Opus agent team 去迭代设计与讨论，
  寻找最佳最优雅的方案」。
  小组 11:10 UTC 起跑（concept B1 起的）：Workflow `wf_7e4a3a46-08d`，至多三轮，每轮三个设计者、两个审查者，最后一份报告；只读。
  brief `ai-artifacts/concept_forward_rule_composition_brief_2026-11-28.md`；报告将是 `ai-artifacts/concept_forward_rule_composition_design_2026-11-28.md`。
  施工：concept B1 先在开发副本里做原型；运行时的那条检查与存下条目的布尔字段两处没有人审过，作者下令的话它起评审小组。
  写进哪一份计划还没有安排；在安排之前，这个功能定下来的各项记在本项。

### 2.4 没有定的

- 导入的副本带哪个安全标记：只定了接口（`safety option`），带原件的标记还是交 `NONE`，由 concept E 选，还没有选。
  副本要不要记位置也没有定。
  concept E 的初步倾向（2026-11-26，不是定论）：带原件的标记；位置记做出这条副本的那条命令的位置。

---

## 3. 带前提而结论是 concept fact 的 fact

分两种，看前提里有没有 concept 前提（什么算 concept 前提，照作者 2026-11-23 定的，旧文件第 2.2 节）：
- 没有的，如 `P x ⟹ X (f x)`、`⋀i. i ∈ I ⟹ X (G i)`：一条带条件的 concept fact。
- 有的，如 `group ?G ⟹ comm_group (center ?G)`、`Y ?S ⟹ X (g ?S)`：一条规则，由一个结构造另一个结构。
  在 concept 的块里证的每条 `[concept_intro]` lemma（带着前提 `C ?S`）、带宿主前提的导入副本都是这一种。

### 3.1 方向

- **没有 concept 前提的**：始终拆、始终激活，证明里、theory 里登记、导入都一样，与不带前提的 fact 同样对待，也计数。
  【已定，作者 2026-11-27 04:12 UTC：「对于条件中不带有 concept facts 的 concept facts 我们始终可以安全地拆解与激活」。】
- **有 concept 前提的**：也处处拆、激活，与没有 concept 前提的同样对待。
  【已定，作者 2026-11-27 06:04 UTC：「赞同有 concept 前提的 fact 也处处拆、激活；赞同这两处小改」
  「我 04:07 对另一种接受的代价，对这一种也接受」。它改掉他 2026-11-22 03:57 的线（登记与导入时只进表）。】
  - 登记时怎样导出，连同两处收窄，见 2.2。
  - 会停、不会得出错的定理（讨论报告第 1、7 节）：登记时只把规则的结论拆一次、激活一次，
    没有哪一步把规则再用到别的 fact 上。2026-11-20 讨论的不停机是把规则本身往前用，是另一回事。
  - 接受的代价：表变大、构建变慢、存下的会过时（2.3）。
    concept B discussion 把他的话读作也接受了另两条，06:05 UTC 向他说了这个读法：
    不设上限的地方变多（每条这样的规则登记时多一趟不设上限的遍历）；
    一种罕见的、不计数的倒着搜索的回退，记作已知的限制（下一条），不设防。都没有量过，在第一个移植过来的库上量。
  - **已知的限制：经存下的条目倒着搜索时的回退**（讨论报告 2.2；搜索计划已冻结，所以记在这里，concept A1 的缓存计划指过来）。
    登记时存下的条目 `user` 是假，搜索用它们不计入 `concept_fact_user_limit`；
    concept 前提成为新目标而不是条件，生效距离不涨，`concept_fact_max_leaps` 也不管；
    管得住它的只有深度上限 `concept_fact_max_search_distance`（默认 100），这个深度在嵌套的搜索里接着数【concept A1】。
    通常前提 `C ?S` 在光秃秃的变量上，倒着走的目标越来越小，没有事。
    出事要这样的规则：concept 前提说的项比存下的结论更大。例：`X` 有 header 假设 `Y (up (X.base S))`，实例 `xi` 把 `base` 设成 `S`；
    规则 `Y (up (up ?S)) ⟹ X (xi ?S)` 与 `Y (up (dn ?S)) ⟹ X (xi ?S)` 存下 `Y (up (up ?S)) ⟹ Y (up ?S)` 与
    `Y (up (dn ?S)) ⟹ Y (up ?S)`；目标 `Y (up w)` 两条都对得上，每层分出两个不同的目标，到深度上限之前成倍展开，不出声。
    只有一条这样的规则时是一条直线，多走几十步。这一类今天经带条件的实例已经存在，现在每条这种形状的用户 lemma 都够得着。
  - 实现上的要求（讨论报告 2.3）：各处的遍历对带前提的节点一样对待（证明里、内部调用、判断宿主前提、
    声明 concept、登记、导入、声明实例），带前提的激活结果也做它们的后续工作；
    否则同样两句话先后不同会得出不同的 fact。叶子 `Rule` 与各处"有没有 concept 前提"的判断从 assumption destruction 里去掉。
  - 遍历放进表的条目带什么标记【concept B 的实现，2026-11-27 06:13 UTC；由已定的东西推出，没有另报作者】：
    不带前提的条目是系统安全，与今天一样；带前提的条目在运行时是不安全。
    依据：作者 2026-11-26 对带前提的 fact 的底线「赞同 进表当一条不安全的规则」；
    搜索计划 2.3：一条条目的前提只是充分的，除非声明时的判断说不是，而运行时没有那个判断。
    做法：`put_entries` 自己从 fact 算标记，调用处不再传；补强仍从它定另添那一条的标记。
    （现在 `visit_fact` 一律按系统安全放，对带前提的不对。）
    例：`assume "⋀i. i ∈ I ⟹ grp (F i)"` 放 `?i ∈ I ⟹ grp (F ?i)` 为不安全，在这个前提之下激活出的也是不安全；
    `assume "grp G"` 放 `grp G` 为系统安全。
    theory 层：登记时存下的条目带声明时的判断给的标记；concept A1 的那个判断写出来之前先记不安全。
    规则自己那一条留着用户给的标记（2.2 第二处收窄）。
- 碰到表里一模一样的条目就挡，带前提的条目也一样；规则进 theory 时把活做全、结果存全（2.2），所以挡了不丢东西。
  【已定，作者 2026-11-27 04:06 UTC：「A：挡，并且登记时全存。可以」。作者 2026-11-21 09:33 的规矩因此照字面不变。】
  例：theory 有 `lemma r [concept_intro]: "r0 x ⟹ kc (mk x)"`；证明里 `assume "⋀x. r0 x ⟹ kc (mk x)"` 碰到 `r`，什么都不做，
  它要的 `r0 ?x ⟹ grp (kk ?x)` 等已经随 `r` 的登记存在 theory 部分里。
- 全存的代价【作者 2026-11-27 04:07 UTC：「接受表的大小」「接受构建时间」「接受存下的东西会过时」】：
  - theory 部分变大：评审团队的 Python 模型里，一条登记存全之后从 1 条变成约 87 条或 141 条；
  - 每条登记多做一次拆和激活；
  - 存下的东西会过时（2.3）。
  这些代价都只关于 intro table：登记时的拆不起名字、不挂 `[intro!]`、不作 notation 的来源；
  间接受影响的只有读这张表的搜索。真实的库上都没有量过，原型里量。
  讨论小组还推过一条、concept B 没有核：目标的写法化简不动、而存的是化简过的写法时，对不上存下的条目。
- 带前提的不挂 `[intro!]`【已定，作者 2026-11-26 11:40:49 UTC】。
- 做法【讨论小组的结论】：每一步只读结论，前提跟在后面带着走；停机的设计（旧文件第 4A 节）不用重做。
  步子是"在结论上做匹配，再复合"，不是直接的 `RS`：`RS` 做合一，会把 fact 自己的变量也实例化。
  例：fact `P ?K ⟹ sub group H ?K` 与规则 `sub group ?a (center ?b) ⟹ group (center ?b)`，`RS` 把 `?K` 换成 `center ?b`。
  这与作者说的"直接用 RS"不同；concept B 2026-11-26 16:17 UTC 向他说过，他没有单独答。
- "是不是同一条"按整条命题认：`P ⟹ C t`、`Q ⟹ C t`、`C t` 是三条。【讨论小组的结论】
- 拆出的结果里，前提的变量在结论里不出现了的，留着，不丢。
  【已定，作者 2026-11-27 05:05 UTC，对 `?i ∈ I ⟹ group K`：「也是很重要的，只要能证明 I 非空就能得到 `group K`」
  「我建议不丢弃。这样的条目要留着」。】
  例：`assume "⋀i. i ∈ I ⟹ sub group (H i) K"` 拆一步得到 `?i ∈ I ⟹ group K`，它进表；
  搜索用它证 `group K` 时把 `?i ∈ I` 留给用户。
  各处都不筛：证明里、内部调用、声明实例、登记与导入都一样。
  【已定，作者 05:13 UTC：「赞同"各处都不筛"，因为各处必须一样」
  「可以推翻 前提里的变量在化简后的结论里不出现的那种不进 intro table」。】
  被推翻的是搜索计划 2.1 的那一条（那里记的是作者 2026-11-20 17:14「先全部按你建议来吧」；
  例 `P ?a ⟹ lattice int.order`，现在进表）。那份文件归 concept A1，已告诉它。
  "结论的结构项剥掉截断之后头是 schematic 变量的不进表"是另一条，不变。

（这一句已过时，是 2026-11-27 改之前的代码：带前提的不分两种，都只作为一条不安全的规则进表，不拆、不激活。
自 `8086e4c` 起带前提的 fact 照 3.1 拆、激活。）

### 3.2 针对 `concept _` 的 simproc 允许条件【已定，作者 2026-11-27 03:20 UTC】

**本质**：selector Simpset 里针对 `concept _` 的 simproc（`condition_proc`）与别的 concept 目标同样处理。
它跑同一个搜索、用同样的上限；推导留条件时交回带条件的改写 `R₁ ⟹ … ⟹ (concept t ≡ True)`，条件由化简器去证。
不另设限制（此前它只接受不留条件的推导；作者说的"生效距离限制为 0"指的就是那一条）。

- 起因的例子：`assume "⋀G H. P G H ⟹ W (sub.group G H)"` 激活出的条目停在 `monoid.truncate (sub.group ?G ?H)`，
  因为截断等式的条件 `concept (sub.group ?G ?H)` 只在 `P ?G ?H` 之下成立；目标 `Q (h (sub.monoid G H))` 对不上它。
- 搜索一侧【concept A1 2026-11-27 答复，它的地方】：`condition_proc` 改调普通的入口
  `Concept_Search.search {max_distance = NONE}`，上下文就是化简器交来的那个，外面不加任何 handler；
  再 `prove` 得到 `R₁ ⟹ … ⟹ concept t`。
  这个入口现在就有；在化简里、在一个搜索之内带条件地调它，要等 concept A1 手头这一批改动
  （`CONCEPT_FACT_CACHE_PLAN.md` 4.2、4.4）提交后才对。在那之前 `condition_proc` 不动。
  `concept_instance` 判断宿主前提的那一步仍要不留条件的推导，`search_unconditional` 为它留着。
- 它帮得上的只是"条件正好是化简器手里假设着的前提"的情形。
  留下的若是实例的普通 `if` 条件（如 `closed`），selector Simpset 从空的 simpset 起建，仍证不出，等式照样用不上。

搜索的距离上作者同日另定的与在讨论的（搜索归 concept A1，原话已转给它）：
- 【已定，03:34 UTC】生效距离最小是 0 时也取"或"；有不留条件的方案就提前结束、只取它；队列里不留条件的分支优先。
- **生效距离 0 上的收集不受 `concept_fact_user_limit` 打断**【已定，作者 2026-11-29 11:01:58 UTC：「赞同距离 0 上收集并列解法时，不受用户规则上限打断」】。
  第一个方案留了条件、生效距离是 0 时，搜索把距离 0 的分支都走完、收齐打平的解法；距离 0 上因此没有"停止收集"的 warning
  （与作者 2026-11-24 04:04 UTC 定的"生效距离 0 上不发 warning"一致）。归 concept A1 做，随"距离 0 也取或"一起。
  - 停机靠深度上限（`concept_fact_max_search_distance`）：收集只走生效距离不超过第一个方案的分支，会产生新目标的一步到深度上限就不走，一个目标只展开一次。
  - 代价【concept A1 实测，`ai-artifacts/concept_A_prototype/never_cut_probe/never_cut_probe.out`】：
    一个目标上有两条以上标了 `!`、留条件、各自造出新目标且永不闭合的用户规则时，工作量每多两层四倍：
    深度上限 6 / 10 / 14 / 18 时展开 127 / 2047 / 32767 / 524287 个目标，25 毫秒 / 0.29 秒 / 5.9 秒 / 89 秒；默认的 100 层实际上跑不完。
    只有一条这样的规则时 101 个目标、21 毫秒自己停。同类的不带条件的规则在提交过的代码里已经如此（它们不计入用户规则的上限）。
  - 本包自己启动的里层搜索都不留条件、从不计数；别的 ML 代码在这种收集里启动一个留条件的搜索时仍会计数，作为契约写明（ML 层的调用方可信）。
- **一次调用展开的目标数的上限**【要做，已定：作者 2026-11-29 11:19:19 UTC「先设计这个上限（代码评审一结束就起设计小组）」；
  设计没有定，归 concept A1 的搜索计划，由它起设计小组；它那一批"消条件在搜索的那一层里跑"的代码与这个上限一起提交】。
  - 提议的形状：各层搜索共用的一个计数；到数时照用户规则上限的做法（没有方案就失败并报告，已有方案就交回已收到的）。它管的是工作量（每个目标约 0.2 毫秒）。
  - 深度上限留着、默认值可以调低：它让一条走不通的分支自己死掉、搜索转去别处【concept A1 实测，`ai-artifacts/concept_A_prototype/depth_probe/depth_probe.out`：
    一条无限展开的不带条件的规则旁边有一个留条件的方案，深度上限 100 时 51 个目标、11 毫秒后找到；10000 时 30 秒没跑完】。
  - 没有定的：`concept_fact_user_limit` 留不留；默认值（concept A1 的测试里每次调用至多展开 31 个目标）；距离 0 上到数时发不发 warning；预算用完时交不交回"目前最好的解法"。
- 队列的次序（不改）：按（生效距离、留条件的规则数、用过的规则数、进队先后）取，同一档之内一层一层走。
  生效距离 0 的一档要先走完才能交出距离 1 的解法：这出自结果的定义（搜索计划 4.2，取生效距离最小的解法），不是次序造成的。
  把"用过的规则数"提到"留条件的规则数"前面会破坏内核的不变式"一个目标的第一个解法就是最经济的"。
- 【已定，作者 2026-11-27 06:04 UTC】不安全的规则继续加 1：
  「然后按这个方案来，我就不反对继续惩罚 unsafe rule 了」
  （"这个方案"是走一步时消掉规则的条件，`CONCEPT_FACT_CONDITION_PLAN.md`）。
  他 03:30 UTC 提过去掉（「也许我们不应该惩罚不安全规则」）；讨论小组（Workflow `wf_f1f99220-a4b`，
  报告 `ai-artifacts/concept_unsafe_penalty_discussion_2026-11-27.md`，没有人跑过程序，concept A1 核过搜索一侧）不建议去掉：
  去掉之后，一条只是充分的 `[concept_intro]` 规则在目标自己的 concept 上单独胜出，挤掉低一层的正确路线，
  "或"只连生效距离相同的推导，救不了（报告 3.1，例 `comm_ring (zmod 4)`）。
  `[concept_intro!]` 因此照旧有用，报告第 11 节第 5 问不用答了。
- 【等作者定】报告第 11 节另两件：距离 0 上收集被上限打断时发不发 warning（上一条）；
  "某个目标的第一个解法生效距离是 0 时不记别的解法"的规矩在里面的目标上改不改
  （小组建议一律改成"第一个解法留了条件就记打平的"；归 concept A1 做）。
  例（搜索计划的）：`A` 在距离 0 上有两条 `!` 规则，条件 `c₁`、`c₂`；`B` 由一条不安全的规则证，条件 `c₃`；现在交回 `c₁ ∧ c₃`，一律记则是 `(c₁ ∨ c₂) ∧ c₃`。
  **已定：一律记，顶层与里面的目标一条规矩**【作者 2026-11-29 11:21:17 UTC，对这条建议：「赞同你的建议」】：
  任何目标，只要它的第一个解法留了条件，就把打平的解法也记下（内核里"第一个解法的生效距离大于 0"换成"第一个解法留了条件"）；归 concept A1 做。
  它取代作者 2026-11-21 02:23 定的"第一个解法生效距离是 0 的目标不记别的解法"。
  代价：方案数更容易到 `concept_fact_max_solution_number`；显示 n 个解法时建证明要走至多 2^(n-1) 遍。
- 【读代码确认，concept B 与讨论小组各读过】selector Simpset 证不了是"或"的条件：
  它清掉了改写规则（`Simplifier.clear_simpset` 只留 `mk_rews`、项序、subgoaler、solver），
  HOL 的 solver 只做自反、`True`、前提、`assumption`、`FalseE`、`conjI`。条件是"或"时这条带条件的改写不出声地用不上。
  距离 0 取"或"之后就会有这样的条件。补法（没有定，改的是 concept A1 的 `put_selector_simpset`）：加一步 solver，先试左支、再试右支。

照搜索计划 4.2 现在的定义手算的（没有跑过）：
- 起因的例子里，经这条 fact 的推导生效距离是 1：它按不安全的规则进表，不安全加 1；`W` 是 `group` 或其祖先时 concept 距离是 0。
  `sub.group` 自己的规则另要 `group ?G`，例子里没有东西证它，所以不成推导。
  交回的就是经这条 fact 的推导，条件 `P ?G ?H` 交给化简器。
- 仍化不开的一种：fact 里的 `G` 是上下文固定的变量，不在 `⋀` 之下，
  如先有 `assume "group G"`，再 `assume "⋀H. P G H ⟹ W (sub.group G H)"`。
  这时 `sub.group` 自己的规则给出生效距离 0 的推导，只有它被交回，留下的是 `sub.group` 的各条 `if` 条件，
  在前提 `P G H` 之下证不出。去掉"不安全加 1"也修不好它（讨论小组的报告 3.3，手算）；
  修它的是走一步时消掉条件的方案：条件 `P G H` 正是化简器手里假设着的前提（`CONCEPT_FACT_CONDITION_PLAN.md` 第 1 节）。
- 仍化不开的另一种（带前提的讨论报告 3.4）：视图被整块填成别的结构时，如 `assume "⋀K. P K ⟹ Z (z K)"`，
  条件 `concept ?K` 没有可用的条目：关于 `?K` 的只有 `P ?K ⟹ group ?K`，它的结构项是 schematic 变量，不进表。

### 3.3 没有定的

1. （2026-11-27 06:04 UTC 定了：有 concept 前提的 fact 也处处拆、激活，见 3.1 与 2.2。
   还开着的只有 2.2 末条：两处收窄之后剩的三种，要不要再加"先拆前提、只导出结论多出来的"。）
   依据是讨论报告 `ai-artifacts/concept_concept_premise_activation_discussion_2026-11-27.md`
   （Workflow `wf_26720849-7c4`；没有人跑过程序，导出那一步的代码还没有写；concept A1 核过其中关于搜索的说法）。
   它更正 concept B 的一句话："assumption destruction 从不查 intro rule"只对往前用成立；
   它查表里有没有一模一样的条目，化简条件时还倒着搜索这张表。
   旧文件里随之过时的：第 2.2 节"用户登记的、导入进来的有 concept 条件的规则登记时不激活：后果与补救"、第 8 节第 18 项。
2. （2026-11-27 05:13 UTC 定了：各处都不筛，见 3.1。）
3. （2026-11-27 05:05 UTC 定了，见 3.4；编号留着，别处引用第 5、6 项。）
4. （2026-11-27 05:05 UTC 定了，见 4.2 末条。）
5. **已定：带前提的条目化简时把它自己的前提假设上**【作者 2026-11-28 13:13 UTC：「赞同，要假设自己的前提」】。
   条目进表前要把结论里的结构项用 selector Simpset 化成标准写法；这次化简在"条目自己的前提是化简器手里的前提"的上下文里做。
   例：条目 `P G ?H ⟹ comm_group (sub.group G ?H)`；要化 `sub.group G ?H` 得先知道它是合法的结构，而 `sub.group` 自己的规则说只有 `P G ?H` 成立时才是；
   假设上之后，里面的搜索碰到条件 `P G ?H` 一查就在手上的前提里（`CONCEPT_FACT_CONDITION_PLAN.md` 4.2），证得出。
   它是对的：条目本来就是"在这些前提之下结论成立"，在同一个前提之下把结论换一种写法，前提仍留在条目上。
   代码：现在 `Form.of_thm` 只固定变量、不假设前提；要改成像 `Concept_Type.selector_simplify` 那样把前提加进化简器的前提。归 concept B1，还没有做。
   3.2 起因的例子靠它与消条件两样合起来修好。
   作者 13:13:53 UTC：「而且这不就是 simplifier 的默认行为吗？会把前提加入进 the simpset 里」。是的：把 `A ⟹ B` 整条交给化简器时它就这样做；
   今天的代码没有走那条路，`Form.of_thm` 只把结论里的结构项单独拿出来做改写（`Conv.concl_conv` 里调 `Concept_Type.selector_conv`），
   前提没有经过化简器。这一条就是让这一步的效果与化简器的默认行为一致。
   **拆 fact 时前提怎样带着：统一成"带在定理上"**【作者 2026-11-29 06:13:05 UTC 直接对 concept B1，对它的建议（不改成在临时上下文里假设）：
   「按你建议来」；concept B2 在那份 transcript 里核对过】。
   **算一个 concept 的激活列表也照此做**【作者 2026-11-29 06:27:26 UTC 直接对 concept B1，对"统一成带着前提，并前后比对测试里的每一份列表"：「好」；核对过】：
   `declare_activation` 不再在临时上下文里假设 `C S`、拆完再导出，而是把每条陈述的定理 `C ?S ⟹ …` 交给登记规则的那个函数拆，前提带着；
   本包里再没有一处是把要拆的东西的前提假设下来的。与今天唯一的差别：一条不提 `S`、而 theory 里已经不带前提地有了的结果，今天不进列表，带着前提时是列表的一项。
   【concept B1 2026-11-29，工作副本里做了，没有提交】前后两份代码在 13 个 session、127 个 concept 声明、155 个条目上逐项比对：每一份激活列表都一样，次序也一样。
   **规则的前提是 `⋀i. i < n ⟹ kc (F i)` 这类时登记出的条目少改写一些：要在 condition solver 里修，不许绕**【作者 06:13:44 UTC 直接对 concept B1，
   对"只在化条目与消条件这两个时刻就地按假设的意思做"：「反对。此时的问题是我们的 condition solver 的设计有缺陷，应该修复此缺陷而非绕过」】。
   即 `CONCEPT_FACT_CONDITION_PLAN.md` 第 5 节第 1 条的限制要去掉（concept A1 的小组在设计）；concept B1 这一侧不另加修补。验收的例子：它的 `hook/probe_own` 的 T9。
6. 3.2 末尾两种仍化不开的情形要不要管。
   对第一种 concept B 提过一个补法：条件字面上就是化简器假设着的前提时，在搜索里算已关掉（2026-11-27 03:17 UTC）。
   "不安全的规则加不加 1"的讨论小组把它定在"走这一步的时候"：这一步就不算带条件，
   于是"有不留条件的方案就提前结束"取它，`W` 是什么都修得好（报告 3.3，手算，没有做过原型）。
   它偏离搜索计划 4.2 的一句「排序从不看条件的内容；一条规则算不算带条件，只看它的陈述」。
   【已定，作者 05:13 UTC：「可以作为一个优化但不能依赖。我们的设计要在及时没有这个优化的时候也能工作」。】
   这一句后来被取代：作者 05:41 UTC 提出"走一步时消掉规则的条件"，06:04 UTC 说「按这个方案来」；
   07:42 UTC 把"后一句是否取代前一句"交给 concept B discussion（「交给你自决了」），定为取代。
   所以消条件是设计的一部分，3.2 起因的例子靠它修好，不另记成已知的限制。现行写法在 `CONCEPT_FACT_CONDITION_PLAN.md`。
   下面几行是那份方案的来历。
   【作者的提议，没有定】2026-11-27 05:41 UTC：「我在想，如果我们升级 concept_fact，对 rule 上每个条件用一个非常安全快速的
   simp 之类的 tactic 尝试消一下，如果能消除就不算带有条件了，你觉得如何？」
   concept B discussion 05:43 UTC 的看法（不是决定）：赞同，做成设计的一部分；上面那条优化是它的特例，采纳之后这个例子按设计化得开。
   要定死的：tactic 是固定的、小的，不用用户的 simpset
   （三档：只查条件是不是化简器的前提或上下文已有的 fact；再加 selector Simpset 现有的 solver；再加固定小 simpset 的改写、带步数上限；
   建议先做前两档，量过再说第三档）；带 schematic 变量的条件不消；结果依赖上下文，缓存要记用到的前提。
   代价：每展开一条带条件的规则多一次尝试，没有量过。可选的延伸：条件化成 `False` 的路线丢掉。
   它改掉搜索计划 4.2 的那一句，和作者 2026-11-20 14:49 赞同的"搜索中别的分支上的条件不化简"。
   05:44 UTC 请 concept A1 从搜索那一层说可行性与代价，等它答。
   concept A1 04:59 UTC 补的两点：
   - 搜索的内核不用改；要带上"这个前提是被一条假设关掉的"的是搜索那一层的 `rule`、`solution_of` 与 concept B 的 `goal_thm`。
     开发副本里搜索已经拿着化简器的前提（`local_prems`）。
   - 比的是写法（`aconv`）：一边是化简器存下的前提（它自己改写过之后的样子），一边是规则的前提照匹配代出来的样子。
     两边写得一样才帮得上；条目在自己的前提之下化简时是不是一样，取决于条目与它的前提进表时怎样规范化（第 5 项）。

### 3.4 结论头上的 `⟶` 与有界量词：用带多个前提的 extraction rule 打开【已定，作者 2026-11-27 05:05 UTC】

**本质**：`⟶`、`∀i∈I` 不写死在代码里，各由一条 extraction rule 打开；规则多出来的前提留在拆出的结果上。

- 起因：`assume "∀i∈I. group (G i)"` 现在什么都拆不出。
  作者 04:48 UTC：「我们需要一个通用的机制，你觉得这里适合一个 concept extraction rule
  `∀i∈I. P i ==> ⋀i. i ∈ I ⟹ P i` 吗？」；concept B 04:53 UTC 答适合并列了四条代价，他 05:05 UTC 逐条：「接受」。
- extraction rule 的形状放宽（改掉 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 4 节"恰好一个前提"与表里末一种拒绝）：
  - 第一个前提是拿来匹配进来的命题的那一个，按它用 Net 匹配（不变）。
  - 后面可以再有前提；它们原样留在拆出的结果上，结果因此是一条带前提的 fact。
  - 结论里的变量要出现在某一个前提里，不再限于第一个。结论的头是变量时，仍须出现在第一个前提里（不变）。
  - 两个以上前提不再报错；没有前提仍报错。
    【作者：「接受这改了你 2026-11-21 批的形状，和报错文案里 "must have exactly one premise" 那一组：
    两个以上前提不再报错，没有前提仍报」。】
  - 没有前提时的文案【作者 05:13 UTC 批准，逐字】：
    `Users are not allowed to declare a concept_extraction rule without a premise. Your "<rule>" must have at least one premise`
  - 规则恰好一个前提时，别的各句照 2026-11-21 批的原文，一字不改。规则有两个以上前提时（concept B 拟）：
    - 【作者 2026-11-27 06:34 UTC 批准】结论里有哪个前提都没有的变量（现在查所有前提）：
      `… whose conclusion has a variable that its premises do not have. The ?K in your "<rule>" must occur in a premise`；
      多个变量时 `… whose conclusion has variables that its premises do not have. The ?K and ?L in your "<rule>" must occur in a premise`。
    - 讲"拿来匹配的那个前提"的六句，`premise` 换成 `first premise`。
      前五句批了【concept B1 2026-11-28 08:23 UTC 转来；作者 08:22:37 UTC 直接对它说：「前五句可以」】：
      `whose first premise is a concept fact`、`is a conjunction`、`is a universal quantification`、
      `fits any proposition`、`applies a variable to a term`。代码里（`8086e4c`）已经是这五句，不用改。
      第六句【没有批】：`whose conclusion can never be a concept fact. The ?D in your "<rule>" must occur in the first premise`。
      作者问：「为什么不能？conclusion 是一个 concept fact 这不是正好吗？」；concept B1 在答他。
      作者 06:34 UTC 说其中 `The "grp ?G" in your "…" is taken apart by concept instances, not by concept_extraction rules`
      这一句没看懂；concept B discussion 讲了，并拟了一个换的说法
      （`A concept fact such as "grp ?G" is taken apart by the instance that makes its structure, not by a concept_extraction rule`），等他定。
      他 2026-11-28 08:22 UTC 对 concept B1 又问了这半句；换不换仍没有定。
      他 08:26:23 UTC 对 concept B1（不是定稿，范围 concept B1 还在问他）：「建议别把 the rule 全都答应出来，可能会很长。
      建议直接"The "grp ?G" in your rule is taken apart by concept instances" 就好了」；
      对第六句 `whose conclusion can never be a concept fact`：「太绕了」。
      concept B1 为第六句另拟了说法，并问"in your rule"是否在 `check_extraction` 的所有文案里都取代印出的整条规则；没有答。
    每句都以 `Users are not allowed to declare a concept_extraction rule ` 开头。
  - 结论不是 HOL 命题的规则，声明时拒绝【已定，作者 2026-11-27 08:31 UTC 直接对 concept B1 说：
    「check_extraction 可以直接拒绝结论不是 HOL 命题的规则，文案你来拟」】。
    concept B1 拟的文案（08:33 UTC 给他看过，他没有要求改）：
    `… whose conclusion is not a proposition of HOL. The conclusion "?x ≡ ?y" of your "RR ?x ?y ⟹ ?x ≡ ?y" must be a proposition of HOL`。
    例：`RR x y ⟹ x ≡ y`。这样"每条 extraction rule 的结论都是 HOL 命题"由构造保证，`apply_rules` 里为不带 `Trueprop` 的结论留的兜底去掉了。
  - **现行的拒绝文案**【concept B1 2026-11-28 09:19 UTC 转来，作者直接对它批的；concept B discussion 在它的 transcript 里核对过他的原话】。
    它取代本节上面各句与 `CONCEPT_B_FACT_PLAN.md` 10.1 里 `[concept_intro]` 的拒绝文案的措辞；上面留着的是各句批的经过。
    作者 08:26:23 UTC：「建议别把 the rule 全都答应出来，可能会很长」（规则本身不再印，写 `your rule`；
    范围他 09:14:37 UTC 对 concept B1 说「交给你自决了」）。
    09:13:24 UTC：「报错乙建议直接说 concept_extraction rule cannot have a conlusion containing variables unconstrained in the premise」
    「"Users are not allowed to declare a concept_extraction rule" 这个太长了，建议直接 "concept_extraction rule cannot..." 你觉得如何？」
    concept B1 把整套照此重写给他看；09:15:34 UTC：「1. 批准」。
    规则恰好一个前提时的各句。两个以上前提时，讲被匹配的那个前提的句子里 `premise` 读作 `first premise`，`in the premise` 读作 `in the premises`：
    1. `A concept_extraction rule must have at least one premise`
    2. `A concept_extraction rule cannot have a conclusion that is not a proposition of HOL: "?x ≡ ?y"`
    3. `A concept_extraction rule cannot have a conjunction as its conclusion. Split your rule into one rule for each conjunct`
    4. `A concept_extraction rule cannot have a concept fact as its premise. The "grp ?G" in your rule is taken apart by concept instances`
       后半句【没有定】：作者 09:15:34 UTC「The "grp ?G" in your rule is taken apart by concept instances 我还是看不懂你想说什么」。
       作者 09:24:55 UTC 问「所以这句话是关系到我们现在正在讨论的，"自动添加到激活列表"是吗？」，
       09:25:19 UTC：「那这件先搁置」（等 forward rule 的讨论有结果）。
       concept B1 拟的换法（没有答）：
       `A concept_extraction rule cannot have a concept fact as its premise: "grp ?G". Such a rule would never be used, because concept_extraction rules are tried only on facts that are not concept facts`
    5. `A concept_extraction rule cannot have a conjunction as its premise. The "A ∧ B" in your rule is split before any concept_extraction rule is tried`
       （全称量词的一句同此，写 `a universal quantification`。）
    6. `A concept_extraction rule cannot have a premise that fits any proposition. The ?P in your rule must not be a variable`
    7. `A concept_extraction rule cannot have a premise that applies a variable to a term. The ?f in your rule must not be applied to "?g x"`
    8. `A concept_extraction rule cannot have a conclusion containing a variable unconstrained in the premise: ?K`；
       多个变量时 `… containing variables unconstrained in the premise: ?K and ?L`。
       这一句同时取代 "whose conclusion can never be a concept fact" 与 "whose conclusion has a variable that its premise does not have"。
    9. 只在两个以上前提时：`A concept_extraction rule cannot have a conclusion starting with a variable unconstrained in the first premise: ?D`

    `[concept_intro]` 的两句：
    `A concept_intro rule cannot have a conclusion that is not a concept fact. The conclusion of your rule must have the form "concept_predicate structure"`；
    `A concept_intro rule cannot have a conclusion about an arbitrary "grp" structure. The ?S in your "grp ?S" must not be a variable`。
    状态：已提交，`contrib/concept` `b588dfe`【concept B1 2026-11-28 10:07 UTC】；第 4 句的后半句照上面印的样子进了代码，它的措辞搁置着。
- 【已定，2026-11-28：旧规矩去掉；经过与依据在本项末尾"评审的结论"】规则的结论以它自己的变量为头时，产物不是 concept fact 就丢掉的旧规矩（旧文件第 4 节：
  「用的时候只认它被代成 concept 谓词的情形；代成别的，结果丢掉，即使有规则能接着拆」）把 `mp`、`bspec` 截短了。
  concept B 在开发副本上实测：`assume "∀i∈I. grp (F i)"` 拆得出；`assume "∀i∈I. ∀j∈J. grp (F3 i j)"` 与
  `assume "∀i∈I. sub cgrp K (F4 i)"` 什么都拆不出（第一步的产物不是 concept fact，被丢了）。
  旧规矩的出处：2026-11-21 那套"声明时检查停机"的设计里的一项（`concept_extraction_termination_analysis_2026-11-21.md` 第 3 节 (a)）；
  那套声明时的检查作者 2026-11-22 02:58 撤掉了，换成运行时的检查（旧文件 4A.1）。计划里这一句没有带作者的原话。
  concept B 与 concept B discussion 建议：产物有 extraction rule 能接着拆时也留着，什么都接不上才丢。
  作者 2026-11-27 06:33 UTC：「这里要小心停机问题，建议 run an Opus agent 去验证」。
  验证的结果（2026-11-27 的第一轮，那时等作者定）：
  - 只读的 Opus agent（报告 `ai-artifacts/concept_extraction_product_termination_check_2026-11-27.md`）：去掉之后各处仍然会停，
    不设上限的几处也是，不需要加限制。理由：旧文件 4A.7 的论证没有用到这条旧规矩；规则只拿第一个前提匹配，后继有限；
    每一步接着拆之前节点都先过了检查（`visit_relation`：没有规则对得上就什么都不做，对得上的先过检查再用规则）；
    规则只匹配结论、检查也只比结论，前提越堆越多带不动一条链；无限的链上必有两次同一种的变大。
    "有规则能接着拆才留"与"去掉 `apply_rules` 里那一行过滤"走出的遍历相同。
    它提醒：会停不等于很快停，4A.3 那种很久的有限工作现在有更多规则集够得着。
  - concept B 实测（2026-11-27 07:08 UTC，开发副本，改动没有留在副本里）：报告的 17 组例子各在三处跑
    （上限 300 的上下文、内部调用、不设上限的地方），共 51 次。
    不改时：全部结束，190 条检查通过、77 条不通过（第 7、14 组之外各组都有不通过的）。
    改了之后：全部结束，267 条检查全部通过，整个 session 25 秒；该停的链都是被 4A.1 的检查停下的，不是被上限。
    `∀i∈I. ∀j∈J. grp (F3 i j)` 与 `∀i∈I. sub cgrp K (F4 i)` 改后拆得出。随机世界的计数改前改后相同。
  - 报告顺带指出旧文件两处措辞与代码不符，待维护：4A.1 写"比整条命题"，代码比的是结论；
    写"用户的 extraction rule"，而 `mp`、`bspec` 同样受检查。
  - **作者的条件式决定**【concept B1 2026-11-28 约 08:18 UTC 转来；他 08:16:12 UTC 直接对 concept B1 说的】：
    「1. 去掉这条规则后依旧能保持停机吗？run an Opus agent (team) to verify，若通过，我接受」。
    concept B1 照办：起一个评审小组（Workflow，Opus，只读，agent 不跑程序）判"去掉之后 assumption destruction 在每一处是否仍然会停"；
    同时在已提交的 `7588d05` 上带着那一行改动重跑 2026-11-27 的 17 组例子。
    裁判判通过，就算他接受了：concept B1 做这处改动，把 `Hook_Test` 里的三个探针改成检查，把 17 组例子加进测试，提交。
    结论与报告的路径它会发来（来了，见下面"评审的结论"）。
    评审小组约 08:22 UTC 起跑：Workflow `wf_a8a84cdc-a66`，brief `ai-artifacts/concept_extraction_product_termination_review_brief_2026-11-28.md`，
    裁判的报告将是 `ai-artifacts/concept_extraction_product_termination_review_2026-11-28.md`。
    起跑前【concept B1 实测，`contrib/concept` `7588d05`】：17 组例子带不带改动都全部结束；带改动时 267 条检查全部通过
    （不带时 190 条通过、77 条不通过）；它的三套测试带改动都通过，随机世界的计数不变。
  - **评审的结论**【concept B1 2026-11-28 09:27 UTC 转来；作者的两句 concept B discussion 在它的 transcript 里核对过】：
    裁判判**通过**（报告 `ai-artifacts/concept_extraction_product_termination_review_2026-11-28.md`；评审里没有人跑程序）：
    不靠上限，每一处都会停；去掉的那一行过滤在停机的论证里不起作用。
    代码里另有一处靠着那行过滤：便宜判断（`has_work`）只在 β 化简之后读"一条规则拆出什么"，对一个刻意造的 fact
    它会说"没有活"而遍历现在有活。修补：改用 `Envir.beta_eta_contract`。
    作者 09:24:04 UTC：「便宜判断的那一个词的修补可以并入」。连同他 08:16:12 UTC 的「若通过，我接受」，这处改动与修补都算他接受了。
    【concept B1 结论出来之后实测】裁判的 13 组例子加先前的 17 组（448 条检查，每组在三处跑）：全部结束；
    不带修补时 446 条通过、裁判预言的 2 条不通过；带修补时 448 条全部通过。它的三套测试在候选代码上通过；
    两个变异都被抓到（把过滤放回去；把修补撤掉）。
    **已提交并推送**【concept B1 2026-11-28 10:07 UTC】：`contrib/concept` `b588dfe`（在 `7588d05` 之上，只动 `concept_intro_table.ML`）：
    新的拒绝文案；extraction rule 的每个产物都留着；便宜判断按 β-η 范式读；
    另应 concept A1 的要求导出 `canonical`，给它一次调用之内的表用（`CONCEPT_FACT_CACHE_PLAN.md` 3.11）。
    随它的测试（照例不提交）：`Hook_Test` 64 条检查（三个探针已改成检查）、带 17 加 13 组停机例子的 `Intro_Table_Test`、`Fact_Test`；
    两个变异都被抓到。
  - 裁判的报告（它的第 6 节）留给计划的三件：
    - 【要作者定；concept B1 已问他，裁判与 concept B1 都建议接受】一个要记下的效果：`mp` 拆开的蕴含式进了它那条链的记录，
      所以之后一个更大的蕴含式会用掉这条链"只许变大一次"的那一次。`∀i∈I. P i ⟶ R i` 比 `R t` 少拆得出一层【concept B1 实测，与裁判推的一致】。
      本节下面"每打开一层少一个常量，命题不变大，所以……检查……不受影响"那一句对 `mp`、`bspec` 自己的那一步是对的，漏了这一点。
      **作者没有答接受与否，而是对整个停机的检查提出了疑问**【2026-11-28，直接对 concept B1，它 14:35 UTC 之前转来；什么都没有定】：
      14:31:03「整个停机机制都是你自己设计的，你自己 run Opus agent team 去讨论。但我感觉你这机制不是很合理，你当初考虑到 mp 的问题了吗？」；
      14:32:13「而且我感觉 "只许变大一次" 这个条件很奇怪，这真的是好条件吗？」。
      concept B1 向他说的事实：那个检查是 2026-11-22 的，`mp`、`bspec` 是 2026-11-27 才成为 extraction rule 的；
      本节下面"每打开一层少一个常量…不受影响"那一句只看了它们自己的那一步，漏了被拆开的蕴含式会作为关系 fact 记进链的记录；
      "只许变大一次"、比什么、三组参数、"两个放在一边"是当时几轮小组的设计，concept B 在他的授权下采纳的（旧文件 4A.1 这样写着），只为停机评审过。
      它起了三个只读的 Opus 小组，各自的结果它先对着代码核过再报给他：
      检查与 `mp`、`bspec` 打开的联结词（`wf_af1b8f0b-929`，报告将是 `ai-artifacts/concept_check_and_connectives_report_2026-11-28.md`）；
      "一条链上只许变大一次"是不是好条件（`wf_14320705-2a0`，报告 `ai-artifacts/concept_one_growth_condition_report_2026-11-28.md`）；
      下一批的设计（带前提的 fact 只有一种拆法、条目在自己的前提之下化成形式、那些前提期间进查找表、concept 前提算不算；
      `wf_e3001f2a-4b2`，报告 `ai-artifacts/concept_own_premises_design_report_2026-11-28.md`）。
      "还剩三种多存的情形"另有两个调查者在查（brief `ai-artifacts/concept_stored_twice_question_brief_2026-11-28.md`）；那一项照它原先的问法收回了。
      **结果（2026-11-29）**：他把停机的设计交给了 concept B1 自主设计，只批代价；"一条链上只许变大一次"的检查整个去掉，
      换成上限同时管条数与变大的幅度，并在设计一个循环探测。各条决定、他的原话与还没有批的部分写在
      `CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 4 节"总量上限"一块的 2026-11-29 各注里（它的 4A 节开头有同日的说明）；本条上面关于那个检查的讨论因此只是出处。
    - 与代码不再相符的文字，待维护：旧文件 4A.7"每条规则恰好一个前提"；4A.1"整条命题"（代码比的是结论）。
    - 没有人查过的：在刻意造的规则集里，这处改动会不会丢掉已提交的代码做得出的一条推导（经"已经拆过"那条路）。
      这是完备性的事，不是停机的事。
- 用一条 extraction rule 时，规则的 schematic 变量的编号要与 fact 的错开。
  【作者 05:13 UTC：「注意作用 extraction rule 的时候要设置 the schematic index，防止 schematic variables 重叠」。】
  现在用规则的函数 `elim_first` 已经先把规则的编号抬到 fact 的最大编号之上再匹配；
  规则多出来的前提与它剩下的变量（如 `bspec` 的 `?x`）沿用这一步。
- 两条规则由 `Concept.thy` 声明：HOL 的 `bspec`（`∀x∈?A. ?P x ⟹ ?x ∈ ?A ⟹ ?P ?x`）与 `mp`（`?P ⟶ ?Q ⟹ ?P ⟹ ?Q`）。
  `∀i<n. P i`、`∀i≤n. P i` 在 HOL 里是 `∀i. i < n ⟶ P i` 的写法，`∀` 打开之后由 `mp` 接着拆。
  用户自己的有界量词（如 `list_all`）由用户再声明一条。
- 例：`assume "∀i∈I. group (G i)"`。命题 `Ball I (λi. group (G i))` 对上 `bspec` 的第一个前提，
  结果是 `?i ∈ I ⟹ group (G ?i)`：一条没有 concept 前提的带前提的 fact，照 3.1 拆、激活。
  打开之后前提若是 concept 前提（如 `group G ⟶ comm_group (center G)`），落到 3.3 第 1 项。
- `bspec`、`mp` 的一步算一层，计入每条 fact 的上限（`concept_extraction_limit`）；
  `∧`、`∀` 仍写死在代码里，不算一层、不计数。【作者：「2. 接受」。】
- 挂在钩子上的函数的便宜判断（1.2）要跟着做细：`⟶`、`Ball` 开头的命题都对得上规则，
  所以要在项上把规则的结论代出来再往里看，不做推理；否则证明里每条蕴含式都进遍历。【作者：「4. 接受」。】
- 施工的先后：先写"带前提的 fact 往下拆"那一段（3.1），再声明这两条规则。
  这只是写代码的先后；执行时是同一趟遍历，规则的结果由这趟遍历接着拆。【作者 05:13 UTC：「可接受」。】
- concept B 读规矩推的、没有跑过：每打开一层少一个常量，命题不变大，
  所以"一条链上只许变大一次"的检查（旧文件 4A.1）不受影响。
  【2026-11-28 补：这对 `mp`、`bspec` 自己的那一步是对的；但 `mp` 拆开的蕴含式进了链的记录，
  之后更大的蕴含式会用掉那一次变大，见上面"裁判的报告留给计划的三件"第一件。】
- 在项上拆的那一遍（notation 一侧）怎样对待多出来的前提，归 concept D 定。

### 3.5 向前用规则【要做，作者 2026-11-28 定；设计的各项多数还没有定】

本节由 concept B2 写【作者 2026-11-28 14:14 UTC，对"由我在本文件里单开一节来写"：「2. 赞同由你写」】；原型与代码归 concept B1。
2.3 里关于这件事的那一段是到 11:12 UTC 为止的经过，留作出处；现行的写法在本节。

**本质**：一条第一个前提是 concept fact 的 `[concept_extraction]` 规则（例 `center_comm: grp G ⟹ cgrp (center G)`），
在每一条它对得上的 concept fact 上向前用一步，把结论加进来，再照常往下拆。

**已定的**：
- 「"向前用规则"要推进」【作者 2026-11-28 10:54:46 UTC，直接对 concept B1】。
- 「为这类规则放宽 11-27 04:25 的「后来的声明不重做早先 fact 的激活」」【同一条】：声明这样一条规则时，已经存下的条目要补上它的结果。
  别的东西仍照 2.3：存下的不重做。
- 对"一条链上这类规则至多用一步"（第一份报告的检查）：「我感觉代价有点大，对功能性是有影响的；但我不确定。我不是很想做决定，
  我建议你启动 Opus agent team 去迭代设计与讨论，寻找最佳最优雅的方案」【作者 11:07:11 UTC，直接对 concept B1】。

**迭代设计小组推荐的设计**【没有定。concept B1 2026-11-28 14:35 UTC 之前：它把报告的三处决定收回了，先做原型，做完再作为决定报给作者】
（报告 `ai-artifacts/concept_forward_rule_composition_design_2026-11-28.md`，Workflow `wf_7e4a3a46-08d`，三轮，约 14:08 UTC 结束；没有人跑过程序；
第一份报告是 `ai-artifacts/concept_forward_rule_activation_discussion_2026-11-28.md`）：
- 一句话：一条向前用的规则在它对得上的每一条 concept fact 上都用，不管那条 fact 是怎么来的；三处例外：
  一条链上只有一步可以"造出新东西"（一个新的结构，或一个新的前提）；一条规则不用在会把它自己的构造套进同一个构造里的地方；
  这条 fact 已经给出的东西不再加。能被 `[concept_intro]` 收的向前规则同时也是 introduction rule，所以目标要的时候 `concept_fact` 倒着把造新东西的几步接起来。
- 例（`center_comm`）：`assume "grp G0"` 给出 `cgrp (center G0)`，从不给出 `cgrp (center (center G0))`；
  不造新东西的规则（`cgrp G ⟹ kc G`）在产物上照用，给出 `kc (center G0)`（第一份报告的检查会把它扣下）。
- 一步算不算"造出新东西"是从这一步的产物读出来的，不是从规则读的：产物是关系 fact，或是结构不属于原来那个结构及其部分的 concept fact，
  或产物的激活会给出这样的 fact，就是"造结构"；规则除第一个前提外还有前提，就是"加前提"；否则两样都不是。
- 存下的条目各加一个布尔字段；每个 theory 记一组"已经补全过的向前规则"。
- **补全**（落实上面已定的第二条）：声明一条向前规则时，对 theory 里每个它用得上的存下的条目做它的一步，结果接着拆，一并存下；
  两个 theory 合并时，在合并后的 theory 开头用一个钩子补做，记下已补全的规则以保证会停。
  证明里：规则声明之后才出现的 fact 进来时照常被它处理。
- 它仍有的代价：各自都造新东西的两步从不向前接起来；其中一条能倒着用时由搜索倒着接，两条都不能时（两个带条件的升级连着）
  向前向后都得不到，用户要自己陈述中间的 fact。
- 报告列的要作者定的三处：整个框架批不批（attribute 仍是 `[concept_extraction]`、去掉"第一个前提不能是 concept fact"的拒绝；激活列表不动；
  声明时补全与合并时的钩子；视图与 local theory 的层次是写明的缺口）；
  向前规则要不要自动同时成为 introduction rule（报告建议要）；文档里的那句话与两句 trace 文案。

**证明里先有了 fact、之后才在同一个证明里声明向前规则：这种情形不存在**【concept B1 2026-11-28 14:17 UTC 之前读代码答；concept B2 14:16 UTC 向作者说过会核对】。
`[concept_extraction]` 只在 theory 里登记规则（规则是 theory 的数据 `Extractions`）；在证明里写它
（`note r [concept_extraction]`、写在 `have` 或 `assume` 上）报错 "Cannot declare a concept_extraction rule inside a proof context"，
今天对每条 extraction rule 都是这样。设计报告保留并依赖这一点（它第 8 节停机论证的前提之一：遍历期间没有东西被声明）。
所以一个证明里规则是固定的，证明里的每条 fact 都出现在它看得见的每条向前规则之后，上下文那一部分从不需要补全；
声明一条向前规则时已有的"早先的 fact"只有 theory 里存下的条目，它们在声明时补全（合并之后由钩子补）。
没有、也没有人提过的：只在一个证明里有效的向前规则。作者若要，那是新功能（规则要变成上下文的数据，停机论证的那条前提要重审，上下文那一部分要补全）。

**连带的**：3.4 那套拒绝文案的第 4 句（`… cannot have a concept fact as its premise …`）在这个功能下不再成立，
作者 09:25 UTC 把它的后半句搁置到这件事有结果，届时整句要改或去掉。

---

## 4. simp 的本地假设

现行的做法（处理器、mask）在 `CONCEPT_B_FACT_PLAN.md` 7.1"simp 的本地假设"。这里写要改成什么。

### 4.1 毛病

- "拆过了"的记录不分前提，表里同一条命题只留一条条目。
  两条前提说同一条 concept fact 时，第二条被跳过；
  只有第二条前提能用的那一刻，由这条 fact 再推一步才有的东西（祖先、`concept K`、激活的结果）查不到。
  例：`⟦grp K ∧ P (mult K (one K) x); grp K ∧ y ∈ B⟧ ⟹ C` 用 simp，化简第一条前提时要 `mon K`。
  字面上的 `grp K` 不受影响：处理器照旧把默认规则交还 simp，第二条前提给的 `grp K ≡ True` 就是 simp 规则。
- 一条前提后面的部分用不上它自己前面的部分。
  例：`grp G ∧ cgrp (subg G (core G))`，第二部分里的 `core G` 要靠第一部分的 `grp G` 才化得开。

### 4.2 做法【concept B 定；作者 2026-11-27 01:49 UTC 说是实现上的事，04:06 UTC 准许写入】

取讨论小组（Workflow `wf_28197bb0-c19`）选的做法；报告
`ai-artifacts/concept_simp_premises_one_table_discussion_2026-11-27.md`，要改的代码在它第 6 节，测试在第 7 节。

- intro table 的上下文部分仍只有一张。不给每条前提另开一套记录，也没有第二张表。
- 一条命题的条目里放的是下面两种之一，不会两种并存：
  - 一条不带 mask 的定理：来自 theory、证明上下文自己的 fact、证明里的登记；
  - 每条给出这条命题的前提各一条定理，照前提给出的先后排，各带那条前提的 mask。
    mask 就是作者定的那个闭包，原样不动。
- 条目只有一个安全标记：各次放进来的里最强的。
- 条目此刻可不可用，是各条 mask 的"或"；交出去的是此刻在场的那条前提的定理。
  每个析取支各带一条定理，因为假设着第一条前提的定理不能在只有第二条前提在场的地方交出去。
- "拆过了"的记录照同样的形状：一条到处能用的，或每条前提各一条。
- 处理器拆一条前提的各部分时，这条前提自己算在场（那次调用里加进化简器的前提，之后拿掉）。
  这样一条前提后面的部分用得上它前面的部分。
- 一条定理或一条记录，只在"表里已有的没有一条在这次调用里用得上"时才加。
  所以同一条前提收两次什么都不多；两条前提说同一条 fact 时，第二条不跳过，照常拆，定理并进同一条条目。
  mask 之间从不比较。
- 一次遍历只有一个 mask，它写的东西都带这个 mask。
- 同一次 simp 里，被上限拦下的工作，后一条前提碰到时不接着做。
  【concept B 定；作者 2026-11-27 04:06 UTC 对这一处：「交给你自决了。准许写入计划」。】
  带 mask 的调用开始时没有被拦下的工作，结束后把上下文里原有的原样放回；现在的代码也是这样。
  它改掉 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 4A.5 里"这次调用的后一条前提碰到它时，接着做前一条前提记在它名下的工作"
  对 simp 的那一半。理由：默认上限 300，simp 里碰到的时候少；碰到了只是少 fact；
  接着做要让被拦下的工作带着两条前提的 mask，两轮讨论都在这种记账里找出过毛病。
- 带前提的本地假设，处理器也拆，与证明里的 fact 同样对待（3.1：没有 concept 前提的拆、激活；有的照 3.3 第 1 项）。
  【已定，作者 2026-11-27 05:05 UTC 对"simp 的本地假设带前提时，处理器拆不拆"：「赞同你的建议」；
  concept B 的建议是改成拆。它改掉作者 2026-11-18 定的"不拆"。】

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
- 要照着做的 simplifier 的行为（concept B 读过 `raw_simplifier.ML` 的 `mut_impc0`、`mut_impc`）：
  `simp`、`auto`、`clarsimp` 用的 mutual 方式下，这一层的前提先按原样全收进来，每收一条调一次处理器，
  然后才逐条化简；某条被改写了，改写后的形式再收一次。

---

## 5. 作者的原话（决定、意见、问题与要求，逐条注明）

钩子：
- 2026-11-26 11:56:54 UTC，否掉"看定理带不带假设"（那是 concept B 自己的设计）：
  「这个有点蠢。这个“漏掉的情形” 不是显然的吗？现在的设计非常糟糕」
- 2026-11-27 01:54 UTC【决定】：「赞同判据从"带假设的定理"改成"建了索引的 fact"；
  我必须提醒这个判据最初就不是我指定的，是你自己想的」
- 同一条，对钩子的位置【交给 concept B】：「实现相关的你可以自决」
- 2026-11-27 02:00 UTC【决定】：「在 Pure 里加一行」
- 2026-11-27 02:41 UTC，对当时的做法（陈述里一个开关、AoA 调一个 ML 函数；开关的形式 02:58 定成配置项）【决定】：
  「这样做可以。」「对，是让 AoA 去调用 concept_extract」；
  开关「建议名为 `auto_concept_extraction`」；ML 函数「建议名为 `concept_extract` 对于已经提取过的不再重复」
- 2026-11-27 02:58 UTC：开关只管陈述里的 fact【交给 concept B】：「交给你自决了」；
  做成配置项、由 TAT 在 ML 里关【决定】：「可以」

往 theory 部分写：
- 2026-11-26 14:39:45 UTC【归属与要求】：「赞同这是实现上的问题。建议过一轮 Opus 讨论小组」
- 2026-11-27 04:25 UTC【决定】，对"后来的声明不重做早先 fact 的激活"：「是的 后来的声明不重做早先 fact 的激活」

带前提的 fact：
- 2026-11-26 11:30:43 UTC，对"进表当一条不安全的规则，别的不做"：「1. 赞同 进表当一条不安全的规则。但“别的”是什么？」
- 2026-11-26 11:40:49 UTC【决定】：「[intro!] 可以不加」
- 2026-11-26 11:41:38 UTC【要求与意见】：「你启动 Opus agent team 讨论一下吧，我认为带有 condition 的 assumption destruction
  与激活等是非常自然的呀，因为我们始终只看 the conclusion 呀，直接用 RS 应该一切就都能解决了」
- 2026-11-27 01:20 UTC，对两个讨论小组的不同补法【要求】：「那请你把两个小组的意见结合起来进一步 Opus agent team 讨论一下」
- 2026-11-27 04:06 UTC【决定】：「1. A：挡，并且登记时全存。可以」
- 同一条，对有 concept 前提的规则登记时也激活：「2. B：带 concept 条件的规则登记或导入时也拆、也激活，
  推翻我 2026-11-22 03:57 的线。可以」。【这一句被他 04:08 至 04:12 的三条取代，见下。】
- 2026-11-27 04:07 UTC【决定】：「接受表的大小」「接受构建时间」「接受存下的东西会过时」；
  「代价始终是关于 the intro table 对吗？」（concept B 答：是）
- 2026-11-27 04:08 UTC【问题】：「等一下我记得激活 user intro rule 的话会带来不停机问题，你查一下我们当时的讨论」
- 2026-11-27 04:10 UTC【意见】：「我感觉我们不应该再大改设计了。我建议始终只激活条件中不带有 concept facts 的 concept facts；
  而带有 concept facts 的实际构成了 user rule 是吗？那么此时是否激活我们讨论一下，先看一下我们以前的讨论结果是怎样的」
- 2026-11-27 04:12 UTC【决定与要求】：「这样吧，对于条件中不带有 concept facts 的 concept facts 我们始终可以安全地拆解与激活；
  而对于条件中带有 concept facts 的那些，run an Opus agent team 讨论一下此时拆解 + 激活安全吗，
  若安全，且代价可接受，建议统一拆解与激活」

针对 `concept _` 的 simproc 与搜索的距离：
- 2026-11-27 03:14 UTC【意见】：「我认为问题的根本是对于 concept _ 的特殊处理」
  「但是 simplifier 完美支持 conditional rewriting, 带条件的 concept facts 是可以完美支持的。
  我认为至少我们应该允许条件，至于是否必须把生效举例限制为 0，这个可以讨论」（"生效举例"concept B 读作"生效距离"）
- 2026-11-27 03:18 UTC【问题】：「其实我还没理解为何对 `concept _` 这种 goal 要限制生效距离为0，
  不能跟任何其他 concept goal 一样统一地处理吗？」
- 2026-11-27 03:20 UTC【决定】：「赞同允许条件，不另设 0 的限制」
- 2026-11-27 03:30 UTC【意见】：「安全与不安全规则的区分是什么？我在想，我感觉也许我们不应该区分。
  我们现在用 disjuntion 把所有可能的条件都给出，那么也许我们不应该惩罚不安全规则」
- 2026-11-27 03:34 UTC【决定与要求】：「赞同 距离 0 也取或，但如果有无条件的 solution 那么可以 early cut，
  于是在优先队列中，无条件会更优先一点」；对去掉惩罚：「请 run an Opus agent team 讨论一下是否还有别的代价/问题」

simp 的本地假设：
- 2026-11-26 14:31:45 UTC【有条件地交给 concept B】：「这个是设计上的问题还是实现上的问题？如果是后者，我请你自决」
- 2026-11-26 14:32:17 UTC【要求】：「但必须跟 Opus agent team 讨论一下看有无更好的方案」
- 2026-11-27 01:43 UTC【问句；concept B 据此定了 4.2 的方向】：「所以这里不应该跳过，而是应该合并对 mask 闭包取或对吗？」
- 2026-11-27 01:49 UTC【交给 concept B】：「这是实现上的事情，你自己决定吧，最好跑 Opus agent team」；
  对"每条含 concept fact 的前提一小份"【否掉】：
  「我觉得太笨。你搞这么多表出来，最后查表的时候要怎么搞？冲突的时候谁优先等等，这些全都是问题啊，是很大的一块儿设计啊」
- 2026-11-27 04:06 UTC，对"同一次 simp 里被上限拦下的工作接不接着做"【交给 concept B，并准许写入】：
  「交给你自决了。准许写入计划」
- 2026-11-27 05:05 UTC，对"simp 的本地假设带前提时，处理器拆不拆"【决定】：「赞同你的建议」（建议是改成拆）

拆出的结果与 extraction rule 的形状：
- 2026-11-27 04:48 UTC【问题与提议】：「“只丢"拆的这一步把变量弄丢了"的” 是什么意思？」
  「但是如何打开呢？我们需要一个通用的机制，你觉得这里适合一个 concept extraction rule
  `∀i∈I. P i ==> ⋀i. i ∈ I ⟹ P i` 吗？」
- 2026-11-27 05:05 UTC，对 `?i ∈ I ⟹ group K`【决定】：「也是很重要的，只要能证明 I 非空就能得到 `group K`」
  「我建议不丢弃。这样的条目要留着」
- 2026-11-27 05:05 UTC，对 concept B 列的四条代价【决定】：
  「1. 接受这改了你 2026-11-21 批的形状，和报错文案里 "must have exactly one premise" 那一组：
  两个以上前提不再报错，没有前提仍报」「2. 接受」「4. 接受」；
  第 3 条【问题，concept B 05:08 UTC 答：是施工的先后】：「"它要等"带前提的 fact 拆、激活"先做出来" 什么意思？
  是我们施工的时序还是最后写出的代码的执行时序？」
- 2026-11-27 05:05 UTC，对"证明里点名的全局定理也收"【问题，concept B 05:08 UTC 答了】：
  「你是说 `using r` 这种也要去 assumption destruction r 吗？为何？如何做到的？
  我以为只是 note_thmss 的时候去 destruct/extract 呀」
- 2026-11-27 05:13 UTC【决定，逐条】：
  - 对"`using r` 也收"：「好的，赞同照收」「接受每次 using、from、with 多一次便宜的判断（只看命题里有没有 concept fact）；
    真是 concept fact 的才拆。确认一下 extraction rule 也会被考虑对吗？」（concept B 05:17 UTC 答：考虑）
  - 对"不丢弃"管到哪里：「赞同"各处都不筛"，因为各处必须一样」
    「可以推翻 前提里的变量在化简后的结论里不出现的那种不进 intro table」
  - 「注意作用 extraction rule 的时候要设置 the schematic index，防止 schematic variables 重叠」
  - 「批准 Users are not allowed to declare a concept_extraction rule without a premise.
    Your "<rule>" must have at least one premise」
  - 对"是我们施工的先后，不是代码执行的先后"：「可接受」
  - 对"条件字面上就是化简器手里假设着的前提时，搜索走这一步就当它没有条件"：
    「可以作为一个优化但不能依赖。我们的设计要在及时没有这个优化的时候也能工作」
  - 对"生效距离 0 上'停止收集'的 warning"【问题，concept B 05:17 UTC 答了，他还没有定】：「提醒我一下这个 warning 是什么」
- 2026-11-27 06:04 UTC【决定，逐条；对 concept B discussion 05:30 UTC 报的讨论小组的五件】：
  - 「然后按这个方案来，我就不反对继续惩罚 unsafe rule 了」（"这个方案"：走一步时消掉规则的条件）
  - 「赞同有 concept 前提的 fact 也处处拆、激活；赞同这两处小改」
  - 对"两处小改之后还剩几种窄的残余"【要求讲一遍；concept B discussion 06:05 UTC 讲了，他还没有定加不加那一步】：「请讲一下」
  - 「我 04:07 对另一种接受的代价，对这一种也接受」
- 2026-11-27 05:14 UTC【问题与意见；concept B 05:17 UTC 答：效果由激活列表给了，登记这条规则时拆不拆等小组】：
  「于是，视图的 intro rule 在声明进 the intro table 时其结论也会被 destruct 与激活，对吗？我认为这是好的」
- 2026-11-27 05:16 UTC【问题；concept B 05:17 UTC 答：固定，建议不补做，等他定】：
  「激活列表是固定的对吗？不存在之后新增激活条目的情况是吗？
  我是在想是否有新增条目需要补充激活的情况，如果有，我们是否应该考虑」

---

## 6. 做到哪里

- 已做：Pure 的钩子与那一行（concept 私有树 `66b51ce`）；`C_axiom` 的加法（`contrib/concept` `a4a860d`）；
  `concept_intro_table.ML`（含 assumption destruction）与 `concept_fact.ML`（`contrib/concept` `4e7b7e6`）。
- 在开发副本里写了、测了，还没有进 `contrib/concept`：挂在钩子上的函数，连同 `auto_concept_extraction`、`concept_extract`。
  开发副本 `ai-artifacts/concept_B_prototype/hook/`（不提交），底是 concept A1 2026-11-27 05:00:20 UTC 的三个开发文件加已提交的类型层；
  测试 `Hook_Test.thy` 42 条检查通过；变异核对 12 个抓到 11 个，没抓到的是"`concept_extract` 不清掉存着的 fact"。
  【更正，2026-11-27 08:11 UTC】当时写的"从外面看不出差别"不对，代码评审指出它看得出：
  上限为 0 时存着的 fact 被拦下，调高上限后再调一次 `concept_extract`，清单没有清掉的话会把它重拆一遍。
  代码是对的（第二次调用什么都不做）；缺的是这条测试，concept B1 补。
  同一份开发副本里还有（concept B 2026-11-27 05:53 UTC 报，三套测试在它上面都通过）：
  `[concept_extraction]` 放宽了的声明检查（没有前提报作者批准的那一句；形如 `bspec`、`mp` 的规则收下；
  规则有两个以上前提时的几句报错文案是 concept B 拟的，还没有报作者批）；
  带前提的 fact 那一批的两步准备，不改行为（concept fact 的键改成整条命题；规则用在定理的结论上、定理的前提跟着走）。
  一处量到的相互作用：陈述的假设上写 `[concept_intro]` 时，它既被 attribute 登记、又被钩子上的函数收进来；
  钩子按上下文的 fact 放（系统安全），条目留较强的标记，原来"不安全，用户的"读成"系统安全，用户的"。
  这类条目都不带前提，搜索对它们怎样都不计距离。
  还没有做：代码评审；在钩子开着的情形下跑 concept A1、concept C 的测试；提交前先告诉 concept A1。
- 同一份开发副本里，simp 的本地假设的条目（4.2）写了、测了，处理器本身除外（concept B 2026-11-27 06:03 UTC 报，第 35 次构建）：
  做了讨论报告第 6 节的第 1 至 9 项：公开的 `entry` 去掉 `mask`；一条条目放一条不带 mask 的定理，或每条前提各一条带 mask 的；
  `add_contextual` 只在没有东西管这次调用时才加；`entries_for` 交出前提在场的第一条；带 mask 的调用里自己的前提算在场，
  开始时没有被拦下的工作，结束后把上下文原有的原样放回。
  测试：`Intro_Table_Test` 新的一节"Premises of the simplifier"十三组通过，`Hook_Test`、`Fact_Test` 通过；
  随机世界的计数与改动前相同（不带 mask 的调用行为没有变）。讨论小组只是推出来的预期，第一次跑都对上了。
  变异核对做了（06:13 UTC）：15 个变异全部被测试抓到，没有装不上或编不过的，对照通过。
  还没有做：simp 的处理器与它的登记（第 10 项；带前提的本地假设也拆这一条要等"带前提的 fact"那一批）、
  `Fact_Test` 的 B1 至 B12、注释。concept A1 已拿到签名的 diff。
- "带前提的 fact"那一批（concept B 2026-11-27 06:13 UTC 起做；都在同一份开发副本里，三套测试通过，随机世界的计数不变）：
  - 遍历（06:19 UTC 报，第 43 次构建）：带前提的节点与不带的同样走，每一步读结论、前提留在结果上；
    叶子 `Rule` 与"有没有 concept 前提"的判断去掉了；`open_fact` 在前提之下也打开 `∧`、`∀`；`put_entries` 自己算标记。
    实测 `⋀x. r0 x ⟹ kc (mk x)` 给出的正是讨论报告手推的那些条目，没有一条不带前提的；
    `pq ⟹ kc (mk ta)`、`qq ⟹ kc (mk ta)`、`kc (mk ta)` 不管先后都是三族各自的条目。
  - `mp` 与 `bspec` 在开发副本的 `Concept.thy` 里声明成 extraction rule。实测 `assume "∀i∈I. grp (F i)"` 给出
    `grp (F 3)` 的一个留下 `3 ∈ I` 的推导；`∀i. P i ⟶ grp (F2 i)` 同样；嵌套的有界量词拆不出，见 3.4 末条。
  - theory 层（06:37 UTC 报，第 60 次构建）：只经一个函数写（`register_theory`；`add_static` 没有了）；`fact_context`；
    登记时全存、带着规则的前提导出，连同两处收窄；`add_system_entries`、`add_instance_entries`；
    `register_rule` 在 theory 里经那一个函数，在证明里先把 fact 当进来的 fact 拆、再放它自己的条目。
    实测：theory 里 `declare … [concept_intro]` 的 `r0 x ⟹ kc (mk x)` 存下 `r0 ?x ⟹ grp (nn ?x)` 等；
    规则自己那一条只有一份，带着声明时的标记；之后在证明里假设同一条定理，什么都不多放；
    拆开后回到自己前提 `kc K` 的规则不存 `kc` 的列表；实例的规则进表，它自己的定理 `concept (nw ?K) ⟹ grp (nw ?K)` 不进。
    五个变异都被测试抓到（其中一个起初没抓到，补了测试）。
    对登记的讨论报告 6.2 的草稿的一处更正：`fact_context` 要用照前提原样假设出来的定理（`Thm.assume`）去填前提；
    `Assumption.add_assumes` 交回的是 fact 的形状，填不了带参数的前提（如 `⋀i. i < n ⟹ grp (F i)`）。
  - 钩子上的便宜判断（06:59 UTC 报，第 80 次构建）：读结论，在前提之下也读；规则的结论以变量为头时，
    顺着规则取出的东西往里看（深到 10 层），不做推理。它补上了一个漏洞：带前提、结论是关系 fact 的假设
    （`⋀i. P i ⟹ sub cgrp K (F i)`）原先被钩子放过，而遍历其实拆得动它。钩子的变异核对：13 个抓到 12 个，没抓到的仍是从外面看不出的那个。
  - simp 的处理器写了，登记在 theory 的 simpset 与 selector Simpset 里：前提里有活的部分带着这条前提的 mask 拆
    （在 selector Simpset 里面只放进表）；不带假设的定理放过；默认规则照留；带前提的本地假设也拆（作者 05:05 UTC 定的）。
    测试：两份讨论报告的 B1 至 B12，另加一例，第一次跑都通过。实测报告里写着"现在证不出"的两例现在 `by simp` 证得出
    （用测试里的替身 simproc，因为给用户 simp 用的 `concept_fact` simproc 还没有写）。
    处理器的变异核对：6 个抓到 5 个；没抓到的那个（处理器对不带假设的规则也拆）在任何结果上都看不出差别。
  - 变异核对合计：钩子 12/13，simp 前提的条目 15/15，theory 层 5/5，处理器 5/6。
    没抓到的两个当时说"从外面看不出"；钩子的那一个其实看得出（上面的更正），处理器的那一个 concept B1 说看不出。
  - 整批现在都在开发副本里。还没有做：文件的注释（文件头还把已写的东西写成"Not yet"）；讨论报告 7.3 剩下的测试
    （检查、上限与复用、带前提的条目之下被拦下的工作、带前提的实例条件、带前提的 header、proof method）与带前提 fact 的随机测试；
    在这份副本上跑 concept A1、concept C 的测试；然后整批的代码评审（对 concept A1 的文件约 1250 行 diff，加三个测试 theory）。
    等别人的：五句 `first premise` 文案（作者）；变量为头的规则的产物（停机验证，再由作者定）；concept A1 那一批先进 `contrib/concept`。
    "登记时前提不拆"没有动。
- 2026-11-27 07:12 UTC：concept B 报整批可以送代码评审了（第 97 次构建，各 session 通过；`contrib/concept` 里什么都还没有）。
  代码 `hook/concept/concept_intro_table.ML`（2697 行）与 `hook/concept/Concept.thy`（加了 `mp`、`bspec` 两条声明）；
  对 concept A1 05:00:20 UTC 的开发文件的 diff 是 `hook/dev_vs_a1_snapshot.diff`（约 1250 行），那份底存在 `hook/a1_snapshot_0500/`。
  测试 `hook/Hook_Test.thy`（50 条检查）、`hook/table/Intro_Table_Test.thy`、`hook/fact/Fact_Test.thy`。
  评审时要告诉评审者的已知缺口：讨论报告 7.3 第 5、8、9 项与 7.4 的随机测试没有写；五句 `first premise` 文案与变量为头的规则的产物等作者；
  带前提的条目还没有在自己的前提之下化简（3.3 第 5 项没有定）；`condition_proc` 仍只要不留条件的推导（等 concept A1 那一批）；
  concept A1、concept C 的测试还没有在这份副本上跑。进 `contrib/concept` 的先后：concept A1 那一批在前。
  评审小组由作者下令才开；concept B discussion 07:12 UTC 向他提了。
  作者 07:15 UTC：「1. 开，但是交给 concept B 来做」「2. 可以」（第 2 点：评审的 agent 可以在 cslh19 上实际跑测试）。
  所以评审由会话 concept B（现名 concept B1）自己开、自己跟；07:16 UTC 已把原话与 cslh19 上的环境转给它。
  评审 07:18 UTC 开跑：Workflow `wf_8e49c5eb-692`（三个评审者同一份题目、合并至多留五条意见、每条一个新的辩护者、裁判；Opus xhigh）。
  题目 `ai-artifacts/concept_B1_batch_code_review_brief_2026-11-27.md`，报告将在 `ai-artifacts/concept_B1_batch_code_review_2026-11-27.md`。
  评审的对象是第 97 次构建时的开发副本；它的副本在 cslh19 的 `…/ai-artifacts/concept_B1_review_2026-11-27/`，
  三套测试 07:17 UTC 在那里跑过一遍，都通过。评审期间 concept B1 不改 `hook/concept/`。
- 评审 08:11 UTC 回来，报告 `ai-artifacts/concept_B1_batch_code_review_2026-11-27.md`。裁判：**还不能接受**。
  这一批没有不可靠的步骤、会停、结构是对的；没通过的几条是小缺陷，concept B1 自己改，改完重跑测试与变异核对。
  评审里**没有一条是实测的**：agent 在 cslh19 上的构建全被权限系统拒了（讨论小组那次也一样）；
  concept B1 对每条意见先用自己的测试复现、再改。
  - 证明里的 fact 或陈述的假设上写 `[concept_intro]`，这条 fact 与从它拆出的 concept fact 进不了上下文的 safe introduction rule
    （声明先不挂 `[intro!]` 地拆了一遍，钩子随后见它拆过就跳过）。改：两处共用一个"收进一条 fact"的函数。
  - 钩子上的便宜判断对"结论不是 `Trueprop …`"的 extraction rule（如 `RR x y ⟹ x ≡ y`，声明检查现在收下它）抛 `TERM dest_Trueprop`，
    异常传进用户的证明与 simp。改：像读 fact 的结论那样读规则的结论。
  - 三处测试说的比查的多；几处代码整洁问题；到上限后调高再拆时不给新找到的挂 `[intro!]`（裁判的观察）。
  - 要作者定的一件：声明 extraction rule 时，结论不是 HOL 命题的要不要拒绝。他 08:31 UTC 定了拒绝（3.4）。
- 评审分给 concept B1 的修改都做了（08:57 UTC 报，第 120 次构建，三套测试通过，在已提交的 `2a28212` 之上也通过，随机世界的计数不变）：
  - 第一条缺陷修之前实测复现了（`assumes g [concept_intro]: "grp G" shows "grp G ∧ True" by blast` 失败）；
    修法是一个函数 `take_in`，证明里的声明与钩子上的函数共用。
  - 第二条修之前也实测复现了（声明 `RR x y ⟹ x ≡ y` 之后 `assume "RR a b"` 与 `by simp` 抛 `TERM dest_Trueprop`）；
    便宜判断现在像读 fact 的结论那样读规则的结论，这种规则声明时也被拒绝了。
  - "`concept_extract` 不清掉存着的 fact"那个变异现在有测试抓它。
  - 到上限后调高上限再拆时，新放进去的不带前提的条目现在也是 safe introduction rule。
  - 变异核对：钩子 17/17，simp 前提的条目 15/15，theory 层 5/5，处理器 5/6
    （没抓到的是"处理器对不带假设的规则也拆"，裁判认可它从外面看不出），合计 43 个抓到 42 个。上面各处旧的计数以这里为准。
    concept B1 09:15 UTC 更正：这些不是全在最后的文件上量的。钩子的 17 个与其余 26 个里的 24 个是在作者 08:31 UTC
    那个决定之前的文件上跑的；之后的文件上只重跑了后来的改动碰到的那几个（决定之后 2 个，短复审的修改之后 4 个）。
    短复审认为结果带得过来（后来的改动是新的拒绝、`apply_rules` 的一行、重拆时的 claset 与注释），但没有全部重量。
  - 短复审回来了（一个只读的 Opus agent，报告 `ai-artifacts/concept_B1_batch_code_review_second_look_2026-11-27.md`）：
    改两处小的之后通过，两处都改了。实在的一处：到上限后调高上限再拆，加进去的 safe introduction rule 太多
    （连激活出来的结果也加了，与已定的"激活出来的 fact 不加 `[intro!]`"相违；上下文已有的规则也重加，会印重复的警告）；
    现在那次遍历在一个不可见的私有上下文里跑，再把它的 claset 接过来。其余两处是注释。
  - 这一批已进仓库：`contrib/concept` `8086e4c`，已推送，在 concept A1 的 `2a28212` 之上。MLML 并不跟踪 `contrib/concept`，没有指针要动。
    随代码的测试是 `ai-artifacts/concept_B_prototype/hook/` 下的三个（照例不提交）。
  - concept A1 的三个搜索测试 theory 在这一批上通过过（在最后一处小修改之前的文件上）；concept C 没有代码可跑。
  - （2026-11-29 的更新：给用户 simp 用的 `concept_fact` simproc 在 concept B1 的工作副本里写好了、没有提交；
    "带条件的 `condition_proc`"不做了，simproc 只在搜索不留条件时交回，`CONCEPT_FACT_CONDITION_PLAN.md` 4.6。）
  - concept B1 那边还没有写的：带条件的 `condition_proc`、给用户 simp 用的 `concept_fact` simproc、Sledgehammer trigger 的登记、
    带前提的报告剩下的测试。
- 量到的一处设计上的事，concept B 建议先不管，等真有这种陈述再说
  【已定：就这样留着。作者 2026-11-28 13:15:43 UTC 直接对 concept B1，对"留着不动"：「好」；它 13:18 UTC 转来】：
  陈述的假设上写了 `[concept_intro]` 时，attribute 当场就把它拆了，`auto_concept_extraction` 关着也一样
  （attribute 在钩子上的函数之前跑；它不先拆，自己放的那条条目就会把这条 fact 挡住、激活丢掉）。
  所以 TAT 对这样的陈述每次求值仍付这份工夫。要让配置项在这里也管用，得把这次声明连同存着的 fact 一起留给 `concept_extract`。
  测到的行为：对得上 extraction rule 的关系 fact 也收；带 `mark_handled` 标记的定理放过；
  带前提的 fact 现在只作为一条规则进表（3.1 要改的那一处）；
  不带前提的 concept fact 成为这个上下文的 safe introduction rule，它的祖先不成为。
- 没有做：`fact_context`、`add_instance_entries`、`add_system_entries`，以及 theory 层 `[concept_intro]` 改经那一个函数写；
  带前提的 fact 照 3.1 改（往下拆、激活，各处不筛）；extraction rule 的新形状与 `bspec`、`mp`（3.4）；
  `condition_proc` 照 3.2 改；simp 的处理器与 4.2 的条目。
- 分工（作者 2026-11-27 05:22 UTC 定）：代码、构建、测试归会话 concept B；
  与作者的讨论、把他定的写进本文件归会话 concept B discussion（concept B 的一个 fork）。
- 探针（不提交）：`ai-artifacts/concept_unary_B_probes/entry_hook/`。
  哪些 fact 建索引（`index_probe.out`）；哪些到钩子（`domain_probe.out`）；
  到钩子时 `inner_body` 与 `inner_stmt` 的值（`body_probe.out`）；
  加了 Pure 那一行之后 `interpretation` 不再误报（`leak/`，通过的那次的日志 `leak_probe_after_pure_patch_2026-11-27.log`；
  同目录的 `Entry_Hook_Leak_Probe.log` 是加这一行之前失败的那次）。
  2026-11-24 用 attribute 量两个配置项的那一次：`ai-artifacts/concept_unary_B_probes/attr_levels/RESULT.md`。
  没有跑的：concept 一侧的（挂在钩子上的函数写好之后）、开销。
- 各份讨论报告（不提交），都在 `ai-artifacts/`：`concept_fact_entry_hook_discussion_2026-11-26.md`、
  `concept_registration_and_activation_order_discussion_2026-11-26.md`、
  `concept_premised_destruction_discussion_2026-11-26.md`、`concept_simp_premises_discussion_2026-11-26.md`、
  `concept_identical_premised_entry_discussion_2026-11-27.md`、
  `concept_simp_premises_one_table_discussion_2026-11-27.md`。
