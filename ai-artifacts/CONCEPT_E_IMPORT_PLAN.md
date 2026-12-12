# concept 设计计划，E 区：导入【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_E_IMPORT.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

本文件由冻结的主计划 `CONCEPT_UNARY_PLAN.md` 拆出（2026-11-19，作者下令拆分），只记 E 区的设计：5.3 节、2.5 节里讲导入的一条、11.1 节，以及第 10、11 节里属于 E 区的条目。

- **节号沿用主计划的**，所以在一个文件里不连续。各处写的"见 5.6""7.1"指的仍是同一个节号；它现在在哪个文件，查 `CONCEPT_PLAN_INDEX.md` 开头的表。
- 每条标 **【已定】**（作者已批）或 **【提案】**（写这一条的会话提出、作者尚未表态）。"作者"指项目所有者。词义以 `CONCEPT_PLAN_INDEX.md` 第 0 节的术语表为准。
- 形如 `<!-- 冻结主计划 … 第 N–M 行 -->` 的注释标明它后面那一段来自冻结主计划的哪几行。对照工具 `concept_plan_split/audit.py` 靠它定位，不要删。
- 本文件由会话 concept E 维护（`CONCEPT_PLAN_INDEX.md`"各文件由谁维护"一段）。别的会话有影响 E 区的裁定或发现，告诉它。
  本文件只写现行设计、没有定的问题与作者的决定。哪句话什么时候说的、设计怎样到了这里，记在工作记录 `concept_plan_split_worklog_2026-11-19.md`；2026-12-02 清理之前的全文存在 `concept_E_probes/E_plan_before_history_cleanup_2026-12-02.md`。
- 拆分时只删去了历史记录（某一条以前怎么写、哪天改过、评审与校对的经过、划掉的文字）和已作废的设计。留下来的句子除少数几处外没有改写；改过的（删掉划掉的部分后重新接上的句子、补的项目符号与句末标点、改短的标注）和手写加进去的指路行，都逐条列在对照工具的输出里。删掉的内容都还在冻结的主计划里。
- **用词**【已定，作者 2026-11-23；`CONCEPT_PLAN_INDEX.md` 第 0 节"parent 与字段（field）两个词的分工"，以那里为准】：parent 只指 major parent；header 里带名字的项一律叫字段（field），其中类型是 concept 的那种就是本文件说的"视图"。
  类型是 concept 的字段的那条规则叫"字段 `ord` 的规则"，如 `ordered_group ?S ⟹ order (ordered_group.ord ?S)`；parent rule 只指第一个 parent 的那条，如 `ordered_group ?S ⟹ group ?S`。
  "视图"是内部的词，用户可见的文字里不出现。本文件个别原句里的 non-major parent、视图 parent、视图的 parent 规则照这个意思读。
- 2.5 的那一条，以及 5.3 的"导入是什么""导入处与触发""证明里的导入""导入带来什么""导入的处理钩子""判据""副本怎样做""用哪些 `rewrites` 等式""做副本时多用的化简规则""`of_concept` 的细节""副本的登记""保持最新""同一个 family 里两个成员的副本""副本声明在哪"十四段，是现行设计的文本，不是冻结主计划的原句。
  被取代的旧设计在冻结主计划第 251 行与第 648–728 行。5.3 里其余各段（"selector Simpset""依据""`rewrites` 子句""`rewrites` 的义务以实例自己的 fact 为前提""成本"）是原句，加了注或改了个别说法。

---

## 2. concept 的定义

### 2.5 体内声明（本文件只收讲导入的这一条，其余在 A 区的文件）

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 251–251 行 -->
- non-major parent `q` 的规则在 `concept` 声明时**自动导入**【已定，作者 2026-11-11；导入什么 2026-11-22 改定，5.3】：以视图 `C.q \<S>` 为结构项，照 5.3 做副本、判、登记，副本的前提是 `C ?S`。
  - 默认只导 5.3 列的那几种规则，副本不起名；标了 `[concept_export]` 的 lemma 另绑有名字的副本 `C.q.E.fact`（如 `ring.add.monoid.assoc`，5.6）。
  - 这样导入的规则是 `C` 的一部分，`C` 被导入到别处时一并带上【已定，作者 2026-11-22】。
  - cases、induct 规则不在默认的几种里，只随 `[concept_export]` 走；通用规则按谓词 key 照常被 `cases` 找到。

## 5. 实例（本文件只收 5.3）

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 648–728 行 -->
### 5.3 导入（import）

本节里文件开头列出的各段是现行设计；其余各段是冻结主计划的原句，加了注或改了个别说法。
- 被取代的旧设计在冻结主计划第 648–728 行：每条过了过滤规则的 lemma 都绑一个有名字的副本；标记 `[import]`、`[import no]`；全局实例也要写 `import_concept`；单条导入 `import_concept x.f`；同一实例导入两次报错。
- 现行设计默认只导声明、副本不起名，依据是测算（"依据"一段）：副本被按名字引用过的只有 2% 到 14%；带 simp 一类声明的副本只占一小部分，HOL-Algebra 的 268 条里 56 条，Padic_Field 的 5,839 条里 416 条。
- 标【concept E 定】的是会话 concept E 照作者的授权定的，每条标注写明它依据作者哪一句授权；作者可以改。
- 补不补的问题（规则在什么时候、哪些地方补成副本，intro table 在 theory 层怎样补全）以 concept B2 维护的 `CONCEPT_COMPLETION_PLAN.md` 为准，下文叫它"补全方案"，D1 至 D17 是它第 2 节的编号；本节与它不一致的句子以它为准。
  作者 2026-12-12 07:00:09 UTC 签了它第 6 节的功能代价与第 7 节的计算代价（「签」），07:51:37 UTC 令写进计划、走方案评审（concept E 在 concept B2 的转录里核过原话）。

**导入是什么**：把一个 concept 的规则复制到一个具体的实例或视图上，改写成用户在那里实际写的形式，让规则的声明在那个形式上生效。
- 例：group 的 `inv_inv [simp]` 左边是 `inv ?G (inv ?G x)`，匹配不到用户在整数上写的 `- (- x)`；副本 `- (- x) = x` 能。
- 被导入的那个实例或视图叫导入处，副本都做在它的结构项上。

**导入处与触发**【已定，作者 2026-11-22】
- 视图：`concept` 声明时自动导入（2.5）。major parent 的视图不是导入处【已定，作者 2026-11-30】：它没有被映射的叶子，改写什么也不改。
- 不带参数的全局实例（`int.group`）：`concept_instance` 证明结束时自动导入，用户不写命令。
  它排在存下这个实例的 `rewrites` 等式、登记它自己的 fact 之后，否则副本用不上这些等式、concept 前提也消不掉【concept E 定，照作者 2026-11-22 的授权】。
  怎样调到导入【concept C 2026-12-05 同意并给的签名；代码在它的工作拷贝里，未提交】：C 区的命令每声明完一个实例调一次 `Hooks` 实例 `Concept_Instance.Declared`，导入登记在上面
  （参数 `{name: string, binding: binding, theorem: thm}`，state 是 `local_theory`；在 `Concept_Reasoner.add_instance_entries` 之后、打印结束提示之前；定义常量的实例与不定义常量的成员都调）。
  `theorem` 是 C 区交给 `add_instance_entries` 的那一条：定义常量的实例是 `x.of_concept`，总带着前提 `concept t`（没有条件的实例也带）；不定义常量的成员是它的 fact。导入从它的结论读 concept 与结构项。
  "这套做法是一个函数"表里第三列的那条定理与 `q` 由它经与实例上下文共用的那个函数得到（"副本怎样做"里"concept 前提"一条）：C 区的 `Concept_Instance.instance_elements`，
  隐藏字段是字面的 `True` 时它的 `rule` 已用 `concept_holds` 消掉这条前提；导入不另写消前提的代码【concept E 定，2026-12-05 复审的修正】。
  每个实例都调，带不带参数、自动不自动由导入自己判，带参数的只记成可以用 `import_concept` 打开。
- 带参数的实例：不自动导入，用户写一次 `import_concept` 才成为导入处；此后它与自动导入处一样自动补（"保持最新"）【后半句已定，作者 2026-12-02】。指参数表不空的全局实例，与体内实例。
  证明里要这种结构项上的规则时用 `use_concept`（下面"证明里的导入"一段）。
  全局实例的参数表里，`for` 的变量与 `if x: "类型"` 引入的参数都算，不看写没写 `for`（C 区文件按参数表判，这里同它一致）。
  体内实例不论写没写 `for` 都算（如 `group.sub`、`group.opp`）：它的结构项带着宿主的变量【concept E 定，作者 2026-12-02 交它自决】。
  带条件、而常量是多态的全局实例也算，即使参数表是空的（"副本怎样做"里"concept 前提"一条）【concept E 定，2026-12-03；补全方案 2.1 第 9 项照此定，代价列入它第 6 节，作者已签】。
  intro table 在这种实例上经补全方案的 D3 也补全，不靠导入。
  理由：改写之后，规则用来匹配的那一部分（如 simp 规则的左边）会失去把它与这个实例连在一起的常量。`sub` 的 carrier 是参数 `H`，group 的 simp 规则"乘积在 carrier 里"改写成 `x ⊗⇘G⇙ y ∈ H`，左边匹配任何"乘积属于某集合"。
- 不定义常量的 family 成员也是一个导入处：`int.comm_monoid` 的结构项是 `int.monoid`，导入的是 comm_monoid 那条链，有名字的副本叫 `int.comm_monoid.E.fact`【concept C 定；C 区文件 5.6"不定义常量的成员，它的名字能做什么"】。
  它自动与否随它所接的成员【concept E 定，作者 2026-12-02 交它自决】。
- `import_concept` 的参数：concept C 体内，`import_concept x` 导入 `\<S>.x`，`import_concept y.z` 导入 `\<S>.y.z`；参数是从 `\<S>` 到某个 concept 字段的路径，指向在 C 下直接或间接定义的实例。全局，`import_concept x.D` 导入带参数的全局实例 `x.D`。都接受 `(in C)`。可连写 `import_concept a b c`，依次做。
  对已经是导入处的实例再写这条命令，什么都不做【已定，作者 2026-12-02】；视图写不出来。这条命令不能写在证明里。
  块里紧跟在同一块声明的体内实例之后写也行：实例的登记、`of_concept` 与 `rewrites` 等式在声明时就进了块的背景 theory，导入从那里开始，做出的副本与块外声明再导入、块外声明而块里导入两种写法相同【原型上核过，2026-12-08】。
  写在实例上下文里（`context group.sub begin … import_concept x … end`）时，`x` 是这个实例所声明的 concept 的体内实例，作用在实例项上；不是宿主的体内实例 `x`
  【concept E 定，由 C 区文件第 1 节"打开一个实例就是在这个结构里面工作"推出；作者 2026-12-07 07:08:27 UTC 听过讲解「没有异议」】。
  它打开的导入处：在 `context group.sub` 里写 `import_concept opp`，打开 `group.opp (group.sub ?G ?H)`；在 `context int.group` 里写 `import_concept sub`，打开 `group.sub int.group ?H`。
  这一处与宿主的导入处（`int.group`）共用一张"取了哪些组"的记录（"保持最新"里"记什么"）：它要取的组若已经随宿主的行在宿主的导入处取过（group 的块里写过 `import_concept sub`），就不再取，这条命令什么都不做；
  反过来，先在实例上下文里打开、group 的块里后来才写 `import_concept sub` 时，补到 `int.group` 的那些行所在的组已经取过，同样跳过。两种先后都只有一份副本、一个名字。
  这说的是一条 theory 链上的先后；互不导入的两个 theory 各走一种、再被第三个 theory 合并时，两边的副本都留着（"保持最新"里"记什么"）。
  实现上的几点【concept E 定，2026-12-07】：
  - 体内实例 `x` 的上下文里写 `import_concept y`，这一处的定理照块里写 `import_concept x.y` 的做法从块的结构项走出来，所以两处做出的副本相同，同一条规则不在两处成为两条不同写法的副本；
    这一处有自己的名字，所以两条命令先后写都各自打开。
  - 有名字的副本绑在"这个实例的名字加路径"下（`int.group.sub.group.foo`、`group.sub.opp.group.foo`），与别的导入处同一个规矩。
  - 不论块里与实例上下文里哪条命令在先，都是先到的为准：每个打开的导入处一打开就记下它的各组（"保持最新"里"记什么"），这一处与实例自己的导入处都是。
  - 它站在体内实例上，与体内实例处一样不取经过体内实例的行（"导入带来什么"）。路径上可以指 `D` 的祖先的体内实例，与块里的写法一样。
  这一处像别的带参数的实例一样被打开，此后自动补。它的副本声明在 theory 层（开着的上下文里也声明一次，"保持最新"），不进任何 concept 的表，所以不随宿主带到别处：
  实例上下文里做出的东西都声明在 theory 层（C 区的 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节）；随 concept 带走的只有 concept 的块里写的那一种（"导入带来什么"）。
- 单条导入 `import_concept x.f` 取消，由新的 attribute `of_concept` 接替【已定，作者 2026-11-22】。
  - **`r[of_concept "P"]`**：`P` 是一个 concept fact 的项，如 `"group int.group"`。
    先用 `concept_fact` 证出 `P`，再照 xOF 的做法用这条 fact 去填 `r` 的第一条 concept 前提【已定，作者 2026-11-23】。
    结果是规则 `r` 在 `P` 说的那个结构项上的副本，由与导入相同的那个函数做出。
  - **`r[of_concept _]` 与 `r[of_concept]`**：只是省去写项。在 concept 的块里与实例上下文里，`r[of_concept _]` 就是 `r[of_concept "D t"]`，`D t` 是所在的块或实例上下文自己的那条 concept fact，连同查登记表
    【concept C 定，2026-12-02，作者在它那边「交给你自决」；它采纳的是 concept E 的提案】。不写参数的 `r[of_concept]` 与 `r[of_concept _]` 等价【已定，作者 2026-12-02】。
    concept 的块与实例上下文之外写这两种，报错（文案在 10.1）。
    - 块里：`_` 指块自己的结构项 `\<S>`，concept fact 是块的假设；登记表里没有 `\<S>` 上的副本，查了也是现做，结果用块的假设消掉了规则开头的 concept 前提，只带这一个 hyp。
      与写出项时一样从 theory 建上下文，所以同一条规则在块里各处写 `[of_concept _]` 得到同一条定理，块里嵌套的证明中临时假设出来的东西够不到它。
      它取代 attribute `in_concept`【作者 2026-11-22 对 concept A1；归 A 区，`CONCEPT_BLOCK_NOTES_PLAN.md` 第 4 节】。块里按短名取到的仍是全局形式，不自动变换【作者 2026-11-22 对 concept A1】。
    - 实例上下文里（`context group.sub begin … end`）：`_` 指这个实例的结构项 `t`。`closed[of_concept _]` 是 destruction lemma `group.sub.closed` 的本地形式。
      上下文假设的是 `concept t`。规则要的是 `concept t`（destruction lemma）时用这条假设本身；要的是 `D t` 时用由它推出、在上下文里绑着名字的那条 `D t`。
      实例没有条件时（隐藏字段是字面的 `True`，如 `int.group`、`int_mod`）上下文不假设东西：`D t` 是实例自己的那条 fact，`concept t` 由类型层的 `Concept_Type.concept_holds` 给出。
    - 查登记表的后果，分四种实例上下文【后三种是 concept E 的读法】：
      本身是导入处、没有条件的（`context int.group`）：取回声明过的那一条，所以 `simp del: foo[of_concept _]` 删得掉它。
      带参数、副本不带前提的（`context int_mod`）：上下文里的结构项是固定的 `int_mod n`，它对得上存着的 `int_mod ?n`，这个实例被打开过时交回那条带 `?n` 的原件（"`of_concept` 的细节"第 2 步）。
      副本带前提的（`context group.sub`）：上下文里的结构项是固定的 `\<S>.sub H`，上下文假设着 `concept t`，交给函数的 fact 不带前提。
      这个实例有没有被 `import_concept` 打开过都现做，得到固定的项上、不带前提的形式：存着的 `group.sub ?G ?H` 上的原件带着前提，交来的 fact 不是那一处自己的定理，不交回它（"`of_concept` 的细节"第 2 步）。
      要指到打开时声明的那一条，写 `r[xOF group.sub.of_concept]`。
      带条件而没有参数的全局实例（`context f`，`f: field … if …`）：上下文假设着 `concept f`，同样现做，得到不带前提的形式；声明过的那一条开头带着前提 `concept f`，要指到它写 `r[xOF f.of_concept]`。
  - xOF 与 `of_concept` 给出同一条定理：`r[of_concept "P"]` 的结果就是 `r[xOF th]`，`th` 是一条证出 `P` 的 fact。
    定义本身如此（上面 `r[of_concept "P"]` 那一条）；xOF 填完之后对 concept fact 做的改写也与 `of_concept` 相同【已定，作者 2026-11-22】。
    xOF 也查登记表、取回存着的副本：由上一句推出，两者共用一个函数（"`of_concept` 的细节"第 2 步）【concept E 定；作者 2026-12-07 07:08:27 UTC 听过讲解「没有异议」】；A 区文件 2.6 已照它写。
  - fact 名的写法归 xOF（`r[xOF int.group]`），`of_concept` 不收【已定，作者 2026-11-23】。
  - xOF 对 concept fact 的处理与 `of_concept` 一致【已定，作者 2026-11-22】；他当时"都会做 case split"那半句随 2026-12-12 定的不做 case 分解作废（"改写里的 case 分解：不做"）。
  - 结果消掉了开头的 concept 前提时，规则上非负的 `consumes` 相应减去，case 名不动（concept A1 与 concept B 的约定，不是作者的决定）。
    照这个数法推到一般的情形（concept E 2026-12-09 补，xOF 可以填后面的 concept 前提、fact 可以带几条前提）：只在消掉的那条在 `consumes` 数到的前几条之内时减；放到开头的前提每条加一；计数是 0 时不动。
  - 导入处登记表存下每条声明过的副本；有存着的就取回那一条，没有就用同一个函数现做【已定，作者 2026-11-22】。
    按 `P` 说的那个结构项去查，是 concept E 的写法。细节在下面"`of_concept` 的细节"一段。
  - `of_concept` 同时是一个保留的 fact 名（`group.sub.of_concept`，C 区文件 5.1）；fact 与 attribute 不在一个名字空间【名字已定，作者】。

**证明里的导入：`use_concept`**【已定，作者 2026-12-02】
- `use_concept K: "P" 证明` 等于 `have K [extract_concepts]: "P" 证明`，再在 `P` 说的结构项上导入【已定，作者 2026-12-03：「其实就是 先 have，with the `[extract_concept]` attribute，然后再导入」】。`P` 是一条 concept fact，如 `"group (G.sub H)"`。
  命令像 `interpret` 一样把 `P` 作为目标交给用户证，证完才导入。
  例：`use_concept "group (G.sub H)" by concept_fact`，之后 `a ∈ H ⟹ b ∈ H ⟹ a ⊗ b ∈ H` 这类目标 `simp` 证得出。
  带 `[extract_concepts]`（B 区的 attribute，`CONCEPT_FACT_ENTRY_PLAN.md` 1.3）是因为判据把没有变样的规则留给原规则：原规则的 concept 前提 `D t` 要在这个证明块里证得出，所以证出的 `P` 要交给 `concept_fact`。
- 可以写几条命题，就是几个目标。一个前缀只管一条命题；几条都要起名时写 `use_concept K1: "P1" and K2: "P2"`；一个前缀后面跟几条命题时报错（文案在 10.1）【已定，作者 2026-12-03】。
  不写前缀时可以连写几条，那时什么都不起名。
- 导入的是什么：对 concept 的表里（"导入带来什么"）每条带声明的规则 `r`，取 `r[xOF 证出的那条 fact]`（与 `r[of_concept "P"]` 是同一条），
  通过判据的，照原声明放进证明上下文，到当前证明块结束为止。声明时不出"重复声明"的 warning（像 stock 的 `interpret`）。
  "照原声明放进证明上下文"由各条声明的处理函数的 `declare` 在证明上下文上做（"导入的处理钩子"）：默认是把 attribute 挂在副本上；
  `[concept_intro]` 的副本在证明里也是把 attribute `[concept_intro]` 挂在副本上（行带 `!` 时带 `!`，两种形式都挂），进这个证明上下文的 intro table【concept E 定，2026-12-05 方案评审的修正】。
- 一次 `use_concept` 是"导入的处理钩子"里"一次调用里声明的先后"说的一次调用：它的添加行与删除行照行的先后生效【concept E 定，2026-12-05 复审的修正】。
  证明里没有导入处，也没有登记表；删除行作用在这次调用里已经声明的副本上，按结构项与原规则的命题找（登记表的键去掉导入处那一项）。证明上下文里不另存东西：
  一组总是在一次调用里整组处理（下面"哪些不搬"），添加行与它的删除行必在同一次调用里。
  例：monoid 里先有 `r_one [simp]`、后来写了 `declare r_one [simp del]`；`int_mod` 没有在 theory 层打开过时，`use_concept "ring (int_mod 5)"` 先声明 `r_one` 的副本、再把它删掉，与 `interpret` 重放这两条 note 的结果一样。
  `[concept_intro del]` 在证明里不起作用：B 区只在 theory 里删（`CONCEPT_FACT_ENTRY_PLAN.md` 3.6 讲 `del` 的那一段）。concept 里已经删掉的 `[concept_intro]` 规则，它的副本在这个证明块里留到块结束，与 `interpret` 带进证明的这种删除一样。
- 名字：证出的 fact 像 `have` 的结果一样留在上下文里。写了前缀 `K` 时它叫 `K`，标了 `[concept_export]` 的 lemma 的副本叫 `K.名字`；
  不写前缀时什么都不起名，要按名字引用一条副本写 `r[of_concept "P"]`。
  `K.名字` 按处理到的组绑：照下一条被跳过的组里的 lemma 不绑 `K.名字`，一组都没有处理时只绑 `K`（stock 的 `interpret` 在已经登记的实例上同样什么都不绑）。
  例：`use_concept K1: "group (G.sub H)"` 之后写 `use_concept K2: "comm_group (G.sub H)"`，group 的 lemma `foo` 的副本叫 `K1.foo`，没有 `K2.foo`。
- 哪些不搬，按组判（一组是一个 concept 加一个结构项；结构项先照"判据"里"不重复做"一条化成同一个写法）。都不报错，目标仍要证：
  - 结构项是变量（`use_concept "group G"`）：原规则在变量上本来就对得上。
  - 这一组在 theory 层的某个导入处处理过。那一处的结构项与写出的相同时算（如 `int.group`，它的副本声明过了；带前提的导入处如 `f` 同样算）【已定，作者 2026-12-02】。
    写出的结构项只是那一处结构项的实例、那一处的副本又不带前提时（`import_concept int_mod` 之后写 `use_concept "ring (int_mod 5)"`），按行判：
    那一处存着副本、并且这一行里处理函数管的声明它都声明了的行不搬，全局带 `?n` 的规则在 `int_mod 5` 上已经对得上；其余的行照常搬。
    不搬的行是 concept 自己的规则时，`r[of_concept "ring (int_mod 5)"]` 交回的也是那一处的那一条。
    concept 自己的规则与视图处、体内实例处做出的行都照这一条判（经视图 `ring.add` 来的行同样）。
    做出的行不搬时，第一版的 `r[of_concept …]` 查不到那一处的副本、现做一条（11.5 讲 `of_concept` 取回存着的副本的那一条），用它写 `simp del` 删不到那一处声明的规则。
    两种行即使那一处声明全了也照常搬：带删除的行，这样删除作用在这次调用先前声明的副本上（"一次调用里声明的先后"）；带前缀的调用里标了 `[concept_export]` 的行，为了绑 `K.名字`（下面"标了 `[concept_export]` 的 lemma"）。
    这两种多出来的只是与那一处重复的声明。
    不能整组跳过：那一处声明什么是照带 `?n` 的形式判的，前提里有左边没有的变量的 simp 副本在那里不声明，在 `int_mod 5` 上却该声明（原型上测到，整组跳过时缺这些规则）。
    照常搬的行，`r[of_concept …]` 在那一处查不到、现做，得到的就是这次调用声明的那一条，所以照样删得掉。
    例外：一行照常搬、而那一处又存着同一条规则的副本时，`r[of_concept …]` 交回的是那一处的原件，指不到这次调用在 `int_mod 5` 上的声明。
    这有四种来由：这一行有几个声明、那一处只声明了一部分；这条规则另有一行在那一处声明了；这一行带删除；这一行是带前缀的调用里标了 `[concept_export]` 的行（这时 `K.名字` 指的是这次调用的副本）
    【concept E 定，2026-12-06 已报作者；改正它 2026-12-03"是实例时整组都算"的读法；带删除的行、带前缀的调用、做出的行三处是 2026-12-06 第三次复审的修正】。
  - 这一组在这个证明块或包着它的证明块里被更早的 `use_concept` 处理过。处理过的组记在证明上下文里（像 stock 记 registration 的 identities），查找链上各 concept 的组一并记下：
    `"group (G.sub H)"` 之后再写 `"comm_group (G.sub H)"`，group 与 monoid 的规则不重搬【concept E 定，作者 2026-12-02「交给你自决」】。
- 除上面三种之外，查找链各表里的行全部搬，带"经过一次体内导入"标记的行也搬，结构项是体内实例的项时（`use_concept "group (G.sub H)"`）同样
  【已定，作者 2026-12-06 05:46:54 UTC：「我记得我以前的决策是要搬的啊，是全部统一搬的啊，是不区分"经过一次体内导入"标记的啊」；
  他说的以前的决策是 2026-12-02 的「留着，带。」，见"导入带来什么"】。
  "不再导入到任何体内实例上"那条规矩（"导入带来什么"里配套的一条）只管 theory 层的导入处：它为的是让自动补停得下来，证明里的一次调用不自动补、没有环。
  例：group 的块里写过 `import_concept sub` 时，`use_concept "group (G.sub H)"` 除了 group 的规则在 `G.sub H` 上的形式，还搬来讲 `G.sub H` 的子群的那些规则
  （前提是 `concept (group.sub (G.sub H) ?K)`），与一个全局的 group 实例得到的一样。
- 标了 `[concept_export]` 的 lemma：带前缀时照导入处的规矩，不看判据，绑名字 `K.名字`，原件的声明全挂（每条经它的处理函数的 `declare`，在证明上下文上做）；不带前缀时与别的规则一样看判据，不起名。
- 第一版不预先存带变量的副本，调用时现做；预存等量过再定【已定，作者 2026-12-02】。在 stock 库的替身上量到，代入一条存着的带变量的副本 5 至 14 微秒，现做时每处理一行 112 至 182 微秒（stock 库里分式域 `Frac` 的字段值取得到时 241 至 248），差 12 至 22 倍
  （`concept_E_probes/exact_import_counts_2026-12-02/`）。但整条命令省得不多：声明进证明的那一步两种做法都要付，按单价折算每次 `use_concept` 只省几毫秒到几十毫秒；预存还要多三样机制（存在哪里，concept 加了规则时怎样跟上，参数本身是实例时代入之后要再改写）。
  所以等原型能跑、在 concept 的代码上量过再定（11.5"要做的测量"）。作者另令一个小组看导入的优化有没有更好的做法（`concept_E_probes/pretest_team_2026-12-02/`），它的结果回来后再看这一条。
  作者 2026-12-02 批的门槛是"差到十倍以上再加预存"。原型上量过（2026-12-06，测试用的小 concept，带参数与条件的实例 `capped` 打开之后，在 `capped 5` 上 monoid 的整张表）：
  现做并声明 954.5 微秒，那一处存着的 8 条副本代入、填掉前提并声明 37.7 微秒。这两个数比的不是同一件事，门槛那一条还没有量成：
  - 那一处存着的副本是照带 `?n`、带前提 `concept (capped ?n)` 的形式判过该不该声明的；代入具体的值、填掉前提之后，判的结果会变。所以"把导入处存着的副本代入"得到的规则比现做少，不是正确的预存。
  - 实测：`capped 5` 上现做给 simplifier 5 条规则，存着的副本代入之后只给 2 条。少的是左、右单位元（带 `?n` 时前提里有左边没有的变量，这样的 simp 副本不声明）
    与 `0 ∈ {0..5}`（带前提时左边没有点出是哪个结构，`Concept_Package.left_shows_instance` 不让它作 simp 规则；前提填掉之后可以）。
  - 存全部行的副本、代入、调用时重判：量过的只是其中一部分步骤（同一个例子上 17 条副本代入、消前提并各按 simp 判一遍，共 147.6 微秒），整次调用快多少没有量；
    代入具体的值本身不保证与现做相同（专题文件第 2 节）。
  第一版照已定的现做。
  作者 2026-12-06 09:31:02 UTC：「我认为预存如果能安全的话会是很好的功能，请积极研究」。研究小组（九个 Opus agent，只读代码）的结论：带变量存着、代入具体值的形式做不到既安全又干净；
  能安全做的是重用证明里做过的副本（同一个 concept fact，只差自由变量的名字）。
  作者 2026-12-06 11:09:57 UTC 赞同先做能确保安全的这一种，11:10:21 UTC 令先写专项计划、走方案评审、现在不开工。
  他 12:32:16 UTC 定：这个缓存先不做，方案留着、仍走评审；只做"只在需要时才拆 fact"（合条件的调用先不拆交来的 fact，有规则的改写要启动搜索时才拆）。
  12:56:17 UTC 定这一项现在就做：concept E 的 compact 之后、专题文件的评审通过之后开工。
  缓存本轮开发不做【已定，作者 2026-12-07 07:49:37 UTC：「最近一个月都不会做的，本轮开发不做」】。
  所以 `use_concept` 在子群上比 stock 的 `interpret` 慢 1.6 至 2.2 倍（11.5"要做的测量"）；这条代价本轮接受（补全方案 2.1 第 72 项，列入它第 7 节，作者已签）。
  13:37:33 UTC 定缓存只服务 `use_concept`，不服务 `r[of_concept "P"]` 与 xOF。
  两项的设计、理由、花费与没有定的问题都在专题文件 `CONCEPT_E_COPY_REUSE_PLAN.md`，本条不再展开。
- 实现照 `interpret` 的做法：一个目标命令，证完之后执行导入。
  这次调用的声明都挂完之后，调一次 `Concept_Reasoner.extract_concepts []`【concept E 定，2026-12-05 复审的修正】：`[concept_intro]` 在证明里拆出的东西先放在 B 区的 `Taken_Out` 里，要有人把它们放进查找表。
  平常是 note 一条 fact 时由 B 区挂在 `Proof_Context.Indexed_Facts` 上的函数做（`concept_reasoner.ML` 的 `take_indexed`）；导入的声明不 note 任何 fact，所以自己调这一次。
  不为了触发那个函数去 note 副本：那样不起名的声明会变成证明里的 fact。
- 它与 theory 层的 `import_concept` 是两条命令：那一条的参数是实例的名字，效果是全局的、以后自动补；这一条的参数是 concept fact，效果只到证明块结束。
- notation【concept D 定，2026-12-02，D 区的细节由它照作者的授权定；以 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 3.4、4.4、7.1 为准】：`use_concept` 自己不为 notation 做任何事。
  带下标的写法（`x *⇘G.sub H⇙ y`）不需要任何 fact，照旧可用。要在证明块余下的部分用不带下标的符号，用户在命题里写标记：`use_concept K: "group (G.sub H) ⟦structure⟧" 证明`；
  这个标记管命题、它自己的证明、以及其后直到证明块结束的证明文本。实现上，证完之后调一次 D 区在 Pure 里的入口，把命题上的标记加进当前证明块（函数名等 D 区有了代码再定；没有装 D 区时什么都不做）。
- **不做的**【已定，作者 2026-12-02】：不在 concept extraction 里自动导入。他看过精确的数之后再次确认不做（替身上：一条讲 ring 大小的具体结构项的 fact 约 140 至 170 条副本；现做约 40 毫秒、预存后只代入加声明约 2 至 12 毫秒，这两个是按每行的平均时间折算的，没有直接量；拆一条 fact 本身 0.1 至 10 毫秒）；
  按 lemma 打标记、让它在 concept extraction 时导入的做法，作者提出后撤回。

**导入带来什么**
- **默认只导几种规则，副本不起名**【已定，作者 2026-11-22】。
  - 种类：带着有处理函数的 attribute 的规则（下面"导入的处理钩子"一段）【作者 2026-12-05 把固定的种类改成可以登记】。
    concept 自己登记的：`simp`、`iff`、`intro`、`elim`、`dest`、`rule`（只管 `[rule del]`）、`[concept_intro]` 与扩展的 `cong`；`!`、`?` 等变体在内。
  - 副本不绑名字，只登记进系统的 simplifier、classical reasoner、intro table，或由别的包的处理函数登记（扩展的 congruence 规则）。
  - 只在不导入这条规则就无法生效时才导入，怎么判见下一段。
- **有名字的副本只给标了 `[concept_export]` 的 lemma**【已定，作者 2026-11-22；标记的名字也是他定的】。
  - 每个导入处都给它绑一个有名字的副本，不看下一段的判据，原件的全部声明照旧重挂到副本上。
  - 声明照字面全挂，不因为副本会让工具报错或不停机而少挂【已定，作者 2026-11-22：挂这个标记是用户行为，用户需要知道自己在做什么】。
    例：带 `[dest]` 的 lemma `monoid \<S>` 在 `int.group` 上的副本没有前提，classical reasoner 报错，声明实例的命令失败；`Units G = carrier G` 带 `[simp]`，在把两边都改写成 `UNIV` 的实例上成了 `UNIV = UNIV`，`simp` 不停机。
    这两种后果作者都接受。合并 theory 时补齐（"保持最新"）碰到这种副本，报错出在那个 theory 的开头，同样由标这个标记的人负责。
    这类报错下面接一行，说明当时在把哪条规则导入到哪一处（10.1）。
  - 有了处理函数之后怎样全挂【已定，作者 2026-12-05：「按你建议来」】：原件的每条声明照书写的先后，有处理函数的经它的 `declare`、不问它的 `needed`；没有处理函数的把 attribute 本身挂上（参数里的项换成导入处的写法，"导入的处理钩子"一段）。
    所以 `[concept_intro]` 仍经 `add_system_entries` 进表、作为系统做出的规则，扩展的 `cong` 仍经 `add_extended_cong` 登记、被拒收时静默；其余的照字面挂，报错照旧。
    理由：这两种的拒收往往是结构上必然的（如子群 `group.sub ?G ?H` 上带 `?H` 只在条件里的 cong 副本，extended cong 的第三条限制总会拒收），报错只会让 `import_concept` 用不了；B 区与 extended cong 已为导入的副本定了这条路。
  - 没有反面的标记【已定，作者 2026-11-22】。
  - 标记记在 concept 的体内 fact 登记表里，可以事后用 `declare foo [concept_export]` 补。系统不自动打标记。
  - 名字的规则见下面"副本的登记"。
- **其余的 lemma 什么都不导**【已定，作者 2026-11-22】。
- **视图处导入的规则是这个 concept 的一部分，导入这个 concept 时一并带上**【已定，作者 2026-11-22】。
  - 例：ring 的加法视图 `add` 是交换群，monoid 的 `r_one [simp]` 在视图上的副本是 `ring ?S ⟹ x ∈ carrier ?S ⟹ plus ?S x (zero ?S) = x`（`plus`、`zero` 是 ring 自己的加法字段）。
    自己类型上的 ring 实例 `M`（`plus = myadd`、`zero = myzero`）导入 ring 时由它得到 `myadd x myzero = x`。
  - 视图的视图由此一层层带到。
  - 怎样做到【已定，作者 2026-12-01】：每个 concept 有一张表，记着导入它时要搬的规则（体内 fact 登记表，见下面"这张表只为导入而设"一条）。
    视图处做出的副本记进有这个视图的 concept 的表，成为它的一行。
    以后导入这个 concept，就是把它与它查找链上各 concept 的表读一遍，每行在导入处的结构项上做一份副本；不沿视图往下走，视图的视图靠这些行一层层带到。
  - 读哪些表由查找链定，也就是 concept 声明时定下的祖先（作者 2026-12-01 的"导入这个 concept，就是把它与它查找链上各 concept 的表读一遍"）。
    用户登记的 entailment `C ?S ⟹ D ?S`（B 区的 `CONCEPT_FACT_ENTRY_PLAN.md` 3.5）只管激活（哪些 concept fact 成立），不添表、不引起导入：C 的实例 `t` 上没有 D 的规则的副本。
    要 D 的规则在 `t` 上的形式时，theory 层写 `declare D.r[of_concept "D t"] [simp]`，证明里写 `use_concept "D t"`。
    这条功能上的代价作者已签【2026-12-12 03:02:03 UTC 在 concept B2 的会话里「签收这条代价」；concept E 在 B2 的转录里核过原话与所问】：
    结构只经用户登记的 entailment（`cc: cyc ?G ⟹ comm_group ?G`，实例 `Z7: cyc`），或只经关于任意结构的 introduction rule（`fdu: domain ?R ⟹ finite (carrier (ring.monoid ?R)) ⟹ ufield ?R`，实例 `Zr: domain`）才是 D 时，得不到 D 的规则的副本；
    D 的匹配部分被改写的 simp 规则在那里不出声地用不上，D 的部分上的 concept intro rule 也到不了（`group (units2 Zm)`）。用户的办法是上面两种写法；stock 的 `sublocale` 会带上这些规则，在这一点上 concept 比 locale 少。
    【作者 2026-12-11 09:19:11 UTC 在 concept B2 的会话里曾同意"导入随这种 entailment 走"；10:12:54 UTC 他说「我当时回答的是什么问题？当时我没仔细想，没仔细看，你是不是也把哪里搞砸了？」，
    10:15:27 UTC 对"随着走：包自动在 Z7 上做一份改写过的副本"问「这不就是 import 吗？你现在搞得连激活都走 import 了？？」；concept B2 据此撤回，回到 12-01 的设计；原话 concept E 在 B2 的转录里核过】
  - 视图处做出的副本不论在视图处通没通过判据，都记进表；判据只管这一行在这一处声明不声明【已定，作者 2026-12-01】。
    例：order 的 `le_refl [simp]`（结论 `le ?O x x`）在 ordered_group 的视图 `ord` 上是 `le (ordered_group.ord ?S) x x`，原规则对得上，这一处不声明，但记进 ordered_group 的表。
    ordered_group 的实例 `N`（`ord.le = myle`）导入 ordered_group 时读到这一行，做出 `myle x x`，在这一处通过判据并声明。不记的话 `N` 得不到它。
  - 这张表只为导入而设，别处不读它；它相当于 stock locale 的 `notes`（`Locale.add_facts` 存，`activate_notes` 重放）。表里有三种行：视图处做出的副本（上两条），块里写的 `import_concept` 做出的副本（下一条），和 concept 自己的规则。
    concept 自己的规则指：经某个 concept 的 target 存下（块里、`context C`、`lemma (in C)`、那里的 `lemmas` 与 `declare`）、定理全局形式第一条前提是这个 concept 的谓词的 fact，和带 attribute 的 header `assumes`。
    还有两种：theory 层写的、形状合适的、带 simp、intro、elim、dest、`iff` 或扩展的 `cong` 声明的规则（下面"theory 层写的规则"一条，补全方案 D9）；
    theory 层写的、形状合适的 `[concept_intro]` 规则（再下一条；补全方案 D8 的第二步起改经上一条的钩子成为行）。
    例：group 的块里写 `declare monoid.r_one [simp del]`，记在 monoid 名下（归档的规则在"保持最新"）。
    包替 header 假设加的 simp 规则 `C ?S ⟹ A ≡ True`（B 区的 `CONCEPT_FACT_ENTRY_PLAN.md` 3.6）也是 C 的行，行上的声明是 `simp`：C 声明时由 `Concept_Package.Declared` 上的钩子记下，包已经声明过它（一般形式），这里不再声明。
    这种行带一个标记，由它做出的行都继承这个标记，视图处做出的与块里的 `import_concept` 做出的一样；标记只用在"判据"里对它的副本多做的那一次检查上【缺口等导入来补是作者 2026-12-03 定的；记成行是 concept B2 的设计，读这些定理的入口由 concept A1 加】。
    那个读入口是 `Concept_Package.header_rules: theory -> string -> thm list`（一个 concept 得到了这条规则的各条定理；B 区入口计划 3.6 的终稿用的名字，concept A1 写的，已在 `contrib/concept` 里）。
    关掉它：在 concept 的上下文里对那条 header 假设写 `[simp del]`（`declare (in C) a [simp del]`，或写在块里）。
    在 concept 的上下文里删掉一条规则，simplifier 由它做出的规则里有包加的那一条时（这条假设本身，或重述它的 lemma），这次删除也记成 header 行的一次删除，到它在各导入处的副本；
    这正是 simplifier 连一般形式一起删掉的情形（它按命题认规则）；
    那一行带着这次的每一个删除，排在被删的那一行前面：`iff del` 也删掉一般形式（它也做 `simp del`），也就到副本；别的删除在副本上什么也删不到。
    假设是等式、否定、合取这类 `mksimps` 另作处理的形状时不是同一条规则，`simp del` 连一般形式也删不掉，副本也不动（否定有测试；等式、合取照 `mksimps` 的做法推的）
    【concept E 定，2026-12-07：B 区入口计划 3.6"关掉一条 header 规则"写的就是这个做法；concept B2 要的测试查出 `7328b05` 只删掉一般形式，`c20e5db` 补上（作者 07:40:51 UTC 批准提交）】。
    theory 层写的 `declare C.a [simp del]` 也删到这些副本：它照下面"theory 层写的规则"一条里的删除做，按命题在 concept 自己的行里找到 header 行（补全方案 D9 与第 6 节第 10 项；这是行为变化）。
  - **theory 层写的规则，形状合适的也是 concept 的行**【补全方案 D9，作者 2026-12-12 签了它的代价；方向是作者 2026-12-12 02:49:56 UTC 在 concept B2 的会话里自己提的；
    形状、钩子与删除出自 concept E 的测量报告（`concept_E_probes/theory_level_rows_2026-12-12/` 的 `shape.md`、`hook.md`、`measure.md`），由补全方案的 Fable agents 定】。
    - 要解决的：TAT、AoA 那样写在 theory 层的库，simp 与 classical 规则到不了实例与同态那样的视图。
      例：theory 层写 `lemma inv_inv [simp]: "group G ⟹ x ∈ carrier G ⟹ inv G (inv G x) = x"`，它不在任何表里，`int.group` 上没有 `- (- x) = x`；写在 group 的块里就有。
    - 看哪些声明：与块里的 fact 一样，这条规则带的每个有处理函数的声明都算（"导入的处理钩子"），不另列一张种类表；`[concept_intro]` 除外，它走下一条。
      这个例外在补全方案 D8 的第二步去掉【已定，作者 2026-12-12 08:53:11 UTC 在 concept B2 的会话里「要」；concept E 在 B2 的转录里核过原话与所问】：
      从那一步起，theory 层写的、这个形状的 `[concept_intro]` 规则（`?x` 在结论里）经这个钩子成为行，只在保留的导入处（块里 `import_concept` 打开的体内实例处、实例上下文、`use_concept`）做副本。
      所以 `use_concept` 与块里的 `import_concept` 对这种规则也有用，不论它写在哪里。
      实现时，退下了的导入处在准备这一处之前先按处理函数滤掉这种行（`waiting` 准备导入处之前；方案评审裁判的提示）。
      作者接受的代价：每条这样的声明付这个钩子的那一扫；`use_concept` 每次调用，每条这样的行多 0.15 至 0.23 ms。
    - 形状，三条都满足才记成行：
      - 规则恰有一条 concept 前提（`Concept_Reasoner.is_concept_premise`），它是 `C ?x`，`?x` 是 schematic 变量。
      - 这条前提在哪个位置都行：记行时把它挪到最前，规则上非负的 `consumes` 加一（xOF 的数法，"导入处与触发"）。
        理由：classical reasoner 拿第一条前提当主前提，theory 层合理的 elim、dest 规则写成 `x ∈ Units G ⟹ group G ⟹ …`；只收第一条的话，这种规则几乎都进不来。
      - `?x` 出现在这种声明的工具拿去匹配的那一部分里，就是它的处理函数比的那一部分（"判据"）：simp、`iff` 是 `mksimps_context` 做出的规则的左边，intro 是结论，elim、dest 是主前提，扩展的 `cong` 是左边。
        `?x` 不在那一部分里时，副本在哪一处都不会被声明，记成行只是白做。
      - 不另加更窄的一条：六份语料上更窄的集合与这个相同。
    - 不记成行的（补全方案第 6 节第 10 项，作者已签）：两条以上 concept 前提的、没有 concept 前提的；locale 与 interpretation 的 fact；ML 里 `addsimps`、`addIs` 加的；证明里的声明（`simp add:`、`have [simp]`）。
      块里的 lemma 多带一条 concept 前提时今天是行，所以块里与 theory 层在这里不同。
      `open_bundle b begin … end` 块里声明的规则也不记成行：它们在 `end` 时由 bundle 的 target 直接存进 theory，不经过下面的钩子；要它们成为行，在块后写 `unbundle b`
      【D9 代码评审 2026-12-12 查出；要经过钩子得再改一处 Pure，语料里这种写法 85 处、没有一处在块里声明规则，所以不改；已知，暂未签收：作者签的那份单子里没有这一项，他 09:24:18 UTC 说代价都列为已知、暂不签收】。
    - 钩子【补全方案 D9 与第 9 节：改 concept 的 Isabelle 树，要构建，照构建的规矩办】：Pure 的 `Hooks` 的一个实例，调在 `Generic_Target.theory_target_notes` 的末尾（`src/Pure/Isar/generic_target.ML`，约 8 行；先例是 `Local_Theory.Local_Alias`）。
      参数是 `{kind: string, facts: Attrib.fact list, stored: (string * thm list) list}`：全局形式的 fact 连同它们的 attribute source，与 `Attrib.global_notes` 为它们存下的定理；state 是 `local_theory`。
      没有函数登记在上面时不调。导入用 `Concept_Package.as_stored` 把两者配成"存下的定理连同它的 source"，与 `Concept_Package.Noted` 收到的一样。
      不用 partial evaluation 之后的局部形式：partial evaluation 在第一个 mixed attribute 处停下，`[consumes 1, elim]` 的 `consumes` 就是一个，局部形式上便没有它（测试 `Theory_Rows_Test` 查到的）；存下的定理有。
      theory 层的 `lemma`、`declare`、`lemmas`、无名的 `context … begin … end` 连同它开着的各层、`unbundle` 都经过这里；
      interpretation、locale 里的 fact、包存 target 的 fact（`Concept_Package.storing_target_facts` 那几次）、导入自己声明的副本都不经过这里，所以不另设开关去挡它们。
      导入在上面登记一个函数，与 `Concept_Package.Noted` 那一支（"保持最新"里"note 怎样到导入"）共用记行、当场补、把副本声明在 theory 与块的每一层的代码：
      先留下带有处理函数的 source 的条目，判形状（第三条用处理函数登记的"工具匹配的那一部分"），然后记行、补。
    - 删除：theory 层的 `[simp del]`、`[rule del]`、`[iff del]` 记成删除行，照"导入的处理钩子"里的"删除"跟到各处的副本。
      找哪些行：concept 自己的行（块的、header 的、theory 层的）里工具认得出是这条规则的，每个命题各取最近记下的那条；比法照工具自己的（simp 比 `mksimps` 做出的规则的命题，`rule del` 比 `full_prop_of`，`iff del` 两样都比；变量名不同就是另一条规则），不先判形状。
      例：header 假设 `a` 标了 `[simp]` 时，`declare C.a [simp del]` 找到两行，`a` 自己的行与包替它加的 header 行（两者的 `mksimps` 是同一条规则），两行各记一次删除，上面 238 行说的"删到这些副本"由此做到。
      `iff` 照 `iff` 整个处理（它的 classical 与 simp 两半不分开记）。Isabelle2026 没有 `[intro del]`，intro、elim、dest 的删除都是 `[rule del]`。
    - 重复：最近一条有这个命题与这个声明的自己的行是一次添加、之后没被删过时，这次添加跳过（同一条规则声明两遍，块里的规则在 theory 层再声明一次）。
      "删过"不论用哪个 attribute 删：`[intro]` 之后的 `[rule del]`、`[simp]` 之后的 `[iff del]` 都算，之后再写 `[intro]`、`[simp]` 就记成行。
      先声明后删除的留成一对行，以后的每个导入处都重放这一对（补全方案第 6 节第 10 项）。
    - 成本（补全方案第 7 节，作者已签；基准是整个语料的导入时间，如 HOL-Algebra 352.6 ms、Padic_Field 1517 ms）：六份 stock 语料上每份 2 至 4 条这种规则、没有做出副本，+0.03% 至 +0.13%。
      三个带参数的导入处打开之后，每条合适的声明多 1.6 至 3.7 ms（11.5"要做的测量"）。钩子本身：没有包时每条 notes 命令约 0.1 µs，有算数的 source 时每条定理 1 至 5 µs（估计，没有跑）。
    - 什么时候打开（补全方案 D9 一行的门槛，concept E 做；第 4 节第 3 步）：钩子做好之后，在现有的材料与一个写在 theory 层的库上、照真实的导入处数量量，把每条记行的命令的时间分成扫表与做副本两部分。
      扫表超过约 10 ms：先给每个导入处加一个游标，或加"表到读它的导入处"的索引；做副本的时间大：把数报给作者；theory 层写的库上导入时间多 5% 以上：也报。
  - **theory 层写的 `[concept_intro]` 规则，形状合适的也是 concept 的行**【已定，作者 2026-12-05：「赞同要做这个」「赞同按窄的形状做」；起因是 concept B2 的检查报告 `concept_completion_unreached_check_2026-12-03/report.md` Case 2 的候选 4】。
    - 随补全方案 D8 的第二步退下（D11：intro table 在 theory 层的补全取代了它，所有形状都补）：B 区的钩子 `Intro_Rule_Changed` 与导入挂在上面的 `intro_rule_changed` 一起拿掉，
      这种规则从那时起改经上一条的钩子成为行，形状照上一条的，只在保留的导入处做副本（上一条"看哪些声明"，作者 2026-12-12 08:53:11 UTC「要」）。
      在那之前照下面几条做。
    - 要解决的：`ring R ⟹ group (units (ring.monoid R))` 写在 theory 层时不在任何表里，导入不给它做副本；`int.ring` 上 `ring.monoid int.ring` 已化成 `int.monoid`，目标 `group (units int.monoid)` 对不上通用规则，证不出，用户也看不出原因（打印时藏掉了 `ring.monoid` 这一层）。写在 ring 的块里就没有这个问题。
    - 形状：第一条前提是关于一个变量的 concept fact `C ?x`；结论的结构项里有这个变量的"一部分"（作用在 `?x` 上的字段，包括 parent 那一层、selector、被映射的叶子），而且那一部分上面还套着别的东西，不就是整个结构项。
      不算的：`cring R ⟹ ring R`（结论就是变量本身）；`ring R ⟹ ideal I R ⟹ ring (R Quot I)`（变量上只有构造，没有"一部分"）；`ring R ⟹ monoid (ring.monoid R)`（结构项就是那一部分本身）。
      这几种在实例上要么结论不变样、判据不做副本，要么由来源实例自己的 fact 证得出（`monoid int.monoid`），做了也是白做。
    - 做法：`[concept_intro]` 在 theory 层登记一条这种形状的规则时，另把它记成 `C` 的表里的一行（像 `lemma (in C)` 那样），此后"保持最新"照常：当场处理到现有的各导入处，以后的导入处与合并 theory 时补齐。
      行上的声明是 `concept_intro`（原规则写了 `!` 时带 `!`），删除时是 `concept_intro del`；行记下时得到一个序号作身份（"保持最新"里"记什么"）。
      `[concept_intro]` 是 B 区的 attribute，记行是 E 区的数据。B 区在 theory 层登记用户规则的那一支（`register_rule`）留一个钩子，导入在上面登记【concept B2 2026-12-05 同意，concept B1 做；2026-12-06 提交为 `contrib/concept` 的 `9910f97`，已推送】：
      Pure 的 `Hooks` 的一个实例 `Concept_Reasoner.Intro_Rule_Changed`（与 `Concept_Package.Declared` 同一做法），参数是 `Position.T * {rule: thm, safe: bool, delete: bool}`，state 是 theory；
      导入用 `Intro_Rule_Changed.add` 按一个优先级挂上（`safe` 是用户写没写 `!`，副本的安全标记照它给；删除时这一位没有意义），
      加入规则（`register_theory` 之后）与 `[concept_intro del]` 删除之后各调一次；只在 theory 那一支，不在证明里，不对系统做出的条目，不对 `[concept_extraction]`。
      theory 那一支包括：`context … begin … end` 里写的声明作用到背景 theory 的那一次；locale 的 interpretation 登记实例化之后的规则的那一次。
      locale 里声明（或删除）一条规则时：locale 已有 interpretation 的，当场按每个 interpretation 各调一次，交实例化之后的规则；还没有的，声明时不调，之后的 interpretation 调一次。
      在 interpretation 处调时，位置是 locale 里那个 attribute 所在的行，不是 `interpretation` 命令的行。
      【concept B1 的测试 `ai-artifacts/concept_B_prototype/port/ehook/EHook_Test.thy` 看过，2026-12-06；locale 的两句出自 B2 的代码评审的测试（20 项，裁定 `concept_B_code_review_2026-12-06r/ruling.md` 第 6 节），concept B1 同日告知】
      删除只在找到了这条规则、并且这条规则自己的行里有用户的声明时才调；只有系统登记过它时不调【concept E 定，2026-12-05 方案评审的修正；concept B1、B2 同日同意，入口计划 2.2 已照改】。
      它与"这个命题的条目带着用户的标记"不同的地方：经 selector Simpset 之后，用户的一条规则与系统的另一个命题的副本落在同一个条目上时（concept B1 2026-12-06 告知代码是前一种读法）。
      导入挂上的函数要照着钩子的这几点写（concept B1 2026-12-06 告知）：
      - 钩子里 theory 是看得见的：函数里再删一条不在表里的副本，会警告 "Not a declared concept_intro rule"。
      - locale 里一条不提 locale 参数的规则，有 N 个 interpretation 时调 N 次声明、只调一次删除；同一条规则再声明一次，会再调一次。
      - 删除按 `rule_prop`（先 beta-eta，再 `canonical`）比命题，函数比命题也要照这样比。
      - 调的时候 theory 里的事已做完：加入时条目已在表里；删除时放回的那一步已做完。
      理由：导入删自己的副本用的正是 `[concept_intro del]`（"导入的处理钩子"里"删除"一条），视图处的副本又恰是这种形状，调了就会把它当成用户在 theory 层删规则。
      用户自己也声明过与某条副本同一个命题的规则时，导入删这条副本会连用户的那条一起删掉（B 区按命题删，与 `simp del` 删任何人声明的规则一样），这时钩子照调，导入记下"用户的这条规则删了"，是对的。
      删除也记成行，照"保持最新"跟到各导入处，把副本删掉。别的种类的 theory 层删除走上一条"theory 层写的规则"里的钩子，不走这里。
    - 包自己往 theory 存一个 target 的 fact 时，这个钩子不记行【concept E 定，2026-12-05 方案评审的修正】。
      块里、`(in C)`、`context C` 的 note 与带 attribute 的 header `assumes` 存进 theory 时，`[concept_intro]` 同样走到 `register_rule` 的 theory 那一支、调到钩子；
      它们已经由 note 或声明记成行（上面"concept 自己的规则"），钩子再记就是同一条规则两行，每个导入处做两遍。
      范围由包给出，不比较项，B 区不加开关：`Concept_Package.storing_target_facts: theory -> bool`，包在往 theory 存一个 target 的 fact 之前置真、存完清掉（同一次对背景 theory 的操作里做完，同 `Context_Position` 的可见性那种做法）；
      它为真的范围：`notes` 的那次 `Attrib.global_notes`（concept 的 target 与实例上下文都算），声明时包存 header `assumes` 与 parent 的 notes 的那几次。
      导入挂在钩子上的函数读到真就原样交回【concept A1 2026-12-05 同意并定的名字；已在 `contrib/concept`（`00ec74c`）】。
    - 成本（作者 2026-12-05 定分母是整个导入的时间）：十份 stock 库的替身上，人写的库里 theory 层的这种规则（替身判"窄"用的是"变量出现在任何函数符号之下"，比这里宽）做副本的部分加 1.3% 至 3.3%（同一次运行里新增的对与原有的对的时间之比，`concept_E_probes/intro_rows_2026-12-03/S/table_r1.txt`）；
      登记进 intro table 替身量不到，真代码探针上一条 206 微秒（做这条副本 32 微秒，`intro_rows_2026-12-03/R/results/result_main1.txt` 第 133、139 行），按它折算会再加约 1% 至 2.5%（折算，不是量的）。
      TAT 那样每条形状合适的定理都写在 theory 层并自动注册时远超 5%（同一张表"窄、全部"一行的同一次运行之比：七份以 record 为基的代数库 39% 至 55%，HOL-Analysis 与 Echelon_Form 约 8%；不含登记）：那是自动注册本身的代价，写在块里也要付，归 TAT 那一项定。
      concept 移植到第一个真实的库上之后含登记再量一次；超过 5% 时报作者。登记的单价随 B 区"副本登记时拆不拆、激活不激活"的决定变。
    - 原型（cslh19 上，concept B1 的 reasoner 移植 2026-12-03 09:04 的冻结）：35 个目标里只有通用规则与各实例自己的 fact 时证不出、登记了副本就证得出的 28 个，本来就证得出的 7 个（`result_main1.txt` 第 129 行）。
    不继承的话，体内实例处做出的行到了宿主的实例上不再受那一次检查，作者禁止的那种副本（带前提、左边看不出是哪个实例）会被声明成 simp 规则。
    `concept_instance` 绑的 fact、实例上下文里的 lemma、全局实例处做出的副本、写在实例上下文里的 `import_concept` 做出的副本都不进这张表，即使命令写在块里；有名字的副本与体内实例的 fact 都绑在 theory 层。
- **块里写的 `import_concept` 做出的副本随 concept 带走**【已定，作者 2026-12-02：「留着，带。」】：这些副本记进宿主的表，与表里别的行一视同仁。
  - 进表的是体内实例处做出来的副本，就这些：通过了判据而声明的（行上只带它在那里通过的那几种声明），与 `[concept_export]` 的有名字的副本（声明全挂）。
    判据一种都没通过的规则在体内实例处没有副本（"判据"第一条），也就没有行【concept E 的读法，2026-12-03：原文与视图处"都记进表"那一条放在一起读有两种读法，复审指出；补全方案 2.1 第 10 项照此定，列入它第 6 节；已知，暂未签收：作者 2026-12-12 07:00:09 UTC 签的那份代价单里没有这一项，他 09:24:18 UTC 说代价都列为已知、暂不签收】。
    这与视图处不同，理由：实例可以给视图的字段新的值（`ord.le = myle`），视图处没变的规则到了实例上会变，不记就丢；
    体内实例的字段是照宿主的字段与参数定的，在体内实例处没变的规则到了宿主的实例上，匹配的那一部分要么落在宿主的字段上（`inv ?G x`），这个实例上直接做的那一条就管它，
    要么仍写着体内实例的项（`Units (group.sub ?G ?H)`），原规则照样对得上【concept E 的分析，纸面上的；例外只有实例的 `rewrites` 等式左边写着体内实例的项这一种写法】。
    都记的话，每个实例上会多出带着 `concept (…)` 前提的重复规则：`foo [intro]: x ∈ carrier ?G ⟹ P (inv ?G x)` 在 `int.group` 上除了直接做的 `x ∈ UNIV ⟹ P (- x)`，
    还会有 `concept (group.sub int.group ?H) ⟹ x ∈ ?H ⟹ P (- x)`，`blast` 会去试它。
  - 进表的形式是开头加上宿主的 concept 前提的那一条：`C ?S ⟹ 体内实例处声明的那条副本`【concept E 定，2026-12-03 方案评审的修正】。
    例：group 的块里写 `import_concept sub`，体内实例处声明的是 `concept (group.sub ?G ?H) ⟹ x ∈ ?H ⟹ y ∈ ?H ⟹ x ⊗⇘?G⇙ y ∈ ?H`，进 group 的表的是 `group ?G ⟹ concept (group.sub ?G ?H) ⟹ x ∈ ?H ⟹ y ∈ ?H ⟹ x ⊗⇘?G⇙ y ∈ ?H`。
    这样表里每一行都以宿主的 concept 前提开头（视图处做出的行本来就是），做副本的函数不需要另一种情形。加这条前提不丢东西：`C.x.ambient : concept (C.x ?S ?a) ⟹ C ?S` 总是有（A 区文件 4.1）。
    规则上非负的 `consumes` 加一。体内实例处声明的那条副本不变。这种行带着"经过一次体内导入"的标记（下面配套的规矩要用它）。
  - 例：`int.group` 导入 group 时读到这一行，用 `group int.group` 填掉开头的前提，照常改写、照常声明，
    得到 `concept (group.sub int.group ?H) ⟹ x ∈ ?H ⟹ y ∈ ?H ⟹ x + y ∈ ?H`。
    这不使 `group.sub int.group ?H` 成为导入处，也不与"带参数的实例不自动导入"相抵：打开它的是写 group 的人在块里写的那条命令【concept E 的读法】。
  - 配套的一条规矩【已定，作者 2026-12-02】：经过一次体内导入做出来的行（连同它以后经视图得到的行），不再导入到任何体内实例上。
    没有它，自动补停不下来：子群的副本是 group 的新行，补到子群上得到"子群的子群"的规则，又是新行。"子群的子群"上的规则要用时写 `use_concept`。
  - 代价，由在块里写这条命令的人决定付不付：每个导入处上的行数至多乘以（1 + 打开了的体内实例个数）；
    结论里没有常量把它与这个实例连在一起的规则（上面那条的 `x + y ∈ ?H`）对得上别的目标，每对上一次要搜一次前提。不想让每个实例都带，就不在块里写，用的人在证明里写 `use_concept`。
  - 体内实例自己的 fact 不带【concept E 定，照作者 2026-11-22 的授权】。实例上下文里的 lemma 标 `[concept_export]` 没有效果。
- notation：notation 只来自用户写的标记，不看任何 fact（D 区的 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`）。导入只在一处碰它：
  concept 块里对不带参数的体内实例写 `import_concept`（如 `opp`）时，把它的符号条目并进这个 concept 的 notation table（D 区的表，不是上面说的导入用的表）【已定，作者 2026-11-14、11-15】；带参数的体内实例与全局实例不加条目。abbreviation 已不存在（6.2）。

**块在 concept 自己的结构变量上导入**【补全方案 D7，作者 2026-12-12 签了它的代价；原型是 concept B1 的 Part B，concept E 的裁定要它改四处（`concept_E_probes/verdict_block_self_import_2026-12-12/judgement.json`），补全方案照这四处定】
- 是什么：concept 的块里存下的规则，在 concept 自己的结构变量上再声明一份用 concept 的等式（节点的等式、`where` 映射的叶子的等式）改写过的副本，给没有入口先化规则的工具用。
  例：同态那样的 concept `ghom` 的块里写的 `[intro]` 规则提到 `group.monoid (GA h)`，用户的目标经 simp 成了 `MA (monoid_hom h)`；classical reasoner 不化简规则，`auto` 用原规则不声不响地失败（concept B1 的测试 T_B1）。
- 种类：intro、elim、dest、`iff` 的 classical 一半、扩展的 `cong`。simp 与 `[concept_intro]` 在这里什么都不做：simp 规则进 simpset 前先化（补全方案 D6），intro table 在 theory 层补全（D1、D2）。
- 只在规则里有 concept 的等式改得动的地方时做，先用一道不改写的检查挑出这种行；别的改写（实例的等式、selector 的值）不引起这一步。
- 做法（裁定的四处改法）：
  1. 不是一种导入处：是 `Concept_Package.Noted` 与 `Concept_Package.Declared` 的钩子记完行之后的一步，只看这条命令刚记下的 concept 自己的行。
     theory 层写的规则的钩子（D9）记完行之后也做这一步：那些行也是 concept 自己的行，与 `lemma (in C)` 记的一样（"保持最新"里"论证"一条）；theory 层的删除因此也删到这里的副本【concept E 的读法，2026-12-12】。
     每个 concept 准备一次 `C ?S ⟹ C ?S`，用"这套做法是一个函数"那一个函数做副本，各处理函数的 `needed` 照常判；副本按 concept 存在 theory 数据里（合并 theory 时取并），不进导入处登记表、不起名，删除经存着的副本做。
     所以它只在记下行的那条命令里花时间，不进当场补与合并时补齐的扫描；"`of_concept` 的细节"里"登记表里没有 `\<S>` 上的副本"照旧成立。
  2. 每个处理函数登记时多注明一项：在 concept 自己的结构变量上做什么（"导入的处理钩子"）。不在导入里按 attribute 的名字分派。
  3. `iff` 的 classical 一半不在导入里照抄一份：在 concept 的 Isabelle 树的 `clasimp.ML` 里把 `iff` 的参数解析做成一个函数，`iff` 与它的 classical 一半都由它做出，导出后者（补全方案第 9 节：改树，要构建）。
     导入用存着的 source 的参数调它，所以 `[iff?]` 的副本不进 claset。
  4. 副本经 `form_at` 做：先用整个上下文，开始搜时才拆 `C S`，同 `use_concept`。去掉原型里的探针之后重量：分开量准备、拆、做副本、判、声明，在 `ghom` 与 170 个 concept 的替身里一个带 qualifier 视图的深 concept 上；报出块里带声明的 lemma 有多少过那道检查。
- 代价（补全方案第 6 节第 9 项、第 7 节，作者已签）：
  - 改法之后重量（2026-12-12，cslh19，单线程，CPU 时间减 GC，8 轮取最少；基准是同一构建里关掉这一步，在块里 note 同样的 20 条 fact）：
    - `ghom` 上带节点等式的 `[intro]` 规则：每条 note 464 → 829 µs（+0.37 ms）；
    - 合成的深 concept（查找链 9 层，每层自有字段，两个带 qualifier 的视图）上带被映射的叶子的 `[intro]` 规则：440 → 810 µs、473 → 867 µs（叶子在下面隔 6 层视图的那个视图上）；
    - 不要改写的 `[intro]` 规则 +10 至 +19 µs（只有那道检查），只带 simp 的 +3 至 +8 µs；
    - 分开量（探针，9 轮平均，每条）：检查 4 至 12 µs，准备 45 至 49 µs，做副本 133 至 225 µs，判 2 至 3 µs，声明在 theory 64 至 72 µs、在块的各层 66 至 75 µs；拆 `C ?S` 一次也没有发生（拆一次 24 µs）。
    - 原型上是 +0.70 ms 与 +0.08 ms。
  - 块里带声明的 lemma 有多少过那道检查：现有的九个测试会话（D7 自己的测试除外）记下 314 行，声明在这里有事做的 32 行，过检查的 0 行；没有用 concept 写成的库可数。
  - 证明里的 `auto del:` 永远删不到；副本没有名字；别的导入处可能多做重复的 classical 副本。theory 层的 `[rule del]` 经 D9 删得到（测过）。
- 某一步失败时，报错下面接的那一行是新文案，要作者逐字批（10.2）。
- 什么时候打开：改完、重量之后（补全方案第 4 节第 3 步，concept E 做）。重量出来每条要改写的 fact 超过约 5 ms，或导入时间多 5% 以上，回到 concept B2（补全方案 D7 一行）。
  重量的结果没有超过门槛：每条要改写的 fact 约 0.4 ms；测试语料上没有一行要改写，不要改写的每行多几微秒。

**导入的处理钩子**【已定，作者 2026-12-05：要求「import 那边需要一个通用的机制来允许用户挂上对各个 attributes 的处理钩子。然后对一些 import 跳过的这个优化要在 concept import 那边做，因为 concept 依赖于 the simplifier library」（04:56:13 UTC，在会话 extended cong 里）；
形状、普通 `[cong]` 不导入、后登记的不补，是他在本会话里批的（「赞同机制的形状」「赞同普通的 [cong] 规则不导入」「不补」）；设计材料 `concept_E_probes/import_hooks_2026-12-05/`（三份独立的设计，结论一致）】
- 是什么：concept 在 theory 数据里存一张表，从 attribute 的全名（`Attrib.check_name_generic` 给的，也是表里的行存着的 attribute source 头上的那个名字）到一个处理函数。
  导入在一个导入处处理一行时，对这一行的每条声明查表；查得到就照它的处理函数做，查不到就不管。一行的声明都没有处理函数、又没标 `[concept_export]` 时，这一行在这一处不做副本。
- 处理函数是两个 ML 函数，只从 ML 登记（`setup`），不加 Isar 语法，没有用户可见的文案：
  - `needed`：这条声明在这个导入处要不要。收的是表里存的那一行（一般形式）、做好的副本、这条声明的 source、这一行是不是 header 行；在 theory 自己的上下文里跑（同"判据"）。
    还收"判据"里"对上了还要看对到的是不是这一处的结构"一条要的三样：这一处的变量还固定着的副本（用到才做）、填进去的那个 fact 的结构项、问一条 concept fact 在这一处证不证得出的函数。
  - `declare`：怎样把这条声明挂到副本上。它作用在一个 `Context.generic` 上：theory、开着的块的每一层、证明上下文（`use_concept`）各做一次，位置不显示（同 stock 的激活，`locale.ML` 556 行起）。
    默认是把 attribute 本身作用在副本上（`Thm.attribute_declaration` 加 `Attrib.attribute_generic`），与 stock 的 locale 重放一样；删除也走它，挂的是带 `del` 的那条 attribute。
    处理函数登记时可以注明"攒一批"：它的添加不逐条做，一批一起交给 `declare`（下面"一次调用里声明的先后"）。
    也可以注明它连只经 selector Simpset 改写的那种形式一起声明（"这套做法是一个函数"交回的那个用到才算的值）：登记表据此把那种形式记在副本旁边。concept 自己只有 `[concept_intro]` 两样都注明。
    还注明它在 concept 自己的结构变量上做什么（"块在 concept 自己的结构变量上导入"）：什么都不做（simp、`[concept_intro]`），做自己（intro、elim、dest、`rule`、扩展的 `cong`），交给另一个处理函数（`iff` 交给它的 classical 一半）。
    别的包登记的处理函数不写这一项时是"做自己"，与它在别的导入处一样【补全方案第 9 节：Fable agents 定的设计，告诉作者、不问】。
    还注明两样，theory 层写的规则用（"导入带来什么"里那一条）：工具拿规则的哪一部分去匹配（形状的第三条看变量在不在里面；内置的 `needed` 也用同一个）；
    工具凭哪些命题认一条规则（theory 层的删除凭它找行：simp 是 `mksimps` 做出的改写规则的命题，`iff` 是这些加上规则本身的，别的是规则本身的）。
    内置的 `iff` 因此有自己的处理函数，它的 `needed` 仍与 simp 的相同。
  - 只写"工具拿规则的哪一部分去匹配"的用户，用现成的 `needed`（照"判据"：副本的这一部分不是一般形式那一部分的实例，或只在别的结构上是、而规则的 concept 在那里证不出，就要）与默认的 `declare` 即可。
- 副本仍由"这套做法是一个函数"那一个函数做，每对"行与导入处"至多一次，几个处理函数共用；只有某个 `needed` 要它时才做。
- 一次调用里声明的先后【concept E 定，2026-12-05 方案评审的修正】：
  - 行照表的先后处理：查找链上从根到叶（"副本的登记"），同一张表里先记下的在前。
    各条声明（添加与删除）照这个先后逐条生效，与 stock 的 `Locale.activate_notes` 重放 notes 一样（`locale.ML` 517 行起）。
    副本仍然全部从调用开始时的 theory 做出、做完之后才声明（"这套做法是一个函数"），这里定的只是声明的先后。
  - 几次调用之间是到达的先后【Fable agent 代作者定，2026-12-08，作者 02:40:26 UTC「四个边角 run a Fable agent 去决策」；决定 `concept_E_probes/merge_corners_2026-12-08/decision.md`】：
    旧导入处照规则到来的先后声明各条副本，以后才建的导入处在一次调用里从根到叶声明，所以同一组规则在两处被试的先后可以不同（先写叶 concept 的 intro 规则、后写根的：旧处先试根的那条，新处先试叶的那条；stock 相同）。
    不同的只是先后，一处最后有哪些声明不受影响。副本被试的先后不作保证，什么都不能依赖几次调用之间的先后。
  - 所以删除作用到的"存着的副本"包括这次调用里前面的行刚声明的那些。
    例：group 里先有 `foo [intro]`，后来写了 `declare foo [rule del]`；之后新建的 `int.group` 上先声明 foo 的副本、再把它删掉，结果与 group 里一致。
    各条副本若攒到调用末尾才声明，删除那一行处理时还一条都没有存着，foo 的副本就留在了 `int.group` 上。
  - 不做"添加碰上后面的删除就两条都不做"的抵消：删除之后工具里留下的东西与从没加过不一定相同（B 区删一条规则时，它被拆开时得到的东西留着，`CONCEPT_FACT_ENTRY_PLAN.md` 2.3）。
  - 只有"攒一批"的处理函数不逐条做：它的添加攒着，在下一条删除（任何处理函数的）之前与调用结束时，一次交给它的 `declare`；它因此排在同一段里别的声明之后。
    concept 自己只有 `[concept_intro]` 这样登记，为的是一次导入调用通常只写一次 intro table 的 theory 部分；别的处理函数都逐条做，它们之间的先后（如 classical reasoner 里 `intro` 与 `elim` 规则的优先级随加入的先后而定）与 stock 重放时相同。
- concept 自己登记的八个（今天的判据搬进它们的 `needed`，不改）：
  - `simp`、`iff`、`intro`、`elim`、`dest`：比较的部分与"即使通过也不挂"的几种照"判据"；`declare` 是默认的。
  - `rule`：只管 `[rule del]`（`intro`、`elim`、`dest` 的删除经它）。
  - `[concept_intro]`：比较结论；登记成"攒一批"的。每条副本交两种形式（"做副本时多用的化简规则"一段）。它的 `declare`【证明里的与删除的做法是 concept E 定的，2026-12-05 方案评审的修正】：
    - 在 theory 上不挂 attribute，把这一批副本合成一次 `add_system_entries`（安全标记由 `!` 读出），见"副本的登记"；
    - 在开着的块的各层什么都不做：各层的 intro table 读的是 theory 那一部分（`concept_reasoner.ML` 的 `on_level`）；
    - 在证明上下文里（`use_concept`）把 attribute `[concept_intro]` 挂在副本上（行带 `!` 时带 `!`），走 `register_rule` 证明里的那一支；B 区没有给证明上下文用的系统入口，也不需要。
    - 删除不攒，照默认：对存着的每种形式挂 `[concept_intro del]`，B 区按命题删
      （`CONCEPT_FACT_ENTRY_PLAN.md` 3.6 里讲 `del` 的那一段："包登记的规则（实例的、视图的、导入的副本）照今天仍可以用 `[concept_intro del]` 删"；代码是 `concept_reasoner.ML` 的 `delete_rule`）。不另要一个删系统条目的入口。
    - 退下【补全方案 D8，作者 2026-12-12 签了它的代价】：intro table 在 theory 层的补全（D1 至 D3）做的正是这个处理函数在视图处与实例处做的事，所以它在这两种地方分两步改成"永远不声明"。
      只改它的 `needed`，不拿掉处理函数：标了 `[concept_export]` 的 lemma 上的 `[concept_intro]` 照旧经它的 `declare` 全挂，不变成一条另登记的重复规则；有名字的副本、`of_concept`、xOF 不受影响。
      - 第一步，视图处：D1、D2 默认打开、concept E 的对照检查（下面）通过之后。
      - 第二步，实例处：D3 打开、D4 的对照检查做完之后。`Intro_Rule_Changed` 随这一步拿掉，theory 层写的 `[concept_intro]` 规则改经 D9 的钩子成为行（"导入带来什么"，作者 2026-12-12 08:53:11 UTC「要」）。
      - 仍做 `[concept_intro]` 副本的地方：块里 `import_concept` 打开的体内实例处、实例上下文里打开的导入处、`use_concept`。
        这些地方的副本是登记的规则，照今天的样子拆开（补全方案 D17 只管补出来的规则）；与 D3 补出的同一个命题时两条合并，副本是表里自己的规则，胜（补全方案第 2 节末）。
        体内实例处的副本照旧是宿主的表里的行，带"经过一次体内导入"的标记（"导入带来什么"里配套的那条规矩）。补全把它们带到宿主的视图与实例上，并读这个标记，不再把它们带进别的体内实例，这样保住作者 12-02「留着，带。」的那一刀。
        标记的形式【concept E 与 concept B1 2026-12-12 定，补全方案第 2 节同日照写；补全方案把它列为 agents 定、告诉作者的设计】：
        - 标记就是导入的行上已有的 `through_body`。副本声明时，导入把它逐条经 `add_system_entries` 交给 reasoner，存在条目上。
          一条副本带的值与这一处由它做出的行相同：在体内实例处做的为真，由带标记的行做的也为真。
        - 带标记的条目，补全不用体内实例的声明在它上面走任何一步，给变量代值的与不代值的都不走。
          concept 的等式、全局实例的等式、向前用的规则照走，得出的仍带标记。体内实例看它的 `ambient` destruction lemma，与导入的判断相同。
        - 补全用体内实例的声明走一步得出的条目，也带标记，与导入在体内实例处做出的行一样。
          不这样的话，导入在 `group.sub ?G ?H` 处的副本与补全经 sub 的等式得出的同一个命题合并后不带标记，深度记录又是副本的空记录，就能再走一步进别的体内实例。
        - 同一个命题的两条合并，不带标记的那条胜。
        - 在补全方案第 4 节第 1 步、D1 与 D2 打开之前交出，因为体内实例的 `rewrites` 等式今天已经进补全
          （`concept_instance.ML` 的 `note_rewrites` 在体内实例那一支也调 `add_rewrite_equations`；concept B1 核的，concept E 读代码核过）。
      - 对照检查（concept E 做，定 D8 的两步与 D4）：照补全方案第 5 节"对照检查"的定义做，以那里为准。它比的是证得出的目标，不比表里的条目：
        处理函数开着时 intro table 的 theory 部分里每一条（连同拆开副本存下的），在关掉的那一遍里由 `concept_fact` 在默认界限下证出；九个测试 session 的输出不变；已签的损失不算；条数与重复只报告。
        另报出与今天相比的净时间（这个处理函数每处做副本与登记的时间省下，补全每条等式的时间加上），分母与今天的量相同。
      - 检查丢了目标时：丢的是 D4 的情形（实例上 selector 直接作用在变量上的叶子），补全方案做 D4，再退第二步；没丢就不做 D4，那种叶子列为例外（补全方案第 6 节第 12 项）。
        丢了 D4 的情形以外的目标，那一种导入处照旧由导入做副本（视图处丢的，导入继续在宿主的各处、视图在内做这些副本）。
      - 退下之后的代价（补全方案第 6 节第 4、7 项，作者已签）：补出的规则第一条前提是视图上的 fact（`group (GA ?h)`），不是宿主的（`group_hom ?h`），搜索多走一步；
        导入额外用 `concept_import_simp` 改写的那种写法，补出的规则里没有。
  - 扩展的 `cong`（feature extended_cong 的 `[cong "关系"]`）：
    `needed`：副本本身读得成扩展 cong 规则（`Simplifier.read_cong`），并且一般规则不在副本的左边做副本做的事，或者只在别的结构上做、而那个结构在这里不满足它的 concept（与别的处理函数同一个判法，"判据"；比的部分是左边）。
    "一般规则在副本的左边做副本做的事"由 extended_cong 导出的 `Simplifier.covers_extended_cong: Proof.context -> thm -> thm -> bool` 判（先一般规则、后副本）：
    副本的左边与结论的关系是一般规则的实例（单向匹配，连类型），并且在这个匹配下副本改动的每个参数，一般规则都以支配它的前提改动（同一关系、至少同样的假设）；条件不比（extended cong 的 `extended_cong_redesign_2026-12-01/rule3/final.md` 1.5"The exact form"）。
    读不成扩展 cong 规则的副本不声明，也不留在导入处：普通的 cong 规则、自反定理、关系被实例化成等号而退化的副本、形状被拒的副本都如此【concept E 定，2026-12-11；原先写的是这种副本也交给 `add_extended_cong`、得到 `NONE`，工具里的结果相同，只是导入处不再留着用不上的副本】。
    `declare` 调 `add_extended_cong`（交回 `NONE` 时什么都不做），删除调 `del_extended_cong`。
    每个节点只用一条规则（最具体的；一样具体的取最后声明的），规则之间没有冲突的 warning（extended cong 计划 2.4）：同一个 head 上一样具体的两个副本，后声明的那个被选中。
    跳过不丢东西的前提是条件求解知道"子结构的元素也是宿主 carrier 的元素"（由 `concept (G.sub H)` 与 `if` 子句 `H ⊆ carrier G` 得出），归 B 区；`simp` 的判据今天就要这条事实。
    实现在 `concept_import.ML` 的 `cong_handler`，在以 extended_cong 为 base 的树上（concept A1 2026-12-11 换的 base，私有树 `64ba2a0`）；测试在 `Import_Test.thy` 的 "Extended cong rules" 一节。
  - 带下标前提的 cong 规则【concept E 定，2026-12-11；extended cong 计划第 8 节写明归 concept E；这一段作者 2026-12-12 03:48:09 UTC「批准」】：下标前提是规则里让结构或它的一个字段这个参数也能变的那条前提，如 `?S = ?G'`、`xc.carrier ?S = ?A'`。
    这种规则的副本取下面三种样子里第一种读得成扩展 cong 规则的；三种都不是时取第一种，它不导入。后两种只对填完之后读得成扩展 cong 规则、有这种前提、第一种又不是的规则才做。三种都带着导入处的同一组前提，所以在导出之前判。
    （一）照每条规则一样填完、改写，前提照一般规则留着。前提所在的参数改写之后仍是一个参数时就是这一种：成了复合项（带参数的实例上 `{..<n} = ?A'`，视图上 `gm.carrier (gr.gm R) = ?A'`），或成了不含导入处变量的项（不带参数的实例 `xn` 上 `UNIV = ?A'`）。
    （二）把下标前提换成等式：一条前提 `a = ?X` 让参数 `a` 变，`a` 由导入处填成（不含规则自己的变量）时，`?X` 取成 `a` 把其中导入处的变量换了名字的样子，这条前提换成每个被换的变量一条等式（`k = k'`）；新名字是原名加一撇。改写之后，一条等式的新变量在别处都不再出现时（改写把那个参数从结论里拿掉了），把它取回原变量、消掉这条等式。
      要它的地方：改写把结构并进了运算的头（`xc.op xn` 成了 `opx`），右边的 `xc.op ?G'` 却改写不动（extended cong 计划第 8 节的问题）。
      例：带参数的全局实例 `xw k j`（`carrier = "{j}"`、`op = "opw k"`）上，`?S = ?G' ⟹ ueqx x x' ⟹ ueqx y y' ⟹ ueqx (op ?S x y) (op ?G' x' y')` 的副本是 `k = k' ⟹ ueqx x x' ⟹ ueqx y y' ⟹ ueqx (opw k x y) (opw k' x' y')`，`j` 的那条等式消掉了；不带参数的实例上 `?X` 就是 `a`，前提用自反消掉。
    （三）把（二）的等式全用自反消掉：改写把参数放进了复合的参数里时（如 `op = "opw (Suc k)"`），下标在这条副本里不再化简（extended cong 计划第 8 节的"做法一"）。
    理由：（一）在前，因为它带着一般规则的前提（extended cong 计划第 8 节："副本要把一般规则有的前提都带上"；没有前提的参数被冻结，更具体的副本在它的节点上被选中）；在 `xn` 上换成（二）会把 `gk2` 的参数冻结。（二）在（三）前，因为只代入在带参数的导入处让参数在这条规则里不再化简，是一处功能损失。
    库里怎样写这条前提（extended cong 2026-12-11 告知；用哪种写法是 concept 的事，还没有定）：`read_cong` 只把"左边的一个参数与右边同一位置上的变量"之间的前提读成那个参数的改写。
    块里继承来的字段在规则里是 `monoid.mult (group.monoid S)`；写 `S = S'` 时参数是 `group.monoid S`，新值 `group.monoid S'` 不是变量，规则被拒。
    读得成的两种：前提写在整个参数上（`group.monoid S = M'`），或在声明这个字段的 concept 的块里写（`G = G'`），在子 concept 的结构上由匹配套上去。
- 不导入的 cong 规则【作者 2026-12-05 批：「赞同普通的 [cong] 规则不导入」，偏离 2026-11-28"一个 concept/concept instance 中的所有 cong rule 要被自动 import"】：
  - 普通的 `[cong]`（不带关系）：simplifier 里一个运算只有一条普通 cong 规则，后登记的顶掉先前的（extended cong 计划 3.6）。group 里关于 `mult` 的一条，导入到 `int.group` 上就成了关于 `+` 的普通 cong 规则，在每个 import 它的 theory 里顶掉 `+` 原有的；`add_extended_cong` 也不收普通规则。
  - `[cong entailment]` 与自反定理：不导入。
- 参数里的项：导入整体不是一个 morphism（每行的实例化不同；改写时假设规则的前提；按声明逐条判），用不了 stock 的整条重放。
  参数里的项另用一个只改写项的 morphism：照第 1 步实例化、再用做副本那一遍的 simpset 改写，经 `Token.transform`（`token.ML` 538 行起）作用在 source 上；用到时才算。内置的八个都用不到它（参数是 `!`、`?`、数字、`del` 这类字面量，`cong` 的关系从副本上读）。
  前提是行存着的 source 与行的定理用同样的变量：块里 note 的 attribute 原先不经 export，concept A1 2026-12-05 已在它的副本里改成经 `block_morphism` 送到各层（未提交）。
- 删除：一条声明是删除（第一个参数是 `del`，stock 的 `Attrib.add_del` 的写法）时不做副本、不跑判断，在每个导入处把这条规则存着的副本交给它的 `declare`（默认就是把这条带 `del` 的 attribute 挂在副本上，由工具自己删）；
  这一处没有存着的副本时不挂这条删除（那里生效的是通用的那条，note 本身已删掉它的声明）；宿主的表照下一条记。
  存着的副本按删除那一行自己的键找：导入处、结构项、原规则的命题（"`of_concept` 的细节"里登记表的键）；照"一次调用里声明的先后"，这次调用里前面刚声明的也在内。
  `use_concept` 没有导入处，键是后两项（"证明里的导入"）。
  `[concept_intro]` 的副本两种形式都删（"做副本时多用的化简规则"一段）。这回答了 11.5 里"note 里的声明怎样分出是哪几种、删除怎样认出"。
- 删除要跟到宿主的表【concept E 定，2026-12-05 方案评审的修正；设计材料 `import_hooks_2026-12-05/proposal_B.md` 与 `Q9_synthesis.md` 原有这一句，写进本文件时漏了】：
  副本会进宿主的表的导入处（视图处，块里打开的体内实例处），这一处在删除那一行自己的键（结构项与原规则的命题，上一条）下做出过宿主的行时，不论那一行在这里声明没有，删除在宿主的表里也记一行：
  （只按原规则找不够：ring 类型的视图处上 monoid 的 `r_one` 有两条宿主的行，一条经查找链落在乘法那一边的视图项上，一条来自 ring 自己经 `ring.add` 做出的行，结构项不同。）
  - 定理就是那条宿主的行的定理，不做副本；声明是这条删除；
  - 另记的三样（原规则、落在的项、"经过一次体内导入"的标记）与那条宿主的行相同；
  - 身份是"这一处，加上删除那一行的身份"（"保持最新"里"记什么"）。
  它照"保持最新"接着处理到宿主的每个导入处，在那里按自己的键（落在的项代入那一处之后的结构项、原规则的命题）找到存着的副本，一层层传下去。
  不记的话删除停在视图处。例：group 里 `declare foo [rule del]` 之后，ring 的表里经 `ring.add` 做出的那一行还带着 `intro`，`int.ring` 上已有的副本不删，以后的导入处也照样给它挂上。
- 后登记的处理函数不补已经处理过的"行与导入处"【作者 2026-12-05：「不补」】：与"不重判"、`concept_import_simp` 以后多了规则不重做是同一个道理。所以处理函数要登记在定义那个 attribute 的 theory 里，赶在任何 concept 用它之前。
  同名再登记时后来的取代先前的；合并 theory 时留排在前面的那个 parent 的。
- 成本（推算，没有量）：每条声明查一次表、每对"行与导入处"多一个闭包调用，不到 1 至 2 微秒；做一条副本今天是 61 至 150 微秒。原型上量。

**判据：什么叫"不导入就无法生效"**【concept E 定，作者 2026-11-22 把怎样判交给它与讨论小组；材料 `concept_E_probes/design_teams_2026-11-22/Q7_synthesis.md`、`Q7_challenge.md`】
- 逐个声明判【已定，作者 2026-12-02】。一条 lemma 带 `[simp, intro]` 时两种声明各判各的，副本只拿到通过的那几种；一种都不通过就不做副本。
  每种声明的判法就是它的处理函数的 `needed`（"导入的处理钩子"一段）；下面各条是 concept 自己登记的那几种的判法，扩展的 `cong` 的判法在那一段里。
- 怎样算"不导入就无法生效"【concept E 定，作者 2026-12-02 交它自决】：拿这一行的一般形式（结构项是变量的那一条）去对做完的副本，只对下面说的那一部分；对不上，原规则在这一处用不了，需要副本；对得上就不需要。
  表里视图处做出的行同样处理，"一般形式"就是表里存的那一行。另一种写法是"副本与不做改写的实例化不同"。两种在替身上差得很少：各 concept 声明时这一种少 6 条（只看匹配位置时 1,542 对 1,548），49 个全局实例导入处上这一种多 10 条（922 对 912）。
  差别出在两种行上：改写了、但改写后仍是原规则的一个实例的行，这一种不做副本；实例自己的等式在实例化那一步就已经起作用的行，这一种做副本。
- 比哪一部分，看这种声明的工具自己不会去改写哪一部分：
  - `simp`：simplifier 从这条定理做出的每条 rewrite rule 的左边。条件与右边 simplifier 自己会化简。
    这些规则有两种：等式，与登记过的关系的陈述（extended cong 计划 3.4 的 relation 的 rewrite rule，结论是 `l R r`）。后一种照 simplifier 自己的读法（`Cong_Entailment.read_statement`）读出左边 `l`。
    `Simplifier.mksimps` 只交回等式，所以读的是 `Raw_Simplifier.mksimps_context`（extended cong 2026-12-11 告知；它原先给的 `lhs_of_rrule` 不用，那会丢掉右边，而下面"不声明的副本"那道检查要右边）。
    那道检查里"匹配绑定的变量"对关系的陈述还包括关系那一项里的变量（`R` 自己带的参数在匹配位置的关系时绑定）。
  - `[concept_intro]`：结论。前提由 `concept_fact` 的搜索自己化简。
  - `intro`、`elim`、`dest`、`iff`：只看匹配位置【已定，作者 2026-12-02「只看其特征部分」；匹配位置是他 2026-11-09 给的定义】：结论；结论是一个裸的 schematic 变量时，看被消耗的前提（`consumes n` 的前 n 条，没有标时第一条）。
    所以 `intro` 看结论，`elim` 看主前提。`dest` 规则被 classical reasoner 当作 elim 用、按前提匹配，`iff` 两个方向都按左边匹配：`dest` 看第一条前提、`iff` 看左边，是 concept E 照"工具拿哪一部分去匹配"读的，作者 2026-12-02 同意。
    数前提时 concept 前提不占位置：这里说的"前 n 条""第一条"数的是规则自己的前提，行与副本都这样数，照 B 区文件 7.2"存在规则上的 `consumes` 怎样数"的约定
    （现有的实现在 light_locale 的私有树里，`Rule_Cases.concept_get` 与 `Concept.major_prem_position`，还没有搬进 concept 的树）。
    代价：只有其余前提被改写的规则不做副本；`blast`、`fast` 不化简，用原规则时得到的子目标是没改写的形式（如 `x ∈ carrier int.group`），`auto`、`simp` 不受影响。
    这条代价已签（补全方案 2.1 第 71 项、第 6 节第 13 项），补救是 `use_concept`。
- 通过，指副本的那一部分不是另一边那一部分的实例（单向匹配，连类型）。
  不用"不相等"来判：只代入了导入处结构项的左边（下面例子里的 `Units int.group`）与一般形式不相等，却仍是它的实例，不该导入。
- 对上了还要看对到的是不是这一处的结构【已定，作者 2026-12-10 09:29:34 UTC「按你建议的」；下面"在哪里问""不重判""另一个结构也满足时"三条是作者同时交 concept E 自决的（「交给你自决了」）】：
  - 一般形式第一条 concept 前提 `C ?S` 里的结构项是变量 `?S` 时，副本的那一部分对上一般形式的那一部分，要再看匹配给 `?S` 的是什么：
    是这一处填进去的那个 fact 的结构项，或那一部分不提 `?S`，就算对上；是别的项 `w`，原规则在这里要的是 `C w`，在这一处证得出（不留条件）才算对上。
    副本的每一部分都要有一个算对上的一般形式的部分，否则需要副本。只是实例、对到的是别的结构而那个结构在这里不是 `C` 时，原规则对得上却用不了。
  - 例：`concept 'a cl = "'a monoid" + assumes …`（refinement，与 monoid 共用类型），`concept 'a rl = "'a monoid" + v: "'a cl" where carrier = carrier`，cl 的块里 `cs [simp]: "fz carrier = one"`。
    视图 `rl.v` 上的副本是 `rl ?S ⟹ fz (carrier (rl.monoid ?S)) = one (rl.v ?S)`；左边对上原规则的左边 `fz (carrier ?L)` 时 `?L` 是 `rl.monoid ?S`，要的 `cl (rl.monoid ?S)` 证不出，所以声明副本。
    不声明的话，`rl R` 之下 simp 化不动 `fz (carrier (rl.monoid R))`，写成 `fz (carrier (rl.v R))` 也化不动；`[concept_intro]` 规则同样。
  - 相近而照旧不声明的：体内实例沿用宿主的运算（`monoid.sub ?S ?H`，只有 carrier 换成 `?H`），规则被匹配的部分只提这些运算时对到的是宿主 `?S`，`monoid ?S` 证得出，原规则用得上
    （"导入带来什么"里已定不要的那种带 `concept (…)` 前提的重复规则）。ring 上只提 carrier 的 monoid 规则对到乘法 monoid，同理。
  - 不用的另一种做法：拿"结构变量代成这一处的结构项、不改写的那一条"去对副本（纯语法）。它也补上了上面的例子，但把体内实例那种重复规则做了出来
    （对照实验 `concept_E_import/head_4286013_exp/`：`Concept_Import_Test` 存着的副本 254 条变成 266 条，多的 12 条都是 `monoid.l_three` 的 `[intro]` 在 `monoid.sub` 及其各实例上的副本），
    原规则落在另一个结构上也用得上时还会给同一个左边多一条 simp 规则。
  - 在哪里问【concept E 定】：导入处在做副本的那个上下文里问（theory，加这一处的前提；体内实例再加 concept 的前提）；证明里的调用（`use_concept`）在证明的上下文里问，看得到证明里的事实。
    证明里问之前，fact 与它的前提在证明的上下文里一次拆开，照证明里内部调用的场合（`Internal_Call`：上限是 `concept_extraction_limit_in_nested`，不接着做证明里早先被上限拦下的工作）；
    导入处体内实例那条 concept 前提照判断宿主前提的场合拆（那里的上下文本来就是从 theory 做的）【concept E 定，2026-12-10 代码评审之后；作者 09:29:34 UTC 把"在哪里问"交它自决】。
    `concept_extraction_limit_in_nested` 的说明随之多写这一处：`…, on the premises of the goal of concept_fact, and on a fact that use_concept proves, with its premises, when it decides which rules of the concept need a copy there.`【作者 2026-12-10 逐字批】。
    体内实例那条 concept 前提在搜索的上下文里，眼下没有测试能钉住：实例自己的 fact 就给得出那条前提（探针：`gc (gr2.gk S)` 推得出 `gr2 S`），去掉它测试照样通过。
    证明里 fact 的前提"作为前提生效"那一半也没有钉住（测试里那条前提经拆开起作用，只去掉"生效"测试照样通过）；拆开那一半有测试。
  - 不重判【concept E 定】：theory 层的判断在声明那一刻做，以后不重做（同"保持最新"里已判过的不重判）。
    当时证不出、后来证得出了，多留一条重复的副本，无害；当时证得出、后来依据被删（`[concept_intro del]` 之类），那一处的规则回到对得上却用不了。
  - 另一个结构也满足时【concept E 定】：那个结构恰好也是 `C` 时，原规则落在它上面用得上，这一处自己那一条不声明（与改之前相同）。
  - 开销怎样压低【concept E 定】：这一处的前提，与它们和这一处的 fact 沿 lookup chain 给出的 concept fact，直接算证得出，不搜；一处之内同一个目标只搜一次；
    搜的时候用做副本时已经拆好的上下文；处理函数自己那几种"即使通过也不挂"的检查照旧在判据之后做（原型放在搜之前，压力例子里没有一次因此少搜）。
    结构变量换成记号的那一份一般形式只在现有的比较对上了时才做：每次判断都做、两次比较共用，量过更慢（测试集 325 次判断，只在对上时做 5.4–5.9 ms，每次都做 6.2–6.5 ms），不用。
    处理函数取"被匹配的部分"时可能给变量改名（`mksimps`），所以取的是导出之前的副本（这一处的变量还固定着），一般形式的结构变量先换成一个认得出的记号再取。
  - 原型量到的【2026-12-10，cslh19，`contrib/concept` `4286013` 上的原型 `concept_E_import/head_4286013_fast/`、`head_4286013_fastn/`；基准是现行代码】：
    处理函数判断的全部用时，测试集 305 次判断现行代码 4.0–4.2 ms、原型约 4.4 ms（约 1.07 倍）；`Concept_Instance_Test` 513 次 8.0 对 8.5 ms；
    专门让 600 次判断走到这一步的压力例子（`concept_E_import/probe_ask/Ask_Stress.thy`，2207 次判断）36.7 对 55.6 ms（1.5 倍），它的 400 条 lemma 的总时间 1897 对 1907 ms，分辨不出（同一版各次之间最多差 290 ms）。
    第一版原型（每次从头准备、从头搜）在测试集上 1.5 倍、压力例子上 3.7 倍，作者 2026-12-10 08:50:00 UTC「不是很能接受」，优化之后 09:29:34 UTC「现在的效果我能接受了」。
  - 正式实现量到的【2026-12-10，cslh19，`contrib/concept` `680645b` 加上这次的改动，`concept_E_import/head_680645b_gap/`；基准是 `680645b` 的现行代码；各三次】：
    原来的测试集 305 次判断 4.0–4.2 对 4.5–5.0 ms（约 1.13 倍）；加了新测试之后 325 次 4.2–4.6 对 5.4 ms（新测试里有真要搜的缺口例子，现行代码在那里不搜、测试不过）；
    `Concept_Instance_Test` 513 次 7.8–8.2 对 8.0–9.0 ms；压力例子 36.0–39.1 对 54.0–60.0 ms（约 1.5 倍）；它的 400 条 lemma 的总时间两边各六次，分辨不出。
- 下面几种副本即使通过也不挂这种声明：
  - 会把目标原样交还的：rewrite rule 两边相同（如改写成了 `() = ()`）；`intro`、`dest` 规则有一条前提与结论相同。
  - 改写后成了平凡命题的（结论成了 `True`，如 carrier 是 `UNIV` 时的闭包规则）：simp 不靠它也证得出（"做副本时多用的化简规则"一段）。
  - `elim`、`dest` 的副本没有前提：classical reasoner 会报错，中止用户正在执行的命令（`concept`、`concept_instance` 或 `import_concept`）。
  - `simp`、`iff` 的副本带着前提，而前提里有左边没有的 schematic 变量（项的或类型的）【concept E 定，2026-12-03；对所有行】：
    simplifier 对上左边之后，前提里的这些变量只能靠 solver 从手头的假设里碰（目标的前提里正好有 `tu G` 时碰得上），`concept_fact` 定不出是哪个结构项；
    而它的左边对得上与这个结构项不相干的目标，每对上一次白搜一次，在每个 import 它的 theory 里。要这条规则时写 `r[of_concept "P"]`。
    例：视图把字段给成具体的项（`where carrier = "UNIV"`）时，`finite (carrier ?S)` 的副本是 `tu ?S ⟹ finite (UNIV :: ?'a set)`，左边里没有 `?S`。
  - header 行（包替 header 假设加的 simp 规则）的副本带着前提、而左边已经看不出是哪个实例：不挂 simp；不带前提的副本照常【已定，作者 2026-12-03 在 concept B2 的会话里：06:15:53 UTC「是不一样对待的啊」；
    对"左边看不出是哪个实例的就不让它成为 simp 规则"，06:18:04 UTC「我觉得禁止也是可以的啊」；06:19:47 UTC，对"就定'禁止'吗"：「这不是最早是 concept A 提出的吗？我不是早就允许了吗？？你怎么又提出来？？？」】。
    例：`concept (mn ?n) ⟹ P {0..?n} ≡ True` 不挂；`P {0..5} ≡ True` 挂。作者自己写了 `[simp]` 的行不受这一条影响。
    "看不出是哪个实例"的精确写法是 concept B2 照它的设计小组的形式定的，不是作者的原话：前提里的每个 schematic 变量（项的与类型的）都出现在左边一个类型属于某个 concept 的子项里，才算看得出。
    这个判断由包给（concept A1 写在包里判 header 假设的那一处旁边），判据对带标记的行的副本调它。
- 例（`int.group`，`carrier = UNIV`、`mult = (+)`、`one = 0`、`inv = uminus`）：
  - `inv_inv [simp]`：左边 `inv int.group (inv int.group ?x)` 变成 `- (- ?x)`，导入。
  - `Units_carrier [simp]: Units ?G = carrier ?G`，实例没有关于 `Units` 的 `rewrites` 等式：左边 `Units int.group` 没变，不导入；通用的那条在用户写的 `Units int.group` 上照常触发。
  - `unitsI [intro]: x ∈ carrier ?G ⟹ x ∈ Units ?G`（设它是 group 的规则，concept 前提 `group int.group` 由实例自己的规则消掉）：结论没变，只有前提变成 `x ∈ UNIV`，不导入。`blast` 用原规则时卡在 `a ∈ carrier int.group`，`auto` 不受影响（上面说的代价）。
- 判据读做完的副本，不另外维护"哪些字段、常量会被改写"的清单。
- 实测（concept E 2026-11-22 在 stock Isabelle2026 的 HOL 会话上测的，探针 `ai-artifacts/concept_E_probes/Criterion_Probe.thy`，不提交）：
  - 两边相同的 rewrite rule（`c = c`、`() = ()`）加进 simpset 后，`simp` 在含该项的目标上 3 秒超时；不加时立刻返回。
  - `x ∈ A ⟹ x ∈ A` 作 `intro!`、`Q x ⟹ Q x` 作 `dest!` 后，`safe` 3 秒超时；不加时 `safe` 立刻失败返回。
  - intro 规则 `x ∈ cI ⟹ R x`（`cI = UNIV` 是 simp 规则）：`blast` 证不出 `R y`，`auto` 证得出；前提写成 `x ∈ UNIV` 时 `blast` 证得出。
- 替身上的量（Padic_Field 连同祖先，170 个 concept 声明时）：`intro`、`elim`、`dest`、`iff` 只看匹配位置时新做 1,542 条副本，比整条规则时 1,768 条（`Frac` 的字段值取得到时 2,467 对 2,886）。替身里 `iff` 比的是整个结论，所以 1,542 是上界。
- **判之前不做不改写的预检**【作者 2026-12-02 同意过 concept E 提的预检，concept E 同日依 concept 真代码上的测量把它降为候选；补全方案 2.1 第 70 项接受去掉它】。
  理由（11.5"要做的测量"）：真代码上现有的问法 `Concept_Type.may_rewrite` 在 306 对里 304 对说会变，没有用；逐个 selector 子项问一次的问法与把规则直接改写一遍差不多贵。
  替身上的数（stock locale 的 net 里放的是一条条具体的等式，所以替身的预检挑得出行）在 `concept_E_probes/pretest_team_2026-12-02/` 与 `exact_import_counts_2026-12-02/`。
- **同一个 concept 在同一个结构项上的行不重复做**【已定，作者 2026-12-02；concept E 的提议】：一组行经几条路径到达同一处时（出自同一个 concept、落在同一个结构项上），已经在表里或这次导入里处理过的跳过。
  "是不是同一组"用的是 stock 的 `Locale.roundup` 的那种比较；拿来比的范围比 stock 窄：只比这次导入里处理过的、副本要进的那张表（宿主自己的表）里已有的、与查找链各表里已有的，不比 theory 里别的导入处
  （stock 比整个 theory 里登记过的；这里有意不比，因为后声明的成员要照自己的 `rewrites` 等式重做祖先的行，见"用哪些 `rewrites` 等式"）。
  替身上：各 concept 声明时读到 14,632 行，跳过 9,104 行，处理 5,528 行。
  宿主自己的表也要比，是因为同一组可以先随视图的行到、后又被块里的路径导入点到：group 的块里写过 `import_concept sub`，ring 的视图 `add` 就把这些行带到 `group.sub (ring.add ?S) ?H` 上、记成 ring 的行；
  ring 的块里再写 `import_concept add.sub`，要取的正是这一组，跳过，这条命令什么都不做。先后反过来时（先写 `import_concept add.sub`，group 的块里后来才写 `import_concept sub`），补到视图处的那些行所在的组已经取过，同样跳过。
  做法是这几处共用一张记录（"保持最新"里"记什么"）。
  被跳过的那条路径不给 `[concept_export]` 的副本起它自己的名字：有名字的副本的名字带着路径，所以只有先到的那条路径的名字存在【concept E 定，作者 2026-12-02 交它自决】。
  先后：查找链上各 concept 的表里已有的组排在这次新走的视图路径之前，所以哪条路径先到不随写法的顺序变。
  两条路径写法不同而结构项相同时也要认得出：比较之前把结构项用 selector Simpset 改写一次；这只用来判断跳不跳，登记表的键不变【concept E 定，优化小组的修正；与 concept A1 一起做】。
- 已知不导入的两种：
  - 左边不含结构变量的 simp 规则（体内 lemma `x ∈ carrier \<S> ⟹ f x = g x`，`f`、`g` 与结构项无关）。通用的那条在实例上不触发，副本会触发；极少见，不为它另设规则【concept E 定，作者 2026-12-02 交它自决】。
  - 结论没有变的 `[concept_intro]` 规则不产生副本，这个导入处也就不为它做激活（下面"副本的登记"）。

**selector Simpset**【已定，作者 2026-11-12；内容与实现 2026-11-14 定；名字作者 2026-11-17「我建议修正一下术语，命名为 selector Simpset」】：**由类型那一层维护**（2026-11-16 起与 concept 命令同归本会话，第 9 节），装 **selector simproc**（5.2；2026-11-17 起，实例的 selector 等式（λ 右边的给分解形式）、视图的映射等式、"截断后字段等于原字段"的等式都由它现场合成，不再作为定理预存在这里；5.4 的恒等等式也归它，作者 2026-11-17 定，见 5.4）、3.5 的 truncate 等式，以及 **truncate 的复合等式** `P.truncate (Q.truncate S) = P.truncate S`（每对上下层一条；没有它，`int.group` 建在已有 `int.semigroup` 上时 `semigroup (semigroup.truncate (monoid.truncate int.group))` 落不到 `int.semigroup`）。
- **原则：selector Simpset 里所有规则的条件都只能是 `concept _`**【已定，作者 2026-11-17「2. 好」，在 B 区会话里批准并令转给本会话改】，存着的与 selector simproc 合成的都一样。
  - 理由：这些等式说的都是"两个值的某些字段相同"或"读某个字段得到什么"，除隐藏字段以外的字段都按定义逐个相等，能不一样的只有隐藏字段，而读它的正是 `concept`；所以一条 selector 等式要带条件，条件只可能是 `concept _`。
  - 5.4 的整体等式（`concept K ⟹ group_hom.G (id_hom K) = K`）与 5.6 的 truncate 等式的两个条件都是这种。这一点由结构保证，不靠人记住。
  - 这些条件在 selector Simpset 里由 solver `concept_condition` 证掉，在用户的 `simp` 里由 solver `concept_fact` 证掉（`concept_fact.ML`）。
- 【2026-11-18：本段有四处随 3.5 开头改了。(1) 段首说 selector Simpset 装"3.5 的 truncate 等式"和"truncate 的复合等式（每对上下层一条）"：这些等式不再存，都由每个 `P.truncate` 的 simproc 现场合成（预存是平方量级）。(2) 下面这条"不装任何谓词级的东西"现在有两个例外，第二个是统一规则 `C (P.truncate t) ⟷ C t`，作者定它进 selector Simpset 与系统的 simpset；后文"除那个 simproc 外，simpset 里没有任何谓词级的规则"同样要加上它。(3) "它终止"那一条的论证只说了 LHS 的头是 selector 或 truncate 作用在实例、视图常量上的等式，没有覆盖三样新东西：两层截断合并（项变小）、more 槽已为空时的恒等（项变小）、统一规则（头是谓词 `C`，右边少一个 `truncate`，项变小）；三样都使项变小，终止的结论不变。(4) 凡是走 simproc 的等式都必须有对应的 fact trigger（作者，3.5 开头）。】
- **不装**任何谓词级的东西（`monoid int.monoid = True`、`monoid int.group ⟷ monoid int.monoid` 都被作者否决：破坏 simpset 的干净语义；`concept t` 的等式同样不装，4.1，作者 2026-11-17）；`concept _` 的条件由一个 solver 证掉，它不改写任何项（下面"`concept _` 的条件"一条）。
- **generic mksimps 的 handler 要在这里生效**：带条件等式的 `concept _` 条件要能从 simp 的本地假设推出（5.6）。
  - **concept 的处理器由 `Concept_Package` 手动加进来**【2026-11-18 改，B 区评审 `wf_181fe924-a43` 的 B3：作者「B3 建议把 concept 的处理器设置为 kept_by_clear_simpset = false，然后 selector Simpset 这里手动添加，你觉得如何？」，concept B 赞同，作者随后「B3 赞同一个分派用的处理器」；concept B 转来，我在它的会话记录里核对过这两句原话】：concept 只登记一个处理器（pattern `Trueprop ?P`，优先级取负数，`kept_by_clear_simpset = false`），`Concept_Package` 加载时一步同时加进 theory 的 simpset 与 selector Simpset 所在的 `Generic_Data`，之后声明 concept 时不用再加（细节见 7.1）。
    - 不能靠 `clear_simpset` 留下它（concept B 的说明）：selector Simpset 的初值在类型那一层加载时就算好（`Generic_Data` 的 `empty` 是一个值），那时还没有 concept 的处理器；下面的入口函数用 `put_simpset` 换上 selector Simpset 时，处理器表随之整个换掉。
  - 配置项本身照旧：作者 2026-11-17 提议每个 handler 带一个配置项，决定它会不会被 `clear_simpset` 清掉（「建议允许每个 handler 多一个 config 来决定它们自己是否会被 clear_simpset 清除」），会话 `generic mksimps` 已采纳（它的计划 `contrib/generic_mksimps/ai-artifacts/GENERIC_MKSIMPS_PLAN.md` 的 4.1、4.6），是必填字段 `kept_by_clear_simpset`，`clear_simpset` 只留填 `true` 的处理器。
  - HOL 拆 `∧`、`∀`、`⟶`、`If` 的四个处理器填 `true`，类型那一层加载时它们已经在，所以这里同样看得到这些连接词里面的 `C t`。
- **selector Simpset 一律经一个入口函数使用，入口带上调用处 simp 的本地假设**【已定，作者 2026-11-17；做法与说明见 7.1"嵌套化简带上外层的前提"】。
  - 入口分三步：先读调用处的 `Simplifier.prems_of`（`put_simpset` 连前提表一起换掉，所以必须先读），再换上 selector Simpset，再用 `Simplifier.add_prems` 把读出的前提加回去。
  - 起因是嵌套：selector Simpset 被用在用户的 `simp` 里时（7.1 的化简），换上的 simpset 有自己的前提表，通常为空，外层 simp 的本地假设会被 generic mksimps 的 mask 判为不能用（那份计划 4.4、4.6 陷阱第 9 条）。
  - 不在 simp 里时读出的是空表，加回去什么都不变，所以本节的导入改写、5.1 阶段一、assumption destruction 与 xOF 之后的改写也一律走这个入口，不区分是否嵌套。
  - 入口函数放在类型那一层；名字是实现细节，concept B 在作者面前说过由它定。
  - 这个入口带步数上限（B 区文件 7.1"selector Simpset 的一次调用有步数上限"，以那里为准）：一次调用至多走 N 步，N 是类型层的常数；到达上限时这次调用交回它的输入，不出 warning。上面的三步是它里面的步骤，不变。
- **`concept _` 的条件由 solver `concept_condition` 证掉；通用的 `concept_fact` 不装**【不装通用的：作者 2026-11-17；`concept_condition` 是 solver，已实现，`concept_fact.ML`】。
  - 它只证 selector Simpset 里规则的条件：条件是 base 的谓词 `concept t`、不带 schematic 变量时，用不带条件的搜索证它，那次搜索自己的条件由 simplifier 在步数上限内关。
    它不改写任何项，所以要改写的命题里本来就有的 concept fact 原样留着（用户写进体内 lemma 的 `concept \<S>` 也一样）。
  - 带条件的 selector 等式在这里消条件靠它；它查 intro table，所以这里的改写会用到上下文里的 concept fact。（selector simproc 自己不先查一次：B 区文件 11.2 的 B19，concept B 定。）
  - 不装通用的那一个的原因：selector Simpset 主要用来改写定理（导入的副本、拆出来的 fact、xOF 的结果），装了把证得出的 `C t` 改写成 `True` 的东西，定理里本身就是 concept fact 的部分都会被改成 `True`，
    例如 `ordered_group.group[xOF int.ordered_group]` 本该得到 `group int.ordered_group`，会变成 `True`。
  - 定义实例时最底下的 `concept (P.truncate X)`、`concept (C.q X)` 与视图的 `concept (C.q c)` 怎样消，以 A 区与 B 区的文件为准。
- 实现【作者 2026-11-14】：不暴露给用户、不起用户可见的名字；仿 phi-system `Phi_Logic_Programming_Reasoner/library/tools/simpset.ML` 的 `Simpset` functor **自己 ad-hoc 实现**（不复用那份代码，依赖问题），`Generic_Data` 装一张 simpset、merge 用 `Raw_Simplifier.merge_ss`，初始取 `Minimal_SS`——当前上下文的 simpset 经 `clear_simpset` 去掉全部 rewrite rule、simproc 与 looper、保留 solver、subgoaler 与 `mksimps`（`raw_simplifier.ML:408-410` 的 `clear_simpset` 只留 depth、`mk_rews`、term order、subgoaler、solver），再装回系统 simpset 的 congruence rule；`binding = NONE`，无 attribute、无 named theorems；ML 结构名归 concept record 的计划。
  - 初值的 solver【注】：类型层不带 record extension 的那一版起（`contrib/concept` 的 `c4596d2`），换成 `HOL_basic_ss` 的那两个，不是加载这个文件的 theory 的
    （后者里有线性算术，会把条件与事实顺手证掉；`CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md` 讲 selector Simpset 的 solver 的一条）。上一条说的"保留 solver"照此读。
  - **只装回让每个参数都能被改写的 congruence rule**【已定，作者 2026-11-18「赞同你的建议」；上一条"装回系统 simpset 的 congruence rule"按此收窄】。
    - 判据：规则的结论 `f xs ≡ f ys` 里，没有哪个参数位置两边是同一个项。
    - Main 里留下 8 条：`⟶`、`=simp=>`、`Ball`、`Bex`、image、`sum`、`prod`、`successively`。它们在改写右边时把左边当作已知；带条件的 selector 等式从 `P ⟶ …` 的 `P` 里拿到条件，靠的是这一类。
    - 去掉的是让某个参数原样不动的：`if` 的那条只改写条件，每个 datatype 的 `case` 的那条只改写被分析的项，以及 `NO_MATCH`、`ASSUMPTION` 两个 simplifier 自用的标记。
    - 起因（实现时实测）：全部装回时 `if monoid.one int.group = x then monoid.mult int.group else f` 只被改写成 `if 0 = x then monoid.mult int.group else f`，分支里的字段不动，`case` 的分支同样。selector Simpset 主要用来改写定理（导入的副本、xOF 的结果），写在 `if`、`case` 分支里的字段因此换不成用户写的形式。
    - 另一个理由：初值在加载时就算好，之后才声明的 datatype 的 `case` 规则不在里面，全部装回会让新旧 datatype 的 `case` 分支表现不一致。
    - 不能用 simplifier 自己的 weak 标记来筛（`dest_ss` 的 `weak_congs`）：`sum`、`prod` 的规则也在那张表里。
    - 留下这 8 条的一个后果（作者知道，不改设计）：被当作已知的那一边会变成临时的改写规则去改写另一边，和 `simp` 一样。实测 `x = monoid.one int.group ⟶ monoid.mult int.group x y = y` 被改写成 `x = 0 ⟶ 0 + y = y`，结论里的 `x` 被换成了 `0`，两个命题等价。按评审读的源码（`raw_simplifier.ML:1320-1325`），含 schematic 变量的前件不产生这种规则，所以导入的副本多数不受影响。"selector Simpset 不含用户的规则"因此要理解成不含 theory 的 simpset 里的规则。
      【做副本的函数里规则的变量是固定的，但 `mksimps` 换掉了，前提与前件都不变成改写规则，这个现象在副本里没有（"副本怎样做"）；"含 schematic 变量的前件不产生这种规则"只对别处的用法成立。另：selector Simpset 里还有用户写的 `rewrites` 等式（本段最后一条）。】
  - 代码（`concept_type.ML` 的"the selector Simpset"一节）：入口函数叫 `put_selector_simpset`，改 selector Simpset 的函数叫 `map_selector_simpset`（`Concept_Package` 用它加 concept 的处理器，B3），存 simpset 的结构不对外。selector simproc 同时装进 theory 的 simpset 与 selector Simpset。
    `put_selector_simpset` 是类型层私有的，对外的是带步数上限的那个入口（上面入口函数那一条的末条）。
  - B3 已在私有树里用替身处理器测通（测试 session `Concept_A_Test`，`ai-artifacts/concept_A_prototype/Selector_Handler_Test.thy`，不提交）：处理器只加进 theory 的 simpset 时 selector Simpset 里没有它；经 `map_selector_simpset` 加进去后，selector Simpset 改写 `A ⟶ …` 时它收到 `A`；改写 `A ∧ B ⟶ …` 时 HOL 的处理器先拆，它分别收到 `A`、`B`。
- 它终止：每条等式（存着的和 simproc 合成的）LHS 的头是 selector 或 truncate 作用在某个 `concept_instance` 命令定义出的常量或视图的常量上，RHS 只提更早定义的东西，或宿主上的同一个 selector（继承宿主 more 的情形，结构项变小），无环。
  【本条的论证只管存着的与 simproc 合成的 selector 等式。不论装了什么等式，一次调用至多走 N 步就结束，到达上限时交回输入（B 区文件 7.1"selector Simpset 的一次调用有步数上限"）。】
- 导入时的 E 改写、`if` 子句展开（`CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 2 节）都只用它，不碰上下文的 simpset（memory：写 Isabelle/ML 库不直接用系统 simplifier）。
- 导入的判据读做完的副本（上面"判据"）。
- **关于 `more` 的注**：体内实例不默认继承宿主的 `more`，要继承就在 `where` 里手写 `more = \<S>.more`，不写时取 `unit`【已定，作者 2026-11-21；A 区文件 3.7 开头第 4 条】。上面"它终止"一条是按旧规矩写的原句，照下面读：
  - "它终止"一条里的"继承宿主 more 的情形"：现在只在 `where` 里写了 `more = …` 时才有；`more = …` 的右边不限于 `\<S>.more`，可以是任何类型对得上的项（A 区文件 11.2 开头那一条的第 0 项）。
    终止的论证仍然成立【concept A1 的推理，没有试过；A 区文件 3.7 开头第 4 条下面】：
    实例的 more 给成 `D.more h` 时，存在 more 里的叶子的等式是 `sel (inst args) = sel h`，原句的"宿主上的同一个 selector"是 `h` 就是宿主的情形；more 是别的项（如 `for` 的参数 `m`）时这类叶子不给等式。
    每条等式的右边由左边实例的参数的子项和声明得比这个实例早的常量搭成，至多外面套着同一个 selector，按"声明得晚的头更大"比，右边比左边小。
- **各实例的 `rewrites` 等式也放进 selector Simpset**【已定，作者 2026-11-22】。
  - 理由：`rewrites` 等式都是 theory 的 simp 规则，用户的目标被它们全部化简过；副本的左边必须是同样化简过的形式才会触发。导入、`of_concept` 与别处用 selector Simpset 的地方由此得到同一个形式。
  - 一条等式在声明它的实例证明结束、存下的那一刻加进去。
  - 上面"导入时的 E 改写…都只用它"因此字面成立：导入改写用的就是 selector Simpset，不另外挑等式。
  - 本段有两处要随它改，归类型层（concept A1），还没有改：
    - 原则"所有规则的条件都只能是 `concept _`"：`rewrites` 等式可以带用户写的前提，这条原则只对 selector 等式成立。
    - "它终止"的论证：用户写的等式可以循环。它们在用户自己的 simp 里同样循环，不为此加检查。
  - 它对 intro table 的影响：intro table 的条目与搜索的目标都按 selector-normalized form 存、按它比（`CONCEPT_PLAN_INDEX.md` 第 0 节的术语表：selector Simpset 化简之后的命题），
    条目的 form 在登记时算一次就存下，所以后加的等式会让早先存下的条目对不上。
    例：不定义常量的 family 成员带一条左边是 `Units int.monoid` 的等式；在它之前登记的条目，存下的 form 里这条等式没有用上，之后的目标的 form 用上了它，查表落空。
    - 处理【已定，作者 2026-12-01 对 concept B2】：等式存下时、theory 层登记规则时、theory 开头，由 package 给 intro table 补存改写后的条目；证明里临时假设的规则不补。
      设计在 `CONCEPT_FACT_ENTRY_PLAN.md` 2.5，代码归 B 区。
    - 导入的副本不变。等式出现之前已做的其余种类的副本（simp、intro 等）不重做，这是留下的损失（"保持最新"里"每行在每个导入处只判一次"）。
    - 带用户前提的等式：theory 里登记规则时前提证不出、等式不触发，证明里前提在手、目标被改写，两边的 form 不同。
      用户的 `simp` 本来就先用这些等式改写目标再调 `concept_fact` 的 simproc，所以这个落差在 `by simp` 里原来就有；放进去之后 `by concept_fact` 与 `by simp` 一致。
    - 用户的等式循环时，selector Simpset 的一次调用走满步数上限后交回输入，不报错（B 区定的）。几个实例的等式合起来循环同样不检查；代价是每次碰到那个项都走满一遍上限【concept E 定，作者 2026-12-02 交它自决】。

**副本怎样做**：把规则以导入处的结构项实例化，把它的 concept 前提换成导入处的前提 `q`（下面的表），用 selector Simpset 加上 `concept_import_simp` 的规则改写（各实例的 `rewrites` 等式也在 selector Simpset 里面）（selector Simpset 一段在上面，`concept_import_simp` 一段在下面；不做 case 分解，"改写里的 case 分解：不做"）。
- 导入看的是表里的行：目标 concept 及其查找链上各 concept 的表（"导入带来什么"）。
  视图处做出的行带着宿主的 concept 前提（如 `ring ?S ⟹ …`），与 concept 自己的规则同样处理，没有另外的规矩。
  块里的 `import_concept` 做出的行同样以宿主的 concept 前提开头（"导入带来什么"）。所以表里每一行的第一条 concept 前提都是这张表的 concept 的谓词。
  视图由已有实例填时（`where add = int_add.group`）不需要另设规则：那个实例的 `rewrites` 等式已在 selector Simpset 里。
- `where P = t`（`P` 是新实例 major 链上一个 concept 的名字，如 `monoid = int_mult.monoid`；2026-12-09 之前写 `super = t`，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 3 节）的 `t` 是已有的 `P` 实例时，`P` 及其祖先的声明不导入；与 `P` 类型相同的 refinement concept（如 comm_monoid 对 monoid）照导入。
  只在 `t`（化去 major parent 视图之后）是不带参数、隐藏字段是字面 `True` 的全局实例时这样；别的 `t` 照常导入，`t` 那一处也不因此被打开【concept E 定：作者 2026-12-07 03:02:40 UTC「按你建议来」，听过细讲之后 03:05:15 UTC「好的，这个问题交给你自决」；理由与判法在下面"这两处排除怎样判"】。
  这说的是命令留下来的那条 `P = t`。`t` 就是这个节点自己的 family 常量、作用在这个成员自己的参数上时，命令把这条子句丢掉，等于没写（C 区文件 5.6；A 区文件 3.5 第 2 条的注）：
  这时它是 family 的一个成员，照"导入带来什么"导入整条查找链。
  例：`int.ring` 写了 `monoid = int_mult.monoid`，不导入 monoid 及其祖先的声明；它们的表里视图处做出的行也一并不导入。
  依据是 A 区文件 3.5"`where` 里这些段的两种用法"第 2 条（2026-12-09 之前题为"`where` 里的 `super` 两种用法"）："祖先 fact 经它得到，这些节点的声明不再导入"；它按节点说，这里按 concept 说，是同一件事。`t` 是任意结构项时哪些声明算"经它得到"，A 区没有写。
  相反的做法（那几层也照常导入）不采用【concept E 定，作者 2026-12-07 03:05:15 UTC 交它自决（上面"只在 `t` …"一条）】：做出来的多是与 `t` 处相同的副本；它多给的只是新实例自己的 `rewrites` 等式用在那几层规则上的形式，和带新实例名字的有名字的副本。
- **每个 concept 有自己的类型之后**（取消 record extension 的设计，`CONCEPT_NO_EXTENSION_PLAN.md`，2026-12-02 由方案评审接受；以它的 2.3、2.8、2.12 为准）：
  - major parent 是一个视图常量（`group.monoid`），但不是导入处（"导入处与触发"）。祖先的行取在 major parent 的视图项上：导入 `D` 于结构项 `t` 时，查找链上 concept `A` 的行取在 `V t` 上，
    `V` 是从 `D` 到 `A` 的那一串 major parent 视图。例：group 的实例 `int.group` 上，monoid 的行取在 `group.monoid int.group` 上；selector Simpset 把它化成来源 `int.monoid` 或各字段的值。
  - 登记表与 `of_concept` 查的结构项随之是视图项 `V t`（"`of_concept` 的细节"）。
  - 填规则的 `concept (...)` 前提时用类型层的定理 `concept (V t) == concept t`；填祖先的 concept 前提时经 major parent 视图的规则（`group ?S ⟹ monoid (group.monoid ?S)`），不再只靠同一个结构项上的 `concept_entailment`（"每条规则"第 1 步）。
  - header 的 `where` 整个给出一个节点、系统因此给出节点等式的视图处（如 `group_hom.GA`，等式 `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`）：
    只在那个节点及其以下各层上（连同这些层经视图得到的行）不导入，右边那个视图处的副本已管得到；视图自己的 concept、它与节点之间的各层、它在节点上的 refinement、节点之外的各处照旧导入；没有节点等式的子句照旧全导入。
    与上面 `where P = t` 那一条同理。用户看得到的：节点那一段上 `[concept_export]` 的有名字的副本没有了，用右边那个视图处的。
  - 这两处排除怎样判【concept E 定，2026-12-06；`P = t` 的条件 2026-12-07 作者交 concept E 自决（上面 `where P = t` 那一条）】：
    数据是 concept A1 的 `Concept_Type.provided_nodes`（`contrib/concept` `df92fc0`），它对一个导入处列出取自已有项的各个节点，每个带路径与节点的 concept `Q`；
    实例处的路径照子句写的，视图处的路径是 selector Simpset 给这个节点的名字（如 `[pl.ord]`）。节点的项 `n` 是这条路径作用在导入处的结构项上。
    不导入的，按这一行从哪张表来判，不看它的项的样子：路径上只有 major parent 视图时，是这一处从 `Q` 在 `n` 上的查找链上的表（`Q` 或它的祖先）读来的行，
    包括这些表从它们自己的视图处与体内实例处得到的行；路径经过带 qualifier 的视图时，是依次在这些视图处做出、最初读自那样一张表的行（按行的身份追）；别的照旧【concept E 定，2026-12-07 代码评审的修正】。
    原先按项判"直接作用在节点的项上的常量是 `Q` 声明的"不对：`Q` 的一个体内实例若只由后代 concept 的块经过节点打开（如 c8 的块写 `import_concept rs2`，`rs2` 是 r8 里的实例），
    它的行进的是后代的表，`t` 那一处读不到，按项判会把它们排除掉，两头都没有。
    例：`cring = "'a ring" + cm: "'a comm_monoid" where monoid = \<S>`，实例 `r: "int cring" where ring = int.ring`：ring 及其祖先的行不导入；cring 自己的行与它的视图 `cm` 上的行照旧导入，`int.ring` 那一处没有它们。
  - `P = t` 那一处只在 `t` 化去 major parent 视图之后是不带参数、隐藏字段是字面 `True` 的全局实例时排除（声明时自动打开一个实例的判断 `automatic` 的前一半；那个判断还收带条件、类型里没有类型变量的实例，这里不收）；别的 `t` 照常导入，不打开 `t` 那一处。
    理由：排除的行要有别处在 `r` 的项上声明着，现在与以后都是。只有这种 `t` 的导入处在 `t` 声明时就打开、此后一直补齐、副本不带前提；节点等式 `V r = t` 在有 `concept r` 的地方就用得上。
    别的 `t` 都会丢规则：`P = foo 3` 时 `foo 3` 上永远不会有导入处，打开了 `foo` 也是在 `foo ?n` 上判的，有几行在一般的项上不声明、在 `foo 3` 上要声明；
    `t` 带条件时 `t` 处的副本带前提 `concept t`，`r` 上把节点改写成 `t` 的等式也带这条前提（`base/concept_type.ML` 的 `at_source_fixed`），`r` 给不出它就用不上。
    照常导入的那些情形多出的只是与 `t` 处相同的副本（与带 `r` 名字的有名字的副本），不丢规则；判断是固定的，所以 `t` 那一处以后才打开也不改变 `r` 处的结果。
    视图处的节点等式不受这一条限制：节点只在右边的隐藏字段是字面的 `True` 时才存（`base/concept_type.ML` 的 `prove_node` 处），等式不带前提。
    证明里的调用（`use_concept`）用同一个判断；`of_concept` 不是导入，不排除。
    【研究：`concept_E_probes/exclusions_2026-12-07/report.md`（一个 Opus agent 读代码得来的；concept E 核过 `automatic` 与 `at_source_fixed`）】
  - 已知的损失：带参数的实例上，副本里带着作用在参数上的视图（如 `group.monoid ?a`）时，参数换成一个有来源的实例之后：`[concept_intro]` 的副本，目标照视图或实例项写、交给 `concept_fact` 时碰得到，写在来源上或已经化简过就碰不到（那份设计 2.11 第 5 项）；
    simp 的副本碰不到，因为 simp 先把目标里的视图化成来源。
  - 本文件里讲 `truncate`、截断等式、truncate congruence rule、"按 record 的层"的文字是 record extension 下的写法，照这份设计读：指冻结主计划的原句各段（selector Simpset 等）。类型层的那几段归 A 区重写。
- concept 前提，看实例项 `t` 的隐藏字段是不是字面的 `True`：是（不带条件的全局实例，带不带参数都一样，如 `int.group`、`int_mod`），由实例自己的 fact 消掉，副本没有这条前提；不是（带条件的全局实例、体内实例），副本的前提是 `concept t`。视图上是宿主的前提 `C ?S`。下面的表逐种列出。
  这与实例上下文假设不假设 `concept t` 是同一个判断【concept C 定，照作者的授权】；判断用类型层的 `concept_holds`，上下文与导入共用一个函数。
  唯一的条件就是字面的 `True` 的实例（`if c: "True"`）算没有条件。
  只有条件、没有参数的全局实例（`concept_instance f: field … if p: "prime (37::nat)"`，C 区文件 11.2 的 C14；没有声明 family，常量就叫 `f`）裸名上绑的是 iff，没有无条件的 fact 可用：它的副本带着前提 `concept f`。它算"不带参数"，声明时自动导入【concept E 定，作者 2026-12-02 交它自决】。
  例外：这种实例的常量是多态的时（类型里有类型变量，如 `concept_instance fin: "'a set monoid" … if f: "finite (UNIV :: 'a set)"`），算带参数，不自动导入，用 `import_concept` 打开
  【concept E 定，2026-12-03；concept C 没有异议，它的"带参数"只看项的参数表，这是加在旁边的一条】。
  理由与带参数的实例相同：它的副本带着前提 `concept (fin :: ?'a set monoid)`，左边在任何类型上都对得上，前提又要回到同一个目标去证。
  判法：隐藏字段不是字面的 `True`（`Concept_Type.concept_holds` 给不出），并且常量的类型里有类型变量。不带条件的多态实例照旧自动导入：它的副本没有前提。
- 带参数的实例的副本改写时等式的条件 `concept t` 消不掉的那个缺口（11.5 末条），由下面那个函数"先假设导入处成立"的一步补上；已实现（`prepare_parts`，11.5"现状"一条），`Import_Test` 的 "monoid.sub: one_in" 测它。
- 做副本时每条规则调一次 selector Simpset（下面"这套做法是一个函数"每条规则第 5 步）。这次调用若到达步数上限，交回的是这条规则原样，不出任何消息；这时副本没有被改写，原规则对得上它，判据不通过。
  （B 区文件 7.1：一次调用到达上限时交回它的输入，从不交回做了一半的结果。）
- `rewrites` 等式的条件由副本自身的前提去消；消不掉就不改写，项保持原样【已定，作者 2026-11-22；"`rewrites` 子句"一段原句里的"消不掉留作前提"由它取代】。
- **这套做法是一个函数**【已定，作者 2026-11-22 整体采纳；材料 `concept_E_probes/design_teams_2026-11-22/Q10_synthesis.md`、`Q10_challenge.md`。
  讲 `of_concept` 与 xOF 交来一条 concept fact 的几处是 concept E 后加的，逐处标着】。
  所有副本都由它做：不起名的副本、`[concept_export]` 的副本、`[concept_intro]` 的副本、`of_concept` 与 xOF 现做的、"保持最新"里处理 note 时做的。
  - 它收三样：表里的一行；导入处；调用开始时的 theory。
    导入处有三项：它的 concept `D`，结构项 `t`（导入处的参数是 schematic 变量），和给出导入处 concept fact 的那条定理。那条定理形如 `[q ⟹] D t`，至多一条前提 `q`，都是已经存着的：

    | 导入处 | 结构项 `t` | 给出 concept fact 的定理 | `q`，也是这一处每条副本的前提 |
    |---|---|---|---|
    | 不带参数、不带 `if` 的全局实例 `int.group` | `int.group` | 它的 fact `group int.group` | 没有 |
    | 带参数、不带 `if` 的全局实例 `int_mod` | `int_mod ?n` | 它的 fact `ring (int_mod ?n)` | 没有 |
    | 只带 `if`、没有参数的全局实例 `f`（`concept_instance f: field … if …`，没有声明 family） | `f` | `f.of_concept : concept f ⟹ field f` | `concept f` |
    | 体内实例 `group.sub` | `group.sub ?G ?H` | `group.sub.of_concept` | `concept (group.sub ?G ?H)` |
    | 不定义常量的成员 `int.comm_monoid` | `int.monoid` | 它的 fact `comm_monoid int.monoid` | 没有 |
    | 同上、所接的成员带条件：`frac.field` | `frac.ring ?D` | 它的 fact | `concept (frac.ring ?D)` |
    | 视图 `ring.add` | `ring.add ?S` | parent 规则 `ring.add : ring ?S ⟹ comm_group (ring.add ?S)` | `ring ?S` |

    导入处只有这几种：`concept_instance` 不能写在实例上下文之内（已定，作者 2026-11-23；C 区文件），所以没有声明在另一个实例里面的实例。
    体内实例那一行里，宿主的位置上不一定是变量：块里写路径 `import_concept y.z` 打开的是 `C.z (C.y ?S …) …`，实例上下文里写 `import_concept` 打开的是 `group.opp (group.sub ?G ?H)`、`group.sub int.group ?H` 这样的项（"导入处与触发"）。
    它们的 `q` 照上面"concept 前提"一条判：是这个结构项的 `concept (…)`。

    `of_concept` 与 xOF 交给这个函数的不是一个登记过的导入处，而是一条 concept fact（`of_concept` 的是证出来的，xOF 的是用户写的）【这一段是 concept E 加的】：
    `D` 与 `t` 从这条 fact 读出，"给出 concept fact 的定理"就是它自己。
    它可以带 hyps（证明里假设出来的结构项），hyps 留在副本上。
    下面步骤里说的"导入处的参数"对它只指它自己的 schematic 变量；调用处已经固定的变量与类型变量不算参数，照原样声明进函数的上下文，最后也不放回 schematic。
    它正是上表某一行第三列的那条定理时（`r[xOF ring.add]`），结构项与那一处的相同，查登记表时查得到那一处存着的副本。
    它可以带几条前提：`of_concept` 证出的 `条件 ⟹ P`（B 区 `prove_proposition`，2026-11-24 起），或用户交给 xOF 的带前提的 fact。
    每次调用第 3 步把这些前提都假设，第 7 步它们依次成为副本开头的前提，与 `q` 一样（照 xOF 的做法推出）。
    【concept E 定，由作者 2026-11-22 定的"`rewrites` 等式的条件由副本自身的前提去消"推出；作者 2026-12-07 07:08:27 UTC 听过讲解「没有异议」】其中是 concept fact 的也交给第 4 步的 assumption destruction，其余进第 5 步改写的前提表：`rewrites` 等式的条件由副本自身的前提去消（上面已定的一条），这些前提也是副本的前提。
    这些条件自己可以带参数与前提（如 `⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H`，B 区文件 7.1）；其中带前提的 concept fact 怎样拆，照 B 区"带前提的 fact 怎样拆"。
    几条前提时 xOF 怎样填，归 A 区的 xOF；副本上的 `consumes` 照下面第 7 步算。

  - 它交回副本。判据拿表里存的那一行（一般形式）去对它（"判据"）。
    另交回一个用到才算的值【concept E 定，2026-12-05 方案评审的修正】：只经 selector Simpset 改写的那种形式，即第 5 步不并 `concept_import_simp`（交 `Simplifier.empty_ss`）、其余各步相同。
    `[concept_intro]` 的处理函数取它（"做副本时多用的化简规则"里讲两种形式的一条）；函数本身不认处理函数，别的处理函数不取就不算。`concept_import_simp` 是空的时它就是副本本身。
  - 每次调用、每个导入处先做一遍：
    1. 只从 theory 建一个上下文，不取调用处的上下文：开着的块、证明、本地声明都够不到副本；调用处的假设只经交来的那条 concept fact 的 hyps 进副本（`of_concept`、xOF 都如此，表后一段）。一次调用（一次 `import_concept`、一次自动导入、一次处理 note、一次 `of_concept` 或 xOF）取一次 theory，这次调用的全部副本都做完之后才声明；声明照行的先后（"导入的处理钩子"里"一次调用里声明的先后"）。
    2. 固定导入处的参数，连类型变量。
    3. 那条定理有前提 `q` 时假设 `q`，得到 `D t`；没有前提时定理本身就是 `D t`。
    4. 把导入处的 concept fact 交给 assumption destruction，开关全关（不挂 `[intro!]`、不带 mask；assumption destruction 已不起名，也不再作 notation 的来源，D 区文件）：实例与成员处交的是 `D t`，视图处交的是宿主的 `C S`。
       这样 `D t` 与它拆出的东西（如 `group (group.sub G H)` 拆出的 `group G` 与 concept 形状的 `if` 子句）进了这个上下文的 intro table，关于导入处的 `concept t` 就证得出。
  - 每条规则：
    1. 用 `D t` 去填规则的第一条 concept 前提，把这条前提消掉。
       视图处做出的行，第一条 concept 前提是宿主的（`ring ?S`），同样由 `D t` 来填。
       用的是 xOF 里"拿后代的 fact 去填祖先的 concept 前提"的那一步：同一个结构项上的走 `concept_entailment`，祖先的走 major parent 视图的规则（`group ?S ⟹ monoid (group.monoid ?S)`），
       `concept (...)` 前提经 `concept (V t) == concept t`（上面"每个 concept 有自己的类型之后"一条）。
       这一步是匹配，不是只代入一个变量：concept 的规则的前提是 `group ?S`，得出 `?S` 是 `t`；祖先的规则的前提是 `monoid ?S`，得出 `?S` 是 `group.monoid t`；destruction lemma 的前提是 `concept (group.sub ?G ?H)`，得出 `?G`、`?H`。
    2. （这一步空着：判据拿表里的一般形式去对副本，不另做"不改写的那一条"。）
    3. （这一步空着：不做 case 分解，"改写里的 case 分解：不做"。）
    4. 固定规则自己的变量，连类型变量。此后规则的每条前提都可以假设。
    5. 用 selector Simpset 与 `concept_import_simp` 合并后的 simpset 改写一遍（"做副本时多用的化简规则"一段；下面说 selector Simpset 的地方都指这个合并的）：用依次假设每条前提、再改写后面部分的那种化简（`Simplifier.asm_lr_simplify`），并把 simpset 里由定理造 rewrite rule 的函数（`mksimps`）换成只把收到的前提加进前提表、不造规则的。
       - 每条前提先被改写、再被假设；它不变成改写规则，但进前提表。前提是合取时各合取支分别进前提表。
         其中的 concept fact 由 concept 的处理器补强后放进这次化简的本地表，不拆、不激活（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 4A.6）。
       - `mksimps` 换成"加进前提表"、合取支分开【concept E 定，随作者 2026-11-22 对这个函数的整体采纳；这处修正 2026-12-02 单独报过作者】。若换成什么都不做的，等式的条件若只是某条前提的一个合取支就消不掉。
       - 等式的条件 `concept _` 由 solver `concept_condition` 从 intro table 证掉；别的条件由 HOL 的 solver 从前提表里关；证不掉的，那个项保持原样。
       - `A ⟶ B` 一类（留下的 8 条 congruence rule）里的 `A` 同样只用来消条件，不改写 `B`。
       - 入口：`Concept_Type.selector_simplify : Proof.context -> simpset -> thm -> thm option`（`NONE` 表示到达步数上限）。
         第二个参数是 `concept_import_simp` 的 simpset：类型层把它作为 `Simplifier.merge_ss` 的第二个参数并进 selector Simpset，放在 selector Simpset 的位置上做这一遍，selector Simpset 本身不变；没有要并的时候交 `Simplifier.empty_ss`（concept A1 2026-12-05 改的，已提交；`concept_type.ML` 的 `selector_simplify ctxt more th`）。类型层对外只留带步数上限的入口，这是其中做这一步的那个。
         调用处 context 的 intro table 原样可见；`in_selector_simp` 在它里面为真。
       - 实测（concept A1 在它的私有树里测的；代码在 `contrib/concept` 的 `bb907cb`）：
         换掉 `mksimps` 之后 generic mksimps 的处理器照常分派，合取支逐个进前提表：selector Simpset 里加一条 `P ⟹ guarded P n = n`，定理 `Q ∧ B ⟹ R (guarded Q n)` 化成 `Q ∧ B ⟹ R n`；前提是不相干的 `B` 时不改写。
         前提是等式时不改写结论：`x = monoid.one int.group ⟹ P (monoid.mult int.group x y) x` 化成 `x = 0 ⟹ P (x + y) x`（用收前提并造规则的化简，结论会成 `P (0 + y) 0`）。到达上限交回 `NONE`。
       - 原先悬着的一处（类型层"读整个视图"时内部展开定义要上千步，concept A1 曾建议这种展开不计步）在新类型层上已不成问题【concept A1 2026-12-10 告知，它在新类型层上量的；探针 `concept_A_prototype/steps_probe/tests/Declaration/Steps_Probe.thy`，不提交】：
         每读一次字段就是一条等式，不在里面展开定义。直接调 `selector_simplify ctxt Simplifier.empty_ss th`、用 `Simp_Steps.meter` 数：全局实例上隔三层视图读一个字段 1 步，四层塔往下五层 2 步，同一处所有字段一起读 7 步，
         带参数、带条件的实例与 family 的成员各 1 步，节点等式 1 步，一条陈述里九处读取 10 步；默认上限 150 步处处够。
    6. 把规则的变量放回 schematic（导入处的参数仍然固定）。
    7. 导出：`q` 成为副本的第一条前提，导入处的参数放回 schematic。变量编号归零；规则标签照抄，规则上的 `consumes` 是正数时照位置改（"导入处与触发"末条）：消掉的 concept 前提在它数到的那几条之内时减一，放到开头的前提（`q`，交来的 fact 的前提）每条加一；最后挂上原规则的 name hint。副本没有 hyps；`of_concept` 与 xOF 交来的 fact 带 hyps 时，它的 hyps 留在副本上（上面表后的一段）。
  - 副本的样子：原规则的 concept 前提换成 `q`，其余改写成导入处的写法。
    这条前提与 destruction lemma 的、存下的 `rewrites` 等式的、实例上下文里导出的 lemma 的是同一条（带参数、不带条件的全局实例也一样：实例上下文按隐藏字段判，它的上下文不假设东西，lemma 与副本都没有前提）。
    带条件的实例与体内实例的副本前提是 `concept t`，`blast`、`fast` 关不掉它（没有结论是 `concept` 的 classical 规则），`auto` 与 simp 可以。
  - 在导入里，前提与 `A ⟶ B` 的 `A` 不再去改写结论与 `B`（"selector Simpset"一段记过的那个现象在这里没有了）。
  - 结果由规则、导入处、调用开始时的 theory 决定。它读 theory 里的：selector Simpset（各 simproc 与到那时为止声明的 `rewrites` 等式）、intro table 的 theory 部分与 `concept_entailment`、theory 里设的 Config 值与步数上限。
    它不依赖调用处的上下文，也不依赖一次调用里各条规则的先后。副本做出之后不再变；同一条规则在同一处晚些时候再做，可能不同，所以登记表存下副本。
  - 判据在 theory 自己的上下文里跑，用平常的 `mksimps`。
  - xOF 填的是 concept 前提、给的是 concept fact 时，调的就是这个函数，连同查登记表（"`of_concept` 的细节"）。
    xOF 填完 concept 前提之后的那一段不另写一份，交给做副本的函数（A 区文件 2.6）。
    "连同查登记表"是 concept E 定的，由"两者给出同一条定理"推出；作者 2026-12-07 07:08:27 UTC 听过讲解「没有异议」；A 区文件 2.6 已照它写。
    函数由 E 区提供。它收的是规则与用来填的那条 concept fact，不是填完之后的定理；每条规则第 1 步用的填前提那一步要能单独调用、不带改写。
    用户只给这一条 fact 时，它收的是原规则；还给了别的 fact 时，收的是别的位置已经照 `OF` 填过、还没有改写的那一条（下面"xOF 怎样分两步填"）。
    填前提的那一步放哪里【concept A1 与 concept E 2026-12-05 商定】：当时 `rule_attributes.ML` 还没有写，第一版不等它（xOF 与 `Copy_Rule` 的登记 2026-12-09 已提交，`eec2535`）。
    这一步由 concept E 照 A 区文件 2.6 的约定先写，写在 A 区的 `concept_package.ML` 里（`by_steps` 旁边），以 diff 交 concept A1 过目、由它并进去：
    同一个类型里沿 parent 边换谓词用包里的 `along_parent_edges`、`steps_in_search` 加 `by_steps`，不另写一条走法；跨类型的那串视图用 `Concept_Type.under_views_to`；
    `concept (V t) ≡ concept t` 那一步用 `Concept_Type.concept_at`；规则对着真正用来填的那条定理匹配、并与它的变量错开，用 `Concept_Type.match_at`
    （`by_steps` 每走一步都会把 fact 的 schematic 变量换编号，所以读项与错开变量都要取走完步子之后的那条定理；concept A1 2026-12-05 的代码评审查出并改正，`concept_fill_step_code_review_2026-12-05/ruling.md`）。
    导入在 session `Concept` 里，直接调这一步。xOF 在它填的每条 concept 前提上用的也是这一步（作者 2026-11-21 定的"后代的 fact 可以填祖先的前提"，`CONCEPT_PLAN_INDEX.md` 第 9 节）；
    xOF 有两份，逐字节相同（session `Concept` 的与 Minilang 的，`CONCEPT_PLAN_INDEX.md` 第 9 节）；Minilang 的那一份看不到 session `Concept`，所以两份都经 Pure 的 `concept.ML` 里的钩子调到这一步与做副本的函数，不是直接调；没有登记时照 `OF` 原样填。
    xOF 怎样分两步填、经哪两个钩子【concept A1 与 concept E 2026-12-09 商定；concept A1 报作者，作者 2026-12-09 02:43:16 UTC「按你建议来」（concept E 在它的转录里核过）；
    取代 2026-12-05 商定的 `Fill_Premise` 加 `Instantiation_Rewrite` 新参数的形状：那个形状里做副本的函数只看原规则，用户还给了别的 fact 时会把它们丢掉】：
    - 位置 `k`：用户给的 concept fact 碰上规则的 concept 前提的位置里，最左边的那一个。没有这样的位置时 xOF 不改写（作者定的那一项说的是"实例化 concept 之后"做 selector 改写，公共文件第 9 节）。
    - 其余位置先填，次序照 xOF 现在的：concept 前提经 `Concept.Fill_Premise` 填，只填不改写；别的照 `OF`。用户的 fact 碰到的都是规则写出来的样子，与 `OF` 一样。
    - 位置 `k` 最后填，经 `Concept.Copy_Rule`：交来的规则是其余位置已经填过的那一条（用户只给这一条 fact 时就是原规则），序号是 `k` 加上左边那些位置填进去的前提挪动的位数。
      登记在它上面的函数调 `Concept_Import.copy_at`（下面一条），交回存着的或现做的副本，填与改写一次做完，所以整条定理只在最后改写一次。
      它交不出东西时（没有登记，或填不上）照 `OF` 原样填，不再经 `Fill_Premise` 试一遍：`copy_at` 已经试过这一步，该报的错也报过了。
    - 两个钩子的形状（arg 是 `{context, fact, i, pos}`，规则只作 state 传、不在 arg 里，免得一个钩子改了 state 之后 arg 里那份过时；`pos` 是用户写这条 fact 的位置，报"填不上"时 `⌂` 用它，文案见 10.2）以公共文件第 9 节为准。
      `Fill_Premise` 上的函数登记在 A 区的 `concept_package.ML`；`Copy_Rule` 上的登记在 `concept_import.ML` 末尾，由 concept A1 写、以 diff 交 concept E 过目，随 xOF 一起提交。
      `Concept.Instantiation_Rewrite` 与 `Concept.rewrite_instantiated` 随之删去；改 Pure 的 `concept.ML`、通知 Minilang Upgrading、改公共文件第 9 节与 11.5，都由 concept A1 做。
    - `Concept_Import.copy_at: Proof.context -> {first: bool} -> Position.T -> int -> thm -> thm -> thm option`（上下文、是不是 `of_concept` 的说法、fact 写在哪里、前提的序号、规则、fact；次序同 `refuse_fill`）：
      有存着的副本交回它（"`of_concept` 的细节"第 2 步，只在填的是原规则的第一条 concept 前提时查），否则现做；填不上时先调 `Concept_Package.refuse_fill`（该报时报错），再交 `NONE`。
      `of_concept` 也调它：序号取 `r` 的第一条 concept 前提（没有时 `no_concept_premise`），`first = true`，交 `NONE` 时照 `OF` 填。
    - 标签：其余位置照 `OF` 填过之后，规则上已没有 case 名、`consumes` 与 name hint（stock `OF` 都丢掉），副本照抄的是交来的规则上的；
      所以只有单给一条 concept fact 的 `r[xOF th]`（原规则到函数）带着它们，与 `of_concept` 相同（concept A1 定，concept E 同意）。
    - 交来的规则可以带调用处的自由变量（命题里的，或别的 fact 的 hyps 里的）：函数把整条规则连 hyps 声明进它的上下文，规则与那条 concept fact 的 schematic 变量才不会被固定成其中一个的名字。
      函数固定变量用的是内部名字（`:000` 起），用户写的变量撞不上；撞得上的是在 `Subgoal.FOCUS` 一类里固定的变量，它们也叫这种名字。不声明时这种情形交不出定理（原型上测过，2026-12-09）。
  - 挑毛病的一方提了一个更简单的做法，concept E 定为不采用（实现层面，不影响做出的副本）：不做"每次调用"的第 3、4 步，把导入处的 concept fact 当作规则的第一条普通前提，让 concept 的处理器在改写时登记它，最后用那条定理把这条前提换成 `q`。
    它靠处理器把收进来的前提拆开登记；而处理器对 selector Simpset 自己收进来的前提只补强、不拆、不激活（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 4A.6）。
    只登记 `D t` 一条不够（concept B 照计划的文字推的，没有跑过）：`concept t` 证得出，但宿主的 `concept G`、值本身是一个结构项的字段上的 concept fact、`if` 子句里的 concept fact 及它们的激活结果都要靠第 4 步的拆与激活。
  - 第 3、4 步是一次普通的拆，属于 theory 层的那一类调用，受 `concept_extraction_limit` 管（B 区的 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节的表里"theory 层"一行，导入在内；作者 2026-11-29 定 theory 层也到上限为止）：
    每个导入处每次调用算一次，被上限拦下的工作丢掉。两处要守（B 区的要求）：
    这次调用由导入的代码在进 selector Simpset 之前直接调，不靠化简时收前提来触发；假设 `q` 用 `Assumption.add_assumes`，不用末尾会调 `note_thmss` 的 `Proof_Context.add_assms`。
    它与 `CONCEPT_DEFINING_CONTEXT_PLAN.md` 2.2"登记时的激活怎样做"的临时上下文是同一种做法，实现时共用一个函数（concept B 写 `destruct_assms` 的签名时留入口）。
  - 没有实测，也没有实现。要先做的实验列在 `Q10_synthesis.md` 第 7 节第三个清单（X1 到 X8、M1）与 `Q10_challenge.md` 末尾；其中 X1 验"前提只消条件、不改写"，X2 验上面两组步骤走得通。

**用哪些 `rewrites` 等式**：selector Simpset 里的全部，凡是左边对得上的都用【已定，作者 2026-11-22；上面"selector Simpset"一段的最后一条】。
- 问题从哪来：不定义常量的 family 成员与它所接的成员是同一个结构项上的两个实例（`int.comm_monoid` 与 `int.monoid`），各自可以带 `rewrites`。
- 副本做出来的那一刻 selector Simpset 里有哪些等式，就用哪些；已有的副本不重做（与"保持最新"里已定的不重判是同一件事）。
  例：`int.monoid` 声明时自动导入，那时还没有 `int.comm_monoid`。后者若带一条关于 `Units int.monoid` 的 `rewrites` 等式，`int.monoid` 处已有的副本不变；`int.comm_monoid` 自己声明时导入整条链，monoid 的规则在它那里用上了这条等式。
- 左边相同、右边不同的两条等式都在 selector Simpset 里，用哪条随 simplifier；不设规则，不报错。
- 不按 concept 挑等式：别的实例的等式只要左边对得上也用。

**做副本时多用的化简规则：`concept_import_simp`**【已定，作者 2026-12-05 05:25:57 UTC：「好的，赞同你的建议」，答的是 concept E 推荐的这个做法、"`intro`／`elim`／`dest` 不另保留改写前的形式"与名字 `concept_import_simp`】
- 要解决的：副本里的字段值是用户在实例里写的样子，用户的 simp 会把目标里的这种写法再化简一步，副本就对不上目标、不触发。
  例：`carrier = "Pow A"` 的群实例上，闭包规则的副本是 `x ∈ Pow A ⟹ y ∈ Pow A ⟹ f x y ∈ Pow A`；用户写 `f a b ∈ Pow A`，simp 先用 `Pow_iff` 把它化成 `f a b ⊆ A`，副本用不上。
  又如 `carrier = "set [0, 1, 2]"`（simp 化成 `{0, 1, 2}`）、`carrier = "{0..5}"`（`x ∈ {0..5}` 被化成 `0 ≤ x ∧ x ≤ 5`）。stock 的 `interpretation` 有同样的性质，它的补救是 `rewrites`。
- 做法：一个 attribute `[concept_import_simp]`，用户（或库）把普通的 lemma 标进去，如 `declare Pow_iff [concept_import_simp]`；`[concept_import_simp del]` 取消。写在 theory 层才对导入起作用。
  写在 locale、class 的层上印 warning，用户直接写在证明里报错（`CONCEPT_LOCAL_CONTEXT_WARNING_PLAN.md` 5.3、5.5，经 `Concept_Reasoner.on_theory`；原来这两处都不出声）。
  做副本的函数改写那一步（"这套做法是一个函数"每条规则第 5 步）用的是 selector Simpset 与这些规则合起来的 simpset，只做一遍；判据看的就是这一遍的结果。
  导入、当场补与合并时补、`use_concept`、`of_concept` 与 xOF 现做的副本都经这个函数，所以都用它。
- 这些规则不进 selector Simpset：selector Simpset 还用来算 intro table 的条目与目标的 selector-normalized form、化简实例的证明义务、给 `of_concept` 证命题等，并进去会让它们处处生效
  （concept C、concept B2 2026-12-03 指出的那几样后果：存着的条目与目标的 form 对不上，类型层靠头常量跳过化简的那条快路失效）。
- 存法【作者 2026-12-05 提的做法】：`concept_import_simp` 本身是一张 simpset，存在 theory 数据里（与 selector Simpset 同一种存法，`contrib/concept/concept_type.ML` 的 `Selector_Simpset`），theory 合并时用 `Raw_Simplifier.merge_ss` 合并；attribute 的加与删就是对这张 simpset 加、删规则。
  它的初值就是 selector Simpset 的初值（当前上下文 `clear_simpset` 之后换上 `HOL_basic_ss` 的两个 solver、装回改写每个参数的那几条 congruence rule；没有改写规则与 simproc；`concept_type.ML` 的 `Selector_Simpset`），
  由类型层导出成一个值 `Concept_Type.selector_simpset_init: simpset`，selector Simpset 的 theory 数据的 `empty` 也改成用它，两边永远是同一个值，E 区不另造一份
  【concept E 定，2026-12-05 方案评审的修正；concept A1 同日同意并定的名字；已在 `contrib/concept`（`7a615fe` 起），`concept_import.ML` 在用】。
  一条 lemma 进 simpset 时经 `mksimps` 拆成改写规则，这一步在挂 attribute 时做完。
  做副本的函数每次调用合并一次：`merge_ss (selector Simpset, concept_import_simp)`。
  `merge_ss` 从第一个取 `mk_rews`、项序与 subgoaler；改写规则、congruence rule、simproc、looper、solver 都取两边的并（`Pure/raw_simplifier.ML` 350 至 375 行）。
  concept 的 Isabelle 树上（generic_mksimps）`mk_rews` 里由定理造 rewrite rule 的那些处理器也取两边的并。
  初值相同，第二张里除改写规则之外的东西第一张都有，所以合并只多出改写规则：花费只随 `concept_import_simp` 的大小，做副本那一遍的 solver 与别的设置仍是 selector Simpset 的。
  初值若取当前上下文的 `clear_simpset`（它留着上下文的 solver），theory 的 solver 会随合并进到做副本的那一遍里，所以不这样取。
  不缓存合并的结果，每做一条副本合并一次【concept E 定，2026-12-08，原型上量过之后；数在 11.5"要做的测量"】。
- 默认的一批：concept 的库预先标好一批常见的规则，如 `Pow_iff`、`atLeastAtMost_iff`、`mem_Collect_eq`、`insert_iff` 这类把集合的成员关系化开的 lemma；用户只在字段值用了不常见的写法、副本又没触发时自己加，
  加在声明那个实例之前：标记只作用于此后做的副本（下面"集合以后多了规则"一条）。具体放哪些，先放一小批，照实际遇到的情形补（11.5）。
- `intro`、`elim`、`dest` 的副本只有改写后的一种形式，不另保留改写前的【作者 2026-12-05 定，即 concept E 建议的"不另保留改写前的形式"】，与 stock 的 `interpretation … rewrites` 相同；`simp`、`iff` 的副本本来就只有这一种。
  例外只有 `[concept_intro]` 的副本，它交两种形式（下面配套的第二条）。
  代价：`blast`、`rule` 这类不化简目标的工具，对着手写成原样的目标（`f a b ∈ Pow A`）用不上这条副本；结论被改写成合取的 `intro` 规则，`blast` 先把目标拆开，副本就对不上。
  另保留改写前的形式时，探针上整个导入约 +17%，替身上 +12% 至 +21%，没有采用。
- 两条配套的规矩【concept E 定，2026-12-03 报过作者】：
  - 改写后成了平凡命题的副本不声明（"判据"里不挂声明的几种）。例：carrier 是 `UNIV` 时闭包规则成了 `True`。
  - `[concept_intro]` 的副本两种形式都交给 `add_system_entries`（只经 selector Simpset 改写的与加上这些规则改写的，两者不同时）：intro table 的条目按 selector-normalized form 存，算它时只用 selector Simpset；
    目标经用户的 simp 来时已被这些规则化简过，对得上的是后一种副本，经 `by concept_fact` 对着手写的目标来时没有被它们化简，对得上的是前一种（concept B2 2026-12-03 指出）。这种规则少，多出的一遍不计。
    另一种形式怎样来【concept E 定，2026-12-05 方案评审的修正】：做副本的函数交回的那个用到才算的值（"这套做法是一个函数"），`[concept_intro]` 的处理函数取它；每对"行与导入处"仍只调一次函数。判据看的是合并改写的那一种（上面"做法"）。
    两种形式是 intro table 里的两条规则。登记表里这一处、这条规则名下的副本是合并改写的那一种：`of_concept` 与 xOF 取回的、`[concept_export]` 的名字绑的都是它，与现做的一条相同（"`of_concept` 的细节"）；
    另一种只作为它多出的一个 intro table 条目记在旁边，为的是删得掉。`use_concept` 的副本与有名字的副本同样交两种形式。
    concept 里删这条规则（`declare (in C) foo [concept_intro del]`）时，"保持最新"把两条都删。
    用户在别处对一条副本写 `[concept_intro del]`，B 区按规则陈述的命题找（`contrib/concept` 6c5cbbe），只删掉命题相同的那一种【concept E 定，2026-12-05；concept B2 同日指出】。
    补全方案 D8 的两步之后，视图处与实例处不再有 `[concept_intro]` 的副本（"导入的处理钩子"里它的"退下"）；两种形式只在仍做这种副本的地方。
    补全补出的规则只有只经 selector Simpset 改写的一种，经用户的 simp 化过的目标在那里对得上的那种没有了（补全方案第 6 节第 7 项，作者已签）。
- 集合以后多了规则，早先做好的副本不重做（"保持最新"里"不重判"）：标记之前已经打开的导入处（这个 theory 里的，或导入进来的 theory 里的）上的副本保持原来的形式，与 stock 的 `interpretation` 做完之后不再改一样。
  要那一处上照新规则改写的形式时，写 `r[of_concept "P", simplified 那几条规则]`。标记之后才处理的导入处都用得上它，经视图来的行在内（一行到了后来的导入处是重新做副本）。
- 量过的（concept A1 的类型层快照上的探针，12 个导入处、306 对"行与导入处"、今天的副本 224 条；同一进程里与今天的做法比，缓存清空；`concept_E_probes/site_rewrites_2026-12-03/G/results/`）：
  - 整个导入：集合 3／20／100 条时 +0.2% 至 +2.9%（四个进程，`result_p1_v_r3.txt`、`_r4.txt` 第 240 行，`result_p1_v3_r1.txt`、`_r2.txt` 第 243 行）；那里是在 selector Simpset 上逐条加规则、只加一次，不是合并。
  - 今天在 simp 化简过的目标上不触发的 10 条副本全部触发，今天触发的没有一条失效；副本 224 条变 223 条，少的一条被改写成 `?k = ?k`，simp 不靠副本也证得出。
  - stock 库替身上（替身在每个导入处重建一次规则集，设计里不这样）：20 条时 Padic_Field +3.9%、HOL-Algebra +5.3%、Jordan_Normal_Form +7.7%、HOL-Analysis +19.6%（各自 `result_<语料>_cond_v3_r1.txt` 的 `V TOTAL` 行）。
  - 对照：不用用户标记、把用户 simp 集里的全部规则并进这一遍，探针上 +112%，替身上 +218% 至 +653%（`result_p1_a_r1.txt` 第 254 行与各语料 `_cond_a_r1.txt` 的 `A TOTAL` 行），不可行。
- 不是自动的：要有人把规则标进集合；需要某个实例自己的条件才成立的等式这样写不了。实例的 `rewrites` 子句照作者 2026-11-20、11-22 定的不变。

**`of_concept` 的细节**（名字与用途见"导入处与触发"末条）
- 哪些是作者定的，哪些是 concept E 的读法：
  - 【已定，作者 2026-11-23】参数是一个 concept fact 的项；定义是下面"是什么"的第一句。
    【已定，作者 2026-11-24】证到只剩条件时不报错，交回 `条件 ⟹ P`（条件的解唯一时用 `⟹` 连接，否则用 `∧` 与 `∨`），`of_concept "P"` 跟着这样（下面第 1 步）。
  - 【已定，作者 2026-11-22】有存着的副本就取回那一条，没有就用做副本的函数现做；不经判据；没有副本时不报错；name hint。
  - 【已定，作者 2026-12-02】写出的结构项是存着的结构项的实例时也算查到，交回原件（就不带前提的原件定的）。带前提的原件何时交回，作者交 concept E 定（下面第 2 步）；
    2026-12-03 照方案评审改成一个条件，连同"按位置的 `[of …]` 会多出一个位置"这个后果，当天报过作者。
  - 【concept E 的读法，2026-12-02 报过作者，他没有逐条表态】按结构项与规则的命题查登记表；带参数的导入处的副本怎样指到；几条都对得上时取哪一条。
- 是什么：`r[of_concept "P"]` 先用 `concept_fact` 证出 `P`，再照 xOF 的做法用这条 fact 去填 `r` 的第一条 concept 前提。`P` 是一个 concept fact 的项，如 `"group int.group"`。
  - xOF 与 `of_concept` 给出同一条定理：`r[of_concept "P"]` 的结果就是 `r[xOF th]`，`th` 是一条证出 `P` 的 fact。`of_concept` 替用户省去手写 `th`。
    其中"xOF 也查登记表"是 concept E 的读法，见"导入处与触发"。fact 名的写法不属于 `of_concept`，写成 xOF：`r[xOF int.group]`。
  - 它是一个 rule attribute，一条定理进、一条定理出，不改任何上下文。
- 怎样算出来。第 1 步与"有存着的就取回、没有就现做"是作者定的，按什么查是 concept E 的读法：
  1. 在调用处的上下文里用 `concept_fact` 证 `P`，那里的假设用得上；证出的定理可以带 hyps。入口是 B 区的 `Concept_Fact.prove_proposition`，与 `[[concept_fact "P"]]` 是同一个（B 区文件 7.1；代码在 `contrib/concept/concept_fact.ML`）。
     - 交回 `条件 ⟹ P`：`P` 的 schematic 变量保留；`P` 自己的前提先拿来关条件（怎样关以 B 区文件 7.1"怎样关"为准，它 2026-11-30 改过）；剩下的条件成为这条定理的前提，带着 `P` 的前提。
       一条条件自己可以带参数与前提，如 `⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H`（B 区文件 7.1 的例）。
       只有一个方案时一条条件一条前提；几个方案时各方案共有的各作一条前提，其余用 `∧`、`∨` 连。`P` 先化成 HHF 再证，证完换回原样。这几样的出处与细节都在 B 区文件 7.1。
     - 报错与 warning 的情形与文案都由这个入口出，以 B 区文件 7.1 与 10.1 为准（Config 选项 `concept_fact_user_limit` 已删除，由目标数的上限取代），E 区不另拟。
  2. 从证出的定理的结论读出结构项 `t`，按 `t` 与 `r` 的命题查登记表；`r` 是祖先 concept 的规则时按视图项 `V t` 查（"副本怎样做"里"每个 concept 有自己的类型之后"一条）。
     只在填的是 `r` 的第一条 concept 前提时查：存着的副本填的都是第一条，xOF 却可以填后面的（`r[xOF _ h]`），那时现做【concept A1 2026-12-09 查出，concept E 同意】。
     xOF 交来别的位置已经填过的规则时（"这套做法是一个函数"里"xOF 怎样分两步填"）不必另判：登记表按原规则的命题查，填过的规则的命题查不到，于是现做。
     存着 `r` 在 `t` 上的副本（不起名的、`[concept_export]` 的、`[concept_intro]` 的）时，交回的就是存着的那一条，也就是声明过的那一条。
     `[concept_intro]` 的副本有两种形式时，交回的是合并改写的那一种，与现做的一条相同；只经 selector Simpset 改写的那一种不交回（"做副本时多用的化简规则"）。交不交回，分两种原件：
     - **不带前提的原件**（不带条件的全局实例，如 `int.group`、`int_mod ?n`）：结构项对得上就交回。
       写出的结构项是存着的结构项的实例时也算对得上（`int_mod 5` 对存着的 `int_mod ?n`），交回的是存着的那条原件本身，带着它的 schematic 变量，不代入【已定，作者 2026-12-02】。
       `simp del: r[of_concept "ring (int_mod 5)"]` 因此删得掉声明过的那一条。
       原件比写出的结构项更一般，用得上写出的结构项的地方它都用得上；按位置的 `[of …]` 除外：多出的 `?n` 会占一个位置，要给变量值时写 `[where n = 5]`。
       同一行字得到原件还是现做的一条，随这个实例有没有被 `import_concept` 打开过而变（没有打开过时现做，第 3 步）。
     - **带前提 `q` 的原件**（体内实例、带条件的实例、视图处）【concept E 定，作者 2026-12-02 交它自决；2026-12-03 照方案评审由两个条件改成一个】：
       只在交来的 fact 就是那一处自己的定理时交回它（"这套做法是一个函数"表里第三列，至多差 schematic 变量的名字：`group.sub.of_concept`、`ring.add`、`f.of_concept`）；其余情形照交来的 fact 现做（第 3 步）。
       块里的 `import_concept` 做出的行在宿主的导入处上的副本同样带前提（如 `concept (group.sub int.group ?H) ⟹ …`）；它那一处自己的定理是体内实例的 `of_concept` 代入宿主的结构项的那一条。
       宿主的导入处自己也带前提 `q` 时（视图处、带条件的实例），这种副本带两条前提（`q` 与体内实例的 `concept (…)`）；对它算作那一处自己的定理的是两条前提都带着的 `q ⟹ concept (C.x t ?a) ⟹ E (C.x t ?a)`。
       这一条不是哪条存着的定理，要用户自己搭；只交体内实例的 `of_concept`（不带 `q`）时现做，得到的那条没有 `q`。
       - `r[xOF group.sub.of_concept]`、`r[xOF ring.add]`、`r[xOF f.of_concept]`：交回原件。要指到这种导入处上声明过的副本，就这样写。
       - `r[of_concept "P"]`：只有证 `P` 时剩下的恰好是 `q` 这一条，交来的才是那一处自己的定理，才交回原件；别的情形现做。
         例：group 的块里写过 `import_concept sub`，存着 `concept (group.sub ?G ?H) ⟹ 𝟭⇘?G⇙ ∈ ?H`；证明里有 `s: group (group.sub G K)`，`r[of_concept "group (group.sub G K)"]` 与 `r[xOF s]` 得到 `𝟭⇘G⇙ ∈ K`。
         `context f` 里的 `r[of_concept "field f"]`（上下文假设着 `concept f`）得到不带前提的那一条。
       - 理由：xOF 与 `of_concept` 给出同一条定理（作者定的），所以交回哪一条只能由交来的那条 fact 定。带前提的原件顶替不了照别的 fact 要的那一条：交来的 fact 用不上，`rule`、`OF` 多出一个子目标。
         先前的写法（结构项是那一处自己的、而且交来的 fact 带着前提）分不清搜索剩下的条件与用户自己写的前提，如 `field.foo[xOF f[THEN iffD2]]`。
         这样，在带前提的导入处上得到哪一条只由交来的 fact 定，不随上游有没有写 `import_concept` 而变。
       - 代价：带前提的导入处上，`simp del: r[of_concept "…"]` 一般删不掉声明过的那条，得到 stock 的 warning；要删它写 `r[xOF 那一处自己的定理]`。
     - `of_concept` 与 xOF 共用这一个函数（A 区文件 2.6 调的就是它）。
     不带前提的原件里对得上的不止一个时取最具体的那一个（本段后面"几条都对得上时取哪一条"）。
  3. 没有存着的，用做副本的函数现做：证出的定理充当"给出 concept fact 的那条定理"，取当前 theory，不经判据（判据定的是导入声明什么，不是副本是什么）。
     它的前提（剩下的条件、`P` 自己的前提）照 xOF 的做法成为副本开头的前提。
     函数的第一步是 xOF 的填前提那一步，是匹配，所以第一条前提是 `concept (group.sub ?G ?H)` 的 destruction lemma 也收。填不上的报错是 xOF 的，归 A 区。
- 用处：
  - 删掉声明过的副本：`simp del: group.inv_inv[of_concept "group int.group"]`、`declare monoid.m_closed[of_concept "monoid int.monoid"] [rule del]`（设 `m_closed` 是结论里有 `carrier` 的 intro 规则，它的结论在整数上会变，所以有副本）。
    simplifier 与 classical reasoner 按命题删，取回的正是声明的那一条，所以删得掉。
  - 经视图到达的副本，直接写出那个结构项。ring 实例 `M`（不带参数的全局实例）上，group 的 `inv_inv` 只经加法视图到达，写 `group.inv_inv[of_concept "group (ring.add M)"]`。
    monoid 的 `r_one` 在 `M` 上有两条副本，name hint 都是 `monoid.r_one`：乘法那条是 `monoid.r_one[of_concept "ring M"]`，经加法视图来的 `myadd ?x myzero = ?x` 是 `monoid.r_one[of_concept "comm_group (ring.add M)"]`。
  - 查看与引用：`thm`、`using`、`simp only:`、`rule`。
  - 接替单条导入：`declare group.foo[of_concept "group int.group"] [simp]` 在这一处多声明一条，`lemmas foo_int = group.foo[of_concept "group int.group"]` 给它起名。
    这不动登记表；以后的导入若声明同一个命题，simplifier 等自己丢掉重复的。
  - 证明里对一个假设出来的结构项：`assume s: "group (group.sub G K)"` 之后写 `group.one_closed[of_concept "group (group.sub G K)"]`，与 `group.one_closed[xOF s]` 相同。
  - 拆出实例的条件，同一条假设 `s` 之后：`group.sub.closed[of_concept "group (group.sub G K)"]`，或 `group.sub.closed[xOF s]`。
    assumption destruction 不绑任何名字（作者 2026-11-23 对 concept B），用户要拆出的条件就这样取。
- 带参数的导入处与视图处存着的副本是 schematic 的（结构项是 `int_mod ?n`、`group.sub ?G ?H`、`ring.add ?S`）。怎样指到它：
  - 副本不带前提的（`int_mod ?n`）：`simp del: ring.foo[of_concept "ring (int_mod ?n)"]`，写具体的 `"ring (int_mod 5)"` 也指到它（第 2 步）；或 `ring.foo[xOF int_mod]`。
  - 副本带前提的（体内实例、带条件的实例、视图处）：写 xOF 加那一处自己的定理（"这套做法是一个函数"表里第三列）：
    `monoid.r_one[xOF ring.add]`、`group.one_closed[xOF group.sub.of_concept]`、`field.foo[xOF f.of_concept]`。
    `of_concept` 的写法（`"group (group.sub ?G ?H)"`、`"field f"`）只在证 `P` 时剩下的恰好是那一处的 `q` 时才指到它；剩下哪些条件随搜索，上面几个例子没有跑过，所以不靠它。
  - 块里的 `import_concept` 做出的行在宿主的导入处上的副本（group 的块里写过 `import_concept sub` 时，`int.group` 上的 `concept (group.sub int.group ?H) ⟹ …`）：
    它带前提，键里的结构项是 `group.sub int.group ?H`，尽管 `int.group` 自己的副本不带前提。写 xOF 加体内实例的 `of_concept` 代入宿主的结构项的那一条（第 2 步）：
    `group.one_closed[xOF group.sub.of_concept[where G = int.group]]`（宿主的变量在这里写作 `G`）。`group.one_closed[of_concept "group int.group"]` 指到的是 `int.group` 上直接做的那一条，不是它。
    宿主的导入处自己带前提 `q` 时（如 `f`），存着的是哪一种形式随先后，同名字随先到的路径一样：这一组先随块里的行取到时，存着的副本带两条前提（`q` 与体内实例的 `concept (…)`，第 2 步）；
    先由 `context f` 里写的 `import_concept sub` 取到时只带后一条。交给 xOF 的定理要与存着的那一种相符，不相符时现做。
  - 搜索不会把 `P` 自己的 schematic 变量实例化：`prove_subgoal` 先把它们固定成 Free，证完再放回（`contrib/concept/concept_fact.ML` 的 `prove_subgoal`：开头 `Concept_Type.fix_schematics`，结尾 `thaw_thm`；concept B 2026-11-26 读代码确认，它的 `Fact_Test.thy` 有一例测试）。
    所以这种 `P` 只用对任意 `?G ?H` 都成立的规则证，关不掉的条件留作前提。具体到上面几个例子剩下哪些条件，没有跑过。
  - `P` 可以带自己的 schematic 变量：B 区文件 7.1"后备"一条的语义"读出命题 P，允许 schematic 变量"【已定，作者 2026-11-26：一律保持 schematic 模式】。
- 说的是具体结构项的 `P`（`"ring (int_mod 5)"`、`"group (group.sub G K)"`）：对得上一处不带前提的存着的结构项时交回那条原件（`int_mod 5`，第 2 步）；
  对上的那一处带前提（`group.sub G K` 对 `group.sub ?G ?H`）、或没有任何一处对得上时（那个实例没有被导入过），在那个结构项上现做一条。
  从不把存着的那一条代入之后交回：那样的一条既不是声明过的，也不如现做的准确。
- `r[of_concept _]`（concept 的块与实例上下文里）见"导入处与触发"末条。
- 这一处没有这条规则的副本时（判据没通过、规则不是那几种、这一处没导入过）：现做并交回，不报错。
  对它写 `simp del:` 得到 stock 的 warning "Rewrite rule not in simpset"，`[rule del]` 得到 "Undeclared classical rule"：这一处生效的是通用的那条，要删的是它。不另拟文案。
  `P` 说的是带前提的导入处上的一个具体结构项时（`"group (group.sub G K)"`）也得到这句 warning，但那里生效的是那一处存着的 schematic 副本，要删的是它，写 `r[xOF 那一处自己的定理]`（上面讲带参数的导入处与视图处的那一条）。
  不带前提的导入处（`int_mod ?n`）上写具体结构项，交回的就是原件，删得掉，没有这句 warning。
- 存着的副本是早先做的，取回的也是早先的形式：selector Simpset 后来多了等式，它不变。所以 `of_concept` 给出"现在的形式"只在这一处没有存着的副本时。
- name hint：副本挂原规则的名字（列表里的一条如 `group.simps(3)`）；经视图到达的副本挂的也是最初那条规则的名字。simp trace 里看到的是这个名字加导入处的写法。
- 登记表为它存：每条声明过的副本的定理，键是导入处、用来填规则第一条 concept 前提的那条 fact 的结构项（祖先的行与视图处做出的行是视图项 `V t`）、原规则的命题。有名字的副本另按 fact 记全名（"保持最新"）。
  `[concept_intro]` 的副本的另一种形式（只经 selector Simpset 改写的）记在同一个键下、它的旁边，只供删除用，`of_concept` 与 xOF 不取它。
  块里的 `import_concept` 做出的行在宿主的导入处上的副本，键里的结构项是这一行落在的那个项代入这一处之后的样子（`group.sub int.group ?H`），不是宿主的结构项（`int.group`）；
  否则它与 `int.group` 上直接做的副本撞键。
  `of_concept` 与 xOF 按后两项查；同一个结构项、同一条规则下存着不止一条时再看导入处（下一条）。
- 几条都对得上时取哪一条【concept E 定；作者 2026-12-07 07:08:27 UTC 听过讲解「没有异议」】：
  - 同一个结构项、同一条规则，两个导入处各存一条：不定义常量的成员与它所接的成员（`int.comm_monoid` 与 `int.monoid`）各存一条 `monoid.r_one` 的副本，`int.comm_monoid` 带 `rewrites` 时两条可以不同。
    按交来的 fact 的谓词挑导入处：`"comm_monoid int.monoid"` 与 `xOF int.comm_monoid` 取后一处的，`"monoid int.monoid"` 取前一处的。
  - 写出的结构项对得上几个存着的结构项（只发生在不带前提的原件上，第 2 步）：取最具体的那一个，即它的结构项是其余各个的实例；没有这样的一个时现做。
  - 合并 theory 之后同一个导入处、同一条规则有两条不同的副本：两条都保持声明，取回的是合并时排在前面的那个 theory 的；另一条没有写法指到。
- `of_concept` 的参数不收裸的结构项（`group.inv_inv[of_concept int.group]`）：concept E 提过，2026-12-02 撤回。它与作者 2026-11-23 定的"`of_concept` 不收 fact 名"写出来一样，`r[xOF int.group]` 已经做同一件事；
  每个 concept 有自己的类型之后，要证的谓词也不能再从规则的第一条 concept 前提取（独立复核指出：`monoid int.group` 不合类型）。
- 报错与文案的归属在 10.2。

**副本的登记**
- **不起名的副本**【concept E 定，2026-11-22，随判据（Q7），授权同判据】：声明在 theory 层（import 它的 theory 自然继承），不显示"重复声明"的 warning，挂原 lemma 的名字作 name hint（simp trace 里看得出来源），不绑名字。
  声明由各条声明的处理函数的 `declare` 做（"导入的处理钩子"）。
  不另做去重：simplifier、classical reasoner、intro table 各自丢掉已有的同一命题。旧设计的去重规则（作者 2026-11-09、11-10）余下的部分由此不再用【concept E 定，作者 2026-12-02 交它自决】。
  用户要指到一条不起名的副本时（如 `simp del`）：副本不带前提的导入处写 `r[of_concept "P"]`（`"ring (int_mod ?n)"`，写具体的 `int_mod 5` 也行）；副本带前提的导入处写 `r[xOF 那一处自己的定理]`；
  块里的 `import_concept` 做出的行在任何导入处上的副本都带前提，写 `r[xOF 体内实例的 of_concept 代入宿主的结构项的那一条]`（"`of_concept` 的细节"里讲怎样指到的那一条）。
  登记表存着声明过的副本，取回的就是那一条（"`of_concept` 的细节"第 2 步）。
- **`[concept_intro]` 的副本不起名，也不记名字表达式**【concept E 定，照作者 2026-11-22 的授权】。
  - 补全方案 D8 的两步之后，视图处与实例处不再做这种副本，intro table 在那里由补全补（"导入的处理钩子"里它的"退下"）；下面几条只管仍做这种副本的地方。
  - 它经 B 区给系统做出的规则用的那一个入口 `add_system_entries` 进 intro table（`CONCEPT_FACT_ENTRY_PLAN.md` 2.2），不经用户的 attribute。
  - 用到这种条目的推导写成证明文本时用后备写法 `[[concept_fact "P"]]`；用户手动证明时用原规则。
- **副本登记进 intro table 时都拆、都激活，带不带 concept 前提一样**【已定，作者 2026-11-27；以 B 区的 `CONCEPT_FACT_ENTRY_PLAN.md` 为准（第 2 节"往 intro table 的 theory 部分写"、第 3 节）。
  "激活怎样做"作者 2026-12-05 02:39:42 UTC 定了方向（列表的条目登记成倒着用的规则，即 item rule；先研究、单独写成计划 `CONCEPT_ITEM_RULES_PLAN.md`、走方案评审、再实现）。
  item rule 是声明 concept 时 B 区自己登记的系统条目，不是导入的表里的行，导入不复制它（concept B2 2026-12-05 核对过这个读法）；副本登记时导出的东西随 B 区的规矩收窄成"这次拆真正存下的"（激活列表里被闸跳过的那几条不导出；concept B2 同日告知）。
  那份计划第 15 节留给 E 区三件，2026-12-10 都查过、导入不用改（11.5"随别的设计要改"第一条）；这一条不变，E 区照常调 `add_system_entries`】。
  - 入口：B 区的 `add_system_entries: Position.T -> {rule: thm, safety: safety} list -> theory -> theory`。一次导入调用通常调它一次；
    `safety` 自 `contrib/concept` 的 `18b0ccf`（concept A1）起不是 option：不带 `!` 的副本交 `Unsafe`，带 `!` 的交 `Safe_By_User`。
    表里有删除行时，在每条删除之前各交一次（"导入的处理钩子"里"一次调用里声明的先后"），后一次看得到前一次放的条目，与用户逐条登记规则时一样（concept B1、B2 2026-12-05 同意）。
    同一次交出的副本都在同一个 theory 上算，没有 `activate` 标志（那份文件 2.2）。
    这两样 B 区的接口交给 E 区选【concept E 定，2026-12-02】：副本带原件的安全标记（导入的种类连同 `!`、`?` 变体；`[concept_export]` 的副本照字面全挂）；位置记做出这条副本的那条命令的。
    位置是第一个参数，不在记录里（`contrib/concept` 的 `6da5d8d`，2026-12-05 提交）：这次调用登记的每个条目、以及它们在 theory 层拆出的东西都带这个位置；以后在 `rewrites` 等式处补全出的条目带它所补全的条目的位置。
    导入每次调用交那条命令的位置，合并 theory 时做出的副本交 `Position.none`。
    `[concept_intro]` 的副本登记时拆不拆随 B 区 item rule 的计划（11.5）。
  - 带宿主前提的视图处副本（`ring ?S ⟹ …`）与带条件的实例处副本（`concept (group.sub ?G ?H) ⟹ …`）登记时也拆、也激活，与没有 concept 前提的副本一样。
  - 两处收窄（`CONCEPT_FACT_ENTRY_PLAN.md` 2.2）：结构项的头上是副本自己的（固定了的）变量的节点只放进表、不激活；副本自己那一条不再导出第二次。
    前提里的变量在结论里不出现了的拆出结果留着、不筛；后来的声明不重做早先存下的【都是作者 2026-11-27 定的】。
  - 同一步还有补强，见那份文件第 2.5 节。
  - 登记时的激活怎样做（在临时的本地上下文里固定变量、假设副本的前提，把结论交给 assumption destruction），见那份文件第 2.2 节"登记时的激活怎样做"；怎样停下见 B 区的 `CONCEPT_DESTRUCTION_ENDING_PLAN.md`。
    导出什么【已定，作者 2026-11-27；细节以 `CONCEPT_FACT_ENTRY_PLAN.md` 2.2 为准】：
    拆过并激活的副本，导出这次拆放进临时上下文的 intro table 的全部条目，带前提的副本每条都带着副本的前提；只进 intro table，不起名，不挂 `[intro!]`。
    表里已有一模一样的条目时，同一条 fact 再进来不再拆（带不带前提都一样）。作者接受了代价：表的大小、构建时间、存下的东西会过时（后来的 theory 加了实例或 extraction rule，早先存下的不更新）。
    登记属于 theory 层的那一类调用，受 `concept_extraction_limit` 管，被拦下时照那一类的规矩出提示（`CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节的表与它后面讲提示印几次的几条；作者 2026-11-29 定 theory 层也到上限为止）。本文件不重述那里的数法。
- **有名字的副本，即标了 `[concept_export]` 的 lemma 的副本**：名字形如 `int.group.E.fact`，这里的 `E` 是声明该 fact 的 concept（不是术语表里的改写等式集 E），那一节可省（C 区文件 5.6"导入副本的名字"）。下面两条规则定那一节何时必写。
  - `E` 那一节准确地说取"存这条规则的登记表所属的 concept"，也就是规则照它第一条前提归到的那个 concept【concept C 定，照作者的授权；C 区文件 5.6"导入副本的名字"】。
    平常的 lemma 上它就是声明该 fact 的 concept。不同的只有两种少见的写法：group 的块里写 `lemmas bar [concept_export] = monoid.assoc`，副本叫 `int.monoid.monoid.bar`、`int.group.monoid.bar`；theory 层的 lemma `gl` 在 group 的块里 `declare gl [concept_export]`，副本叫 `int.group.group.gl`。
    这样 `E` 总有定义，也总在导入处的查找链里。它依赖"保持最新"里"note 按第一条前提的 concept 归档"；那个做法若改，要告诉 concept C。
- **实例自己有同名的 fact 时，副本让开**【concept C 定，照作者的授权；规则与理由在 C 区文件 5.6"实例自己的 fact 永远占有它的短名，导入副本让开"，以那里为准】。
  - 例：体内实例 `sub` 有 `if` 子句 `inv_closed`，group 也有一条标了 `[concept_export]` 的 lemma `inv_closed`。`import_concept sub` 绑的副本叫 `group.sub.group.inv_closed`，中间那一节 `group` 必写；`group.sub.inv_closed` 仍是 `sub` 自己的 destruction lemma。
  - 落在导入上的三件：
    - 给副本绑名字的地方都走同一个函数：声明时的自动导入（视图、不带参数的全局实例）、`import_concept`、当场补与合并时补、`use_concept` 带前缀时、表里视图处做出的行与块里的 `import_concept` 做出的行的有名字副本。
    - 导入处登记表列出每一处每条有名字的副本的全名与声明该 fact 的 concept，视图处的与经视图到达的也在内；绑定时靠它分辨占着那个名字的是不是本处的副本。
    - 经视图到达的 `[concept_export]` lemma 的副本：名字里"声明该 fact 的 concept"那一节取有这个视图的 concept，那一节以下照它在视图处的名字，连同哪几节必写（如 `M` 上经 `ring.add` 来的 monoid 的 `assoc` 叫 `M.ring.add.monoid.assoc`）。
      【concept E 定，照作者 2026-11-22 的授权；与 C 区文件 5.6"体内导入同理 `ring.add.monoid.assoc`"一致。】
      块里的 `import_concept` 做出的行在宿主的导入处上的副本同理：那一节取宿主的 concept，以下照它在体内实例处的名字
      （`int.group` 上经 `sub` 来的 group 的 `foo` 叫 `int.group.group.sub.group.foo`，短名是 `int.group.sub.group.foo` 与 `int.group.sub.foo`：`sub` 那一节必写，两个 `group` 可省）
      【concept E 定，2026-12-03，照上一句类推；concept C 同日核对，与它的 5.6 一致】。
    - 副本的名字里，"声明该 fact 的 concept"那一节以下各节照原 fact 的 binding 保留，连同哪几节必写；不从全名重新拼。
    - note 的 binding 是空的时（事后的 `declare foo [concept_export]`：stock 的 `declare` 先把 fact 的引用解析成定理，再交给 `notes`），名字取自定理的 name hint 的名字那一部分，不带序号，
      就是做副本的函数第 7 步本来要挂在每条副本上的那个名字；用它的最后一节作 binding：`gl` 得 `int.group.group.gl`，块里的 lemma `foo` 得 `int.group.group.foo`。
      一个 note 条目里 hint 名字相同的各条定理算一条 fact。原 fact 的 binding 在 concept 之下有好几节时（少见）只留最后一节【concept E 定，2026-12-05 复审的修正】。
      块的 note 这条路上 name hint 留不留得住，在原型上量过【concept E，2026-12-06】：带名字的 note 存下的定理带着自己的全名；
      事后的 `declare` 这条路上原来留不住（包对重声明的定理另造一条，存下的那条的 name hint 是空的），所以包在这一步把交进来的定理的 name hint 挂回去
      （concept A1 2026-12-06 同意，随它的下一批提交）；挂回之后这条路上按名字绑得上。第 7 步挂 name hint 靠的也是它。
  - 实测（concept E 2026-11-22 在 stock Isabelle2026 的 HOL 会话上测的，探针 `ai-artifacts/concept_E_probes/Copy_Name_Probe.thy`，不提交）。
    探针里 `A.x`、`N` 代表导入处；`G`、`M` 代表"声明该 fact 的 concept"那一节，`G` 的 concept 比 `M` 的具体；`sub`、`G2` 是内层导入处的两节。
    - 先绑实例自己的 `A.x.foo`，再绑中间一节可省的副本 `A.x.G.foo`：`A.x.foo` 与带 theory 名的全名都读成副本，实例自己的那条在这个 theory 里没有任何写法叫得出。
    - 副本的那一节设成必写：`A.x.foo` 是实例自己的，副本叫 `A.x.G.foo`。
    - 先绑可省的副本，后绑实例自己的：`A.x.foo` 是实例自己的，它印出来带 theory 名；副本仍叫 `A.x.G.foo`。
    - 名字里有好几节的副本 `N.G.sub.G2.ic`（探针是按旧设计里"带过来的副本"做的，这里只用来说明哪几节必写的效果）：照原样保留必写的节（`N`、`sub`、`G2` 必写，`G` 可省）时只能写成 `N.sub.G2.ic`；`N` 必写、其余各节可省时它也叫 `N.ic`。
      各节全可省（用 `Binding.qualified_name` 重新拼）时只有 `ic` 读得出，`N.ic` 读不出。
- **两条有名字的副本重名时，短名归更具体的 concept 的那一条**【已定，作者 2026-12-02，连同下面的后果；材料 `concept_E_probes/design_teams_2026-11-22/Q1_synthesis.md`、`Q1_challenge.md`】。
  - 例：group 与 monoid 各有一条标了 `[concept_export]` 的 `foo`，`int.group.foo` 指 group 的那条，monoid 的要写全 `int.group.monoid.foo`。
  - 规则：名字先归实例自己的 fact（上一条）；其次归这样的副本：声明该 fact 的 concept 在 `context D` 查名字的顺序里排得最前。`D` 是导入处的 concept：实例所声明的 concept，视图处是视图的 concept。与副本到达的先后无关。
  - 做法：上一条的那个函数在三种情形把副本名里"声明该 fact 的 concept"那一节设成必写。
    - 那个名字现在指实例自己的 fact。
    - 那个名字现在指本处的一条副本，而那条副本的 concept 排得更前。
    - 同一次调用里已经定下一条那一节可省的副本，它的 concept 排得更前，也会占这个名字。
  - 一次调用里从最具体的 concept 往下定必写与否，登记仍从根到叶（classical reasoner 与 `Item_Net` 都是后登记的先试）。
  - 查找链不是一条线时各 concept 的先后归 A 区定；这里只要求每个 concept 排在它所有祖先之前。
    A 区已定并已提交（`contrib/concept` `7de73f0` 的 `Concept_Package.parent_chain`）：每个 concept 排在它所有祖先之前，一个祖先照到它最长的那条路定位，同样远的照 header 里写的先后。
  - 它取代作者 2026-11-14 定的做法（C 区文件 5.6"导入副本的名字"），也取代 concept C 定的"副本之间互不相让"：
    结果"短名归最具体的、祖先的要写全"不变；机制由"从根到叶登记、最新登记的胜"换成绑定时判断；"`int.group.foo` 两条全名都占"在第一次导入时不再成立。
    旧机制的毛病：group 已有 `bar`，monoid 以后才新增 `bar`，后绑的 monoid 副本会把 `int.group.bar` 拿走。
  - 连带的一点（concept E 的说明，不在报给作者的三个后果里）：只有标了 `[concept_export]` 的 lemma 有名字。group 的 `foo` 没标、monoid 的 `foo` 标了时，`int.group.foo` 指 monoid 的副本，而 `context group` 里的 `foo` 是 group 的。
  - 更具体的 concept 后来才有同名的 `[concept_export]` lemma 时，短名改指它的副本，原先占着短名的那条从此要写全名（印出来是长名）；旧的证明文本里写的短名意思随之改变。
  - 同一个 concept 有两条同名的 `[concept_export]` lemma 时（在不同的 theory 里声明，后一条盖住前一条；如 `T1.monoid.foo` 与 `T2.monoid.foo`）：两条副本会得到同一个全名，Isabelle 不允许。
    只给长名 `monoid.foo` 在绑副本的那个 theory 里指的那一条绑有名字的副本；被盖住的那条的副本不起名，它的声明照旧重挂，要用时照不起名的副本的写法指到它（本段第一条：副本不带前提的导入处写 `r[of_concept "P"]`，带前提的写 `r[xOF 那一处自己的定理]`）。
    【已定，作者 2026-12-02（三个后果之一）；做法是 concept C 提的，依据是"同一个 concept 在后来的 theory 里把同一个名字再声明一次，就取代它自己原来的那一条"（D 区文件 6.12 的 (6)"取代"与标记计划 6.1；2026-12-03 concept D 改写它的文件后换的依据，原先引的是它的 6.10 的 (2)）。】
  - 管不到的：两个互不导入的 theory 各绑一条，被第三个 theory 合并后短名归谁随导入的先后；两条都还叫得出全名。
  - 实测（同一个探针 `Copy_Name_Probe.thy`）：先绑 `A.x.G.bar`、后绑那一节可省的 `A.x.M.bar`，`A.x.bar` 读成后者；后者设成必写时 `A.x.bar` 仍是前者，印成 `A.x.bar`。
    祖先的那条必写在先、最具体的可省在后：`A.x.foo` 是后者，印成短名。两条都可省时后者印成长名 `A.x.G.foo`。

**改写里的 case 分解：不做**【已定，作者 2026-12-12 03:48:09 UTC「方案一」；取代他 2026-11-10 定的 case 分解与 2026-11-22"都会做 case split"那半句，也取代 2026-12-05 准写进计划的 `with_pattern_values`】
- 用模式写的字段值（直积的 `mult (prod G H) = (λ(a, b) (c, d). (mult G a c, mult H b d))`）在副本里原样留着，与用户的 simp 留下的一样：副本是 `x ∈ carrier G × carrier H ⟹ y ∈ … ⟹ mult (prod G H) x y ∈ carrier G × carrier H`。
- 参数写成显式的 pair 时，selector simproc 在副本里与在用户的 simp 里一样把它化开（`select_applied`，C 区文件 5.2 的收窄）：`mult (prod G H) (a, b) (c, d)` 成 `(mult G a c, mult H b d)`，不用手证。
- 用户写在 `rewrites` 等式右边、`concept_import_simp` 规则里的 case 算子，在副本里与在用户的 simp 里一样不拆。
- 不再自动得到的是按分量写的副本；要时把规则的变量实例化成 tuple：`mult_closed[where x = "(a, b)" and y = "(c, d)", of_concept "group (prod G H)"]`，`select_applied` 在做副本时化开它（读代码得出，没有跑过）。
- 理由（方案与评审在 `concept_E_probes/case_decomposition_design_2026-12-11/`）：分解后的副本只对得上显式 pair 的目标，对不上用户的 simp 给变量留下的形式；在一般规则对得上的导入处多做一份副本；规则的变量改名（`?x` 成 `?x1 ?x2`）；要加标记、分解循环、`⋀` 的转换与类型层的入口。HOL-Algebra 的 `G ×× H` 也是这样做的（`Group.thy` 第 799-804、835、838、852-853 行）。
- xOF 与 `of_concept` 仍给出同一条定理，因为它们调同一个函数（作者 2026-11-22 那句话的另一半）。
- 类型层里识别"以模式开头"的那个判断（`begins_with_pattern`）认不出 `λx y. case x of … ⇒ case y of …` 这种写法，这种值今天在用户的 simp 与副本里都原样代入、留下 case 算子；归 concept A1 改（2026-12-11 交给它，它接了）。

**保持最新**【规矩、当场补、合并时补齐、不重判、`import_concept` 只管打开这五条是作者 2026-12-02 定的；本段其余各条是 concept E 的设计】
- **规矩**：一个导入处一旦打开，它所属 concept 的规则在它上面始终是全的。视图、不带参数的全局实例、用 `import_concept` 打开的带参数的实例都一样。
  例外只有一种：经过一次体内导入做出来的行不到体内实例上（"导入带来什么"里配套的那一条）。
  这一条足以切断所有的环【concept E 的论证，纸面上的】：规则只经视图传时总是从先声明的 concept 到后声明的，走不回来；能往回带的只有块里的 `import_concept`，而一条规则至多经过它一次。
  论证依赖"行进入一张表只有三条路：concept 自己的规则（块里写的，连同包在声明时替 header 假设加的那几条、theory 层写的形状合适的规则）、视图处做的、块里的 `import_concept` 做的"；以后若加第四条路要重新核。
  theory 层写的规则（补全方案 D9 的那几种与 `[concept_intro]`）进的是它那条 concept 前提的 concept 自己的表，与 `lemma (in C)` 一样，不是新的一条传法，论证不变【concept E 的论证，纸面上的】。
  块在 concept 自己的结构变量上导入（补全方案 D7）不记行，也不是一条路。
  写在实例上下文里的 `import_concept` 做出的副本不进任何表，不是一条路。
- **当场补**：concept 的表多了一行时（新 lemma；块里或 `(in C)` 的 `declare`；事后的 `[concept_export]`；theory 层写的、形状合适的规则），在同一条命令里处理到看它的每个导入处。
  在视图处做出的副本、块里打开的体内实例处做出的副本（"导入带来什么"里进表的那些）又是宿主的表里的新行，接着处理到宿主的每个导入处，一层层传下去。
  删除（`[simp del]`、`[rule del]`、`[concept_intro del]`）同样跟到【concept E 定，作者 2026-12-02 交它自决】：
  它在视图处与块里打开的体内实例处也记成宿主的表里的一行（"导入的处理钩子"里"删除要跟到宿主的表"），所以同样一层层传下去，以后的导入处与合并时补齐也读得到它。
- **合并时补齐**：一个 theory 导入了几个互不导入的 theory 时（一个加了规则，一个声明了实例），在它开头把各导入处没处理过的行处理掉（`Theory.at_begin`；stock 的 `Plugin` 是同样的做法）。
  每个导入处沿它记下的路径，处理身份不在它"处理过的行"那个集合里的每一行（下面"记什么"）。这样做出的行又是宿主的表里的新行，像当场补一样一层层传下去，直到不再有新行；
  停得下来的理由同上面切断环的那一条。只处理"一边新增的行"碰上"另一边新增的导入处"是不够的：合并时才做出来的行哪一边都不算新增。
  例：T1 给 monoid 加了 `foo [simp]`，T2 声明了 ring（加法视图 `add`）与它的实例 `M`，T3 导入两者。T3 开头 `foo` 在视图处 `ring.add ?S` 上做出 ring 的一行；这一行还要处理到 `M`，`M` 才有 `myadd` 上的那条副本。
  stock 的 locale 在这里不补（`locale.ML` 里没有合并时的动作）。
  实现时注意（`Pure/context.ML` 440-456）：一种 theory data 只在持有它的 parent 之间合并，只有一个 parent 持有时原样取用。
- **合并 theory 时一个分支上的删除**【Fable agent 代作者定，2026-12-08，作者 02:40:26 UTC「四个边角 run a Fable agent 去决策」；`Q9_synthesis.md` B.7 第二个清单第 4、7 项；决定 `concept_E_probes/merge_corners_2026-12-08/decision.md`】：照现在的做法，不另设规矩。
  一个导入处照行到达它的先后把每行处理一次；合并时补齐与别的调用是同一种调用，删除也在内。Isabelle 合并工具数据（simpset、classical 规则）时取并集还回来的声明，导入不读也不修。
  所以一个分支删了声明（`declare (in m) foo [simp del]`）、另一个分支没删，合并之后：
  - 原规则，与两个分支分开之前就有的导入处上的副本：又有这条声明（Isabelle 的并集）。
  - 只在删了的分支里建的导入处，只在没删的分支里建的导入处（合并时补齐让它经过那条删除行；stock 合并时什么都不做，那里的 registration 仍有），合并之后才建的导入处（重放那条删除行）：都没有。
  - 两个分支对同一原件一增一删时同此：合并后的表按 `imports` 的先后排，合并之后才建的导入处的结果随它；另一分支里建的导入处在两种先后下都没有这条声明。
  - 在合并的 theory 里把删除或声明再写一遍，就对原规则与各处副本都成立。
  - 以上在原型上都测过【`concept_E_import/probe_merge/`，输出 `logs/mp5/`；"再写一遍"测的是声明那一半】。
  合并时不另加提示：只为告诉用户的提示，`Q9_synthesis.md` B.3 第 16 条已排除。
  不采用的改法（理由在那份决定里）：
  - 合并时补齐跳过删除行：一个分支先加后删的新 lemma，另一分支的导入处会留着声明，而两个 parent 与原规则都没有。
  - 合并时补齐里的删除只撤这次补齐自己声明的：要在导入里加一个模式开关，以后建的导入处仍重放删除，给用户的那句话一字不变。
  - 让表像工具数据一样按并集合并：要知道每条删除撤的是哪条添加，`iff` 与 `rule del` 难配，别的包的 attribute 无从知道。
  - 合并时把一个分支的删除再施一遍：concept 的删除就比 Isabelle 自己的删除更经得起合并；比 Isabelle 好的做法应做成通用功能，不放在这个包里。
- **按命题删**【同上，第 5 项】：一处有两条原件的副本是同一个命题时，为其中一条写的删除删掉这个命题的声明，导入不为另一条再声明。Isabelle 对任何两条同命题的定理都是这样；给用户不另写说明。
- **给用户的说明**【同上】：写进用户文档的两句，英文原文：
  - "A deletion written in the context of a concept, such as `declare (in m) foo [simp del]`, in one of two theories that do not import each other is not reliable in a theory that imports both: as with any deletion in Isabelle, the declaration comes back from the other theory, here on the rule and on some of its copies and not on others. Write the deletion again in the importing theory, or the declaration, whichever is wanted; it then holds for the rule and all its copies."
  - "The order in which a tool tries the copies of the rules of a concept is not specified."
- **每行在每个导入处只判一次，不重判**：判为不需要的以后不再判；selector Simpset 以后多了等式、`concept_import_simp` 以后多了规则，已有的副本都不重做。
  后果有两样：等式出现之后才变得需要的副本没有（写 `r[of_concept "P"]` 拿得到它现在的形式）；已经存着的副本停在早先的形式（`of_concept` 取回的是存着的那一条，"`of_concept` 的细节"）。
  它发生在两种写法上：一个实例的等式，左边写的是另一个不相干的实例；同一个 family 里后声明的成员的等式，左边写的是它与先声明的成员共用的那个节点（如 `rewrites "Units int.monoid = …"` 写在后声明的 `int.comm_monoid` 上，
  先声明的 `int.group` 处的副本不跟着变；"selector Simpset"一段讲它对 intro table 的影响时记过同一个例子），成员定义不定义自己的常量都一样。
  后一种的补救是调整声明的先后：把带等式的那个成员声明在用到这个节点的成员之前（B 区的 `CONCEPT_FACT_ENTRY_PLAN.md` 2.5，作者 2026-11-30 批过；声明的先后总是可以调，C 区文件 5.6）。
  `where P = t` 留下来时不导入 `t` 的 concept 及其祖先的行（"副本怎样做"），新实例自己的 `rewrites` 等式因此用不到那几层的规则上，是同一类损失。
- `import_concept` 只管打开：对已经是导入处的实例再写一次，什么都不做。
- 记什么：
  - 体内 fact 登记表：concept 的每一次 note（经它的 target 存下一批 fact 连同声明）记成行，按定理全局形式第一条前提的 concept 归档；视图处做出的副本与块里的 `import_concept` 做出的副本记进宿主的表（"导入带来什么"）。
    不是 concept 自己的规则的行，另记三样：它的原规则；它落在的那个项，照宿主的变量写（视图项 `ring.add ?S`，或体内实例的 `group.sub ?G ?H`）；"经过一次体内导入"的标记（"导入带来什么"里配套的那条规矩靠它）。header 行的标记也在这里。
  - note 怎样到导入【concept E 定，2026-12-05 方案评审的修正；concept A1 同日同意并定的名字；`Concept_Package.Noted`、`block_morphism`、`Concept_Package.header_assumes` 都已在 `contrib/concept`】：
    A 区的 target 的 `notes` 在 `Attrib.global_notes` 之后调 `Hooks` 实例 `Concept_Package.Noted`（像 `Declared`、`Defined`；state 是 `local_theory`），导入登记在上面。
    参数是 `{concept: string, kind: string, facts: Attrib.fact list}`：concept 的名字、kind、这次存下的 fact 连同它们的 attribute source（source 已经过 `block_morphism`，与定理用同样的变量）。
    只对 concept 自己的 target 调（块、`(in C)`、`context C`，三者走同一个 `notes`），实例上下文不调。导入在这里记行、在同一条命令里处理到各导入处、把副本声明在 theory 与块的每一层。
    带 attribute 的 header `assumes` 存在声明里面，不经 `notes`：包把它们多存一份，`Concept_Package.header_assumes: theory -> string -> Attrib.fact list` 交出（source 是全局形式；`7de73f0` 起 attribute 的参数随定理一起导出，其中的结构变量是 schematic 的），导入在 `Declared` 的钩子里读它，与 header 行一起记下。
  - 行的身份【concept E 定，2026-12-03 方案评审的修正；`design_teams_2026-11-22/Q9_synthesis.md` 原有这条规矩】：一次 note 存下时得到一个序号（stock 的 locale 的 notes 也是这样）。header 行与从 `header_assumes` 读到的行都不经 note，由 `Declared` 的钩子记下时同样各得一个序号；
    theory 层写的规则记成的行与它们的删除行（"导入带来什么"里两条"theory 层写的"）也是记下时各得一个序号。
    视图处或块里的 `import_concept` 做出的行，身份是"做出它的那个导入处，加上它来自的那一行的身份"；这两种地方记下的删除行同样（"导入的处理钩子"里"删除要跟到宿主的表"）。导入处按名字认（实例的名字，或宿主加 qualifier，或宿主加路径），所以同一行在互不导入的两个 theory 里各做一遍时身份相同。
    合并 theory 时各张表按身份取并集；同一个身份下两边的定理不同时，留合并时排在前面的那个 theory 的。没有这条规矩，同一行会在合并后成为两行，此后每个导入处做两遍，有名字的副本还会重复绑定。
  - 导入处登记表：每个导入处取了哪些组，每一组是一个 concept 加一个结构项，连同它经哪条路径取到（路径定下副本的结构项 `V t`、键与名字）。
    这是在"副本怎样做"里 `where P = t`、节点等式两处的排除与"判据"里"不重复做"一条之后定下的，按路径记，所以一组的表还空着时也有记录：
    每个打开的导入处一开始就记下它查找链上的各组，连同链上各 concept 已经记下的组（体内实例处不记经过体内实例的组）【原只给送行去 concept 的导入处；concept E 2026-12-07 代码评审之后改成每一处】。
    所以两条命令到达同一组时，不论当时有没有规则，都是先到的那条取着；全局实例自己的导入处原先要等真的取到一行才记，块里先打开而表还空着时，实例上下文里后来的命令就会取到。
    路径记成"读这一组的那一处，与它从哪张表读"，不记做出那一行的导入处【concept E 定，2026-12-06 代码复审的修正】。
    表里一行有效，要它的身份里每一步都合记录：它进这张表走的路径就是这张表的 concept 为它的组记下的那一条，并且它由之做出的那一行在自己的表里也有效，一直追到 concept 自己的规则。
    每一步都在那一行自己的表里、用它自己的变量判，所以一行有效不有效对每个读它的地方都一样【concept E 定，2026-12-06 第二次复审的修正】。
    每一处只读有效的行。所以合并之后留下前面那个 theory 的路径时，另一边进来的行不再有效，由它们再做出的行也不再有效，而读表的各处记的只是表，不会指着一条表已不再送行来的路径。
    这张记录不是每个导入处各一张，是副本去向相同的几处共用一张：一个 concept 的各视图处与它的块里用 `import_concept` 打开的各体内实例处共用一张（它们做出的副本都进这个 concept 的表）；
    在一个实例的实例上下文里用 `import_concept` 打开的各处，与这个实例自己的导入处共用一张（`int.group` 与 `group.sub int.group ?H`，"导入处与触发"）。
    这个实例是体内实例时（`context group.sub`），那一张是记在这个实例名下的一张，不是宿主 concept 的那一张【concept E 定，2026-12-07】：
    宿主 concept 的那一张管的是进宿主的表的副本，实例上下文里做出的副本不进任何表；共用它的话，先在实例上下文里打开、块里后来写 `import_concept sub.opp` 时，块里那一处被挡住，
    它的行进不了 group 的表，这些规则就不随 group 带走（违背"块里写的 `import_concept` 做出的副本随 concept 带走"）。
    【研究：`concept_E_probes/instance_context_import_2026-12-07/report.md`，一个 Opus agent 读代码得来的】
    所以同一组不会经两条路各取一遍：经块里的行与经实例上下文里的命令；经视图带来的行与经块里的路径导入（"判据"里"不重复做"一条的 `add.sub`）。
    合并 theory 时，同一组在两边经不同的路径取到（T1 在 group 的块里写了 `import_concept sub`，T2 在 `context int.group` 里写了 `import_concept sub`）：记录里留合并时排在前面的那个 theory 的路径，以后的行走它；
    另一边已经声明、已经起名的副本照旧留着，像"几条都对得上时取哪一条"里合并的那一条。"只有一份副本、一个名字"说的是一条 theory 链上的先后，管不到这种合并。
    每个导入处处理过的行的身份的集合；每行的副本与已挂的声明；有名字的副本按 fact 记全名。
    因为记录而放过的行另记一个集合，不算处理过：行无效，或它的组归另一条路径，或被查找链上别的 concept 的记录挡住。
    合并 theory 时，处理过的取并集，放过的取交集：只有一边放过的行，在合并后的记录下重判一次。
    一边没有这个导入处，或者有而没有打开，都算它在那一边什么都没放过【concept E 定，2026-12-06 第三次复审的修正】。
    所以合并换了一组的路径时，留下的那条路径上的导入处会把它在另一边放过的行取进来，以后才声明的导入处不缺这些规则【concept E 定，2026-12-06 第二次复审的修正】。
    索引从每张表指到取它的（导入处，路径）。stock 的 locale 对每个 registration 存着它的 morphism、以后的 note 照它补，是同一种做法。
  - 当场补与合并时补齐只沿记下的路径处理新行：一组打开时走了哪条路径，以后的行就走那一条。
    以后才第一次到达一个导入处的路径（按上面的规矩，只有后来在块里写的 `import_concept` 会带来）照"不重复做"一条与这一处已有的组比，再记下。
- theory 层的声明，形状合适的也算：theory 层写的 `declare group.foo [simp]`、`declare group.foo [simp del]` 记成 group 的行，跟到各导入处（"导入带来什么"里"theory 层写的规则"一条）。
  【补全方案 D9 反转了 concept E 2026-12-02 照作者的委托定的"theory 层的声明不导入"（补全方案第 8 节）；当时的理由是钩不住 stock 的 attribute，现在钩在 `Generic_Target.theory_target_notes` 的末尾，不钩 attribute。】
  theory 层写的、形状合适的 `[concept_intro]` 规则另走"导入带来什么"里它自己的那一条，到补全方案 D8 的第二步为止【作者 2026-12-05】；此后也经上面那个钩子成为行【作者 2026-12-12 08:53:11 UTC「要」】。
  形状不合适的 theory 层声明（没有 concept 前提，或有两条以上）仍只改通用的那条。
  `[concept_export]` 同样：theory 层写的 `declare group.foo [concept_export]` 不算数，要写在块里或写 `declare (in group) foo [concept_export]`【concept E 定，作者 2026-12-02 交它自决】。
- 写在块里的命令做出的副本，除了在 theory 层声明，在块的上下文里也声明一次，否则块里接下来的 `simp` 看不到它。
- **补规则时拆 fact 的次数**【concept E 定，作者 2026-12-02 交它自决】：做副本的函数每次调用、每个导入处要先拆一次导入处的 concept fact（"这套做法是一个函数"里每次调用的第 4 步）。
  没有条件的导入处（如 `int.group`）不做这一步，它的 fact 在声明实例时已经拆过并存下；同一条命令里的几行，在一个导入处只拆一次。
- 量（stock locale 作替身，在 cslh19 上；精确的计算在 `concept_E_probes/exact_import_counts_2026-12-02/`）：Padic_Field 连同祖先，170 个 concept，59 个视图处、49 个全局实例导入处。
  声明各 concept 时处理 5,528 行（另有 9,104 行重复的跳过），共 1.0 秒；各全局实例导入处处理 1,838 行，共 0.21 秒。做副本的总量与不补时相同。
  当场补与合并时补各占多少、一条规则要补到几处，只有较早的一次粗算（`concept_E_probes/rejudge_cost_2026-12-01/`）：约一成是当场补，约两成是合并时补；一条带声明的存 fact 命令要补到的导入处中位数 6、最多 67。
  那次粗算把导入处数多了（882 个），这几个数没有照定下的设计重算。同一次粗算里重放 stock 的 `rewrites` 等式，不重判漏 0 条。带参数的导入处在 stock 里没有对应物，没有量到。

**同一个 family 里两个成员的副本**：family 的每个成员，定义不定义自己的常量，都导入它的整条查找链（"导入处与触发""导入带来什么"）。
- 两个成员上祖先的行取在化成同一个来源的项上（`int.group` 上 monoid 的行取在 `group.monoid int.group` 上，selector Simpset 把它化成 `int.monoid`），所以两条副本是同一个命题，后声明的那条被 simplifier 等自己丢掉。
- 两条不同只在一种情形：后声明的成员带着自己的 `rewrites` 等式，它那一处的副本用上了这些等式（"用哪些 `rewrites` 等式"）；先声明的成员处的副本不变（"保持最新"里不重判的后果）。

**副本声明在哪**：见上面"副本的登记"。不起名的副本声明在 theory 层，import 它的 theory 自然继承；有名字的副本的名字见 C 区文件 5.6。

**依据**（三轮调查与四个实测点，报告在 `concept_unary_hol_algebra_import_study/` 下的 `equiv_dedup/`、`equiv_dedup_afp/`、`weaker_premise/`、`copy_usage/`，合成见 `ai-artifacts/concept_function_installation_study.md`）：
- 已定去重规则下全装的倍率：HOL-Algebra ×1.107（副本 268）；JNF ×7.77（P4）/ ×6.70（H2）；Padic_Field ×4.85（副本 5,839，`cring_coord_rings` +2,262、`padic_fields` +2,082）。Padic_Field 的 11 个 theory 自身引入 3,355 条具名 fact，副本是它的 1.74 倍。
- 副本的使用：被证明按名字引用过的只有 2%（Padic）到 14%（HOL-Algebra），同批 locale 自有 lemma 为 72% 到 78%；带 simp 等属性的副本另计（HOL-Algebra 56、JNF 134、Padic 416 条），其隐式使用文本量不出。
- 有价值的副本全来自不带参数的实例（`add`、`units_of`、`Qp`、`vec_space`）；带参数的（`sub`、`prod`、`mat n`，Padic 的 `Res`、`F?`）零使用或极少；JNF 的 `matrix_ring`、`matrix_vs` 与 HOL-Algebra 的 `subalgebra` 根本没有任何上下文进入过。这是把导入交给用户显式决定的直接依据。
- 公理级定律的副本几乎不被引用（三个数据集合计 4 次）；被用的是闭包事实、导出常量上的事实，以及换了具体结构后仍是新信息的专门引理（线性代数的 `span_*`、ℤₚ 的引理、多项式求值）。
- 这些数字是旧设计下量的（每条过了 F1、F2 的 lemma 都得到有名字的副本，去重后计数）。2026-11-22 的新设计据它们而改：不带参数的实例与视图自动导入，带参数的由用户决定；默认只导带 `simp`、`iff`、`intro`、`elim`、`dest`、`[concept_intro]` 声明的规则，不起名。新设计下的量还没有量过。
  上面第三条末尾那句"这是把导入交给用户显式决定的直接依据"是旧设计下的结论；新设计只对带参数的实例保留它。

**`rewrites` 子句**【已定，作者 2026-11-10】：`concept_instance int: group where … rewrites inv_eq [simp]: "m_inv int.group = uminus"`，和 `assumes name [attr]: "…"` 一样可带 binding 名和 attribute，两者都可省（每条等式一律登记为 simp、全部等式另绑成一个 fact `rewrites`，见本段后面的两条）。绑定名按 5.6：全局 `int.group.inv_eq`，体内 `C.x.inv_eq`。左边是 parent 的导出常量作用在本实例上（`m_inv`、`Units`、`order`），右边是用户要的具体形式；作为证明义务（`group int.group` 作为子目标的前提交到用户手里，见下一段；典型地用 `inv_equality` 加 selector 规则证），证完无论挂不挂 attribute 都进 E，于是左边只含该常量的规则（`inv_inv`）在这个实例上的副本也被改写、通过判据。等式可带前提（`x ∈ Units ⟹ inv⇘units⇙ x = inv x`，调查表明导出常量的等式几乎都是条件的），条件由副本自身的前提消去，消不掉留作前提。带参数的实例同样可写，义务在 `if` 之下证。视图 parent 没有 `rewrites`【已定】。**没有事后追加**【已定，作者 2026-11-10 确认】：已装的拷贝不可变、同名 fact 不能再声明，事后证出的等式只是普通 lemma，不回溯；与 stock `interpretation … rewrites` 必须一次给全的约束相同（`locale.ML:613-622`）。
【本段原句有两处照现行设计读：(1) "条件由副本自身的前提消去，消不掉留作前提"的后半句读作"消不掉就不改写，项保持原样"（"副本怎样做"）；(2) "证完…都进 E"指等式加进 selector Simpset（"selector Simpset"最后一条）。】

- **每条 `rewrites` 等式一律登记为 simp**【已定，作者 2026-11-20】：不管用户写没写 attribute。
  - 来历：主计划 5.1、5.2、第 9 节一直写"把 `rewrites` 等式登记为 simp"，而本段此前写"不写 attribute 就什么都不挂"，两处矛盾（C 区评审 C15 指出）；作者定为前者。
  - 【已定，作者 2026-11-21】用户写的 `[simp]` 多余但照收；别的 attribute 照常可写。
- **一个实例的全部 `rewrites` 等式另绑成一个 fact，名字是 `rewrites`**【已定，作者 2026-11-20】。
  - "全部等式合成一个 fact"是 concept E 对作者"给它们一个 name binding"的读法；作者在这个读法下选了名字 `rewrites`。
  - 前缀与单条等式的绑定名相同（5.6）：全局 `int.group.rewrites`，体内 `C.x.rewrites`（如 `group.sub.rewrites`）。
  - 等式按书写顺序排成一个列表；没起名的单条用 `int.group.rewrites(2)` 引用。
  - 用处：用户要关掉这些 simp 规则时有名字可写（`simp del: int.group.rewrites`）；Sledgehammer 交证明文本时每条 fact 都要有写得出的名字。
  - 用户给单条等式起的名字照旧，两个名字并存（这一句是写这一条的会话的读法，作者选名字时没有单独说）。
  - `rewrites` 是 Isabelle 外层语法的关键字，但能作 fact 名。实测（会话 concept E 2026-11-20 在 stock Isabelle2026 的 HOL 会话上测的，探针 `ai-artifacts/concept_A_prototype/Rewrites_Name_Probe.thy`，不提交）：
    - 写全名不用引号：`thm L.rewrites`、`thm L.rewrites(1)`、`simp del: L.rewrites`、`using L.rewrites` 通过，在 locale 的块里与块外各测过（`using L.rewrites` 只在块里测过）。
    - 只写短名要加引号：`thm "rewrites"`、`simp del: "rewrites"`、`using "rewrites"`、`lemmas "rewrites" = a` 通过。
    - 短名不加引号的五种写法都报错：`thm rewrites`（theory 层与 `context L` 里各一次）、`lemmas rewrites = refl`、`using rewrites` 报 `Outer syntax error: name expected, but keyword rewrites was found`；`apply (simp del: rewrites)` 报 `Bad arguments for method "HOL.simp": rewrites`。
    - 所以在 `context int.group begin … end` 里只写短名时要加引号。这个代价向作者讲过，作者仍选了这个名字。
    - 从 ML 用 `Binding.name "rewrites"` 绑定没有问题。
    - Sledgehammer 印 fact 名时遇到关键字会加引号（`HOL/Tools/Sledgehammer/sledgehammer_fact.ML:72`，读源码的结论，没有实测）。
  - 【已定，作者 2026-11-21】`rewrites` 成为实例名字空间里的保留名：用户给等式或 `if` 子句起同名时在声明处报错；没写 `rewrites` 子句的实例不绑这个名字。
    - 因为 `rewrites` 是关键字，用户只有加了引号才写得出这个名字（`rewrites "rewrites": "…"`、`if "rewrites": "…"`），所以这个错只在用户特意加引号时出现（由上面的实测推出，这两种写法本身没有测）。
    - 文案两句都已批【作者 2026-11-21】，逐字在 10.1：`if` 子句起这个名字时，用 A 区文件 10.1 已批的保留名那一句、换成这个名字（同 `implications` 的做法）；等式起这个名字时，结尾换成 "the name of a rewrite equation"。

**`rewrites` 的义务以实例自己的 fact 为前提**【已定，作者 2026-11-18「很好，赞同 `group int.group ⟹ m_inv int.group = uminus` 这种方案」，C 区评审 C5】。
- 每条 `rewrites` 等式作成一个子目标"实例的 concept fact ⟹ 等式"，例如 `group int.group ⟹ m_inv int.group = uminus`。带参数的实例在已固定 `for` 变量、已假设宿主 fact 与各条 `if` 子句的上下文里，例如 `group (group.sub \<S> H) ⟹ 等式`。
- 两个阶段（5.1）不碰这些子目标，它们排在公理和祖先实例的 `if` 条件之后交给用户。
- 用户证它时，实例的 fact 就是子目标的前提：`concept_fact` 与 simp 都用得上 `⟹` 左边的前提（7.1），结构化证明里用 `assume` 引入。
- 全部证完后，命令用证得的实例 fact 消去这个前提。存下来、进 E、挂用户所写 attribute 的等式不带前提，和此前一样。
  这里消去的是"实例的 concept fact"那条前提。带条件的实例存下的等式前面另有一条 `concept t`（`t` 是实例的结构项，参数成 schematic），用户自己写的前提跟在后面；`t` 的隐藏字段是 `True` 时没有这一条。
  例：`concept (group.sub ?G ?H) ⟹ monoid.Units (group.sub ?G ?H) = ?H`；`int.group` 的等式没有前提。【concept C 2026-11-22 照作者的授权定，说还要给作者过目；C 区文件 11.2 的 C15，以那里为准】
- 原因：自 2026-11-14 定了两个阶段，实例的 fact 一开始就被 construction rule 拆成公理；用户证等式时它不是子目标、不是假设，证明结束前也没有这条定理，`concept_fact` 也推不出（intro table 里还没有这个实例的规则）。
- stock 的做法用不上：`interpretation … rewrites` 把 locale 的谓词整条和等式并列交给用户（`Pure/Isar/element.ML:302-312`），用户在结构化证明里先 `show` 谓词、再在证等式时引用它；apply 风格下 `unfold_locales` 之后等式是独立的子目标，拿不到谓词。我们的命令已经替用户拆了谓词，局面同后者。
  实测（探针 `ai-artifacts/concept_unary_C_probes/Interpretation_Rewrites_Probe.thy`，stock HOL，不提交）：命令之后的目标是 `mygroup (+) 0 uminus &&& mygroup.m_inv (+) 0 = uminus`；先 `show` 谓词再用它证等式通过；`apply unfold_locales` 之后是五条公理加一条不带前提的等式。
- 评审否掉的两种：把实例的 fact 作整个证明上下文的假设（公理子目标也能用它，等于拿结论证结论）；证完公理后再开第二段证明（一条命令的证明结束后不能再开，同 5.1"命令只交证明目标"）。
- 同一种形状已见于 5.6：还没证的"祖先实例成立"留作子目标的 `⟹` 前提（作者 2026-11-17）。

**成本**（JNF 的 build database 实测 stock）：每条约 0.4 毫秒，1,273 条的 sublocale 0.54 秒；JNF 的 19 条 sublocale 与 interpretation 命令里被 build database 记录的 7 条（≥ 0.1 秒）合计 3.62 秒，其余 12 条各不足 0.1 秒；我们每条多一次 Net 查询，量级相同。本机重测：HOL-Algebra 全部三种去重 24 秒内跑完，JNF 和 Padic_Field 各 44 到 49 秒、峰值 3 GB。

## 10. 用户可见文案（本文件只收 E 区的）

### 10.1 已定

对所有文案都适用的两条规则（例句里印出的类型、句末不带句号）在 `CONCEPT_PLAN_INDEX.md` 第 10 节。

保留名 `rewrites` 被用户拿来起名（5.3）【已定，作者 2026-11-21 逐字批准下面两句】。

`if` 子句叫 `rewrites`：沿用 A 区文件 10.1 已批的保留名那一句，换成这个名字。

```
The name "rewrites" is reserved and cannot be used as the name of an assumption
```

`rewrites` 子句里的等式叫 `rewrites`：

```
The name "rewrites" is reserved and cannot be used as the name of a rewrite equation
```

`import_concept` 的语法错误：格式是 A 区文件 10.1 已批的"Bad syntax 加一行正确写法的例子"，那里写明 `import_concept` 用同样的格式、例子由会话拟；下面的例子是 concept E 拟的。`⌂` 指向解析失败的那个词。

```
Bad syntax⌂. The correct syntax of import_concept is:
  import_concept sub
```

`import_concept` 的另两种报错【已定，作者 2026-12-06 05:46:54 UTC 逐字批准：「批准 Unknown instance "foo"⌂」「批准 import_concept⌂ cannot be used inside the locale "foo"」】。

参数不是一个实例的名字：theory 层写的不是全局实例；块里的路径走不通，或最后一段不是体内实例（视图也在内）。引号里是用户写的整条路径，`⌂` 指向它的最后一段。

```
Unknown instance "foo"⌂
```

命令写在不该写的地方（locale、class、不带名字的上下文里）。`import_concept` 能写的地方与 `concept_instance` 相同（theory 层与 concept 的块，都接受 `(in C)`），另加实例上下文（5.3"导入处与触发"）；
句子是 C 区文件 10.1 已批的那几句换了命令名，判断与报错共用 C 区的函数 `Concept_Instance.host_of`，命令名是它的参数。实例上下文里不报 `cannot be used inside the context of the instance`。

```
import_concept⌂ cannot be used inside the locale "foo"
```

`use_concept` 的语法错误【已定，作者 2026-12-03 08:30:50 UTC 逐字批准：「批准此文案」】。作者定过 concept 命令自己的语法错一律报 `Bad syntax` 并给出正确写法的例子（A 区文件 10.1）。
一个前缀后面跟了几条命题（`use_concept K: "P1" "P2"`，作者 2026-12-03 定了要报错）也报这一句，`⌂` 指向前缀后面的第二条命题；别的语法错指向解析失败的那个词。
它不是为提醒用户另加的检查：不报错的话几条命题的有名字的副本会抢同一个名字 `K.名字`。

```
Bad syntax⌂. The correct syntax of use_concept is:
  use_concept "group (G.sub H)"
  use_concept K: "group (G.sub H)"
  use_concept K1: "group (G.sub H)" and K2: "group (G.sub J)"
Every name is followed by exactly one proposition
```

concept 的块与实例上下文之外写 `r[of_concept _]` 或 `r[of_concept]`（5.3"导入处与触发"）【已定，作者 2026-12-03 08:39:36 UTC 逐字批准：「批准」】。两种写法报同一句，`⌂` 指向这个 attribute 的名字（没有参数可指）。
句式仿 C 区文件 10.1 已批的 `concept_instance⌂ cannot be used inside the context of the instance "group.normal"`。

```
of_concept⌂ can be used without a proposition only inside a concept or inside the context of an instance
```

`r[of_concept "P"]` 的规则填不上【已定，作者 2026-12-06 03:10:53 UTC 在 concept A1 的会话里批：对第一句「赞同」，第二句是他自己给的（「建议：…」）；concept E 在它的转录里核过。
全文、说明与 xOF 的那一句在 A 区文件 10.1，以那里为准；报错由 A 区包里的一个函数出，xOF 的钩子与 `of_concept` 共用】。
第一句：证出的 fact 的 concept 既不是规则第一条 concept 前提的 concept、也不是它的后代；印用户写的项，`⌂` 指它。第二句：规则根本没有 concept 前提；印规则在 `of_concept` 作用时的陈述，不印规则名，没有 `⌂`。

```
"group G"⌂ cannot fill the rule's first concept premise, which needs a fact of "ring" or of a descendant of it
```

```
The rule "?t = ?t" has no concept premise at all
```

导入往副本上挂声明时出了错，在 Isabelle 原有的错误下面接一行，说明当时在把哪条规则导入到哪一处【已定，作者 2026-12-08：12:49:00 UTC「加这句容易实现吗？如果容易的话，我赞同」（concept E 核过容易，做法见下），12:49:15 UTC「这四句文案我批准」；
合并 theory 开头也用同一句，是作者 12:49:29 UTC 交 concept E 自决（「交给你自决了」）、concept E 定的】。
不加检查，也不加报错，仿 stock locale 激活出错时接的那一行 `The above error(s) occurred while activating facts of locale instance`（`locale.ML:455-458`）。
凡是导入往副本上挂声明时出的错都接这一行：声明实例、`concept` 命令（视图）、concept 上下文里的 note、`import_concept`、带名字的 `use_concept`、合并 theory 开头的补齐。
实际会出这种错的只有照字面挂的声明（标了 `[concept_export]` 的 lemma，5.3"导入带来什么"）；自动导入时处理函数不挂会出错的副本（如没有前提的 `[dest]` 副本）。

导入处是实例：

```
The above error occurred while importing the rule "group.m_closed"⌂ into the instance "int.group"⌂
```

导入处是视图（用户看到的文字只说 component，A 区文件 10.1 `The component ord: "'a order" of concept "og" …`）：

```
The above error occurred while importing the rule "group.m_closed"⌂ into the component add: "'a group"⌂ of concept "ring"
```

导入处是证明里 `use_concept K: "group (G.sub H)"` 的那条 fact：

```
The above error occurred while importing the rule "group.m_closed"⌂ into the fact "group (G.sub H)"⌂
```

一次交给处理函数的声明里有几条规则时（`[concept_intro]` 的声明是攒在一起交的）用复数，名字之间用逗号：

```
The above error occurred while importing the rules "group.m_closed"⌂, "group.inv_closed"⌂ into the instance "int.group"⌂
```

- 规则印原件的全名；视图上做出的行也印原件的名字；没有名字的规则印它的陈述，照上面已批的 `The rule "?t = ?t" has no concept premise at all`。
- `⌂`：规则名后面的指那条 lemma 的名字；实例后面的指它的 `concept_instance`；component 后面的指 `concept` 命令里的这个 component；fact 后面的指 `use_concept` 里写的命题。
- `error` 用单数：每次只接住一个错误。
- 合并 theory 开头的错误也是这一句，不另说在哪个 theory，也不说规则与导入处各来自哪个 theory：错误本来就报在那个 theory 的头上，两个 `⌂` 指得到规则与导入处各在哪里。
  theory 开头报的错用户看得见：批量构建的日志与 PIDE 里都报在那个 theory 的 `theory` 头上，下面接的这一行也在（11.5"要做的测量"里实验 X3 一条）。
- 做法：`apply_steps` 拿到每一步时也拿到它的导入处，出错时照 stock 用 `cat_error` 接上这一行；
  规则名取副本的 name hint（做副本时已从原件抄来）；位置从名字空间查（实例与视图都是常量，规则是 fact），证明里的位置由 `use_concept` 传进来。不存新的数据，处理函数的接口不动。
  体内实例的导入处名字不是它的常量：按印出的名字（存有名字副本时用的那条路径）经 `Concept_Instance.instance_named` 找到常量与位置。
- 现状：已提交，`contrib/concept` `80b0a47`（2026-12-09，作者「可以提交并推送」；连同 5.3 的 `copy_at`），在 concept B1 第 3 件 `0853c4d` 之上；`apply_steps` 的注释两边的话都留着。
  在 cslh19 上 concept 的私有树里测过（2026-12-08，`concept_E_import/probe_err/`，日志 `logs/build_er2.log`、`build_er3.log`）：实例、视图、体内实例、`use_concept K:` 的 fact、合并 theory 开头五种都报出上面的句子与位置；`Concept_Import_Test` 照旧通过（`er4`）。
  合并之外的四种已写进 `tests/Import/Import_Test.thy`（"The line under an error of a declaration on a copy"一节，2026-12-09 在 `0853c4d` 上通过）；合并那一种要另开 theory 文件，没有进仓库的测试。
  复数那一句没有造出来：只有 `[concept_intro]` 把几条规则攒在一次里交，它那条路造不出错误。

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1965–1968 行 -->
### 10.2 待提

"同一实例 `import_concept` 两次"不报错：对已经是导入处的实例再写一次什么都不做（5.3"保持最新"）。

`import_concept` 的两种报错（参数不是实例的名字；命令写在不该写的地方）：已批，在 10.1。

`of_concept` 的报错（5.3"`of_concept` 的细节"）。参数定成 concept fact 的项、xOF 与它完全一样之后（作者 2026-11-23），E 区自己没有要报批的文案；各种情形的归属：
- 证 `P` 那一步的报错（完全证不出；到了上限而一个方案都没找到；`P` 的结论不是 concept fact）与收集别的方案被打断时的 warning：
  都由 B 区的入口 `prove_proposition` 出，与 `[[concept_fact "P"]]` 相同，情形与文案以 B 区文件 7.1 与 10.1 为准（上限现在是目标数的上限，原来的 Config 选项已删除）。证到只剩条件时不报错（5.3"`of_concept` 的细节"第 1 步）。
- 规则的第一条 concept 前提用这条 fact 填不上（规则的 concept 不是这条 fact 的 concept 或它的祖先；或者 `r` 根本没有 concept 前提）：文案已批，在 10.1 与 A 区文件 10.1。
  谁在什么情形报【concept A1 与 concept E 2026-12-05、12-06 商定】：前提与 fact 都是谓词为常量的 concept fact、而 fact 的 concept 既不是前提的 concept 也不是它的后代时，
  登记在 `Concept.Fill_Premise` 上的函数报 xOF 的那一句；其余情形（前提的谓词是变量、前提不是 concept fact、fact 带前提等）它不报，照 `OF` 原样填、报错也照 `OF` 的。
  `r[of_concept "P"]` 只在同一个条件下报它的那一句，其余填不上的情形与 xOF 一样交给 `OF`：填前提的那一步在别的情形也交 `NONE`
  （两个 concept 有关系但结构项对不上，如 `field F` 对 `ring (ring.sub ?R ?S)`；证出来的 fact 带条件），那时说"concept 不对"是假的。规则没有 concept 前提时报 10.1 的第二句。
  这里的"后代"只沿 major parent 往下数（隔几代、refinement 都算），带名字的 parent 不算：`ordered_group G` 填不进 `order ?S`，这种情形照样报那一句
  【已定，作者 2026-12-06 03:13:34 UTC 在 concept A1 的会话里：「同意」；concept E 在它的转录里核过】。
  `⌂` 要的位置：`Concept.Fill_Premise` 的参数多一项 `pos: Position.T`，xOF 把每条 fact 写的位置带进来（concept A1 来做）。
- concept 的块与实例上下文之外写 `r[of_concept _]` 或 `r[of_concept]` 的报错：已批，在 10.1。

这几种都是 attribute 交不出定理的情形，不是为提醒用户另加的检查。

补全方案带来的两处新文案（它第 9 节：新的用户可见文字要逐字批），开工时拟稿报批：
- 块在 concept 自己的结构变量上导入时某一步失败，报错下面接的那一行（5.3"块在 concept 自己的结构变量上导入"）。原型里 concept B1 写的是 `into concept "ghom" itself`，不在 10.1 已批的文案里。
  草稿（代码里先照它写，`⌂` 指 concept 的声明）：`The above error occurred while importing the rule "ghom.b1"⌂ into concept "ghom"⌂ itself`。
- 给用户的删除说明（5.3"保持最新"里"给用户的说明"第一句）要改成也讲 theory 层写的 `[simp del]`：补全方案 D9 之后，theory 层的删除也跟到副本。
  那一句的英文还没有逐字批过（作者 2026-12-08 交 Fable agent 定的是加这句说明），拟稿时整句一起报批。

## 11. 待定问题（本文件只收 E 区的）

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 1975–2010 行 -->
### 11.1 测算依据（数字是全装时的上界；2026-11-11 起视图 parent 重新自动导入，视图那部分会实际发生，体内实例与全局实例仍由 `import_concept` 决定；按已定去重规则的重测与副本使用率见 5.3）

（2026-11-22 注：本节的数字与说法都是旧设计下的，那时每条过了 F1、F2 的 lemma 都得到一个有名字的副本，全局实例也要写 `import_concept`。新设计据这些数字而改，见 5.3 开头；新设计下的量还没有量过。）

需要导入的情形：parent 规则的匹配位置落在被映射字段上且反向使用（如 `order.le_carrier` 反向用于 `x ∈ S.carrier`），或 blast 这类纯语法匹配工具遇到被映射字段在前提里。顾虑曾是 O(N²) 爆炸、重现 locale 的 scalability 问题；下面的测算表明三条规则（恒等视图作 assumption、F2、去重）齐全时全库 ×1.1；缺 F2 为 ×1.3，缺去重 ×1.4，缺 assumption 规则 ×1.7（去重后），全库都不算爆炸，但个别 locale 在缺某条时很高（缺 assumption 规则时 `noetherian_domain` 自有 3 条、+237）。

HOL-Algebra 全库测算结果（Opus agent 在本机已有的 HOL-Algebra heap `~/.isabelle/Isabelle2026-light_locale-stock/heaps/…` 上用 Isabelle/ML 实测 90 个 locale 的 fact 与 154 条依赖边；脚本、数据与报告在 `ai-artifacts/concept_unary_hol_algebra_import_study/`，报告 `REPORT.md`）：

| 策略 | 全库登记的 fact | 倍率（对 P0） | 最坏 locale |
|---|---|---|---|
| P0 我们的现状（不自动导入） | 2,444 | 1.0 | |
| P1 自动导入全部带映射的视图（含恒等映射的 diamond 和事后 sublocale） | 76,359 | 31.2（attributed 53.3） | `field` 自有 56 → 22,187（×396）；`euclidean_domain` ×9,157 |
| P1 去重（同一 (locale, instance) 只复制一次） | 6,409 | 2.6 | `field` 126 |
| P1 只对真正的投影视图（`add_monoid R`、`mult_of R`、`rewrites`）导入 | 5,203 | 2.1 | 链深最多 2 |
| 同上再去重 | 3,268 | 1.3 | |
| P2 stock locale 实际激活量 | 71,247 | 29.2 | |

爆炸的来源：P1 多出的 73,915 份复制里 96% 经过**恒等映射**的视图（diamond 如 `cring = ring + comm_monoid R`、事后 `sublocale ring ⊆ semiring`），95% 是同一 (locale, instance) 沿多条路径的重复；`monoid` 的 112 条 fact 沿 99 条路径到达 `field`。真正的投影视图最深只有 2 层。

由此的观察（后已定，见 3.2）：parent 的 record 类型就在子 concept 的 major chain 上且映射恒等时（refinement 的 diamond，`comm_monoid` 对 `cring`），不做视图，`comm_monoid \<S>` 直接作为 assumption、零复制；这一条消掉 96% 的来源。
（拆分时加的指路：这里的"不做视图"2026-11-11 被作者改掉，带 qualifier 的 parent 一律是视图，见 A 区文件 3.2；"作为 assumption、零复制"现在由 2.1 的 `assumes cm: "comm_monoid \<S>"` 写法表达。）

作者给的两个定义：**倍率** = concept（locale）名下登记的全部 fact 数 / 用户在其下直接写的 fact 数；**自有** = 用户直接在其下陈述的 fact（`lemma (in L)`、`context L` 里的 lemma、header 的 assumes）。自有为 0 的 locale（JNF 的 `matrix_ring`，body 只有一条带 `rewrites` 的 sublocale）倍率无定义，看绝对导入量。

作者随后提出的策略（记 P3）：对带非空 `where` 的 parent 做 functional import，结果绑定到全局空间（`ordered_group.ord.le_carrier: ordered_group ?S ⟹ ?S.ord.le ?x ?y ⟹ ?x ∈ ?S.carrier`），并过滤：只导入有名字的或带 declaration 的，且**匹配位置**（HHF 结论；结论是裸 schematic 变量时改看被消耗的前提：`consumes n` 的前 n 条，否则第一条）含被映射字段的。测算（`REPORT_P3.md`，P0 = 2,494 单位含 50 条带 attribute 的无名 declare）：

| 恒等映射的 diamond 如何处理 | 建模 | 每路径计数 | 按 (来源, fact, instance) 去重 | 最坏 |
|---|---|---|---|---|
| 当视图（全部字段被映射） | 设计建模 A | ×11.0（attributed ×24.9） | ×1.7 | `field` +7,149 |
| 当视图 | 字面建模 B | ×14.4 | ×1.9 | `field` +9,979 |
| 当对 `\<S>` 的 assumption（零复制） | A | ×1.4（attributed ×1.9） | ×1.1 | `field` +442，去重后 +2 |
| 当 assumption | B | ×1.5 | ×1.2 | 同上 |

过滤通过率：`add_monoid` 类视图在设计建模下 24%（monoid 自有 fact 只有 20.5%、group 24.2% 在匹配位置提到 carrier）；`mult_of` 类 51%；`field ← euclidean_domain` 55%；恒等映射视图 56% 到 59%。结论：过滤本身把 ×31 压到 ×11；决定性的仍是恒等映射的 diamond 不做视图；两者加去重后全库 ×1.1。

AFP 全库（静态分析，`REPORT_AFP.md`；精确的 AFP-ALL-4 heap 链需 27.6 GB 内存，未加载）。两种建模：按原定规则（P4）去重后 ×3.16，最坏 `dagger_monoidal_category` 自有 9 条、+7,086；按变体 H2（带 qualifier 的散参数 parent 当作独立子对象、不导入）去重后 ×2.04（attributed ×2.79），每路径 ×2.52，最坏 `cring_coord_rings`（Padic_Field）+2,121（自有 240）、`padic_fields` +2,063（自有 1,212）、范畴论 `is_cat_obj_prod_2` ×80；映射链最深 10；实例侧 3,446 个 interpretation 共装 183,928 条，最大 1,090 条。**H2 是否采纳的问题已撤回**（11.2）。误差：±7% 来自两个实测对照（HOL-Algebra 去重复制 +4.5%，JNF −6.7%），只针对去重后的复制数；之后第三个对照 Padic_Field 为 +3.7% 与 +8.1%，后者在 ±7% 之外；不去重的复制偏差 +12% 到 +27%；主导 AFP 数字的范畴论 entry 没有任何对照。这些最坏项多数是"对构造出来的结构（`UP Q⇩p`、`Fun⇘n⇙ R`、`ring_mat`）做 interpretation"，在本设计里属实例侧；是否全部如此、要不要据此重算 locale 侧倍率的问题已撤回（11.2）。Jordan_Normal_Form 实测 ×8.25（按 P4，不是 H2）中 `matrix_ring`（自有 0）占 967 / 1,458。

Padic_Field 在 cslh19 上 build（6 分 43 秒，峰值 28 GB）后实测（`REPORT_PADIC.md`）：`cring_coord_rings` 2,436 对静态 2,525（+3.7%），`padic_fields` 2,198 对 2,376（+8.1%）。口径：这两组是 heap 的合并世界（全部祖先 theory 合成一个），上面 AFP 全库的 +2,121、+2,063 按 import 关系限制了可见性，两种口径相差 1.15 到 1.19 倍。

### 11.2 已问、作者未答

A 区文件 11.5"自实现表示定稿后回写"一条里有 5.3 的一处：case 分解里"因 `hide_const` 自动排除"的理由要改为"concept 类型从不登记到 Ctr_Sugar"。（2026-12-12 定不做 case 分解之后，5.3 不再有这一处；A 区那一条随之没有要回写的。）

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2043–2044 行 -->
- diamond 的 `Theory.at_begin` 补齐（5.3）：已定，做【作者 2026-12-02】；写在 5.3"保持最新"的"合并时补齐"。
- AFP 测算的 H2 建模变体是否采纳；"构造结构的 interpretation 算实例侧"是否成立、要不要据此重算（11.1）：
  两问都撤回【已定，作者 2026-12-07 07:08:27 UTC「按你建议来」；撤回是 concept E 的建议】。
  - 11.1 的测算量的是 2026-11-22 之前的设计（每条过了 F1、F2 的 lemma 都得到有名字的副本）；它要支持的决定作者 2026-11-22 已经做了，两问答不答都不改变现行设计。
  - H2 说的情形（locale 把第二个结构写成散的参数，它其实是一个字段没有被映射的子对象）在现行设计下由判据回答：
    改写不改变规则用来匹配的那一部分，就没有副本（5.3"判据"）。这一句是 concept E 照判据推的，没有专门的测试。
  - 对构造出来的结构做的 interpretation 在现行设计里是带参数的实例，不自动导入，用户写 `import_concept` 才导入（5.3"导入处与触发"）。
  - 11.1 的数字留作记录，不再作依据；现在的依据是 2026-12-02 的十份语料与 concept 真代码上的测量（"要做的测量"）。作者要 AFP 全库在现行设计下的数时，另做一份测算。

### 11.5 未讨论

<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2219–2219 行 -->
- 体内写的 `import_concept` 做出的副本算不算这个 concept 的一部分、随它被导入到别处：已定，算，带【作者 2026-12-02】；写在 5.3"导入带来什么"。
<!-- 冻结主计划 CONCEPT_UNARY_PLAN.md 第 2261–2261 行 -->
- 视图自动导入带不带 parent 经它自己的视图得来的规则：已定，带【作者 2026-11-22】；做法是视图处的副本记进宿主的表【作者 2026-12-01】，写在 5.3"导入带来什么"。

**还要 concept A1 与 concept E 一起定的**
- xOF 在 Pure 里的两个钩子 `Concept.Fill_Premise` 与 `Concept.Copy_Rule`，形状 2026-12-09 定（5.3"这套做法是一个函数"里"xOF 怎样分两步填"）。
  已提交（2026-12-09）：Pure 的钩子在 isabelle-patched `857088e`，xOF 与 `Copy_Rule` 的登记（`concept_import.ML` 末尾，concept E 过目）在 `contrib/concept` `eec2535`，都是 concept A1 的；它通知 Minilang Upgrading、改公共文件。
  E 区的部分（导出 `copy_at`、查登记表的那道判断、hyps 与 `consumes` 两处）在 `contrib/concept` `80b0a47`（测试在 `Import_Test.thy` 的 "copy_at" 一节；原型上去掉任一处，对应的检查就失败）。
- 讨论小组的材料在 `concept_E_probes/design_teams_2026-11-22/`（`Q1` 至 `Q10`）与 `concept_E_probes/import_at_extraction_2026-12-02/`。

**第一版不做的，与它要等的**【concept E 定，2026-12-05 方案评审的修正】

第一版不做的；补上时不改别的步：
- theory 层写的窄形状 `[concept_intro]` 规则成为行：用到 concept B1 的钩子（`9910f97`）与 concept A1 的 `Concept_Package.storing_target_facts`（`00ec74c`）。
  原型 2026-12-07 接上了：导入在钩子上登记一个函数（`intro_rule_changed`），别处不变。
  删除时用表里同一个命题（照 `rule_prop` 比）的那一行的规则做删除行（只在 concept 自己的行里找，不在导入处做出的行里找），副本的键才对得上；包存 target 的 fact 时原样交回。
  `rule_prop` 是 B 区的函数；concept B1 2026-12-07 同意从 `Concept_Reasoner` 导出，放进 `contrib/concept` 的候选已改用它，原型 `import/` 里仍是照抄的一份（2026-12-07 代码评审 BC6）。
  测试 `concept_E_import/import/Intro_Rows_Test.thy` 16 项都过（运行 `rf7`；代码评审之后加了换变量名的删除、theory 层删块里的规则、钩子嵌在补齐里的情形）：形状合适的成为行、已有与以后的导入处有副本、`!` 的副本是 `Safe_By_User`、
  不合形状的两种不成为行、块里的规则只记一行、删除成为行并删掉各处的副本、删除之后声明的实例没有这条副本。
  它随 `7328b05` 进了 `contrib/concept`（`concept_import.ML` 的 `intro_rule_changed`），随补全方案 D8 的第二步拿掉，这种规则改经 D9 的钩子成为行（5.3"导入带来什么"）。
- item rule 带来的变化：留给 E 区的三件查过，导入不用改（下面"随别的设计要改"第一条）；照常调 `add_system_entries`。
- D 区的两处（`use_concept` 命题上的 notation 标记；块里对不带参数的体内实例写 `import_concept` 时把它的符号条目并进 notation table）：
  D 区的 `concept_notation.ML` 在 `contrib/concept` 里（原型，`e73dc90`），`Concept.thy` 还不加载它；这两处先空着、什么都不做，它被加载之后再接上。
- 并行做副本：候选，原型上量过再定（下面"要做的测量"）。判之前的预检不做（5.3"判据"，补全方案 2.1 第 70 项）。
- 预先存带变量的副本：第一版不做，带变量存着、代入具体值的形式也不做；重用证明里做过的副本（缓存）作者 2026-12-06 定先不做、方案留着，2026-12-07 定本轮开发不做；
  他定只做"只在需要时才拆 fact"，专题文件的评审通过之后开工（复审 2026-12-06 判照改后通过，改过的几处又经核对，判照改后通过，已照改）。两项都在专题文件 `CONCEPT_E_COPY_REUSE_PLAN.md`（5.3"证明里的导入"）。
  只在需要时才拆 fact 已在原型里做好、测过（2026-12-06），随 `7328b05` 进了 `contrib/concept`；测试与量出的数在专题文件第 4、7 节。
- `of_concept` 查导入处存着的副本那一步（"`of_concept` 的细节"第 2 步）原型 2026-12-07 改快：先按结构项匹配筛掉对不上的导入处，再做别的判断（凡被选中的都必定对得上，所以不漏）。
  找到存着的副本 323.4 微秒变成 17.8 微秒，找不到而现做的一次（连 fact 的准备）126.5 微秒（两次运行，`cx6` 与 `of1`，`Measure.thy`）。
- `where P = t` 与节点等式的两处排除（5.3"副本怎样做"）：原型 2026-12-07 写好（`provided_elsewhere`，导入处在 `process`、证明里在 `import_at`，都在 `by_one_way` 之前滤掉；被排除的行算处理过的）。
  与声明时自动打开共用"隐藏字段为 `True` 的不带参数全局实例"那一步（`unconditional_instance`）。测试 `concept_E_import/import/Exclusion_Test.thy` 10 项都过（运行 `rf7`；代码评审之后加了 r8 的视图与体内实例、
  只由 c8 的块经过节点打开的 `rs2`（按旧的按项判会丢）、节点路径经过带 qualifier 的视图三例）：
  `t` 不带参数与条件时不导入、带参数或带条件时照常导入、以后的规则照同样的判断、`use_concept` 同样、视图处节点上的行不做。
  `Lazy_Test.thy` 里要搜索的例子原先的来源正是不带参数的实例，照这一条那几行不再导入，改成带参数的来源（`super = "zsK 0"`）之后照旧。
- 实例上下文里写的 `import_concept` 与 `r[of_concept _]`：C 区的实例上下文已进 `contrib/concept`（`e755358`）。
  `r[of_concept _]` 原型 2026-12-07 写好（`own_fact`）：规则第一条 concept 前提是 `concept _` 时交上下文假设的 `concept t`（隐藏字段是字面的 `True` 时由 `concept_holds` 给），否则交上下文里以 `…_axiom` 绑着的 `D t`。
  `Import_Test.thy` 里四种实例上下文（`zint`、`shifted`、`cnd`、`monoid.sub`）与 destruction lemma 一例都照"导入处与触发"末条说的结果通过（运行 `ic4`）。
  `import_concept` 写在实例上下文里的原型 2026-12-07 写好：新的导入处种类 `In_Context`，`context_site`（`body_site` 的走路径那一段拆成 `path_theorem` 共用），`import_cmd` 在调 `host_of` 之前认出实例上下文。
  `Import_Test.thy` 加十三项都过（运行 `rf7`，其中五项是代码评审之后加的：块里后来经路径打开同一处、有名字副本的名字、未知实例的报错只引用户写的路径、
  块里先打开而表还空着、带参数而没打开的实例）：三种全局实例与一个体内实例的上下文各得到带对的前提的副本、再写一次什么都不做、重开上下文 simp 看得见、
  块里后来再打开时实例自己那一处不重取、块里先打开时实例上下文里的命令什么都不取。
  合并：两个 theory 一个在块里打开、一个在 `context zm4` 里打开，第三个 theory 合并它们（`Merge4_C.thy`，块的那一边在前；`Merge4_D.thy`，反过来）：
  两边已有的副本都留着，之后的规则在那一组上只经排在前面的那一边的路径做一次（运行 `cx6`，两种先后都过）。
- 上面几项（与专题文件第 4 节）的原型代码 2026-12-07 经一次代码评审（三个评审、一个分拣、每条意见一个辩护、一个裁判，Opus xhigh；结果 `concept_E_probes/code_review_2026-12-07/result.json`）：
  裁判判"照改后可以进 `contrib/concept`"，十五条里十三条成立或部分成立、两条驳回；作者 05:16:44 UTC 交 concept E 自决，全部照改，计划里随之改了排除的判法、"记什么"那一条与实例上下文的先后那一句。
  改后全部测试通过（运行 `rf7`）。只给测试用的部分（对拍的开关、调用记录）进 `contrib/concept` 时去掉。
- "不重复做"里"比较之前把结构项用 selector Simpset 改写一次"（5.3"判据"）：第一版按写出来的项比。
- `of_concept` 取回存着的副本（5.3"`of_concept` 的细节"第 2 步）：第一版只认结构项是导入处自己的那几个（它的结构项，与查找链上的视图项）的副本；
  块里的 `import_concept` 做出的行在宿主的导入处上的副本（键里的结构项是 `group.sub int.group ?H` 那一种）第一版查不到，照交来的 fact 现做。
  那种副本要写 xOF 才指得到；xOF 转到导入的那一半（`Concept.Copy_Rule` 调 `copy_at`）用的是同一个查法，所以它也是现做。

第一版用到的别的会话的代码（形状都已商定，写在 5.3 各处；下面的都已提交；`provided_nodes` 在 `df92fc0`）。
原型 2026-12-07 起建在 `contrib/concept` 的 `6850662` 上，不带补丁（它含 concept A1 带专题文件 3.3 观察点的 `5c7f952` 与 concept B1 的钩子 `9910f97`，都已推送）。
构建在 concept 的私有树里，那里有 concept D 2026-12-07 打上、还没有提交的 Pure 补丁（marks）；不登记它的钩子时读法与原版相同，原型的测试照样通过。
- concept A1。`5c7f952`：`Concept_Search.with_search_counter` 与 `Search_Needed`（专题文件 3.3）。`18b0ccf`：`add_system_entries` 的 `safety` 不再是 option（5.3"副本登记进 intro table"）。
- concept A1。`7a615fe`：`Concept_Type.selector_simpset_init`；带 simpset 的 `selector_simplify`；块里 note 改写 attribute 参数里的项。
  `00ec74c`：`Concept_Package.Noted`；`header_assumes`（形状与 `Noted` 的 fact 相同：source 在各组定理上，binding 上没有）；`storing_target_facts`；
  header 行要的两样，读包替 header 假设加的 simp 规则的入口 `header_rules`（5.3"导入带来什么"）与"判据"里对 header 行的副本多做的那一次判断 `left_shows_instance: thm -> bool`
  （参数是 simplifier 手里的那种形式的副本；它与包里判 header 假设的 `about_structure` 不是一件事，后者不导出）；
  报"填不上"的 `refuse_fill` 与 `no_concept_premise`（10.1 的两句由它们出）；改正过的填前提那一步（下一条）。
  E 区提出、它收下的两处：导出 `shift_consumes`（副本的 `consumes` 照包的数法跟着前面的前提走）；重声明的 fact 存下时留住 name hint（5.3"副本的登记"）。
  `7de73f0`（原型的底座 `5c7f952` 含它）：`parent_chain` 的先后（5.3"副本的登记"）；
  header 假设的 attribute 参数随定理导出（5.3"保持最新"里"记什么"）；`steps_along_parent_edges` 不再导出，`along_parent_edges` 与 `steps_in_search` 照旧。
  `df92fc0`：`Concept_Type.provided_nodes`（5.3"副本怎样做"里两处排除的判法）。
- concept C（`e755358`）：`Concept_Instance.Declared`；判断命令写在哪里的 `host_of` 多收一个命令名并导出（`import_concept` 用）；实例上下文与 `instance_elements`、`instance_named`。
- 填第一条 concept 前提的那一步：`Concept_Package.fill_concept_premise: Proof.context -> int -> thm -> thm -> thm option`（上下文、前提的位置、规则、fact）。
  concept E 2026-12-05 写的第一版有两处错（fact 带 schematic 变量时 `concept` 那一支错交 `NONE`；规则与 fact 同名的变量在走过步子之后被并成一个），
  concept A1 的代码评审查出并改正，测试 26 例，签名不变；E 区的原型用的是改正后的那一份。
- xOF 已在 `contrib/concept` 里（`eec2535`；上面"xOF 在 Pure 里的两个钩子"一条）：`r[xOF th]` 填 concept 前提时经 `Concept.Copy_Rule` 调 `copy_at`（`80b0a47`）；
  `r[of_concept "P"]` 证出 `P` 之后调同一个函数。

文件与加载【concept E 定；concept A1、concept C 2026-12-05 同意】：导入的代码放 E 区自己的文件 `concept_import.ML`（ML 的 structure `Concept_Import`），加载在 `concept_instance.ML` 之后；
各触发处都经 `Hooks` 调到它：concept 声明经 `Concept_Package.Declared`，实例声明经 `Concept_Instance.Declared`，note 经 `Concept_Package.Noted`，xOF 经 `Concept.Instantiation_Rewrite`。
【已定，作者 2026-12-07 06:29:34 UTC「同意，开始准备」：把原型放进 `contrib/concept`】
导入的第一版已在 `contrib/concept` 里：提交 `7328b05`（2026-12-07，在 `b1d64f2` 之上，已推送 origin）；同日 `c20e5db` 补上 header 假设上的删除（5.3"导入带来什么"），连同四条测试。
同日 `38c1763` 照代码评审改了代码、补了测试（评审与两次复审的结果在 `concept_E_probes/code_review_2026-12-07b/`、`code_review_2026-12-07c/`）；已推送 origin，连同它下面别的会话的 `245290c`（作者 2026-12-07 允许）。
它加了 `concept_import.ML`、`Concept.thy` 里加载它的一行与两条命令的关键字、concept B1 导出 `rule_prop` 的一行，和 `tests/`。
- 仓库里的 `concept_import.ML` 没有只给测试用的部分：对拍的三个开关、调用记录、比较函数。带对拍的版本留在原型的 `import/` 里，供以后回归。
- `rule_prop`：concept B1 2026-12-07 同意导出（`CONCEPT_REASONER` 的 signature 加一行），导入用它认出一次删除指的是哪一行；这一行随 E 区的提交进去（concept B1 同意）。
- 测试在 `contrib/concept/tests/`【已定，作者 2026-12-07 06:48:13 UTC「我认为应该放的」】：照 light_locale 的做法，`tests/ROOT` 里每区一个 session、各占一个目录，构建时多加 `-d contrib/concept/tests`；
  各区都这样，测试跟代码一起提交；这些 session 不进用户的注册，开发者自己用 `isabelle components -u contrib/concept/tests` 登记【已定，作者 2026-12-07 07:47:07 UTC 在 concept 0 的会话里，原话核过；写在 `CONCEPT_AGENT_README.md` 第 7 节】；
  E 区的是 `Concept_Import_Test`（`tests/Import/`，27 个 theory），每个测试把检查写进 theory 旁的 `NAME.out`，`tests/.gitignore` 不收它们。只读测试用部分或量时间的 `Lazy_Test`、`Lazy_Summary`、`Lazy_Measure`、`Measure` 留在原型里。
- 作者批准【2026-12-07 06:48:13 UTC「批」「批准」，06:55:28 UTC 批准测试文件】：新文件 `concept_import.ML`、`tests/` 下的 29 个文件；提交并推送 origin。
  每次提交之前，同一份文件在 cslh19 上 concept 的私有树里跑过 `Concept_Import_Test`（`7328b05` 时 221 条检查，`c20e5db` 时 239 条，`38c1763` 时 259 条）与 concept C 的实例测试；
  `38c1763` 提交前测时不带类型短名的两个文件（`f6ac124`），因为它们要的 Pure 提交（`9d7ef58`、`08cd16b`）当时 cslh19 上没有；
  这两个提交推送之后，`38c1763` 的完整内容在 cslh19 上补测过（2026-12-08）：`Concept_Import_Test` 259 条、`Concept_Instance_Test`、`Concept_Type_Notation_Test` 都通过；
  `7328b05` 之前 concept D 在本机的私有树里用它跑过 `Concept_D_Dev`（它的测试要用只在本机私有树里的 Pure 改动，cslh19 上编不了）。都通过。
- concept E 的构建只在 cslh19 上 concept 的私有树里（2026-12-08 起在 origin/Isabelle2026/concept 的 `08cd16b`）。

**等作者的**（都还没有得到他的表态。哪一项什么时候向他报过，记在工作记录 `concept_plan_split_worklog_2026-11-19.md` 里，这里不重复）
- 现在没有。

**交给别人决定的**
- 补不补的问题（规则在什么时候、哪些地方补成副本）：作者 2026-12-12 03:11:38 UTC 在 concept B2 的会话里全部交给 concept B2 与 Fable agents 决定，以 scalability 为先
  （「我希望把一切关于补充不补充的问题，全部交给你 Fable agents 去决策。我全部放手，请你和 Fable agents 平衡功能和效率。在保证 scalability 的前提下，可以考虑一些功能。」；concept E 在 B2 的转录里核过）。
  已定，在补全方案 `CONCEPT_COMPLETION_PLAN.md`（作者 2026-12-12 07:00:09 UTC 签了代价）；落在本文件的 D7、D8、D9 与 2.1 第 9、10、70、71、72 项已写进 5.3。
  其中第 10 项不在作者签的那份代价单里，列为已知、暂未签收；第 70 项是去掉一道检查，不是代价。导入不随用户登记的 entailment 走这条已签的代价不在其内。

**在做的**
- 扩展的 cong 规则的导入（5.3"导入的处理钩子"）：已提交，`contrib/concept` 的 `d83cffe`（两轮代码评审之后照改，九个测试会话全过；作者 2026-12-12 03:48:09 UTC「提交吧」）。
  ae3af7f 并进私有树（`df9b022`）之后九个测试会话的输出与并之前相同（concept A1 跑的，导入的 13 份输出 concept E 核过）。
- 补全方案落在 E 区的工作（它第 4 节）：第 3 步的 D9 钩子与 D7（都改 concept 的 Isabelle 树，要构建）；D8 两步各自之前的对照检查（定义在补全方案第 5 节）。
  - 体内副本的标记：形式已与 concept B1 定（"导入的处理钩子"里 `[concept_intro]` 处理函数的"退下"一条）。
    导入这边写在工作副本 `concept_E_import/head_aa9363b_d9`（`declaration` 记录多一个字段 `through_body`，已构建）；把它传给 `add_system_entries` 的那一行等 concept B1 改的签名，与 B1 那边一起进；
    测试三条（体内实例处的副本带标记，带标记的行在视图处的副本带标记，不带标记的行在全局实例处的副本不带）等 B1 的读标记的函数 `entry_mark`。
  - theory 层写的规则（D9）：写在同一工作副本，钩子的改动只在 cslh19 上的私有树里（未提交；做完后照 concept A1 的要求一次带进本机的私有树并通知各会话）。
    门槛照合成的 theory 量（concept 的表 300 行，100 个全局实例作导入处，单线程）：记行 0.8 ms；导入处都不用做时扫 100 处 5.4 ms，低于约 10 ms，不加游标；100 处都做副本时 31 ms，声明 1.7 ms。
    代码评审（`concept_E_import/review_d9_2026-12-12/judge.md`）没有通过，要改的六处已照改在 `concept_E_import/head_aa9363b_d9r`：删除后再加不再被当成重复，删除每个命题各找最近一行，命题照工具自己的比法比，前提挪动改用 `Drule.rearrange_prems`，补了测试；
    `Theory_Rows_Test`（新文件，提交要作者逐个批）48 项全过，四个变异都抓到；复审在跑。要作者定的一处（块与 theory 层的删除用同一个找行的办法）已报。
    `clasimp.ML` 的 `iff` 参数解析与导出的 classical 一半也已写好、构建过，D7 用它。
  - D7：写在 `concept_E_import/head_aa9363b_d7`（D9 的副本加 concept A1 的 D6 工作副本里的 `concept_type.ML`；D9 评审后的改动还没并进来）。新测试 `Own_Import_Test`（新文件）43 项全过，九个测试会话的输出不变；
    十二个变异抓到十一个，没抓到的是去掉那道检查（它只省时间）；重量见上面 D7 一节。代码评审在跑。
    用的是 concept A1 的 `has_node_leaf_redex`；`node_leaf_conv` 照裁定不用（不另开一条做副本的路）。A1 的 D6 还在评审，接口有变它会告诉 concept E。
  作者 2026-12-12 07:51:37 UTC 定的先后：补全方案走方案评审、compact 之后开工；作者 08:58:05 UTC 在 concept B2 的会话里说「开工」。代码照常经测试与代码评审，提交由作者批。
- 5.3"判据"里"对上了还要看对到的是不是这一处的结构"一条已实现，在 `contrib/concept` 的 `d022f35`（两轮代码评审与一次复查之后，作者 2026-12-11 10:03:52 UTC「提交吧」）。

**候选（没有做，量过再定）**
- 只带 `[concept_intro]` 声明、结论落在第一条前提的结构变量上的行（`C ?S ⟹ … ⟹ D ?S`）：判据总把它的副本丢掉，可以按形状不做副本（标了 `[concept_export]` 的除外）。
  每处每行省一次做副本（中位约 0.12 ms）；代价是判据旁边多一条要与它一致的规则。这种行多起来（作者 2026-12-11 10:39 在 B 区定 `[concept_intro]` 与 `[concept_extraction]` 对这种规则做同样的事）再量
  【concept B1 2026-12-11 转来的读码报告 `concept_B1_forward_half_2026-12-10/import_reuse_design.md` 3.4；concept E 定先不做】。
  补全方案 D8 的两步之后，视图处与实例处的 `[concept_intro]` 处理函数不要副本，这些地方不再做这种副本；这条候选只剩仍做 `[concept_intro]` 副本的几处（体内实例处、实例上下文、`use_concept`）。

**随别的设计要改、还没有写进本文件的**
- xOF 与 `of_concept` 跟着用户登记的 entailment 走（concept B2 转告：作者 2026-12-10 15:15:24 UTC 在它的会话里「随着走」；原话 concept E 没有核）：填前提时用到才算，经与搜索相同的那一步。
  E 区的 `copy_at` 先找导入处存着的副本、没有再现做，填前提走 `Concept_Package.fill_concept_premise`；B 区做出来之后要核这一处，例如 `D.r[of_concept "C t"]` 在没有存着的副本时现做的那一条对不对。
- item rule（`CONCEPT_ITEM_RULES_PLAN.md`；方向是作者 2026-12-05 02:39:42 UTC 定的）留给 E 区的三件（它的第 15 节）：副本登记时也少导出激活列表里被跳过的那几条；映射过的视图上的 item rule；后向时副本要不要带着声明时存的那个集合。
  三件都查过，导入的代码不用改【concept E，2026-12-10；对照 `contrib/concept` `4286013` 读代码，并在 cslh19 上跑探针 `concept_E_import/probe_items/Items_Probe_A`、`_B`，输出 `concept_E_import/logs/items_probe_*_it3.out`】：
  - 副本登记时少导出：`add_system_entries` 与用户规则走同一次 traversal，theory 层闸是开的，被跳过的条不存。
    探针：实例 `zg` 上的副本 `twin (twof zm)` 存着；它的条 `comm_group (twin.a (twof zm))` 与其下各条不存，都证得出。
  - 映射过的视图：item rule 不是导入的表里的行（探针里各 concept 的 item rule 都不在它的行里）；宿主的 activation list 里已是宿主写法的条，宿主对其中没有标记的条有自己的 item rule
    （`rl = monoid + v: cl where carrier = carrier` 得到 `rl ?S ⟹ comm_group (lg (carrier (rl.monoid ?S)))`）。视图处做出的副本之上，item rule 照常用得上。
  - 后向时副本要不要带着声明时存的两样（作者 2026-12-08 09:05:42 UTC 在 concept B2 的会话里取了后向）：不用带。
    那两样按 concept 存在 theory 里，取值时按上下文里 fact 的 concept 去查，与 fact 怎样进来无关；`use_concept` 做出的副本进证明时登记成陈述的 concept fact。
    探针：`use_concept "group (pg 3)"` 之后，`comm_group ?G` 的值是 `comm_group (twin.a (twof zm9))` 与 `comm_group (twin.b (twof zm9))`，与直接假设 `twin (twof zm9)` 时相同。
    theory 层存着的副本不给 schematic 目标值，照"theory 的规则与实例不给值"的原则，item rule 之前也一样。
  - 随 item rule 变了的一处行为：删掉一行之后，它的副本上被跳过的条不再证得出（以前登记副本时拆出来存下的留着）；这是 B 区那份计划第 11 节第 10 项、作者已接受的。
    5.3"导入的处理钩子"里"删除之后工具里留下的东西与从没加过不一定相同"一句仍成立，只对拆的时候真正存下的条。
- 取消 record extension 的设计要本文件跟着改的几处已写在 5.3"副本怎样做"里"每个 concept 有自己的类型之后"一条；
  写在视图上的 `[concept_intro]` 规则要不要向前补全，那份设计（它的 2.11 第 8 项之后）留给 concept B1 与 concept E 的这个方向，由补全方案定了：intro table 在 theory 层始终补全（它第 1 节第 1 条，D1、D2）。
- 换 base（作者 2026-12-11 11:04:48 UTC 在会话 extended cong 里「现在换 base，让 concept 那边做」）已由 concept A1 做完（私有树 `64ba2a0`，`contrib/concept` `7dce9df`）。
  随它要做的三件已实现并写进 5.3：`cong` 的处理函数（"导入的处理钩子"）、带下标前提的 cong 规则（同一段）、`simp` 的判据读 relation 的 rewrite rule（"判据"）。
  extended cong 2026-12-08 告知的变化已一并照着做：每个节点一条规则、规则之间没有冲突的 warning；attribute 一律带关系，关系被实例化成等号而退化的副本读不成扩展 cong 规则，不导入；前提次序的 warning 副本上不印。
  extended cong 2026-12-09 告知的变化（同一分支的 `fe2cdf5`、`6e76a6b`；它的计划 3.1、3.4、5.1 与第 8 节；没有核它的转录）。导入不用跟着改，记在这里备查：
  - 对称规则：登记 relation 时到 `[sym]` 里找它的对称规则，找到就存进引擎，`simp flip:` 与假设的调头靠它；它与传递规则一样留在全局形式里，导入不动它。
    `[sym]`、`[trans]` 都没有处理函数，不在自动导入的种类里；标了 `[concept_export]` 的 lemma 上的照字面挂在副本上，那是用户写的。
    库里要在自反定理的 `[cong "R"]` 之前先声明 `[sym]`，这是它对库的要求；导入从不登记 relation，所以这个先后与导入声明的先后无关。
  - 传递规则凭形状找：两条前提 `R x y`、`R y z` 写在哪里都行，其余的前提是条件。只关库怎样写。
  - cong rule 的条件形如 `⋀x y. A x y ⟹ B x y` 时先问引擎；引擎有路而路上的条件在此处证不出，就到此为止，不再交给求解槽。导入做出的 cong 副本带这种条件时是同样的行为。
- 2026-12-03 的方案评审（材料 `concept_E_probes/plan_review_2026-12-03/`，裁定"照列出的改动后接受"）：十四条意见的改动已写进 5.3、10.2 与本节；其中两条是作者定的（`use_concept` 带 `[extract_concepts]`；一个前缀只管一条命题）。
  裁定要求重写过的几段（5.3"证明里的导入""导入带来什么""`of_concept` 的细节""保持最新"）送复审：两份复审都已回来，查出的各处已改进这几段。
- 2026-12-05 的全文方案评审与复审（作者同日令「开工前必须全面通过评审」；材料 `concept_E_probes/plan_review_2026-12-05/`）：全文评审裁定"照列出的改动后接受"，十一条意见的改动已写进 5.3 与本节，都在作者已定的范围之内，由 concept E 定（作者同日「没有需要跟我讨论的话请你自决」）；
  复审裁定十一条都已了结、另列九处文字上的修正，也已写进，不需要再复审，第一版可以开工。
- 包给 header 假设加的 simp 规则 `C ?S ⟹ A ≡ True`（B 区，`CONCEPT_FACT_ENTRY_PLAN.md` 3.6）在字段被改写的实例上不触发，这个缺口等导入来补、B 区不做临时机制【已定，作者 2026-12-03 在 concept B2 的会话里：「等导入。马上就会做的！」】。
  它怎样成为 concept 的行、它的副本多受的那一条检查，写在 5.3"导入带来什么"与"判据"里（设计 `concept_header_rule_at_instances_design_2026-12-03/final.md`）。
  这个缺口已补上：`7328b05`（行与副本）与 `c20e5db`（删除到副本，连同 concept B2 要的四条测试）；concept B2 2026-12-07 核过，把它计划的第 5 项标为关上。
- `concept_import_simp` 的默认一批放哪些规则（5.3"做副本时多用的化简规则"）：先放一小批把集合的成员关系化开的 lemma，照实际遇到的情形补；还没有列。

**要做的测量**
- **5.3 各段里引的时间与条数出自一份语料（Padic_Field 连同祖先）上的替身（stock locale），单看它们不能当决策的依据**【作者 2026-12-02：「你就测了一个探针有代表性吗？」「我要的不是 audit！是能可靠做决策的数据！」】。
  2026-12-02 补了两样（数与出处在工作记录里；下面只写结论）：
  - **同一套测量换语料**（`concept_E_probes/corpora_2026-12-02/`）：十份，形状真正不同的约四种（HOL-Algebra 一系的 record 代数、Jordan_Normal_Form、HOL-Analysis 一系不用 record 的 locale、Group-Ring-Module）。仍是替身。
    各份上都成立的：预检在视图处不漏，在实例处只漏"实例把 λ 项或运算符直接代给 locale 参数"的行（concept 里没有这种代入）；用了预检之后 71% 至 98% 的时间花在确实要副本的行上；
    实例处接手更早一处做好的副本，与在这一处现做的结果 0 差异；预存的副本在具体实例上几乎一条也用不上（各份合计 3 行，都被重做）；"预先做一条换成变量的定理"连同准备的时间最好是预检做法的 0.43 倍时间，要做的副本少时反而慢 11 至 31 倍。
    随语料变的：要做副本的比例（视图处 0% 至 58%，实例处 15% 至 70%）；预检在声明时省的时间（record 代数各份 8% 至 28%，一条副本都不用做的各份 85% 至 88%）；绝对时间（声明时三步全做 9 毫秒至 1.4 秒）。
    把各份里最大的 locale 导入到一个具体实例上一次，用了预检仍要 16 至 55 毫秒（要副本时每条约一两百微秒）；只有一条副本都不用做时才降到 0.1 毫秒以下。
  - **concept 真代码上的单价**（`concept_E_probes/real_code_2026-12-02/`；concept A1 的不带 record extension 的类型层的两个快照，14:43 UTC 与 16:11 UTC；agent 自己写的小语料，6 个 concept、12 处、306 对；证明全是 `sorry`）：
    前一个快照上视图处很贵（每对中位数 530 微秒），贵在"没有值可给"的 selector 上（一次 60 至 233 微秒，有值时 15 微秒）。concept A1 当天让值的缓存也记下"这个键没有值"；后一个快照上同一个探针重量，副本与判断 306 对完全相同。
    后一个快照上每对（一条规则在一处）的总时间，中位数：缓存已热时，不带参数的实例 61 微秒、带参数的 83、带参数与条件的 78、视图 66；每一处之前把缓存清空时 90、150、138、123。几乎全在 `Concept_Type.selector_simplify`；实例化约 5 微秒，比较 4 至 6 微秒。与替身（每对 55 至 297 微秒）同一量级。
    整个一处导入一次（缓存清空）：`int.ring` 48 对 5.3 毫秒，带参数的 `pset.ring ?A` 48 对 8.2 毫秒，视图 `ring.add ?S` 25 对 4.1 毫秒。声明一条副本进 theory：simp 10 微秒，intro 19 微秒。
    预检在真代码上：`Concept_Type.may_rewrite` 每对 2 微秒，但 306 对里 304 对说会变，没有用；拿"对匹配部分的每个 selector 子项调一次 `selector_rewrite`、看变没变"当预检，漏 0 条、多判 26 条，每对 34 微秒（缓存已热）或 184 微秒（清空后第一次），与把一条不变的规则改写一遍（19 至 43 微秒）差不多贵。
    没有量到：登记进 intro table、"先假设导入处成立"的 assumption destruction、带 `rewrites` 等式的实例；真代码上的大语料。
  - 对照作者依据 Padic 的数做过的三个决定【concept E 的判断】：不在 concept extraction 里自动导入，依据成立（各份上一次导入都是十几到几十毫秒，真代码的单价是同一量级）；
    采用预检，依据不够了：替身上它在声明时只省一两成，用处在"规则多而要做的副本少"的导入上；真代码上类型层改过之后，不变的规则本身已经便宜，现有的两种问法一种没用、一种与直接改写差不多贵。
    **预检不做**：concept E 2026-12-02 把它从"采用"改为候选（这改的是作者同意过的 concept E 自己的提议），补全方案 2.1 第 70 项接受去掉它；5.3"判据"里讲预检的那一条已照此改。
    预存第一版现做，依据成立（各份上全部行合计只有 1.0 至 1.4 倍，离他定的十倍很远）。
  - concept E 自己定的：不采用"预先做一条换成变量的定理"；实例处接手更早一处做好的副本、并行做副本，记为实现时要做的候选，并行要先查线程安全（替身上 8 线程 5.8 至 6.4 倍，活少时 2 至 4.6 倍）。
- 预存对现做的时间【作者 2026-12-02：「一定要记得测量」】：原型上量过一次，但量的那种做法给出的规则比现做少，不算数（5.3"证明里的导入"）。
  要量的是重用证明里做过的副本对现做的时间，量法在专题文件 `CONCEPT_E_COPY_REUSE_PLAN.md` 第 7 节；作者 2026-12-06 11:09:57 UTC 要两个数都报（整条 `use_concept` 命令；只算做副本的一步）。
  十倍那条线他 12:32:16 UTC 定不再自动生效：两个数报给他，由他定缓存加不加进正式代码。两个数都对只开"只在需要时才拆 fact"的代码比（专题文件 5.8）。
  这两个数要先有缓存的原型才量得出；缓存本轮开发不做（作者 2026-12-07，见 5.3"证明里的导入"），所以这一项本轮不量。
  替身上单看做副本一步差 12 至 22 倍，连同声明进证明上下文端到端只有 0.99 至 1.03 倍（一份语料）。
- 每条副本声明进证明上下文的时间、一次 `use_concept` 对 stock 的 `interpret`、带参数的导入处上自动补的量：在 concept 真代码（`38c1763`）上量过，量法与数如下。
  【跑出来的：2026-12-07，cslh19 空闲，单线程构建；`concept_E_import/measure/`，输出 `concept_E_import/logs/measure_*_ms6.out`（常规规模）、`_ms7`（三倍规模）、`_ms8`（常规规模重复，与 `ms6` 相差 2% 以内）】
  - 语料：照 HOL-Algebra 写的 monoid、group、comm_group、ring（加法是 comm_group 视图）、cring、domain、field 的规则，带声明的 61 条、不带的 60 条；另一份把每块的 lemma 放大到三倍（变量改名），带声明的 169 条。证明都是 `sorry`。
    它不是 HOL-Algebra 的原样【concept B2 的只读核查，2026-12-08，`concept_lazy_conditions_measure_2026-12-08/natural_corpus_scout_report.md`】：107 条块里的 lemma 约 66 条在 HOL-Algebra 里有对应，41 条是照同样的写法添的；几条 `[simp]` 是 HOL-Algebra 没有标的（如 `integral_iff`）；`pow` 从左乘（HOL 从右乘），所以 `nat_pow_Suc` 照定义证不出。
    两边是同一批陈述与声明，所以下面的对比不受影响；证明是 `sorry`，所以这份语料不能用来量证明里的搜索。
    对照是同样规则的 locale 链（参数式，ring 写成 `monoid + add: comm_group`），与 concept 链在同一个 theory 里；两种命令交替各跑 40 次，取中位数（毫秒，elapsed，单线程下与 CPU 时间几乎相同）。
    `interpret` 在不加载 concept 包的 theory 里与加载时相差 −12% 至 +2%，没有一致的方向（两者分开跑）。
  - 两边给的规则相同：`field (zmod 5)` 上 `use_concept` 加进 65 条 simp 规则，`interpret` 加 80 条；差的 15 条是副本里匹配的部分没有变样、判据留给原规则的。
  - 声明进证明上下文每条 12 至 17 微秒，占 `use_concept` 的 4% 至 8%；其余几乎全是做副本，每行 148 至 231 微秒；证明那一步 0.4 至 1.1 毫秒。
  - 常规规模，`use_concept` 对 `interpret`：`field (zmod 5)`（带参数与条件，85 行做副本）21.7 对 22.0（0.98 倍）；`cring (pset A)`（带参数）17.6 对 16.3（1.08 倍）；子群 `group.sub G H` 10.2 对 6.2（1.64 倍）。
    三倍规模：36.7 对 24.2（1.52 倍）；46.2 对 29.1（1.59 倍）；25.2 对 11.6（2.17 倍）。`use_concept` 随要做副本的行数线性增长，`interpret` 增长很少（常规 22.0、三倍 24.2）。
  - 结构项是变量时 `use_concept` 不导入，0.5 毫秒；stock 仍要 `interpret`，16.2（常规）、29.8（三倍）。
  - 带参数的导入处，常规规模：打开 `zmod`（带参数与条件）存 64 条副本，约 25 毫秒；`pset`（带参数）35 条，24 毫秒；块里写 `import_concept (in group) sub`，27 条、25 毫秒，并给 group 多 15 行、ring 经视图多 15 行。三倍规模：160、77、57 条，各约 40 毫秒。
    三处都打开之后，以后每条带声明的规则多花 1.6 至 3.7 毫秒（三倍规模 1.8 至 4.5），不带声明的规则不多花。stock 只有不带条件的 `pset` 有对应物（`interpretation pset: cring … for A`，40 毫秒，三倍规模 137）：它让以后每条规则多花 0.2 至 0.6 毫秒，带不带声明都一样。
- 做副本时把 `concept_import_simp` 并进 selector Simpset 的花费：在 `38c1763` 上量过，据此不缓存合并的结果（5.3"做副本时多用的化简规则"）。
  【跑出来的：2026-12-08，cslh19 空闲，单线程构建；`concept_E_import/measure/Measure_Merge.thy`，输出 `concept_E_import/logs/measure_merge_mg3.out`】
  - 量法：在类型层做合并的那一处直接计时；语料同上一条（常规规模）。`concept_import_simp` 取三种：初值（没有改写规则）；28 个把集合的成员关系化开的 fact（`Pow_iff`、`atLeastLessThan_iff`、`mem_Collect_eq` 等），成 29 条改写规则；这些再加 HOL simpset 里的 100 条，共 129 条。三种交替各跑 40 次，取中位数。
  - 每做一条副本合并一次，一次 `use_concept` 合并 45 至 85 次。每次合并：没有规则时 2.2 微秒，29 条约 9 微秒，129 条约 27 微秒；单独量合并，100、300、1000 条依次 17、59、255 微秒，随条数线性增长。
  - 合并占整条 `use_concept`：没有规则时 1.3% 至 1.4%；29 条时 4.3% 至 5.1%（0.4 至 0.8 毫秒，命令 7.6 至 18.1 毫秒）；129 条时 6.6% 至 9.6%（1.2 至 2.4 毫秒，命令 12.5 至 35.9 毫秒）。
  - `of_concept` 现做一条副本合并一次：29 条时 13 微秒，占命令（0.45 至 0.64 毫秒）的 2.0% 至 2.9%；129 条时 34 至 35 微秒，占 4.5% 至 7.1%。xOF 现做副本经同一个函数，单价相同。
  - 规则多了，贵的是改写本身，不是合并：129 条时 `field (zmod 5)` 的改写从 6.7 毫秒涨到 25.5 毫秒，其中合并 2.4 毫秒。29 条把 `zmod 5` 处的副本改了样（`x ∈ {0..<5}` 化成 `0 ≤ x ∧ x < 5`），`use_concept` 加进证明上下文的 simp 规则从 63 条增到 78 条。
- 合并 theory 开头（`Theory.at_begin` 里的补齐）报的错显示不显示（`Q9_synthesis.md` 的实验 X3）：显示，10.1 那一行在合并时用得上。
  【跑出来的：2026-12-08】批量构建：concept 的私有树（cslh19）上 `probe_err/Er_Merge.thy`，日志报 `At command "theory" (line 2 of …)`，上面是错误与接的那一行。
  PIDE：本机 stock Isabelle 的 `isabelle-mcp`，`probe_x3/` 里一个在合并时报错的 `Theory.at_begin`：错误连同接的那一行标在合并 theory 的头上（第 1 至 3 行），其后的命令报 `missing theory context`。

**小组列出、还没有定的**
- `Q9_synthesis.md` B.7 第二个清单第 9 项"事后的 `declare foo [concept_export]` 怎样找到 `foo` 的 binding"已由 5.3"副本的登记"里"note 的 binding 是空的时"一条回答：取定理的 name hint。
  同一清单第 1 项"note 里的声明怎样分出是哪几种、删除怎样认出"已由 5.3"导入的处理钩子"回答：按 attribute 的全名查处理函数，第一个参数是 `del` 的是删除。
- `rewrites` 等式的左边能不能含实例的视图；视图的值经 family 继承或 `others = t` 给出时 selector simproc 给不给整块等式（`Q8_synthesis.md` 7.2 前两条）。

**归别的区的**
- 各实例的 `rewrites` 等式放进 selector Simpset 之后，那一段的原则与终止论证怎样改，对 selector Simpset 别的用处有没有影响（concept A1、concept B；5.3"selector Simpset"最后一条）。
- `where P = t` 按 concept 的读法，以及 `t` 是任意结构项时哪些声明不导入（concept A1；5.3"副本怎样做"）。
- 块里与实例上下文里的 `r[of_concept _]`、`r[of_concept]`（5.3"导入处与触发"）：已定，`_` 只是省去写项、连同查登记表。C 区的 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节与 A 区的 `CONCEPT_BLOCK_NOTES_PLAN.md` 第 4 节都指到本文件 5.3；`_` 的实现归 E 区与 `rule_attributes.ML`。
- 导入之后在 `context group.sub` 里写 `group.closed`，得到的是 `group.sub` 处的副本，不是 group 的一般 lemma（C 区文件 11.2"讨论小组第二批留给作者的几点"，归 concept B 与 concept E 核对）。新设计下只在 group 的 `closed` 标了 `[concept_export]` 时才有这条副本。
- 合并 theory 时补齐（`Theory.at_begin`）里的登记受哪个上限值管、被拦下时提示出在哪里（concept B1；与 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节里没有定的那一处是同一件事）。
- `of_concept` 或 xOF 在证明里现做一条副本、登记被上限拦下时，印不印提示、印在哪里（concept B1 与 concept E；上限值取 theory 的）。
- C 区的 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 4 节讲实例上下文里 `import_concept x` 的那一句，原来说它"与在宿主的块里写路径 `sub.x` 相同"，与 5.3"导入处与触发"不合（那里的副本不进任何表）；
  concept C 2026-12-05 已改掉这半句，连同 `CONCEPT_C_INSTANCE_PLAN.md` 5.1、5.6 里两句过时的"归 E 区"（在它的盘上，随它下一批提交）。
- A 区的 `CONCEPT_BLOCK_NOTES_PLAN.md` 6.1 末尾说 `notes` 的钩子"形状由两边另定"，要指到 5.3"保持最新"里"note 怎样到导入"（concept A1；它报过作者之后改）。
- `CONCEPT_PLAN_INDEX.md` 第 9 节与 11.5 记的 xOF 的钩子：concept A1 2026-12-09 已改成 `Fill_Premise`、`Copy_Rule`、`Iff_Premise_Count` 三个（在它的盘上，随它下一批提交）；
  交给 `Copy_Rule` 的规则不带回原规则的 tag 与 name hint（照 `OF`，5.3"xOF 怎样分两步填"），它 2026-12-09 已改过来。

**一处缺口，已照下面举的做法补上**（做副本的函数"每次调用"的第 3、4 步补的就是这里；下面是缺口本身，最后一条是现状）
- 改写带参数的实例的副本时，等式的条件 `concept t` 消不掉（`design_teams_2026-11-22/Q14_challenge.md` 第 1 处；concept E 读了它引的源码，属实）。
  5.3"`rewrites` 子句"写的是"条件由副本自身的前提消去"。副本改写时带着 schematic 变量（`group (group.sub ?G ?H) ⟹ …`），而 simplifier 不收含 schematic 变量的前提（`raw_simplifier.ML:1318-1325` 的 `rules_of_prem`），generic mksimps 也就见不到它。
  后果：`monoid.Units (group.sub ?G ?H)` 这种不会被改写；带条件的 selector 等式（5.4 的整体等式、5.6 的截断等式）在这种副本上同样用不上。不带参数的全局实例不受影响，它的等式没有条件。
  先把变量固定、再用收前提的化简也不行：副本的每条前提都会变成改写规则，去改写它的结论。
  小组提的要求：改写副本时让 `concept t` 对 selector Simpset 里那个针对 `concept _` 的 simproc 可用，但不把副本的前提变成改写规则。
  它举的一种做法：固定 `t` 的参数，假设 `concept t` 并只登记进 intro table，用不收前提的化简改写，再用副本自己关于 `t` 的 concept 前提把这条假设消掉，重新一般化。
- 现状【concept E 2026-12-07 对照 `contrib/concept` 的 `7328b05` 读代码核过】：代码里就是这种做法。`concept_import.ML` 的 `prepare_parts` 把导入处那条定理的 schematic 变量固定、把它的前提假设，
  再用 `Concept_Reasoner.destruct_assms` 把这条 concept fact 拆进 intro table，不把它变成改写规则；做完副本后导出，前提回到副本开头，变量放回 schematic。
  测试里的一例：`Import_Test` 的 "monoid.sub: one_in"，带参数与条件的体内实例 `monoid.sub ?S ?H` 上得到 `concept (monoid.sub ?S ?H) ⟹ monoid.one ?S ∈ ?H`，`monoid.one (monoid.sub ?S ?H)` 被改写了。
  不做 case 分解（2026-12-12 定），所以没有与它的先后要定。
