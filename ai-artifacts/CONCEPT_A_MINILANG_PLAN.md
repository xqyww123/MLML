# 计划：concept 进 Minilang（交 fact、AoA 的 Have、case 与归纳、xOF）

维护：concept Minilang。范围与许可：
- 作者 2026-12-20 08:58:10 UTC：「赞同保留现有的 Interpret_Locale」「赞同保留现有 Have 的 schema 不动，自动试证、自动提取、自动导入，不新增 Use_Concept operation」。
- 作者 2026-12-20 08:59:53 UTC 对两个配置的范围、取消 concept 的 `INTERPRET` 扩展及 Have 边界：「赞同，照这样写进计划走评审」。
- 第 3.1–3.5 节取代原先独立的 concept 操作方案。2.2 按补丁 skill 第 4 节设计，接入前提见第 6 节。
- 状态：方案评审及 3.3–3.6 复查通过，已纳入三项澄清。评审材料在 `ai-artifacts/concept_A_minilang_2026-12-17/have_review/`。未获修改 Minilang 实现的指令。
- 清点：`ai-artifacts/concept_A_minilang_2026-12-17/survey_note_sites.md`，下称"清点"；文中的行号都取自它。

用词：
- **Minilang**：`contrib/Isa-Mini`；不带文件名的行号指 `library/proof.ML`。
- **AoA**：Minilang 上的证明 agent（`Agent/`、`IsaMini/AoA/`）。
- **CT**：concept 的 Isabelle 树 `contrib/concept/worktrees/Isabelle2026-concept`。
- **新 fact**：一条命令得到、记进上下文交给后面的步骤用的 fact。

## 1. 范围

- concept 已进 simplifier，进而进了 auto_sledgehammer。设计文件里记着、Minilang 一侧还要做的：
  1. 交 fact（INDEX 7.3、B 区文件第 22 节）：第 2 节；
  2. AoA 的 `Have` 自动试证、提取与具名导入；`CASE_SPLIT`、`INDUCT` 全证 concept 前提：第 3 节；
  3. xOF 在有 `Concept` 的 theory 里用 `Rule_Attributes`（INDEX 5.4）：第 4 节。
- 不在本计划：
  - 改名 `IMPORT`：不改（作者 12-17：「我建议别改名。要改名的话可能是 AoA 那边的工作」）；
  - AoA 的符号表工具（INDEX 7.2）；
  - AoA 不经 TAT 单独跑时怎样打开 strict mode（INDEX 7.4【待定】）；
  - `CASE_SPLIT`、`INDUCT` 碰到 schematic 的 `?S`（B 区计划里"另立项"）；
  - 语义检索（INDEX 第 8 节）。
- 已经做了、不动的：
  - `CASE_SPLIT`、`INDUCT` 用的 concept 钩子（`library/concept_hooks.ML`）；
  - auto_sledgehammer 在 `FactInTime` 处的 `with_concept_cache`（`agent.ML:1217`）；
  - simp 一侧 Minilang 自己不包（B 区文件 37.1）。
- 作者 12-17 定的：
  - 不开 `auto_concept_extraction`；
  - 不为此在 Pure 里加钩子；
  - 按当前 theory 取已加载的接口，支持 `Concept` 早于、晚于 Minilang 或分别在两个父 theory 里加载；不用跨证明全局变量；
  - 交 fact 用 attribute `extract_concepts`，不用 `[concept_intro]`；Minilang 记新 fact 有公共入口；
  - 不复制或搬动 `rule_attributes.ML`；Minilang 不 import `Concept`，支持 stock Isabelle；
  - `concept_fact` 的试证要关完条件，否则原样留下目标。现在用于 `Have` 与 3.6，不用于 locale；
  - auto_sledgehammer 的预处理另见 `CONCEPT_A_AUTO_SLEDGEHAMMER_PLAN.md`。
- 缺少可选接口时不启用新能力。locale 的配置独立，在 stock 上也能关闭。

## 2. 交 fact：attribute `extract_concepts`

### 2.1 做什么

- Minilang 不开 `auto_concept_extraction`。默认手动提取：一条命令的全部新 fact，一次、一批交给包，不带名字、带 attribute `extract_concepts` 再 note 一次。
- 若调用者已经开启原生自动提取，则按原生索引顺序处理，跳过手动交付和 INIT 扫描。以下跨 binding 的顺序保证只适用于手动提取。这个判断不关闭 3.4 的导入。
- Minilang 不判断它是不是 concept fact。包进门先做便宜的判断（`has_work`，`concept_reasoner.ML` 约 8174 行）：
  - 只读语法，穿过 `⋀`、`⟹`、`∧`、HOL 的 `∀`；`⟶` 与有界量词由包声明的 extraction rule `mp`、`bspec` 打开；
  - 没活的不拆。
- 关条件（如 `x ∈ H`）要靠普通 fact，所以不只交 concept fact。交给包不等于一定进查找表（2.5）。
- 一批交：包整批拆完才进查找表，一条 fact 进表时的样子取决于先来的 fact（B 区文件 6.4，`concept_reasoner.ML` 7807–7810）。
  逐个 binding 交时，一条前提可能在同一条命令给的 concept fact 之前进表，进表的样子此后不再重算，结果随前提的次序变（评审 C2）。

### 2.2 按 theory 取得可选接口

本节也供第 3、4 节用。作者 12-17 批的要求是按 theory 保存、在 import 分支第一次相遇时编译、后代继承；原拟 Minilang 自写 `Theory_Data` 与 `Theory.at_begin`。
按 `isabelle-patch-feature` 第 4 节，由已有的 `dynamic_dispatcher` 实现这件事，不再加第二套钩子、试编译或全局缓存。依赖次序见第 6 节，当前 CT 还不满足。

- `Concept.thy` 在全部 ML 文件加载之后、最后的一个 ML 块里，用 `provide_feature` 把一个 record 登记为 `Concept.minilang`（concept B2 2026-12-20 定，INDEX 5.5）。不把 `Minilang` 本身或其类型引进包里，不是新增 Pure 钩子。
  这一块由 concept B2 管，各项由函数所在的区保证：`import_facts` 归 E，`dest_fact` 归 A，`extract_concepts` 与 `concept_fact_tac` 归 B1。某一项的类型要改时换新名字登记，并先通知本会话。
- Minilang 经 `Auto_Sledgehammer` → `Performant_Isabelle_HOL.SSymb` 已 import `Performant_Isabelle_ML.Performant_Isabelle_ML`。
  在 global theory ML 的 `val` 里只声明一次 `optional_feature` 请求。请求的闭合 record 类型只写双方可见的类型；类型别名若需要，在前一个 ML 块中定义。
- 接口内容：
  - `Proof.context -> attribute option`：原生 `auto_concept_extraction` 已开则给 `NONE`，否则给 `extract_concepts` 的 attribute 值，标明不是用户写的，不保存证明上下文。
    已实现为 `Concept_Reasoner.extract_concepts_for_minilang`（`contrib/concept` 8414991，concept B1）。
    不给 attribute 的 src：src 只能写名字，包分不出这次 note 是 Minilang 加的；作者 2026-12-22 定用户显式写的 `[extract_concepts]` 什么都没做时报 warning、自动交的路不出声，Minilang 交的属于后者（Fable 2026-12-22 定）；
  - 3.4 的 `import_facts`，不再要 `use_concept` 的证明入口；
  - 用 `Concept_Package.dest_fact` 对整条命题判断是否直接为 concept fact 的函数（`theory -> term -> bool`）；不用从文字猜名字；
  - 第 4 节的 xOF，提供方预填 `concept`，余下参数用结构相同的 record；
  - `Concept_Fact.concept_fact_tac {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}`，类型 `Proof.context -> int -> tactic`，下称 `tac`。
- 这个 record 的完整类型在 INDEX 5.5，以那里为准，这里不另抄；字段依次是 `extract_concepts`、`import_facts`、`is_concept_fact`、`xOF`、`concept_fact_tac`。
  SML 按字段名与类型判 record 是否相同，`optional_feature` 请求的类型要与 INDEX 5.5 一字不差。要改先与 concept B2 说。
- 每次在使用处按当前 theory 查，循环外取一次。不能在 Minilang 加载时保存 `NONE`。请求与登记可分属不同的父 theory；相遇时类型不合是加载错误，不能吞掉。
  与 `library/concept_hooks.ML`（Isa-Mini a80eb23）里那两个不同：它们的提供方在 Pure、HOL 里，比 Minilang 先加载，所以加载时取一次（skill 4.3 的例外）；session `Concept` 可能晚于 Minilang 加载，`Concept.minilang` 只声明请求、不在加载时套用。
- 缺 dispatcher 或缺登记，查询都给 `NONE`，即使旧包提供同名 ML 结构。不能用 attribute 存在推定 dispatcher 已有接口，也不为旧包另加试编译。
  `NONE` 下不做第 2、3 节的新增 concept 工作，xOF 照 4.1 走 stock。对旧版已装 concept 的影响、切换条件见第 6、7 节。
- 现有 `concept_positions`/`consumes` 与 `cases_candidates`/`induct_candidates` 是两份独立的可选接口，不并入上面的 record；它们的迁移归 `DYNAMIC_DISPATCHER_PLAN.md` 第 7 节。

### 2.3 公共入口

- Minilang 里公开两个函数：
  - `hand_over ths ctxt`：2.2 接口或当前上下文的那个 attribute 缺一则原样返回 `ctxt`；否则 `Proof_Context.note_thms "" ((Binding.empty, [attr]), [(ths, [])])`，取它的上下文。
    交来的 fact 什么都给不出时不出声（循环与上限的 warning 照包里的规矩印），Minilang 不加开关。
  - `note_thmss_handed`：先照原样 `Proof_Context.note_thmss ""`，再对它记下的全部定理调一次 `hand_over`。
- 下面各处把 `Proof_Context.note_thmss ""`（或 `note_thms ""`）换成 `note_thmss_handed`，binding 一律不变（清点 Q1）：
  - 1712：INTRO 一类（INTRO、ALL_INTRO、CRUSH、TRANSPARENT_INTRO、SIMPLIFY、SUFFICES；AoA 的 Intro、Simplify、Contradiction）记下的前提；名字为 `""` 的前提不记，也不交；
  - 2092：`UNFOLD … IN` 改写后的 fact；
  - 2701：`CASE_SPLIT`、`INDUCT` 每个 case 的假设，含 `INDUCT` 重记的、实例化过的局部 fact；
  - 3399：HAVE 的结果；
  - 3811：SPECIALIZE 的结果；
  - 4032：CONSIDER（AoA 的 Branch、Obtain）得到的 fact；
  - 4189：CHAINING 的结果；
  - 4237：COMPUTE 的等式；
  - `agent.ML:1221`：AoA 的 `FactInTime` 证出的 fact。
- HAVE 的 `if` 假设由 `Specification` 记，不经 Minilang 的 note：`gen_HAVE'` 在 HAVE 的证明上下文上对 `Assumption.local_prems_of ctxt01_raw ctxt0` 调 `hand_over`；HAVE 与 `HAVE''` 都经这里。
- 不经入口的：
  - 2700：`CASES'` 按 case 名记的全部假设，与 2701 是同样的定理；
  - 3415：HAVE 的 "fakes"，只为取显示用的名字，上下文随即丢掉；
  - 1357：calculation；
  - 4862–4874：locale interpretation 的 `rewrites`；locale 的 fact 经 `add_registration` 进来，也不交；
  - 5023–5027 DEFINE 的定义式，5769 与 `library/function/*.ML` 里 FUN 的 simps 与规则：定义与规则，不是证明里得到的 fact；
  - 5990：CONFIG，用户自己写 attribute。
- 以后新加的、得到 fact 的命令，一律经这个入口。
- attribute 必须在 note 里：在证明里它只拆，拆出的东西等这次 note 建索引时才进查找表（包登记在 `Proof_Context.Indexed_Facts` 上的函数，选项关着也跑）。
  - 这要求上下文 `is_stmt`。清点 Q3：所有入口都是（`min_script`、REPL 的 `INIT'`、AoA 的 `raw_AoA`、`aoa_replay`、AoA_REPL、PlainAgent）；
    只有建在 theory 层上下文上的状态不是，那里 attribute 什么都不做。
- 不带名字的 note 不定义名字：Minilang 给 agent 的 items 与 AoA 的显示都不变；命题在 props net 里多一份，只多出重复的 `could_unify` 结果（清点 Q4）。
  同一条定理第二次 note 时包会再拆一次（`is_handled` 是定理上的标记，不认这次 note），所以每条命令只交一次。

### 2.4 证明开头

- INIT 用同一个 `hand_over`，交证明上下文里建了索引、target（不是 local theory 时是 theory）里没有的全部 fact（`Facts.props` 之差）：
  陈述的假设；在 Isar 证明里起时，还有外层证明已有的 fact。选项关着时它们都没经过 `extract_concepts`。
- `Facts.props` 已按命题去重。
- 不用 INIT 现有的 `dest_static`（2200–2208）：它漏掉没名字的 fact，并把同一条定理按几个名字列几次。

### 2.5 代价

- 每条交来的 fact：
  - 一次 `has_work`；有活的拆；
  - 进查找表：带前提的、concept fact、各部分已在表里的，在进门的检查处就停；其余的，selector Simpset 只在 `may_rewrite` 成立时改写，然后用用户的 simpset 化简一次（有步数上限）。
- 现在 `auto_concept_extraction` 关着；本计划让公共入口交来的 fact 都经过包的判断。
  `TAT_Std` import `Concept`，接口可用后即使关闭 3.1 的自动导入、不用 concept，也有提取代价；搜索与回放分别量。
- 这份时间算在命令自己的时限里，超了命令就以 "Timeout" 失败。AoA 的时限：Intro 5000 秒；HAVE 的 `if`、SPECIALIZE、CONSIDER、CHAINING 8 秒；
  CASE_SPLIT、INDUCT 10 秒；HAVE 的结果在 END 里记，END 没有时限。
- 实现后量：用 `aoa_replay` 回放一批存着的、不用 concept 的 AoA 证明，三种设置：只有 Minilang_AoA；加上 `Concept`、改之前；同样、改之后。
  报每次证明与每条交来的 fact 的时间，以及单条命令用掉的时限的最大比例。数字连同 INDEX 7.4 那条【未签】的代价（`TAT_Std` import `Concept`）一起报作者。
- 要减这份代价，办法在包里（例如没有 concept 可见时跳过进表时的化简），交 B2；Minilang 不加开关。

## 3. AoA 的 `Have` 与两项配置

### 3.1 agent 看到的与配置

- `Interpret_Locale` 的参数、语义与 Minilang 的 `INTERPRET` 协议不变，只做 locale interpretation。不猜名字、不另读 structure term。
- `Have` 的 schema 不变。仍在 `statement.conclusion` 写完整命题，例如 `group (G.sub H)`，在 `name` 写 `K`。不增加 union、字段或 `Use_Concept` 操作。
- `AoA_enable_locale` 默认 `true`。关闭时在当前 runtime 的 `edit` schema 移除 `Interpret_Locale` 的定义和 `Operation.anyOf` 引用，也从接受新操作的 `Runtime.operations` 移除。
  保留共用的 `Instantiation` 等定义；不修改全局注册表、基础 schema、其他 runtime 或查询 locale 的能力。ML 配置随 AoA 启动传到 Python，所有 driver 用同一个结果。
- `AoA_auto_use_concept` 默认随当前 theory 的 2.2 接口是否可用。有接口时可显式关闭；无接口时不能靠设 `true` 启用它。
  只控制 AoA `Have` 的试证与导入。公共提取、3.6、xOF、simp、auto_sledgehammer 都不受此开关影响。与 `auto_apply` 无关。
- 四种组合：两项均开，显示 locale 且 Have 自动试证与导入；只开 locale，显示 locale 但 Have 不自动试证与导入；
  只开自动使用 concept，不显示 locale 而 Have 自动试证与导入；都关，不显示 locale 且 Have 不自动试证与导入。共两种 `edit` schema。

### 3.2 哪些 fact 自动导入

- 仅 AoA 的 `Have`（`Agent/agent.ML` 的 `HAVE` 分支）。不在所有调用 `gen_HAVE'` 的地方打开。Minilang 脚本、`SetupRewriting`、`INIT`、`if` 假设与其他新 fact 来源只按第 2 节提取。
- 用导出到外层、实际记下的结果判定：只有一条定理，整条命题直接是 `D t`，无 meta 前提、无 schematic 项变量。外层已固定的 `Free`、上下文假设不排除；不以类型变量代替项变量检查。
  看的是定理，不是输入里有没有 `for_any`、`premises`。显式或隐式泛化出来的项变量一样处理。不能只查 `Thm.concl_of` 或只查 head。
- `P ⟹ D t`、`D (f ?x)`、合取、量词、蕴含等拆出的结果不自动导入。提取照旧。
  E 的 `Taken.read` 按 concept 与 structure term 记整组，不区分前提；先导入带条件的规则会挡住以后无条件的一次。
- `Have K` 按 `use_concept K:` 的具名方式导入。变量、已有 import site、先前处理过的组等都由 E 按 E 区文件第 9 节判，不保证有 `K.foo`。

### 3.3 `Have` 的自动试证

- 试证与导入分开。只在没有显式或继承的证明步骤时试，不能抢在已有子证明前关掉目标。继续执行原有命题检查、schematic 检查、固定变量与 `if` 假设的提取。
- 试证放在空 `Have` 的内部 `END`，在严格的未证检查 `chk_block_end` 之前，而非打开 `HAVE` 时或登记定理之后。到此输入的、继承的与自动插入的子步骤都已确定；直接 concept 原子本身不要求自动 Intro。
  只有 `sub_nodes` 为空、开关有效、唯一真实目标直接是 concept fact、无 schematic 项变量时才试。试证看块内目标，导入另看导出结果。
  用 `raw_apply_state` 静默运行一次 2.2 的 `tac`，不提前 `maintain`，不实例化、不留条件、不发上限 warning。成功按通常严格 `END` 关块；搜不到仍是原目标，走原有未证流程。不得用可留下条件的 proof method。
- 开块的状态留作编辑输入，不在原处改写。空 `Have` 只有本次实际试证并完成真 `END` 才记自动完成；临时 `sorry_end_all` 不是成功。
  在 `Have` 的 pending goal、未完成判定与展示中使用这个结果，不显示虚假的空证明或待证目标；不改变 `opening()` 对树形的判断。上游刷新、插入、删除、取消都按实际状态重置。
  转移已有子树后用现成的 `_recompute_id()` 递归修正 ID，保证删除最后一步会刷新正确的父节点。保留开头使后来加证明步骤不必重开块。
- `request_lemmas` 创建全局 `Have` 后，声明与隐式固定变量的检查照旧。若 `is_proof_finished()` 为真，直接走 `WorkerYield.PROVED()` 的已有成功分支，不另派 worker。
- 记录由实际执行产生，不在 `assemble` 时从环境或最初 JSON 推断。保留五参数 ML `HAVE` 构造子与原编解码（插件也直接用）；旧记录不补试证或导入。
  新的内部操作只记录实际需要的差异：要复现的自动导入路径随 `HAVE`，空块全证成功随相应 `END`。已关闭或无关时不要求新接口。两处记录都以真执行为准，不能把暂跳记为证明。见 3.5。

### 3.4 `Have` 的导入与 E 的接口

- `gen_HAVE'` 的收尾 `CB`：照常 `Proof_Context.export`，由 2.3 一批 note 与提取，取返回的实际定理与上下文。符合 3.2 时才按原 binding 调 E。`auto_apply` 只照旧分类原 fact，不逐个作用于副本。
  不在 `binds` 上加导入 attribute（`fakes` 也跑这些 attribute），不在开块时预先导入，不为导入再开一次 `Proof.have`、重证或再提取 `K`。
- E 的接口（`contrib/concept` 93e7ae4）：`Concept_Import.import_facts : (binding option * Position.T * thm) list -> Proof.context -> (string * thm list) list * Proof.context`。
  调用者已 export、note、extract。Isar `gen_use_concept` 的 `after_qed` 也走它：按顺序 `import_at`，最后一次 `Concept_Reasoner.extract_concepts []` 只处理副本声明留下的结果。
  返回 E 内 `Proof_Context.note_thms` 实际给的全名（带 `local.`，如 `local.K.monoid.twice`）与定理。是本次绑定记录，不表示都新增或短名都可解析。Isar 取上下文，不改其允许遮蔽的行为。
  - 一条 concept fact 往往给多条，经 concept 里的实例得到的也在内（如 `local.K.monoid.sub.monoid.twice`）。
  - 匿名、theory 里已有 import site、这个证明里已处理过的组、空输入，都返回空列表。匿名导入也算处理过：之后具名导入同一组不补名字。
- 名字冲突（Fable 裁定）：在临时上下文完成一次导入；真冲突时整条 `Have` 失败，既不公布 `K` 也不公布部分导入。指出冲突名，让 agent 可改用新名字，不改名、不降为匿名、不另试。`K` 本身沿用普通 `Have` 的规则。
  复用 locale 的证明上下文前缀检查，只在确实绑副本时占用前缀，覆盖嵌套作用域与两种先后次序。未绑副本不占前缀。
  对返回的绑定查已有同全名、同批真实重复全名；再核对导入前后 Isabelle 对每种可用写法的实际解析及绑定身份，包括局部与全局、嵌套的中间写法。不要只测 `K.group.foo` 与 `K.foo`，不比较命题、不扫描全部 facts。
  写法这样列：`Name_Space.the_entry` 的 `suppress` 标出全名里哪几节可省，去掉它们的各种组合，逐个用 `Facts.intern` 在导入后的上下文里读，读到本次绑定的才算。
  省略不是任意组合（E 实测：`S.sub.twice`、`S.sub.monoid.twice` 可用，`S.monoid.sub.twice` 没有这个名字），而 Pure 列写法的 `make_accesses` 没有导出，所以由 Isabelle 的解析来筛，不另写它的规则。
  原有短名仍解析到原绑定不算冲突。同批 `K.group.foo`、`K.monoid.foo` 按 E 7.4 由更具体的一条占短名，不算冲突。Isar 的遮蔽语义不改。
- `Have` 照旧只展示 `K`，不自动展开副本列表。作用域到当前外层块结束。副本按名 `query` 要实测；不承诺每个名字都有副本。

### 3.5 编辑、回放与错误

- `END`、AoA 暂跳证明的 `sorry_end_all` 都从同一 ML 收尾得到后继上下文。暂跳时与 `K` 同样只在暂时上下文生效，不能让未完成的证明变成完成；用 `is_proof_finished()` 检查，不看节点 `SUCCESS`。
  在 `Have` 自己的证明内不能提前用本次 `K` 或副本。amend、补前提、删除、上游刷新、worker 所见作用域都从相应输入状态重算；不共享可变导入记录。
- 导入失败与未证完分开：在 ML 与 RPC 之间用可辨的失败类别，不匹配报错字符串。真 `END` 的导入失败不能走 `_skip_proof` 重试。暂跳中的导入失败同样作为节点失败，不能逃出或当成成功。保留中断与 breakdown 的原有处理。
  新的 agent 可见报错在实现时拟、逐字批；不改已有适用文案。
- 处理 `GlobalEnv` 的已有刷新问题：全量、增量两路若全局声明失败，保留失败节点，取消后续全局声明。用原来只做 clone 的 footer 发布失败前有效的上下文，不对 `GlobalEnv` 本身做 `sorry_end_all`。
  清掉取消的后继输入中残留的旧绑定（取消只清输出还不够），从这个有效上下文经 `Root` 刷新各目标。普通目标间仍不互相刷新。不让按步查询和 worker 继续看见过时的副本。
  Python 的 `GlobalEnv` 汇总变量、类型变量、fact 时也只取同一段有效声明，遇第一条失败即停。成功登记但暂跳证明的声明仍在，失败声明与被取消的后继不在。
- 配置照 `Tactic` 先例限制新请求与记录的生成，不限制已记录证明的回放。`REPLAY` 重现记下来的 locale 操作、自动导入与全证，不能因当前开关不同删除仍有效的缓存。
  缺少所需接口或记下的证明做不到时才回放失败，不能悄悄降级或另搜证明冒充回放。不改缓存键与清理机制。Python 组装验证和 ML 的 `aoa_replay` 都要覆盖。

### 3.6 `CASE_SPLIT`、`INDUCT` 里规则挪到前面的 concept 前提

清点：`ai-artifacts/concept_A_minilang_2026-12-17/survey_cases_concept_goals.md`，下称"清点二"。

- 现状：
  - 规则里没有 fact 填的 concept 前提，方法把它们挪到最前面作子目标，不带 case 名（B 区文件第 10 节；CT `Rule_Cases.concept_consume`，`Tools/induct.ML` 594、893）；
  - Minilang 把前 `k` 个子目标做成 `Prem0…` 块，其中前 `L` 个就是这些 concept 前提（`prepare_rule` 2929–2967，`k = p + L`）；
  - 今天没有自动化碰它们：induct 的 simpset 从 `empty_ss` 建，里面没有 concept 的 solver（清点二 Q5）。
- 做法（作者 12-17，与 3.3 同一条规则）：对这 `L` 个子目标各试一次 2.2 数据里的 `tac`（不留条件的搜索）；证完的消掉，证不完的原样留下。
  - 与 simp 的 solver 是同一种搜索；常见的情形（concept 块里定义的归纳谓词，规则带 `C S`，而 `C S` 在上下文里）agent 不再为它花一步。
  - 结论里有 schematic 变量的不试：`Term.exists_subterm is_Var (Logic.strip_assums_concl g)`，与 `concept_condition`、`unconditional_tac` 的惯例相同（复查 F3）。
    这样，入口总走它直接的那一路，只作用于第 i 个子目标：关掉它或失败，不碰别的。
    这样的块今天被 `check_blocks` 拒绝（2525–2547），agent 先用 `xwhere` 实例化（`analyze`、`format_analysis`）；跳过就是保持现状。
- 位置：`apply_rule` 的 `run` 里、方法的 tactic 之内（2975–2976，`CASE_SPLIT'` 与 `INDUCT'` 共用）：
  - 方法的 context tactic 之后接 `Seq.maps_results (fn (ctxt', st') => TACTIC_CONTEXT ctxt' (solve st'))`，
    `solve` 是 `EVERY (map (fn i => TRY (tac ctxt' i)) (L downto 1))`，从后往前试，下标不乱；
    照 Pure 的 `CONTEXT_THEN_ALL_NEW` 与 CT `induct.ML` 900–903 的写法，`ctxt'` 带着方法存的 case，`CASES'` 照旧从它读（复查 F4）；
    不直接用 `CONTEXT_THEN_ALL_NEW`：它会试每个新子目标，case 的子目标也在内；
  - 不能放在 `apply'` 之后：`raw_apply` 在 tactic 一结束就把子目标数（`Goals`）报给 Python，Python 照它建节点，一次操作只收一条 `Goals`（清点二 Q2、Q3）。
- 记账：
  - `method_run` 加一格 `L`（`prepare_rule` 2964、`unpicked` 2990、`CASES'` 2552 的模式）；
  - 按降序记录实际消掉的原始下标，每一步由 `Thm.nprems_of` 减一判定。取最终选中的方法结果，不混入被放弃的候选或分支。`k` 减去这份表的长度；
  - `N`、`stored`、`tail`、`check_blocks`、IH 的起名钩子、`CB` 都不变；剩下的前导块重新编号 `Prem0…`。
- AoA 新执行：随唯一一次的 `Goals` 把这些原始下标交回；`assembled_beginning_opr` 在列表非空时才扩展记录，用共用编解码。不只记个数。
  回放旧记录不自动消除，否则原来 `Prem0` 的证明与 `NEXT` 都会错位。新记录只消记下的那些，下标不合法或未能全部复现则失败，不能多试别的前提。与 `Have` 开关无关。
  按通常规则选择确定结果，再对这个结果核对记录。不相符就终止回放，不在 `try_all` 会捕获 `OPR_FAIL` 或 `ERROR` 的位置抛这类错误，也不能以 tactic 失败换下一候选或分支。
- 向上游加、删事实可能改变块数。`SubgoalMaker` 从有子块变到无子块时，丢掉旧子节点前将新开头状态 `s0` clone 到 `_state_before_ending_`，清掉过时的 case 信息（含 `case_tvars`）。
  首块变化时不能把原首块的变量名套在新首块上；按默认名取得新布局，再用已有的 case 变量对照逻辑。不能把旧 `Prem0` 的步骤静默转给原 `Prem1`。
  即使子块数相同，也先比较两次消掉的原始下标。如 `[1]` 变为 `[2]`，虽都有 `Prem0`，实际留下的不是同一前提。按原前提对应复用，无法对应的证明不能沿用；回归测试覆盖这一例。
- 即使 `L > 0` 也先查 2.2；旧包可能有识别前提的功能而没有登记新接口，此时新执行不试、不改 `k`。
- 时间算在命令的 `timed_OPR 10` 里；不留条件的搜索剪掉每一步留条件的路，证不出时比 proof method 停得早。
- B 区文件第 10 节"proof method 不自动消 concept 前提"（作者 2026-11-10）不变：这是 Minilang 在调用方法的同一个 tactic 里、自己加的一步，Isar 用户看到的不变。

## 4. xOF

### 4.1 做什么

- 2.2 的数据设了时，Minilang 的两处 xOF 都调数据里的 `Rule_Attributes.xOF`：
  - attribute `xOF`（`Minilang.thy:117`），AoA 的 fact 引用经 `read_fact`（`agent.ML:2114`）与 `Attrib.eval_thms` 走到它；
  - SPECIALIZE（AoA 的 Derive）在 ML 里的直接调用（`proof.ML:3798`）。
- 参数分工：
  - `concept`：提供方用 Pure 的四个函数（`Concept.is_concept_prop`、`fill_premise`、`copy_rule`、`iff_premise_count`，INDEX 5.5）填好；
  - `prove_premise`：SPECIALIZE 给 Minilang 现在填不上时最后去证前提的那一步（insert_tac 加 fast_mepo_tac，`aux.ML` 184 行起）；attribute 给不证；
  - `too_many`、`unfilled`：沿用 Minilang 的报错格式和 `Unify_Diagnostic`，不重跑 stock 从左到右找第一个不能统一的参数的扫描，避免归错到已成功填入的后代 fact。
    用 `unfilled` 的 `i`、`read` 取原编号，用 `fact` 与 `Thm.prem_of current at` 诊断实际失败处。attribute 参数保留 token 位置；已解析的 SPECIALIZE fact 用 `Position.none`。
- concept 的做法照旧经 Pure 的三个钩子、按 theory 起作用（INDEX 5.4 末）：钩子的登记在 session `Concept` 的 theory 数据里。
- 照用、不另拟：给 concept 前提一条够不着它的 concept fact 时，concept 的钩子报 concept 已批的拒绝文字（`Concept_Package.refuse_fill`，`concept_package.ML` 1199–1214），
  agent 看到的是它；这时 SPECIALIZE 不再试 `prove_premise`（钩子在退到 `prove_premise` 之前报错）。这是第 4 节要的 concept 做法本身（复查 C2）。
- 数据没设时（没有 `Concept` 的 theory；stock Isabelle），两处照旧用 `Minilang_Aux.xOF`，不改它。
- 不复制 `rule_attributes.ML`，不搬它；它留在 `contrib/concept`，归 A 区。

### 4.2 同名的 attribute

- 有 `Concept` 的 theory 里有两个 attribute 叫 `xOF`：Minilang 的与 session `Concept` 的（`concept_package.ML:1296`），短名读到哪一个由名字空间定。
- AoA 拼给 ML 的文字（`model.py` 的 `_of_clause`，`for_pack=True`）改写 Minilang 那个的长名；长名实现时实测。agent 看到的显示用 `OF`，不变。
- 存进 `min_script` 回放的文字若也是这一段，回放读到的也是 Minilang 的那个；实现时核实。

### 4.3 切换前的比对

- 逐条比对 `Minilang_Aux.xOF` 与 `Rule_Attributes.xOF` 的行为，差异列出报作者：
  - 没有 concept 前提时（例如填不上时用 rulify 过的 fact 再试；报错文字）；
  - concept 前提给了一条够不着它的 concept fact 时：报 concept 的拒绝文字，SPECIALIZE 不再试 `prove_premise`（4.1）。
- AoA 的测试（`test.py` 里 17 处 xOF）照旧通过；第 5 节的新 session 里，同样的用法经 `Rule_Attributes.xOF` 也通过。

## 5. 测试

- 回归现有 Minilang 与 AoA 测试。独立测试 session 同时 import `Minilang_AoA` 与 `Concept`，另放独立 ROOT，不在公共 ROOT 加跨包依赖。
  实验放 `ai-artifacts/`；正式新增文件提交前逐个请作者批。golden YAML 未批不动。
- 状态的造法：Minilang 的测试在 lemma 里经 `min_script` 跑，或建在 `Proof.init` 得到的上下文上；不用 `Named_Target.theory_init` 或 theory 层的 `\<^context>`：
  那里 `is_stmt` 不成立，第 2 节什么都不做，测试会在现状下也过。
- 每个检查只查交 fact 才有的效果，不查交进去的那条 fact 本身。
- 交 fact：
  - HAVE、OBTAIN、INTRO、CASE_SPLIT、SPECIALIZE 各得到一条 concept fact 后，它的父 concept 的 fact 可用（intro table）；
  - 带 `⟶`、`∀`、`∧` 的 fact 同样；
  - 不是 concept fact 的条件 fact（如 `x ∈ H`、COMPUTE 得到的等式）进查找表，simp 靠它关得掉条件；
  - HAVE 的 `if` 假设在 HAVE 的证明里可用；
  - `lemma assumes "group G"` 起的 Minilang 证明，开头就能用这条假设拆出的东西；
  - 次序：同一条命令的两条前提换个次序，结果相同；用一个进表的样子依赖同一条命令给的 concept fact 的条件（带 source 的实例，或带条件的 simp 规则）。
- 配置与 schema：默认值、四种组合、同进程两个 runtime、各 driver 实际发出的 schema 与解析；`Have` 不变，`Instantiation` 的其他引用有效，禁用的操作不能提交。
  locale 开启时无假设、未知名字、同名 concept、原协议回放照旧。关闭 `AoA_auto_use_concept` 单测第 2 节、3.6 及第 4 节仍工作。
- AoA `Have` 走真实 Python 树及 ML 记录，不能只测 `interpret_i`：
  - 自动全证、只能留条件、没有方案、普通目标；验证目标本身、自动 Intro、显式正确和错误子证明、继承/替换/增删证明步骤；
  - `K` 绑定一次，证明体内看不到它。外层验证实际导入的 `K.foo`、按名 query、只显示 `K`，及 E 第 9 节的 `simp` 例与关闭开关的对照；
  - 局部固定变量、变量结构、只绑定 `K`、已处理过的组、先有条件再无条件、显式及隐式泛化、复合命题、`auto_apply` 两值、其他 fact 来源；
  - 同全名、同前缀、可省 concept 段后短名相同，按 Isabelle 实测前后指代。导入报错在真 `END` 与暂跳、全量与局部刷新均不吞、不重复、不带出部分结果；
  - 先暂跳再补证、补前提、删改与撤回、worker、外层隔离。组装后验证、两层缓存与 `aoa_replay` 的新旧记录、开关改变与缺接口。禁止真 LLM 调用。
- `CASE_SPLIT`、`INDUCT`（3.6），用 concept 块里定义的归纳谓词的规则：
  - `C S` 在上下文里：那条 `Prem` 块消失，报给 agent 的 `Goals` 数等于块数；
  - `C S` 证不出：块原样留下；
  - 结论里有 schematic 变量：不试，与现在相同；
  - 规则剩两条 concept 前提，第一条证不出、第二条证得出：留下的那条重新编号为 `Prem0`，`k` 少一，`Goals` 数等于块数；
    `INDUCT` 时 case 块的名字与 `IH` 照旧（复查 F5，守住 3.6 里 `ctxt'` 的传法）。
- 2.2：无 dispatcher、仅 dispatcher、旧包无登记、双方同在（各自先加载、分别从父 theory 到达、两条已连接分支合并）；类型不合必须在加载时报错。检验行为，不只查 `SOME`。
- xOF（第 4 节）：
  - Derive 用一条后代的 concept fact 填祖先 concept 的前提（如 `monoid.assoc` 配 `group G`），跨类型时沿 major parent 的 view 填；
  - 经 `read_fact` 的 fact 引用 `r[xOF …]` 同样；
  - 两个同名 attribute 时，AoA 拼的文字读到 Minilang 的那个（4.2）。
  - 第一个参数靠后代关系填对、第二个填错时，只诊断第二个（`Xof_Test.thy` 的例子）。
- 复查的回归边界：
  - 原生自动提取已开启时不重复手交、INIT 不扫描。默认手动模式仍按批；
  - 全局 `Have` 从成功改到导入失败，目标、worker、取消的直接后继查询都看不到旧副本，改正后恢复；转移子树后按新 ID 删除最后一步；
  - `request_lemmas` 用假 worker 计数，全证时不派、未证时派一次。两层缓存关闭写入，切换选项后旧证明仍可用，不被清除；
  - 旧 case 记录显式证明 `Prem0` 再 `NEXT`；新记录只消第二项，回放时第一项新变得可证也保留。两块变一块及反向、首块参数个数不同、剩余块重编号均对照从头构造与组装回放。
- stock：另用 pristine 验证无 dispatcher，不能用迁移后的 concept-stock 冒充。核实 Minilang 与 AoA 的编译、回归。构建遵守授权范围。
- 量时间：2.5 的三种设置；2.2 连接一次与查找的时间；3.6 失败的试证对照 10 秒。`Have` 另量空块试证、收尾导入、暂跳、编辑重跑与回放（墙钟和 CPU，列绝对基准）。
- 代码评审照惯例。

## 6. 依赖与协调

- 3.4 的 `Concept_Import.import_facts` 由 concept E 实现并测试（作者 2026-12-20 13:06:40 UTC：「授权 concept E 会话实现并测试 Concept_Import.import_facts」），`contrib/concept` 93e7ae4，已推送。
  `use_concept` 与 `use_concept_cmd`（`15c0486b`）保留，Isar 不加 AoA 的限制。
- dynamic dispatcher 会话负责既有探针及对应 Pure/HOL 接口、发行依赖下限、补丁依赖链迁移协调。Concept 的 `search_visibility`、`conditional_pat_completeness`、`abbrevs_element` 三个父基线须一起合并。
- 2.2 的登记由 concept B2 在 concept 的 Isabelle 树带上 `dynamic_dispatcher` 之后写，动代码前由它另向作者要令；不与既有探针合并。本会话与 dynamic dispatcher 会话切换 Minilang 文件前互相通知。
- INDEX 5.4、5.5、7.3、7.4 与"待定"第 4 项已由 B2 照本计划改好并推送（MLML b2b63044）。
- `isabelle-patch-feature` 第 4 节与 `DYNAMIC_DISPATCHER_PLAN.md` 第 6、7 节：先有 dispatcher 与提供方登记，再切客户端。不要为 Minilang 改 Pure、手工合并基线或改动其他项目的试编译。
  2026-12-20 核对：本地 `Performant_Isabelle_ML` 已含 `7e0a61b` 的 `library/optional_feature.ML` 与 `0e7e482` 的 stock 上下文释放修正。客户端语法缺失不是 `NONE`。
  当前 Isa-Mini 的传递依赖仍允许缺该语法的 `v0.3.0`。切换前确认公共库已发含上述修改的版本，发行依赖下限覆盖它；不能要求 stock 安装 dispatcher 补丁。
  2026-12-23：CT 已到 `67a3194`，带 `ML/dynamic_dispatcher.ML`；dynamic dispatcher 会话把 Minilang 原有的两个探针改成了 `optional_feature`（`Rule_Cases.concept`、`Induct.candidates`，Isa-Mini a80eb23）。
  record 的五项里 `extract_concepts`（8414991）与 `import_facts`（93e7ae4）已有实现，`Concept.minilang` 仍未登记。
- A 区：`rule_attributes.ML` 文件头关于共用源码的说法照第 4 节修正。提取代价的改进交 B2。
- Minilang 的代码：作者下令才改；改之前通知 "Minilang Upgrading" 会话（README）；Isa-Mini 工作树里别人未提交的改动不动。

## 7. 待定

- 接入前与各维护方核实 2.2、3.4 的提供方登记、可用版本与切换时机；旧包无登记时照 2.2。变更依赖另需授权。
- 新增 agent 可见文字实现时拟、逐字批。
