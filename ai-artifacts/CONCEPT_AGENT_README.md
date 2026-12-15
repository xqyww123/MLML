# concept 的 Agent readme

- 设计以八份最终设计文件为准：`CONCEPT_DESIGN_INDEX.md`（入口；设计原则 1.5、跨区的规则第 3 节、术语表第 4 节、架构与 Minilang 依赖的接口第 5 节、文案的通用规则第 6 节）与各区文件。
  维护者写在各自的文件头；有影响某区文件的裁定或发现，告诉它的维护者。
- 各份 `CONCEPT_*_PLAN.md` 已冻结，只作来历、测试与测量的记录；新的决定由维护的会话手写进对应的最终文件（只写设计），来历记在各自的备忘里。
- 本文件只收工作方式上的规矩，与最终设计文件不一致时以最终设计文件为准；`CLAUDE.md` 已有的不重复。每条的出处与作者原话在本文件的 git 历史里。
- 开工前通读；拟用户可见的文案、起名字、改设计文件之前，再读本文件第 1 至 3 节与 INDEX 第 4、6 节。

## 1. 文案

- 新的用户可见文案、改已批的文案，都要作者逐字批；TAT 给 agent 看的文字同样。
- 已批的文案在它仍然为真的情形里一字不改，新情形只加变体。
- 已批的文案与后来定的规则不符时，先列出、逐句请作者批改；他批之前代码里的文案不动。
- 报批：单复数两版一起报；放在一轮的最后一条消息里、停下来发；每句只印一次，放进代码块。

## 2. 术语

- 词义与写法以 INDEX 第 4 节为准；代码、注释、英文文档一律用其中的英文写法；不另造词。
- 行文里术语用英文（notation、type pattern、trigger head、syntactic 等），不译成"记法""类型模式""句法"。
- higher-order pattern 只指 Isabelle 的那一类（`pattern.ML`），不拿它叫以 schematic 函数变量为头的项。

## 3. 决策

- 引作者的话逐字，带日期与 UTC 时刻；时刻先查（`date -u` 或转录），不凭记忆估。作者常在几十秒内改发同一条消息，取最后一版。
- 问句不写成定论；会话提出而作者没有明确批的，写明是谁提的。
- 归作者亲自定的：偏离他说过的设计；改变用户写什么或看到什么的；用户可见的文案；"用户因此得不到什么"的限制（实现上的方便不是限制的理由）；
  功能上的代价，每条他亲自签收，agent 不替他接受、不替他判"少见"。
- 作者把一件事的决策交给 Fable agent 时，Fable agent 定了就是定了，它接受的代价也不再拿给作者签收
  （作者 2026-12-15 03:43 UTC：「既然是交给 Fable agents 了，就不用我定了，我是把决策交出去了」）。
- 其余的自己定：实现层面的取舍自己定，拿出优雅的做法；定不了的交 Fable agent（提示不带倾向），它认为必须作者介入的才拿给他。
  自己定的与 Fable agent 定的写进文档、标明谁定，不逐条报。
- 作者不读整份计划：整份计划交方案评审，只把要他决策的问题拿给他。
- 评审之后：不需要讨论的照裁定改、送复查、报做了什么；需要讨论的（改设计、改用户写什么或看到什么、功能上的代价、文案）一条一条讲。
- 请作者定事：先一句话说清在讨论什么，从零讲，例子每一行写出，不用代号。
- 新定的决定写进设计文件之前要作者准许，记下许可的原话与时刻；每次的许可只管那一次。
- 改设计文件：只手改（不用 sed、`replace_all`）；新的决定另起一行，不往长行后面接；删掉的条目编号不复用、不重排；
  写完自己通读，再让 Opus agent 校读，查决策有没有落下或漂移。

## 4. 分工

- 代码：concept A1 `concept_type.ML`、`concept_package.ML`、`concept_search.ML`；concept B1 `concept_reasoner.ML`、`forward_loop_detection.ML`、`concept_fact.ML`；
  concept C `concept_instance` 命令；concept D `concept_notation.ML`；concept E 导入的文件。往 `Concept.thy`、`ROOT` 加 `ML_file` 行之前在会话间说一声。
- 不碰：共享树 `contrib/Isabelle2026`、ICSE27*、`contrib/light_locale`。别的会话的代码要作者下令才改；Isabelle 源码的改动要作者点头；提交只暂存自己的文件。
- Minilang 依赖的接口（INDEX 5.5）名字与类型不变；要改它们、或改 `contrib/Isa-Mini/library/aux.ML`，先通知 "Minilang Upgrading" 会话；改 Minilang 的代码要作者下令。

## 5. 设计上的做法

- 原则本身见 INDEX 1.5；Config 选项的现行值见 B 区文件。
- "少做"不是理由：写推荐理由时逐条自问，把它换成"这样省事"还成立吗？成立就删掉，只留功能、性能、统一、可靠、优雅上的理由。
  - 为省事的折中不取（搜两遍、失败后重搜、能做三层只做一层）。
  - 说"材料上量不出收益"之前，先问这份材料量不量得出。
  - 给设计小组与评审的任务书写明："改动少"不作为取舍的理由。
  - 不为少见的情形加重机制仍然成立，但要拿出"少见"的证据。
- 选前向要有充分的理由、写进文件、最好有测量；测量要覆盖用不到这项前向工作的证明。
- 时间开销不设死门槛：量到的不论大小都报作者，由他定。
- 不在 concept 里做的写法检查记进 `CONCEPT_TAT_NOTES.md`，交给 TAT。
- 原型与测试里不启用 dot syntax：结构与 field 写成普通常量（`group.sub G H`）；块里块自己的结构照常裸写。

## 6. 实测得来的注意事项

- `rewrites` 是外层语法的关键字：`thm rewrites` 报错；写全名 `L.rewrites`，或给短名加引号 `thm "rewrites"`。
- 两边相同的改写规则（`c = c`）登记为 simp 后，`simp`（连同 `simp only:`、`unfolding`）在含它的目标上不返回。
- 前提与结论相同的规则作 `intro!` 或 `dest!` 之后，`safe` 不返回。
- 带两条前提的 `[intro!]` 规则抢在不带前提的 `[intro]` 规则之前：`auto` 留下它拆出的子目标，`blast` 失败。
- Main 已有 locale `semigroup`、`monoid`、`comm_monoid`、`group`：`concept monoid` 之后，`interpretation monoid …` 作用在 locale 上，`context monoid begin` 打开 concept。
  叫 `order`、`ring`、`lattice`、`field` 的 concept 同样，要 class 得写 `context Orderings.order begin`；与 Main 的常量同名的谓词印成长名 `Lib.monoid G`。
- 两个 theory 定义同名的 attribute，同时 import 两者时不报错，短名静默地解析到 import 列表里后一个的。
- theory 合并会把一个 theory 撤掉的产生式带回来：`no_notation` 之后自己再声明 `infixl "+" 65`，与只 imports Main 的 theory 合并后 `term "x + y"` 报 "Ambiguous input"。
- 包在"试一下、失败了不中断"的调用里跑的探针，没有报错不证明它试的东西成立；要看输出。
- 封死的名字裸写时读成自由变量：测试检查读出的结果里不含那个常量，不检查"解析报错"。
- `Name_Space.mandatory_path` 一次只加一段，`group.sub` 要逐段加（`name_space.ML:493`；没有记是否实测）。
- 让 locale 以它自身为参数做 interpretation，会造出循环的 simp 规则，`by simp` 空转。

## 7. 测试、构建、提交

- 不跑变异检查，代码评审要求的变异体也不跑；测试够不够由代码评审判断。
- 构建授权按会话给；子 agent 不构建。构建、起 Workflow 或多个 agent 之前先看本机是否空闲。
- 构建：`-o threads=8`，一次一个，`systemd-run --user --scope -q nice -n 19 choom -n 1000 --`，不加 `-c`、`-f`；
  concept B1 在 concept 的私有树里构建时包在 `flock ~/.isabelle/Isabelle2026-concept/build.lock` 里。
- 构建被 `timeout` 掐掉之后 `poly` 还在跑：用 `systemctl --user stop <scope>` 清掉；会循环的测试用 `Timeout.apply` 包住。
- 后台任务：构建直接作为后台任务跑，不套 `( … ) &`；等进程用 pid 文件与 `[ -d /proc/$pid ]`，不用 `pgrep -f`；
  作者不在而后台还有任务时不要结束一轮，完成通知只在一轮进行中才收得到。
- 源文件没变时只换选项（如 `-o parallel_proofs=0`）不会重跑，要动一下 theory 文件。
- 测试：
  - 放进 `contrib/concept/tests/`，每区一个 session（`tests/ROOT`），跟代码一起提交；`contrib/concept/ROOT` 不提它们，开发者用 `isabelle components -u contrib/concept/tests` 登记一次。
  - 结果写进 theory 旁边的 `NAME.out`，不进 git；每条检查失败就让构建失败；负例的文案逐字比对；测试之间不共用全局计数器。
  - 新加的测试要在加载了 D 区（session `Concept`）的情况下通过。
- "实测"写明谁测的、探针在哪；读源码得来的与跑出来的分开标。
- 讨论或设计小组：几个提示词相同的 Opus agent 各自作答，再由一个裁判汇总或比较。
- 不提交：探针、`ai-artifacts` 下的测试 theory 与量到的数、评审与讨论的记录、决议文件、`*_LOG.md`。
- 提交要作者下令，新文件逐个批。只推 origin；推之前 fetch，`origin/main..HEAD` 里有别的会话未推的提交先问作者。
- memory 要作者明说可以才写，用英文写。

## 8. 已作废的

- 除 concept 本身外没有 record extension：`C.truncate`、`C.more`、`C_scheme`、`C.extension`、`truncate_cong`、实例里的 `more = …`、通用关系 `sub C G G'` 都已作废；冻结的计划里靠它们的地方不照着做。
- notation 的来源以 INDEX 3.2 为准；assumption destruction 与 notation 无关。
