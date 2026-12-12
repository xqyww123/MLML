<!-- 专项计划；写的人：会话 concept B1；2026-12-08；未提交 -->
# concept 专项计划：不生效的注册怎样出声（Pure 的一个通用事实与包里的判据）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_D_NOTATION.md` 第 11 节为准；本文件不再改，只留作来历、测试与测量的记录】

- **这份计划管什么**：concept 的 attribute 在它不生效的地方被施加时，哪里印 warning、哪里报错；为此在 Pure 里加的一个通用事实；包里据此写的判据。
- **它与入口计划的关系**：要求与文案在 B 区入口计划 `CONCEPT_FACT_ENTRY_PLAN.md`「local context 里的声明」一条（concept B2 维护）。
  那一条的"机制"部分由本文件取代；本文件通过之后，concept B2 把那一条改成指向这里。
- **作者的命令**（会话 concept B1）：2026-12-07 14:01:06 UTC「我认为这是一个好主意，需要写专项计划文件，走方案评审」；
  2026-12-08 00:40:39 UTC「已经切到 Fable，请你来写」。
- **维护**：concept B1。
- **状态**：设计经两轮方案评审通过（`ai-artifacts/concept_local_context_warning_plan_review_2026-12-08/verdict2.md`；
  第一轮不通过之后，作者交一个 Fable agent 重新检查他的决定，本文件照那个决定改写，第 1 节末）。
  作者下令构建；已实现，探针与第 6 节 0 处不同。
  代码评审（`ai-artifacts/concept_B_item3_code_review_2026-12-08/verdict.md`）：Pure 与包的代码没有问题；测试的三处漏洞与几处小改已照改、通过（第 6 节末）。
  **已提交并推送**（作者 2026-12-09「可以」）：Pure 是 isabelle-patched `9e3f104`（分支 `Isabelle2026/concept`，只有第 4.4 节的三个文件）；
  包与测试是 `contrib/concept` `0853c4d`（在 item rules 的 `2131ab4` 与别区的两次提交之上；测试 session `Concept_Reasoner_Test`，`tests/Reasoner/Local_Context_Warn_Test.thy`）。
  concept E 拿导出的 `on_level` 换掉 concept_import.ML 里自己的那一份。
- **标记**：【已定】作者批过或作者交 Fable agent 定的；【自决】包内部的实现，本会话定。
  「」里是作者原话，时刻都是 UTC，都在转录里核过（带插队消息），引文前写会话名。
- **事实的标法**：[读过 文件:行]、[跑过 输出文件]、[推断]（从读过的代码与跑过的输出推出来的，没有直接跑）。
- **行号**：`Pure/` 指 `contrib/concept/worktrees/Isabelle2026-concept/src/Pure/`，concept 私有树 `08cd16b`（上面有 concept D 未提交的 proof_context.ML、toplevel.ML 两处改动，与本计划无关）；
  `contrib/concept` 的行号是 `6d8054d`；"port" 指 `ai-artifacts/concept_B_prototype/port`。

## 0. 摘要

1. **要求（已定）**：concept 的注册在它不生效的地方不许不出声。用户直接写在证明里的报 error，其余各处印 warning。
   作者的限度：不为几个 warning、error 多改 Isabelle；要改，改成通用的功能。
2. **难处**：一个 attribute 在一次施加里只看得到一个 context。
   Isabelle 把同一条声明在许多 context 上施加许多次（试算、local theory 各层上的重复、locale 被激活时的再施加、bundle 的带入），其中只有一次该出声。
   Pure 今天给 attribute 的两个标志（visible 与没有导出的 `really`）分不开 bundle 带进 local theory 的那一次与各层上的重复。
3. **做法**：Pure 在每次施加声明时说明这次施加是替谁做的：调用方自己、bundle 单独带进这个 context、locale 存着的声明再施加、试算后丢弃。
   它把 Isabelle 已有、没有导出的 `really`（两个值）扩成四个值并导出。18 行，3 个 Pure 文件；Isabelle 现有的行为不变（第 4.5 节）。
4. **包里**：一条判据 `speaks`（第 5 节）读这件事，加上包今天已经读的可见性与 `redeclaring`，决定一次不生效的施加出不出声。
5. **出声的**：作者自己提过的每一处：locale、class 里写的声明与 `unbundle`；bundle 的每种带法（`includes`、`opening`、`include`、`including`）；证明里写的（报错）；证明里的 `interpret`。
   **不出声的**（代价，第 3 节）：一个 locale 存着的声明在 local theory 的层上被激活的几处：块里与 locale 里的 `interpretation`、`sublocale`、`subclass`、import、重新打开 locale。
6. **剩下要作者下的令**：第二轮评审之后，取用与构建（第 8 节）。

## 1. 要求与作者的决定

- **不想办法让它生效，只报错、报警**（2026-12-05）：04:59:13「那我建议直接放弃 bundle，主要以合理的方式报错/报警就好」；
  05:10:07 对 locale、class、locale 的假设：「照 bundle 办，只报 warning」；05:15:43「我觉的就不要分了，就说不能在 the local context 下添加就行了？」；
  05:19:58 批了四句文字（入口计划 :1756-1760）。
- **不生效的注册不许不出声**（会话 concept B2，2026-12-07）：
  09:35:21「那我的意思是对任意在 local context 下的 concept_extraction 等注册都 warning，不区分是否是来自 bundle」；
  09:35:46「我说的 local context 还包括 proof context 例如 lemma 开启的」；
  09:39:07「我的意思是至少 warning, 但 error 也是可以的」。
- **哪里 error、哪里 warning**（同一会话）：09:42:45「可以的，按你建议来吧」，答的是「一律 error 有问题，建议除证明里直接写的那一处外都用 warning」。
- **证明里 `interpret` 带进来的只在 theory 里生效的声明：印 warning**（会话 concept B1，2026-12-07 14:58:45）：
  「为啥不印呢？印 warning/error 有什么坏处吗？我之前不都已经决策过了吗？怎么又拿出来？」。
- **文案**：照已批句式写的新句子不用再批（会话 concept B1，2026-12-07 15:05:32「不是，这些文案我之前都定过啊，你怎么又让我定？」）。
- **改 Pure 的限度**：
  会话 concept B1，2026-12-07 06:49:16「warning 而已，不值得 hack Isabelle」；
  同日 11:30:52「改 Pure 的话可以做成一个通用的机制吗？我不愿意为了一个特定的，只为这个特定的报警，而去改 Pure」；
  会话 concept D，同日 11:33:23「这个限定过于死，我的建议是尽量不改；要改的话要合理的理由去做通用的接口，而不能仅仅为了当下的 warning 去专门做特设改动」；
  会话 concept B1，同日 13:09:23「有尽可能通用的改 Pure 的方法吗？例如假设类似功能会在未来被别人需要」；14:01:06 称两件事的形状是「一个好主意」；
  2026-12-08「我一般的想法是不愿意专门为了几个 warning/error 去 hack Isabelle 太多。要 hack 最好也是通用地功能」。
- **不改 Pure 时的代价已签**（会话 concept B1，2026-12-07 13:08:51）：「好的，我签字，下面六处不出声」。它只管第 9 节的退路。
- **重新打开 locale 不出声**（会话 concept B1，2026-12-08）：「赞同不出声」。
- **Eisbach 定义的 method 里写的只在 theory 里生效的 attribute：在用处报错，照今天**（会话 concept B1，2026-12-08，对"照今天报错，可以吗？"答「好」）。
  这偏离"只在用户直接写在证明里时报错"的字面：method 的正文是证明的文字，要分开它得在 Eisbach 里加标记。
- **重新检查与决定**（会话 concept B1，2026-12-08）：「这一类问题我觉得你都可以交给 Fable agents 去做」
  「我之前的决策我感觉有些也不是很好，请让 a Fable agent 再检查一下」。交不交给 Fable agent 由他逐次下令（同日「否决。是否交给 Fable agent 必须我来下令」）。
  Fable agent 的决定【`ai-artifacts/concept_local_context_warning_plan_review_2026-12-08/decision_recheck.md`】：
  - Pure 只加第一件事（第 4 节）；此前两个 Fable agent 定的第二、第三件事（`decision_A1.md`、`decision_A2.md`）不要了（理由在第 11 节）。
  - 他上面的各条决定都保留。"warning 而已，不值得 hack Isabelle"是限度，"不许不出声"是目标，"通用的接口"是越过限度的唯一条件：
    一处出声，要么包在 Isabelle 现有的样子下看得出，要么经一个本身通用的 Pure 事实看得出。
  - **`sublocale`、`subclass` 与 import 不出声**。concept B1 此前把它们记成作者定了出声，记错了：
    - `sublocale`：他的原话是 08:49:22「这个我记得我们之前讨论过（可能是在 bundle 的时候），我是希望出声的，但后来因为技术上的问题（我不想改 Pure 太多）似乎我们放弃了」，
      是回忆 bundle 那次；concept B1 只取了前半句。
    - import：他没有选"出声"。09:09:46「既然已经出声过了就不需要再出声了，对吗？」；10:35:08「如果要改 Pure 的话我的建议是能否做成通用的机制而非仅仅为了这一个 warning？」是带条件的问。
    - concept B1 也没有告诉他：照那个做法，每个往下继承的 locale 都会把整条继承链上存着的声明再印一遍。
  - concept B1 2026-12-08 向作者报了这次重新检查的结果与上面的记错，请他不同意时说。

## 2. 术语

- **施加**（application）：一个声明的函数（attribute 的，或 morphism declaration 的）在一个 context 上的一次调用。
- **working context**：命令自己工作的那个 context；对一个 local theory 就是 `lthy`。
- **存着的 context**（target context）：一个 local theory 为它的各层各存着的一个 context（Pure 的私有数据）[读过 Pure/Isar/local_theory.ML:130-147]；
  只有 `Local_Theory.map_contexts` 与 `Local_Theory.target` 往它们上面施加东西 [读过 :183-193、:273-281]。不是本计划接口里的词。
- **层数**：Isabelle 的 `Local_Theory.level`，一个 local theory 里叠着的 context 的个数（最底下的 target 是 1，每嵌套一个块加 1；不在 local theory 里是 0）。
- **`on_level`**：包自己的判断，一个 proof context 既不是证明体（`Variable.is_body`）、也不在陈述模式（`Proof_Context.is_stmt`）。本计划说"在 level 上"时指它为真；它与层数是两回事。
- **visible、really**：Isabelle 的两个标志 [读过 Pure/context_position.ML:42-55]。`really` 没有导出，只能经 `is_really_visible` 与 visible 合着读。
- **`redeclaring`**：concept 树的标志（私有树 7a981e7），`declare`、`lemmas`、`unbundle`、`open_bundle` 声明已有的 fact 时只放在 working context 上 [读过 local_theory.ML:257-266]。
- **两组注册**（包里按"在哪里生效"分）：
  - 在 theory 与证明里生效的：`[concept_intro]` 的添加、`[extract_concepts]`。
  - 只在 theory 里生效的：`[concept_extraction]` 的添加与删除、`[concept_intro del]`、`[concept_import_simp]` 的添加与删除（concept E 的 attribute）。
  - `[extract_concepts]` 与 `[concept_import_simp]` 算在要求说的"等注册"里：concept B1 照作者 09:35:21 的话判断，concept E 同意（入口计划 :1801-1808）。
- **local interpretation**：照 Isabelle 自己的判断，`interpretation` 写在不直接是 theory target 的地方，即 `Named_Target.is_theory` 为假的地方：
  theory 上的块里、locale 与 class 里（含 experiment）、concept 块与 instance context 里、`instantiation`、`overloading`、`bundle … begin` 里。
  它只施加到当前的块上，块结束就没有了 [读过 Pure/Isar/interpretation.ML:164-165、:227-230；named_target.ML:62、:80-85；generic_target.ML:247]。

## 3. 每一处该怎样

- **今天的代码**（`contrib/concept` `6d8054d`，concept_reasoner.ML:1602-1640）：只在直接写在一个还没有 interpretation 的 locale 里的声明处印 warning（读 `is_really_visible`），
  句子不是第 5.3 节的；在 class 里、在已有 interpretation 的 locale 里不出声；在 level 之外每次可见的施加都报错，读 locale 或 class 的假设时那一次也算
  （probe2.out:78、:165-167：陈述模式、可见、层数 0），所以今天 `locale … assumes a [concept_extraction]` 让命令失败。
  本计划改的：下表"本计划"一列的每个 W 都是新的，只有直接写在没有 interpretation 的 locale 里那一处今天就有；locale、class 假设上的 E 改成 W（测试 s13、s24 钉住）。
  这些都出自已定的决定（"locale、class 里的声明出声"；作者 2026-12-05 05:10:07「照 bundle 办，只报 warning」）【第二轮评审，verdict2.md 第 4 节】。
- 表里"退路"是不改 Pure 时的做法（第 9 节，没有实现）；"本计划"是做了第 4、5 节之后。W 是 warning，E 是 error；次数是每条规则的。
- "登记"指第一组（`[concept_intro]`、`[extract_concepts]`）在那里生效、不印。"裁定表"一列是 `ai-artifacts/concept_local_context_warnings_every_place_2026-12-07/verdict.md` 第 1 节的行号。

| 处 | 生效吗 | 退路 | 本计划 | 裁定表 |
|---|---|---|---|---|
| **用户直接写的声明** | | | | |
| theory 里；theory 上的块里；concept 块、instance context、`instantiation`、`overloading` 里 | 生效 | 不出声 | 不出声 | 1-3、N11 |
| locale、class 里（含嵌套块、experiment、`lemma (in L)`、locale 里的 `thm r [..]`、locale 或 class 的假设上） | locale 里不生效，到 interpretation 处生效 | W 一次 | W 一次 | 9、12、14-16 |
| 证明里（`have`、`note`、`using`、`simp add: r [..]` 等）、lemma 的假设上、`context … assumes` 与 `context … notes` 上 | 第一组生效；只在 theory 里生效的不生效 | 登记；后者 E | 同 | 17、17' |
| Eisbach 定义的 method 里写的（`method m = (rule r [..])`，证明里 `by m`） | 同上 | 定义处不出声；用处登记，后者 E | 同（作者定，偏离字面） | — |
| theory 里的 `thm r [..]` | 对任何 attribute 都不留下东西 | 不出声 | 不出声 | T |
| **bundle 带进来的** | | | | |
| 定义 bundle | 存着 | 不出声 | 不出声 | 4 |
| theory 里（含 theory 上的块里）的 `unbundle b`、`open_bundle` | 生效 | 不出声 | 不出声 | 8 |
| locale、class 里的 `unbundle b`、`open_bundle` | 同 locale 里的声明 | W 一次 | W 一次 | N8 |
| `context includes b`、`lemma includes b`、`context L opening b`、locale 里的 `context includes b` | 不生效 | **不出声**（已签） | W 一次 | 5、6、N1、N9 |
| `locale … opening b`；`class … opening b` | 不生效 | **不出声**（已签） | W 两次；四次（第 8 节第 5 件） | N2、N3 |
| 工具替用户带进他点名的 bundle（Isabelle_DOF 的 lemma 写法、AOT） | 同 `lemma includes b` | **不出声** | W 一次 | tools |
| 证明里的 `include b`、`including b` | 第一组生效；只在 theory 里生效的不生效 | 登记；后者 W | 同 | 7 |
| **locale 存着的声明被再施加** | | | | |
| theory 里的 `interpretation`；任何地方的 `global_interpretation`（`instantiation` 里的也是）；class 的声明 | 生效（到 theory） | 不出声 | 不出声 | 11 |
| 证明里的 `interpret`（也包括 theory 层 `instance` 证明里的） | 第一组生效；只在 theory 里生效的不生效 | 登记；后者 W（靠探针 3 的判据） | 同 | 13 |
| local interpretation（第 2 节） | 不生效 | 不出声 | **不出声**（已定，代价，见下） | N5、N6 的一半 |
| `sublocale`、`subclass` | M 里不生效，到 interpretation 处生效 | 不出声 | 不出声（已定） | N6 的一半 |
| locale 与 class 的 import（`locale M = L + …`、`class C = B + …`） | 同上 | 不出声 | 不出声（已定） | — |
| 重新打开 locale（`context L begin`、`lemma (in L)`；`print_locale`、导出 theory 走同一个函数） | 到 interpretation 处生效 | 不出声 | 不出声（作者定） | 10 |
| **别的** | | | | |
| import 的重放（证明里的 `use_concept`、块里的补全） | 包自己的事，没有人在那里写 | 不出声 | 不出声 | I |
| Isa-Mini 的 `OPEN_MODULE'`（它自己调 `Locale.add_registration`，contrib/Isa-Mini/library/proof.ML:4860） | 不生效 | 不出声 | 读成 `Activation`；在 level 上不出声，在证明体上同 `interpret`；它是哪一种没有核 | — |
| 试算（partial evaluation、method closure、Eisbach method 的定义） | context 随后丢弃 | 不出声 | 不出声 | — |

- **"每条存着的声明一次"**：一个 locale 存着 n 条只在 theory 里生效的声明，证明里 `interpret` 它一次就印 n 条。
- **不出声的几处，用户丢了什么**【decision_recheck.md 第 1.4 节】：
  - `sublocale`、`subclass`、import、重新打开：那一处什么都没丢。存着的声明在 theory 里对这个 locale（或扩展它的 locale）的 interpretation 处全部生效，
    包括 `sublocale` 时已有的 interpretation [读过 Pure/Isar/locale.ML:646-661]；"locale 里不生效"由写声明那一处的 warning 说过一次。
    import 在结构上就是重新打开：L 的声明只经 `Locale.init` 进到新 locale 的 context [读过 expression.ML:930-934]。
  - local interpretation：唯一真的损失。块里这个 instance 的 concept 声明不登记，用户得不到提示。
    要它出声得加两件 Pure 事实（约 26 行、再 4 个文件），除这里之外没有读的人。少见：要一个存着 concept 声明的 stock locale 在块里被 interpret、块里的证明又靠这些登记；
    提交了的测试与 `Concept.thy` 里一个 `interpretation`、`sublocale`、`interpret`、`subclass` 命令都没有 [decision_recheck.md 跑过 grep]。
- **`lemma includes b` 处的一个事实**：那里印的是已批的句子 `… it takes effect only in the theory and in proofs`。
  这个 lemma 自己的证明拿不到那条规则（`includes` 施加在 lemma 的陈述所在的那一层上）；证明里写 `including b` 才拿得到。
  句子说的是"在哪里生效"，没有说错；照"不想办法让它生效"，这里不改。

## 4. Pure 的事实【已定】

### 4.1 是什么

Pure 向每次施加声明的地方说明**这次施加是替谁做的**（`Context_Position.application_of`）。它把 Isabelle 没有导出的 `really` 从两个值扩成四个值。
值由产生它的那个 Pure 函数设置，在同一个函数里恢复，或随 context 一起丢弃（试算）。

### 4.2 签名

```
(*CONTEXT_POSITION，新增*)
  datatype application = Command | Inclusion | Activation | Evaluation
  val application_of: Proof.context -> application
  val set_application: application -> Proof.context -> Proof.context
```

### 4.3 每个值的定义

- **`Command`**（缺省）：调用方自己的声明，即没有被 bundle 的带入、locale 的激活、试算标过的施加。
  命令的 working context、证明、陈述、一个包自己做的 notes、`thm`，都是它。
- **`Inclusion`**：一个 bundle 的声明，单独施加在这个 context 上（`includes`、`include`、`including`、`opening`，以及包调的每一次 `Bundle.includes`）。
- **`Activation`**：一个 locale 存着的声明再施加一遍：locale 被 interpret 的地方、它的 context 被建起来的地方、一条 registration 被重复的地方；也包括语法声明被激活。
- **`Evaluation`**：这次施加所在的 context 随后丢弃，只有调用方从中取走的东西留下（theory 的 simpset 那一处取走的是 simpset）。今天所有的 `not_really` 都是它：
  partial evaluation、method closure、theory 的 simpset，以及 AFP 的 Dict_Construction 与 `concept_package.ML:1291`
  [读过 Pure/Isar/attrib.ML:375、method.ML:460、raw_simplifier.ML:543；`contrib/` 下 grep `not_really` 只有这几处与 locale.ML:462]。
  交互时 `show` 的那次试算（proof.ML:1290-1296）不经 `not_really`，读成 `Command`；对 concept 无碍（证明里的 `Command` 从不出声，只在 theory 生效的照旧报错）。
- **在 theory 上的施加不带值**：只对 proof context 有定义。theory 上的施加总是"真的那一次"。

### 4.4 逐文件的改动（18 行）

**`Pure/context_position.ML`**（这个文件今天与 stock 相同 [读过：对 pristine 的 diff 为空]）：
- 签名加 4.2 的三行。
- 删去 :42 的 `really`。
- :53-55 换成：
  ```
  datatype application = Command | Inclusion | Activation | Evaluation;
  structure Application = Proof_Data(type T = application fun init _ = Command);
  val application_of = Application.get;
  val set_application = Application.put;
  fun is_really ctxt =
    (case application_of ctxt of Command => true | Inclusion => true | _ => false);
  fun is_really_visible ctxt = is_really ctxt andalso is_visible ctxt;
  val not_really = set_application Evaluation;
  ```
  `Proof_Data` 在这个文件之前已经装入 [读过 Pure/ROOT.ML:116-119]；这段代码不用 antiquotation。`is_really` 不导出。
- :57-59 换成：
  ```
  fun restore_application (Context.Proof ctxt) = Context.mapping I (set_application (application_of ctxt))
    | restore_application (Context.Theory _) = I;
  fun restore_visible_generic context =
    restore_application context #> Config.restore_generic visible context;
  ```
  `restore_visible_generic` 也在 theory 上运行 [读过 Pure/Isar/bundle.ML:236；locale.ML:564]：那时存着的与当前的都是 theory，第二个分句（什么都不做）管它。
  第一个分句用 `Context.mapping I`，存着的是 proof context、当前的却是 theory 时也不报错（`Context.map_proof` 在 theory 上报错，Pure/context.ML:687-691）；
  今天没有调用方这样恢复，这只是稳妥的写法。

**`Pure/Isar/bundle.ML`**：`apply_bundle` 里 :136 之后加 `|> not loc ? Context_Position.set_application Context_Position.Inclusion`；:138 现有的恢复把它恢复。
`apply_bundle` 是私有函数，`loc = false` 的调用只来自 `includes` 一族 [读过 :126-161]。

**`Pure/Isar/locale.ML`**（今天与 stock 相同）：
- :462 的 `Context_Position.not_really` 换成 `Context_Position.set_application Context_Position.Activation`。
- `activate_declarations`（:566）里 `set_visible_generic false` 之后加 `|> Context.mapping I (Context_Position.set_application Context_Position.Activation)`。
  这一行让定义对语法声明也成立；concept 的 attribute 不经过它。

local_theory.ML、generic_target.ML、interpretation.ML、expression.ML 都不碰。

### 4.5 为什么 Isabelle 现有的行为不变 [推断；第一轮评审的 Pure 视角核过]

- `really` 只能经 `is_really_visible` 读，而它要两个标志都为真。Config 的项按序号存，别处拿不到 `really` [读过 Pure/config.ML:142-151]。
- 新的 `is_really` 在每次施加上的值与今天的 `really` 相同，只有两处例外，两处 context 都不可见，所以 `is_really_visible` 的值不变：
  - 语法声明的激活（locale.ML:566-572）：今天 `really` 为真，改后是 `Activation`；
  - 在任何 `really` 关着的施加（试算、locale 的激活）里再带进一个 bundle：今天 `really` 仍为假，改后在 bundle 那一段里是 `Inclusion`
    （`apply_bundle` 自己先把可见性关了，bundle.ML:136）。
- stock、AFP、concept、phi-system 里没有在这些范围之内把可见性再打开的代码 [裁定 `most_general_verdict.md` 第 1.1 节，grep `set_visible true` 一族没有结果]。
  这个 grep 是按字面搜的：ml_context.ML:197-201 由一个可能为真的值造 `set_visible`，每个 `restore_visible` 也可能把 context 恢复成可见；
  它们都不在 `Inclusion` 或 `Activation` 的范围里、用范围之外存下的 context 恢复【第一轮评审的注 3】。
- 每个 `restore_visible*` 的调用方，存着的与当前的 context 是同一种（都是 theory 或都是 proof context）【第一轮评审的 Pure 视角逐个核过】。

### 4.6 它依赖什么，弱在哪里

- **`Command` 是缺省值**：它准不准，靠 Pure 里每个"替别人施加声明"的机制都标了自己。今天成立：
  在 Pure 里把 context 设成不可见之后施加 attribute 的只有 local_theory.ML:189/:277、bundle.ML:136、locale.ML:558/:568/:580 [裁定 1.1 节读过的清单]。
  每次升级 Isabelle 时要核的：grep Pure 里的 `set_visible false`、`not_really`、`Locale.add_registration`、`map_contexts`，与这里的清单对一遍。
  这只管 proof context：bundle.ML:227-236 在不可见的 theory 上施加 notes，theory 不带值，无碍。
- **自己调 `Locale.add_registration` 的包**（今天只有 Isa-Mini 的 `OPEN_MODULE'`）读成 `Activation`，与 Pure 自己的激活一样。
- **以后再加一个值**会让每个写全了的 case 不再完整，编译器在每一处报出来，这正是要的；所以读的人写全四个值，不留通配分支（第 5.1 节就是这样）。
  `is_really` 的 `_ => false` 留着：它是私有的，就在 datatype 旁边。
- **`really` 从 Config 换成 Proof_Data**，在 Pure 很早装入的一个文件里。

### 4.7 与入口计划记的形状（`most_general_verdict.md` 第 1.1 节）的差别

- 那个形状的第一件事原样取用。
- 它的第二件事"这个 context 是不是 local theory 存着的 context 之一"不取：在只有第一件事的判据下，它只用来在 `Command` 一支分开 working context 与存着的 context；
  5.1 的"可见，或带 `redeclaring`"就分得开，探针 2 的 58 行 `Command` 上两者全同 [decision_recheck.md 跑过]；
  它在每次 `map_contexts`（背景 theory 每变一次）对每个存着的 context 多一次置上与恢复，没有量过。以后真有分不开的情形再加（约 9 行，一个文件）。
- 那个形状导出的 `is_really` 不导出：没有读它的人。
- 那个形状让 import 的重放自称 `Activation`；本计划不这样做（第 5.4 节）。

## 5. 包里的判据【自决，照第 1 节的要求】

### 5.1 一条判据

```
(*whether an application that takes no effect in its context has to say so*)
fun speaks (Context.Theory _) = false
  | speaks (context as Context.Proof ctxt) =
      (case Context_Position.application_of ctxt of
        Context_Position.Command =>
          (*the working context of a locale or class target: its stored target contexts are
            neither visible nor redeclaring*)
          on_level context andalso is_some (Named_Target.bottom_locale_of ctxt) andalso
          (Context_Position.is_visible ctxt orelse Local_Theory.redeclaring ctxt)
      | Context_Position.Inclusion => true
      | Context_Position.Activation => not (on_level context)
      | Context_Position.Evaluation => false);
```

逐支的意思：
- **`Command`**：在 level 上、最底下的 target 是 locale 或 class，并且是 working context 的那一次时出声。
  working context 的那一次可见，或带 `redeclaring`（locale 里的 `unbundle`、`open_bundle` 只在那里可见性关着）；存着的 context 上的重复两样都没有。
  别的 level 上（theory 上的块、concept 块、`instantiation`）这条声明已经进了 theory；证明与陈述里的归 5.2。
- **`Inclusion`**：出声。bundle 单独带进来的，没有别处。
- **`Activation`**：不在 level 上（证明里，`interpret`）时出声；在 level 上的激活（local interpretation、`sublocale`、import、`Locale.init`）不出声。
  这一支不点名任何激活点：它就是 `on_theory`、`register_rule` 对每次施加已经做的那个分法——level 上什么都不做、不说；证明里第一组登记，只在 theory 里生效的出声。
- **`Evaluation`**：不出声。

### 5.2 两组注册怎样用它

- **在 theory 与证明里生效的**（`register_rule`、`extract_declaration`）：在 level 上什么都不做，`speaks` 为真时印 warning；不在 level 上（证明、陈述）照今天登记。
- **只在 theory 里生效的**（`on_theory`）：
  ```
  | Context.Proof ctxt =>
      if speaks context then (warn_local_context {deleted = deleted} kind pos; context)
      else if on_level context orelse not (Context_Position.is_visible ctxt) then context
      else if not (Variable.is_body ctxt) andalso Local_Theory.level ctxt = 0 then context
      else error …
  ```
  后三行是原型 lwarn4 的 [读过 port/concept.lwarn4/concept_reasoner.ML:1608-1618]；`6d8054d` 没有其中 `Local_Theory.level ctxt = 0` 那一行。
  它们的意思：用户写在证明里或 lemma 假设上的报错；读 locale、class 的声明时假设上的那一次不报。
- `warn_local_context` 只管印句子，不再自己判断。今天的代码与原型都经 `is_really_visible ctxt` 把 `really` 与可见性合着读；
  只有退路（第 9 节）要单读 `really`（`is_really_visible (set_visible true ctxt)`）。本计划的判据不读 `really`。

### 5.3 文案

- 四句已批的照用。
- `[extract_concepts]`：`An extract_concepts fact⌂ cannot be added to a local context; it takes effect only in the theory and in proofs`。
- `[concept_import_simp]`：`[concept_extraction]` 两句的句式，名字换成 concept_import_simp；证明里用户直接写的，句子同今天的 `Cannot declare/delete a … rule inside a proof context`。
- 这几句照已批句式，不另报批（第 1 节"文案"一条）。

### 5.4 import 的重放

- 重放不自称 `Activation`：证明里的 `Activation` 出声（`interpret`），重放自称它就会误报。
- 照这个判据，重放读成 `Command`，`apply_steps` 把 context 设成不可见（`set_visible_generic false`，concept_import.ML:1237-1243），所以在每条走到的路上都不出声
  [decision_recheck.md 读过 :1237-1243、:1302-1307、:1988]；唯一带 `redeclaring` 的路是 `Noted` hook，只在 concept 块里跑，那里没有 bottom locale。
- **不加包自己的 `replaying` 标志**【第二轮评审，verdict2.md 第 4 节 B1】。理由：
  - 每次重放都经 `apply_steps`（theory 上 concept_import.ML:1279；各层上经 `complete` :1306；证明里经 `use_concept` :1988），它先把 context 设成不可见；
  - 所以 `Command` 一支只能经 `redeclaring` 出声；唯一在 `redeclaring` 下跑的重放是 `Noted` hook，只在 concept 块里跑，那里没有 bottom locale；
  - `import_concept` 与 `concept_instance` 不在 `redeclare` 里跑，只到 theory target、concept 块与 instance context（`host_of`，concept_instance.ML:397-415）；
    重放从不到一个最底下 target 是 locale 或 class 的 level 上；
  - 证明里，重放是 level 之外、不可见的 `Command`，`on_theory` 什么都不做。
  `apply_steps` 的注释要写明不可见也是让包不出声的原因。退路（第 9 节）下仍要这个标志。
- concept E 2026-12-08 同意过"两条测试过了就不要这个标志"；其中一条（import 在 locale 的块里补全）写不出来（重放到不了那里），
  现在的条件是上面的论证加 `Import_Test.thy:1108` 那一条（第 6 节）；concept E 同日答：可以，不加这个标志（它核过 `complete` 的三个调用方 :1355、:1504、:1633 都到不了那样的 level）。
  concept E 核过 import 在副本上的每次声明都经 `apply_steps`，在 theory 上不可见同样成立（visible 是存在 Generic_Data 里的 Config）。
  它另有一句报错的上下文行在等作者批；两者都改 `apply_steps` 时，注释里两件都要留。

### 5.5 `[concept_import_simp]`

- concept E 的 attribute（`concept_import.ML:485-499`）改成带位置、调 `Concept_Reasoner.on_theory`；`on_theory` 为此导出。concept E 同意。

## 6. 对着探针与测试的预期

实现之前这些都是 [推断]：值是照第 4 节的代码一行行推的，行本身是跑出来的。

**探针 2**（port/lwarn_probe2/probe2.out，构建 2211，274 行）：
- 第一件事的值与裁定 `most_general_verdict.md` 第 1.1 节的表相同：`Inclusion` 15 行、`Evaluation` 27 行、`Activation` 114 行、`Command` 58 行。
- `speaks` 为真的 33 行：那张表的 30 行，加 74-76（证明里的 `interpret`）【decision_recheck.md 的分类脚本跑过】。
  比退路多的恰是 bundle 的 10 行：27、35、101、106、107、109-112、157。33 行里在证明里的 8 行（37、38、175、257、273 与 74-76）对第一组注册是登记、不印。

**探针 3**（port/lwarn_probe3/probe3.out，构建 2217）第 39-50 行组：
- `speaks` 为真的恰是 `interpret` 的行：285-291、293-299、301-302、308-314。
- method 的参数（39、40）：前几次是 `Evaluation`（可见），最后一次是 `Command`；只在 theory 里生效的在第一次（probe3.out:275、:279）就报错，与今天相同。
- 48（`context L` 里的 `simp add:`）：先是 14 行 `Locale.init`（`Activation`，在 level 上，probe3.out:320-333），再是 method 参数的那几行；`speaks` 都为假，
  只在 theory 里生效的在 :334（证明体里可见的 `Evaluation`）报错，同 39。
- Eisbach method（46、47）：定义处是 `Evaluation`，用处是证明体里的 `Command`（probe3.out:316、:318）；只在 theory 里生效的在用处报错。

**测试**（port/lwarn_tests2/Local_Context_Warn.thy，取代 `Locale_Warn.thy`）各节的条数：
- s01-s24：0,0,1,1,3,0,1,1,0,1,0,2,2,1,2,4,1,1,1,1,1,1,1,1。
- s25-s30（裁定 `verdict.md` 第 4 节加的）：1,1,1,**2**,0,1（s28：`interpret` 一个存着 `[concept_extraction]` 的添加与删除的 locale）。
- 要添的节（每节写明条数，实现前与探针一起核）：
  - 钉住不出声的，都是 0：块里的 `global_interpretation`；`subclass`；`instantiation` 里的声明、`global_interpretation`、`interpretation L1 5`；
    concept 块里的 `interpretation`；`locale M = L + …`；`class C = B + …`。
  - theory 层 `instance` 的证明里 `interpret`（2，L10 照 s28 时的样子；证明体在层数 0 上的那一种）。
  - Eisbach method 带只在 theory 里生效的 attribute（用处报错）。
  - `[extract_concepts]` 与 `[concept_import_simp]` 在 locale 里（各 1）、经 `context includes b`（各 1）、在证明里各一例
    （`[extract_concepts]` 在证明里登记、不印；`[concept_import_simp]` 在证明里报错）。
- `Import_Test.thy:1108`（`6d8054d` 的行号；`use_concept "pointed (pp 5)"` 重放 :1072 声明的删除）不许有 "a local context" 的 warning：
  它抓得到重放自称 `Activation`（会印），也抓得到去掉 `set_visible_generic false`（删除会报错）。
  :1072（`declare (in pointed) to_b0 [concept_intro del]`）也不许有：它是唯一一条重放经 `redeclaring` 的提交了的测试；它的补全在各层上给不给步，跑测试时核。
- 每句已批文案印的条数，加了新节之后重算，实现时与测试一起核。

**实现之后**：
- 探针 4（`port/lwarn_probe4`）与上面的预期 0 处不同（`port/lwarn_impl/compare_probe4.out`）。
- 测试在 `contrib/concept/tests/Reasoner/Local_Context_Warn_Test.thy`（session `Concept_Reasoner_Test`；s01-s53；1 线程与 4 线程都通过，并行证明由 session 自己关）；`:1108`、`:1072` 读日志核过不出声（`port/lwarn_impl/lcw_2522.log`）。
- 叠到 `2131ab4` 之上的全部回归（`port/i3_final/chain.sh`，构建 2571–2576）与在 `4ebee37` 之上的包测试（2577）结果同前；s47 加了删除到达 mq7 那份副本的正面检查。
- 回归里新出的 12 条 warning 都在第 3 节表里出声的地方、都是已批句子（`lcw_2523.log`）；旧的删除测试套件改写成 `port/lwarn_del`。
- 代码评审要的测试改动【自决，作者 2026-12-09「不需要跟我讨论的我交给你自决」】：
  - `Local_Context_Warn` 的 session 设 `parallel_proofs = 0`（证明在原处检查，warning 才数在本节下）；
  - 加 s47：import 的两条重放路径（`:1072`、`:1108` 的样子）都不出声，并正面核重放确实跑了；
  - 补钉第 3 节表上几格（s48-s53）：`lemma (in L1) … [concept_intro]` 出声，陈述假设上的 `[concept_extraction]` 报错，`overloading` 块与 instance context 里不出声，theory 层的 `interpretation` 不出声，theory 上 `context fixes` 块里的声明不出声；
  - `port/lwarn_del` 去掉对新句子的过滤，五条"不出声"的检查改成数新句子与总条数。

## 7. 别的可能的读者

今天没有第二个读这件事的包；下面是说得通的读者（裁定 `general_verdict.md`、`most_general_verdict.md` 第 1.1 节）。

- **phi-system**：它的 reasoner 遇到重复登记报错，今天手工在 7 处 `Bundle.includes` 外面包一个自己的开关 `ignore_dup_reasoner`
  [decision_recheck.md 读过 typ_def.ML:236-240、transformation_functor.ML:268-271、semantic_zero_val.ML:42-45 等；reasoner.ML:480-500]；有了 `Inclusion` 就不用包。
- **Isabelle 自己只在 theory 里起作用的 attribute**：`[code]` 等 6 处 stock 的、AFP 的 Auto2。它们今天在 local context 里什么都不做、也不出声；要出声时判据与 `speaks` 相同。
- **自己重放存着的声明的包**：可以自称 `Activation`，让别的 attribute 把它当 locale 的激活看待；那样它在证明里就像 `interpret` 一样出声，
  所以 concept 的 import 不这样做（第 5.4 节）。
- **concept D 用不上**（它 2026-12-08 答的）：D 区不读 `really`、`is_really_visible`；它的 warning 来自 Pure 每条命令只调一次的 hook。语法声明在 locale 被激活时改读成 `Activation`，D 无碍。
- 别的包要用上它，它得出了 concept 的树（第 8 节第 3 件）。

## 8. 定了的与剩下的

1. **取这一套**：Pure 只加第一件事，包里用第 5 节的判据【已定，decision_recheck.md】。已提交：isabelle-patched `9e3f104`、`contrib/concept` `0853c4d`。
2. **名字**【已定】：`Context_Position` 里 `datatype application = Command | Inclusion | Activation | Evaluation`、`application_of`、`set_application`；
   `not_really` 留作 `set_application Evaluation` 的别名。
3. **放在哪里**【已定】：concept 树的分支上一个自成一体的提交，只碰这三个文件、不碰 concept 别的东西。
   第二个包（多半是 phi-system）要读它的那天，把它分出去成一个 patch feature、concept 换 base 到它上面（SKILL isabelle-patch-feature 3.6、3.7，作者下令）。
4. **一个 locale 存着的声明到了别的 locale 的 context 里**【已定】：`sublocale`、`subclass`、import、重新打开都不出声（第 1 节末、第 3 节）。
5. **`locale … opening b` 印两次、`class … opening b` 印四次**【已定：接受】：同一句、同一位置。只印一次要再改 3 个 Pure 文件、给公开的 `Expression.add_locale` 加参数；
   包里过滤则是猜哪些是读声明的 context。
6. **构建在哪棵树上**：直接在私有树上做（作者下令构建；已重建 Pure、HOL）。

## 9. 退路：不改 Pure

- 作者不批构建时，照入口计划 :1819-1823 的做法（裁定 `verdict.md` 第 2 节的 (A)）：`really` 单读作 `Context_Position.is_really_visible (Context_Position.set_visible true ctxt)`；
  在 level 上，最底下的 target 是 locale 或 class，`really` 开着，并且可见或带 `redeclaring`；不在 level 上：不可见、`really` 关着、不是包的重放（证明里的 `interpret`，探针 3）；
  证明里 `include`、`including` 带进来的：不可见、`really` 开着。第 5.4 节的重放标志此时是要的。
- 与本计划只差 bundle 的三行（第 3 节表里"退路"一列加粗的）：那几处不出声，作者 2026-12-07 13:08:51 签过。
- 作者已批构建，退路不实现。

## 10. 实现的步骤

1. 告诉 concept D 形状缩成三个文件（它看过的那一版大得多）：local_theory.ML、generic_target.ML、interpretation.ML、expression.ML 都不碰，它 `refuse_marks` 那一行旁边什么都不放；
   语法声明在 locale 被激活时读成 `Activation`。D 未提交的两处 Pure 改动也在私有树里：改树与构建之前先告诉它，提交按路径只暂存这三个文件。
   告诉 concept A1 要动私有树的 Pure；告诉 concept E 第 5.4、5.5 节。
2. 打 Pure 的补丁（第 4.4 节），在私有树上重建 Pure、HOL（作者下令）。
3. 探针：`port/lwarn_probe3` 的每一行多印 `application_of` 与 `speaks`，与第 6 节对；添 `locale M = L + …`、`class C = B + …`、`subclass`、
   块里的 `global_interpretation`、`instantiation`、theory 层证明里的 `interpret`、locale 的语法声明在读 locale expression 时被激活几行组。
   与第 6 节不符的任何一行都先报告，再动包。
4. 包：`speaks`、`on_theory`、`register_rule`、`extract_declaration`，导出 `on_theory`；不加第 5.4 节的标志（理由在那里），改 `apply_steps` 的注释；concept E 改它的 attribute（5.5）；
   重写 `concept_reasoner.ML` 那一段的注释。
5. 测试：第 6 节的 `Local_Context_Warn.thy`（取代 `Locale_Warn.thy`）与 import 的测试；全部回归。
6. 代码评审；向作者申请提交：私有树一个自成一体的提交（三个文件），`contrib/concept` 一个提交（新文件逐个请批）。

## 11. 不取的做法

- **只给 bundle 加一个标志**（`verdict.md` 的 (B)）：只为这一个 warning，作者不取（第 1 节"改 Pure 的限度"）。
- **一个值、最里面的机制说了算**（`most_general_verdict.md` 1.2）：在存着的 context 上的激活只读得出"激活"；要多改两个 stock 文件。
- **`Bundle.apply_bundle` 里放一个 hook**：只管 bundle，每个读的人都要自己再包一遍。
- **让 `really` 在各层的重复上也关掉**：靠排除法找出该出声的地方，theory target 里包自己不可见的 notes 会被误报。
- **查"这个 theory 登记过哪些规则"的记录**：带假设的 locale 里全失效，也分不开 `context includes b` 与重新打开的 locale。
- **第二件事"是不是存着的 context"**（`most_general_verdict.md` 1.1 的第二件事；第一版的 `repeating`；`decision_A1.md` 的 `on_target_context`）：
  5.1 的"可见或 `redeclaring`"分得开同样的施加；它只在 local interpretation 要出声时才有用（4.7 节）。
- **第三件事"这个 instance 记在哪里"**（`decision_A1.md` 的是/否标志、`decision_A2.md` 的三个值、concept B1 提的五种原因）：
  除这个 warning 之外没有读的人，占 7 个文件里的 4 个；import 的标记落在读完即扔的 context 上；它只为让 local interpretation、`sublocale`、import 出声
  【decision_recheck.md 第 1.1、1.4 节】。
- **`sublocale` 经"最底下的 target 是 locale"推断出声**：一个从激活点逐个推出来的条件；而那一处用户什么都没丢。
- **local interpretation 出声**：要上面两件事（约 26 行、再 4 个文件），只为一个少见的情形。

## 12. 出处

- 设计评审与决定：`ai-artifacts/concept_local_context_warning_plan_review_2026-12-08/` 的 `brief.md`、`verdict.md`、`debate.md`、`decision_A1.md`、`decision_A2.md`、`decision_recheck.md`。
- 三份裁定与它们之后的变化：`ai-artifacts/concept_local_context_warnings_every_place_2026-12-07/` 的
  `verdict.md`、`general_verdict.md`、`most_general_verdict.md`、`after_verdicts_2026-12-07.md`、`note_from_D.md`。
- 探针：`port/lwarn_probe2`（`REPORT.md`、`probe2.out`）、`port/lwarn_probe3`（`probe3.out`）。
- 包的代码：今天的 `contrib/concept/concept_reasoner.ML:1609-1636`（`6d8054d`）；原型 `port/concept.lwarn4/concept_reasoner.ML:1560-1618`、`:4651-4653`、`:4806-4824`；
  `contrib/concept/concept_import.ML:1237-1243`、`:485-499`。
- 入口计划：`CONCEPT_FACT_ENTRY_PLAN.md` :1743-1840。
