# concept：type world 的 notation table（块里声明的类型的短名）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_D_NOTATION.md` 第 10 节为准；本文件不再改，只留作来历、测试与测量的记录】

由会话"Pure 加局部类型缩写"写并维护【已定，作者 2026-12-03 08:41:35 UTC「可以」，答的是"由我接着做，与 concept D 的分界照草案第 4、11 节"】。

**状态**：设计已定；第一段（第 4 节）已提交【作者 2026-12-07 11:36:36「全部下令」】：
Pure 的三个文件在私有树 `08cd16b`（在 concept D 的 `9d7ef58` 之上；两个都已推送，作者 2026-12-07「下令」）；`contrib/concept` `f6ac124` 有两个新文件、`Concept.thy` 的两行与测试，
已在 origin 上（concept C 推它的 `2e8798a` 时一起推的，它说经作者批准）。
测试在 `contrib/concept/tests/Type_Notation/`，session `Concept_Type_Notation_Test`，跟代码一起提交【作者 2026-12-07 11:43:21「批准」，答的是这七个新文件；规定见 `CONCEPT_AGENT_README.md` 第 7 节】。
在私有树里构建 Pure、HOL、Concept 与这个测试 session 都通过。评审 4 补的测试与改用 C 区入口的 `9545bd5` 也已推送【作者 2026-12-08 00:51:13「1. 推送」】。
第二段（第 4 节）作者已准开工，先 compact【作者 2026-12-08 00:51:13「2. 请先 compact 之后可以开工」】；范围与同 concept D 定的接口见 12.3 第 3 条。
本会话的那几件在开发目录的 `stage2/` 里写好、评审 5 之后照改、在 cslh19 上测过（2026-12-09）；8.4 的报错范围与文案都已定（8.4、12.4）。
搬进私有树与 `contrib/concept` 的第 1 步已提交并推送【作者 2026-12-09 02:57:58「照第 1 步做，批准 构建、提交，推送」】：私有树 `9572d05`，`contrib/concept` `84d2e80`。
第 2 步（打印）也已提交并推送【作者 2026-12-09 04:07:16「可以，照第 2 步做，批准构建、提交、推送」】：私有树 `b3f9aa7`，`contrib/concept` `0f1eb3a`（12.3 第 3 条）。
开发目录 `ai-artifacts/concept_type_notation_dev/`（不提交）仍是改代码的地方；`stage2/` 外面的测试是第一段搬走之前的副本，已过时。
讲 Isabelle 与 concept 的行为的话，除标明"量过"（8.2，concept D 量的）与"实测"（第 14 节）的之外，都是读源码得到的。
第 10 节前三个文件对 Pure 的改动作者已批准。
- **在哪里改、在哪里构建**【已定，作者 2026-12-05 05:21:32 UTC「1. 可以 2. 可以」，答的是"可不可以另放一份 concept 私有树的拷贝；能不能给一个只限这份拷贝的长期构建授权"】：
  Pure 的三个文件在私有树的一份拷贝 `ai-artifacts/concept_type_notation_dev/Isabelle2026-concept-tn/` 里改（不带 git 数据，heap 在 `~/.isabelle/Isabelle2026-concept-tn`），
  本会话在这份拷贝里构建不必每次申请（`-o threads=2`、降优先级、一次一个、先看机器是否空闲，不加 `-c`、`-f`）；改好之后一次搬进共用的私有树，那一次的构建与提交等作者下令。
- **构建放在 cslh19 上**【已定，作者 2026-12-05 05:21:49 UTC「尽量在 cslh19 上跑计算、编译、实验等」】：开发目录由 `sync_cslh19.sh` 同步到 cslh19 的 `~/Current/MLML/ai-artifacts/concept_type_notation_dev/`。

**来历**：它原是独立的 feature `local_type_abbrev`（建在 locale 上，计划 `contrib/local_type_abbrev/ai-artifacts/LOCAL_TYPE_ABBREV_PLAN.md` rev 6，已不是现行设计）。
作者 2026-12-02 定了不再管 locale、改在 concept 上做，并把它并进 concept（第 1 节）。
设计经过两轮 Opus 小组与三次评审，底稿与全部报告在 `contrib/local_type_abbrev/ai-artifacts/`（第 14 节）；评审报告里说的节号指那里的草案 `TYPE_WORLD_NOTATION_TABLE_SKETCH.md`，本文件的节号与它相同。

每一条的来历这样标：
- 【已定，作者 时刻「原话」】：作者定的。时刻是 UTC，取自本会话的转录。只有这一种是作者的决定。
- 【自决】：本会话照作者的授权定的，并已告诉他。授权的原话：2026-12-02 14:53:37「不需要跟我讨论的我请你自决」。
  其中用户因此得不到什么的各条都向他说明过（第 12.2 节记着哪些是哪天说的），他可以推翻。
- 【concept D 定】：属于 D 区的规则或 D 区代码的做法，concept D 同意并定为 D 区的做法。
- 【concept D】【concept A1】【concept C】：这几个会话的技术看法，不是作者的决定。D 区没有代码，它说"可以"的都没有实测。
- 【待定】：还没有定的，集中列在第 12.3 节。
- 【已知，暂未签收】：功能上的代价，照作者的话列为已知，他没有签收，也没有否决；他重新提起之前不拿去请他签（12.1，2026-12-12 09:24:18）。
没有标的句子是设计的陈述与理由，出自上面那些评审，由本会话负责。

## 0. 术语

照公共文件 `CONCEPT_PLAN_INDEX.md` 的术语表与 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`（下称 D 区计划）第 2 节。本文件另用到的：
- **块**：`concept C = … begin … end`，以及之后重开的 `context C begin … end`。**实例上下文**：`context group.sub begin … end`（`CONCEPT_INSTANCE_CONTEXT_PLAN.md`）。
- **concept 的类型参数**：concept 声明时写的类型变量，如 `concept 'a monoid = …` 的 `'a`。块里固定的类型变量就是它们。
- **类型的短名**：块里声明的类型的名字，如 `q`；它是 type world 的 notation table 的 key。
- **用户自己的参数**：`type_synonym ('b, 'c) r = …` 左边写的 `'b`、`'c`。
- **条目**：type world 的 notation table 里的一行（第 3 节）。
- **标记**、**implicit structure**：照 D 区计划第 2、3 节。一个标记说一个结构项 `K` 和读它用的 concept。块自己的结构也是一个 implicit structure。
- **读法**：一个标记给一个短名的一次出现读出的类型（7.5）。
- **占位的类型构造子**：parse 阶段代替一个类型的短名、在标记已知的最早一步被换掉的类型构造子（第 7 节）。
  公共文件的术语表里"占位"指项一侧的那个 schematic 变量，所以这里一律写全称。
- **单独读的类型**：由 `Syntax.parse_typ` 读的类型（`fixes x :: q` 的类型、`type_synonym` 的右边、`datatype` 构造子的参数类型）。
  **项里的类型**：写在一个项或命题的文本里的类型（`(x :: q)`）。
- **element**：语句头上的一个子句（一个 `fixes … and …`、一个 `assumes …`、一个 `structure …`），Isabelle 的 `Element.ctxt` 的一项。
- **原版的路**：块里声明一个类型、而它不提 concept 的类型参数时，Isabelle 原版走的路；theory 里有一个全局实体 `C.tr`。

## 1. 本质

1. 块里的 `type_synonym q = "'a list"`（`'a` 是 concept 的类型参数）不在 theory 的类型签名里生成任何东西，只往 type world 的 notation table 里记一个条目 `q ↦ 'a list`。
   【已定，作者 2026-12-02 11:53:07「赞同去掉全局缩写，表的条目直接存右边」】
2. 读类型时，裸写的 `q` 指什么只由此处生效的标记决定；块自己的结构只是其中一个。打开块时什么都不做。
   【已定，作者 2026-12-02 10:55:48「你认为跟 symbols and short names 一样做到 notation table 里如何？」，10:55:58「可以是一个专门给 type world 的 notation table」；
   同一条消息否定了打开块时登记的做法：「什么是块里？你是要在开块的时候做些什么呢？那 `lemma structure G :: "'a group" shows ...` 这种根本不开块的呢？」】
3. 只在 concept 上做。locale 里的行为与原版相同（仍报 `Extra variables on rhs`）【已定，作者 2026-12-02 10:50:04「我们现在完全不用管 locale 了，要在 concept 上能用」】；
   class、`context fixes …`、`instantiation` 里同样保持原版【自决；本会话 2026-12-02 提的"只在 concept 的块里触发"，作者没有就这一句表态】。
4. 这个 feature 并进 concept：代码在 `contrib/concept` 与 concept 的 Isabelle 分支上；补丁链上 concept 之后依次是 `localized_record`、`local_datatype`。
   【已定，作者 2026-12-02 12:45:44「赞同把这个 feature 并进 concept，local_datatype 和 localized_record 直接排在 concept」；
   这条线（两者的先后照原来的没有动）写进公共文件第 9 节，他 12:56:28「可以」】

## 2. 例子

```
concept 'a monoid = …
begin
  type_synonym q = "'a list"                    (* 条目 q ↦ 'a list *)
  type_synonym ('b, 'c) r = "'a × 'b ⇒ 'c"      (* 条目 r，两个用户自己的参数，右边 'a × ⟨第 1 个⟩ ⇒ ⟨第 2 个⟩ *)
  datatype tr = Lf | Nd tr tr                   (* 原版的路：theory 里有 monoid.tr；条目 tr ↦ monoid.tr *)
  definition f :: "q ⇒ nat" where …             (* q 读成 'a list *)
end

context monoid begin  lemma "P (x :: q)" …  end           (* 重开的块：同样读成 'a list *)

lemma structure "G" :: "nat monoid" shows "P (x :: q)"    (* 不开块：q 读成 nat list *)
lemma "monoid G ⟦structure⟧ ⟹ P (x :: q)"                 (* G 的类型靠推断：x :: 'a list，G :: 'a monoid *)
lemma "P (x :: q)"                                         (* 没有标记：q 是 Isabelle 自己的类型名 q；没有就报错 *)
```

没有标记、或几个标记给同一个短名不同的读法时（那是报错，第 6 节第 9 条），退路是直接写展开后的类型（`nat list`）；有全局实体的类型（datatype）写全局的类型名。

## 3. 条目

一个条目记：
- 声明它的 concept；类型的短名；
- 用户自己的参数的个数；
- 右边：一个类型。**用户自己的参数在里面是按位置的 schematic 类型变量，concept 的类型参数是带着 concept 声明里的 sort 的固定类型变量。**【concept D 定】
  两种变量因此不可能相混：并表只代固定的，读是一次同时的实例化，登记时用 Isabelle 自己的泛化函数转。这就是 Isabelle 对常量类型的分法。
  若两种都按名字存，并表时会撞：monoid 的 `'b r = "'a × 'b"` 并进 `concept ('a, 'b) D = "('b × 'a) monoid" + …` 后，
  `D` 的 `'b` 与用户自己的 `'b` 成了同一个变量，`nat r` 在 `(int, bool) D` 上悄悄读成错的类型。
- 声明处的位置与一个 serial（供悬停与跳到定义）；
- 声明它的 theory，以及它取代的条目的集合（第 6 节第 5 条）。

三种来源，同一种条目：
- 提到 concept 的类型参数的 `type_synonym`：`q ↦ 'a list`。theory 里没有实体。
- 下游 `local_datatype` 在块里声明的、构造子的类型提到 concept 的类型参数的 `datatype t`：theory 里有 `'a monoid.t`，条目是 `t ↦ 'a monoid.t`。
- 块里走原版的路声明的类型（`datatype tr`、`typedecl u`、`type_synonym 'b pair = "'b × 'b"`）：theory 里有 `monoid.tr`，条目是 `tr ↦ monoid.tr`；**块里不再做原版的别名**。
  【自决；作者 2026-12-02 15:49:44 对这一项「倾向于是，但交给你自决」】
  - 为什么要进表：今天这类类型的短名只在声明它的块里有，重开的块里、块外带标记的语句里都没有；进表之后，类型 `tr` 与它的构造子 `Lf`、`Nd` 在完全相同的地方读得出。
  - 为什么进表之后不再做原版的别名：别名是一条 declaration，块不重新施行它，所以它在重开的块里没有、在块里第一条带 `(in …)` 的命令之后也没有；
    认类型构造子名字的地方与打印会不看标记地用它，与条目读出的不一致；concept 的 target 对常量已经是这样做的（块的各层不给短名的缩写，`concept_package.ML:783-789`）。
  - 接受的代价：
    - 照第 6 节第 3 条，`typedecl`、`typedef`、不提类型参数的 `type_synonym` 的名字与同一个类型上已有的短名意思不同时，会被新拒绝；
      不加新叶子的 refinement 的块里声明一个与祖先的 datatype 同名、而构造子名字不同的 datatype，同样被新拒绝（构造子同名时项一侧本来就拒绝，这一句没有核）。
      【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 7 条）】
    - 块里声明的每个类型名在之后的 theory 里都成了 key。【已知，暂未签收】
      用户看得见的只有原版本来就拒绝的输入：没有结构提供这个名字时，项里的这个类型的报错少原版那行 `Failed to parse term`、在检查时报（7.5）。
    - 打印：`monoid.tr` 在声明它的块里也印成长名，今天印 `tr`。照 D 区计划 4.5"读回去是同一个东西才印短的"折回，随 D 区打印的那一步一起做；那一步没做之前印长名。【已知，暂未签收】
    - 认类型构造子名字的地方第一版写长名（7.6）。【已知，暂未签收】

这与项一侧的条目是同一个形状：项一侧是"key ↦ 以结构 `\<S>` 为参数的项的模板"，这里是"key ↦ 以 concept 的类型参数为参数的类型模板"。【concept D】

## 4. 代码各归谁，怎样分段

| 代码 | 做什么 | 在哪里 |
|---|---|---|
| 表与标记 | 存条目；按第 6 节的规则并表；给出此处生效的标记；声明处的冲突检查 | `contrib/concept`，D 区 |
| Pure 里的钩子与占位 | 第 5 节的一个钩子（声明），第 7 节的两个钩子、占位的类型构造子的编码、不靠标记时照原版读类型名的那个函数（读法） | concept 的 Isabelle 分支 |
| 声明 | 听第 5 节的钩子，把声明登记进表 | `contrib/concept` |
| 读法 | 听第 7 节的钩子；单独读的类型在 parse 时换，项里的类型在 D 区 stage −200 那一遍里换 | `contrib/concept`，与 D 区读标记的代码在一起 |

- 读法与 D 区读标记的代码放在一起，因为项里的占位必须在 −200 那一遍里换（7.4）。
  另一种摆法（−200 每到一处类型就调 `Syntax.check_typs`）不成立：它会把写出来的类型提前 certify、展开，每处都跑一遍每个 `typ_check`。
- D 区的代码排在类型层与 A、B、C、E 各区之后（`CONCEPT_NO_EXTENSION_PLAN.md` 第 7 节），所以与 D 区的接口先在纸上定（第 11 节）。【concept D】

**分两段做**【本会话向作者报的安排，他 2026-12-03 08:41:35「可以」；开工仍等他下令】：
1. **不依赖 D 区读标记的代码的一段**，由本会话做：第 10 节前三个文件对 Pure 的改动；把声明登记进表；只靠块自己的结构的读法。
   做完之后，块里与重开的块里短名可用。单独读的类型经 7.3 的听者。
   项里的类型：这一段里由本会话登记一个 stage −201 的项检查，只做 7.4 里"没有标记常量的批"那一种（一遍把占位换掉，用的标记只有块自己的结构）；
   D 区的 −200 做出来之后，这一步并进它的那一遍，作为它的第一步。
   - 为什么是 −201【自决，评审 3；作者 2026-12-07 07:28:26「交给你自决了」】：同一个 stage 里的检查按登记的先后跑，也就是按 ML 文件加载的先后。
     D 区的 −200 先跑的话，看见的是占位，按类型认结构时认不出，合法的输入报错。
     放在 −201，两者并存期间不论哪个文件先加载，占位都先换掉；并进之后这一处跟着去掉。
     经过检查的单独的类型（7.3 之外）同样在 −201 换；那个类型检查不并进 −200（−200 是项检查，`Syntax.check_typs` 不跑项检查），一直留着（7.3）。
2. **接到 D 区读标记的代码上的一段**：语句里写的标记（8.2 第 2 至 4 条）、槽的三个部分、切开 element、带标记常量的批、类型参数未知时的推断参数（8.4）。
   分工【concept D 2026-12-08 同意，照本会话报作者的范围（12.3 第 3 条）】：槽的第三部分与切开 element 已在 `9d7ef58`；
   −200 那一遍里的事（带标记常量的批、各动作的先后、推断参数）由 concept D 接，在那一遍里调本会话的读法函数。
   本会话做读法函数、块的结构、别名的检查与警告；把标记转成"提供短名的结构"的记录由 concept D 写（12.3 第 3 条）。
- 第一段要用到表（登记、第 6 节第 3、5 条的检查、沿 major parent 并表），而表归 D 区、D 区还没有代码。
  商定的做法【concept D 2026-12-03 同意】：本会话先写类型一侧要用的那部分，放单独的文件，形状照第 6 节末"表怎样存、怎样算"；concept D 做 D 区代码时并过去或原样接着用。

## 5. 声明

### 5.1 Pure 里的一个钩子

在 `Isar/typedecl.ML`，用 concept 已加进 Pure 的 `Hooks`（`src/Pure/hooks.ML`），形状仿 `Named_Target.Other_Target`：问的是"这个 local theory 里有没有人管类型的短名"，
答案是登记函数本身（没有人管就是 `NONE`）。
名字【自决；作者 2026-12-07 02:35:05「可以写进计划」】：钩子是 `Typedecl.Local_Type_Names`。
给短名的那一步是 `typedecl.ML` 里的 `give_short_name`，不导出：它没有调用者，下游的包问的是钩子（下面第 3 处）【自决，评审 2 之后去掉导出】。

```ML
(*Packages that keep the short names of the types of a local theory.  Asked with the names of the
  block-fixed type variables that the meaning of a short name mentions; a package that keeps such
  names here answers with the function that registers one: binding, parameters, mixfix, meaning.
  In the meaning, a type variable with the name of a parameter is that parameter*)
structure Local_Type_Names =
  Hooks(type arg = local_theory * string list
        type state = (binding * string list * mixfix * typ -> local_theory -> local_theory) option);
```

三处问它：
1. `basic_decl`，代替原版的别名那一步，不带块固定的类型变量。答 `NONE` 就做原版的别名。走原版的路声明类型的每个包都经过这里，它们不必知道 concept。
   这一处只知道这个类型有几个参数：Pure 起那么多个参数名，交给登记函数的意思是"这个类型构造子作用在它们上"，
   与 `basic_decl` 给类型记号时的做法相同（`typedecl.ML:36`）。
2. `gen_abbrev`：照原样做完左边的检查、读完右边之后，若右边提到块固定的类型变量、没有 schematic 类型变量、且每个类型变量要么是用户自己的参数要么是块固定的，
   就带着这些块固定的名字问。答 `NONE` 就走原版的路（原版在这里报 `Extra variables on rhs`）。
   "块固定的类型变量"的判据：`Variable.polymorphic` 不把它泛化成 schematic（原版 `Typedecl.global_type` 判左参数用的就是它），再加 `Variable.is_declared`。
   后一道是因为名字表存的是去掉尾下划线的名字：`'a_` 这种名字 `polymorphic` 留下、`is_declared` 查不到，它必须走原版的路、报原版的错。
3. 下游的包（`local_datatype`、`localized_record`）在决定把类型参数藏起来之前先问。答 `NONE` 就照原版，报错的文字与时刻都与原版相同。

因为答案就是登记函数，"这里接受这个名字"与"这个名字被登记"不可能不一致。没有人挂钩子时三处得到的都是 `NONE`，走的就是原版的路，报错的文字也是原版的。

**给完短名之后不做任何核对，声明不因为"名字读回来不是它"被拒绝**【已定，作者 2026-12-06，12.1】。
按名字拒绝一条声明的只有登记短名时的三处，文案都已批（12.4）：第 6 节第 3 条、第 5 条，以及与某个 concept 的类型同名（第 6 节第 7 条的第二项）。
刚声明的类型在声明它的地方按名字读得到，由读法的规则保证，不靠检查。
要紧的一处是 datatype 包：它读声明里的递归出现（`datatype tr = Lf | Nd tr tr` 右边的 `tr`）时只按一个假类型的名字认递归
（`bnf_fp_def_sugar.ML:2293-2297、:2328、:2349-2361`），那个名字读不成假类型的话，datatype 会悄悄变成非递归的。
- concept 的块里：假类型由 `Typedecl.basic_typedecl` 声明、经第 1 处登记成块自己的条目；读构造子的参数类型在这之后。
  这个名字读成这条条目，靠的是三条规则，各管一种对手：
  - 并进来的同名条目：自己的条目盖住它们（第 6 节第 3 条）。
  - theory 里早有的同名普通类型：块的结构盖住它（第 6 节第 7 条的正文）。
  - 块里早先给这个名字起的别名：短名比别名新，读短名（第 6 节第 7 条"concept 的块声明一个短名时"那一句）。
- 实例的块里：假类型是 theory 的普通类型，在块打开之后才声明，照第 6 节第 7 条的例外读它。
- 标记管的普通 context 里：假类型是在标记生效之后才声明的，照第 6 节第 7 条的例外读它。
- 项一侧：定义中的名字在定义期间是固定的变量，盖过 key。【concept D】

### 5.2 听者

一个听者，在 `contrib/concept`：
- 它要知道"这个 local theory 最底下是什么"，有三种答案：某个 concept `C` 的块；某个实例 `x` 的实例上下文；都不是。
  - 由一个 `Proof_Data` 槽回答【concept A1 2026-12-03 已做，在它不带 record extension 的开发版本里，`contrib/concept` 里还没有】：
    `datatype place = In_Concept of string | In_Instance of string | Outside`，`Concept_Package.place_of: Proof.context -> place`。
    concept 的块在 target 的 `setup` 里写 `In_Concept C`；`Concept_Package.in_instance x` 写 `In_Instance x`，供 C 区在实例上下文的 `setup` 里调。
    原有的 `block_of` 留着（块里答 `SOME C`，别处答 `NONE`），改成读这个槽。
  - 为什么是一个槽三种情形、不另开第二个槽【concept A1、concept C 都同意】：两个槽就得有人记住"两个不能同时有值"。
    实例上下文的那一种记的是实例的名字、不是常量的名字（family 里不定义常量的成员也有实例上下文）。
  - 包自己在内部开的嵌套层读不读得到，concept A1 按 `Proof_Data` 的性质判断读得到，没有专门测过，要钉一个测试。
- `C` 的块，且问的名字都是 `C` 的类型参数：答 `SOME (登记到 C)`。登记时，类型名字空间里标成 concealed 的类型（BNF 内部的类型）不给短名，
  与 `Concept_Package.defined` 对常量的做法相同【自决】；带 mixfix 的照 5.5；其余调 `register_type_key`，声明处的检查（第 6 节）在它里面。
- 实例上下文：第 1 处答 `NONE`（做原版的别名）；第 2、3 处报专门的一句（5.3）。
- 都不是，或问的名字里有不是这个 concept 的类型参数的：答 `NONE`。
- 条目在 theory 数据里，不经过 `declaration`，所以与"块的 declaration 不重新施行"无关：声明块、重开的块、带 `(in …)` 的命令之后、块外，看到的是同一份。

### 5.3 哪里接受声明

- concept 的块，在它的任何一层。
- **实例上下文：依赖它固定的类型变量的声明第一版不接受，报专门的一句**【自决；已知，暂未签收】。
  理由：实例上下文是 concept 自己的新上下文、没有原版行为可保，原版那句 `Extra variables on rhs` 在这里会误导；以后再支持只是多接受今天被拒绝的输入。
  不依赖那些类型变量的声明照原版：是 theory 的普通类型，短名只在声明它的那一个块里（块结束后与重新进入时都要写长名，如 `lm.sq`；实测，第 14 节）。
  它与实例的 concept 提供的短名同名时也接受，从声明起到这个块结束读它（第 6 节第 7 条的例外）【自决】。
  项一侧在实例的块里拒绝把已有意思的名字改绑（标记计划 6.1 第 3 条），理由是那里的定义进实例的表；类型不进任何表，没有那个理由。
  实例上下文已经实现（`contrib/concept` `e755358`、`7a615fe`：`context group.sub begin … end`，进入时 `Concept_Package.place_of` 是 `In_Instance`）。
  以后若接受：条目进实例自己的表，以实例常量的类型里出现的类型变量为参数（先后取它们在常量类型里第一次出现的先后），细则归 D 区。
  实例上下文里固定的类型变量就是这些，不只是各参数的类型里的：没有项参数而多态的实例（`fu :: 'a pmon`）的上下文里 `'a` 也是固定的。【concept C】
- 带标记的普通 `context fixes G structure "G" :: "'a group" begin … end`、locale、class、`instantiation`：原版的报错。
- 没有类型参数的 concept（`natm = "nat monoid" + …`）的块里固定的类型变量是空的，它的 `type_synonym` 永远走原版的路，经 5.1 第 1 处进表。

### 5.4 随声明定下的几件

- **`Typedecl.abbrev` 的返回值**【自决】：没有全局实体时交回 `Local_Theory.full_name lthy b`（假如有实体时它会叫的全名），写进签名的注释。
  误用它去造类型会在 certify 时响亮地失败；交回短名则可能悄悄撞上一个 Pure 的类型名。它改了一个已有函数的文档里的结果，算对 Pure 的改动。
- **`Typedecl.local_alias`**（作者 2026-10-25 批给 datatype 会话的开关）留着，仍是 ML-only、默认 true、同一个名字，但管的范围变宽【自决】：
  管 `basic_decl` 给短名的整一步（原版的别名或登记）。唯一的用户是 `local_datatype`：构造带隐藏参数的 datatype 期间关掉，免得全参数的那个类型也得到短名。
  concept 的 target 不设它。
- **`Typedecl.fixed_names`**（同日批的导出）不变。
- **`local_datatype`** 在出口处调 `Typedecl.abbrev`，右边是 `'a monoid.t`：走 5.1 第 2 处，登记 `t ↦ 'a monoid.t`，与用户写 `type_synonym t = "'a monoid.t"` 是同一个门。
  **`localized_record`** 不藏参数时什么都不用做（record 包最后调的 `Typedecl.abbrev` 走原版的路，经 5.1 第 1 处）；藏参数时同 `local_datatype`。
- sort：条目的右边里 concept 的类型参数带着 concept 声明里的 sort；`read_abbrev` 的 sort 警告（`Ignoring sort constraints in type variables(s)`）不报块固定的类型变量。

### 5.5 mixfix：第一版不做

【已定，作者 2026-12-03 05:04:49「那我建议还是先别做 type 的 mixfix 了，我感觉不是很好，会出事」；他引的是"没有带下标的写法"】

- 经表读的类型（提到 concept 的类型参数的 `type_synonym`；下游带隐藏参数的 datatype）的声明带 mixfix 时，登记之前报错，请用户写短名。报错，不悄悄忽略。
  例：`type_synonym ('b, 'c) r = "'a × 'b ⇒ 'c" (infixr "↝" 0)` 报错；去掉 `(infixr "↝" 0)` 就接受，写 `(nat, bool) r`。
- 5.1 的钩子照样把 mixfix 交给听者（报错就是听者报的）；以后若支持，不用再改 Pure，那时只是多接受今天被拒绝的输入。
- 块里走原版的路声明的类型（`datatype tr … (infixr "⊠" 20)`），mixfix 照今天的样子【自决】：`basic_decl` 的那一步不动，记号进 theory 的文法，指向全局的类型 `monoid.tr`，
  处处读得出，不看标记。这是今天已有的行为，改成报错会新拒绝今天接受的声明。要知道的不对称：这样的类型，短名要标记才读得出，记号不用。【已知，暂未签收】
- 搁置的设计（记号作表里的符号 key、与已有的类型记号相撞时报错）连同它的评审，原样存在 `contrib/local_type_abbrev/ai-artifacts/TYPE_NOTATION_MIXFIX_PARKED.md`，以后重新考虑时从那里接。

## 6. 表的规则

原则：规则与项一侧相同，用户只学一套【concept D】。类型的短名是名字，不是符号，所以走的是项一侧"名字"的那几条。

1. **key 归声明它的 concept**，只在它及其后代的块里、或标记成它们的结构上能裸写（D 区计划 6.2）。
2. **从哪里并进来**：major parent 的表；header 里说 `\<S>`（或 `\<S>` 外面套一串 major 链视图）的假设所说的 concept 的表。
   视图、说别的结构的假设、体内的 `import_concept` 都不带类型的短名。
   这就是作者 2026-11-15、2026-11-21 对名字定的规则【concept D】（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 里的记录，`CONCEPT_D_NOTATION_PLAN.md` 6.3.2）。
   - 类型一侧还多一个理由：类型没有"先由类型挑"，一个 concept 有同一个 concept 的两个视图时（`group_hom` 的 `G`、`H`），那个 concept 的每个短名都会有两个读法。
   - 这说的是一个 concept 的表里有什么；语句里的标记照旧给名字，所以 `lemma structure "G" :: "nat monoid" shows "P (x :: q)"` 读得出。
   - 并进来就是把条目右边里 concept 的类型参数按 major parent 的类型做一次代入。例：`concept ('a, 'b) D = "('b × 'a) monoid" + …`，`D` 的结构上 `q` 读成 `('b × 'a) list`。
3. **同一个类型上一个 key 一个意思**（D 区计划 6.1）：
   - 不加新叶子的 refinement 只能新增 key，不能把继承来的 key 改成别的意思
     【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 7 条）】；
   - 同一个类型上互不相干的两个 concept，在它们的结构类型有重叠处，同一个 key 的意思必须相同；
   - 有自己类型的 concept 可以给继承来的 key 新的意思，只对它自己的类型生效。
4. **"同一个意思"**【自决；concept D 提的】：把两条都代入到同一个结构类型上之后，完全展开的类型相同，且用户自己的参数个数相同。
   声明处在两个 concept 的结构类型能合一的地方比；用到时直接比读出的类型。两处各自声明、展开式相同的缩写不算冲突：类型缩写没有自己的身份。
5. **同一个 concept 再声明同一个短名**【自决】：同一个 theory 里报错；之后的 theory 里，新的取代旧的。
   它照的是作者对项一侧定的规则（D 区计划 6.1"谁可以取代一个条目"一句）。
   理由：重开的块里再写 `datatype tr` 时，Isabelle 接受（全名带 theory 名，不同），类型名与构造子应当同进退。
   **取代怎样记**【concept D 定，放在 D 区项与类型共用的表代码里】：每个条目记着声明它的 theory，与它取代的条目的集合（登记时同一个 concept、同一个 key 还算数的那些），
   由登记函数自己填。一个条目算数，当且仅当没有存下的条目把它列为被取代的。数据只增，theory 合并是并集。
   - 为什么要记：theory A 声明 `q`，B 取代，C 没碰，D 同时 import B 与 C；合并只是并集而不记取代的话，旧条目会被带回来，给出假的第二个读法。
   - 为什么记的是一个集合而不是一个：两支各自取代之后再声明一次，新条目要同时取代那两个。
   - concept D 对过四种情形：单链；一支取代、另一支还是旧的（读新的）；两支各自取代（两个都算数，用到时照第 9 条）；之后再声明（取代两个）。
   - "声明它的 theory"是为名字用的（同一个 theory 里再声明报错）；项一侧的符号在同一个 theory 里再绑是允许的，只用"取代的集合"。
6. **声明处查什么，用到时才报什么**（D 区计划 6.4、6.5）：第 3、5 条在声明处查，冲突时拒绝那条命令。随 header 的 parent 与假设带进来的条目之间的冲突、
   theory 合并之后才出现的冲突，声明处与合并时都不查，读到时照第 9 条。
   - 声明处拿新条目与三样比【concept D 定；作者 2026-12-07 02:35:05「可以写进计划」】：
     这个 concept 没有自己的类型时，它从来源拿到的同名条目；
     别的没有自己类型的 concept 已经声明过这个短名、又会因这条声明多拿到一条的；
     同一个类型上别的 concept 自己声明的同名条目，在两边的结构类型改名错开之后能合一的地方比。
   - 不比的：别的 concept 只是经来源拿到、自己没有声明的条目，那种冲突读到时才报。
7. **与已有的类型同名**：
   - **与 Isabelle 的普通类型同名**（`nat`、`list`、`expr`）【已定，作者 2026-12-06，12.1】：短名的声明接受，不警告；普通类型的声明从不因为与短名同名而被拒绝。
     裸写这个名字时，此处有结构提供这个短名就读短名，Isabelle 的同名类型不算一个读法，也不报错。
     例外只有一种：在这个结构生效（标记写下、块打开）之后、在它管的范围里才声明的类型，从声明起读类型。
     - 道理：结构是在此处局部生效的，它盖住在它生效之前就已存在的全局类型，不看那个类型来自哪个 theory、与短名谁先声明。
       例外里的类型自己也是局部的，而且比结构更新。原版 Isabelle 对 locale 是同一个做法（实测，第 14 节）。
     - 例（`Lib` 里 cm 有短名 `tr`）：
       ```
       theory My imports Lib
       context fixes G :: "nat cm" (structure) begin
         lemma "P (x :: tr)"                 cm 的 tr
         datatype tr = Lf | Nd tr tr         接受；右边的 tr 是它自己
         lemma "Q (y :: tr)"                 刚声明的 tr
       end
       lemma "R (z :: tr)"                                          没有结构：My.tr
       lemma fixes H :: "nat cm" (structure) shows "S (w :: tr)"    cm 的 tr：My.tr 在 H 的标记生效之前就有；要它写 My.tr
       context cm begin lemma "T (v :: tr)" end                     cm 的 tr
       ```
     - 几个结构生效时：类型声明在某个结构生效之后，那个结构就不提供这个名字；剩下的结构之间照第 9 条，一个不剩就读类型。
     - 判定【自决，与 concept D 商定，项与类型两侧相同】：每个结构记下它生效那一刻的类型名字空间（持久的值，不拷贝）；
       读的时候比这个名字那时与现在各被 Isabelle 读成什么，不同就是之后才声明的。
       `hide_type`、locale 重放的别名、把名字改指另一个类型（不是结构生效时读成的那个）的别名因此都算得对，不比序号。
       比的是读法，所以指向结构生效时这个名字被读成的那个类型的别名看不出来、不起作用：别名之后的读法又与那时相同（第 9 节）。
       代码里结构的记录带的是一个函数"裸名 ↦ 结构生效时 Isabelle 把它读成什么"；标记给的就是在它记下的名字空间里查这个名字。
     - 块自己的结构（concept 的块、实例的块）不必另记名字空间：块从 theory 的名字起、不重放别名，块里的声明只在块的 mandatory 前缀下进 theory，
       所以 theory 对一个裸名的读法始终是块打开那一刻的（实测，第 14 节），拿 context 的读法与 theory 的读法比即可。
     - **concept 的块声明一个短名时，对这个名字，块的结构从这条声明起算**【自决，评审 2 查出的缺陷；作者 2026-12-07 04:26:36「可以」】：
       登记短名时，在块的每一层记下那一刻这一层把这个裸名读成什么；之后对这个名字拿现在的读法与记下的比，不与 theory 的比。
       - 为什么要记：短名只进表、不进 Isabelle 的名字空间。只与 theory 比的话，块里早先的一条同名别名会一直盖住后声明的短名，
         `type_alias tz = nat` 之后的 `datatype tz = Lz | Nz tz tz` 会悄悄变成非递归的。
       - 结果：先别名后声明读短名；声明之后再写别名报错（第 9 节"块里的别名"）；重新进入块时没有记录，照 theory 比。没有声明被拒绝。
       - 这是"后声明的局部的优先"在这里的样子；原版对 locale 也是新声明的排在前。
     - 第一段里例外只出现在实例的块里声明的类型（它是 theory 的普通类型，短名只在声明它的那一个块里，5.3；有测试）。
       块里给有结构提供的名字起别名报错（第 9 节），不成为例外；只有指向自己全名的别名（第 9 节放过的那种）会让 concept 的块的结构不再提供这个名字，
       而那时读出的是同一个类型，无害。标记管的普通 context 里的例外（声明的类型、别名）在第二段。
     - 项一侧只在这个例外上与原来不同，已照改【作者 2026-12-06 14:09:03】：`CONCEPT_D_NOTATION_PLAN.md` 6.1"名字类 trigger"后果第 3 条。
   - 与某个 concept 的类型同名（`group`）【自决】：声明处拒绝。否则按类型名写的标记（`structure "G" :: "'a group"`）读到的是短名的展开式。
     拦不住的一种是那个 concept 在短名之后才声明；那时 D 区报"不是 concept 的类型"，是响亮的失败。
8. **类型的表与项的表是分开的**：Isabelle 里类型 `q` 与常量 `q` 本来就并存；并表的来源由同一个函数给出。
9. **一处只能有一个读法**【已定，作者 2026-12-03 07:15:37 对"最先那个提供短名的标记胜出"提出「如果我们此时报错如何？」；
   本会话赞同并报了下面的规则，他 08:02:34「可以」】：一处生效的所有标记里，凡提供这个短名的，读出的类型必须是同一个；
   否则报错，列出各个读法，请用户写展开后的类型（文案在 12.4）。标记的先后（D 区计划 4.1 的六级）对类型不起作用。
   - 有不同读法的三种来源：同一个 concept 的两个结构（`G :: "nat monoid"`、`H :: "int monoid"`，`q` 是 `nat list` 还是 `int list`）；
     两个不同的 concept 各有一个 `q`；块自己的结构加上语句里标记的另一个结构（monoid 的块里标记了 `G :: "nat monoid"`，`q` 是 `'a list` 还是 `nat list`）。
   - 读出同一个类型不算冲突：两个结构的类型相同；`tr ↦ monoid.tr` 这种不依赖类型参数的条目。
   - 读法里带着还没定下的类型参数（8.4 的推断参数）时，照写法比：不是同一个写法就算不同。
   - 理由：类型没有"先由类型挑"，取最先的纯粹看书写位置，是悄悄的选择；以后放宽成"最先的胜出"或加一种写明结构的写法，只是多接受今天报错的输入。
     这与项一侧是同一个态度：项一侧类型定不下来时也报错，不按书写先后兜底（作者 2026-11-09 定）【concept D 2026-12-03 告知；本会话没有核它的转录】。
   - 代价：monoid 的块里只要语句标记了另一个类型不同的 monoid（如 `nat monoid`），`q` 就不能裸写，两边都要写展开式。

**与项一侧不同的地方**（前两条【已定，作者 2026-12-03 08:02:34「可以」，答的是"一处有多于一个不同的读法就报错；退路是写展开后的类型，第一版不加别的写法"】；第三条【自决】）：
- 没有带下标的写法；退路是写展开后的类型。带下标的写法要在类型里写项，是很大的文法改动。
  以后可以加的一种写法（第一版不做）：写明 concept 与它的类型参数，如 `int monoid.q`。类型从结构那里要的只有"哪个 concept、类型参数是什么"，所以不必把结构项写进类型；
  它是去掉的全局缩写的那种写法，但只作一条读法，theory 里不生成东西；以后加不影响已接受的输入。
- 没有"由类型挑"这一步：几个标记给出不同的读法时直接报错（第 9 条）。项一侧先由类型挑，类型定不下来时同样报错；
  先后在项一侧只在两种情形起作用（两条来源的条目是同一个 key 时留靠前的；类型已定而几条来源各有条目匹配时取最靠前的来源）【concept D】，类型一侧这两种都归到第 9 条。
- 不按参数个数挑：写的参数个数与条目的不同就报错，不因此改读成别的。
  例：一个 concept 有不带参数的短名 `list` 时，它的标记生效处写 `nat list` 报参数个数不对，不会退到 Isabelle 的 `list`。以后改成按个数挑不影响已接受的输入。
  【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 5 条）】

**表怎样存、怎样算**【concept D 定，2026-12-03；项一侧同样如此】：
- theory 数据里存的是各个 concept 自己声明的条目，不存建好的表。于是合并就是并集，祖先的块里后来才声明的短名自动进每个已有后代的表。
  类型一侧也不缓存建好的表【自决，concept D 同意；作者 2026-12-07 02:35:05「可以写进计划」】：用到一个短名时，只为这一个名字沿来源现查，
  一次查找之内每个 concept 只算一遍。
- 每个 concept 的来源单独存一份记录【自决，concept D 要的；作者同上】：它的类型参数、结构的类型、拥有这个类型的 concept、major parent 的结构类型的拥有者，与各个来源；
  一个来源带它的 concept、视图常量的链、类型参数的值、它的结构是不是 major parent 的类型。在 concept 声明时由 `Concept_Package.Declared` 的钩子填，项一侧以后可以共用。
- 取代的记录（第 5 条）写成与装的东西无关的一小块：身份（声明它的 theory 的长名与 serial）、它取代的身份的集合、"算数"的判定、并集的合并；
  按（concept，key）取，key 的相等由调用方给（类型一侧是短名）。项一侧以后共用它。
- 一个 concept 的来源（第 2 条）取 A 区存下的 parent 边，不另写一个认法：A 区的 parent 边与这里说的是同一批假设。
  只有整条是 `D (V \<S>)` 的假设算；写在合取里面的不算【concept D 转告作者 2026-12-03 在别的会话里定的；本会话没有核】。
- 查一个短名照项一侧名字的那一条（`CONCEPT_D_NOTATION_PLAN.md` 6.3.3 第 1、2 条；D 区计划 6.3）：自己的声明按 key 顶替拿到的条目；说 `\<S>` 的各个来源之间不排先后；
  设 O 是 major parent 的结构类型的拥有者，O 建好的表里有这个 key 名时，只从这个类型上的来源拿，上面的类型来的都挡住；意思不同的几条都留着，读到时照第 9 条。
  这就是第 3、6 条说的事的实现写法，项一侧的名字以后可以用同一个函数。
- 文件放 `contrib/concept`，两个【自决；作者 2026-12-07 02:35:05「可以写进计划」】：
  表在 `concept_type_notation_table.ML`（结构 `Concept_Type_Notation_Table`；取代的记录是同一个文件里的结构 `Superseding`），
  登记与读法在 `concept_type_notation.ML`（结构 `Concept_Type_Notation`）。
  结构名不用 `Concept_Notation`（公共文件第 9 节留给 D 区的文件）；名字登记在公共文件 11.3。

登记的接口：

```ML
val register_type_key:
  {concept: string, key: binding, params: string list, rhs: typ} -> theory -> entry * theory
  (*converts the parameters to schematic type variables by position; fills in the position, the
    serial, the declaring theory and the entries it supersedes; the checks of rules 3 and 5 are inside*)
```

## 7. 读法

### 7.1 占位的类型构造子

形状：`Type (名字, 写出来的参数)`。名字是一个 YXML 元素，装着短名与位置，正文是短名；编码与解码各一个函数，放在 Pure 的 `Syntax/term_position.ML`，
与它已有的"在名字里编码位置"的做法在一起。
- 类型构造子自己不带位置；Isabelle 已经用这个办法在 pre-term 的名字里带位置。
- 它不可能与真的类型相混：用户的文本写不出 YXML 的控制字符，声明过的类型名都来自 binding。
- 参数照写出来的留着，所以 sort 的准备等通用的遍历照常处理它们。
- 万一漏到 certify，Isabelle 报 `Undeclared type constructor`，不会悄悄通过。Pure 已有一个只活在 pre-term 里的假类型构造子 `_polymorphic_`，是同一类东西。
- 形状只在 Pure 一处：钩子只回答"是不是 key"，占位由 Pure 造。读法的代码只要一个"这个名字是不是占位、短名与位置是什么"的函数；
  "有没有占位"按名字的首字符判断，便宜。【concept D】

### 7.2 parse 时

在 `Syntax/syntax_phases.ML` 的 `_type_name`（调 `Proof_Context.check_type_name` 之前）问一个钩子："这个名字是不是某个 concept 的类型的短名"。
是，就造占位，不报任何 markup；不是，照原版。
- 带点的名字永远不是 key【自决；已知，暂未签收】。答案不看 context 里的标记：项里可能有只有 −200 才看得见的标记。
- **翻译规则里不问**【自决；已知，暂未签收】（`parse_trrule` 与类型、项共用 `parse_asts`，它已有一个 `raw` 标志分开两者）：规则里的占位在打印一侧永远匹配不上，是悄悄的失败。

### 7.3 单独读的类型：在 `Syntax.parse_typ` 里、对每棵语法树各自换

`parse_typ` 对一段文本可能得到几棵语法树，每棵各带一个"成功或失败"的结果，最后由 `report_result` 挑：恰一棵成功就用它，几棵都成功就报歧义。
**换占位放在这一步之前、每棵树各自的结果里**：把这棵树解码成类型，调第二个钩子（读法的听者，按 context 里的标记换，并像 `check_type_name` 那样交回它的 markup），
再把剩下的占位照原版读掉（调 `check_type_name`）；失败就算这棵树失败，markup 记在这棵树自己名下。`report_result` 不动。
- 为什么必须在这一步之前：原版靠"其中一棵提到了未定义的类型名"把那棵树丢掉。占位若留到之后才换，那棵树就活下来，原版接受的输入会报歧义。
- 于是 **`Syntax.parse_typ` 永不交回占位**；没有标记提供这个名字时，报错、它外面的 `Failed to parse type`、出现的时刻、markup 都与原版相同，只显示被选中的那棵树的 markup。
- 为什么不放在 `typ_check` 里：AFP 有工具只调 `Syntax.parse_typ`、不检查，用来认类型名（`Generic_Deriving/derive.ML:906`、`Deriving/derive_manager.ML:49` 等）。
  占位若留到 `typ_check`，某个 concept 一旦声明了一个短名，这些工具对同名的全局类型就全坏了。
- 另留一个早于 stage 0 的 `typ_check`，只管不经 `parse_typ` 而到 `Syntax.check_typs` 的类型（HOL 的 record 类型语法在 parse translation 里自己解码、自己检查）；没有占位时提前返回。
  它经同一个听者读（Pure 导出的 `read_stand_ins`），所以与单独读的类型看见同样的结构，不另求结构【自决，评审 5；作者 2026-12-09 交本会话定】。
- 与 D 区计划 7.2"靠 `parse_typ` 按写出来的名字认标记的 concept"的关系【concept D 确认】：短名被换成展开式，等于按"用户自己的 `type_synonym`"那条走（按展开后的类型的拥有者）；
  refinement 的名字照写出来的留着，前提是没有短名与它同名，这靠第 6 节第 7 条的拒绝。

### 7.4 项里的类型：在 D 区 stage −200 的那一遍里换

不能留给 stage 0：被 binder 限住范围的标记只有 −200 走项时知道管到哪里；D 区自动插入视图的那一步（规格现行的是 `concept_D_step_design_team_2026-11-30/round6/SPEC_v4.md`，A0 至 A4 的编号与本会话核过的 `round4/SPEC_v3.md` 相同【concept D】）
在读标记（A2）之前的 A0、A1 与提前返回里就对写出来的类型调 `cert_typ`。
【concept D 定方向；带标记常量的批里的先后，它说要在它的模型上量过才算数】

分两种批：
- **整批（所有项一起看，语句头上的标记是作为单独的项进这一批的）没有标记常量**（`Pure.implicit_structure`、`Pure.implicit_structure_scope`，以及注解 `t ⟦structure: C K⟧` 的那个常量；
  `Pure.implicit_structure_scope` 只套在写了括号 `(structure "K" :: "T")` 的命令的项上，没有括号、没有标记的命令的项不带这几个常量【concept D 2026-12-06 确认，D 区标记计划 7.1、7.3】）：
  生效的标记处处相同，−200 一开始就用类型一侧换占位的那个函数（7.3 的听者交给 Pure 的也是它）一遍把占位全换掉，然后那一步照原样跑，提前返回照旧。
  这是绝大多数的批；"有没有占位"的判断并进提前返回已有的那一遍。
- **有标记常量的批**：
  1. A0、A1 把含占位的类型当作"未知"：不抄、不问它的拥有者、不分类。
  2. A2 走到每个子项时知道此处生效的标记，对此处的每个类型（写出来的约束、binder 上的约束、`TYPE(T)`，以及 `Const`、`Free`、`Var` 的类型与 `Abs` 的槽）换掉占位。
     后面几种也要换：AFP 的 parse translation 会把解码出来的类型放进那些位置。
  3. A2 换过占位之后，A0 再跑一遍（它只填空槽，幂等），然后 A3、A4 照旧。
- 写在 binder 上的类型（`∀M :: q. …`）在那个 binder 的体之外，读它时不用 `M` 自己体里的标记。
- D 区计划 7.3 的括号套这条命令 parse 的每个项，不看项的形状，所以含占位的项也在内【concept D 2026-12-06 改定，`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 7.3"含义"】。
- −200 不读槽的第三部分（8.5）。

### 7.5 换的时候

对一个占位（短名、位置、写出来的参数），看此处生效的所有标记里提供这个短名的那些，每个给出一个读法（第 6 节第 9 条）。
一个标记若在它生效之后才有同名的类型声明，就不算提供这个短名（第 6 节第 7 条的例外）：
- 一个读法怎样算：写出来的参数个数不等于条目里用户自己的参数个数就报错；否则一次同时的实例化：concept 的类型参数换成由标记的结构项的类型算出的值，按位置的变量换成写出来的参数。
- 各个读法是同一个类型：就是它。
- 有不同的读法：报错，列出它们（文案在 12.4）。来源可以是几个标记，也可以是一个标记的表里带进来的两条意思不同的条目（第 6 节第 6 条）或合并后都算数的两条。
- 某个提供这个短名的标记，类型参数此处还不知道：第 8.4 节。绝不退到 Isabelle 自己的类型，也不因此略过这个标记——那是悄悄换成另一个类型。
- 没有标记提供：照原版读，报错与 markup 都是原版的。这个函数在 Pure 里，只有一份。
  项里的类型在这种情形下报错不带原版那行 `Failed to parse term`，时刻在检查而不在 parse；只涉及原版本来就拒绝的输入。
  没有同名的全局类型时，在原版的 `Undefined type name` 后面接两行：这个名字是哪些 concept 的短名而此处没有结构提供它；请直接写想要的类型（文案已批，12.4）。

悬停与跳到定义：换掉一个占位时，在它的位置报一条指向条目的 entity markup（种类与 Isabelle 自己的类型名相同），声明处报对应的定义标记。
右边是一个全局类型构造子的条目（`tr ↦ monoid.tr`）改报那个类型构造子自己的 markup。
项里的类型的 markup 是从 −200 报的，与 D 区项一侧名字类 key 的报告走同一条通道。【concept D 记下了】

### 7.6 不经过这条路的地方

认"类型构造子的名字"而不是"类型"的地方直接调 `check_type_name`，不经 parser：`type_notation`、`type_alias`、`hide_type`、`instantiation` 与 arity、
`induct … type:`、`cases … type:`、ML 的 `\<^type_name>`、文档的 `@{type}`、`datatype_compat`、代码生成的声明。第一版它们照原版，不认短名。
- 对 `q ↦ 'a list` 这种条目这是对的：短名代表一个类型表达式，不是类型构造子。
- 对 `tr ↦ monoid.tr` 这种条目，这是一处退步【自决，随第 3 节；已知，暂未签收】：今天在声明它的块里写得出 `@{type tr}`、`induct … type: tr`，进表、去掉别名之后要写 `monoid.tr`。
- 读整个类型的地方（`\<^typ>`、`@{typ}`、`typ`）走 `Syntax.read_typ`，认短名。

### 7.7 时间

都是推出来的，没有量。
- 每个被 parse 的类型名：一次钩子调用加一次"是不是 key"的查找；session `Concept` 加载之前钩子的表是空的，没有任何 key 时集合是空的。
- 每次 `parse_typ`：对每棵树读出的类型看一遍有没有占位。
- 每次项检查：没有标记常量的批，多的是"有占位时一遍换掉"；没有占位时只是提前返回的那一遍里多一个判断。有标记常量的批的开销要在 D 区的模型上量。
- 每个占位：走一遍此处的标记，每个标记查一次表，一次实例化，两条 markup。
- 块自己的结构：只在有占位时找；每次项检查找一次，单独检查的类型与 parse 时每棵带占位的语法树各找一次。
  concept 的块里是查一次"此处是哪种块"。
  实例的块里取实例项与它的 concept（`Concept_Instance.instance_term_and_concept`，只拆实例声明时存下的定理，不造规则、不证明）；
  体内实例的宿主 `\<S>` 的类型取自实例项里的自由变量，不推断。
- 不搜任何 fact，不做 concept extraction。

## 8. 读类型时看得见哪些标记

### 8.1 一句话

一个类型看得见它被读的那一刻生效的标记。项里的类型看得见同一位置上一个符号看得见的标记；声明一个东西的类型，看得见声明那一刻生效的标记。
看得见的标记里提供同一个短名的，照第 6 节第 9 条必须给出同一个读法。

**块自己的结构**（D 区计划 4.1 的第 5 级；第一段已实现）：concept 的块里是 `\<S>`，按这个 concept 读。
实例的块里是实例项，按实例的 concept 读；体内实例的实例项里有 `\<S>` 时，再加宿主的 `\<S>`，类型取项里的，按宿主的 concept 读（`CONCEPT_D_NOTATION_PLAN.md` 6.3.7；12.3 第 9 条）。
- concept 的类型参数取自结构的类型：`lm :: 'a list monoid` 的块里，monoid 的 `q`（`'a list`）读成 `'a list list`。
- 实例项与宿主对同一个短名读法不同时照第 6 节第 9 条报错，不像项一侧那样实例在前。
  例：group 重新声明了 monoid 的 `tr`，`concept_instance (in group) gm: monoid = "group.monoid \<S>"` 的块里 `tr` 报歧义，`q` 两边读法相同、读得出。

### 8.2 逐处

1. **项里的类型**（`(x :: q)`、`TYPE(q)`、binder 上的类型；在语句的命题、证明命令、`term`、attribute 与 method 的参数里）：D 区计划 4.1 的第 1 至 5 级的标记都算，由 −200 换。
2. **语句头上的类型**（`fixes`、`constrains`、`obtains` 的变量、标记自己写出来的类型）：看得见语句外面的标记，加上同一条语句里写在更前面的 element 带来的标记；
   命题（`assumes`、`defines`、`shows`）最后一起读，看得见这条语句的全部标记。
   【已定，作者 2026-12-02 16:00:03「同意」，答的是"取这条规则、不加下面说的那次核对"】
   - **先后的规则**【concept D 确认】：一个 element 带来的标记，在这个 element 声明完、parse 完之后才生效。
   - **粒度：切开**。D 区读语句时，把一个 `fixes … and …` 在每个带 `(structure)` 的变量之后切成几个 element，`structure` 子句的每个标记之后同样切。
     于是 `fixes G :: "nat monoid" (structure) and x :: q` 读得出 `q`，而机制仍是上一条。【concept D 说做得到，也倾向切】
     concept D 量过一处（HOL，`concept_D_step_design_team_2026-11-30/round6/session_probe/Fixes_Cut_Probe.thy`）：同一个变量名写两次，
     写在一个 `fixes` 里与写在两个 `fixes` 里报的是同一句 `Duplicate fixed variable(s)`，所以切开不会放过重名。
   - `9d7ef58` 里的切法（`expression.ML` 的 `cut_elem`）在读这个 element 之前一次定下各变量是不是标记、标记的类型，用的是 element 之前的 context；
     而各变量的声明逐段读。第二段读语句的标记之后，`fixes G :: "nat monoid" (structure) and H :: q (structure)` 里 `H` 的标记会读不出 `q`，
     有全局的 `q` 时标记与声明悄悄读成两样。今天不出错（只用块的结构）。
     concept D 改成在声明每个变量的那一步、在当时的 context 里问（作者 2026-12-08「这个要修的，能接受改 Pure」，在 D 的会话里，concept D 转述；
     改动在 `ai-artifacts/concept_D_prototype/pure_batch8/`，报告 `ai-artifacts/concept_D_cut_elem_check_2026-12-08/REPORT.md`；
     concept D 告知已放进私有树的工作区、未提交，2026-12-08 13:23 UTC 重建 Pure、HOL，`Concept_Type_Notation_Test` 等测试都过）。
     它要在类型一侧读语句的标记之前进 Pure；上面那句与"另有全局 `q`"的两个回归测试放在本会话第二段的测试里（12.3 第 3 条）。
   - **短格式的 `for`** 同样切得开：`lemma "…" if "…" for …` 的 `for` 就是一个 `fixes` 的 element（`Pure.thy:563-567`），与别的 element 走同一条路
     （`expression.ML:439-442`），所以 `… for G :: "nat monoid" (structure) and x :: q` 里 `x` 看得见 `G`。
     要知道的后果只有先后：`for` 的 element 排在 `if` 的前面，所以 `for` 上的类型看不见写在 `if` 里的引号里的标记。
     一次读完、切不了的那种 `for` 是 locale 表达式的（`expression.ML:423` 一带），那里 `(structure)` 本来就报错（D 区计划 3.5）。【concept D 核过，同意】
   - **写在更前面的 element 里、管整条语句的引号里的标记算写在前面**：
     `fixes G :: "nat monoid" assumes "monoid G ⟦structure⟧" fixes x :: q` 读得出 `q`。
     必须这样，因为 `assumes "C K" (structure)` parse 之后就变成引号里的那种（D 区计划 7.2）。
     只算不在任何 binder 之内的标记，在 binder 之内的一律不算【concept D 定】：binder 之内的标记管到哪里要读完结构项才知道，提前取会与 −200 判得不一样。
     由 D 区从"只 parse、还没检查"的 element 里取出来。
   - **看不见时读成什么**：`lemma fixes x :: q structure "G" :: "nat monoid" shows …` 里 `x` 的 `q` 看不见 `G`。
     这时：在 monoid 的块里，它读成块自己的 `q`；块外若有同名的全局类型 `q`，读成那个；否则报未定义的类型名。前两种不报错，是悄悄的。
     项一侧接受同一类情形（D 区计划 4.1 末）。
     没有加的一次核对：在 `Expression`、`Proof_Context.prep_stmt`、`Obtain.prepare_obtains` 各加一次检查，声明的变量的类型与整条语句的读法不同就报错；
     它的代价是这三处调用，外加要有一个"保留占位"的 parse。
3. **语句头之外、由命令单独读的类型**（`fix`、`obtain`、`define`、证明里 `have`/`show` 的 `for`、`definition f :: "q ⇒ nat"`、`fun` 的头、`type_synonym` 的右边、
   `datatype` 的字段类型、`typ q`、`[where 'a = q]`）：命令读它时生效的标记——块的结构、外层的语句与块、当前证明块里已写下的、这条命令括号里的。
   证明命令先读变量再读自己的命题，所以 `have "…" if "monoid G ⟦structure⟧" for x :: q` 读不出 `G` 的 `q`，同一个 `have` 的命题读得出。
   【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 8 条）】
   `concept_instance` 的 `for` 同 `fix`：所有变量的类型在同一个 context 里读（`concept_instance.ML` 的 `add_fixes_cmd`），变量带来的标记在那之后才生效，
   所以 `for G :: "nat monoid" (structure) and H :: q` 里 `H` 看不见 `G`，与语句的 `fixes`、`for` 不同【自决；concept D 2026-12-08 指出；已知，暂未签收】。
   要改成切开的读法得改 C 区的代码，为少见的写法不值得；退路是写展开后的类型。
4. **没有语句头的命令的括号**（D 区计划 3.3）管这条命令读的一切，包括写在括号前面的类型：
   `fun f :: "q ⇒ nat" where (structure "G" :: "'a monoid") "f xs = length xs"` 把 `q` 读成 `'a list`。括号写在 `where` 之后只是为了不碰命令自己的语法。
5. **concept 的 header**（`concept 'a D = "'a C" + f: "q" + assumes …`）【自决】：
   - `+` 各项的类型不能写短名，要写展开后的类型。这与项一侧不同（header 的项看得见 parent 的名字）；障碍不在读的先后（major parent 是先读的），
     而在一项是字段还是视图要按写出来的类型名认（`concept_package.ML:118-125`）。
     【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 6 条）】
   - header 的项里（`assumes`、`where` 的右边）的类型，看得见那里的符号看得见的（D 区计划 4.6），即这个 concept 将来的表。

### 8.3 语句头上的类型被读两次

Isabelle 把语句头上 `fixes x :: q` 的类型读两次：`expression.ML:305-307` 的 `declare_elem` 经 `Proof_Context.read_var` 读一次、声明变量；
`:415-422` 的 `prep_elem` 又 parse 一次，`:247` 把它作为 `TYPE(T)` 放进语句的总检查。
两次都在 parse 时换掉占位（7.3），而照 8.2 的先后规则，两次所见的槽相同，所以两次读出的类型由构造相同，进总检查的 `TYPE(T)` 里已经没有占位。
这一部分不为此改 `expression.ML`。

### 8.4 标记的类型参数还不知道（写了 `_`）

已知的情形：标记在槽里、它的语句已经检查过；标记写成 `"K" :: "T"` 且 `T` 写全了；结构项是 context 里已声明类型、类型里没有待定部分的变量。
其余（写了 `_`，或 `C K` 而 `K` 不是这样的变量）【自决】：
- **项里**：D 区的 −200 读到这个标记时，为它的 concept 的每个类型参数建一个推断参数，给结构项加一条约束，换占位时把这些参数放进右边；stage 0 把它们与 `K` 的类型合一。
  约束放在结构项上、视图插在约束与项之间，否则 `monoid G ⟦structure⟧` 而 `G` 是群时会成类型错误。只给真的被用到短名的标记建。
  项一侧量过同一个结构项的各份拷贝共用推断参数（D 区计划 4.3，探针 14），类型一侧没有量；concept D 说这一处要在模型上量。
- **单独读的类型**：没有东西可以共用参数，报错，请用户写出标记的类型或展开后的类型（文案在 12.4）。只要有一个提供这个短名的标记参数未知就报，不略过它。
  只在这个短名的意思用到 concept 的类型参数时报（`seq ↦ 'a list`）；不用到的照常读出（`colour ↦ monoid.colour`、用户自己带参数的 `'b pair ↦ 'b monoid.pair`），
  因为结构是什么类型它们都读成同一个【已定，作者 2026-12-08 14:42:35「采纳」，答的是本会话的这个提议】。
  槽的第三部分里的标记，类型参数只取写出来或声明了的，其余一律算未知：那一处与 −200 是两处代码，必须读不出两样的结果。【concept D】
  - 各形状怎样算【concept D 2026-12-08，它写的转换照此】：槽的前两部分是检查过的 `C K`，concept 取 `C`，类型是 `K` 的；
    第三部分与括号里是 parse 出来的项：`K :: T` 按写出来的类型认 concept，`T` 带 `_` 算未知；`C K` 而 `K` 不是上面那种变量算未知；
    只写了 `K`、不是那种变量的认不出 concept，不算提供任何短名，由项的检查报它的错（那条命令反正报错）。

### 8.5 要 D 区加的

【concept D 已记进 D 区计划第 9 节的待定项；第 1、3、4 条的 Pure 部分已在 `9d7ef58`（`Proof_Context.marks_of`、`bracket_of`、`add_statement_marks`，
`Isar/expression.ML` 的 `prep_piece`），第 2 条是 concept D 写的转换（12.3 第 3 条）】
1. 槽的第三部分："正在读的语句"。装语句头到此为止生效的标记，连同从更前面的 element 里预取的引号里的标记（8.2）。语句激活时清空。
2. 每个标记给出它的 concept，以及此处它的结构的类型（未知为 `NONE`）。
3. 一个函数给出一个 context 里生效的标记。读类型要的是全部，不用它们的先后（第 6 节第 9 条）。各自读哪些：
   - 单独读的类型：命令的括号的那个槽（D 区计划 7.3）、槽的三个部分、所在块自己的结构。
   - −200：这一批里的标记常量、槽的前两部分、所在块自己的结构；不读第三部分。
4. 读语句时切开 element（8.2）。（D 区计划 7.3 的括号现在套每个项，含占位的项不必另说。）

## 9. 第一版不做的与已知的限制

- 实例上下文里依赖它固定的类型变量的声明不接受（5.3），报错，不悄悄不起作用。【已知，暂未签收】
- 不支持经表读的类型带 mixfix，报错（5.5）。块里走原版的路声明的类型的 mixfix 照今天的样子，不看标记【已知，暂未签收】。
- 没有带下标的写法；几个标记给出不同的读法时报错；不按参数个数挑（第 6 节第 9 条与节末）。
- concept 的 header 里 `+` 各项的类型不能写短名（8.2 第 5 条）。【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收（第 6 条），12.1】
- 认类型构造子名字的地方不认短名（7.6）。【已知，暂未签收】
- 短格式的 `for` 上的类型看不见写在 `if` 里的引号里的标记（8.2）。【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收（第 8 条），12.1】
- 证明命令的 `for` 上的类型看不见同一条命令的命题里的标记：`have "…" if "monoid G ⟦structure⟧" for x :: q` 读不出 `G` 的 `q`（8.2 第 3 条）。【同上，第 8 条】
- `concept_instance` 的 `for` 里，变量的类型看不见同一个 `for` 里别的变量带来的标记（与 `fix` 相同，8.2 第 3 条）。【已知，暂未签收】
- 语句头上的类型看不见写在它后面的标记时，可能悄悄读成块自己的或全局的同名类型（8.2）。
- 标记的类型参数还不知道时，单独读的类型里用它的短名报错，要写出标记的类型或展开后的类型（8.4）。
- 带点的名字不是 key，写不出 `monoid.q`；翻译规则里的类型名不经表读（7.2）【已知，暂未签收】。BNF 内部的、标成 concealed 的类型不给短名（5.2）。
- **打印**：提到类型参数的缩写没有事要做（读完就展开，Isabelle 自己也不折回）。走原版的路声明的类型在 D 区打印的那一步做出来之前印长名（第 3 节）【已知，暂未签收】。
  - 有结构提供短名 `u` 的地方，与它同名的别的类型不印成 `u`（那里 `u` 读回来是结构给的类型），印成下一个读得回去的写法，如 `Type_Notation_Test.u`。
    【自决，第二段；作者 2026-12-08 11:27:18「不需要跟我讨论的话我交给你自决」】第一段已推送的代码印成 `u`（实测：`context monoid` 里 theory 的 `u` 印成 `u`、读回 `monoid.u`）：
    原先块里的别名让 `u` 指块的类型，Isabelle 才把 theory 的那个印长；别名去掉之后就印短了。concept D 指出。
  - 做法照 Isabelle 印常量名的现成路子：`extern_const` 经 `Name_Space.extern_if` 问 `printable_const`，`extern_type` 改成同样经 `extern_if` 问 Pure 里新加的钩子 `Printable_Type`（第 10 节）；
    类型一侧否决此处有结构提供的裸名。不是短名的名字只多一次表查找。`pretty_type`、`markup_type` 不问它，与常量一侧的 `pretty_const` 相同。
- `Type.mode_abbrev` 的读法里（文档的 `@{typ}`、record 的字段类型、concept 的 header）短名显示成展开式，不像全局缩写那样保持折着。没有全局实体之后只能如此。
  【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收（第 9 条），12.1】
- HOL 的 record 类型语法 `⦇f :: q⦈` 写在项里时，短名只看得见 context 的标记，看不见同一个项里写的标记；
  这是悄悄的：同一个项里的标记被略过，取的是 context 的标记或同名的全局类型，不报错。【代价作者 2026-12-12 09:03:12 UTC 在会话 B3 签收（第 8 条），12.1】
- **块里的别名**【已定，作者 2026-12-07 09:43:28「可以 批准」，在 concept D 的会话里答 D 区的同一个决定与文案，D 请批时写明类型一侧照做、文案只换名词；
  他 09:33:40 问的是「所以你的建议是禁止对 concept/concept instance context 下的 overloading name 做 alias 吗？」】：
  concept 的块里与实例的块里，`type_alias` 给此处有结构提供的短名起别名，一律报错，不论别名指向什么；
  没有结构提供，但别名将登记的全名已经是一个类型的名字，也报错（文案在 12.4）。
  - 为什么：块里的别名带块的前缀进 theory。对块提供的名字，它在 theory 里占掉长名（块里声明过的 `tw` 之后，长名 `monoid.tw` 连全名都读成别名的目标），
    在块里又多半被短名盖住、给不出用户点名的类型；对块的前缀下已有的类型，它占掉那个类型的名字。
  - 错在 concept D 在 `local_theory.ML` 加的钩子 `Local_Theory.Local_Alias` 里报（常量与类型的别名都经过它；作者 2026-12-07 05:22 UTC 批），在原版声明之前；类型一侧不改 Pure。
  - 包给它自己声明的类型起的别名（`Typedecl.basic_decl` 经 `give_short_name`）指向的正是它自己将登记的全名，两条报错都放过，因为它不占任何名字
    （块外的警告不在此列：`type_alias gq = My.gq` 写在 theory `My` 里照样警告；包起的这种别名那里不会被警告，因为结构生效时的读法不会是刚声明的类型。评审 5）；
    所以实例的块里照常可以声明与短名同名的类型（5.3）【作者 2026-12-07 10:14:45「可以」，在 concept D 的会话里答 D 区的同一条，D 请批时写明类型一侧用同一个判断】。
  - "此处有结构提供"照第 6 节第 7 条的判定，用别名之前的读法。实例的块里先声明了同名类型之后，结构不再提供这个名字，再写别名撞上的是第二条。
  - 于是在 concept 的块里：先别名后声明同名短名，照旧读短名；之后再对这个名字写别名报错。
- **块外有结构提供的地方（第二段起：带标记的 context）**：指向结构生效时这个名字被读成的那个类型的别名不起作用，`type_alias` 照常执行，给一条 warning（文案在 12.4）
  【自决；作者 2026-12-07 04:26:36「可以」，06:44:25 批警告；只在这里给是 09:43:28 那个决定的结果】。
  例：theory 里有类型 `My.gq`，monoid 有短名 `gq`；在带 monoid 的标记的 context 里写 `type_alias gq = My.gq`，`gq` 仍读短名；要那个类型就写长名 `My.gq`。
  先改指过别的类型、再指回来也一样。指向别的类型的别名在那里从那条命令起读（第 6 节第 7 条的例外）。
  - 警告给在"这条别名会被结构盖住"的时候【自决，评审 3；作者 2026-12-07 07:28:26「交给你自决了」】；
    这样的别名可能撤销了前一条，"不起作用"说的是它给不出用户点名的那个类型。项一侧给在"指向此处已经读成的那个"的时候（`CONCEPT_D_NOTATION_PLAN.md` 10.1）。
  - 原因：判定比的是读法（第 6 节第 7 条）。这条别名之后 Isabelle 把 `gq` 读成 `My.gq`，正是结构生效时的读法，看不出有过一条别名。
    要看出它，得在 Pure 的 `name_space.ML` 再开一个口，为少见的写法不值得（第 13 节）。
  - 第一段没有带标记的 context，警告在第二段与标记一起做；第一段的钩子只报上一条的两种错。
- 项一侧的规则相同（`CONCEPT_D_NOTATION_PLAN.md` 6.1、10.1"块里的别名"），只有警告的条件如上不同。

## 10. 对 Pure 的改动

都在 concept 的 Isabelle 分支上。两条硬约束：原版接受的输入行为不变；旧的 ML 签名只增不改。
下面前三个文件的改动【已定，作者 2026-12-03 08:49:52「批准。可以」，答的是本会话列给他的这三个文件的清单】；第四条落在 D 区代码里的两处不在其内。
`parse_typ` 里"把语法树解码成类型"这一步在挑树之前（原版在挑树之后），对原版接受的输入结果相同。
三个文件都在 `hooks.ML` 之后加载（`ROOT.ML:117、151、242、300`）；`term_position.ML` 与 `syntax_phases.ML` 在 `ml_antiquotations.ML`（`:258`）之前，里面不能用 antiquotation。
- `Isar/typedecl.ML`：钩子 `Local_Type_Names`；`basic_decl` 给短名的一步改成先问钩子（5.1；那一步是不导出的 `give_short_name`）；`gen_abbrev` 的分流；
  导出 `fixed_names`；`local_alias`；`read_abbrev` 的警告过滤；`abbrev` 没有实体时的返回值。
- `Syntax/term_position.ML`：占位的类型构造子的编码、解码、"类型里有没有占位"（`stand_in`、`dest_stand_in`、`has_stand_in`）。
- `Syntax/syntax_phases.ML`：`_type_name` 处的钩子 `Stand_In_Name`（翻译规则里关掉）；`parse_typ` 里对每棵语法树换占位的那一步：
  听者的钩子 `Read_Stand_Ins`，照原版读掉剩余占位的函数 `check_stand_ins`，两者合起来的 `read_stand_ins`（第二段起导出：−201 的类型检查也用它，7.3）。
- 这三个文件里新加的名字【自决；作者 2026-12-07 02:35:05「可以写进计划」】就是上面三条里写出来的那些。
- 读法要、而落在 D 区代码里的两处：切开 element（D 区读语句、遍历原始 element 的地方，`Isar/expression.ML`）；槽的第三部分（`Isar/proof_context.ML`）。
  它们在 D 区标记那一批对 Pure 的改动里（标记计划 7.1 至 7.4），作者 2026-12-07 接受了那一批的量，concept D 已在 concept 的私有树提交（9d7ef58）
  【concept D 2026-12-07 通知；补丁与测试在 `ai-artifacts/concept_D_prototype/pure_batch3/`；本会话没有核】。除此之外这一部分不改 `Isar/expression.ML`。
- 第二段加的第四个文件 `Isar/proof_context.ML`【自决；作者 2026-12-08 11:27:18「不需要跟我讨论的话我交给你自决」，答的是本会话提的这处改动】：
  钩子 `Printable_Type` 与函数 `printable_type`，`extern_type` 改走 `Name_Space.extern_if (printable_type ctxt)`（第 9 节"打印"）。没有登记时与原版相同（`extern` 就是 `extern_if (K true)`）。
  形状与 concept D 在同一个文件里加的 `Printable_Const` 相同、各管各的名字空间，concept D 也选这个形状。登记要此处全部的结构，到时与另两个钩子一起放进 D 区的文件（12.3 第 3 条）。
  - 作者认为常量一侧的打印"治标不治本"，交一个 Fable agent 定根本的做法；
    它的结论（`ai-artifacts/concept_D_print_exception_decision_2026-12-08/DECISION.md` 第 8 节）：两个钩子都保留、形状不变；
    D 区的错在用了"有来源提供这个名字"，而不是读入用的那个判定（带第 6 节第 7 条的例外）。
    类型一侧的 `printable` 用的就是读入与别名检查共用的判定 `provides`（带那条例外），没有这个毛病。
  - 作者看过之后准了（2026-12-09 04:07:16，文件头的状态）：私有树 `b3f9aa7`，在 D 的 `Printable_Const` 旁边。
- 类型一侧还用 concept D 的钩子 `Local_Theory.Local_Alias`（`Isar/local_theory.ML`，作者 2026-12-07 05:22 UTC 批，同在 9d7ef58）报第 9 节的错（第二段起还给那里的警告）；
  在同一个 theory 里项一侧的警告占了优先级 0，类型一侧登记在 1。

## 11. 对别的区的要求

- **A 区（`Concept_Package`）与 C 区（实例上下文）**：三种情形的那个槽（5.2），concept A1 已做；C 区做实例上下文时在它的 `setup` 里调 `Concept_Package.in_instance`。
- **D 区**：`register_type_key` 与第 6 节的规则；取代的记录（第 6 节第 5 条，项与类型共用）；听 7.2、7.3 的两个钩子；7.4 的两种批；7.5 的换法与 markup 的通道；
  8.4 的推断参数；8.5 的四条。concept D 已同意方向；7.4 与 8.4 里带标记常量的那些先后要在它的模型上量。
  其中哪些由本会话在第一段里先写，见第 4 节。
- **类型层**：两个 concept 之间沿 major parent 的类型代入（"`'a D` 的结构，按祖先 `C` 读时 `C` 的类型参数是什么"）。

## 12. 决定与待定

### 12.1 作者的决定

| 时刻（UTC） | 原话 | 定下的 |
|---|---|---|
| 2026-12-02 10:50:04 | 「我们现在完全不用管 locale 了，要在 concept 上能用」 | 第 1 节第 3 条 |
| 2026-12-02 10:55:48、10:55:58 | 「你认为跟 symbols and short names 一样做到 notation table 里如何？」「可以是一个专门给 type world 的 notation table」 | 第 1 节第 2 条 |
| 2026-12-02 11:53:07 | 「赞同去掉全局缩写，表的条目直接存右边」；同一条消息：「你俩可以先写接口草图，但我建议之后设计上的更多事项要积极地发起 Opus agents 来讨论，辩论」 | 第 1 节第 1 条；怎样推进 |
| 2026-12-02 12:45:44 | 「赞同把这个 feature 并进 concept，local_datatype 和 localized_record 直接排在 concept」 | 第 1 节第 4 条 |
| 2026-12-02 12:56:28 | 「可以」 | 把上一行写进公共文件第 9 节的那一条，含线 `… → concept → localized_record → local_datatype → dev_patches` |
| 2026-12-02 14:53:37 | 「不需要跟我讨论的我请你自决」 | 【自决】各条的授权 |
| 2026-12-02 15:49:44 | 「倾向于是，但交给你自决」 | 块里走原版的路声明的类型也进表（第 3 节） |
| 2026-12-02 16:00:03 | 「同意」 | 语句头上的类型看得见哪些标记，不加核对（8.2 第 2 条） |
| 2026-12-03 05:04:49 | 「那我建议还是先别做 type 的 mixfix 了，我感觉不是很好，会出事」 | 5.5 |
| 2026-12-03 07:15:37、08:02:34 | 「如果我们此时报错如何？」；「可以」 | 一处只能有一个读法；退路是写展开后的类型，第一版不加别的写法（第 6 节第 9 条，节末前两条） |
| 2026-12-03 08:08:56 | 「可以」 | 12.4 的文案 |
| 2026-12-03 08:41:35 | 「可以」 | 由本会话接着做（文件头、第 4 节） |
| 2026-12-03 08:49:52 | 「批准。可以」 | 对 Pure 的三个文件的改动（第 10 节） |
| 2026-12-03 09:32:23 | 「好，准备 compact，之后开工」 | 开工写第一段的代码（第 4 节），答的是"compact 之后，开工写第一段的代码吗？" |
| 2026-12-05 05:21:32 | 「1. 可以 2. 可以」 | Pure 的三个文件在私有树的一份拷贝里改；只限这份拷贝的长期构建授权（文件头"状态"） |
| 2026-12-05 05:21:49 | 「尽量在 cslh19 上跑计算、编译、实验等」 | 构建放在 cslh19 上（文件头"状态"） |
| 2026-12-06 08:35:26 | 「1. 批准。建议 "Please write one of the above candidate type"」「3. 批准」「4. 批准」「5. 批准」 | 12.4 的四句；其余几句他提了问题（12.5） |
| 2026-12-06 09:14:11 | 「1. 可以」「2. 批准」「3. 按你建议来」「6. 建议 …你觉得如何？」「7. 批准」 | 12.4 的复数 `types`、提示行、带参数时的印法、同一个类型上两个 concept、与 concept 同名 |
| 2026-12-06 09:33:44、10:23:17 | 「在新的 context/theory 中用户定义 datatype 是非常正常的需求，不应该被拒绝」；「你通过读出来看一下是否是新的这种方式很蠢。问题不在于读取，而是此时冲突时的解析」 | 不要声明处读回核对、拒绝声明的做法（第 13 节） |
| 2026-12-06 14:06:42 | 「如果 global dataype 是之前的，那么我们始终 concept local 的 short name 优先，不报错」；同一条：「丁 此时建议短名优先？因为短名是来自于 local context 的？local 的优先？」 | 第 6 节第 7 条：结构生效之前已有的同名类型被短名盖住，不报错；短名与类型在互不导入的两个 theory 里时同样（他以问句提出，本会话答是） |
| 2026-12-06 14:09:03 | 「赞同也改成读刚定义的那个」 | 项一侧照第 6 节第 7 条的例外改，归 concept D |
| 2026-12-06 14:14:12 | 「1. 按你建议来吧」「2. 可以」 | 第 1 句：concept 的块里声明短名的规则保持不变（第 6 节第 3、5 条；本会话的建议是两处都保持）；第 2 句：第 6 节第 7 条的例外 |
| 2026-12-07 02:35:05 | 「可以写进计划」 | 实现上的五项写进计划，答的是 2026-12-05 那一问：两个文件与结构的名字（第 6 节末）；Pure 里新加的名字（5.1、第 10 节）；类型一侧不缓存建好的表、来源单独存一份记录（第 6 节"表怎样存、怎样算"）；声明处与哪三样比（第 6 节第 6 条） |
| 2026-12-07 04:26:36 | 「1. 需要跟我讨论的请讲，否则我交给你自决」「2. 可以」 | 答的是本会话报的评审 2 的各条意见与改法。第 1 句：改法由本会话自决；第 2 句：两条新说法可以写进计划——concept 的块声明一个短名时块的结构从这条声明起算（第 6 节第 7 条），指向名字本来就指的类型的别名不起作用（第 9 节） |
| 2026-12-07 06:44:25 | 「1. 批准」「2. 批准」 | 第 1 句：类型一侧挂 concept D 的钩子 `Local_Theory.Local_Alias`，对不起作用的别名给警告，文案照 12.4（项一侧已批原文只把 `terms` 换成 `types`）；第 2 句：搬进 `contrib/concept` 的两个新文件 `concept_type_notation_table.ML`、`concept_type_notation.ML` |
| 2026-12-07 07:28:26 | 「1. 交给你自决了」「2. 交给你自决了」 | 答的是评审 3 之后本会话请他定的两件，本会话都照自己的建议定：第 1 件，警告的条件放宽到"这条别名会被结构盖住"（12.4、第 9 节）；第 2 件，第一段的两个检查登记在 stage −201（第 4 节） |
| 2026-12-07 09:33:40、09:43:28（在 concept D 的会话里） | 「所以你的建议是禁止对 concept/concept instance context 下的 overloading name 做 alias 吗？」；「可以 批准」 | concept 的块里与实例的块里给有结构提供的短名起别名报错，加上"全名已是现有的"那一条兜底；三句报错文案。D 请批时写明类型一侧照这个决定做、文案只换名词（第 9 节"块里的别名"、12.4） |
| 2026-12-07 10:14:45（在 concept D 的会话里） | 「可以」 | 指向自己将登记的全名的别名两条都不查（包给自己声明的东西起的名）；D 请批时写明类型一侧用同一个判断（第 9 节"块里的别名"） |
| 2026-12-07 11:36:36 | 「全部下令」 | 把第一段放进私有树与 `contrib/concept`，在私有树里构建 Pure、HOL、Concept 并在 Concept 上跑测试，两次提交、不推送（文件头的状态） |
| 2026-12-07 11:43:21 | 「批准」 | 测试的七个新文件进 `contrib/concept/tests/Type_Notation/`，跟代码一起提交；`tests/ROOT` 加 session（文件头的状态） |
| 2026-12-07 14:02:32 | 「下令」「代码评审通过了吗？」 | 推送私有树（`08cd16b`，连同 `9d7ef58`）；本会话答 09:43:28 之后写的部分没有评审过 |
| 2026-12-07 15:02:41 | 「好」 | 启动评审 4，审那些部分（第 14 节） |
| 2026-12-08 00:34:54 | 「可以」 | 照评审 4 补测试、改计划，`markers` 改用 C 区的入口，在私有树构建并提交（12.3 第 1、9 条） |
| 2026-12-08 00:51:13 | 「1. 推送」「2. 请先 compact 之后可以开工」 | 推送 `contrib/concept` `9545bd5`；第二段照本会话列的范围开工，先 compact（12.3 第 3 条） |
| 2026-12-08 11:27:18 | 「1. 不需要跟我讨论的话我交给你自决，否则请一件一件来讲」 | 打印的修法（`Printable_Type`，第 9 节"打印"、第 10 节）由本会话定 |
| 2026-12-08 14:31:54 | 「这一稿可以了」 | 8.4 的报错文案（12.4）；名词 type abbreviation、structure 是他改的 |
| 2026-12-08 14:42:35 | 「采纳」 | 8.4 的报错只在意思用到 concept 类型参数的短名上报 |
| 2026-12-08 14:56:07 | 「可以，先做评审」 | 评审 5（第 14 节） |
| 2026-12-09 02:04:25 | 「1. 可以。第三点，你拿不定的话 run a Fable agent to 决策」；同一轮另一条「2. 你自决吧」 | 照评审 5 的裁定改；−201 的类型检查由本会话定（选了乙，7.3）；是否补跑辩护由本会话定（不补跑） |
| 2026-12-09 02:27:34 | 「在 compact 后可以照第 1 步做」 | 第二段第一次搬家（12.3 第 3 条）：私有树里 `syntax_phases.ML` 导出 `read_stand_ins`；`contrib/concept` 里除打印钩子之外的改动与测试；本机拿锁构建、两边各提交一次；不推送 |
| 2026-12-09 02:57:58 | 「照第 1 步做，批准 构建、提交，推送」 | 第 1 步的构建、两次提交与推送（私有树 `9572d05`，`contrib/concept` `84d2e80`；文件头的状态） |
| 2026-12-09 04:07:16 | 「可以，照第 2 步做，批准构建、提交、推送」 | 看过 Fable agent 关于打印的结论之后，第 2 步的构建、两次提交与推送（私有树 `b3f9aa7`，`contrib/concept` `0f1eb3a`；第 10 节） |
| 2026-12-12 09:03:12（在会话 B3 里） | 「第 4 组代价全部签收」 | 签收的是 B3 08:59:19 列给他的"代价第 4 组：结构标记与类型短名"九条，第 5 至 9 条是本计划的：参数个数不对报错（第 6 节节末）；header 的 `+` 各项不能写短名（8.2 第 5 条）；与祖先共用类型时不能声明同名而意思不同的短名（第 3 节、第 6 节第 3 条）；`for` 与 record 类型语法看不见同一条命令、同一个项里的标记（8.2 第 3 条、第 9 节）；`@{typ}` 等处印成展开式（第 9 节）。转述者 concept D，本会话在 B3 的转录里核过两条原文 |
| 2026-12-12 09:24:18（在会话 B3 里） | 「我现在不是很想继续签收代价了，请把所有的代价都列为已知，暂不签收」「然后我们的工作先继续进行」 | 还没签的代价标【已知，暂未签收】，不再拿去请他签；本计划是七条：原版的路的 mixfix（5.5）、印长名（第 3 节、第 9 节）、认类型构造子名字的地方（7.6）、实例上下文里依赖固定类型变量的声明（5.3）、带点的名字与翻译规则（7.2）、`concept_instance` 的 `for`（8.2 第 3 条）、块里声明的类型名都成了 key（第 3 节）。转述者 concept D，本会话在 B3 的转录里核过原文 |

作者中途问过而后来改了的：mixfix 他 2026-12-02 16:10:48 问「支持这个很困难吗？这还是挺有价值的？」，
16:16:44「可以用对 term 中的 symbol 同样的技术来做吗？去顶替吗？」，2026-12-03 02:37:08「或者在出现冲突的时候报错你觉得如何？」；最后定的是上表 05:04:49 的那一句。

### 12.2 本会话照授权定的

第 1 至 11 条在 2026-12-02、12-03 定的当时告诉了作者，其中前五条是用户因此得不到什么的，向他逐条说明过。
第 12 至 14 条是校对（2026-12-03）查出来没有单独向他说过的，本会话同日补报给他：
1. concept 的 header 里 `+` 各项的类型不能写短名（8.2 第 5 条）。
2. 实例上下文里依赖它固定的类型变量的声明第一版拒绝，报专门的一句（5.3）。
3. 与某个 concept 的类型同名的短名在声明处拒绝（第 6 节第 7 条）。与 Isabelle 的普通类型同名时怎样，作者 2026-12-06 已定（同一条、12.1）。
4. （作废）声明处读回核对、不对就拒绝：作者 2026-12-06 否定（第 13 节）。
5. 走原版的路声明的类型：声明块里印长名、认类型构造子名字的地方写长名（第 3 节、7.6）；它的 mixfix 照今天的样子（5.5）。
6. 标记的类型参数未知时：项里靠推断；单独读的类型报错，不略过这个标记（8.4）。
7. 同一个 concept 再声明同一个短名：同一个 theory 里报错，之后的 theory 里取代（第 6 节第 5 条）。
8. "展开式相同就是同一个意思"（第 6 节第 4 条）。
9. `Typedecl.local_alias` 管的范围变宽；`Typedecl.abbrev` 没有实体时交回假想的全名（5.4）。
10. 没有标记提供短名、也没有同名的全局类型时，在原版的报错后面加两行提示（7.5；文案已批，12.4）。
11. 评审查出的机制上的各处更正（条目的表示、每棵语法树各自换、没有标记常量的批、三种情形的槽等）。
12. 不按参数个数挑：写的参数个数与条目的不同就报错（第 6 节末第三条）。它 2026-12-03 两次列在问作者的话里，他当时没有就这一条表态；2026-12-12 在会话 B3 签收了这条代价（12.1）。
13. class、`context fixes …`、`instantiation` 里保持原版（第 1 节第 3 条）。
14. 几处小的限制（第 9 节）：HOL 的 record 类型语法里的短名只看得见 context 的标记，且是悄悄的；`Type.mode_abbrev` 的读法里短名显示成展开式；
    块里的 `type_alias`、`alias` 命令照原版；concealed 的类型不给短名；带点的名字不是 key；翻译规则里的类型名不经表读；
    证明命令的 `for` 上的类型看不见同一条命令的命题里的标记。

2026-12-06 定的，同日告诉作者：
15. 实例的块里声明一个与实例的 concept 提供的短名同名的类型：接受，从声明起到这个块结束读它（5.3）。
    它是作者定的第 6 节第 7 条的例外在实例的块里的样子；与项一侧在实例的块里拒绝改绑不同，理由写在 5.3。
16. 实例项与宿主对同一个短名读法不同时报错，不像项一侧那样实例在前（8.1）：照第 6 节第 9 条，类型没有"由类型挑"。
17. 判定"类型是不是在结构生效之后才声明的"的做法（第 6 节第 7 条"判定"）；块自己的结构拿 theory 的名字空间比。

2026-12-07 评审 2 之后定的，同日告诉作者，他答「否则我交给你自决」「可以」（12.1）：
18. concept 的块声明一个短名时，对这个名字，块的结构从这条声明起算（第 6 节第 7 条）。
19. 指向名字本来就指的类型的别名不起作用，列为限制（第 9 节）。
20. `Typedecl.give_short_name` 不导出：没有 Pure 之外的调用者（5.1、第 10 节）。`Syntax_Phases.read_stand_ins` 第二段起导出：
    −201 的类型检查经它读（评审 5，7.3）；−201 的项检查直接调类型一侧换占位的函数，为的是第 22 条。
21. 报歧义时一条候选属于哪个结构，按结构在此处的次序认，不按打印出来的字认；文案不变（12.4）。
22. 块自己的结构每次项检查只找一次（7.7）。单独检查的类型经听者读，每个带占位的类型找一次（评审 5）。

2026-12-07 评审 3 之后，作者把要他定的两件交给本会话（12.1，07:28:26）：
23. 别名的警告给在"这条别名会被结构盖住"的时候，取代原先的两个条件；文案不变（12.4、第 9 节）。项一侧由 concept D 定（它保留原条件）。
    09:43:28 的决定之后，警告只在第二段的带标记的 context 里给。
24. 第一段的两个检查登记在 stage −201，在 D 区的 −200 之前，并进 D 区那一遍时去掉（第 4 节）。

2026-12-07 照作者 09:43:28 的决定做类型一侧时定的：
25. 指向自己将登记的全名的别名（包给它自己声明的类型起的那条）不报错，两条都不查（第 9 节"块里的别名"）；块外的警告照查（评审 5）。
    本会话告诉 concept D 它的 typedef 的 Rep/Abs 同样会撞上兜底；D 照改，并把同一条报作者，作者 10:14:45「可以」（12.1）。
26. 第 3 句报错里的类型名按它在 theory 里的写法印（如 `lm.gq`），不按块里的：块里刚声明的同名类型在块里印成裸名，与别名的名字分不开。

### 12.3 待定

1. **第一段都已推送**：私有树 `08cd16b`（连同 concept D 的 `9d7ef58`）；`contrib/concept` `f6ac124` 与 `9545bd5`。
   `syntax_phases.ML` 两边都改了，三方合并时只有签名里一处相邻的冲突，两边都保留；concept D 评审后的改动再合并一次，没有冲突。
   开发目录的拷贝等于 `08cd16b` 的 Pure；`pure_orig/` 是 `9d7ef58` 里的那一份，`pure.diff` 只是本会话的改动。
2. **接下来三件事的次序**【已定，作者 2026-12-07 03:07:03「好」，答的是本会话提的次序；03:07:15「开工前必须 compact」】：
   先评审 2026-12-06、12-07 新写的部分（已做，评审 2、3）；再把第一段搬进 `contrib/concept` 与私有树并提交（已做，2026-12-07）；然后第二段开工。
3. **第二段由谁接到 D 区读标记的代码上**（第 4 节）：D 区 stage −200 那一遍里的事（带标记常量的批、−200 里各动作的先后、推断参数）由 concept D 接，
   在那一遍里调本会话给的函数；槽的第三部分与切开 element 已在 `9d7ef58`。concept D 2026-12-08 同意。第一段里表的那部分由本会话写了（文件与结构名在第 6 节末）。
   **接口**【concept D 2026-12-08 同意；名字本会话定】：
   - 读法函数吃的是"提供短名的结构"的记录 `Concept_Type_Notation.provider`（concept、结构的类型、它生效时的读法、写法与位置），每个结构的每个 concept 一条，不吃标记本身：
     −200 里手里的是 D 区已经读好的来源，由本会话再认一遍 concept 就是同一个标记的第二种读法（8.4）。结构的类型未知为 `NONE`，只出现在单独读的类型里；
     −200 里未知的由 concept D 给带推断参数的类型。
   - 标记到记录的转换由 concept D 写在它的文件里，打印、读项、读类型三处共用（concept 要按写出来的类型认，那是 D 区的读法）。
   - 加载先后：D 区的文件调本会话的函数，排在后面，所以要此处全部结构的三个钩子（`Read_Stand_Ins` 的听者、`Local_Alias` 上的别名检查、
     第二段加的 `Printable_Type`）到 concept D 提交读标记的那部分时改在它的文件里登记，本会话同一次去掉这三处在本会话文件里的登记与 −201 的项检查。
     −201 的类型检查不动：它经听者读（7.3），听者换了结构它跟着换。在那之前三个钩子按块的结构登记在本会话的文件里。
   - 所以单独读的类型看标记、带标记处的警告，端到端要等 concept D 的转换；本会话的这两件先用手造的记录测。
   - 接上之后要补的端到端测试，含 concept D 改 `cut_elem` 的两个回归测试（8.2 第 2 条），以及 `concept_instance` 的 `for` 的读法（8.2 第 3 条）。
   **本会话做的**【范围：作者 2026-12-08 00:51:13「2. 请先 compact 之后可以开工」；照上面的接口，把标记转成记录改归 concept D，已报作者】：
   读法函数吃记录（含 8.4 的报错）、块的结构的记录、别名检查与带标记处的警告、打印（`printable` 与 Pure 的 `Printable_Type`）、8.4 的文案（已批，12.4）。
   都在开发目录的 `stage2/` 里写好，评审 5 之后照改、在 cslh19 上测过（2026-12-09）。
   **分两步搬进去，都已提交并推送**，每步都在本机拿锁构建，Concept 与测试 session 都通过：
   - 第 1 步（作者 2026-12-09 02:27:34 准、02:57:58 准推送）：私有树 `9572d05` 只放本会话的 `syntax_phases.ML`（导出 `read_stand_ins`，一行），
     `contrib/concept` `84d2e80` 放除打印钩子那一行登记之外的改动与测试。
   - 第 2 步（作者看过 Fable agent 关于打印的结论之后，2026-12-09 04:07:16 准）：私有树 `b3f9aa7` 放 `proof_context.ML` 的 `Printable_Type`（第 10 节），
     `contrib/concept` `0f1eb3a` 放那一行登记与 `context monoid` 里印长名的那条测试。
4. **要在 D 区的模型上量的**：带标记常量的批里换占位的先后（7.4）；类型参数未知时的推断参数与视图的插入（8.4）。归 concept D。
5. **开工时要各跑一次的**（2026-12-05 都已跑过，cslh19 上的 `Concept_TN`）：包自己在内部开的嵌套层读得到 5.2 的槽（datatype 经 BNF 的嵌套层登记成功）；
   `typedef` 在块里可用；`setup_lifting` 在块里不可用，原因与短名无关（块存的 fact 带 concept 的前提），已告诉 concept A1。
6. 12.5 的各条文案。
7. **第二段里第 6 节第 7 条的判定**：每个标记的记录里带它生效那一刻的类型名字空间，读的时候照那一条判定。
   concept D 起草的标记那批 Pure 改动里要留出这一项，已告诉它（2026-12-06）。
   类型一侧的结构记录要的是函数"裸名 ↦ 那时的读法"，标记给 `Name_Space.intern` 它记下的名字空间即可，已告诉它（2026-12-07）。
   concept D 2026-12-07 确认已留：`Proof_Context` 里标记的记录是 `{term, pos, consts: Consts.T, type_space: Name_Space.T}`，添标记时填 `type_space ctxt`。
8. **第二段的底**：`contrib/concept` `9545bd5` 与私有树 `08cd16b`。开发目录里的 `base/` 是第一段用的快照（`contrib/concept` 6850662 已提交的文件），第二段不再用它；
   第二段在开发目录的 `stage2/` 里改（`9545bd5` 的包文件与 `tests/Type_Notation` 的拷贝），由 `build2_cslh19.sh` 在 cslh19 上构建。
   - 搬进去时撞上一处：`concept_import.ML` 在钩子 `Concept_Package.Declared` 上占了优先级 10，表的那个钩子改用 20（concept D 未加载的 `concept_notation.ML` 用 0，与 `concept_reasoner.ML` 同号，已告诉它）。
9. （已做）`markers` 改用 C 区的轻入口 `Concept_Instance.instance_term_and_concept`（concept C 2026-12-07 应本会话的请求做的，`2e8798a`），
   与评审 4 补的测试一起提交在 `contrib/concept` `9545bd5`（已推送）。
   第二段里 `markers` 改名 `block_providers`；体内实例的宿主照 D 区的 `block_sources` 取：实例项里有 `\<S>` 时才算，类型取项里的
   （实例上下文只固定实例项里的变量）。第一段总加宿主、类型由 context 推。实测（2026-12-08）：写成 `concept_instance (in group) gn: monoid = "lm :: nat list monoid"` 的，
   存下的实例项仍是 `group.gn \<S>`（实例的常量作用在 `\<S>` 上），所以至少这种实例两种取法读出的相同，这一改是为两边一致。
10. **第二段要定的：括号里把类型写在项里的标记**（评审 3 提出）：`(structure "K :: q")` 的 `q` 在项里，parse 括号时进来，检查时才换（`read_structure_mark` 用 `Syntax.parse_term`）；
   写成 `(structure "K" :: "q")` 的经 `Syntax.parse_typ`，parse 时就换。第一段只用块自己的结构，两个时刻读法相同；
   第二段里两个时刻生效的标记可能不同，要定前一种在哪个时刻、按哪些标记换。
   - concept D 2026-12-08 告知的改动（作者交 Fable agent 定的，尚未进私有树）：命令把证明交给用户时（`Toplevel.local_theory_to_proof'`），
     括号的标记在证明的 context 里检查一次，放到槽的 `outer` 最前面，`Bracket` 槽清空。于是证明里 `bracket_of` 为空，括号的标记以检查过的 `C K` 出现在 `outer` 里；
     命令自己读的项照旧看 `bracket_of`。类型一侧取标记的代码不用改；这里多了一个检查括号项的时刻，定这一条时要算上。
11. （已定，写进 8.4）8.4 的报错只在意思用到 concept 类型参数的短名上报【作者 2026-12-08 14:42:35「采纳」】。

### 12.4 已批的用户可见文案

文案的公共规则照 `CONCEPT_PLAN_INDEX.md` 第 10 节，其中与本节有关的：叫用户去做什么的那一行以 "Please" 开头；一段报错里不重复同一个名字。
`⌂` 表示附位置。单独读的类型出错时 Isabelle 自己在末尾加一行 `Failed to parse type`，下面不写。

**一处有不同的读法**（第 6 节第 9 条）
【已定，作者 2026-12-06 08:35:26「1. 批准。建议 "Please write one of the above candidate type"」；它取代 2026-12-03 08:08:56 批的那一版（首行带 ": the structures of this context bind "q" to different types"、来源不带括号、
末行 `Write the intended type directly instead of the name`），改的缘由是 "Please" 的规则与 concept D 去重的版式。
末行照候选至少两个写成复数 `types`：作者 2026-12-06 09:14:11「1. 可以」】。首行的 `⌂` 指向用户写短名的地方，候选后面的指向那个标记写在哪里。

```
Ambiguous type name "q"⌂
Candidates:
  nat list    (from "monoid G"⌂)
  int list    (from "monoid H"⌂)
Please write one of the above candidate types
```

- 它照的是 D 区已批的同类歧义报错（`CONCEPT_D_NOTATION_PLAN.md` 10.1"同一个结构的几个 concept 把这个 key 绑到不同的项"）。
- 候选的每一行：左边是这一处照这个结构会读成的类型（单独成行，不加引号）；括号里是来源，写成"concept 作用在结构上"。例子里的名字与类型用的时候填实际的。
- 句子不变的几种情形：来源是块自己的结构时不带位置（`'a list    (from "monoid \<S>")`）；
  同一个结构经 header 带进几个 concept 的短名时，括号里写带来它的 concept（`nat    (from "cm \<S>")`）；
  某个结构的类型还没定下来时，没定的部分印成 `_`（`_ list    (from "monoid M"⌂)`，第二段才有）；
  短名带参数时（写的是 `(nat, bool) r`），首行引的名字是 `"r"`，候选印整个类型读出来的样子。
- 同一个 concept 在互不导入的两个 theory 里各声明一次、合并之后，两行括号里相同（`(from "monoid \<S>")`）；项一侧的同类情形 D 区也还没有拟稿。
- 句子里没有数字，候选至少两个，所以没有单复数两版。

**同一个 concept 在同一个 theory 里再声明同一个短名**（第 6 节第 5 条）【已定，作者 2026-12-06 08:35:26「3. 批准」】：

```
The type name "q"⌂ is already bound to the type "'a list" in concept "monoid"
Please use a different name
```

- 引号里的类型照声明它的 concept 写的样子印：用户自己的参数用声明时写的名字，如 `"'a × 'b ⇒ 'c"`（`('b, 'c) r` 的右边）
  【已定，作者 2026-12-06 09:14:11「3. 按你建议来」，答的是本会话对"短名带参数时显示什么"的回答；第 3 至 6 句都照这样印】。

**没有自己类型的 concept 重新定义它继承的短名**（第 6 节第 3 条）【已定，作者 2026-12-06 08:35:26「4. 批准」】：

```
The type name "ov"⌂ is already bound to the type "'a set" in concept "group"
Concept "comm_group" inherits this name and cannot define it again
Please use a different name
```

**祖先声明一个短名，而某个没有自己类型的后代已经用另一个意思声明过它**（第 6 节第 3 条）【已定，作者 2026-12-06 08:35:26「5. 批准」】：

```
The type name "cq"⌂ is already bound to the type "'a × 'a" in concept "comm_group", which inherits the names of concept "group"
Please use a different name
```

**同一个类型上另一个 concept 已有意思不同的短名**（第 6 节第 3 条）【已定：作者 2026-12-06 09:14:11 提出第二行的写法，问「你觉得如何？」，本会话赞同】：

```
The type name "k"⌂ is already bound to the type "bool" in concept "r2"
Concepts "r2" and "r3" both apply to structures of the type "'a group", and on that type a name must have only one binding
Please use a different name
```

- 第二行引的类型是两个 concept 的结构类型重叠的那一部分：`natm`（`nat monoid` 上）与一个 `'a monoid` 上的 concept 印 `"nat monoid"`。

**写的参数个数与短名的不同**（7.5）【已定，作者 2026-12-06 09:25:10 提出「直接 "Bad number of arguments for the type "q"⌂: 1 given, 0 expected" 会更好吗？」，本会话赞同，他 09:29:13「10. 批准」】：

```
Bad number of arguments for the type "q"⌂: 1 given, 0 expected
```

**经表读的类型带了 mixfix**（5.5）【已定，作者 2026-12-06 09:29:13「8. 建议 "Please remove the mixfix annotation" 然后可以批准了」】：

```
It is not supported yet to bind a mixfix annotation to the type "r2"⌂, which depends on the type parameter "'a" of concept "monoid"
Please remove the mixfix annotation
```

- 几个类型参数时用复数：`the type parameters "'a" and "'b"`。

**实例上下文里声明一个依赖它固定的类型变量的类型**（5.3）【已定，作者 2026-12-06 09:29:13 建议「in the context of a concept instance 而不要特指 the instance，因为是普遍的不支持」，09:33:44「批准 9」】：

```
It is not supported yet to declare the type "t"⌂, which depends on the type variable "'a", in the context of a concept instance
```

- 几个变量时用复数：`…, which depends on the type variables "'a" and "'b", in the context of a concept instance`。

**与某个 concept 同名**（第 6 节第 7 条）【已定，作者 2026-12-06 09:14:11「7. 批准」】：

```
The type name "group"⌂ is already the name of a concept and of its type
Please use a different name
```

**没有标记提供短名时，接在原版报错后面的提示**（7.5）【已定，作者 2026-12-06 08:35:26 对"几个 concept 时要写省略号吗"问「请让我看」，09:14:11 对本会话的写法「2. 批准」】。第一行是 Isabelle 原版的：

```
Undefined type name: "q"⌂
It is a type name of concept "monoid", but no structure here provides it
Please write the intended type directly instead of the name
```

- 几个 concept 时，名字按字母排，前三个照列，多出来的写 `and N more`（照 `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 已批的 `and 1 more place` 一句）：
  `concepts "cm" and "r2"`、`concepts "cm", "r2" and "r3"`、`concepts "cm", "r2", "r3" and 1 more`、`concepts "cm", "r2", "r3" and 4 more`。

**不起作用的别名**（第 9 节）【已定，作者 2026-12-07 06:44:25「1. 批准」】：一条 warning，`type_alias` 照常执行。
它是项一侧已批文案（`CONCEPT_D_NOTATION_PLAN.md` 10.1"看不见的别名"，作者 2026-12-07 05:30:28「好」）只把 `terms` 换成 `types` 的变体：

```
The alias "gq"⌂ has no effect, because the concept mechanism takes over the parsing of the short name "gq", and the short name is overloaded with multiple types
Please write "My.gq" instead
```

- `⌂` 指向别名的名字；第二行印类型的全名。句子里没有数，没有单复数两版。
- 两条都成立时才给：写在有标记的 context 里，不是 concept 的块，也不是实例的块（第二段起；块里的这种别名报错，见下）；
  此处有一个结构有这个短名，别名指向的正是这个结构生效时这个名字被读成的类型，也就是说这条别名之后这个结构仍提供这个名字。
  - 第二条【自决，评审 3；作者 2026-12-07 07:28:26「交给你自决了」】取代 06:44:25 批时的两条"此处有结构提供这个短名""别名指向的正是 Isabelle 此处已经把这个名字读成的类型"：
    那两条漏掉先改指别的类型、再指回来的别名（第 9 节），它被盖住而没有警告。
  - 06:44:25 批时还在 concept 的块与实例的块里给；作者 09:43:28 的决定把那两处改成报错。
  - 项一侧（`CONCEPT_D_NOTATION_PLAN.md` 10.1）仍是原来那两条【concept D 定，2026-12-07】。

**块里的别名**（第 9 节）【已定，作者 2026-12-07 09:43:28「可以 批准」，在 concept D 的会话里批的项一侧三句；D 请批时写明类型一侧只换名词，第 3 句的 `constant` 换成 `type`】：
报错，`type_alias` 不执行。

1. concept 的块里，此处有结构提供这个短名：
```
The alias "gq"⌂ is not allowed in concept, because the concept mechanism takes over the parsing of this short name
Please write "My.gq" instead
```
2. 实例的块里，此处有结构提供这个短名：
```
The alias "gq"⌂ is not allowed in instance contexts, because the concept mechanism takes over the parsing of this short name
Please write "My.gq" instead
```
3. 没有结构提供，但别名将登记的全名已经是一个类型的名字（实例的块里同样把 `in concept` 换成 `in instance contexts`）：
```
The alias "gq"⌂ is not allowed in instance contexts, because "lm.gq" is already a type
Please use a different name
```

- `⌂` 指向别名的名字。第 1、2 句末行印别名的目标的全名，与警告的末行相同。第 3 句引号里是那个类型在 theory 里的写法。
- 第 1、2 句与项一侧逐字相同（句中没有名词要换）。

**结构的类型还不知道**（8.4，单独读的类型，第二段）【已定，作者 2026-12-08 14:31:54「这一稿可以了」；名词 type abbreviation 与 structure 是他改的】：

```
The type abbreviation "seq"⌂ depends on the type of the structure "word_monoid"⌂, which is not known yet
Please declare the type of "word_monoid" before this place, or write the unfolded type instead of the abbreviation
```

- 第一个 `⌂` 指向写短名的地方，第二个指向标记里的结构。句子里没有数，没有单复数两版。几个这样的结构都提供这个短名时只报第一个。
- 说 type abbreviation，是因为这个错只在意思用到 concept 类型参数的短名上报（8.4）；那样的短名今天都来自 `type_synonym`。
  local_datatype 做出来之后，块里构造子提到类型参数的 `datatype` 也会走到这里，那时另拟一个变体。

### 12.5 待拟的用户可见文案

待作者逐字批；拟之前读 `CONCEPT_AGENT_README.md` 第 1 节。现在没有待拟的。

## 13. 没有采用的做法

- **theory 里生成写明类型参数的全局缩写 `'a monoid.q`，块里另给短写法**：作者 2026-12-02 去掉了全局缩写（第 1 节第 1 条）。
- **打开块时把短写法登记进 context**：管不了不开块的语句；作者否定（第 1 节第 2 条）。
- **照 locale 上的旧设计，把缩写做成跟着 morphism 走的 declaration**：concept 的块不重新施行 declaration，缩写只活在声明它的块里。
- **块里走原版的路声明的类型不进表**：`tr` 在重开的块里、带标记的语句里是未定义的，或悄悄是另一个全局类型，而它的构造子在那里读得出。
- **条目与原版的别名并存**：见第 3 节。
- **实例上下文里的声明只报原版那句 `Extra variables on rhs`**：什么都不用加，但那句话在这里会误导。**现在就接受它**：实例上下文与它的表还没有做出来。
- **让认类型构造子名字的地方对"右边恰是一个类型构造子"的条目查表**：第一版写长名；这些地方直接读名字，不经 parser。
- **没有标记提供短名、也没有同名的全局类型时只报原版的 `Undefined type name`**：用户看不出这个名字是某个 concept 的短名、该写标记。
- **条目里两种类型变量都按名字存**：并表时会撞（第 3 节）。
- **单独读的类型放在一个 `typ_check` 里换**：会弄坏只调 `Syntax.parse_typ` 的工具（7.3）。在 `parse_typ` 的末尾、`report_result` 之后换：原版接受的输入会报歧义（7.3）。
- **项里的类型留给 stage 0 换**：见 7.4。
- **含占位的语句头类型只读一次（改 `expression.ML` 的 `prep_elem`）**：占位在 parse 时就换掉了，事后认不出哪个类型含过它；8.2 的先后规则已使两次读法相同。
- **先把各个 `structure` 子句扫一遍，让语句头上的类型看得见整条语句的标记**：引号里的标记不 parse 命题就扫不到，会把语句头的标记与引号里的标记拆成两层；带 `_` 的标记还要用到后面才声明的变量。
- **语句头的粒度按整个 element 算**：`fixes G … (structure) and x :: q` 读不出；切开之后机制相同而读得出（8.2）。
- **类型的短名经视图并进一个 concept 的表**：与对名字的规则不同，并使有两个同类视图的 concept 里每个短名都有两个读法（第 6 节第 2 条）。
- **最先那个提供短名的标记胜出**：作者改定为报错（第 6 节第 9 条）。
- **同一个 concept 再声明同一个短名一律拒绝**：与作者对项一侧定的规则不同；取代要的那份记录项一侧本来也要。作者 2026-12-06 14:14:12 确认保持现在的规则。
- **没有自己类型的 concept 重新声明继承来的短名时顶替**：同一个类型上这个名字会有两个意思；作者 2026-12-06 14:14:12 确认保持报错。
- **与 Isabelle 的普通类型同名的短名在声明处拒绝**：检查做不全，还会挡住与 import 进来的类型同名的局部 datatype。
- **与 Isabelle 的普通类型同名时，有结构提供短名处短名一律胜出，没有例外**：在标记管的 context 里声明的同名类型按名字读不到，datatype 右边的递归出现读成别的类型。
- **声明一个类型之后把名字读回来核对，读到的不是它就拒绝这条声明**：治的是上一条的一个后果，规则没动；作者否定（12.1，2026-12-06 09:33:44、10:23:17）。
- **Isabelle 的类型一律胜出**：库里早有同名类型时，concept 的块里刚声明的短名按名字读不到。
- **按声明的先后分**（类型声明在短名之后就读类型，否则读短名）：作者定的是按生效的先后（第 6 节第 7 条）。
  它要比 theory 之间的导入关系，要给互不导入的两个 theory 另立一条，concept 自己的块在后来的 theory 里会丢掉自己的短名；
  跨 theory 直接比序号更不行：互不导入的 theory 并行加载，序号的先后随调度变。
- **冲突时报歧义**：短名后声明、类型先有的情形，与在结构管的范围里声明类型的情形，报错会使刚声明的东西自己读不到；其余两种情形作者定为读短名、不报错。
- **concept 的块的结构只与 theory 的读法比**（不记块里声明短名那一刻的读法）：块里早先的同名别名会一直盖住后声明的短名，datatype 悄悄变成非递归的（评审 2）。
  同一个缺陷的别的治法也不用：
  - 给 datatype 补回原版的别名：管不了 `type_synonym`，而且是条目与别名并存。
  - 整个块只记一个时刻、每次声明都重置：会把别的名字上早先的别名也盖掉。
  - concept 的块里短名一律胜过别名：用户写的 `type_alias ov = nat` 会悄悄不起作用。
- **让判定看得见指向原类型的别名**（在 Pure 的 `name_space.ML` 导出对别名表的查询，比两个名字空间里的别名）：第四个被改的 Pure 文件，只为少见的写法（第 9 节）。
- **类型的 mixfix**（作表里的符号 key；相撞时顶替，或相撞时报错）：作者定了第一版不做，设计搁置（5.5）。
- **带下标的写法 `q⇘H⇙`**：要在类型里写项。

## 14. 依据与评审

读源码核过的（没有跑；行号是私有树 `contrib/concept/worktrees/Isabelle2026-concept` 45e26d2 与 `contrib/concept` 834a9db，2026-12-02）：
- 类型名在 parse 时解析、未定义当场报错：`src/Pure/Syntax/syntax_phases.ML:197-205`；每棵语法树各自一个结果：`:240-241`、`:371-378`。
- `report_result` 恰一棵成功就用它、几棵成功报歧义：`syntax_phases.ML:331-341`；`parse_typ` 是"各树的结果、`report_result`、`decode_typ`"：`:396-402`。
- `parse_asts` 由类型、项与翻译规则共用，带 `raw` 标志：`syntax_phases.ML:346、376、494`。
- 缩写的展开与参数个数的检查在类型检查的 stage 0：`src/Pure/Isar/proof_context.ML:1003-1004`，登记在 `syntax_phases.ML:1041`。
- 项里的类型经 `Syntax.check_typs`：`src/Pure/type_infer_context.ML:297`。
- 语句头上 `fixes` 的类型读两次：`src/Pure/Isar/expression.ML:305-307`、`:415-422`、`:247`；`declare_elem` 串出来的 context 被丢掉。
- 短格式的 `for` 是一个 `fixes` 的 element：`src/Pure/Pure.thy:563-567`；各 element 走同一条路：`expression.ML:439-442`。
- 原版的 `type_synonym`：`src/Pure/Isar/typedecl.ML:98-108`、`:32-39`；`Extra variables on rhs` 在 `src/Pure/type.ML:690-703`。
- datatype 包的假类型由 `Typedecl.basic_typedecl` 声明，构造子的参数类型在它之后读，递归按假类型的名字认：`src/HOL/Tools/BNF/bnf_fp_def_sugar.ML:2293-2297、:2328-2332、:2349-2361`。
- 块的 declaration 抄进 theory 与块的各层、不重新施行：`contrib/concept/concept_package.ML:748-756`；块里定义的常量不给短名的缩写：`:783-785` 的注释与它下面的 `foundation`；块建 context：`:810-831`。
- concept 的类型参数与 major parent 的类型：`contrib/concept/concept_type.ML:26-31`。这份代码还带着 record extension 的字段，本文件照不带 record extension 的设计写。
- `Concept_Package.place_of` 与 `block_of` 在 concept A1 的开发版本里：`ai-artifacts/concept_A_prototype/noext_work/concept_package.ML`（2026-12-03 的版本，签名里 `place` 一段）。
- AFP 只调 `Syntax.parse_typ` 认类型名：`contrib/afp-2026-10-26/thys/Generic_Deriving/derive.ML:906`、`Deriving/derive_manager.ML:49`。
- 插入视图的那一步 A0、A1 在 A2 之前：`ai-artifacts/concept_D_step_design_team_2026-11-30/round4/SPEC_v3.md:176-192`（核的是这一版；现行的是 `round6/SPEC_v4.md`，7.4）。
- 实例上下文的命名 target 带着"它写哪个 concept 的登记表"一项：`CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 1 节。
- 项一侧视图只并符号：`CONCEPT_D_NOTATION_PLAN.md` 6.3.2 的第 3 类与节末"名字只经第 1、2、6 类进来"一句，`CONCEPT_NO_EXTENSION_PLAN.md` 里"别的视图只带符号"一句；
  再绑一次取代旧的：D 区计划 6.1"谁可以取代一个条目"一句。这几份文件别的会话还在改，按引文搜，不按行号。
- `hooks.ML` 的加载位置：`src/Pure/ROOT.ML:117`。

实测（原版 Isabelle2026，isabelle-mcp 的 session HOL，2026-12-06；探针在 `ai-artifacts/concept_type_notation_dev/clash_team_2026-12-06/Clash_*.thy`）：
- locale 里声明的类型名，在重新进入它的 context 与 `lemma (in L)` 里，胜过之后 theory 层声明的同名类型。
- 两个互不导入的 theory 各有同名类型，第三个 theory 都导入时，后写在 imports 里的胜出，不出声。

实测（带本功能的构建：cslh19 上开发目录的 session `Concept_TN`，2026-12-06、12-07；搬进之后在本机私有树 `08cd16b` 上的 `Concept_Type_Notation_Test`，2026-12-07）。
下面各条都是测试，在 `contrib/concept/tests/Type_Notation/`，没有另注明的在 `Type_Notation_Instance_Test.thy`：
- 实例的块读实例的 concept 的短名（`lm :: 'a list monoid` 的块里 `q` 读成 `'a list list`），`lemma (in lm)` 里同样。
- 实例的块里声明的类型（`context lm begin datatype sq = S1 | S2 sq`）：块里按短名读得到，递归出现是它自己；
  块结束后在 theory 层按短名读不到（报错带 7.5 的两行），写长名 `lm.sq` 读得到；重新进入这个块时短名读回实例的 concept 的。
  声明在块里嵌套的 `context begin … end` 中时同样，嵌套的 context 结束后、块结束前仍读它。
  concept 的块里在嵌套的 context 中声明短名、外层早先有同名别名时，嵌套的 context 结束后外层读短名（每一层各记各的）。
  这里 theory 的名字空间始终没有那个裸名，所以块的 context 与 theory 对一个裸名读法不同，恰是"在这个块里才声明的"。
- concept 的块里先别名后声明同名短名（`type_alias tz = nat` 再 `datatype tz = Lz | Nz tz tz`）：读短名，datatype 是递归的。
  `type_synonym` 同样；别名写在块里嵌套的 context 中同样。
- 块已经提供的名字在后来的 theory 里被再声明取代（第 6 节第 5 条）：读新的短名（`Type_Notation_Join_Test.thy`）。
- theory 里早有的同名类型（`datatype pd = PD`，再在 monoid 的块里 `datatype pd = E1 | E2 pd`）：块里读短名、是递归的，theory 层读原来的。
- 块里的别名（第 9 节、12.4）：三句报错的文案逐字核过（从真实位置读，`⌂` 处印 `(line …)`）。
  第 1 句：concept 的块里给块提供的名字起别名，指向别的类型（`ov = nat`）与指向 theory 的同名类型（`gq`）都报；先 `datatype tw` 再起别名；
  "别名、声明同名短名、再写同一条别名"（`hz`）报在第三条；名字单独写在第 3 行时印 `(line 3)`。
  第 2 句：实例的块里同样（`lm` 里的 `gq`）；有宿主的实例的块里两个结构都提供的名字（`group.gm` 里的 `q`）。
  第 3 句：实例的块里先 `datatype gq` 再起别名，印 `"lm.gq" is already a type`；datatype 自己的别名不报（这一条与 `lm` 里的 `datatype sq` 都经过它）。
  不报：块里给不是短名的名字起别名（`bool`）；给别的 concept 的、此处没有结构提供、全名又空着的短名起别名（monoid 的块里的 `cq`）；
  常量的别名（monoid 的块里 `alias q = True`）；theory 层与不带名字的 context 里，名字已经是一个类型时也不报（`type_alias gq = nat`）。
  块里的 typedef：类型经短名读得到，块里没有它的别名（`Type_Notation_Datatype_Test.thy`）。
- 短名与同名类型在互不导入的两个 theory 里：`Type_Notation_Later_Test.thy` 有 `typedecl oq`，`Type_Notation_Other_Test.thy` 里 monoid 有短名 `oq`；
  在导入两者的 `Type_Notation_Join_Test.thy` 里，块中读短名，theory 层读类型。
- 实例项与宿主读法不同时的报错（`group.gm`）；宿主没有自己的类型时括号里写宿主的 concept（`comm_group.cgm`）；
  在 `group.gm` 的块里声明同名的 `datatype tr` 之后两个结构都不提供这个名字，datatype 是递归的。

第 6 节第 7 条的小组（三个提示词相同的 Opus agent，2026-12-06）：报告在同目录 `REPORT_1.md` 至 `REPORT_3.md`，各带源码行号
（名字空间里新声明排在前、合并时后一个 parent 的名字在前、别名与 `hide` 不带序号、locale 的别名在进入时重放）。
两个建议按声明的先后，一个建议按生效的先后；作者定的是后者。

其余读源码的依据在各份报告里（每条带文件与行号）。材料都在 `contrib/local_type_abbrev/ai-artifacts/`，不提交：
- 第一轮小组（五项各两个提示词相同的 Opus agent，`wf_1c1fa6ef-33d`）：`discussion_2026-12-02/`。
- 第二轮辩论（三个质疑、合并、十条逐条辩护、裁判，`wf_249a26cf-3c5`）：`debate_2026-12-02/`，裁定 `JUDGE.md`，十条 K1 至 K10 都至少部分成立，已全部改进。
- 小范围复审（`wf_dbae9877-c9b`）：`recheck_2026-12-02/`，十二条作者层面的更正已全部改进，判为不用再审。
- 搁置的 mixfix 一节的评审（`wf_4402e62d-c96`）：`mixfix_review_2026-12-03/`。
- 第一段代码的评审，材料在开发目录 `ai-artifacts/concept_type_notation_dev/`：`review1/`（2026-12-05）；
  `review2/`（2026-12-07，`wf_6a6e69f6-47d`，审 12-06、12-07 新写的部分）：一条缺陷（第 6 节第 7 条"concept 的块声明一个短名时"那一句治的），
  一处计划说得比代码多（第 9 节别名的限制），几处缺的测试与小事，都已改进；
  只有"实例的 concept 从已存的记录里取"没有做，C 区的入口里取不到，记作 12.3 第 9 条。修之前的探针与读数在 `review2/probes/`、`review2/MEASURED.txt`。
  复审（同日，`wf_a687a5b3-082`，`review2/RECHECK_*.md`）：改法没有错读；第 9 节一句说过头、两条测试断言太弱与几处小事，已改进，裁判判为不必再审。
  `review3/`（同日，`wf_c311e603-458`，审别名的警告与 `syntax_phases.ML` 和 concept D 那批的合并）：合并两边都完整；
  警告的条件漏掉"改指别的类型再指回来"（改法见 12.4），两个检查的先后靠 ML 文件的加载顺序（改到 −201，第 4 节），几条测试太弱，都已改进；
  裁判判为照这两个做法改、新测试通过就不必再审（构建 `build_tn_29`，带 concept D 的提交 9d7ef58，通过）。
  之后作者 09:43:28 的决定把块里的警告换成报错（第 9 节），警告的测试随之换成报错的测试（构建 `build_tn_30` 通过）。
  `review4/`（同日，`wf_e0dc19e9-cda`，审提交了的报错、指向自己全名的放过、钩子优先级 20、搬进 `contrib/concept/tests` 的测试）：代码没有问题；
  一条测试没走到"块外不查"那一步、一条 typedef 的检查单看分不出表与别名，连同裁判建议的三条测试都已补上；没有要作者定的，裁判判为补上并通过就不必再审。
  与 concept D 的报错骨架合成一个函数，等 D 提交 `concept_notation.ML` 时商定（评审 3、4 的小注）。
  `review5/`（2026-12-08，`wf_353c4c6c-886`，审第二段本会话的部分）：五个辩护的 agent 都被 Anthropic 的安全机制拦下（`reasoning_extraction`），裁判无辩护逐条自裁，
  五条都判成立、都由本会话改，作者 2026-12-09「可以」：块外的警告不受"指向自己全名"的豁免；歧义报错里没推断出的部分印 `_`；
  −201 的类型检查不去掉、改经听者读（7.3，乙；裁判倾向挪进 D 区的文件，本会话照作者的授权选了乙）；补了打印的例外、改指再指回的警告、位置等测试；
  "意思依赖结构"先展开缩写再判断；别名检查改吃求结构的函数。改完构建通过（2026-12-09）。是否补跑辩护作者交本会话定：不补跑，只复核最终的改动。
  复核（一个 Opus agent，同日）：各条改法都对、新测试各能抓住改回去的代码；查出一处新毛病（类型未知的结构把展开后的条目交出去，悬停跳到展开式而不是条目，违 7.5）
  与 12.2 第 20 条、7.7 两处过时的话，都已改进，构建通过。
- 设计的底稿 `TYPE_WORLD_NOTATION_TABLE_SKETCH.md`（评审报告里的节号指它）；决定的流水记录 `HANDOFF_2026-10-17.md` 末节。
concept D、concept A1、concept C 的回复是会话间的消息，要点已写进上面各节。
