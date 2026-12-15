# `print_concept`：方案

状态：第 3 稿。方案评审（`concept_A_print_concept_plan_review_2026-12-14/ruling.md`）与复审（同目录 `rereview_ruling.md`）的修正都已写入；作者的决定在第 1、9 节。
第 1、2、4、5 步已实现并推送（contrib/concept 4e212e1，代码评审在 `concept_A_print_concept_code_review_2026-12-14/`）；实现时的调整在第 12 节。
实例的 `if`、`for` 与带名字的子句：C 区的 `declared_instances`（contrib/concept 343dd48）到了之后补上（代码评审在 `concept_A_print_concept_if_code_review_2026-12-15/`）。
打印格式由作者批准（2026-12-14），写在 `CONCEPT_DESIGN_A_DECLARATION.md` 7.12；本方案只写怎样做。
维护：concept A1。

## 0. 摘要

- `print_concept C` 按名字印 concept `C` 由什么构成：头一行、component 的平坦列表（每个带代表它的符号）、`assumes`、`instances`、`other symbols`。
- 印的是由存下的数据重新合成的，与在哪里问无关。
- 分两层：
  - 类型层（`concept_type.ML`，A 区）算数据：`C` 的全部 component（从 `C` 这一层沿 major chain 走，项与类型都在 `C` 的类型参数上），实例的 `where` 各条。
  - 新文件 `concept_print.ML`（排在 D 区的 `concept_notation.ML` 之后加载）选上下文、排版；每块文字一个 `Pretty.T`。
- 要别的区做的：D 区一个 `key_annotation` 与两个导出（都与语义检索方案要的合并）；C 区 `declared_instances` 里加上 `if` 照写的命题。
- TAT 用其中的部分（声明之后的通知；以后给 agent 看库里的 concept）；语义检索可以共用类型层的那个导出。

## 1. 作者的决定（2026-12-14，UTC）

- 10:00:38 「是要出设计的话，请先让我批准了打印格式，然后你或者你的 fork 去书写方案，走方案评审」。
- 10:34:50 「print_concept 必须也打印 syntax notations」。
- 10:36:44 「我建议 print_concept_notations 不动。稍微有一点重叠交集问题不大？」
- 10:37:25 「我希望还是一个平坦列表列出所有的字段」。
- 11:08:39 每个 view、instance 写出带下标的写法；`carrier`、`mult` 这些字段也标语法，如 `mult :: "'a ⇒ 'a ⇒ 'a" (infix "*⇘𝒮⇙")`；「the structure 始终用 𝒮」。
- 11:37:19 「赞同末尾加一节列"不代表任何一行的符号"」；确认存下的数据里没有类型是 concept 的字段。
- 11:38:12 统一印短名；11:38:47 「视图与字段我觉得甚至都可以合并了？视图/instance 的话要打印 where 约束」。
- 11:49:00 `where` 的右边一律写出结构（`carrier = carrier⇘𝒮⇙`）；实例以 `- ` 开头；只有一项的子句挤成一行。
- 11:50:49 「好的，批准」（7.12 的格式，连同节标题 `instances`、`other symbols`）。
- 方案评审之后（约 15:29 至 15:40）：
  - 两个新文件 `concept_print.ML`、`tests/Declaration/Print_Concept_Test.thy`：「批准」。
  - 名字不是 concept 时报 stock 的 `Undefined concept: "foo"`：「按你建议来」。
  - 整个结构由一个项给出的实例照命令自己的写法印（带名字的子句；在实例自己的 node 上认出的 `= t`），看过完整的例子后：「可以，按你建议来」。

## 2. 各部分怎样算

记号：`C` 是全名；`p_C = (map TFree args_C, C)`；`𝒮` 是 `C` 的块里的结构；
"块的上下文"是第 3 节打开的块；"没有 implicit structure 的上下文"是 `Proof_Context.init_global thy` 再固定 `𝒮`（D 区的打印在那里写出下标、照常省 view，`Explicit_Test.thy:132-137`）。

### 2.1 头一行

- `Concept_Type.the_info thy C`：`args`（带 sort）、`parent`（`(Ts, D)`，`D` 是用户写的 concept）。
- parent 印成 `Type (D, Ts)` 加引号：导出类型层里已有的 `pretty_parent`（`concept_type.ML:733`）。
- `(no_type_reuse)` 只在它起了作用时印（有 major parent、没有新 leaf、却拥有自己的类型）：类型层在声明时已经知道这三件事，导出一个谓词。

### 2.2 component：类型层的一个导出

- 新导出 `Concept_Type.components: theory -> string -> component list`，放在 `where_clauses` 旁边。每个 component：
  - 短名，常量全名（`D.f` 或 `D.q`），声明它的 concept `D`；
  - 它在 `𝒮` 上代表的项：从 `p_C` 出发用已有的 `children`、`read_leaf`、`view_at` 得到，所以祖先的 field 与 view 已经在 `C` 的类型参数上；
  - 普通的 field：项的类型；
  - 类型是 concept 的 field：用户写的 concept 与类型参数（view 记录的 `parent`），代入到 `C` 这一层，所以印 `'a comm_group` 而不是 `'a group`；
    连同它的 `where` 各条：`where_clauses thy D` 给的值在 `D` 的类型变量上、写在 `D` 的结构上，用已有的 `Concept_Type.app thy (Term.lambda S_D v) t` 搬到 `C` 这一层，`t` 是从 `𝒮` 到 `D` 的那一项。
- 理由：`C` 可以以别的类型参数继承 `D`（仓库里已有 `concept 'b dng = "'b group"`、`concept natm = "nat om"`），只换结构会得到类型不对的项。
- 次序：major chain 从最上面的祖先往下，各 concept 之内照 header 的先后；major parent 的 view 与 composite name 不在其中。
  header 的先后：实现时先查类型层的记录能不能还原（带名字的 leaf 与带 qualifier 的 view 交错）；不能就在声明时把各项的名字照先后存下。
- `where_clauses` 本身不变，现有的调用者照旧。
- 语义检索的 4.4 可以共用这个导出；它的 `header_context` 里没有继承来的 field（`concept_type.ML:3846-3849`），这一点告诉那边。

### 2.3 `assumes`

- `Concept_Package.the_concept thy C` 的 `components` 中种类为 `Edge` 或 `Plain` 的，照定义的先后；一条命题一个，名字是 `Thm_Name.T`。
- 印法：`rule` 是 `C ?𝒮 ⟹ P`；把 `?𝒮` 换成 `𝒮`、去掉第一个前提，用 `Variable.import_vars`（attribute `no_vars` 用的函数）把其余的 schematic 变量变成自由变量，在块的上下文里印。
- 名字印 `Thm_Name` 的基名，不带序号；一个名字下几个命题时每行都写这个名字。不印 attribute。

### 2.4 `instances`

- 哪些：`Concept_Type.instances thy` 中 `Concept_Instance.host_concept thy name = SOME C` 的那些；按短名的字母序。nested instance 不在 family 里（`concept_instance.ML:549-551`）。
- 每个实例的值写在它的 `params` 上（宿主的结构在最前）；宿主的结构就是块里固定的 `𝒮`（同名同类型），照原样印。
- 头 `短名: "concept 的类型"`：`instance` 记录的 `concept`。
- `where`：
  - 存下的 `sources` 里既有写出的 source，也有由 node 等式推出的，没有标记分开（`concept_type.ML:4582-4596`）；而且写出的 source 可以互相共用 leaf，不能用 `where_clauses` 的 `take_given` 去重。
  - 所以在定义实例时记下每个 source 的来历：以一个来历的值（写出的、推出的、经 major parent 的）取代现在的 `by_major: bool`，"推出的又经 major parent"写不出来。
    它的读者在 `concept_type.ML:2332` 与 E 区的 `concept_import.ML:1516`，一起改，告诉 E 区。
  - 把 `where_clauses` 里"给 node 起名（`node_path`）、算覆盖（`node_leaves`）、给没被覆盖的 leaf 起名（`leaf_path`）"那一段拆成一个内部函数，`where_clauses` 用它（用 `take_given` 选 node），本身不变。
  - 新导出 `instance_where_clauses: theory -> string -> instance_where`，
    `datatype instance_where = Whole of term | Clauses of (string list * term) list`：
    - `Whole`：路径为空的写出的 source（整个结构由一个项给出），在起名之前就分出来；`node_path` 与 `where_clauses` 不碰路径为空的情形，不变。
      在实例自己的 node 上认出的 `others = t`、`= t` 只在 D 的每个 leaf 都与 `t` 一致时才认（`concept_type.ML:4497-4504`），所以 `= t` 一项就说出全部的值，
      连同同时写出的 `q = s`：有 `Whole` 时不再列别的各条（不然会印出用户没写的 `q = q⇘t⇙`）。
    - `Clauses`：其余情形，用上面那个内部函数，选存下的来历为"写出的"source，值取实例记录的 `values`。
  - 带名字的子句不用类型层的数据：类型层只把第一条存成 source，而且套上了到 D 的 view（`concept_type.ML:4293-4296`、`:4516`），印回去条件会变。
    改用 C 区记录的 `named`：每条子句的名字与它照读的项（`concept_instance.ML:736`，写在 `params` 上）。
    有带名字的子句时，`where_` 就是这些子句，各印 `名字: t`；一条时挤成一行（`where subgroup: sub⇘𝒮⇙ H`），几条时分行；它们的条件不在 `if` 下重复。
    这种实例的 `Whole`（第一条子句套上 view）不印。
  - 头里只有 `= t` 一种整体写法：`- full: "'a group" = sub⇘𝒮⇙ carrier`。
  - 右边在没有 implicit structure 的上下文里印。
- `if`：C 区的 `declared_instances` 给每条 `if` 子句一个条件的值：
  - 结构子句：参数的名字与照写的 concept（`Concept_Type.parent`，C 区读声明时就有，`concept_instance.ML:473-478`），印法同实例的头（`pretty_parent`）；
    不从 `params` 取类型：`cert_typ` 会把 refinement 展开（`'a comm_monoid` 成 `'a monoid`），印回去是另一个条件。印成什么样，作者定（第 9 节）。
  - 命题子句：照写的命题（写在 `params` 上），在块的上下文里直接印，不经 `import_vars`、不去前提。
    存下的 destruction 定理已把 `⋀` 打开（`concept_instance.ML:1285`），类型层的 `premises` 已化成 HOL 公式，都印不出 7.12 的 `⋀x y. …`。
- `for`：`declared_instances` 的 `for_`。

### 2.5 符号与 `other symbols`

- 在块的上下文里，用 D 区的 `notations ctxt {names = false}` 取每个符号 key 与它的候选（D 区的次序）。
- 一个候选的项与某个 component 的项相同（`aconv`），这个 key 标在那一行上；同一行几个 key 照 D 区的次序并排。
  只与 component 比：代表实例的符号（块里对一个不带参数的实例写的 `notation`）留在 `other symbols`。
- 类型自带的那一条（候选的 `concept = NONE`）不用。剩下的按 key 分组，用 D 区"一个 key 与一组候选印成几行"的函数印成 `other symbols`；一个 key 没有剩下的就不列。
- 标在行上的写法：D 区的 `key_annotation`（第 5 节），下标是 `𝒮`、引号用 `quote`；括号由这边用 `Pretty.enclose "(" ")"` 加，照 `Mixfix.pretty_mixfix`。
  得到 `(infixl "*⇘𝒮⇙" 70)`、`("_⁻¹⇘𝒮⇙" [1000] 999)`、`("𝟭⇘𝒮⇙")`。

## 3. 块的上下文

- `Named_Target.init_other [] (Concept_Package.target (Concept_Package.concept_block thy C)) thy`：与 `concept` 命令结束时打开块的做法相同（`concept_package.ML:2058`）。
  导出 `concept_block`（A 区自己的）。名字已经解析过，不再经钩子。
- D 区的 `print_concept_notations C` 经钩子（`Named_Target.init_cmd`）到同一个 target，两边执行同一个 setup，所以 implicit structure 与符号相同。
- 为什么打开块，而不另造一个上下文：D 区的块的结构来自 `place_of`（`concept_type_notation.ML:129-132`），由块的 setup 设上；块里类型的短名也只在块里；7.12 规定在块里印。
- 打开块的 setup 写的 theory 数据（`record_prefix`）只在这次丢掉的 theory 值上。
- 所以印出的与 `print_concept` 写在哪里无关。

## 4. 接口

`concept_print.ML`，structure `Concept_Print`：

```sml
type component =
 {name: string, const: string, concept: string,
  line: Pretty.T, symbols: Pretty.T list, where_: Pretty.T list}
type instance =
 {name: string, head: Pretty.T, where_: Pretty.T list, if_: Pretty.T list, for_: Pretty.T list}
type print =
 {head: Pretty.T, components: component list, assumes: Pretty.T list,
  instances: instance list, other_symbols: Pretty.T list}
val print_of: theory -> string -> print            (*a concept's full name*)
val pretty: print -> Pretty.T                       (*the layout of 7.12*)
```

- 每个 `Pretty.T` 是一行里的一块，不含断行。实例的 `head` 只在 `= t` 时带整体写法，那时 `where_` 为空；带名字的子句是 `where_` 的各项。
- `pretty` 照 7.12 拼：缩进两格；一项的子句与关键字同一行，几项时关键字独占一行、各项缩进两格；实例以 `- ` 开头；没有内容的节不印。
- 命令 `print_concept`（`Concept.thy` 里登记为 `diag`）：`Concept_Package.check_concept` 解析名字，再 `Pretty.writeln (pretty (print_of thy C))`。
- TAT：声明之后的通知取 `components` 里 `C` 自己的那些的 `const` 与 `symbols`；给 agent 看一个库里的 concept 时取全部；每个 `Pretty.T` 写成不断行、不带 markup 的文字。
- 语义检索：共用的是类型层的 `Concept_Type.components` 与 `instance_where_clauses`，不是 `print_of`（它给的是在固定上下文里印好的文字）。

## 5. 要别的区与 A 区自己做的

- D 区（与语义检索方案第 10 节第 1 项第 6 小项合并，签名为两份方案约定一次）：
  1. `key_annotation`：收一个 key 名、可选的下标的结构（经 D 区的 `index_text (Explicit_Form …)` 写出）、引号的函数（`cartouche` 或 `quote`）；
     把下标插进登记的 template 的文字，用 `insert_argument`（`:315`）的扫描推广成"插一段给定的文字"，`insert_argument` 成为它插 `"_"` 的情形；
     `annotation_with` 加一个引号的参数取代写死的 `cartouche`，一般分支与它的约定不变，所以 `indexed_annotation` 与 D16 已批的文字不变。
  2. 导出 `notations`（`:4297`），以及把 `notation_lines` 里"一个 key 与一组候选印成几行"拆出的函数；与语义检索要的"8.7 的列表成行"合并。`candidate` 的类型已经导出。
- C 区：`declared_instances`（语义检索方案第 10 节第 2 项），与语义检索那边约定一次签名，加两样：
  - `named`：每条带名字的子句的名字与它照读的项（`concept_instance.ML:736`，写在 `params` 上），不只是名字；
  - `if_`：每条一个条件的值，结构子句是参数的名字与照写的 concept，命题子句是照写的命题（写在 `params` 上）；取代"是不是结构子句"的标记加命题。
  语义检索的 4.5 印 `if` 与带名字的子句时同样需要它们。
- E 区：`by_major` 换成来历的值，`concept_import.ML:1516` 的读者随之改（由 A 区改，告诉 E 区，或请 E 区改）。
- A 区自己：`concept_block`、`check_concept`（钩子 `concept_package.ML:2010-2013` 改调它）、`pretty_parent` 与 `no_type_reuse` 的谓词、`Concept_Type.components`、来历的值、`instance_where_clauses` 与共用的内部函数。

## 6. 文件与加载

- `concept_print.ML` 在 `Concept.thy` 里排在 `concept_notation.ML` 之后（它用 D 区第 91 行、C 区第 28 行加载的函数）。
- `Concept.thy` 的关键字加 `print_concept`，种类 `diag`，与 `print_concept_notations` 同一行。

## 7. 报错

- 名字不是 concept：`check_concept` 里的 `Name_Space.check` 报 stock 的 `Undefined concept: "foo"`，带位置。规则与 `print_instances_of_concept` 相同：不认识的名字报它所读的名字空间的 stock 文字。
- 没有别的报错。

## 8. 测试

`tests/Declaration/Print_Concept_Test.thy`，放进 `Concept_Declaration_Test`；文字逐字比较（`Print_Mode.setmp []` 与 `Protocol_Message.clean_output`，照 D 区 `Print_Test.thy:183-186`）：

1. 有 major parent、继承来的 field 带符号（`(infixl "*⇘𝒮⇙" 70)`、`("_⁻¹⇘𝒮⇙" [1000] 999)`、`("𝟭⇘𝒮⇙")`）、没有符号的 field；类型是 concept 的 field 带一条 `where`（一行）与几条（分行）；`assumes` 一条与几条。
2. 没有 major parent；refinement；只因 `(no_type_reuse)` 才拥有类型；非默认 sort 的类型参数。
3. 换了类型变量名的继承（`'b`）与代入了类型的 parent（`nat`）：类型、`where` 的值、符号的匹配都对。
4. 一个名字下两个命题。
5. 类型是 concept 的 field 写成 refinement 的 concept：印 `'a comm_group`。
6. nested instance：逐个字段给的，带量词的 `if` 逐字（`⋀x y. …`）；结构子句 `if K: "'a comm_monoid"`（不展开）；
   带名字的子句一条（挤成一行）、两条（分行）、项的类型是 D 的后代的（不套 view，条件不变）；
   在自己的 node 上认出的 `= t`：拥有类型、有 major parent 的 concept 上，与有带 qualifier 的 view 的 concept 上（只印 `= t`）；
   整个给出一个 view、而那个 view 的 concept 有 node 等式（不印推出的行）；两个实例的字母序。
7. `other symbols`：ring 式的 `+`；块里 definition 的符号；代表实例的符号留在这一节；只剩类型自带的那一条的 key 不列。
8. 与在哪里问无关：theory 层、别的 concept 的块里、带 mark 的语句的证明里，文字相同。
9. `Undefined concept: "foo"`；实例名、locale 名同样被拒。
10. `print_of` 的数据：`components` 的 `const`、`concept`、`symbols` 各自分开。
11. D 区的测试照旧通过，D16 的 warning 文字不变。

## 9. 作者批的与待定的

- 见第 1 节最后几条：两个新文件；stock 的报错；整个结构由一个项给出的实例的印法。
- 实例的 `if` 里的结构子句照命令自己的写法印 `K: "'a comm_monoid"`（写的 concept，不展开）：「按你建议来」（约 16:18 UTC）。
- 本方案文件可以提交进 MLML（同时）。

## 10. 次序

1. A 区：`concept_block`、`check_concept`、`pretty_parent`、`no_type_reuse` 的谓词、`Concept_Type.components`，连同测试。
2. A 区：来历的值（与 E 区说好 `concept_import.ML` 的那一处）、`instance_where_clauses`，连同测试。
3. 请 D 区做第 5 节的两件、C 区做 `declared_instances` 连同 `if` 的命题（都与语义检索方案共用；那个方案还没下令实现时，先问能否为 `print_concept` 先做）。
4. `concept_print.ML`、命令与测试；C 区的记录到之前，`instances` 一节的 `if`、`for` 与带名字的子句先不印，测试标明。
5. 代码评审；告诉 TAT concept 与语义检索接口已经在。告诉语义检索：`sources` 里也有推出的 source；`Concept_Type.components` 可共用；
   `instance_where_clauses` 的三种值（带名字的子句的实例是 `Where_Named`，子句从 C 区的记录取）；C 区记录里 `named` 与 `if_` 的新形状。

## 11. 未决

- 打开块的代价没有量过；`print_concept` 是按需的命令。TAT 若在每次声明之后都调 `print_of`，由 TAT 那边量了再说。

## 12. 实现时的调整（第 1、2、4 步，2026-12-14）

- header 的先后不能由类型层的记录还原（一个 view 的 leaf 全由 `where` 给出时，它在 field 之间的位置没有记下），所以类型层的记录加一项 `items`：
  各 field 与带 qualifier 的 view 的名字，照 header 的先后，在声明时存下。
- 不导出 `pretty_parent`：它在 theory 层印成字符串；头一行与实例的类型改在块里用 `Syntax.pretty_typ` 印。
- 来历的值有四种：`From_Clause`（一条子句给出整个 node）、`From_Major_Clause`（定义所取的那条只沿 major chain 走的子句）、
  `From_Member`（family 里被延续的成员）、`Made`（由 node 等式推出）。第三种方案里没有列；不分开的话，family 成员给的 node 会被当作写出的子句印出。
  `instance_where_clauses` 取前两种。
  类型层原有的内部类型 `origin = Clause | Member` 并入它：closure 里给出的 source 直接带这个值，定义时选中 major 子句处就标上，不再事后比较路径。
- 构造子改名，免与类型层已有的 `Clauses`（`wheres`）重名：
  `datatype instance_where = Where_Named | Where_Whole of term | Where_Clauses of (string list * term) list`。
  - `Where_Named`：带名字的子句声明的实例（类型层的记录里有 `whole`）；C 区的记录到之前 `print_concept` 只印它的头一行。
  - 共用的内部函数叫 `value_clauses`（"named clause"在类型层已指带名字的子句）：它把给它的 node 都印出，覆盖的 leaf 是它们的并。
    `take_given`（遇到与前面共用 leaf 的 node 就停）留在 `where_clauses` 里，照第 2.4 节；实例写出的 source 照写的先后全部印出，共用 leaf 的也印。
- 实例 `where` 的右边在只固定 `𝒮` 与实例的其余参数的上下文里印：结构参数 `K` 的下标照常写 `K`，不写出它的 concept。
- 块里与 view 的 concept 的符号相同的 key（如 `add: "'a pm"` 的 `*`），D 区的列表不列 view 的那一条，`other symbols` 也就没有它；
  类型是 concept 的 field 的 concept 的符号（`cm: "'a pcm"` 的 `*`）列在 `other symbols` 下。
- `Print_Concept_Test.thy` 只比较行：用 margin 1000 印，不受折行影响；各项比较的失败收集起来，最后一条命令一起报。
  命令写出的文字用共用的 `tests/thread_messages.ML` 截取（加了 `writelns`），不换全局的 writeln。
  第 8 节第 7 项 ring 式的 `+` 没有单写：同一条路径已由 `cm: "'a pcm"` 的符号、块里的 definition 与实例的 `notation` 测到。
- 代码评审：`concept_A_print_concept_code_review_2026-12-14/ruling.md`（修正后可提交，不必复审，没有要作者决定的）。
- 第 5 步告诉语义检索时：`Where_Named` 的实例从 C 区的记录取子句。
- 评审建议把每个实例排成一个 `Pretty.block [str "- ", chunks …]`；构建实测其下各行只缩进两格，不是四格，所以仍逐行排版，`with_clause` 改为给出（第一行，其下各行），去掉走不到的分支。
- 实例给出 major parent 的 node 的子句，右边在没有 implicit structure 的上下文里印成 view 的长名（`pg = pog.pg 𝒮`），即用户写的写法；major parent 的 view 没有短名。
- 第 3 步：D 区的导出在 f4ad6e5；C 区的 `declared_instances` 在 343dd48（作者 2026-12-15 约 02:34 UTC 下令）。
- 实例取自 C 区的记录（宿主是 `C` 的那些），参数从类型层的实例记录取；每个嵌套实例都有这份记录，没有"无记录时"的分支。
  带名字的子句的实例（类型层给 `Where_Named`）的子句取自记录的 `named`。
- `if` 的命题在块里印，与 `where` 一样固定实例的其余参数：结构参数 `K` 的下标照写成 `K`（`k_sub: carrier⇘K⇙ ⊆ carrier`），不带它的 concept。
- 不再把宿主换成 `𝒮`，也不改实例的类型变量：原先的换法会把宿主没有的类型变量印成 `?'b`。
- 记录里照读的项（如 `pg.pm (pog.pg G)`）照 D 区打印项的规矩印，里层 major parent 的 view 省去（`b: pg.pm G`），读回是同一个项。
