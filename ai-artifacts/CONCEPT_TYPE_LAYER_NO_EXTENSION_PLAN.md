# concept 的类型层：不带 record extension 的设计下的计划【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_T_TYPE_LAYER.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

维护：concept A1（A 区）。作者 2026-12-02：「类型层由谁你来写」。
依据：`CONCEPT_NO_EXTENSION_PLAN.md`（下面叫"设计"，引它时写节号）。
代码的行号：`concept_type.ML` 的（`T:n`）在 `contrib/concept` 的 `05cb50c` 与 `96e1a22` 两个提交上相同；`concept_reasoner.ML` 的指 `96e1a22`。
本文件接替 `CONCEPT_OWN_TYPE_PLAN.md`（下面叫"旧计划"）。旧计划冻结，不再改；它的哪一节还有效、哪一节由本文件接替、哪一节作废，见第 12 节。
状态：方案评审 `wf_5f4d839d-62a`（2026-12-02）的裁定是"照所列各处改完即通过"，裁定里没有要作者定的；所列各处已改，改过的各节复看过一遍，复看查出的也已改。
代码：第 15 节的第 1、2 步写出来并构建通过（工作副本 `ai-artifacts/concept_A_prototype/noext_work/`，第 14 节）；
读取结构的代码、带匿名叶子的 `C.equality`、selector Simpset 的机制与缓存、带名字的叶子上的 simproc、第 8 节第 4 项的规则也写出来并构建通过；
实例（6.1、6.2）、来源的表与"视图等于来源"的等式（6.3、6.4 的前六条）、`add_implication`、family、attribute `concept_selector` 与 Sledgehammer 的 trigger 也写出来并构建通过。
`concept_package.ML` 已接到新类型层上并构建通过（`concept` 命令能声明带谓词的 concept；A 区声明计划）；`concept_reasoner.ML` 与它后面的各文件还没有接。
`others = t` 与从它认出的来源、`名字: "t"` 的来源与入口、读 `rewrites` 时假设蕴含的入口（6.3、6.4）也写出来并构建通过。
2026-12-09 照 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 8 节改了本文件（第 0 节的用词、2.1 造类型的条件、2.2、第 3 节合成名、第 5 节路径怎样走、6.2 至 6.4 的写法、第 7 节 `N_p` 与例子、第 10 节取哪一句、第 12、13 节的文案与用词、第 14 节的注）；代码还没有照它改，作者还没有下令实现。
节点的等式（第 7 节）与 6.5 的各层来源也写出来并构建通过；6.5 试过一层、两层、三层的派生，与路径穿过映射了叶子的视图的情形（第 14 节）。
代码评审 `wf_1eaf8c59-d15`（2026-12-02）的裁定是没有通过验收：成立的意见 11 条（裁定在 `ai-artifacts/concept_noext_code_review_2026-12-02_ruling.md`，不提交）。
作者 2026-12-02 12:18:04 UTC 同意照所报的改法改（「1. 同意」）；缓存里的步数记账那一条他交给 concept A1 定，条件是说服一个 Opus agent（12:17:57 UTC，第 8 节）。
十一条都在工作副本里改了，每条配了测试。复看 `wf_e1484876-ab2`（2026-12-02 13:56 UTC 裁定，`ai-artifacts/concept_noext_code_review2_2026-12-02_ruling.md`，不提交）：
十一条里九条了结；1.7 了结而留下两处小的（没人读的 `surjective`、手写了两遍的平衡 tuple 拆分），已改；1.4 在送去复看的那一版里没有了结（派生来源按叶子证会失败，6.5），之后已改成由推理得出。
复看新提的六条里五条归 concept A1，都已改完并测过（`noext52.log`，十三个 theory）；一条是派生来源怎样证、因而带什么条件，作者交给研究小组定，已定（6.5）。
裁定点名的变异跑过：三处各自被新加的测试抓住（`mut_i.log`、`mut_ii.log`、`mut_iii.log`）；它要的"值里带 β 可约式"的实验跑过，实例照常定义（读入时就 β 约掉了），那一条不成立。

## 0. 用词

- 用词照设计第 0 节与 `CONCEPT_PLAN_INDEX.md` 的术语表：major parent、major 链、视图、节点、来源、parent 边、叶子、隐藏字段、selector-normalized form、selector Simpset。
- **major 链的视图**：一个有 major parent 的 concept `C` 到它的 major parent `P` 的那个视图常量 `C.P`，如 `group.monoid :: 'a group ⇒ 'a monoid`。几个连着写叫"一串 major 链的视图"，记作 `V`。
- **带 qualifier 的视图**：header 里带名字的 parent 的视图 `C.q`，如 `ordered_group.ord`。与今天相同。
- **拥有类型的 concept**：有自己的类型的 concept：存新叶子的、没有 major parent 的、写了 `(no_type_reuse)` 的。**refinement**：不拥有类型、与 major parent 共用类型的 concept，它的名字是它 major parent 的类型的缩写；不写 `(no_type_reuse)` 时就是有 major parent、不存新叶子的 concept【`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节第 6 条】。
- **规范项**：一个结构照 constructor 一层套一层写出来的项（旧计划 3.5 的用词）。
- 代码里的名字：`T:n` 指 `concept_type.ML` 第 n 行。

## 1. 本质

类型层只做一件事：给每个 concept 造出它的值的类型，以及围着这个类型的常量与等式。
撤掉 record extension 之后，这件事变成一句话：**一个 concept 的值，就是它 major parent 的一个值，再加上它自己的叶子。**
major parent 不再是"同一个 record 少看几个字段"，而是存在里面的一个分量；取出这个分量的常量就是 major parent 的视图。

例：`concept 'a group = "'a monoid" + fixes inv :: "'a ⇒ 'a"`。
- 类型 `'a group` 是一个新的类型构造子，它的值由两个分量组成：一个 `'a monoid`，一个 `'a ⇒ 'a`。
- `group.monoid :: 'a group ⇒ 'a monoid` 取出第一个分量，`group.inv` 取出第二个。
- 群的乘法只有一种写法：`monoid.mult (group.monoid G)`。`monoid.mult G` 是类型错误。

随之没有了的：more 槽、`C_scheme`、截断、row variable、相连的键、truncate congruence rule（第 11 节）。
不变的：selector Simpset 与它的步数上限、消条件用的 simpset、等式的缓存、封死的定义、`where` 的路径检查与它们的文案、带 qualifier 的视图、实例照规范项给出（第 12 节）。

## 2. 类型与存法

### 2.1 拥有类型的 concept

`concept` 命令声明一个拥有类型的 concept `C`（类型参数照声明的那些）时，类型层在 theory 层做一次 `typedef`【设计 2.1；作者 2026-11-29、2026-11-30 02:22:37 UTC】。
造类型的条件：`C` 存新叶子，或没有 major parent，或写了 `(no_type_reuse)`（header 多一个布尔，一直传到 `Concept_Type.declare`；`declare` 的分支在"有 major parent、没有新叶子"之外再看它，为真就调 `add_type`）【`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节、第 9 节第 3 条】：

- 类型构造子的名字就是 `C`，类型参数就是声明的那些，照本名打印。没有 `C_scheme`，没有 more 槽，没有共同的 base 类型。
- 它的表示类型是下面这些分量排成的积，照今天叶子的排法排成平衡的【旧计划 0.1 第 12 项，作者 2026-11-11】：
  1. **第一个分量**：`C` 有 major parent 时，是 major parent 的类型的一个值（类型参数照 header 里写的代入，如 `'a monoid`、`nat monoid`）；`C` 没有 major parent 时，是隐藏字段，类型 `bool`。
  2. 自己的叶子：header 里声明的字段（带名字的叶子），与带 qualifier 的视图里没有被 `where` 给出的叶子（没有名字的叶子）。与今天相同。
     写了 `(no_type_reuse)`、没有新叶子的 concept 这一项是空的，表示类型只有第一个分量（今天没有 major parent 也没有新叶子的 concept 用的就是这种一个分量的 `add_type`）。
- `Rep`、`Abs` 与 `typedef` 自己的定理照今天处理：解析不到，不交出去，`typedef` 登记的 cases 与 induct 规则再取掉【旧计划 0.1 第 9、10、16 项】。

类型的大小不随 major 链的深度增长：`'a ring` 的表示类型是 `'a group × …`，里面只提到 `'a group` 这个类型构造子。

这就是设计 2.5 末"存法"一条现在写的存法（那一条照本节改过，concept 0 同意）。它与此前写在那里的存法（隐藏字段配上一个内部的"层"类型，视图取出分量再配上隐藏字段重建一个值）给出同构的类型；每个 concept 只要一次 `typedef`，major parent 的视图是纯的取分量。
"实例照规范项逐个叶子给出"照旧（第 6 节）；读取结构的代码要添一步，见第 5 节末。

### 2.2 refinement

refinement（不拥有类型的 concept：有 major parent、不存新叶子、没写 `(no_type_reuse)`）没有自己的类型：它的名字是它 major parent 的类型的缩写，由类型层在同一次调用里声明【设计 2.1；作者 2026-11-30 09:19:55 UTC；旧计划 0.1 第 25 项】。
`'a comm_group` 是 `'a group` 的缩写；`natm = "nat monoid" + assumes …` 的 `natm` 是 `nat monoid` 的缩写。
类型层照旧给每个 refinement 留一项：`get_info` 按 refinement 的名字答得出（`concept_package.ML` 的 `dest_written` 不展开缩写地读类型、按名字查）。
"一个类型构造子归哪个 concept"这一问（第 5 节）答的是拥有类型的那个 concept，不为 refinement 另做对应【设计 2.3】。
refinement 印出来是拥有类型的那个 concept 的名字（`'a comm_monoid` 印成 `'a monoid`）【旧计划 0.1 第 33 项，作者 2026-11-16】；这现在是 Isabelle 展开缩写的结果，不需要打印规则。

### 2.3 type class `concept`

- class `concept` 只有一个操作 `concept :: 'a ⇒ bool`，就是谓词 `concept`【设计 2.1；作者 2026-11-30 02:22:37 UTC「赞同不留，class 叫 concept，谓词沿用 concept」】。
  它在 `Concept.thy` 里、ML 文件之前声明。今天的 `declare_base`（T:3541-3554）随 base 那一层一起没有了，它做的事里留下来的有三件：
  把谓词登记给打过补丁的 Pure（`Concept.add_predicate`），挪到 class 声明之后的一次 setup 里；`base_name` 直接交回 class 的操作 `concept` 的名字，`Data.base` 去掉；
  把 `concept` 记作 `Kinds` 里的 `Predicate`，这一件照旧：读取结构的代码靠它认出 `concept w`。
  今天因此装在 `concept _` 上的 selector simproc 只做"去掉截断"一件事，随截断没有了；接替它的是第 8 节第 4 项的规则，每个 major parent 的视图一条，不是 simproc。
- 每个拥有类型的 concept 的类型，由类型层在同一次调用里做成这个 class 的实例：`typedef` 之后接一次 `instantiation`。
  这个类型上 `concept` 的定义：`C` 有 major parent 时是 `concept r = concept (C.P r)`；没有时是读第一个分量。
- 这条定义照今天 `concept_def` 的做法封死，用户引用不到【旧计划 0.1 第 49 项，作者 2026-11-17；现在每个类型一条，同样封】。
  `instantiation` 另留下一个辅助常量（`concept_C_inst.concept_C`），用 `Sign.hide_const` 藏起来（探针试过，第 14 节）。
- 类型参数的 sort 照声明的写进实例的 arity。
- "一个类型是不是 concept 的类型"就是它是不是 sort `concept`。对一切 concept 类型说话的 lemma 写 `'s::concept`。

### 2.4 类型参数

每个类型参数必须出现在某个存着的字段的类型里，或出现在 major parent 的类型参数里；文案与各种变体不变【旧计划 0.1 第 70 项，作者 2026-11-18、2026-11-23 11:11】。

## 3. 常量

每个拥有类型的 concept `C` 有下面这些常量。它们的定义式都照今天封死（`define_sealed`），用户解析不到【旧计划 0.1 第 17、32、37 项】。

- **constructor**：`C.constructor`，参数依次是第一个分量与各个叶子。藏起来，用户看不到。
  一个结构的规范项就是沿它的 major 链一层套一层的 constructor：`group.constructor (monoid.constructor h c m e) i`，隐藏字段 `h` 在最里面。
  每个 concept 一个 constructor、嵌套着用【旧计划 3.15，作者 2026-11-24 07:19 委托 concept A1 定】；今天是外层装着 base、越往里越靠后代，现在反过来。
- **叶子的 accessor**：带名字的叶子是 `C.f`（名字前面是 concept 的名字【作者 2026-11-17】），没有名字的叶子的 accessor 藏起来。accessor 只作用在 `C` 自己的类型上。
- constructor 与没有名字的叶子的 accessor 照今天放在封死的定义所在的那一段内部名字之下（T:3403-3413 的 `in_extension`；那一段叫什么见第 12 节第 18 项下的注）：
  本文件写的 `C.constructor` 是省去那一段的简写，旧计划叫它构造常量。所以类型层在 `C.` 之下占的常量名只有带名字的叶子、带 qualifier 的视图、major parent 的视图与合成名（下一条之后）
  （旧计划 3.5 实测的理由：解析不到的名字全名仍占着）。
- **major parent 的视图**：`C.P`，就是第一个分量的 accessor，`P` 是 major parent 的名字【设计 1.6；作者 2026-11-30 02:24:52 UTC「赞同用 parent 的名字」】。
  major parent 是 refinement 时（`"'a comm_group" + …`），名字用写出来的那个 refinement 的名字，类型是它展开之后的类型。
  major parent 的名字因此不能用作这个 concept 的字段名（设计 5.2）。
  这一条在声明任何常量之前查：`check_declaration` 查字段名时一起查（它已经在声明之前查保留名、重名与沿 major 链继承来的名字，手里有 major parent 的名字），报第 12 节"3.11 的文案"里说的那一句；
  不查的话字段的 accessor 与 major parent 的视图同名，先撞上 Isabelle 自己的 `Duplicate constant declaration`。包里今天的那一处检查（`concept_package.ML:531-544`）只留 `equality` 一种。
- **合成名**（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.1；作者 2026-12-05 批了那份方案，原话在它第 1 节末）：拥有自己类型、有 major parent 的 concept `X`，
  对它 major 链上从 `X` 起两个及以上视图的每一串，声明 `X.Q` 时同时登记一个 abbreviation，名字是那一串最外层视图 `Y.P` 的名字（`X.P`），右边是那一串视图，一共 d(X) − 1 个。
  例：`group.semigroup G` 读成 `monoid.semigroup (group.monoid G)`。几个祖先共用一个视图时只有这个视图的名字（不拥有类型的 refinement 不另得名字）。
  一条链上两个视图的名字相同的情形（如另一个 theory 里的 `concept monoid`，major 链上还有 HOL-Algebra 的 `monoid`），有了 A 区声明计划 2.6 的 R4（concept 不能与它 major 链上的 concept 同名）不再出现；
  为它滤掉重名的那一步随之去掉（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 9 节第 1 条；此前 concept D 2026-12-05 定的是"那个名字不登记合成名"），原来做这一步的 `composite_chains` 也就不再单设。
  合成名就是 `up_major_chain` 上从第二个视图起每一串的名字：登记与保留名都调 `up_major_chain`；字段检查查的是 major 链上所有 concept 的名字（R5，见下）。
  登记用 `Sign.add_abbrev Print_Mode.internal`：读入时在任何 mode 下都展开，打印时 Isabelle 从不折回，定理里没有它；名字与 `X.Q` 一样在必选的 qualifier `X.` 之下。
  一串一串往上走用 `major_step`（`up_major_chain`）。每个合成名在常量种类的表里记成 `Composite_Name`，`is_composite_name: theory -> string -> bool` 读它（concept D 要的，D 区读入时展开、打印时认作自己的输出）。
  `X` 保留的名字是 major parent 的视图与各合成名的名字（`reserved_view_names: theory -> string -> string list`，包的块里定义常量时查）；
  `check_declaration` 查字段名与 qualifier 时用的单子是 major 链上所有 concept 的名字，经 refinement 才到达的也在内（R5），一律报 R5 那一句
  `You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of "X"`（A 区声明计划 10.1；它取代此前 major parent 那一句与合成名那一句，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节）。
  打印时印成合成名、读入时先展开，是 D 区的事（那份方案 3.2、3.3）。已提交，`contrib/concept` `a15ae59`（2026-12-06，作者批准；代码评审 `concept_e_iface_and_texts_code_review_2026-12-06/`），测试 `Composite_Name_Test`。
  体内实例的名字同样查这张单子：包导出 `Concept_Package.check_constant`，concept C 的实例命令调它（C 同意，随它的下一次提交）。
- **带 qualifier 的视图**：`C.q`，与今天相同：它照 parent 的规范项重建一个值，隐藏字段是 `True`，叶子取自存着的没有名字的叶子与 `where` 的映射。

抽象层照旧【旧计划 3.15；作者 2026-11-23 16:40「你应该像 record 那样做抽象层出来」】：
声明一个 concept 时证出两类定理，之后的证明只用它们，不再展开 `Rep`、`Abs` 与定义式：
- accessor 作用在 constructor 上取出对应的参数（视图也是一条：`C.P (C.constructor p x…) = p`）；
- 一个值等于拿它的各个分量重新搭起来的项：`C.constructor (C.P r) (C.f r) … = r`。

没有 major parent 的 concept，第一个分量由 `concept` 自己读出（2.3），上面两类定理里的 `C.P` 在那里就是 `concept`。

## 4. 隐藏字段与谓词 `concept`

- 一个结构只有一个隐藏字段，存实例的 `if` 条件的合取，由 `concept` 读出【设计 2.5；作者 2026-11-30 02:17:52 UTC】。
  照第 2 节的存法，它在 major 链最里面那个没有 major parent 的 concept 的第一个分量里。
- **major 链的视图不动隐藏字段**：`concept (C.P x) = concept x`，不带条件。它就是 2.3 那条定义反过来，不用另证。
- 带 qualifier 的视图重建出来的值隐藏字段是 `True`：不带条件的事实 `concept (C.q ?c)` 照旧【作者 2026-11-17】。
- 实例的 `concept X = …` 这条等式照旧只留在实例的 ML 记录里，不进 simpset，没有名字【旧计划 0.1 第 51 项】；selector simproc 不把 `concept t` 改写成存着的值【第 58 项】。
- 谓词的定义归 `concept_package.ML`（A 区声明计划）：`group S ≡ monoid (group.monoid S) ∧ ⟨group 的假设⟩`；没有 major parent 的 concept 以 `concept S` 开头；refinement 照旧。

## 5. 管 major 链视图的函数，与别人要问的

设计 2.3 要类型层出一个函数管 major 链的视图。它建在今天的 `major_chain`（T:474-478）与 `dest_view`（T:1205-1206）上，给三样东西：

1. **两个 concept 的类型之间的那串视图。** 给一个类型 `T` 与 major 链上的一个 concept（或它的类型）`U`，交回把 `T` 的值变成 `U` 的值的那串视图；`U` 不在 `T` 的 major 链上时交回"没有"。
   用它的：`where` 与 family（第 6 节）、xOF、D 区的标记与下标、读取时的插入、E 区沿查找链取规则。
2. **一个结构项去掉头上那串 major 链视图之后的项。**
   用它的是问"条件记在哪个结构的隐藏字段里"的地方：补强与 base 事实要的实例，assumption destruction 的 `parts`、第一阶段的判断、`changed`/`apart`；`add_implication` 判断一条蕴含是不是来源的（6.4）。
   经过 concept fact 的循环的判断里结构项的头那个条件不用它：它照项本身读（设计 2.3）。
   键、匹配、`[concept_intro]` 拒绝的形状不用它，照项本身读。
3. **定理 `concept (V t) ≡ concept t`**，`V` 是任意一串 major 链的视图，由每个视图的 `concept (C.P ?S) = concept ?S` 用内核推理接起来。
   用它的：`concept t` 的 selector-normalized form（设计 2.3：β-η、去掉、selector Simpset、β-η、去掉；代码在 concept B1 的 `Form.fixed_form`，取代那里的 `truncation_equation` 与 `dest_truncation`）；
   xOF、`of_concept`、E 区的副本填 `concept (…)` 前提；类型层自己陈述来源的条件（6.4）。

它接替今天的 `mk_truncate`、`dest_truncation`、`below_truncations`、`truncate_eq`（第 10 节）。

另外给别的区的查询：

- D 区读取那一步要三样【设计 2.3】：一个类型构造子归哪个 concept；一个常量是不是 major parent 的视图、属于哪个 concept；一个 concept 的类型构造子。
  第一样是一次查表（今天的 `Data.owners`，T:252-254，键从 extension 的类型构造子换成 concept 自己的）；第二样记在 `Kinds` 里（今天只记带 qualifier 的视图）。
- concept B1 登记视图条目的函数要两样【设计 2.3】：major parent 的视图列在 `info` 的 `views` 里；并标出这个视图没有不带条件的事实 `concept (C.P ?S)`。
  做法：`view` 记录的 `qualifier` 改成可有可无的，major parent 的视图是没有 qualifier 的那一个；它的 `concept_eq` 是 `concept (C.P ?S) = concept ?S`。
  声明用的 `item` 里不为 major parent 另设一种：major parent 照旧由 `declare` 的 `parent` 参数给。
  设计 2.3 留给实现定的"`Major` 与 `View` 并成一种还是两种都读"照此定：凡是有视图的 major parent，两层都算作视图。类型层的 `views` 里列着 major parent 的视图（没有 qualifier）；
  包的分量的种类里，拥有类型的 concept 的 major parent 那条合取是 `View`，`View` 的 qualifier 同样可有可无（A 区声明计划 2.2 里写）。
  refinement 的 major parent 与它同一个类型，没有视图，那条合取说的是结构自己，仍是 `Major`，是 `concept_entailment` 里的一条 entailment（`concept_package.ML:220-224`、`:388`）。
  设计 2.3 里"包的分量的种类 `Major` 并进 `View`"一句由 concept 0 照此改成只说拥有类型的 concept 的 major parent。
  concept B1 登记视图条目时，规则取自包的各个 `View` 分量（major parent 的在内），事实 `concept (C.q ?S)` 取自类型层的 `views`、跳过没有 qualifier 的那一个。
  `declare_activation`（`concept_reasoner.ML:2443-2482`）读 `View` 分量的那一处，随之把 major parent 的合取与别的视图的合取同样对待。
  怎样对待不归本文件：`declare_activation` 与 `activate` 归 concept B1 写，照设计 2.3、5.13：视图的合取（major parent 的在内）留在列表里、带标记，激活时只在 form 被挪动的地方存下
  （今天的代码把它们留在列表外，照设计要改）。激活里两种候选做法不同的那一部分由新类型层上量到的时间定（第 13 节）。
  今天 `add_view_entries`（`concept_reasoner.ML:2582-2593`）把每个视图的定理都做成 `concept (C.q ?S)` 的安全条目，对没有 qualifier 的那一个不能这样做；这一处归 concept B1 改。

**读取结构的代码里的 major parent 的视图**：它与带 qualifier 的视图是同一种常量（设计 2.2），在 `Kinds` 里记作同一种，`dest_head`、`dest_view`、`skeleton`、`whole`、`hidden_field` 照样认得它。
它的条目没有"视图等于它的规范项"的定义式，换成第 3 节的 `C.P (C.constructor p x…) = p`：读 `C.P w` 时先把 `w` 化成规范项再取第一个分量，一串 major 链视图逐层这样做。
祖先拥有的叶子在后代的值上读时，先套上到那个祖先的那串视图（第 1 样）；今天 `read_leaf`、`define_view`、`accessed` 直接把 accessor 作用在值上，靠的是 scheme 类型。
按视图常量记的路径（`where` 子句经 `resolve`、6.3 的来源的表）都把 major 链的视图算进去：`resolve` 走过 major 链上的名字时，走过的每一步各记下一个 `C.P`（从 refinement 走到它的 major parent 的那一步不记：两者共用类型，没有视图常量）。

**路径怎样走**【`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 3 节第 2、3 条、第 9 节第 2 条】：一段要么是节点的一个字段，要么是节点 major 链上一个 concept 的名字（不带限定）；后一种从当前的节点沿 major 链往上走到那个 concept，走到的节点就是那部分。
从一个 concept 到它的 major parent 算一步，那个 concept 是 refinement 时也算。A 区声明计划 2.6 的 R1 至 R5 使这两种段不会同名，所以先查哪一种结果都一样。
`resolve` 与 `mapped_leaf` 里原来"这一段是 `super`、走一步"改成这样走。类型层把走路径的函数导出（`concept_instance.ML` 用它处理照写的子句），它交出三样：走到的节点；哪几段是沿 major 链走的；沿 major 链一共走了几步。
别处不再拿段与字符串比，也不再数段数（用这三样的各处列在专题计划第 9 节第 2 条）。
**只沿 major 链走的路径**：每一段都沿 major 链走（没有一段是字段）。原来"只由 `super` 组成的路径"都读作它；它管到哪里，看沿 major 链走了几步，不看写了几段。

## 6. 实例

### 6.1 实例的值

照今天：一个实例的常量定义成它的规范项，每个叶子各有一个值，隐藏字段是它的前提列表的合取【作者 2026-11-23 11:56】。
规范项的形状随第 3 节变了（constructor 的嵌套反过来），别的不变：值怎样从 `where` 的各条、从来源、从 header 的映射得到，路径怎样检查，照旧计划 3.8、3.9 与 A 区声明计划 3.5。

`more = …`、`more = \<S>.more` 没有了，family 成员不许设 `more` 的规则与它的文案随之没有了【设计 1.2】。

### 6.2 节点由一个项整个给出时，类型层套上视图

节点由一个项 `t` 整个给出的写法有：只沿 major 链走的子句（`monoid = t`）；`q = t`（header 的 `where` 在内）；`名字: "t"`；family 里所接的成员。
`t` 的类型可以正是那个节点的类型，也可以是 major 链上更靠后代的类型；后一种由类型层自己套上从 `t` 的类型到节点的类型的那串视图（第 5 节第 1 样），没有这样的一串就是普通的类型错误【设计 2.6；`q = t` 的后代类型一种：concept 0 定，作者 2026-12-01 15:20:44 UTC 委托】。
例：`ordered_group` 的体内实例写 `group = \<S>`，就是 `group = ordered_group.group \<S>`；`ord = g`、`g` 是一个 lattice，就是 `ord = lattice.order g`。

- `名字: "t"` 的结果类型只能是所声明的 concept 的类型【作者 2026-12-01 13:34:45 UTC】：`t` 是后代类型时来源是套上视图之后的 `V t`；`t` 是祖先的类型时是普通的类型错误。
- family 的成员接在已有成员 `a.P` 上，就是 major 链上那个节点的字段整个取自 `a.P 参数`；隐藏字段是新成员自己的【设计 2.7】。
  成员的参数是结构时，每个参数套上它自己的那串视图再交给来源：`sub.group G H` 的来源是 `sub.monoid (group.monoid G) H`。今天是类型匹配之后直接搭 `a.P 参数`（`member_at`，T:3957-3985），现在搭的时候加上视图。
- 接在哪个成员上先按 concept 与 family 定，不看类型；定了之后类型对不上就报错，不换一个成员【作者 2026-11-21】。这现在就是套上视图之后那个项的普通的类型检查。
  报错文案由类型层印，全文在 C 区计划 10.1【作者 2026-12-02 10:04:14 UTC 给的首行、10:09:21 UTC「好，可以定稿了」，在 concept C 的会话里，concept A1 在它的转录里核过；取代他 2026-11-21 批的那一句】：
  首行 `Cannot define "z.ring"⌂: its monoid part must equal z.monoid, but:`，下面两行各是"名字 :: 类型"，末行 `Please check your type declarations`（"Please"：作者 2026-12-05 05:23:50 UTC 在 concept C 的会话里批 C 区的清单）。
  第一行的类型是被沿用的成员作为函数的类型；第二行是把 `a.P` 作用在新成员的参数上时各个参数实际交进去的类型（结构参数是套上视图之后的类型，没有那串视图时是参数自己的类型）与新成员在所接节点上的类型。
- `define_instance` 收到的参数都已有类型：没写类型的参数由 C 区的命令连同 `where` 的各条一起推断【设计 2.7】。
- 只沿 major 链走的子句（`monoid = t`）只设置字段，不带 `t` 的条件，实例的隐藏字段不放进 `concept t`【作者 2026-11-30 12:28:17 UTC「确认 super = t 仍只设置字段，不要这个变体」，当时这种子句写作 `super = t`】。
  所以来源那个节点下面的叶子照今天逐个取：实例在那里的每个叶子的值是"这个叶子的 accessor 作用在来源（外面套着到那个叶子所在节点的视图）上"。不把来源整个存作第一个分量：那样实例的隐藏字段就成了来源的。
- family 的规则按节点说，内容不变【设计 2.7；作者 2026-11-30 09:31:53 UTC】：不得插入祖先；common base 必须有自己的常量；theory 合并时的检查；一条命令只定义一个常量。
  `own_layer`、`covered_layer`、`covering` 里的"层"读作"major 链上的节点"。
- family 的成员名字的表【concept C 2026-12-02 要的，C 区计划 5.6"不占任何节点的成员也要查"；已提交，`contrib/concept` `9fa8d15`】：每个成员按名字 `a.D` 一项（`D` 取 base name），不占节点的成员也进。
  每项记 family、concept、常量（有自己的常量 `c` 时是 `Own c`；不定义常量、接着常量为 `c` 的成员时是 `Continued c`）、位置，以及声明里只沿 major 链走的子句（路径与用户写的原文），供 C 区的命令选句子。
  由 C 区的命令登记，`define` 是真是假都登记。
  theory 合并时一个名字只能指一个成员：两项是同一个成员，当且仅当常量相同，或都不定义常量、在同一个 theory 里声明。
  指不同成员的名字与节点上的冲突合成一条报错，文案在 C 区计划 10.1；一个名字的各个持有者已由某个节点的冲突在它们的类型那一层全部列出时，这个名字不再另列；各名字照字母序。

### 6.3 实例的记录里的来源

一个实例至多在 major 链上有一个来源【作者 2026-11-22 06:37】；另外每个由一个项整个给出的带 qualifier 的视图各有一个，6.5 的各层来源也是来源。
一个节点由从实例走到它所经过的那串视图常量指出，major 链的视图也算在内：major 链上的节点就是一串 major 链视图，带 qualifier 的视图下面的节点是从实例到它的那串视图（如 `[group_hom.monoid_hom, monoid_hom.MA]`）。
实例的记录里来源是一张按这个路径定键的表；整个带 qualifier 的视图由一个项给出的那些（今天的 `wholes`）就是表里的项，不另存。
每项记着：来源的项（已套上视图）、6.4 的等式要的东西、"实例成立则来源成立"的蕴含（有的话）。`add_implication` 把蕴含挂在项对得上的那一项上（第 10 节）。
今天 `source` 记录里的 `kind`（`Family | Super`）只有 `super_param` 与 `Links` 读；它们没有了（第 10 节），`kind` 随之去掉。

**从 `others = t` 或 `= t` 认出的来源**【作者 2026-11-22 12:40「赞同 others = 项 也由类型层认出来源」、16:12「建议不认那个项是来源」；规则在 `CONCEPT_INSTANCE_WHERE_PLAN.md` 第 3 节第 2 项，本文件不重抄】：
实例在 major 链上没有别的来源（没有只沿 major 链走的子句，在 family 里也没有接在成员上）、`others`（或 `= t`）至少补上了一个字段时，类型层找 major 链上最靠上的节点 Q，使 Q 及以下每个字段存下的值都与在 `t` 上读出的相同（比较用 C 区 5.4 的那个函数），
把 `t` 在 Q 上的部分记作 Q 上的来源；`t` 是后代类型时这一部分由第 5 节第 1 样套上视图。之后与只沿 major 链走的子句给的来源相同。
带 qualifier 的视图各自另认【作者 2026-12-06 13:31:46 UTC 对 concept C；规则在同一处"带 qualifier 的视图也从值上认来源"】：有只沿 major 链走的子句或 family 的来源时也认；
`others` 补上了这个视图的叶子、没有来源盖住它（路径不空、是视图路径的前缀；整个结构的来源不算）、header 没把它的叶子写成定值、它的每个叶子存下的值都与在 `C.q t` 上同一路径读出的相同时，
`C.q t` 是它的来源，与写了 `q = "C.q t"` 一样（`C` 声明这个视图；`t` 先由第 5 节第 1 样套上到 `C` 的类型的视图）。视图里面嵌套的视图不认。
做法在 `define_instance` 的 `recognised_views`，与 major 链共用判断"全都相同"的 `all_agree`。已提交 `contrib/concept` `554a829`（2026-12-06；2026-12-07 推送；测试 `concept_A_prototype/viewsrc_test/`，concept C 的套件另有 `Core_Test_View_Source`）。

### 6.4 视图等于来源

实例 `X` 在节点 N 上有来源 `s` 时，对从 `X` 的类型到 N、或到 N 下面的节点的每一串非空的 major 链视图 `V`，有 `V X = V' s`，`V'` 是从 `s` 的类型到同一个节点的那串视图【设计 2.5】。
这就是今天"沿来源走一步"的截断等式，把截断换成视图。

- 记录里只存 N 上的那一条；更深的节点由同余得到，等式两边是同一个类型，不需要 truncate congruence rule。
- 带什么条件照 A 区声明计划 3.5 的规矩：
  - 哪一边的隐藏字段字面上是 `True`，那一边的条件当场消掉：两边都是时不带条件（`ring.monoid int.ring = int.monoid`），带 qualifier 的视图节点那一边总是。
  - 存着"实例成立则来源成立"的蕴含时（`add_implication`；family 里总有），在它能去掉来源的条件而不添条件的地方用它，于是只带实例的：
    `concept (sub.group G H) ⟹ group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`。
    "不添条件"指：等式左边本来就要 `concept X`（来源在 major 链上），或者 `X` 的隐藏字段字面上是 `True`（这时来源的条件当场证出，等式不带条件）。
    左边不要条件而 `X` 带条件时不用它（带 qualifier 的视图上的来源：`concept K ⟹ C.q X = K`）：用了就是拿 `concept X` 换掉 `concept K`，而蕴含说的正是前者推出后者，等式反而变弱。
    这一条规矩当初就是冲着最强的等式定的【作者 2026-11-21 07:22 UTC「为什么必须要两个？一个不好吗？最强的是怎样的？」，07:29 UTC「赞同你的建议」；C 区计划记着】。
    上下文里假设的蕴含（本节末条）照同一条规矩用。
  - 其余两边各带各的：`concept X ⟹ concept s ⟹ …`。
- 类型层陈述来源的条件时写在来源头上的视图下面（用第 5 节第 3 样）：体内实例写 `group = \<S>` 时来源是 `ordered_group.group \<S>`，条件是 `concept \<S>`。
  这样命令交来的蕴含 `concept (实例项) ⟹ concept S` 对得上：`add_implication` 判断蕴含是不是来源的时，拿参数 `S` 与来源去掉头上那串 major 链视图之后的项比（第 5 节第 2 样）。
  来源是一个参数套上视图时（`名字: "G"`，`G` 是后代类型）同样。
- **来源与实例同一个类型时**（带条件的 refinement 成员、refinement 的 concept 上走到与它同一个类型的那个 concept 的只沿 major 链走的子句（`comm_group` 上的 `group = t`；`monoid = t` 走到 `'a monoid`，不在此列）、`名字: "t"`、盖住整个结构的 `= t` 与 `others = t`）：等式是 `X = s`，条件照同样的规矩。
  它不进 selector Simpset，simp 不用它，搜索也不沿它走【作者 2026-11-30 03:22:39、03:35:39 UTC】；`X` 的各个视图上的等式照上面在里面。
  做法：`source_equation` 对"一个 major 链的视图 `v` 作用在 `X` 上"给出 `v X = v s`，由 `X = s` 那一条做一次同余得到，条件与它相同（major 链的视图不改隐藏字段）；
  外面再套的视图由 simp 自内向外用同余跟上，与别的路径一样，所以只处理一层。带 qualifier 的视图不在这一条里：它们的来源由 6.3 末段从值上另认，等式不带条件。
  类型层经 `source_equation` 把它交给 C 区的命令（C 区计划 5.1 第 4 步只在一处用它）。
  写了 `名字: "t"` 的实例，C 区在阶段一之前要 `X = V t`（C 区计划 5.1 第 3 步），family 内外都由类型层的另一个入口给：family 之外它就是上面的 `X = s`；
  family 的成员写了时来源仍是所接的成员（`CONCEPT_INSTANCE_WHERE_PLAN.md` 第 3 节第 2 项末条），字段那一半用定义时字段比较得到的定理（今天记录里的 `agreed`）在类型层里证出，那些定理不交出去（C 区计划 5.4）。
  隐藏字段那一半要 `concept X ⟹ concept (V t)`。第 7 步之前记录里没有它，类型层也推不出（由 `名字` 那一条推出它要用包的谓词定义），所以这时交回的是 `concept X ⟹ concept (V t) ⟹ X = V t`，
  第二个条件由 C 区在第 3 步的上下文里用 `名字` 那一条假设消掉（concept C 2026-12-02：交回的等式带着这一条也无妨，它消得掉）。写了几条 `名字: "t"` 时用第一条。
- **整个带 qualifier 的视图由一个项 `K` 给出时**照今天：`concept K ⟹ C.q (实例) = K`，`K` 的隐藏字段是 `True` 时不带条件（`whole_equation`，T:2251-2295）。
- 正在声明的实例，它的这些等式在常量定义出来的那一刻（`define_instance` 里）证出，以两边各带条件的形式 `concept (N X) ⟹ concept s ⟹ N X = s` 存在记录里；
  selector simproc 用的时候只代入、照上面的规矩消条件，所以在实例自己的证明义务里就能用。
  今天整个带 qualifier 的视图那一种是用到时现证、经缓存的（`whole`）；现在它与 major 链上的来源同样在声明时证，不经缓存。
- C 区读 `rewrites` 子句时要这些等式"只带 `concept X` 一个条件"的形式【设计 5.12】。那时蕴含还没有交给类型层，所以类型层这样给：
  C 区读子句之前把它在第 7 步要交的全部蕴含的命题作一张表交给类型层，类型层在这个证明上下文里把它们假设成定理（`Thm.assume`），只当作这个实例的"实例成立则来源成立"用；
  沿来源走一步时先看实例的记录，记录里没有再看上下文。这样得到的等式带着这些假设，只用来比较项，不存。family 的成员、`名字: "t"`、体内实例的 `group = \<S>` 这样的子句三种走同一条路。
  交的就是第 7 步要交的那一张表，所以读子句时假设的正是第 7 步证出的。
  【方案评审推荐的做法；concept C 2026-12-02 同意，C 区计划 5.1 第 3 步照它对齐。没有采用的：C 区在读子句的上下文里直接假设 `concept s`，它会把 `s` 自己的视图等式上的条件也消掉，与第 7 步存下的形式不一样】

证法：每一条来源都由它逐叶子的等式拼出。逐叶子的等式是不带条件的一组等式，每个叶子一条：这个叶子的 accessor 作用在等式左边（实例套着视图）上与作用在右边（来源）上相等。
各层的 `equality` 定理把它们与两边的隐藏字段（在所带的两个条件 `concept _` 下都是真）拼成整条等式（`source_of_leaves`）。
- 子句或 family 的成员给出的来源，逐叶子的等式照今天读实例得到：左边经第 3 节的第一类定理读到实例存的值，右边读到来源的值，两边是同一个项，或由定义时的比较定理（`agreed`）接上。
- 节点的等式派生出的来源，逐叶子的等式见 6.5。
- 一个实例的全部来源在同一个证明目标里一起证（`prove_sources`）：目标是各条等式的平衡合取，像别的证明一样放到后台；读实例、派生、拼装都在这个目标里做，声明时主线程只在项上列出各条来源。

### 6.5 节点的等式在实例上要的来源

视图 `C.q` 下面的节点有节点的等式时（第 7 节），实例把整个 `C.q` 交给一个项 `K`，节点的等式从 `C.q X` 下面化到的每一个节点，类型层各记一条来源，是 `K` 下面对应的那个节点；带什么条件照 6.4：
从 `K` 到那个节点的那串视图里有带 qualifier 的视图时，等式两边的隐藏字段都是字面上的 `True`，不带条件（`ee.od (ee.of G H) = ordered_group.ord G`）；那串视图都是 major 链的视图时（hom 塔）带 `K` 的条件
【设计 2.5、2.8；concept 0 定，作者 2026-12-02 03:10:56 UTC 委托。怎样证、因而带什么条件：作者 2026-12-02 16:23:41 UTC 交给研究小组定，裁定在 `concept_derived_source_study_2026-12-02_ruling.md`】。
例：`X: group_hom where GA = K` 时，`MA (monoid_hom X)` 的来源是 `group.monoid K`，再下一层 `SA (semigroup_hom (monoid_hom X))` 的是 `monoid.semigroup (group.monoid K)`。离 hom 第 j 层的视图记 j 条。
实例接在 family 的成员上、那一层已有来源时，那一层的视图先化成所接的成员，这些来源不触发。
- 存的形状与别的来源相同：`concept (R X) ⟹ concept (N K) ⟹ R X = N K`，`R X` 是节点的等式化到的那个节点，`N K` 是 `K` 下面对应的节点。
  来源的记录里没有另外一项说条件是谁的：条件就是等式右边那个项的。用的时候照 6.4 的规矩消条件；`add_implication` 看右边的项去掉头上 major 链的视图之后是不是蕴含的结论，来认蕴含是不是这条来源的。
- 它逐叶子的等式由上一级来源逐叶子的等式经节点的等式带过来（`pulled_equations`），不读实例的值。
  上一级来源在视图 `C.q Y` 上（`Y` 是实例套着路径前面那些视图），节点的等式是 `N (C.q ?S) = R ?S`。对节点的每个叶子，它的 accessor 记作 `f`，一串四步：
  - `f (R Y) = f (N (C.q Y))`：节点的等式，套在 `f` 下面；
  - `= acc (C.q Y)`：`f (N z)` 在一个变量 `z` 上经 `N` 那些视图的定义读下去，读到 `C.q` 的 parent 的一个叶子的 accessor `acc`，再代入 `C.q Y`；
  - `= acc K`：上一级来源在这个叶子上的等式；
  - `= f (N K)`：第二步的读法代入 `K`，反过来用。
  第二步读得到一个叶子，靠的是 header 把节点的每个叶子都交成了视图的 parent 的叶子（别的 header 被 `already_given` 拒绝）。
  所以上一级来源证出来它就证得出，也不取决于实例各个值的写法。在 hom 塔上 `N` 只是 major 链的视图，第二步什么也不读。
- 没有采用的两种做法：
  - 由上一级来源与节点的等式推理得出（一次同余、一次传递）：不会失败，但 `N` 穿过带 qualifier 的视图时多带一个 `K` 的条件，记录要多一项说条件是谁的。
  - 重新读实例的值按叶子证：同一个叶子另有子句给了写法不同的值时证明失败，本来能定义的实例被拒绝
    （实测：`int.ee2` 再写一条 `od.le = "λx y. x ≤ y"`，`gh.of2` 再写一条 `MA.mult = "λx y. monoid.mult (group.monoid G) x y"`）。
- 存哪些，在全部做出之后定一次（第 13 节第 1 处），实例与声明（第 7 节"在声明时也封闭"）共用这一个过滤【concept 0 定，2026-12-12，裁定见第 7 节那一条】：
  - 子句给的来源都存。做出来的来源，路径还能再换名的只是中间一步，不存。
  - 做出来的来源，通往它的路上（路径的一段不空的真前缀上）有一条来源、而那条来源的等式在这个实例上不带前提时，不存：
    simp 在那条来源处先改写，永远走不到下面的节点。"不带前提"是项与"路径套在实例上"两者的隐藏字段都是 `True`（`concept_holds`，6.4 用来源时消条件的那两个判断）。
    路上的来源带前提时照存：simp 证不出那个前提时还要用下面的节点。
    这一条是收窄过的，还没有做：现在的代码让位给路上任何一条来源，不看它带不带前提。
  - 一条路径上做出几条、项不同时，存第一条项的隐藏字段是 `True` 的，没有才存第一条（第 13 节第 4 处）。上一条靠这一点成立：路上"有一条不带前提的来源"与"存在那里的来源不带前提"一致。
  - 同一个节点由两条节点的等式各派生出一条来源时（`v: pair_order where o1 = od, o2 = od`），照上一条只存一条。
- 耗时（50 个实例，各量十二遍取中位数；对照是推理得出的那种做法）：三层 hom 塔的实例（每个 4 条派生来源）在默认的并行证明下声明占 384 ms，对照 455 ms；`parallel_proofs=0` 下 643 ms，对照 583 ms。
  `ee.of`（1 条派生来源）两种做法相差在噪声之内。拼装放在主线程里时并行证明下比对照慢一成到两成半，所以放进了后台的目标。
- 6.5 的证法由研究小组比较了上面三种做法后定下（四份研究、两份反驳、一份裁定）。试过的（第 14 节）：一层的情形，`ee` 的各种（`K` 是实例、`K` 是参数、另有子句给了同一个叶子、一个叶子给了三次），
  hom 塔上另有子句给了同一个叶子的情形，两层派生的两种（三层的 hom 塔；先穿过带 qualifier 的视图、再只穿过 major 链视图的一串），
  三层派生（四层的塔，`K` 是参数与是全局实例各一），节点的等式的三种 header 形状。

## 7. header 的 `where` 与节点的等式

- 被 `where` 映射的叶子朝子 concept 的写法改写，照旧：`monoid.carrier (group.monoid (ring.add R)) = monoid.carrier (ring.monoid R)`。
- header 的 `where` 落在整节点上时，右边若是后代类型，类型层照 6.2 套上视图。
- **节点的等式**【设计 2.8 第 2 项、5.17；concept 0 定，作者 2026-12-02 03:10:56 UTC 委托「你自决」；hom 的层级照这个搭法是最终设计，作者 2026-12-12 01:28:46 UTC 在 concept B2 的会话里确认「确认这个搭法作为最终设计」】：
  header 的 `where` 把视图 `C.q` 下面的一个整节点交给一个项 `r`，而 `r` 的隐藏字段字面上是 `True` 时，节点本身有一条不带条件的等式 `N_p (C.q ?S) = r`，朝右改写。
  `N_p` 是从 `C.q ?S` 沿路径 `p` 往下的那串视图（major 链上的名字那一段是走过的那几个 major 链的视图，从 refinement 走到它的 major parent 的那一步不加视图，qualifier 是那个视图）；`r` 里的 `\<S>` 换成 `?S`。
  例：`group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`。
  右边的隐藏字段不是字面上的 `True` 时（右边是 `\<S>` 套着视图，或带条件的实例）没有这条等式，只按叶子接。
- 它由 selector simproc 现场合成（与实例上"整个视图由一个项给出"同一种做法），有对应的 fact trigger【旧计划 0.1 第 67、75 项；作者 2026-11-18「任何走 simproc 的，都必须有 fact trigger 对应」】。
  写了，测试过（`Node_Test`：用户的 simp、selector Simpset、attribute `concept_selector` 三处都给出它）。
  视图的条目记下它 header 的 `where` 里落在整节点上的各条（`nodes`：节点在视图下面的路径与右边的项 `r`），节点的等式由它合成。
- **视图的节点的等式在声明时也封闭**【concept 0 定，作者 2026-12-02 03:10:56 UTC 委托「你自决」；裁定 `concept_no_extension_2026-11-29/derived_open_points_2026-12-12/ruling.md`（三份研究、一份裁定），2026-12-12；
  代价【已知，暂未签收】：作者 2026-12-12 09:24:18 UTC 在 B3 的会话里「请把所有的代价都列为已知，暂不签收 / 然后我们的工作先继续进行」；还没有做】：
  - 做什么：header 写的节点的等式（已照 `normal_path` 换到不能再换），用实例来源的那个封闭（6.5 与第 13 节第 1 处的换名、派生）再做一遍，做出来的也记进视图的条目（写的在前）。
    例：`gw = w: ordered_group + c: ee where v = w` 多一条 `ee.od (gw.c ?S) = ordered_group.ord (gw.w ?S)`，第 13 节第 3 处的缺口于是补上。
  - 存哪些：6.5 那一个过滤。声明时每条节点的等式都不带前提，所以存的是路径不能再换名、又不在这个视图另一条节点的等式下面的那些。
  - 怎样证：沿封闭记下的路线推理得出（已存的节点的等式的 `sym`、`cong`、`trans`），不经 `prove_node`，不另起目标；节点的等式不带条件，所以推理不会失败、也不带条件。
  - 封闭会停：每一步把一个带 qualifier 的视图换成声明得更早的视图，路径上各视图声明先后的多重集严格减小；同一个论证也说明 simp 与 selector Simpset 不会因此打转。结果不取决于子句的次序。
  - 代价（都【已知，暂未签收】）：
    - simp 化到的写法移到端点的写法：化完是 `group.monoid (D.G S)`，不再是 `MA (monoid_hom (D.h S))`；`ord (gw.w S)`，不再是 `ee.od (gw.c S)`。
      写在 `MA ?h`、`SA ?h` 上的 hom lemma 只经 E 区在 `D.h` 处的副本与补全的副本（D1、D6）到达这些节点；按名字用（`rule`、`OF`、`subst`）或作证明里手上的 fact 时，对不上 simp 化过的目标，补救是 `r[xOF …]`、`r[of_concept …]`。
    - E 区的排除也到达做出来的节点（`provided_nodes` 列出它们），那些行只从端点的视图处、以端点的写法导入。concept E 要确认这一条，确认之后才做。
    - 已有实例存的来源会变：`int.gw` 少 `[gw.c, ee.od]`；`he.o1`、`he.o2` 各多两条；`gw.p3` 多 `[gw.w, ord]`；像 `gp` 那样经 hom 视图用参数给出端点的实例，端点下面每层多存一条用不上的。没有一条等式丢掉。
    - 一个实例用两个不同的项把同一个节点给两次时，下层的名字化到这两个写法里的哪一个可能变；这个节点本来就有两个化不到一处的写法。
    - 时间：声明带这种形状的 concept 时每条做出来的等式几次核内推理（微秒级），实例声明时每层多一步换名与派生（在已经分出去的目标里证）；D1 打开之后每条做出来的等式在补全里各得一份副本（裁定估每个 concept 25 至 150 ms），D3 打开时多存的来源也进补全。要量的照裁定第 5 节。
  - 测试与变异照裁定第 6 节（`Node_Test` 里翻转"证不出"的那几条，新加 `gw.k`、`goh`、`gp`，`gw.p1`、`gw.p3` 的路径；每条配一个变异）。
- 仍有的一处限制【此前就有，裁定第 7 节查出】：实例上一条带条件、而 simp 证不出那个条件的来源，挡住它那个路径上的节点的等式。所以"一个节点只有一种化到的写法"只在变量上、以及条件 simp 证得出的实例上成立。
- **节点的等式在 `concept` 命令视图处的自动导入之前已经生效**：类型层的 `declare` 把它记在视图的条目里，selector simproc 直接从 theory 数据里读；
  E 区的导入是包在 `define` 的末尾调 `Declared` 时才跑的。
  测试：`Provided_Nodes_Test`。`nqc` 的一条规则说的是它 major parent 那个部分整体（`tag_nq (nqc.nqm \<S>)`），`nqd` 的 header 用 `v: "int nqc" where nqm = znq` 把这个部分给出；
  视图 `v` 处做出的副本里是 `znq`，没有 `nqc.nqm`。去掉节点的等式的变异被这一条抓到（副本照样做出，里面还是 `nqc.nqm`）。
- header 的 `where` 给一个叶子的值，是结构自己某个叶子的读法时，这个 slot 就是那个叶子，不论读法经过的是持有这个叶子的哪一个视图（`leaf_reads` 列出一个叶子的每一种读法）。
  三层的塔里 `OA: ordered_group where group = GA` 给 `OA.carrier` 的值是 `monoid.carrier (group.monoid (GA …))`，这是叶子 `MA.carrier` 经 `GA` 的读法，不是经第一个持有它的视图 `MA` 的读法。
  只认第一个视图的读法时，这个 slot 被当成"header 已经给了值"，实例写 `OA = G` 被拒绝（实测；`Corner_Test` 里 `ord3` 由 `order.le ord2` 给出的那一条因此一步读到 `order.le (og3.ord X)`）。
  一个视图在两个位置上持有同一个叶子时（`v: pair where a = x, b = x`），两个位置上的读法都算（代码评审查出第一版只列第一个位置，`u: pair where a = "pair.b v"` 之后实例写 `u = G` 被拒绝；`Corner_Test` 的 `dd2`）；
  有名字的叶子经持有它的视图的读法也算（`og6` 的 `o2: order where carrier = "order.carrier o1"`）。
- 一个叶子被两条 `where` 给两次时被拒绝，两种都有测试（`Type_Layer_Errors_Test`，逐字比对 `type_layer_errors.expected`）：
  同一个 `where` 里一条给整个节点、一条给它下面的叶子（`v: po where w = o1, w.le = …`），报 `The component "v.w.le" is specified twice: by "v.w" and by "v.w.le"`；
  叶子已由 parent 自己的 header 给出（`fixed`），直接给或经节点给，报 `The component "v.w.carrier" is already specified by "fixed" itself as "UNIV"; it cannot be specified again`。

### 7.1 补全用到的 concept 的等式，与 simp 规则先化成下层写法

以 `CONCEPT_COMPLETION_PLAN.md` 为准【作者 2026-12-12 07:00:09 UTC 在 concept B2 的会话里签了它第 6、7 节的代价；07:51:37「好，写进计划，走方案评审，然后准备 COMPACT 后开工」】。类型层这边：
- 一个函数列出 concept 的等式：节点的等式与 header 的 `where` 映射的叶子的等式（那份计划第 0 节的用词）。补全（D1、D2）读这一个函数；补全由类型层给这些等式，不经 reasoner 的 `Declared` 钩子。
  simp 规则先化（D6）与块在自己身上导入的预检（D7）用的是同一组等式，但按项去查：一个子项是不是节点或映射的叶子、它的等式是什么，由 selector simproc 用的那两个查找（节点的等式、叶子的值）当场给出，
  类型层导出 `has_node_leaf_redex`（便宜的预检）与 `node_leaf_conv`（照这些等式自底向上改写）。
- D6：simp 规则进 simpset 之前，先把每条左边的头的参数照这些等式化成下层的写法，与目标被 simp 化过之后的写法对得上。
  只装在系统的 simpset 里，不进 selector Simpset（`clear_simpset` 不留它）；始终打开，不设开关。
  证明里带假设的 fact 那一支，两样都过才收：变异测试；带 1、5、20 条本地前提的 simp 调用（有、没有要先化的项各一组）时间在原来的 ×1.05 以内。
  收了的话，它是每次使用都付的代价（每次 simp 调用、每条前提），量到的数交作者签。
  照 concept B1 的原型（`concept_B_prototype/port/nodeeq2`）做，并照 concept A1 2026-12-11 对它的审查改五处：预检与每一步用同一个判断；左边化成右边时退回原样那一条在注释里说明理由；
  `node_leaf_conv` 的注释说理由（`rewr_conv` 重新匹配左边），不讲排错的经过；包里不留变异用的开关；拼写照 Isabelle 写 normalize。另加一项测试：先 `[simp]` 再 `[simp del]` 一条要先化的规则，删得掉。
- 以后（D3、D4）：实例的来源等式与 selector 在实例上的值，按那份计划第 5 节的门槛与 concept E 的对照检查，由类型层按需给出。
- 第 1 步（与 concept B1），D1、D2 默认打开之前量一处：一个合成的例子，header 的 `where` 映射很宽、叶子的头是 `carrier` 这类常见常量，
  量每定义一个 concept 花在"映射的叶子没对上的候选"上的时间；超过约 100 ms，就先经一张 net 找出现处再匹配。
- 第 4 步，D3 打开之前：intro table 同一个键下面再加一层索引，归 concept A1。复用 `Item_Net`（reasoner 的 extraction rule 与查表已经这样用）；
  它要交回每一条与目标的结构项合一得上的条目，目标带 schematic 变量时也一样；`in_rule_order` 照旧排它交回的这些。
  验收：合成的例子里，在一个视图上有来源的实例从 10 个增加到 1000 个时，同一个键下一个目标的时间在 ×1.1 左右以内。
- 以上三处照完成计划的方案评审（`concept_completion_plan_review_2026-12-12/judge.md`）写。
- 节点的等式带来的功能代价，在那份计划第 6 节签了。分工与先后见它第 4 节：第 0 至 2 步、第 4 步由 concept A1 与 concept B1 做。

## 8. selector Simpset

机制不变，除了缓存的记账（下一段）：selector Simpset 是一个有步数上限的单位，起始只有让每个参数都能被改写的同余规则；合成的等式经弱引用缓存；用户不能给合成的等式起名字；
带条件的等式分两步尽力消条件；只有 selector Simpset 的运行计入上限；到达上限时的两行 trace 与"不出声"的规矩。这些都照旧计划 3.7 与它的开头各条【旧计划 0.1 第 54、62、63、67、71 项；作者 2026-11-23、2026-11-24 的各条】。
- **起始的同余规则是包加载时已有的那些**（Main 的、让每个参数都被改写的；`concept_type.ML` 的 `Selector_Simpset.empty`）。库在这之后为自己的常量声明的 `[cong]` 规则到不了 selector Simpset
  【已定，作者 2026-12-04 14:04:40 UTC 对 concept B2：「第二点我觉得可接受」；"第二点"是 concept B2 报给他的这一条，concept A1 核过转录】。
- **缓存不再记步数，也没有"正在证的等式"的名单**【作者 2026-12-02 12:17:57 UTC：「你可以自决，但必须 run an Opus agent 验证，你必须能至少说服这个 agent」；concept A1 定；那个 agent 的结论是"被说服，附条件"，条件是本段的写法、注释与各处文字跟着改】。
  缓存只存一种等式："selector 读一个结构得到什么"（`stored_value`），缓存就收在这一个函数里。
  它由 `value_equation` 造，造的时候用的是只由 theory 做出的 context（`Proof_Context.init_global`），里面没有调用处的任何计数器；
  所以一条等式是现造的还是取现成的，外面的上限数到的步数相同。这一点由做法保证，不靠记账。
  `value_equation` 只做代入与传递，不走 simplifier，不起搜索（那个 agent 读到底核过；实测十三个测试 theory 里填了 51 条、命中 62 次，没有一条数到步数）。
  旧设计里要记账，是因为那时填缓存的证明（`whole`、`commuting`）自己会运行 selector Simpset；这两种证明没有了。
  什么时候要把记账与名单加回来：填缓存的证明要走的步数该受调用处的上限管，或者它能起搜索（那就可能绕回来要同一个键）；加回来时连同测得出它的测试。
  按名字拿的等式右边再化简（下一条）是在 `named_equation` 里做的，不经 `value_equation`，所以不碰这一条。
- **按名字拿的等式（attribute `concept_selector`，也就是 Sledgehammer 的 trigger 交出的名字）右边再由 selector Simpset 化简**，不另外假设什么，前提照留；
  所以要化简几步才读到值的字段也是一条等式：`monoid.carrier (m.of ?G ?H) = ?H`，不是只到 `monoid.carrier (group.monoid (group.sub ?G ?H))`
  【作者 2026-12-10 13:24:00 UTC「批准」；写法、理由与没有采用的做法在 A 区声明计划 3.5 第 2 种写法】。
- **缓存也记"这个键没有值"**【concept A1 定，2026-12-02；concept E 量出来的，我在本机重量过】。
  本质：selector 读一个结构，读得出值时缓存存那条等式；读不出值时（如 `monoid.mult (group.monoid G)`，`G` 是变量）原来什么都不存，每次都把整条路重走一遍再发现没有值。现在把"没有"也存下。
  量到的（一次查找，本机，取 2000 次的平均）：有值的 14 到 19 微秒；没有值的原来 75 到 188 微秒，存下之后 5 到 12 微秒。视图上的这种项正是用户的 simp 最常碰到的范式。
  存的是"在哪个 theory 里查过没有"；一条记录（等式或"没有"）对包含那个 theory 的每个 theory 都有效。
  理由：给得出值的只有键里各个常量的定义（实例的、视图的），它们随常量一起进 theory，之后不变；一个不是实例的常量在键里已被换成变量，所以它日后在别处成了实例也是另一个键。
  两种记录包在同一个弱引用里（`datatype cached = Value of thm | No_Value of Context.theory_id`），生死与清理的办法相同，没有另开一张表。
- **缓存留着**【concept A1 定，2026-12-10 量过；整个去掉是验证缓存记账那一条的 agent 提的】。
  不用缓存、每次在项本身上现做等式（`value_equation`，不找 home theory）时，各测试给出的结果相同（九个会话全过，测试写出的文件除路径与流水号外逐字相同）。
  量到的是一次 `selector_conv` 的时间（同一进程里两种做法轮流，各 200 次一批，15 轮取中位数）。selector 读实例的那几种，有缓存 7 到 29 微秒，没有缓存 20 到 80 微秒，慢 2.2 到 3.1 倍：
  `monoid.carrier (group.monoid int.group)` 13 对 41，`monoid.carrier (m.of G H)` 29 对 80，变量上读不出值的 `monoid.mult (group.monoid G)` 7 对 20。
  视图由来源或节点的等式改写的项、骨架是变量的项，两种做法时间相同（那里不查缓存）。
  九个测试会话的总时间看不出差别（有缓存 2:11、2:17、2:11，没有 2:10、2:12、2:17）：测试里这样的读取不够多。用户的 simp 最常碰到的正是这种读取，所以留着。
ML 层的用户照旧可以经 `map_selector_simpset` 往里加规则。`concept_condition`、`making_form`、条目带着自己的前提定 selector-normalized form，都保留。

里面有的（设计 2.8）：

1. selector 作用在实例上等于给的值。
2. 被 header 的 `where` 映射的叶子朝子 concept 的写法改写；节点的等式（第 7 节）。
3. 实例的视图，节点有来源时，等于来源（6.4、6.5）。**这一项同时装在系统的 simpset 里**【作者 2026-11-30 02:24:52 UTC】：导入的副本必须是用户的 simp 化出来的那种形式，两边要一致。
4. `concept (C.P t) = concept t`，朝右改写。今天对截断做这件事的是 `predicate_proc`（T:1976-1981）；现在是每个 major 链视图的一条规则，声明 concept 时加进去。
   与 `predicate_proc` 一样同时在系统的 simpset 里：用户的 simp 照旧把 `concept (group.monoid G)` 化成 `concept G`。
5. 各实例的 `rewrites` 等式（C 区还没有实现）【参数化简之后才存、印，family 的两个成员不能给 parent 的同一个常量两种范式：作者 2026-12-12 08:58:21 UTC 在 B3 的会话里签收】。存下之前只把左边头上那个常量的各个参数用有上限的 `selector_conv` 化一遍，用的 selector Simpset 是加进本实例自己的 `rewrites` 等式之前的那个【设计 2.8、5.12】。

里面没有的：截断的合并与恒等两条；统一规则 `C (P.truncate t) ⟷ C t`（它的位置由 intro table 里视图的规则接替）；truncate congruence rule；"more 相等按层拆开"；来源与实例同类型时的 `X = s`。

旧计划 0.1 第 68 项说 selector Simpset 里的规则只能带 `concept _` 条件（作者 2026-11-17）。第 5 项的 `rewrites` 等式带用户写的前提（作者 2026-11-22 15:17 对 concept E 定的），是后来的决定；类型层自己放进去的等式仍只带 `concept _` 条件。

## 9. 键，相等，读取与打印

- **键**：照结构项自己的头读，不去掉视图；一个视图上的所有目标共用视图常量这一个键。family 的成员按自己的常量定键，不再给 family 的名字【设计 2.3；后一句 concept A1 定，作者 2026-12-02 05:16:46 UTC「交给你自决」】。
  这样读键不用类型层的任何数据，所以类型层不再有 `key_of` 这个函数：B 区的 reasoner 自己从项的头读（它的 `key_of`），类型层的那一个没有调用者，已删。
- **`C.equality`**【设计 1.8、2.4；作者 2026-11-30 02:41:25、02:49:49 UTC】：沿用 2026-11-17 批的形状，去掉 `more`。前提逐个列 major 链上每个带名字的字段、每个带 qualifier 的视图整体：
  `group x ⟹ group y ⟹ monoid.carrier x = monoid.carrier y ⟹ monoid.mult x = monoid.mult y ⟹ monoid.one x = monoid.one y ⟹ group.inv x = group.inv y ⟹ x = y`
  （项里是 `monoid.carrier (group.monoid x)`，视图打印时隐藏）。每个拥有类型的 concept 一条，`[intro?]` 由包挂。
  类型层交给包的是以 `concept ?x`、`concept ?y` 为前两个前提的那一条，包换成 `C ?x`、`C ?y`（今天 `concept_package.ML:490` 的做法）。
  证明里用"major parent 的部分整个作一个前提"的形式作中间步骤，它不交给用户。
- **coercion**：major parent 的视图由类型层在 `declare` 里登记成 Isabelle 的 coercion（`Subtyping.add_coercion`）；`Concept.thy` 不打开 `coercion_enabled`【设计 5.4；作者 2026-11-30 08:16:12 UTC】。
  第一版就登记，不等会话 coercion 修好 Isabelle 的 coercion 机制【作者 2026-12-02 12:31:46 UTC 在 concept D 的会话里「第一版就登记」；`contrib/coercion/ai-artifacts/COERCION_PLAN.md` 第 1 节第 7 条】。代码里这一步做成 `declare` 里可以单独关掉的一行。
- **读取与打印**：读取时沿 major 链插入视图、打印时隐藏视图，是 D 区的事；类型层只给第 5 节的查询。类型照本名打印，今天的类型打印规则（`Printed`、`register_printed`、按模式找最合适的名字）整个去掉。
- **header 的读取上下文**（`header_context`）：`\<S>` 的类型是 concept 自己的类型；继承来的字段名代表经 major 链视图读出来的项（`monoid.carrier (group.monoid \<S>)`）。
- **代码生成**照旧只做两步，不做 `equal`，不做 quickcheck 的生成器；带参数的实例没有 code equation【旧计划 0.1 第 13、36 项】。constructor 是 code datatype 的构造子；每个类型上 `concept` 的定义是它的 code equation。

## 10. 接口 `CONCEPT_TYPE`

今天的签名有 68 项。名字是维护者定的【旧计划 0.1 第 38 项】；`the_info`、`info` 是作者定的名字，留着【第 5 项】。

**去掉的（11 项）**：`truncate_eq`、`super_param`、`linked_keys`、`mk_truncate`、`dest_truncation`、`below_truncations`、`add_derived_congs`、`truncate_cong`、`add_truncate_cong`、`derive_truncate_cong`、类型 `cong_rule`。
`source_kind` 随 6.3 去掉。`declare_base` 随 2.3 去掉。

**名字留着、意思或类型变了的**：

| 项 | 变成什么 |
|---|---|
| `view` | `qualifier` 可有可无；major parent 的视图在里面，没有 qualifier（第 5 节） |
| `info` | 去掉 `more`；`scheme` 是 concept 自己的类型；`owner` 不变 |
| `source` | 去掉 `kind`；`layer` 换成节点的路径（一串视图常量，6.3）；`fields` 换成 6.4 的等式要的东西（6.3） |
| `instance` | `source` 变成来源的表（6.3）；`name`、`concept`、`family` 不变 |
| `covering`、`own_layer`、`covered_layer` | "层"读作 major 链上的节点 |
| `item` | `View` 里去掉 `more`（row variable） |
| `item_types` | 不再有视图的 more 类型 |
| `base_name` | 指谓词 `concept`，现在是 class `concept` 的操作 |
| `equality` | 第 9 节的形状 |
| `key_of` | 删去（第 9 节"键"一条） |
| `dest_scheme_type` | 变成"这个类型构造子归哪个 concept，连同类型参数"（第 5 节的查询），名字随之改（`96e1a22` 起文件外没有用它的） |
| `concept_holds` | 在 major 链视图下面看（第 5 节第 3 样） |
| `dest_view` | 也认 major parent 的视图（第 5 节末）；`96e1a22` 起文件外没有用它的 |
| `selector_equation` | 截断那边的调用者没有了；留给 attribute `concept_selector` 与 Sledgehammer 的 trigger |
| `source_equation` | 交回 6.4 的等式 |
| `add_implication` | 判断蕴含是不是来源的时，拿参数与来源去掉头上 major 链视图之后的项比（第 5 节第 2 样）；来源的条件写在来源头上的视图下面（6.4） |
| `declare` | 第 2、3 节；登记 coercion（第 9 节） |
| `header_context` | 第 9 节 |
| `define_instance` | 第 6 节；没有 `more` 的子句。`where` 的参数是 `wheres`：`Clauses`（原来的子句列表，路径只有 `others` 一段的那一条就是 `others = t`，`= t` 由命令转成它）或 `Named`（一列（名字与位置，项））；`名字: "t"` 在 family 之外另记一种来源（`CONCEPT_INSTANCE_WHERE_PLAN.md` 第 3 节第 2 项）。交回 `{instance, term} * theory`：`term` 是这条声明在它的参数上代表的结构，带类型——定义了常量时是新常量作用在参数上；不定义常量时是被沿用的那个成员，作用在它接收的参数上，并套上到这个 concept 的节点的类型的视图 |

**新添的**（括号里是代码里的名字）：
- 第 5 节的函数三样（`views_to`、`below_major_views`、`concept_below_views`），与连同视图常量一起交回的 `strip_major_views: theory -> term -> string list * term`（`concept_package.ML` 认 `Edge` 分量时用它，不另写一遍）；
- 查询：一个类型归哪个 concept（`owner_of_type`）、一个 concept 的类型构造子（`type_constructor`）、一个常量是哪个 concept 的 major parent 的视图（`major_view`）、是哪个 concept 声明的视图（`view_concept`）；把一串视图常量作用在一个结构上（`apply_views`）；
- 给写了 `名字: "t"` 的实例（family 内外）交回 `concept X ⟹ concept (V t) ⟹ X = V t` 的入口（`whole_equation`，6.4）；
- 读 `rewrites` 时给证明上下文加上实例将要交的蕴含的入口（`assume_implications`，6.4 末条）；
- 一个视图常量下面有没有节点的等式（`has_node_equation: theory -> string -> bool`；读视图条目里的 `nodes`，不取定理）。写了，测试过（`Node_Test`、`Instance_Test`）。
  原是给激活的闸的第二个条件用的【B 区 reasoner 计划的方案评审 2026-12-02 的裁定 3.1；名字与 concept B1 2026-12-02 定】；
  那一条 2026-12-05 由预测取代（`contrib/concept` `9a279bc`），E 区计划也不再问它，今天文件外只有测试调它。
- 一条 `where` 子句的路径所期望的类型（`clause_type: theory -> parent -> (string * Position.T) list -> typ`，`D` 的类型参数可以还是推断参数）。写了，测试过（`Instance_Test`）。
  实例命令读各条子句的右边时拿它作约束（C 区计划 5.1）。路径落在叶子上是叶子的类型，落在节点上是那个节点的 concept 的类型；
  路径什么都没指到、是 `others`、或指到一个不归这个节点给的叶子时交回 `dummyT`（不加约束），这些情形由定义实例的入口照已批的文案报错。
- 从 `others = t`（与 `= t`）推断 `D` 的类型参数（`others_types: theory -> parent -> typ -> (typ * typ) list`）【concept C 2026-12-02 要的，形状与它定】。写了，测试过（`Instance_Test`）。
  `concept_instance zadd: comm_group = int_add.group` 里 `D` 的类型参数只能从 `t` 知道，`clause_type` 对 `others` 这条路径给不出一个类型。
  给 `D`（不知道的类型参数传新的 schematic 类型变量）与 `t` 的类型 `T`：`D` 的每个在 `t` 里按同一条路径找得到的叶子给一对（`D` 的那个叶子在这些类型参数下的类型，从类型 `T` 的值读出的那个叶子的类型）。
  找叶子用的就是定义实例时 `others = t` 用的那一个函数（`same_paths`），所以 `t` 在 `D` 的 major 链上面、下面，或两个 concept 只是有相同的字段路径，都是同一种情形。
  命令把各对与别的子句的约束一起合一；合一不了的一对略过，由 `define_instance` 照已批的那一句报类型错误。`T` 不是 concept 的类型时是空表。
- 给实例命令的两样【concept C 2026-12-02 要的，形状与它定】。写了，测试过（`Family_Test`）：
  - 一个 concept 的 major 链上拥有类型的各个 concept，从它自己往根数（`layers_of: theory -> parent -> string list`，原来只在文件里用）。
  - 一个实例的参数交到它的 family 的某个成员手上时是什么样子（`passed_to: theory -> string -> term list -> term list`，成员按它的常量给）：
    成员的那个参数是 concept 的类型时，是实例的参数套上到那个类型的视图，否则是参数自己。例：`sub.monoid` 的参数是幺半群，实例的参数 `G` 是群，交过去的是 `group.monoid G`。
    成员的参数个数与实例的不同时原样交回（类型对不上，由 `define_instance` 报错）。`define_instance` 自己也调它。
    命令做类型推断要的不带类型的项是"`covered_layer` 给的成员常量作用在 `passed_to` 给的各项上"，所以没有另添"连成员一起挑出来"的函数。
- family 的成员名字的表（6.2）：类型 `member`（`head` 是 `Own` 或 `Continued`）、`member_name`、`add_member`、`get_member`、`members`。写了，测试过（`Member_Table_Test`），已提交，`9fa8d15`。
- 定理"存的时候去掉 theory、用的时候再取"的抽象类型 `stored`（`store`、`stored_in`）：`concept_package.ML` 的三张表用它，与类型层自己的记录同一种存法。
- selector Simpset 的 solver 是 `HOL_basic_ss` 的那两个，不是加载这个文件的 theory 的：后者里有线性算术，会把条件与事实顺手证掉
  （concept C 2026-12-02 实测：`concept_instance zint: monoid …` 的结合律与两条单位律在阶段一被算术证没了）。mksimps、subgoaler、同余规则照旧。
  测试：`selector_simp_tac` 留下 `x < y ⟹ x ≤ y`，theory 的 simpset 证得出它；去掉这一改动的副本上这条测试失败（`mut_solver.log`）。

**不变的（34 项）**：`parent`、`fixing`、`closing_simpset`；`get_info`、`the_info`、`get_instance`、`instances`；`instantiation`、`certify`、`fix_schematics_except`、`fix_schematics`、`fixing`；
`making_form`、`replaced_simpset`、`contextual_simpset`、`trace`、`restoring`、`with_restoring`；`selector_rewrite`、`selector_conv`、`selector_simp_tac`、`selector_simplify`、`map_selector_simpset`、`may_rewrite`；
`closing_simpset`、`selector_simp_step_limit`、`condition_solver_step_limit`、`put_closing_simpset`、`closing_rewrite`；`holds`、`plural`、`commas_and`；`extra_type_variables`、`substitute`。
新添两项。`selector_full_conv`：与 `selector_conv` 相同，但命题的前提也化简（不把前提当作已知）；搜索把条件读给用户时用它（搜索计划 4.11）。
`is_field: theory -> string -> bool`：一个常量是不是取结构的一个叶子的 selector（有名字的叶子与匿名叶子的 selector；`Kinds` 里的一次查表；concept B1 2026-12-03 为 `[concept_extraction]` 声明的检查要的）。是不是视图由 `view_concept` 答。
`selector_simplify` 多一个参数（2026-12-05 应 concept E 之请，实现层面，concept A1 定）：`Proof.context -> simpset -> thm -> thm option`，这个 simpset 只在这一次调用里并进 selector Simpset（`merge_ss`，它在后），别处不受影响；不并东西时给 `Simplifier.empty_ss`。
E 区做副本时用它并进 `concept_import_simp` 的规则（E 区计划 5.3"做副本时多用的化简规则"）。已提交，`contrib/concept` `7a615fe`。
再添一项，与 concept E 商定（2026-12-05，E 区计划方案评审的 C2、C8；作者 2026-12-05 准写进本计划；已提交，`7a615fe`）：
- `selector_simpset_init: simpset`：selector Simpset 的初值（加载时的 context 上 `clear_simpset`，加 HOL_basic_ss 的两个 solver，加改写每个参数的那几条 cong），`Selector_Simpset` 的 `empty` 改用它。
  E 区那张 `concept_import_simp` 的初值就是它：`merge_ss` 取两边 solver、cong、simproc 的并，初值相同，合并才只多出改写规则。
导入不做 case 分解【作者 2026-12-12 03:48:09 UTC 在 concept E 的会话里选方案一；E 区计划 5.3】，所以没有给导入打开模式值、放下 case 标记的入口（原先商定的 `with_pattern_values` 不做）。
用模式写的字段值，副本与用户的 simp 一样，都只靠 selector simproc 不给出（作者 2026-11-10 收窄，C 区文件 5.2）。
又添一项，导入要跳过"别的结构给出的节点"上的行（E 区计划 5.3"副本怎样做"；concept E、concept C、concept A1 2026-12-06 商定由类型层一处给出，C 不另建表）：
- `provided_nodes: theory -> string -> {views: string list, concept: string} list`：一个结构里由别的结构给出的节点，各带从结构到节点的视图常量（先作用的在头上）与拥有节点类型的 concept。
  - 带 qualifier 的视图的常量：header 整个给出的节点，就是有 node equation 的那些，路径是 selector Simpset 给节点的名字（视图条目存的 `nodes`）。
  - 实例的名字：定义取的那一句只沿 major 链走的子句给出的节点，路径照子句写的。几句值相同时取沿 major 链走的步数最少的那句（走到的 concept 离节点自己的 concept 最近，它管的节点最多），与书写的先后无关；步数相同时取先写的（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 3 节第 3 条；原来是"路径最短的那一句"）。命令留下了它；存下的来源为此多一个字段 `by_super`。
  - 别的都不列：family 成员接着的节点、`others = t` 认出的节点、named 子句给的整个实例、视图整个由现成实例给出的、由 node equation 推出来的来源；没有自己常量的成员也没有。
    多列会让导入丢行，少列只多出重复的副本。
  - 短评审 `concept_provided_nodes_review_2026-12-06/`。它查出：照 E 起初说的"以列出的路径为前缀的行一律排除"，带自己视图的 refinement（`cring` 的 `cm`）上会丢行。
    concept E 2026-12-06 答：那句是它说错了，与 E 区计划 5.3 原文不合；照原文，节点处只排除节点 concept 及其祖先的行，节点以下只排除节点 concept 声明的视图或实例上的行。不用作者定。

又添四项，给激活的闸（B 区 reasoner 计划第 7 节；concept A1 写的，已提交，`contrib/concept` `9a279bc`，2026-12-05）：
- 原来要的问法是"selector Simpset 里哪些头属于'不是节点的等式、不是 selector 或视图的 simproc、左边没有实例常量'的等式"；闸修过之后问的是下面几样，比原来的问法细，原来那一问不再有人要。
- 四样读同一张表（`selector_heads`，不导出）：selector Simpset 里每条改写规则、simproc、同余规则的左边头上的常量，连同它在那里的类型与来处
  （改写规则，带不带前提；那个常量自己的 selector simproc；别的 procedure；同余规则，化简一边时假设不假设另一边）；
  另外每个不是 selector simproc 的左边里的常量，按头常量放（concept B2 的闸复审 G-1 要的，`concept_B_code_review_2026-12-05i/ruling.md`）。某个左边头上不是常量时没有表，各样都答"可能"。
- 这张表是从 selector Simpset 本身读出来的，每个 selector Simpset 在第一次被问时做一次；所以 ML 用户经 `map_selector_simpset` 加的规则同样看得到，不用另走一个入口。
  哪个 simproc 是 selector simproc，由加它的入口记下（`map_selector_simpset_own`，只有类型层自己用）；经 `map_selector_simpset` 加进来的 simproc 都算作别的 procedure。
- `may_rewrite_at_head: Proof.context -> term -> bool`：有没有哪一条在项的头上改写它（参数照现在的样子）。闸的预测用它。
  头是视图时照 selector simproc 自己的查找答（实例在这里有没有来源、有没有节点的等式），不看 simproc 登记在哪；头是有名字的叶子的 selector 时一律答"可能"。
- `may_depend_on_context: Proof.context -> term -> bool`：selector Simpset 把项化成什么会不会随上下文变。
  答"会"的：项里有带来源的实例（来源的等式带前提）；项里有常量在带前提的改写规则、别的 procedure、会假设的同余规则的左边头上。
- `other_rule_within: Proof.context -> (string * typ) list -> bool`：selector simproc 以外，有没有哪一条的左边的常量全在给的常量里（类型是那里的实例）。快的那一步拿列表与结构项里的常量问它。
- `skeleton_is_variable: theory -> term -> bool`：结构项的骨架是不是变量（既不是作用在全部参数上的实例，也不是作用在一个结构上的视图）。
- 测试：`Gate_Heads_Test`（`8f74f86`），连同从外面加进去的三种：带前提的规则、头上是视图的规则、不是 selector simproc 的 procedure。
- E 区导入前的预检（E 区计划 5.3，候选，第一版不做）若做，问的是同一类问题；它要在有名字的叶子上也答得准时，再在类型层加。

另与 concept D 商定的一条约束（不是新添的函数）：类型层造的常量（字段的 accessor、视图，以及 D 区方案 `CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 的合成名，即一串 major 链的视图的合成名）
一律在必选的 qualifier 之下，裸短名够不着（今天 `Sign.qualified_path true`）。
D 区的名字退路靠这一点（作者 2026-12-05 批，D 区文件 6.1"名字类 trigger"后果第 3 条；这条前提是那里的第 5 条）；concept D 与 concept A1 商定以后保持。

别的文件跟着改的地方：
- `concept_reasoner.ML`（concept B1；`96e1a22`）：调 `truncate_eq`、`mk_truncate`、`dest_truncation`、`below_truncations`、`super_param`、`linked_keys` 的地方，与调包的 `truncation_equation` 的地方（`:175`、`:624`、`:646`）；
  `concept_holds`、`header_context` 的调用处随上面那张表，键它自己从项的头读；`add_view_entries` 与 `declare_activation`（第 5 节）；`match_rule` 靠截断转换的一支整个删去。
- `concept_package.ML`（A 区声明计划）：`dest_written` 里认 `_scheme` 的一支；`View.more` 的填法（`:155`）；拥有类型的 concept 的 major parent 那条合取的种类从 `Major` 改成 `View`（第 5 节）；谓词的定义；`C.equality`；
  随去掉的各项一起没有的：调 `add_derived_congs`（`:440`）、`mk_truncate`（`:448`）的地方，与它自己定义的 `truncation_equation`（`:344-345`）；字段名的检查只留 `equality` 一种（第 3 节）。
- `concept_instance.ML`（concept C）：今天只读 `instance` 的 `name`、`concept`、`family` 与 `instances`、`get_info`、`the_info`，这些不变；
  新的命令另要 `define_instance` 的两种参数与认出的来源（6.3）、`source_equation`、`名字: "t"` 的等式（6.4）与读 `rewrites` 时的那一步（6.4 末条）。
- `concept_fact.ML`（concept B1）：selector Simpset 里证 `concept _` 条件的 `concept_condition` 由 simproc 改成 selector Simpset 的一个不安全 solver，经 `map_selector_simpset` 加进去，simproc 去掉
  【作者 2026-12-03 05:44:26 UTC 在 concept B2 的会话里，对"concept_condition 用 simproc 还是 solver"：「我跟 B1 都倾向于 solver」；concept A1 在转录里核过】。用户 simpset 里的 simproc `concept_fact` 照旧。
  随之要知道的：站在一个被 selector Simpset 整个改写的命题里面的 `concept t`（`selector_full_conv`、`selector_simplify`、`selector_conv` 作用在公式上）不再被改写成 `True`，只有等式的条件被关掉。
  类型层与搜索里没有依赖前一种行为的调用：concept B1 的文件换过来之后（用户 simpset 里的 `concept_fact` 也成了 solver，作者 2026-12-03 09:37:47 UTC），两个会话各 13 个理论通过，期望没有因此改动。
- 2026-12-03 接口上添的与去的（代码在 `ai-artifacts/concept_A_prototype/noext_work/`，同样的文件在 `noext_search/`）：
  - `Concept_Type`：导出 `value_type: theory -> parent -> typ`；新增 `part_type: theory -> string -> parent -> typ option`（一个 concept 在类型参数处、它 major 链上某一层的结构的类型；不在链上给 `NONE`）；
    `exception STOP` 与 `structure Goal_Count: BOUNDED_COUNT` 改在这里声明（concept B1 的 reasoner 要在搜索加载之前读这个计数器），搜索文件引用它们。
  - `Concept_Package`：`bad_syntax: string -> string list -> Position.T -> string` 与 `cut_with`（语法报错文案的通用版，`concept` 自己的文案不变）；`check_assumption_names`（假设重名的检查）；`name_used_twice` 不再导出；
    `datatype place = In_Concept of string | In_Instance of string | Outside`、`place_of`、`in_instance`（一个上下文落在 concept 的块里、实例的上下文里、还是都不是；`block_of` 的类型与含义不变，改成读这一个槽）。
  - Pure 里 `Bounded_Count` 的 `uncounted` 没有了（作者 2026-12-03 10:19:54 UTC 批准重建，concept B1 做，concept 树 `5109447`）：`closing_rewrite` 改用 `Simp_Steps.limited_alone`。

## 11. 没有了的东西

设计点名撤掉的（1.2）：用户可见的 `C.truncate`、`C.more`、`C_scheme`、`C.extension`；attribute `truncate_cong`；统一规则；视图的 row variable；实例里的 `more = …`；`CONCEPT_TRUNCATE_CONG_PLAN.md` 整份。

代码里随之整段去掉的（约 1400 行，清点的估计，没有逐行核）：
- 截断：存着什么（T:1657-1807）与由它推出的（T:1809-1982），除通用的匹配函数；
- truncate congruence rule 与它的 attribute（T:1984-2220、T:2580-2661）；
- more 按层拆开（T:2222-2247）；
- "两个截断相等"（T:2750-3245），除固定 schematic 变量的那几个工具（`fix_schematics_except`、`fix_schematics`、`fixing`）；
- `C_scheme` 的打印与类型打印规则；`Links`、`linked_keys`、`super_param`；base 那一层（T:3539-3555）；
- 留下来的函数里的 more 槽：`add_layer` 里的 more、split、truncate，`define_instance` 里 `more` 的子句与相连的键，`read` 里读 more 槽的部分。

数据里去掉的：`Links`、`Printed`、`Laws`、`Congs`、`Splits`；记录里只为 extension 与截断存在的字段（`entry.more`、`view_entry.more`、`instance_entry.more`，层的 `more_conv`、`split`、`truncate`、`truncate_def`）。

**作者以前的决定里，说的是这些被撤掉的东西的，随对象一起作废**（设计撤的是对象，没有逐条点名；列在这里备查）：
- 每一层的类型叫 `C.extension`；裸的 `'a C` 怎样读（旧计划 0.1 第 4、8、45 项）。
- 以 `_scheme` 结尾的名字保留、major parent 不许写 `_scheme` 的全名，与它们的文案（第 6、7 项，第 15 项的一部分，第 80 项 (a) 的一半；2026-11-11、11-12、11-21）。
  这条检查由 `C_scheme` 推出（旧计划 3.4「`C_scheme`【已定】：普通类型缩写。因此 concept 名不许以 `_scheme` 结尾」），随 `C_scheme` 作废（设计第 1 节第 2 项，作者确认）。
- 类型缩写读成 `('a, unit) C_scheme`、TAT 的 `{concept, extension}`（第 78 项里讲读法的部分；2026-11-21）。
- 类型按模式打印（第 76、77 项 (3)、79 项 (c)；2026-11-18、11-19、11-21）。
- row variable 的各条（第 79 项 (a)；`('a,'b) hom` 不合法；2026-11-19、11-21）。
- `truncate` 的各条：解析不到、只有前缀写法、保留名、与体内名字相撞的报错（第 9、18 项，第 75 项讲 `truncate` 的部分，第 79 项 (e)；2026-11-11 至 11-23）。
- `more` 的各条：`C.more` 的 accessor 定理与它的 `[simp]`、`_def`、点号字段 `more`、整个视图由带非平凡 more 的项给出时逐字段的等式、体内实例沿用宿主的 more 槽、selector simproc 读存在 more 槽里的叶子、不查实例传来的 more 类型、不出"截断是满射"的 lemma（第 11、17、28、61、85 项，第 79 项 (h)，第 80 项 (b)、(f)）。
- 截断之下的字段等式由 simproc 合成（第 44 项）；`concept _` 的 simproc 去掉 `truncate`（第 65 项）；内部名字 `mk_extension`、`extension`、`scheme`、`truncate_conv`（第 16 项的一部分）。
- base concept 的各条：`'e concept_scheme`、目标是 `concept` 的实例（第 47、52 项），第 50 项里讲 base 的 parent 规则没有名字的一句。
- 旧计划 3.13（两个截断相等）、3.14（more 相等按层拆开）里的各条，`truncate_eq` 经 truncate congruence 伸进参数（第 83、84 项），3.15 里靠 more 槽或 truncate congruence rule 的两条（2026-11-21 至 11-24）。
- truncate congruence rule 计划的各条。其中三条说的道理不只管截断，照旧有效：不为每条规则绑名字、用一张按常量与位置定键的表（2026-11-19）；替换与合并不随导入的次序变（2026-11-22 06:31）；形状不对的报错怎样拟（2026-11-21 06:17）。

## 12. 旧计划各节的去向

| 旧计划 | 去向 |
|---|---|
| 0.1 作者已定的 | 逐项：下面单列 |
| 0.2、0.3、4、5、7、8、10 | 是当时的探针、耗时、比较、里程碑与评审记录，不接替 |
| 1 术语 | 本文件第 0 节；"层"读作 major 链上的节点 |
| 2 concept 需要这一层提供什么 | 本文件第 1 节 |
| 3.1 包的定位与边界 | 边界（0.1 第 23、24、26 项）照旧有效；"本包做的"清单里第 2、3、4、6、7、10、11 项由本文件第 2 至 9 节接替或作废 |
| 3.2 入口一 `declare`，3.3 入口二 `define_instance` | 本文件第 2、3、6、10 节接替 |
| 3.4 类型 | 本文件第 2 节接替 |
| 3.5 规范项与封死 | 封死照旧有效；规范项的形状由本文件第 3 节接替 |
| 3.6 叶子、访问项与排法 | 排法照旧有效；第一个分量见本文件 2.1 |
| 3.7 定理、证明方式与登记 | selector Simpset、缓存、trigger、有上限的单位照旧有效；截断的部分作废；缓存记下证明的步数、命中时补记的那一条不再有；本文件第 8 节 |
| 3.8 平坦化、路径与视图 | 路径与带 qualifier 的视图照旧有效；major parent 的视图见本文件第 3、5 节 |
| 3.9 实例 | 值怎样得到、比较与它们的文案照旧有效；来源与等式由本文件第 6 节接替 |
| 3.10 代码生成 | 照旧有效（本文件第 9 节末） |
| 3.11 检查与报错文案 | 下面单列 |
| 3.12 接口 | 本文件第 10 节接替 |
| 3.13、3.14 | 作废；固定 schematic 变量的工具留着 |
| 3.15 抽象层 | 原则与"每个 concept 一个 constructor"照旧有效；嵌套的次序见本文件第 3 节；靠 more 槽与 truncate congruence rule 的部分作废 |
| 6 测试 | 本文件第 14 节 |
| 文件头的各条（2026-11-23、11-24） | 有步数上限、只计 selector Simpset 的运行、到上限时的两行 trace、比较的三种结果与它们的文案照旧有效（本文件第 8 节、3.9 那一行）；上限的数后来改成配置项 `concept_selector_simp_step_limit`，默认 150（作者 2026-11-28 04:04:40、2026-11-29 10:33:12 UTC，C 区计划记着）；"缓存的每次填充是一个受限的单元、命中时补记步数"不再有（第 8 节）；其余是当时的记录，不接替 |
| 9 未定问题 | 第 1 至 15、20 条在旧计划里已了结；第 16 至 18 条是当时 unary concept 会话的事；第 19 条不属于类型层，留在旧计划里 |

**0.1 的各项**（照清点逐项对过；清点是 agent 做的，本文件的评审要再核这张单子）：
- 不受影响、照旧有效：第 1、2、3、10、12、13、14、20、21、22、23、26、27、29、30、31、32、34、36、37、38、39、41、53、56、62、63、67、69、70、71、72、73、74 项，第 79 项 (d)、(g)，第 80 项 (e)。
  第 70 项里的"scheme 类型"读作 concept 自己的类型。第 19、35 项在旧计划里已被它的 3.15 接替。
- 一部分照旧有效，另一部分随对象作废或由本文件接替：
  - 第 5 项：`the_info`、`info` 两个名字留着；`C_scheme`、`C.more` 作废。
  - 第 9、16、17 项：`Abs`、`Rep` 与带名字的叶子的 `_def` 解析不到，照旧；讲 `truncate`、`more`、extension 的部分作废。
  - 第 11、61 项：带名字的叶子的 accessor 定理不挂 `[simp]`，照旧；`C.more` 的部分作废。
  - 第 15、46 项：文案，见下面"3.11 的文案"。
  - 第 24 项：包的边界照旧，另添 major parent 的视图与 coercion 的登记（第 9 节）。
  - 第 25、33 项：见 2.2。
  - 第 43、59 项：`super` 的意思不变（2026-12-09 起写成 major 链上的名字，第 5 节"路径怎样走"）；"右边的类型是一个 extension"换成 6.2；"直接建在 base 上的 concept"读作"没有 major parent 的 concept"。
  - 第 48、49、50、51、58 项：见 2.3 与第 4 节；谓词 `concept` 不是点号字段、不是名字的键，照旧；讲 base 的 parent 规则的一句作废。
  - 第 54、60 项：selector simproc 现场合成，照旧；截断的一种作废；添节点的等式（第 7 节）。
  - 第 55 项：`C.equality` 每个拥有类型的 concept 一条，照旧；形状与 `[intro?]` 见第 9 节。
  - 第 57 项：文件少、结构大的原则照旧；`concept_type.ML` 里有什么随本文件。
  - 第 64、80 项 (c)、82 项：截断等式的条件的规矩，现在管视图等于来源的等式（6.4）。
  - 第 65、66 项：`concept_condition` 留着，带 qualifier 的视图的事实 `concept (C.q ?c)` 留着；去掉 `truncate` 的一步换成第 8 节第 4 项。
  - 第 40 项（本层不单独评审）：由本文件这次评审取代。
  - 第 42 项：作者针对当时那次工作给的授权，不延续到本文件。
  - 第 68 项：类型层自己放进 selector Simpset 的等式只带 `concept _` 条件，照旧；`rewrites` 等式带用户写的前提，是后来的决定（第 8 节末）。
  - 第 75 项：凡是走 simproc 的等式都要有对应的 fact trigger，照旧（第 7、8 节）；讲 `truncate` 的部分作废。
  - 第 78 项：concept 的设计里原则上不做取巧的检查、这类检查挪到 TAT，照旧；讲 `unit` 读法的部分作废。
  - 第 79 项 (b)：由设计 5.16 取代（6.2）。第 79 项 (f)、81 项：截断的 simproc 与 `truncate_eq` 作废；实例记着来源，照旧（6.3）。
  - 第 80 项 (a)：header 的 `+` 项按写出来的类型名认 concept，照旧；不许写 `_scheme` 全名的一半作废。第 80 项 (d)：见 6.2。
- 作废的：第 4、6、7、8、18、28、44、45、47、52、76、77、83、84、85 项，第 79 项 (a)、(c)、(e)、(h)，第 80 项 (b)、(f)。见第 11 节。
  第 18 项里"封死的定义放在 `extension` 这一段名字下面"：这一段是解析不到的内部名字，封死的定义、constructor 与没有名字的叶子的 accessor 都放在下面，
  代码里照今天的 `sealed_def` 与 `in_extension` 做，叫什么由维护者定；它不是用户可见的 `C.extension`。

**3.11 的文案**【作者 2026-12-02 06:56:52 UTC 对 concept A1：「> 用户可见的文字 ／ 全部交给你自决」。
下面各条里，"去掉的"各句随所说的东西没有了（6.1、第 11 节），"例子要换的"各句措辞不变、只是例子里的名字与印出的类型变了，都不用再批。
改了措辞、或把一句批过的话用到新情形上的有两处，都在 A 区声明计划 10.1（parent 类型那一句；块里常量重名那一句）：作者 2026-12-03 08:33:57 UTC 都批了（"> 两句还没批、但代码已经在印的 ／ 都批准"）】：
- 不受影响的各条照旧计划 3.11 的原文，本文件不重抄。
- 去掉的（说的东西没有了）：`Illegal concept name "ring_scheme": names ending with "_scheme" are reserved for the scheme types of concepts`；
  `Illegal concept name "foo": its scheme type needs the name "foo_scheme", but a type of that name already exists`；
  `Cannot assign the field "more"⌂ to int.group, a member of a family "int", because the field is determined by the further members in the family`；
  `No truncate congruence rule for …` 两条；`Not a truncate congruence rule: …` 一组。
- 用户可见文字里的 `field` 一律说 `component`（作者 2026-12-06，照 TAT；A 区声明计划第 10 节开头的用词规则）；旧计划 3.11 各句照此只换单词，header 里"给了两次"三句改成合成路径（A 区声明计划 10.2）。
- 例子要换的：`Illegal component name "more" in concept "foo": this name is reserved` 这一句照留，保留名现在是 `others` 与 `\<S>`（`others` 是作者 2026-11-22 07:06 定的；`\<S>` 是 header 与 block 里结构的名字，A 区声明计划 2.6；`super` 2026-12-09 起不再保留），例子里的 `more` 换成 `others`，与 A 区声明计划 10.1 相同。
  字段叫 major 链上一个 concept 的名字时不报这一句，不论字段的类型，报 A 区声明计划 10.1 的 R5 那一句：`You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of "X"`（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 7 节；它取代此前的 `… as it is reserved for the base of the concept "bigroup"`）；
  原来专为 `super` 设的类型不符那一句取消，那部分整个由一个项给出、类型不符时统一报 `The component … expects type …`；
  Ill-sorted 那一句里印 `_scheme` 的一种情形没有了。
- 名字补了双引号的：旧计划 3.11 里几句（字段给了两次、路径找不到字段的两行、已被 parent 定死、类型不符的两句、与继承来的名字重名的三行）句中的名字原来不带引号，
  2026-12-02 照公共文件第 10 节补上，只加引号、不改字；清单在 A 区声明计划 10.1 末尾，作者已过目。
- 归别的文件的：`truncate` 相撞的报错、parent 类型的报错、命令印出的结果与例子在 A 区声明计划；family 类型对不上与 theory 合并的报错在 C 区计划。

## 13. 没有核实的，没有定的

没有核实的：
1. 6.4 末条：入口 `assume_implications` 写了，类型层的测试过了（`Instance_Test`）；实例命令读 `rewrites` 时用它，等 C 区的代码接上再核。
2. 第 11 节的行数是清点时的估计。
3. 声明一个很宽的 concept 的时间随叶子数增长得很快，原因没有查【concept B1 2026-12-04 实测，已提交的 `contrib/concept` `c4596d2`；报告 `ai-artifacts/concept_B_prototype/port/wide_probe/REPORT.md`；concept A1 没有重跑】。
   "叶子"指把作为部分的 concept 都摊平之后的普通字段。只有普通字段的 concept，类型层自己（`Concept_Type.declare`）：60 个叶子 0.47 秒，120 个 1.41 秒，240 个 9.54 秒，480 个 52.93 秒，介于叶子数的平方与立方之间。
   约五分之四在造叶子的类型（`add_type`：在平衡的元组上做 typedef，并给每个叶子一个 accessor），五分之一在视图的定义；包与 reasoner 的 hook 加起来不到 3 秒。
   240 个叶子那一次的 profile 里前 80 个函数没有 concept 自己的代码，时间在 `Term.subst_bound`、`Term.abstract_over` 这类把大的 abstraction 拆开再装回的操作上。
   现在的库里一个 `ring` 6 个叶子，没有接近 240 个叶子的 concept；60 个叶子以内一次声明不到半秒。所以现在不处理；等库里要这么宽的 concept，或作者要求时，再查 `add_type` 里是哪一步。
   作者 2026-12-12 09:16:45 UTC 在 B3 的会话里：现在的速度可以接受（B3 第 5 组第 7 条）；另令一个 Opus agent 找 `add_type` 常数上的优化，可在 cslh19 上实验。
   它在 `concept_A_prototype/wide_type_speed_2026-12-12/` 的副本上做、不提交；报告经 B3 交 concept A1，代码仍由 concept A1 改。

同一个节点有两种化不到一处的写法的三处（都在节点的等式上，实测）。前两处在副本 `noext_derived/` 里补了，代码评审（`concept_type_layer_code_review3_2026-12-03_ruling.md`）没有接受第一版，
照它的裁定改过、测试与变异都过了（`derived29.log` 串行、`derived30.log` 并行），改过的部分送回去再看一次，看过才并入工作副本；第三处没有补：
1. 子句给的不是整个视图、而是视图下面正好是节点的等式的那个节点时，节点的等式化到的那个节点没有来源。
   `ee` 的实例 `int.ee7` 写 `v.ord = int.order`（另给 `v` 的其余叶子）：`ordered_group.ord (ee.v int.ee7) = int.order` simp 证得出，`ee.od int.ee7 = int.order` 证不出，`ee.od int.ee7` 没有来源。
   6.5 的派生只看来源路径上最后一个视图。
   补法：看来源路径上每一个带 qualifier 的视图 `c`。
   路径是"前面的视图、`c`、`c` 下面的一串 `M`"，`c` 的节点的等式的节点是 `N`，右边是结构套着一串视图 `r`：
   - `M` 就是 `N`、或在 `N` 下面（`M` 是 `N` 接一串 `M'`）：来源所在的节点另有一个名字，照那个名字再记一条，路径是"前面的视图、`r`、`M'`"，项不变；
     逐叶子的等式是原来那条的，左边由节点的等式换过去（`moved_equations`）。
   - `M` 在 `N` 上面（`N` 是 `M` 接一串不空的 `N'`）：就是 6.5 的派生，路径是"前面的视图、`r`"，项是 `N' K`。
   一个实例的来源对这两样封闭：子句给的来源连同由它们换名、派生、再换名、再派生得到的全部；同一条路径可以被做出几次、项不同，路径与项都相同的只留一条，存哪一条见下面第 4 处。换名与派生不分先后，都做
   （第一版让"换了名字的来源不再派生"，评审举出反例：`gw = w: ordered_group + c: ee where v = w`，实例写 `c.v = int.og`，来源换名到 `[gw.w]` 之后，`ee.od (gw.c int.gw)` 就没有来源了，而改动之前有）。
   存哪些路径，在全部做出之后定一次，所以不取决于子句的次序：子句给出的来源都存；做出来的来源，路径还能再换名的只是中间一步、不存；
   通往它的路上（它的路径的一段不空的真前缀上）有来源的，现在也不存，定了的改法（还没有做）是只让位给不带前提的那种（6.5 的过滤）。
   一条路径被做出两次、项不同时存哪一条，见下面第 4 处。
   测试：`int.ee7` 的两个名字都化到 `int.order`；`he` 的实例写 `v.h.GA = G` 时，`group_hom.GA (he.d X)`、`monoid_hom.MA (he.mh X)` 都有来源，存下的六条路径逐条断言；
   `int.gw` 的三条路径与 `ee.od (gw.c int.gw) = int.order`；`he.o1` 与 `he.o2`（同样两条子句、两种次序）存下的是同一组；来源在视图下面、节点上面的 `el2`。
2. header 的 `where` 写的节点路径，不是 parent 自己的节点的等式化简之后的写法时，这个 header 的节点的等式不触发。
   `pl = ord: order + h: lat where order = ord` 有 `lat.order (pl.h ?S) = pl.ord ?S`；`el = od: order + v: pl where h.order = od` 的节点的等式左边是 `lat.order (pl.h (el.v ?S))`，
   它先被 `pl` 的那条化成 `pl.ord (el.v ?S)`，于是 `lat.order (pl.h (el.v S)) = el.od S` simp 证不出。写成 `where ord = od` 就没有这个问题。实例上的派生来源不受影响（`el.od (el.of G H) = pl.ord G` 证得出）。
   补法：声明视图时，节点的等式记在节点化简之后的名字上——把 `where` 写的路径用路径上各视图自己的节点的等式换到不能再换（`normal_path`），
   `el` 的这一条于是是 `pl.ord (el.v ?S) = el.od ?S`。换名用的就是第 1 处的那个函数（`moved_paths`），声明与实例两处共用。测试：上面证不出的那一条与 `pl.ord (el.v S) = el.od S` 都由 simp 证出；
   要换两次名的 `xo = od2: order + w: el where v.h.order = od2`，`el.od (xo.w S) = xo.od2 S` 证得出。
3. 定了，还没有做【concept 0 定，2026-12-12；第 7 节"在声明时也封闭"一条】：header 的节点的等式的节点，正好停在一个自己另有节点的等式的视图上时，那个视图下面的节点的另一个名字在变量上没有等式。
   `gw = w: ordered_group + c: ee where v = w`：`ordered_group.ord (ee.v (gw.c S))` 被化成 `ordered_group.ord (gw.w S)`，`ee.od (gw.c S)` 原样不动，
   所以 `ordered_group.ord (ee.v (gw.c S)) = ee.od (gw.c S)` simp 证不出（`Node_Test` 里钉着"证不出"，做了之后这条断言翻过来）。
   补法是声明时照实例来源的封闭做出 `ee.od (gw.c ?S) = ordered_group.ord (gw.w ?S)`，并把"路上已有来源的不存"收窄成 6.5 那一个过滤（只让位给不带前提的来源），两样一起做，实例上的等式不多带条件。
   这个形状在建在 hom 塔上的库里常见：凡是 header 把 hom 的一个端点整个给出（底层以上的端点），以及复合 `g: group_hom where GA = "group_hom.GB f"`。
4. 小复看（`concept_type_layer_code_review4_2026-12-03_ruling.md`）查出、已在副本里补的一处：两条子句、一条给的节点在另一条下面时，同一条路径会被做出两次、项不同。
   `gw.p1` 写 `c = ee.of G H`、`c.v = G`，`gw.p2` 把两条子句倒过来：`[gw.w]` 上做得出 `ee.v (ee.of G H)`（不带条件）与 `G`（带 `concept G`）。只存先做出的那一条时，
   `gw.w (gw.pN G H) = ee.v (ee.of G H)` 与 `ordered_group.ord (gw.w (gw.pN G H)) = ordered_group.ord G` 在 `gw.p1` 上 simp 证得出，在 `gw.p2` 上证不出（实测），而前一条在派生来源的证法改动之前两种次序都证得出。
   补法（裁判建议的；`derived34.log` 串行、`derived35.log` 默认都通过，八个变异全抓到；最后一次短看认为正确，可以并入）：做出来的来源只在"子句给的来源占着这条路径"或"已有路径与项都相同的"时丢掉；
   一条路径上做出几条、项不同时，存其中第一条"项的隐藏字段是 `True`"的（`concept_holds`，与用来源时消条件的是同一个判断），没有才存第一条。子句给出的来源照旧占着自己的路径（`gw.p3` 写 `w = G`、`c = ee.of G H`，`[gw.w]` 上只有 `G`）。
   所以子句的次序只在几条的项都带条件、或都不带时才起作用（`g2m.q1`、`g2m.q2`：两个视图的主 parent 由同一个节点给，一个给参数 `G`、一个给带前提的实例 `grp.res G H`，`[g2m.m]` 上两条的项都带条件，存先做出的；`Node_Test` 钉着，变异"存最后一条"被抓到）。
   这条规矩并不总是选出更强的那一条【最后一次短看 `concept_type_layer_code_review5_2026-12-03_ruling.md` 查出，实测】：`ee.lf` 把视图 `v` 逐叶子地给出（于是它在 `[ee.v]` 上没有来源），`gw.p4` 写 `c.v = G`、`c = ee.lf G H`，`gw.p5` 倒过来。
   `[gw.w]` 上做得出 `G`（带条件 `concept G`）与 `ee.v (ee.lf G H)`（不带条件），两种次序都存后一条。于是 `gw.w (gw.pN G H) = ee.v (ee.lf G H)` 与 `ordered_group.ord (gw.w (gw.pN G H)) = ordered_group.ord G` 证得出，
   而 `concept G ⟹ gw.w (gw.pN G H) = G` 证不出（`ee.v (ee.lf G H)` 只是逐叶子地与 `G` 相同，selector Simpset 不把它改写成 `G`）；只存先做出的那一版在 `gw.p4` 的次序下证得出这一条、证不出前两条。`Node_Test` 钉着现状。
   代价：做出来的来源的个数随通到一条路径的路线数增长，不随路径数。header 把两个节点用同一个节点给出的视图一层套一层套 k 层时，做出 2^(k+1) − 2 条、存 k 条，多出来的都在分叉出去的那一个目标里证。
   真有 header 显出这个代价时的办法（裁判认为成立、这次没有采纳）：做出来的来源也让位给同一路径上"项的隐藏字段是 `True`"的那一条。没有采纳是因为没有测试能钉住它，而且它把"选哪个项"分在 `known` 与 `kept` 两处。
   `gw.p4`/`gw.p5` 的这个损失接受，存法不改【concept 0 定，2026-12-12，同一份裁定第 4 节；代价【已知，暂未签收】，作者 2026-12-12 09:24:18 UTC】：
   simp 自底向上，在 `ee.v (gw.c X)` 这个名字上先用外面那条子句的来源 `[gw.c] = ee.lf G H`（不带前提），得到 `ee.v (ee.lf G H)`，从不用到 `c.v = G`；
   `[gw.w]` 上存 `ee.v (ee.lf G H)`，这个部分的两个名字才化到同一个项。存 `G` 会让 `concept G` 下证得出 `gw.w (gw.pN G H) = G`，但这个部分就有了两种化到的写法。
   代价：一个实例把一个部分给两次（直接用参数 `G`，又在外面那个部分里由一个逐字段写出它的实例给出）时，simp 把这个部分的每个名字都化到逐字段的那个写法，从不化到 `G`，有 `concept G` 也一样；
   这个部分的每个字段、以及下面另有来源的每个更小的部分，仍化到 `G` 的那些。几条的项都带条件、或都不带时，子句的次序决定存哪一条，部分的另一个名字可能化到另一个项。
   补救：里面那条子句已经给出整个部分时（这里 `c.v = G` 给出 `c` 的每个字段），去掉外面那条子句。

没有定、不归本文件定的：
- 激活那一部分（设计 2.3、2.11、5.13）照设计现在写的留着，由新类型层上量到的时间定【作者 2026-12-02 08:06:16 UTC 在 concept B1 的会话里：「等新类型层出来用时间定」，设计文件头】；它不拦类型层，是在等类型层。

## 14. 探针与测试

本节记的是当时写的探针与测试。照 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 实现时（作者还没有下令），测试里的 `super` 照它第 9 节第 4 条换成所在节点 major 链上的那个名字；
测"`super` 是保留的字段名"的那一条改成测 `super` 用作字段名不再报保留、用作路径段报"没有这个 component"；R1 至 R5 与 `(no_type_reuse)` 的测试照那一条加。

探针 `ai-artifacts/concept_A_prototype/noext_probe/Storage_Probe.thy`（不提交；在 Isabelle2026 的会话 HOL 上整份通过，2026-12-02）。它用 ML 在 theory 层照第 2 节声明了 `monoid`、`group`、`ring`、`natg`（major parent 是 `nat monoid`）、`hom` 与 `mhom`（两个类型参数），得到：
- 一次 `typedef` 之后接 `instantiation` 做得成；每个类型上是 `concept ?r = concept (C.P ?r)`；
- `concept (group.monoid G) = concept G` 由这条定义反过来直接得到；
- `monoid.mult (G :: 'a group)` 是类型错误，报的是 `Clash of types "_ group" and "_ monoid"`；`concept (0::nat)` 报 `No type arity nat :: concept`；
- 照 6.2 逐个叶子取来源的实例，`concept X ⟹ concept s ⟹ group.monoid X = s` 证得出；
- constructor 作 code datatype 的构造子时 `value` 算得出 `concept` 与字段；
- `instantiation` 里的定义用解析不到的 binding 就封得住；它留下的辅助常量用 `Sign.hide_const` 藏起来之后读不到，`concept (x :: 'a foo)` 照常读；
- `concept (x :: 'a foo)` 的头在每个类型上是同一个常量（class 的操作）。`Concept.add_predicate` 只按谓词常量的名字登记（`worktrees/Isabelle2026-concept/src/Pure/concept.ML:43-51`，读代码），所以登记一次就管所有 concept 的类型，不用改。

第 15 节第 1 步的代码（工作副本 `ai-artifacts/concept_A_prototype/noext_work/`：新的 `concept_type.ML`、只加载到类型层的 `Concept.thy`、`Type_Layer_Test.thy`；会话 `Concept_Noext` 在 concept 的 Isabelle 树上构建通过，2026-12-02）试到的：
- 用 `Concept_Type.declare` 声明 `monoid`、`group`、refinement `comm_group`、major parent 写成 refinement 的 `ring`（视图叫 `ring.comm_group`，类型是 `'a ring ⇒ 'a group`）、`natg`（major parent 是 `nat monoid`）、refinement `natm`、两个类型参数的 `hom`、类型参数的 sort 是 `order` 的 `ordmon`（`nat list ordmon` 被拒绝：sort 在 arity 里）；
- `concept (group.monoid ?r) = concept ?r` 不带前提；constructor、`Abs`/`Rep`、封死的定义、`instantiation` 的辅助常量都读不到；`Concept.add_predicate` 在 class 的操作上登记成功；major parent 的视图登记成 coercion 没有报错；
- 第 12 节讲的声明前的检查与它们的文案（保留名 `super`、`others`，后来添的 `\<S>` 作字段名与作 qualifier 各一例；字段叫 major parent 的名字报的那一句；重名；沿 major 链继承来的名字；多余的与没用上的类型参数；parent 的三种错），`more`、`truncate` 作字段名与以 `_scheme` 结尾的 concept 名被接受。
这一步没有试的：带 qualifier 的视图、实例、selector Simpset、code 的求值、coercion 打开之后的读取。

第 2 步的代码（同一个副本，同一个会话构建通过，2026-12-02）试到的：
- 第 5 节的三样：`views_to`（`'a ring` 到 `monoid` 是 `ring.comm_group`、`group.monoid` 两个视图；不在 major 链上的交回"没有"）、`below_major_views`、`concept_below_views`（一条不带假设的等式）；
- 只有带名字的叶子的 concept 的 `C.equality`（`monoid`、`group`、`ring`；refinement 没有自己的一条）；
- 带 qualifier 的视图：`ordered_group` 的 `ord: 'a order where carrier = carrier`，`order` 的 `le` 存成匿名叶子；`concept (ordered_group.ord ?S) = True` 不带前提；
  header 的读取上下文里继承来的字段名代表经 major 链视图读出来的项；`where` 的三种错（没有这个字段、给了两次、类型参数只出现在全部被 `where` 给出的视图里）。
这一步没有试的：`where` 的右边是 major 链上后代的类型时套上视图的那一支；匿名叶子的 `C.equality`；实例；selector Simpset。

读取结构的代码与 selector Simpset 的那一段（同一个副本，构建通过，2026-12-02）试到的：
- 带匿名叶子的 `C.equality`：`ordered_group`（前提里是 `ordered_group.ord x = ordered_group.ord y`）；`pointed`（一个视图存下 `group` 的全部叶子，四个匿名叶子只列一条前提）；
  `two`（两个到 `pointed` 的视图，第二个的 `g` 由第一个给：匿名叶子在 parent 里也是匿名的，要经两层视图读）；
- 用户的 simp 把 `order.carrier (ordered_group.ord G)` 化成 `monoid.carrier (group.monoid (ordered_group.group G))`，
  把 `monoid.carrier (group.monoid (pointed.g (two.q X)))` 化成经第一个视图的写法，把 `concept (group.monoid (ordered_group.group G))` 化成 `concept G`；
  视图存下的叶子 `order.le (ordered_group.ord G)` 不被改写；`selector_rewrite` 给同样的结果；`may_rewrite` 在没有这些常量的项上是否。
这一段没有试的：到达步数上限时的行为；缓存跨 theory 的取用；叶子是函数、值以模式开头的那一种 simproc；`closing_rewrite`。

实例、来源与 family（同一个副本，构建通过，2026-12-02；`Instance_Test.thy`、`Family_Test.thy`）试到的：
- 全局实例与带参数、带前提的实例；selector 在实例上给出值，`value` 算得出；`concept (实例)` 等于前提的合取；`concept_holds` 在 major 链视图下面也认；
- `super = t`，`t` 是后代类型时套上视图（`grp.copy`）；整个带 qualifier 的视图由一个项给出（`ord = int.order`）；字段经 header 的映射从视图来；
- 6.4 的各种条件：两边隐藏字段都是 `True` 时不带条件；只带来源的；两边各带各的；挂上蕴含（`add_implication`）之后只带实例的；来源的条件写在它头上的 major 链视图下面；
  项里有 schematic 变量时它们留着；来源与实例同一个类型时（refinement 上的 `super = t`、refinement 的 family 成员）等式是 `X = s`，simp 不用它；
- family：成员接在提供最近节点的成员上；带参数时结构参数套上视图（`sub.group G H` 的来源是 `sub.monoid (group.monoid G) H`）；不定义常量、只核对的那种调用；
  `own_layer`、`covered_layer`；类型对不上时 6.2 的那一句，两种情形都逐字对上；给了与沿用的值不同的值时的那一句；`super` 取代所接的成员；
- attribute `concept_selector` 的两种用法；缺字段、同一字段两个值、没有这个字段、类型不合的各一句。
- 按名字拿的等式右边化到底：`m.of` 的 carrier 两步到 `H`，带前提的一条（`grp.res`）前提留着、右边化到底，trigger 交出的就是到值的那一条，`metis` 凭这一个名字证得出（`Instance_Test.thy`，`0229924`）。
theory 合并时 family 的检查（节点与成员名字）后来试了：`Member_Table_Test.thy`（2026-12-10，`9fa8d15`）。
Sledgehammer 的 trigger 后来试了：交出的名字读得回它的等式（`edf6f72`），字段两步化简时交出到值的那一条（`0229924`），都在 `Instance_Test.thy`。
这一段没有试的：带 qualifier 的视图下面再有 `super` 的子句。

`others`、`名字: "t"`、节点的等式、`concept` 命令（同一个副本，构建通过，2026-12-02；`Instance_Test.thy`、`Family_Test.thy`、`Node_Test.thy`、`Command_Test.thy`、`Command_Errors_Test.thy`）试到的：
- `others = t`：只给别处没给的叶子；最近的、叶子全都照 `t` 存的节点以 `t` 的那一部分为来源；每个叶子都写了时 `t` 不是来源；有一个叶子不同时也不是；
  两个值比较后相同而写法不同的那一支（`int.og2`：`carrier` 经 `ord` 的映射来，与 `int.group` 的相同而写法不同）；
- `名字: "t"` 的入口与 `whole_equation`（family 内外）；`assume_implications`：上下文假设的蕴含与记录里存的蕴含用法相同；
- 节点的等式：`group.monoid (group_hom.GA h) = monoid_hom.MA (group_hom.monoid_hom h)`，用户的 simp、selector Simpset、attribute `concept_selector` 三处都给出它；header 只映射一个叶子的视图没有自己的一条；
  6.5 一层的情形：实例 `gh.of G H` 写 `GA = G`，`monoid_hom.MA (group_hom.monoid_hom (gh.of G H))` 的来源是 `group.monoid G`；
- `concept` 命令在新类型层上声明带谓词的 concept：谓词与它们的规则，`C.equality`（声明成 `intro?`），block 与查找链，`presupposed` 与 `given_along_parent_edges`，声明印出的各行；
  写错的 header 的各句报错逐字对上（`command_errors.expected`）。

代码评审的十一条改完之后添的测试（同一个副本，`noext43.log`，2026-12-02）：
- 祖先的视图用裸 qualifier 写：header 的 `where ord = od`（`v: "'a og3"`，`og3` 的 major parent 是 `ordered_group`）与实例的 `ord = int.order`；
  记下的路径是 `[og3.ordered_group, ordered_group.ord]`，节点的等式与 `source_equation` 按这条路径找得到；
- 来源与实例同类型时 major 链视图上的等式：`group.monoid z.comm_group = z.monoid`，`concept G ⟹ group.monoid (cg.of G H) = group.monoid G`，由 simp 与 `source_equation` 各一处；
- 蕴含的三种情形：`og.r G H`（前提 `concept G` 与 `H ⊆ order.carrier G`，`ord = G`）交了蕴含之后等式仍是 `concept G ⟹ ordered_group.ord (og.r G H) = G`，simp 照样证得出；
  隐藏字段是 `True` 的实例加上蕴含之后不带条件；major 链上的来源只带实例的条件；
- 6.5 的 `ee`：`ee.od int.ee = ordered_group.ord int.og`，`ee.od (ee.of G H) = ordered_group.ord G`（不带条件），来源记在 `[ee.v]` 与 `[ee.od]`，项是 `G` 与 `ordered_group.ord G`；
  `source_equation` 给出的等式在 `ee.od (ee.of G H)` 上没有前提，在 `ee.v (ee.of G H)` 上有一个；
  同一个叶子另有子句给了写法不同的值时派生来源照样有（`int.ee2`、`gh.of2`）；
- `名字: "t"` 的项是同一个 concept 而类型参数不同时，family 内外都是平常的 "Type unification failed"，报错里没有表示层的名字；
- 保留名 `\<S>`；缓存外面的上限数到的步数，现造与取现成的相同（`Step_Bound_Test`）。

6.5 的证法定下之后添的测试（`Node_Test`；默认的并行证明与 `parallel_proofs=0` 各构建一遍，`noext58.log`、`noext59.log`，2026-12-02）：
- 一个叶子给了三次、三种写法（`int.ee3`：`v.ord.le = "λa. (≤) a"`、`od.le = "λx y. x ≤ y"`、`v = int.og`）：视图上的来源靠"存的值与它自己的子句给的值"这一对的比较定理接上；
- 两层派生，三层的 hom 塔（`og_hom` 在 `group_hom` 上，`OA: ordered_group where super = GA`；实例 `oh.of G H` 写 `OA = G`、`OB = H`，另把底层的 `MA.mult` 再写一遍）：
  六条来源的路径是 `[OA]`、`[OB]`、`[group_hom, GA]`、`[group_hom, GB]`、`[group_hom, monoid_hom, MA]`、`[group_hom, monoid_hom, MB]`，
  `concept G ⟹ monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (oh.of G H))) = group.monoid (ordered_group.group G)`，带一个前提；
- 两层派生，先穿过带 qualifier 的视图、再只穿过 major 链的视图（`hw = h: group_hom`，`he = mh: monoid_hom + d: group_hom where super = mh + v: hw where h = d`，实例 `he.of K` 写 `v = K`）：
  `he.d (he.of K) = hw.h K` 与 `he.mh (he.of K) = group_hom.monoid_hom (hw.h K)` 都不带条件；
- 节点的等式的三种 header 形状：节点不是经第一个持有它叶子的视图读的（`el`，第 13 节"还没有补的"第 2 处的那个 header）；视图的 parent 的两个视图共用一个叶子（`eo2`）；
  视图的两个节点交给同一个节点（`eo3`：全局实例上那个节点只记一条来源；用参数给视图时照"同一个字段给了不同的值"拒绝，报错逐字对上）。
- 变异检查，每个变异体都被上面的测试抓到：推理得出的证法（`ee.of` 的等式带上了条件；去掉这一条之后两层的那条也带上了）；派生时重新读实例（`int.ee2`、`gh.of2` 被拒绝）；
  `pulled_equations` 的第二步不读（`int.ee`、`ee.of`、`int.ee2`、`he.of` 被拒绝，hom 塔上的照样定义）；比较定理只按左边找（`int.ee3` 被拒绝）；
  header 只认第一个视图的读法（`oh.of` 被拒绝）；同一个节点的两条派生来源都留下（`int.eo3` 的路径断言失败）。
- 另跑过、没有留作测试的两个实验：值写成 beta redex 且写在给整个节点的子句之前（`ord.le = "(λf. f) (≤)"` 在 `ord = int.order` 之前）照样定义、`ordered_group.ord int.og9 = int.order` 证得出；
  `int.ee7`（第 13 节"还没有补的"第 1 处）。

三层派生（`Node_Test`，2026-12-10；`parallel_proofs=0` 下九个测试会话都通过）：
- 四层的塔：`o3_hom` 在 `og_hom` 上，`QA: og3 where ordered_group = OA`（`og3` 的 major parent 是 `ordered_group`）；
  实例 `o3h.of G H` 写 `QA = G`、`QB = H`，另把底层的 `MA.mult` 再写一遍；全局实例 `int.o3h` 写 `QA = int.og3`、`QB = int.og3`；
- 两个实例的来源都是八条，路径是 `[QA]`、`[QB]`，以及往下三层各两条（`[og_hom, OA]` 起，到 `[og_hom, group_hom, monoid_hom, MA]`、`[…, MB]`）；
  `o3h.of` 上每一层的等式都带一个前提 `concept G`（或 `concept H`），simp 证得出，最底层的是
  `concept G ⟹ monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (o3_hom.og_hom (o3h.of G H)))) = group.monoid (ordered_group.group (og3.ordered_group G))`；
  `int.o3h` 上最底层的等式不带前提。
- 变异检查：不从"由派生来源再派生出的来源"上再派生（即只派生两层）的变异体，被这一段在最底层那条 simp 上抓到；
  同一个变异体配上原来的 `Node_Test` 时，`Concept_Declaration_Test` 整个通过，原有的测试抓不到它。

类型层自己面向用户的检查的报错（`Type_Layer_Errors_Test.thy`，与 `type_layer_errors.expected` 逐行对拍；构建通过，2026-12-02）试到的十六句：
- `where` 的路径：没有这个字段的五种（视图下面、`super` 下面、叶子下面、没有 major parent 的 concept 的 `super`、节点有 major parent 时第二行带 `"super" stands for its … part` 的半句）；一个字段给了两次（整体与局部）；
  parent 自己的 header 已经给了的叶子不能再给（直接给、经节点给）。header 把一个叶子映射到另一个叶子时（`ordered_group` 的 `ord.carrier`），两个名字指同一个叶子，`ord.carrier = …` 是合法的，不属于这一句；
- 右边的类型：叶子的类型不合；`super` 的那一句；类型定不下来；
- 右边用到的名字：后面才声明的视图、视图自己（循环引用）、没有定义的常量；
- 实例：`others = t` 里一个叶子的类型不合；attribute `concept_selector` 用在不是 concept fact 的定理上。

旧类型层的测试在 `ai-artifacts/concept_A_prototype/`（`contrib/concept` 里没有测试 theory）。已搬到新类型层并通过的：`Type_Layer_Test`、`Instance_Test`、`Family_Test`、`Step_Bound_Test`、`Reading_Test`、`Abstraction_Test`、`Selector_Handler_Test`、`Corner_Test`。
旧的 `type_layer_errors.expected` 的对拍里 `Type_Layer_Test` 还没有断言过的各句，搬成了上面的 `Type_Layer_Errors_Test`。
没有搬的：`Selector_Name_Test`、`Cost_Test`，以及只属于旧设计的（截断、`more`、diamond 的各份）。

代码写出来之后的测试：
- 旧类型层的测试（见上）改写成不带 `C_scheme` 的写法后全部通过；
- 新添：第 5 节的函数三样各一组；6.2 套视图的各种写法；6.4 三种条件各一例与同类型的 `X = s`；
  体内实例 `dual` 写 `super = \<S>` 时只带实例一个条件：`concept (ordered_group.dual S) ⟹ ordered_group.group (ordered_group.dual S) = ordered_group.group S`；
  从 `others = t` 认出的来源；`super.q = K` 的等式（路径里有 major 链的视图）；字段叫 major parent 的名字时报的那一句；
  `名字: "t"` 的入口（family 内外各一例）；读 `rewrites` 时假设蕴含的入口（`dual` 上一条多余的 `rewrites` 等式判为多余）；用户的 simp 把 `concept (group.monoid G)` 化成 `concept G`（第 8 节第 4 项）；
  节点的等式与 6.5 的各层来源（hom 的三层）；`C.equality`；
- 变异检查作用在测试本身上。

## 15. 代码的次序

设计第 7 节给的次序：先计划，然后一次协同的改动（类型层，连同 `concept_package.ML` 里随它改的各处（第 10 节，A 区声明计划）；concept B1 的 `concept_reasoner.ML`；concept A1 的搜索；用 `C_scheme` 写的测试 theory），再之后是 C、E、D 区。
类型层这一段在副本 `ai-artifacts/concept_A_prototype/noext_work/` 里做，每一步都能构建。副本里新的 `concept_type.ML` 从头长，旧的留在 `old/` 作参照；
`Concept.thy` 先只加载到类型层，`concept_package.ML` 与后面各文件随类型层长到够它们用时逐个接回来。第 1、2 步已做完（第 14 节）：

1. `declare`：第 2、3 节的类型、constructor、accessor、major parent 的视图、class 的实例、抽象层的两类定理。到这一步能声明 `monoid`、`group` 并写出 `monoid.mult (group.monoid G)`。
2. 第 5 节的函数与查询；`C.equality`；带 qualifier 的视图与 header 的 `where`（叶子）。
3. `define_instance`：6.1 至 6.4；family。
4. selector simproc 与 selector Simpset 的第 3、4 项；节点的等式与 6.5。
5. 删去第 11 节列的代码；接口照第 10 节收口，通知 concept B1 与 concept C。
