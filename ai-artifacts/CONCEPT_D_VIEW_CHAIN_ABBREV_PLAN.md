# 一串 major 链的视图的合成名（方案）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_D_NOTATION.md` 第 7.3 节与 `CONCEPT_DESIGN_T_TYPE_LAYER.md` 第 3.3 节为准；本文件不再改，只留作来历、测试与测量的记录】

状态：方案。评审 `wf_cbe86b67-fa3`（`concept_D_view_chain_abbrev_review_2026-12-05/JUDGMENT.md`）之后照它的 Fix 1 至 7 改过（作者答了它的问题 1）；复审（同目录 `REREVIEW.md`）判"改完列出的几处即可接受"，已改；它的问题 2（两句报错）作者 2026-12-06 已定（3.1）。注册那一部分落在类型层（`CONCEPT_TYPE_LAYER_NO_EXTENSION_PLAN.md`，A 区，concept A1 维护），已提交（`contrib/concept` `a15ae59`）；体内实例的名字检查由 C 区的 `read_spec` 调，已提交（`1109778`）；读入与打印的两处由 D 区做。
用词照类型层计划第 0 节"major 链的视图"一条：`C.P` 是 concept `C` 到它的 major parent `P` 的视图常量（`group.monoid :: 'a group ⇒ 'a monoid`）；几个连着写叫"一串 major 链的视图"。
D 区文件指 `CONCEPT_D_NOTATION_PLAN.md`，标记计划指 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`。Isabelle 的路径相对 `contrib/Isabelle2026/src/`。

## 1. 本质

每个有自己类型的 concept `X`，它 major 链上从 `X` 起、两个及以上视图的每一串，有一个合成名：最外层的视图是 `Y.P` 的那一串叫 `X.P`。`group.semigroup G` 就是 `monoid.semigroup (group.monoid G)`。
一个视图一个名字：几个祖先共用一个视图时（`order`、`preorder`、`ord` 都在 `semilattice_sup.order` 后面），只有这个视图的名字。
合成名只是写法：读入时展开回那一串视图，逻辑里、定理里、化简里都没有它。
【作者 2026-12-05 提议「对 concept header 中的所有的直系 projection 链例如 `monoid.semigroup (group.monoid G)` 都注册 an abbreviation `group.semigroup G`」；
量过成本之后「很好，我对此计划没有异议了」「这样做，可以写进计划了」；单独一个计划文件是他的建议】

## 2. 有多少个

- `X` 的合成名个数是 max(0, d(X) − 1)，d(X) 是从 `X` 的类型沿 major 链到顶经过的视图个数。refinement（如 comm_group）没有自己的视图，一个也不加；写了 `(no_type_reuse)` 的 concept 拥有类型，照拥有类型的算（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节）。只沿 major 链；非 major parent 的视图、`sublocale` 一类的边都不加。
- 总数是 N × 深度，不是 N²。实测（静态读源码，没有启动 Isabelle；`concept_D_view_chain_depth_2026-12-05/`，脚本与 `results.md`）：
  - 整个 AFP 按"参数分开写"的读法：有自己类型的 5625 个，合成名共 4652 个，每个平均 0.83；d 的中位数 1，最大 12。
  - 代数、范畴论的库，各按更合适的读法：699 个，共 1392 个，每个平均 1.99；中位数 2，最大 12。
  - HOL-Algebra 按 record 扩展读：8 个，共 7 个，最深 4（`up_ring → module → ring → monoid → partial_object`）。Padic_Field、Padic_Ints 没有自己的 record，用 HOL-Algebra 的。
  - 最多的是 type class 堆得很高的库：Correctness_Algebras 136 个、共 605 个（最深 12），Quantales_Converse 26 个、共 122 个。
- 读入只在写了合成名的地方查一次名字；打印时由一串的两端得出名字，只查一次它登记了没有（3.3）；每个合成名是一个常量条目，右边长度等于层数。

## 3. 设计

### 3.1 注册（类型层）

- 声明 `X` 时，类型层已为它定义自己的视图 `X.Q`。同时，对 major 链上从 `X` 起两个及以上视图的每一串，登记一个 abbreviation：最外层的视图是 `Y.P` 的那一串叫 `X.P`，右边是 `λs. Y.P (… (X.Q s))`（`X.Q` 是 `X` 自己到它的 major parent `Q` 的视图），就是那一串视图；一共 d(X) − 1 个。
  只有一个视图的那一串就是视图本身 `X.Q`，名字规则与它一致。例：从 `box_hoare_valid` 起、最外层是 `semilattice_sup.order` 的那一串叫 `box_hoare_valid.order`，没有 `box_hoare_valid.preorder`、`box_hoare_valid.ord`。
  类型是 `X` 的类型到那一串视图的值的类型（沿那一串视图的实例化）。
- 一个 base name 在 `X` 的 major 链上只属于一个视图：concept 不能与它 major 链上的 concept 同名（R4，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 2 节），而视图以它的 parent 的 concept 名为名。
  所以合成名不会重名，名字在链上只属于一串，由一串的两端得出的名字就是这一串的（3.3）。
  类型层里滤掉链上重名的那一步（`composite_chains`）因此可以去掉（同计划第 9 节第 1 条）。
- 登记用 `Sign.add_abbrev Print_Mode.internal`【自决，评审的 Fix 4；作者 2026-12-05 批的是 `abbreviation (input)`，改用 internal 的缘由见下面两条，已告诉他】。Isabelle 为 locale 里的 abbreviation 声明全局常量时就这样做（`Isar/generic_target.ML:215`），那也是用户会写的名字。
- 不用普通的 abbreviation【作者 2026-12-05「不用 Isabelle 普通的 abbreviation，原因是它在打印时的折回早于 D 区的打印，会让视图藏不掉、x * y 印不回来」】：
  普通的 abbreviation 在打印时由 uncheck 的 stage 0 折回（`Syntax/syntax_phases.ML:1045`，`Isar/proof_context.ML:739-743`），而 uncheck 按 stage 从小到大跑（`syntax_phases.ML:962-966`），早于 D 区 stage 2 的打印。
  于是 D 区看到的是一个不透明的常量：隐藏视图的那一步藏不掉它；符号折回要把印出的 `x * y` 读回来比对，读回来是展开的那一串，与缩过的项对不上，`x * y` 退回印长名。
  internal 的不折回：它的反向规则归在 `internal` 这个 print mode 下，`print_mode_value` 总把这个 mode 去掉（`General/print_mode.ML:43-48`），Isabelle 的打印从不用它。
- 也不用 `(input)`：`abbreviation` 命令在 abbreviation mode 里读右边，那里只展开 internal 的（`Isar/proof_context.ML:707-709`，`consts.ML:172-176, 197-200`）。
  用 `(input)` 的话，用户的 `abbreviation foo where "foo G ≡ semigroup.mult (group.semigroup G)"` 会把合成名存进右边，`foo` 的反向规则永远对不上检查过的项，`foo` 永远折不回。internal 的在任何 mode 下都展开，`foo` 照常折回。
- 于是检查过的项（任何 mode 下）与定理里都没有合成名（定理另由 `Sign.certify_term` 规范化，`sign.ML:330-331`）。
- 合成名是 abbreviation，没有 `_def` 那样的 fact 可展开（`consts.ML:321-345` 不声明任何 fact）。
- 名字与 `X.Q` 一样登记在 `X.` 之下；不是名字类 key（名字类 key 只有字段、体内 definition、视图的 qualifier、实例名，`CONCEPT_PLAN_INDEX.md` 第 0 节"名字 key 表"一行），所以不进 `X` 的块的短名字。
- 名字相撞：已有的两处检查，各用一张单子。
  - 字段与 qualifier：类型层的 `check_declaration`（类型层计划第 3 节"major parent 的视图"一条）。字段不能叫 `X` 的 major 链上任何一个 concept 的名字，经 refinement 才到得了的也算（R5，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 2 节）；
    这张单子包含 `X.Q` 与各合成名的 base name。撞上时报 R5 的那一句 `You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of "X"`
    【同计划第 7 节：作者 2026-12-09 12:41:12 UTC「赞同三种统一用这一句」；它取代原来那句 `… as it is reserved for the monoid part of the concept "ring"`】。
    不查的话，`concept` 命令半中间撞上 Isabelle 自己的 `Duplicate constant declaration`（`consts.ML:341`）。
  - 块里的 `definition`、`abbreviation`、体内实例，只查是常量的名字：`X` 的 major 链上所有视图的 base name，即 `X.Q` 的与各合成名的。用已批的那一句（A 区 `CONCEPT_A_DECLARATION_PLAN.md` 10.1）：`The constant name "semigroup" is already bound to the constant group.semigroup`。
    检查是包导出的 `Concept_Package.check_constant`（A 区 `CONCEPT_A_DECLARATION_PLAN.md` 2.6"名字相撞时怎么办"）：`definition`、`abbreviation` 经块的 `foundation` 与 `abbrev` 两个入口调它；
    体内实例不经这两个入口（`concept_instance` 命令自己定义它的常量），由 C 区的 `read_spec` 在实例有宿主 concept 时调它。
    不查的话，在另一个 theory 里重开的块里会悄悄接受，此后用户写的 `group.semigroup` 读成块里的那个常量（`General/name_space.ML:150-151, 286-289`）。
    这是一句批过的话用到新的情形上【作者 2026-12-06 在会话 concept A1 里「批准 The constant name "monoid" is already bound to the constant ring.monoid」】。
  - 依据作者的通则：系统替用户造的名字被再用一次时报错（A 区第 366 至 367 行）。

### 3.2 读入（D 区）

- Isabelle 在 check 的 stage 0、类型推断之后才展开 abbreviation（`syntax_phases.ML:1042-1043`），所以 D 区的 stage −200 看到的是合成名的常量本身。
- D 区的 −200 检查的第一件事：把整批项里的合成名都展开成那一串视图。之后 D 区、插入视图的那一步都看不到合成名。【自决，评审的 Fix 6】
  - 哪些常量是合成名，问类型层的查询 `Concept_Type.is_composite_name`（concept A1 已导出），不按形状认【自决】；P1.5 第 1 步（3.3）用同一个查询。
  - 照 stage 0 的样子展开：用 `Consts.the_abbreviation`，视图直接作用到参数上，不留 β-redex（`consts.ML:190-192`）。
  - 最外层的视图带上用户写的那个名字的位置约束：Isabelle 用它在写的地方报 typing（`Syntax/syntax_phases.ML:990-1001`），报出的是最外层视图的类型；类型错误本来就不带这个位置（`Syntax/type_infer_context.ML:256-263`）。
- 理由只有一个：D 区按写法比较结构项。下标与来源写出来的项比（D 区文件 6.4 第一步 (c)）；同一个结构上的几个标记按 `aconv_untyped` 并成一条来源（D 区文件 6.6）。
  不展开的话，存成 `monoid.semigroup (group.monoid G)` 的标记与写成 `⇘group.semigroup G⇙` 的下标是两个结构，下标退去按类型读，可能读成另一个项。
  打印把合成名印进下标（3.3），读回来也靠这一步。
- 除了上面这一处，它不改别的读法：stage 0 在类型推断之后本来也展开同样的常量。插入视图的那一步按头常量声明的类型认结构项，实例的表按实例的头常量认，都用不着它。

### 3.3 打印（D 区）

- 合成是 D 区 uncheck 的最后一件事：D 区文件 6.8 P1.5 加第 6 步，在第 5 步之后，不在隐藏视图的那一步里。【自决，评审的 Fix 1】
  - 它走整个输出，D 区触发形状的 trigger payload（下标）也进去。
  - 把每一串两个及以上、都印出来、一个直接套着一个的 major parent 视图，换成合成名作用到最里面的项上；取最长的、合成名登记了的一串。
    名字由一串的两端得出（3.1 的命名规则），用 `Concept_Type.is_composite_name` 查它登记了没有（有了 R4，由两端得出的名字都登记了，3.1；这一查留作保险）。
  - 隐藏了的视图（`hidden_view v u`）断开一串：它不是视图的应用，走到那里就停，不用为它另写代码。
    所以"最外层与最里面一层印出、中间藏掉"的形状不换，那是隐藏视图那一步已批的印法（标记计划 12.1，作者 2026-12-01「批准打印规则」）。
    例：`∀O. monoid.semigroup (group.monoid (ordered_group.group O)) = S` 印成 `∀O. monoid.semigroup (ordered_group.group O) = S`，不合成（与标记计划 12.1 的 `∀O. monoid.Units (ordered_group.group O) = {}` 同一个形状）。
- `show_concepts` 打开时（含 TAT 的回显）照样合成，下标里也算【作者 2026-12-05「赞同 show_concepts 打开时（含 TAT 的回显），连着两层以上的视图印成合成名、下标里也算」】。
  - 例：group 的块里 `semigroup.mult (monoid.semigroup (group.monoid \<S>)) x y` 印成 `x *⇘group.semigroup \<S>⇙ y`。
  - 例：`box_hoare_valid` 的块里 `x ≤ y` 的下标原是 12 层视图、494 个字符，印成 `x ≤⇘box_hoare_valid.order \<S>⇙ y`。
  - 要看整串视图时，关掉 Isabelle 的 `show_abbrevs`（下一条）。
- 照 Isabelle 折回 abbreviation 的条件：`show_abbrevs` 关着、或 context 在 abbreviation mode 里时，不合成（`Isar/proof_context.ML:739`）。【自决，评审的 Fix 2】
  例：`print_abbrevs` 列出 `group.semigroup ≡ λs. monoid.semigroup (group.monoid s)`，不是 `group.semigroup ≡ group.semigroup`。
- 读回来：印出的合成名在 −200 展开回同一串视图（3.2）。合成名要求它的参数属于它定义域的那个 concept，正是隐藏视图那一步的规格里 P5 (b) 讲的情形（`concept_D_step_design_team_2026-11-30/round6/SPEC_v4.md:458`），所以读回来不会是另一个项（G1）。
- P1.5 第 1 步把合成名也认作 D 区自己的输出（与 `Pure.concept_notation`、`hidden_view` 一样），第二次调用原样返回；uncheck 的 stage 会重复到不再变为止（`Syntax/syntax_phases.ML:959`）。【自决，评审的 Fix 5】
  检查过的项里没有合成名（3.1），所以这个判断是准的。
  不加的话：合成名告诉了第二次调用参数属于哪个 concept，它会再藏掉一些视图（例：`concept (group.semigroup ?G) ∧ Q (group.monoid ?G)` 第二次变成 `… ∧ Q ?G`），结果就靠 stage 的循环，不是隐藏视图那一步的一次走完。
- 平常的打印（`show_concepts` 关着）几乎碰不到合成名。隐藏视图的那一步在要求 concept 的位置上把这种链整串藏掉，或只留最里面一层；
  在不要求的位置上，最外层的视图留着（它自己要求它的定义域 concept），它下面的那串同样整串藏掉或只留最里面一层，所以印出来的视图很少两个直接套着。
  剩下的只有一种形状：恰好两个视图、站在不要求 concept 的位置、文本别处定不下它的基。
  例：`concept (monoid.semigroup (group.monoid ?G))`，别处没有说 `?G` 是什么，印成 `concept (group.semigroup ?G)`；`fixes G :: "'a group"` 时同一个项印成 `concept (monoid.semigroup G)`，不合成。
- 报错文案的候选行与符号列表里按 stock 形式印的项，也经 D 区的 uncheck 印（D 区文件 6.8 的 P2），同样合成；那里关掉的只是 D 区的符号折回。

## 4. 不受影响的

- 逻辑、定理、化简、selector simproc、Sledgehammer 的 trigger：合成名在 stage 0 就展开了，它们看不到。
- 没有导入 D 区的 theory：只有读入（Isabelle 照常展开）；打印照 Isabelle 自己的样子，internal 的不折回。
- 用户自己的 abbreviation 的右边写了合成名的：存下的是那一串视图，照常折回（3.1）。

## 5. 别处随之改的（都已写进各处；A1、C 区的代码已提交，见文件头）

- 类型层（concept A1）：3.1 的注册（`Sign.add_abbrev Print_Mode.internal`，一个视图一个名字）；名字与 `X.Q` 一样登记在 `X.` 之下；两处检查扩到保留名的单子；类型层计划第 3 节"类型层在 `C.` 之下占的常量名"一句加上合成名。
- A 区（concept A1）：常量名的检查（`Concept_Package.check_constant`；块的 `foundation` 与 `abbrev` 两个入口调它，体内实例由 C 区的 `read_spec` 调它）扩到保留名的单子（3.1）；A 区第 368 至 369 行（系统造的名字）加上合成名；已批的那句用到合成名上（3.1）。
- D 区文件 6.3、6.4 第一步：−200 的第一件事是展开整批项里的合成名（3.2）。
- 标记计划 12.1"次序"（−200 里各步的先后）：最前面加"展开整批项里的合成名"。
- D 区文件 6.8：P1.5 加第 6 步（合成），第 1 步认合成名；P5 写明合成不是隐藏、走整个输出、下标在内；P3"所以每个 major parent 的视图都印出来"一句改成"…都印出来，两个及以上连着的可印成合成名"。
- 标记计划 12.1"打印"：加一行指向 3.3；"`show_concepts` 打开时不藏任何视图"一句同上改。
- `CONCEPT_TAT_NOTES.md` 第 22 节里"打开 `show_concepts` 看视图"的说法：两个及以上的一串印成合成名，要看整串关掉 `show_abbrevs`。
- `CONCEPT_TAT_NOTES.md`：agent 看到的目标里可能出现 `group.semigroup G`，可以照写；一串视图只有一个合成名；合成名是 abbreviation，没有 `_def` 可展开。
- `CONCEPT_PLAN_INDEX.md` 第 0 节：加"合成名（composite name）"一行，指向本文件第 1 节；`show_concepts` 一行（第 238 行）照 P3 同样改。
