# concept：类型层设计

本文件只写类型层现在的设计：每个 concept 的类型、围着它的常量与等式、selector Simpset 与 selector simproc、用户可见的文案、已接受的代价。
词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准；本文件自己用的几个词在第 0 节。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
已定而还没有实现的部分在第 15 节。
维护：concept A1。

## 0. 用词

- **concept 类型**：sort `concept` 的类型。每个拥有类型的 concept 有自己的一个 concept 类型，类型构造子的名字就是 concept 的名字。
- **拥有类型的 concept**：有自己的 concept 类型的 concept，即存新 field 的、没有 major parent 的、或写了 `(no_type_reuse)` 的 concept。
- **refinement**：不拥有类型的 concept，即有 major parent、不存新 field、没写 `(no_type_reuse)` 的 concept；它与 major parent 共用类型。例：只加假设的 `comm_group`。
- **major parent**：header 里第一个不带名字的项；每个 concept 至多一个。
- **major chain**：从一个 concept 沿 major parent 一路往上的那串 concept。
- **field**：concept record 的字段：atomic 的、单个的，通常直接存着（group 的 `carrier`、`mult`、`one`、`inv`）。
  header 里类型是普通类型的带名字的项是**带名字的 field**（`norm :: "'a ⇒ real"`）；view 里没有被 `where` 给出的 field 在这个 concept 里没有名字，叫**匿名的 field**。
- **view**：一个或多个 field 组合成的 concept record，所以叫视图。header 里类型是 concept 的带名字的项是一个 view（`ord: "'a order" where …`）；
  major parent 那一项给出 **major view**。结构 `X` 的 view `q` 指 `C.q X` 这个结构，可以一层层往里（`group.monoid (ring.add R)`）。
  header 的 `where` 让两处 view 是同一个结构时，同一个 view 有几种写法。用户可见的文字里不出现。
  结构自己也是它自己的一个 view：空路径上的那一个，不经 projection（作者 2026-12-27「算」）；6.3 的 source 也可以落在它上。refinement 的 major view 就是结构自己，没有 projection 取它。
- **projection**：取出一个 field 或 view 的函数。带名字的 field 的 projection 也叫 selector（`monoid.mult`）。用户可见的文字里不出现。view 的 projection 有两种：
  - **major view 的 projection** `C.P`：`P` 是 major parent 的名字，如 `group.monoid :: 'a group ⇒ 'a monoid`。几个连着套的写作 `V`，叫一串 major chain 上的 projection。
  - **view `q` 的 projection** `C.q`：header 里带名字的 view `q` 的 projection，如 `ordered_group.ord :: 'a ordered_group ⇒ 'a order`。
- **hidden field**：每个结构里那个 `bool` 分量；谓词 `concept` 读的就是它。
- **constructor**：搭出一个值的常量。**accessor**：取出一个分量的常量；带名字的 field 的 accessor 也叫 selector。
- **规范项**：一个结构照 constructor 一层套一层写出来的项。只在内部用，不对用户说。
- **structure term**：类型是 concept 类型的项。实例的 structure term 是 `concept_instance` 定义出的常量作用在全部参数上的项。
- **source**：实例把它的某个 view 整个取自一个已有的项时，那个项叫那个 view 的 source。
- **由 projection 的定义式读出的等式**：header 的 `where` 把一个 view 整个交给一个 hidden field 字面上是 `True` 的项时，那个 view 本身的、不带条件的等式；以及声明时由它们派生补出的等式（第 7 节、7.1）。
- **concept 的等式**：一个 concept 的由 projection 的定义式读出的等式，加上它的 header 的 `where` 映射的 field 的等式。
- **由 projection 的定义式读出的等式派生的 source**：由这种等式在实例上推出的 source（6.5）。
- **composite name**：一串两个以上的 major chain 上的 projection 的简写名字（3.3）。
- **selector simproc**：每个 selector 与每个 view 的 projection 各一个的 simproc，现场合成"它作用在一个结构上等于什么"的等式（8.2）。
- **selector Simpset**：类型层维护的内部 simpset（8.1）。
- **selector-normalized form**：一个命题经 β-η、有上限的 selector Simpset、β-η 之后的样子；对谓词 `concept`，structure term 头上的 major chain 上的 projection 也去掉（算法在 B 区文件）。
- **component**：用户可见的文字里对 header 里带名字的项的叫法，field 与 view 都算；设计文字里说 field 或 view。
- **hom 层级**：hom、semigroup_hom、monoid_hom、group_hom 这样后一层装着前一层的层级，hom 在最下层（7.1）。
- **下层的写法**：一个项照 concept 的等式（由 projection 的定义式读出的等式与映射的 field 的等式）朝右化到不能再化之后的写法；还能再化的叫上层的写法。
  名字取自 hom 层级：`group.monoid (group_hom.GA h)` 化成前一层 monoid_hom 的 `monoid_hom.MA (group_hom.monoid_hom h)`（第 7 节、7.2）。

作者 2026-12-27 定了 field、view、projection 的叫法；代码的标识符与注释里的叫法还没有跟着改。

## 1. 本质

- 类型层给每个拥有类型的 concept 造出它的值的类型，以及围着这个类型的常量与等式。
- 一个 concept 的值，就是它 major parent 的一个值，再加上它自己的 field。
- 例：`concept 'a group = "'a monoid" + inv :: "'a ⇒ 'a" + assumes …`。
  - `'a group` 是一个新的类型构造子；它的值有两个分量：一个 `'a monoid`，一个 `'a ⇒ 'a`。
  - `group.monoid :: 'a group ⇒ 'a monoid` 取出第一个分量，`group.inv` 取出第二个。
  - 在项里，群的乘法只有一种写法：`monoid.mult (group.monoid G)`；项 `monoid.mult G` 是类型错误（用户在文字里这样写时，读取时补上 projection，归 D 区）。
  - monoid 的 lemma `monoid ?S ⟹ …` 用在群 `G` 上，代入的是 `?S := group.monoid G`，结果就是群这边的写法，不复制、不改写。
- concept 类型不是 record：没有 more 槽，没有所有 concept 共同的 base 类型。类型层不用 HOL 的 record 包，也不改 Isabelle。

## 2. 类型

### 2.1 拥有类型的 concept

- `concept` 命令声明一个拥有类型的 concept `C` 时，类型层在 theory 层做一次 `typedef`。
- 类型构造子的名字是 `C`，类型参数是声明的那些；照本名打印；Isabelle 报的类型错误里说的也是 `group`、`monoid`。
- 表示类型是下面这些分量排成的平衡的积（不是线性排）：
  1. 第一个分量：`C` 有 major parent 时，是 major parent 的类型的一个值（类型参数照 header 写的代入，如 `'a monoid`、`nat monoid`）；
     `C` 没有 major parent 时，是 hidden field（`bool`）。
  2. 自己的 field：带名字的与匿名的。
- 写了 `(no_type_reuse)`、没有新 field 的 concept，表示类型只有第一个分量。
- 类型的大小不随 major chain 的深度增长：`'a group` 的表示类型里只提到 `'a monoid` 这一个类型构造子，不提 monoid 的祖先。
- `Rep`、`Abs` 与 `typedef` 自己的定理解析不到、不交出去。
- `typedef` 登记的 cases 与 induct 规则在 `typedef` 之后立刻取掉：`cases G`、`induct G` 失败，不会给出提到 `Abs`、`Rep` 的假设。

### 2.2 refinement 与 `(no_type_reuse)`

- refinement 没有自己的类型：它的名字是它 major parent 的类型的缩写，由类型层在同一次调用里声明。
- 例：`'a comm_group` 是 `'a group` 的缩写；`natm = "nat monoid" + assumes …` 的 `natm` 是 `nat monoid` 的缩写。
- Isabelle 读入时展开缩写，所以 refinement 印出来是拥有那个类型的 concept 的名字：`'a comm_group` 印成 `'a group`，`natm` 印成 `nat monoid`；不需要打印规则。
- 类型层的 concept 信息按 refinement 的名字也查得到；"一个类型构造子归哪个 concept"答的是拥有类型的那个 concept。
- 有 major parent、没有新 field 的 concept 写了 `concept (no_type_reuse)` 就拥有自己的类型，不是 refinement；拥有类型的 concept 的规定对它全部适用：
  照本名打印，有 major view 的 projection 与 composite name，有 `C.equality`，是 class `concept` 的实例。
- 例：`concept (no_type_reuse) 'a topology = "'a set carrier_struct" + assumes …` 的类型印作 `'a topology`，有 major view 的 projection `topology.carrier_struct`。
- `(no_type_reuse)` 用在"另一种对象、数据碰巧与 major parent 相同"时；"同一种对象、多几条定律"（`comm_group` 之于 `group`）不写它。不写时是默认的 refinement。
- 写了 `(no_type_reuse)` 之后，major parent 的一个结构不能直接当作这个 concept 的值用；要先用 `concept_instance` 声明一个实例（第 14 节）。

### 2.3 type class `concept`

- class `concept` 只有一个操作 `concept :: 'a ⇒ bool`，就是谓词 `concept`。
- 每个拥有类型的 concept 的类型，由类型层在同一次调用里做成这个 class 的实例（`typedef` 之后接一次 `instantiation`）；类型参数的 sort 照声明的写进 arity。
- 这个类型上 `concept` 的定义：有 major parent 时是 `concept r = concept (C.P r)`；没有时是读第一个分量。
- 这条定义封死，用户引用不到；`instantiation` 留下的辅助常量藏起来。
- "一个类型是不是 concept 类型"就是它是不是 sort `concept`；对一切 concept 类型说话的 lemma 写 `'s::concept`。
- `concept` 也是命令关键字：项与类型里照写 `'a::concept`；外层语法里要这个 class 的名字时加引号（`instantiation … :: (type) "concept"`）。
- 不能以 `concept` 为目标定义实例：没有 `concept_instance x: concept`。

### 2.4 类型参数与类型变量

- 每个类型参数必须出现在某个存着的 field 的类型里，或出现在 major parent 的类型实参里；只出现在被 `where` 给全了的 view 里的，不算用到。
- header 里出现的类型变量（field 的类型里、major parent 与 view 的类型实参里）都必须是类型参数。
- major parent 与 view 的类型实参必须满足那个 concept 对类型参数要求的 sort。
- 这三条在声明任何常量之前查，文案见第 12 节。

## 3. 常量

### 3.1 constructor 与 accessor

- 每个拥有类型的 concept `C` 有一个 constructor，参数依次是第一个分量与各个 field；它藏着，用户看不到。
- 一个结构的规范项是沿 major chain 一层套一层的 constructor，hidden field 在最里面：`group.constructor (monoid.constructor h c m e) i`。
- 带名字的 field `f` 的 accessor 是常量 `C.f`，只作用在 `C` 自己的类型上；匿名的 field 的 accessor 藏着。
- 类型层造的常量（accessor、view 的 projection、composite name）都在必选的 qualifier `C.` 之下，裸短名够不着；块里的短名由 notation table 给出（D 区）。
- constructor、匿名的 field 的 accessor 与封死的定义式放在一段解析不到的内部名字之下；它不是用户可见的名字。

### 3.2 major view 的 projection `C.P`

- 有 major parent `P` 的拥有类型的 concept `C` 有 major view 的 projection `C.P`，就是第一个分量的 accessor。
- 它与带名字的 view 的 projection 是同一种常量；不同的有四处：
  - 它在 header 里没有名字，所以没有短名：不是 notation table 里的名字（D 区文件），不是 header 读取上下文里的变量，不是点号的 field；
    major parent 的名字（field 与 view、块里的 definition、nested concept instance）不加前缀地继承下来；header 里它后面不能写 `where`。
  - 它不动 hidden field：`concept (C.P x) = concept x`（第 4 节）。
  - 读取时自动插入、打印时隐藏（D 区）；它不是 import site（E 区）。
    所以项里带着 projection：major chain 深 d 时，最远的 field 或 view 外面套 d 个 projection；打印把 projection 藏起来之后，一条规则因为 projection 对不上而用不上时，
    印出来的规则与目标里都看不到挡住它的那个 projection，要看时用 `show_concepts`（第 14 节）。
  - 它那一层作为一个分量整个存着，不重建。
- major parent 是 refinement 时（`"'a comm_group" + …`），projection 用写出来的那个 refinement 的名字，类型是展开之后的类型。
- major parent 的名字不能用作这个 concept 的 field 名或 view 名（第 12 节）。
- major parent 在 header 里不写名字，也不能给它起名字。
- major view 的 projection 由类型层在声明时登记成 Isabelle 的 coercion；concept 的 session 不打开 `coercion_enabled`。

### 3.3 composite name

- 拥有类型、有 major parent 的 concept `X`，对它 major chain 上从 `X` 起两个及以上 projection 的每一串，有一个 composite name：名字是那一串最外层 projection 的名字，放在 `X.` 之下。
- 例：`group.semigroup G` 读成 `monoid.semigroup (group.monoid G)`。
- composite name 只是写法：读入时展开；Isabelle 的打印不把它折回；定理、simp、selector simproc 与 Sledgehammer 里都没有它。打印时把一串 projection 印成 composite name，归 D 区。
- 它用 `Sign.add_abbrev Print_Mode.internal` 登记，Isabelle 给 local theory 里的 abbreviation 声明全局常量时用的就是这一种：
  读入时在每种 mode 下都展开，读别的 abbreviation 的右边时也展开；Isabelle 的打印从不把它折回。
  不用 `abbreviation (input)`：它在读 abbreviation 的右边时不展开，用户的 abbreviation 里提到 composite name 时就再也折不回。
- `X` 保留的常量名是 major view 的 projection 与各 composite name 的名字；块里定义常量时查（文案在 A 区文件）。

### 3.4 view 的 projection `C.q`

- `C.q R` 用 view `q` 的 concept `P` 的 constructor 沿 `P` 的 major chain 重建一个值：被 `where` 映射的 view 填声明 `q` 的 concept 这边的项，其余填匿名的 field 的 accessor；
  重建出来的值的 hidden field 是 `True`。
- projection 的定义折叠，不做 simp。`C.q R :: 'a P`，`P` 的 lemma 以 `?S := C.q R` 用上。
- 每个被映射的 field 有一条映射的等式，经 view 的 projection 那一侧在左、经 major chain 那一侧在右，
  如 `monoid.carrier (group.monoid (ring.add R)) = monoid.carrier (ring.monoid R)`；它由 selector simproc 现场合成。
- 没被映射的匿名的 field 没有任何 simp 规则：它唯一的写法是经 view 的 projection 的写法，如 `order.le (ordered_group.ord S)`。

### 3.5 封死

- 下面这些以解析不到的名字绑定，用户引用不到：`Abs`、`Rep`、`typedef` 的定理、constructor、匿名的 field 的 accessor、带名字的 field 的定义式、
  每个类型上 `concept` 的定义、`concept_instance` 定义出的常量与 view 的 projection 的定义式。
- 它们打印成 `??.` 开头的全名；用户写这样的裸名时读成自由变量；不为它们加打印规则。
- concept 类型没有 update、`make`、`fields`、`extend`、`⦇…⦈` 与 `⦇… := …⦈` 写法、split 规则；
  类型层不往 classical reasoner、Induct、Ctr_Sugar、Spec_Rules 登记 concept 类型。
- 带具体内容的值只有两种出处：`concept_instance` 定义出的常量（及其应用）与 `concept` 命令定义的 view 的 projection。

### 3.6 抽象层

- 只有声明一个类型的那个函数知道它的表示（`Abs`、`Rep`、元组）。
- 它为这个类型证出两类定理，之后的证明只用它们，不展开 `Rep`、`Abs` 与定义式：
  - accessor 作用在 constructor 上，取出对应的参数（major view 的 projection 也是一条：`C.P (C.constructor p x …) = p`）；
  - 一个值等于拿它的各个分量重新搭起来的项：`C.constructor (C.P r) (C.f r) … = r`。
- 没有 major parent 的 concept，第一个分量由 `concept` 读出，上面两类定理里 `C.P` 的位置是 `concept`。
- 读一个分量就是把这两类定理实例化，不走 simplifier。
- 比较两个结构的值是否相同：逐个分量读出，各用 selector Simpset 改写两遍（第二遍连以模式开头的值也化开）、再做 β-η，然后比，不展开到范式。
- 这些内部定理不交给用户、不绑用户可见的名字；accessor 定理不挂 `[simp]`。

### 3.7 包的边界

- 类型层只为 concept 服务：声明一个 concept 是一次调用，交回所需的一切；定义一个实例是一次调用。
- projection 的定义、映射的等式、布局、用户可见的相等定理都归类型层；concept 命令不碰原始的 accessor 定理。
- 类型层的证明不用用户的 simpset（上下文里 `simp` 用的那个）：只用固定规则的改写，或换掉规则集的 simplifier（selector Simpset）。

## 4. hidden field 与谓词 `concept`

- 一个结构只有一个 hidden field，在 major chain 最里面那个没有 major parent 的 concept 的第一个分量里；`concept` 读它。
- major chain 上的 projection 不动 hidden field：`concept (C.P x) = concept x`，不带条件；它就是 2.3 那条定义反过来。
- view `q` 的 projection 重建出来的值 hidden field 是 `True`，所以 `concept (C.q ?S)` 不带条件成立；
  声明这个 projection 时，这条事实以名字 `C.q.concept` 登记进 intro table（如 `ordered_group.ord.concept`）。
- hidden field 里存什么：命令把实例的 premise list 交给类型层，类型层把它们拼成合取存下；没有前提时存 `True`，只有一条时就是那一条。
  各种实例的 premise list 是什么，在 C 区文件。
- 实例的 `concept X = …` 这条等式在定义时证出，只留在实例的内部记录里，供命令自己的证明用；不进任何 simpset，没有名字；
  不给用户绑结论是 `concept X` 的 lemma，要时由 `concept_fact` 推出。
- selector simproc 不把 `concept t` 改写成存着的值；用户要 `concept t` 时靠 `concept_fact`。
- 谓词 `concept` 不是点号的 field，不是 notation table 里的名字。
- `concept_holds`：给一个 structure term，它的 hidden field 字面上是 `True` 时交出定理 `concept t`（实例的 structure term、view 的项，外面套着 major chain 上的 projection 也认）；
  hidden field 字面上不是 `True` 的实例交回"没有"。它看字面，不看证不证得出。
- 谓词的定义在 A 区文件：`group S ≡ monoid (group.monoid S) ∧ ⟨group 的假设⟩`；没有 major parent 的 concept 以 `concept S` 开头；
  refinement 是 `comm_group S ≡ group S ∧ ⟨comm⟩`。

## 5. 管 major chain 上的 projection 的函数与查询

- 类型层给一个函数管 major chain 上的 projection，给三样：
  1. 两个 concept 类型之间的那串 projection：给类型 `T` 与 `T` 的 major chain 上的一个 concept `U`，交回把 `T` 的值变成 `U` 的值的那串 projection；`U` 不在链上时交回"没有"。
  2. 一个 structure term 去掉头上那串 major chain 上的 projection 之后的项（问"条件记在哪个结构的 hidden field 里"时用）。
  3. 定理 `concept (V t) ≡ concept t`（`V` 是任意一串 major chain 上的 projection），由各 projection 的 `concept (C.P ?S) = concept ?S` 接起来。
- 查询：一个类型构造子归哪个 concept；一个 concept 的类型构造子；一个常量是不是 major view 的 projection、属于哪个 concept；
  一个常量是哪个 concept 声明的 view 的 projection；一个常量是不是 composite name；一个常量是不是取 field 的 selector。
- 走 `where` 的路径：一段要么是当前所在的 view 的一个 field 或 view，要么是那个 view 的 major chain 上一个 concept 的名字（不带限定）；
  后一种从当前所在的 view 沿 major chain 往上走到那个 concept，这一段指的就是走到的那个 view。
- 从一个 concept 走到它的 major parent 算一步，那个 concept 是 refinement 时也算；经 refinement 才到得了的那一层，两个名字都认
  （`X = "'a comm_monoid" + …` 的结构上，`comm_monoid = t` 与 `monoid = t` 指同一个 view）。
- 走路径的函数交回三样：走到的 view；哪几段是沿 major chain 走的；一共沿 major chain 走了几步。
- 走到的 view 由从结构走到它所经过的那串 projection 指出；走过 major chain 上的名字时，每一步记下一个 `C.P`，
  只有从一个 refinement 走到它的 major parent 的那一步不记（两者同一个类型，没有 projection）；走进一个 refinement 的那一步照记它的 projection（`X = "'a comm_monoid" + …` 的 `X.comm_monoid`；从 comm_monoid 走到 monoid 那一步不记）。

## 6. 实例

### 6.1 实例的值

- `concept_instance` 定义出的常量定义成它的规范项：每个 field 各有一个值，hidden field 是它 premise list 的合取。
- 祖先拥有的 field 在后代的值上读时，先套上到那个祖先的那串 projection。
- 一个 field 经几条路得到值时（直接给的、经映射的、source 给的、family 沿用来的），都与存下的值比较；相同接受，比不出相同的（比出不同或比不出）交用户证（C 区文件第 5 节）。
  - 先照原样比；比不出相同、声明又有条件时（每条 `if`、块的 fact、不定义常量的成员假设的 `concept (a.P 参数)`），在假设这些条件的上下文里再比一次，以这一次为准。
    "值相同"指实例的条件成立时都相同（C 区文件第 5 节）。
  - 【作者 2026-12-27「赞同 "值相同"的意思变成"只要实例的条件成立，值就相同"」；`contrib/concept` 59e11e1】
  - 交用户证的是一条条相等"存下的值 = 给的值"：每边在 selector Simpset 只做 β-η 的地方照原样写，否则写化出的值；比不出时两边都照原样。
    field 按次序，一个 field 里按子句的次序，`aconv` 的重复只留一条；不定义常量的成员也交，证出的定理不用。
  - 类型层定义实例的入口分两步：第一步读 theory、不改它，交出这些相等；第二步收到它们的定理，做其余的事（C 区文件 2.1 的两个命令）。
  - 【作者在 C 区会话 2026-12-27 签：不报错，改交用户证；分成两个命令；`contrib/concept` 5256cd0】
- 比较时得到的写法不同而相等的值，存成实例记录里的等式；证"view 等于 source"的等式时，某个 field 读出的写法与存下的值不同，用它们接上。
  只在条件下才相等的，这条等式里的假设换成 `concept X`（6.4）。用户证出的相等也这样用，算作在条件下才相等的，不论证明用没用条件。
- 类型层定义实例的入口收到的参数都已带类型；没写类型的参数由实例命令连同 `where` 的各条一起推断。

### 6.2 view 由一个项整个给出

- view 由一个项 `t` 整个给出的写法有三种：只沿 major chain 走的子句（`monoid = t`）；`q = t`（header 的 `where` 在内）；family 里所接的成员。
- `t` 的类型可以正是 view 的类型，也可以是 major chain 上更靠后代的类型；后一种由类型层自己套上从 `t` 的类型到 view 类型的那串 projection；没有这样一串就是普通的类型错误。
- 例：`ordered_group` 的 nested concept instance 写 `group = \<S>`，就是 `group = ordered_group.group \<S>`；`ord = g`、`g` 是一个格，就是 `ord = lattice.order g`。
- 只沿 major chain 走的子句与 `q = t` 只设置 field，不带 `t` 的条件：实例的 hidden field 里不放 `concept t`；要带上 `t` 的条件，用户明写一条 `if`。
- 所以 source 那个 view 下面的 field 逐个取：每个 field 的值是"这个 field 的 accessor 作用在（套着到那个 view 的 projection 的）source 上"；source 不整个存作第一个分量。
- family 的成员接在已有成员 `a.P` 上，就是 major chain 上那个 view 的 field 整个取自 `a.P 参数`；hidden field 是新成员自己的。
- 成员的参数是结构时，每个参数套上它自己的那串 projection 再交给 source：`sub.group G H` 的 source 是 `sub.monoid (group.monoid G) H`。
- 接在哪个成员上，先按 concept 与 family 定，不看类型；定了之后，套上 projection 的那个项的类型对不上就报错（文案在 C 区文件），不换一个成员来接。
- family 的其余规则按 view 说（不得插入祖先、common base 必须有自己的常量、一条命令只定义一个常量、theory 合并时的检查），在 C 区文件；类型层为它记 family 的成员。

### 6.3 source

- 一个实例在 major chain 上至多记一个 source；另外每个由一个项整个给出的带名字的 view 各记一个；由 projection 的定义式读出的等式派生的 source 也是 source（6.5）。
- 几条只沿 major chain 走、值相同的子句里，记作 source 的是沿 major chain 走的步数最少的那条，与书写的先后无关；步数相同时取先写的。
- source 按路径（一串 projection，major chain 上的 projection 也算）记；每项记 source 的项（已套上 projection），与"实例成立则 source 成立"的蕴含（有的话）。
- 从 `others = t`（或 concept 后面的 `= t`）认出 source：实例在 major chain 上没有别的 source、`others` 至少补上了一个 field 时，
  类型层沿 major chain 从实例的 concept 自己起往祖先找，取第一个这样的 view Q：Q 里面每个 field 存下的值都与在 `t` 上读出的相同（即离实例最近、最大的那个），
  把 `t` 的对应于 Q 的那个 view 记作 Q 的 source。
  这里与下面两条的"相同"都照 6.1 比：在实例的条件下相同也算，所以认出的 view 可以比不假设条件时大，直到整个实例（后果与出路在 C 区文件 6.1）；
  只认自动比出的相同，用户证的相等不算。
- 实例在 major chain 上已有别的 source（只沿 major chain 走的子句 `P = t'`，或所接的成员）、`others = t`（或 `= t`）至少补上了一个 field 时，
  `t` 套上到实例类型的 projection 之后正好是实例的类型（记作 `V t`）、实例每个 field 存下的值都与在 `V t` 上读出的相同（对不上或比不出就不认，不报错），
  则 `t` 不算 source；实例的记录另存一条 `concept X ⟹ concept (V t) ⟹ X = V t`（`whole_equation`），只给这条声明的 proof obligation 用（C 区文件 6.1、8.4），
  不进 selector Simpset，也不进任何表与搜索。
  【作者 2026-12-22 在 C 区会话批 Fable 的补法：「采用」，范围「放宽（Fable 推荐）」；Fable 报告 `concept_C_core/member_whole_2026-12-22/FABLE_DECISION.md`】
- 带名字的 view 各自从值上认 source：`others` 补上了这个 view 的 field、没有别的 source 盖住它（那条 source 的路径不空、是这个 view 的路径的前缀；整个结构的 source 不算）、
  header 没把它的 field 写成定值、
  它的每个 field 存下的值都与在 `C.q t` 上读出的相同时，`C.q t` 是它的 source，与写了 `q = "C.q t"` 一样；view 里面嵌套的 view 不认。

### 6.4 view 等于 source

- 实例 `X` 在它的一个 view N（`X` 自己也算）上有 source `s` 时，对从 `X` 的类型到 N、或到 N 里面的 view（从 N 再套上 projection 读出的，离整个结构更远，如 N 的 major view）
  的每一串非空的 major chain 上的 projection `V`，有 `V X = V' s`（`V'` 是从 `s` 的类型到同一个 view 的那串 projection）。
- 例：`ring.monoid int.ring = int.monoid`。
- 只存 N 上的那一条；N 里面的 view 上的由普通的同余得到，因为等式两边是同一个类型。
- 条件：
  - 哪一边的 hidden field 字面上是 `True`，那一边的条件当场消掉；两边都是时不带条件；带名字的 view 那一边总是 `True`。
  - 存着"实例成立则 source 成立"的蕴含、用它去掉 source 的条件不添条件时，只带实例的条件：
    `concept (sub.group G H) ⟹ group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`（第 14 节）。
  - "不添条件"指：等式左边本来就要 `concept X`，或 `X` 的 hidden field 字面上是 `True`，或 source 靠只在实例的条件下才相同的值成立（下一条）。
  - source 靠只在实例的条件下才相同的值成立时（6.1，用户证出的相等在内；由它做出的 source 同样），等式带 `concept X`；带名字的 view 只在这种情形多这一个条件。
    蕴含给得出 source 的条件时只带它：`if K: "'a group" and P: "group (pickg K)"` 的 `wk` 得 `concept (wk ?K) ⟹ wrapg.G (wk ?K) = pickg ?K`。
    【concept A 交 Fable 定，`concept_A_audit_2026-12-25/review_insimp/choice_a_fable_report.md`】
  - 其余两边各带各的：`concept X ⟹ concept s ⟹ …`（第 14 节）。
  - source 的条件写在 source 头上的 major chain 上的 projection 下面：nested concept instance 写 `group = \<S>` 时 source 是 `ordered_group.group \<S>`，条件写成 `concept \<S>`；
    命令交来的蕴含 `concept (实例的 structure term) ⟹ concept S` 由此对得上。
- 整个 view `q` 由项 `K` 给出时：`concept K ⟹ C.q X = K`；`K` 的 hidden field 字面上是 `True` 时不带条件。
- source 与实例同一个类型时（hidden field 不是 `True` 的 refinement 成员、走到同一类型的只沿 major chain 走的子句、给出整个结构的 `= t` 与 `others = t`），
  等式是 `X = s`：它不进 selector Simpset，simp 不用它，`concept_fact` 的搜索也不沿它走；同类型而名字不同的实例是不同的结构。
  `X` 的 view 何时改写到 `s` 的 view 上，见 6.6、8.2。
- 这些等式在常量定义出来的那一刻证出，所以在实例自己的 proof obligation 里就能用。
  - 每条 source 存两种形式：两边各带条件的形式；在实例自己的参数上照上面的规矩消过条件的等式。命令交来蕴含时（C 区文件），后者重做一次。
  - 用的时候代入后者；source 的 hidden field 代入后字面上是 `True` 时，再消掉 source 的条件。
    消条件只看项的头常量，字面上是 `True` 的 hidden field 代入后仍是，所以代入后者与在用处照规矩消相同，下面三处除外。
  - 三处照上面的规矩从两边各带条件的形式重做：上下文假设了蕴含时（C 区读 `rewrites`）；实例的 hidden field 代入后字面上是 `True` 时；
    source 在 major chain 上的 projection 下面的项是参数、代入后头上有 major chain 上的 projection 时。
  - 【concept B2 受作者委托定（2026-12-23「2 交给你自决」），`concept_simplicity_audit_2026-12-22/type_layer_fable.md` 第 3 节第 1 步；三处例外是实现时查出的】
- 每条 source 记下它的来历：子句给的记下那条子句的位置（路径的最后一个名字处，与别的报错指向同处；`others = t` 是 `others` 处）；
  family 的成员给的不记位置（成员就是它的项的头）；由 projection 的定义式读出的等式做出的（6.5）记下做出它的最后那条这种等式所在的 view。
  实例的每个 field 的值也照样记下给出它的子句的位置（`others = t` 给的记 `others` 处），取自所接的成员的不记。
  实例命令报 `rewrites` 等式与已有的改写冲突时，第二行由此说改写来自哪里（C 区文件）。
- 实例命令读 `rewrites` 子句时，先把它将要交给类型层的蕴含交来；类型层在那个证明上下文里把它们当作假设，只用来比较项，不存。

### 6.5 由 projection 的定义式读出的等式派生的 source

- 实例把整个 view `q` 交给项 `K`、而 `C.q` 下面有由 projection 的定义式读出的等式时，这种等式从 `C.q X` 下面化到的每一个 view，类型层各记一条 source，是 `K` 下面对应的那个 view。
- 例：`X: group_hom where GA = K` 时，`monoid_hom.MA (group_hom.monoid_hom X)` 的 source 是 `group.monoid K`，
  再下一层 `semigroup_hom.SA (monoid_hom.semigroup_hom (group_hom.monoid_hom X))` 的 source 是 `monoid.semigroup (group.monoid K)`；离 hom 第 j 层的 view 记 j 条。
- 条件照 6.4：从 `K` 到那个 view 的那串 projection 里有带名字的 view 的 projection 时，两边的 hidden field 都是字面上的 `True`，不带条件；
  那串 projection 都是 major chain 上的 projection 时（hom 层级），带 `K` 的条件。
- 存的形状与别的 source 相同：`concept (R X) ⟹ concept (N K) ⟹ R X = N K`，两边的 hidden field 都字面上是 `True` 时不带条件（6.4）。
- 它逐个 field 的等式由上一级 source 的逐个 field 的等式经由 projection 的定义式读出的等式带过来，不重读实例的值；所以上一级 source 证得出，它就证得出，不取决于实例各个值的写法。
- 实例接在 family 的成员上、那一层已有 source 时，那一层的 view 先化成所接的成员，这些 source 不触发：上例的 `X` 接在成员 `Y: monoid_hom` 上时，`monoid_hom X` 先化成 `Y`，`MA Y` 与 `group.monoid K` 仍是同一个 view 的两种写法（第 14 节）。
- 一个实例的 source 对"换名"与"派生"封闭：一个 source 所在的 view 经由 projection 的定义式读出的等式另有一种写法时，照那种写法再记一条。
- 这些 source 先在项上做出、照下面几条挑出要存的，再只证存下的；证它们要用到的、由来的那几条只做逐个 field 的等式。
- 做出来的 source 存不存：
  - 路径还能再换名的不存。
  - 路上（它的路径的一段不空的真前缀上）有一条用户的 simp 用的 source（6.6），而那条 source 的等式在这个实例上不带前提时，不存。
    "不带前提"指：那条 source 的项，以及它的路径作用在实例上的项，hidden field 都字面上是 `True`。
  - 路上的 source 带前提时照存：那个前提证不出时，由这一条接上。
  - 子句给出的 source 都存。
- 同一条路径上做出几条项不同的 source 时，存第一条项的 hidden field 字面上是 `True` 的，没有才存第一条（第 14 节）。
  其中有用户的 simp 用的（6.6）时，只在它们里面挑。
  例：`c` 的 header 写 `h: "('a, 'b) group_hom" where GA = G`、`k: "('a, 'b) group_hom" where GA = G`、`m2: "('a, 'b) hw" where h = h`，
  实例 `x` 写 `m2 = M (transparent)  others = "y M"`；view G 上做出 `group_hom.GA (c.k (y M))`（由从 `others` 认出的 view k，simp 不用）与
  `group_hom.GA (hw.h M)`（由子句 `m2 = M`），存后一条，`c.G (x M)` 化成 `group_hom.GA (hw.h M)`；
  存前一条时 simp 没有等式可用，`c.G (x M)` 不动（`contrib/concept` 3e9ba01；作者 2026-12-27 问是不是 bug，交 concept A 自决：「所以你确定这是一个 bug 是吗？若是，交给你自决了」）。
  理由在用户的 simp 上：子句给出的 view 总改写成它的 source，派生的 source 跟着原来的 source（6.6）；存了 simp 不用的那条，这个 view 就停在原地，
  而它经 h 的写法化到子句的项上，simp 自底向上，两种写法得到两个结果。直接写 `G = K` 的实例本来就这样存。
- 下面说的别名那一类 source，指 6.6 里只在子句透明时用户的 simp 才用的那几种：别名的 source，与从同一条 `others = t`、`= t` 认出的 view 的 source；
  这一类按来历定，不论子句透明不透明。
- 同一条路径、同一个项，既由子句给出的或所接的成员的 source 做出、又由别名那一类 source 做出时，算作由前者做出，两项标记都照前者（6.6 的"派生的 source 跟着原来的 source"）。
  例：`x` 写 `m2.h = "c.k (y M)" (transparent)  others = "y M"` 时，view G 上的 `group_hom.GA (c.k (y M))` 既由子句、又由从 `others` 认出的 view k 做出，算作由子句做出，simp 用它。
  "第一条"按做出的先后：子句给的 source 照书写先后在前；做出的一层层往下做，步数少的在前，步数相同时照所由来的 source 的先后；
  由别名那一类 source 做出的，排在其余全部之后。所以只在几条项都带条件、或都不带条件时，由这个先后定。
  `others` 透明时 simp 两条都用，这个先后只定存哪一条，以及那个 view 的 field 有没有自己的名字（C 区文件 6.4，不看开关）；
  不往后排的话，同一个意思写成 `h = …` 还是 `m2.h = …`，G 的 field 有没有名字就不一样。
  例：`x` 写 `m2 = M (transparent)  others = "y M" (transparent)` 时，G 存 `group_hom.GA (hw.h M)`，G 的 field 没有自己的名字，与 `others` 不透明时相同。
  理由：simp 自底向上，在这个 view 的另一种写法上先把里面那一段用路径较短的那条子句的 source 化掉，得到的就是这一条
  （第 14 节第 23 项的例：`ee.v (gw.c X)` 里的 `gw.c X` 先由不带前提的 `c = ee.lf G H` 化成 `ee.lf G H`，得到 `ee.v (ee.lf G H)`）；改存另一条，这个 view 就有两种化简的结果。
- header 的由 projection 的定义式读出的等式停在一个自己另有这种等式的 view 上的情形，由 7.1 的"view 的由 projection 的定义式读出的等式在声明时也对派生封闭"一条管。

### 6.6 实例的值默认不展开

- 作者 2026-12-18 重开此事，并答了 Q1。全文是 `concept_A_simp_clauses_2026-12-17/revision.md`，评审与两遍核对在同一目录。
  - contrib/concept：e86dbb7 加开关，5e18241 由子句决定开关并给字段等式起名，40503d1 在声明时按展开情况导入。
  - 与 revision.md 不同的两处：实例记录另存每个 field 有没有名字；family 沿用来的 field 在读的那一步改写成成员上的读法，不在声明时存。
- 每个 field 有一个开关，"这个 field 展开"；simp 只把开了的 field 改写成存下的值。
  开关由 `where` 子句后面写的 `(transparent)` 给出（C 区；作者把原先的 `[simp]:` 组改成了这个写法，每条子句各自标）。
- 实例里由别的结构给出的 view（别名以外）不论标没标都按 6.4 改写成它的 source（Q1 选 (a)）。作者认的代价：
  - 有这种 view 的实例，什么都没标也要导入；
  - 给出这种 view 的子句上的 `(transparent)` 不控制这一步改写；
  - header 共享的 field 可能有两种写法，没有 simp 规则说它们相同。
- 别名的 source 和从同一条 `others = t` 或 `= t` 认出的 view 的 source，只有这条子句透明时用户的 simp 才用。派生的 source 跟着原来的 source。
- 每个 field 依次按下面三条定（C 区 3.5）：
  1. family 沿用来的 field 在所接的成员上读，照那个成员的开关。
  2. 存下的值是这个 field 在子句给出的 source 上的读法时，用户的 simp 用这条 source 才把 field 读到 source 上，再照 source 自己的开关。
  3. 其余的 field，给它值的子句里有一条透明就展开。给出 view 的子句的标记在这里有用：
     `carrier = "UNIV"  ord = int.order (transparent)` 里，两条子句都给共享的 `carrier`，第二条透明，`carrier` 就展开成第一条给的 `UNIV`。
- 比较两个值时读全部的值。声明实例时，第一步化简证明义务只对本实例及其 family 的成员读全部的值，别的实例照开关读（C 区 8.4）。
- 有名字的字段等式 `x.f` 直接取存下的值，不看开关。其余改写照开关读。

## 7. header 的 `where` 与 concept 的等式

- 被 `where` 映射的 field 朝声明这个 view 的 concept 的写法改写（3.4）。
- header 的 `where` 落在整个 view 上时，右边若是更靠后代的类型，类型层照 6.2 套上 projection；整个 view 按 field 映射，每个 field 用 selector 读。
- **由 projection 的定义式读出的等式**：header 的 `where` 把 view `q` 下面的一个 view 整个交给项 `r`、而 `r` 的 hidden field 字面上是 `True` 时，
  那个 view 本身有一条不带条件的等式 `N_p (C.q ?S) = r`，朝右改写，在 selector Simpset 与用户的 simpset 里。
  - `N_p` 是从 `C.q ?S` 沿路径 `p` 往下的那串 projection（走过 major chain 上的名字的那几步是 major chain 上的 projection，从 refinement 走到它的 major parent 的那一步不加 projection）；`r` 里的 `\<S>` 换成 `?S`。
  - 例：`group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`。
  - 这种等式记在 view 化简之后的名字上：`where` 写的路径先用路径上各 view 自己的这种等式换到不能再换。
  - 右边的 hidden field 不是字面上的 `True` 时（右边是 `\<S>` 只套着 major chain 上的 projection，hidden field 就是 `\<S>` 的；或 hidden field 不是 `True` 的实例），没有这条等式，只按 field 接。
  - 它由 selector simproc 现场合成，有对应的 fact trigger；在 `concept` 命令于 view 处做自动导入之前已经生效。
- 改写的方向：由 projection 的定义式读出的等式把上层的写法改写成下层的写法，与映射的 field 的等式同一个方向；反过来会与它们绕成环。
- header 的 `where` 给一个 field 的值、而这个值是结构自己另一个 field 的读法时，这个 field 不另存，就是那另一个 field，不算 header 给了定值：
  不论读法经过的是持有那个 field 的哪一个 view 都这样认；一个 view 在两个位置上持有同一个 field 时，两个位置上的读法都认。
  所以实例给这个 field 的值时，不会被当作"header 已经给了值"而拒绝。
- header 里一个 field 被给两次时报错（文案见第 12 节）：同一个 `where` 里一条给整个 view、一条给它下面的 field；同一条路径写了两遍；
  两条写法不同的路径给到同一个 field；或者 field 已由这个 view 的 concept 自己的 header 给出。

### 7.1 hom 层级

```
concept 'a carrier_struct = carrier :: "'a set"
concept ('a,'b) hom = A: "'a carrier_struct" + B: "'b carrier_struct" + f :: "'a ⇒ 'b" + assumes …
concept ('a,'b) semigroup_hom = "('a,'b) hom"
  + SA: "'a semigroup" where carrier_struct = A
  + SB: "'b semigroup" where carrier_struct = B + assumes …
concept ('a,'b) monoid_hom = "('a,'b) semigroup_hom"
  + MA: "'a monoid" where semigroup = SA
  + MB: "'b monoid" where semigroup = SB + assumes …
concept ('a,'b) group_hom = "('a,'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB + assumes …
```

- 每一层有自己的类型，自己声明两端的 view，并用 header 的 `where` 说它们的 major view 就是前一层的两端。
- 一个 group_hom 的值存 9 个 field 加 hidden field：hom 的 `A.carrier`、`B.carrier`、`f`，以及各层两端没被映射的 `mult`、`one`、`inv` 各两个。
- 在变量上，由 projection 的定义式读出的等式使每个 view 只有一种写法，在最下面那一层：
  `monoid.Units (group.monoid (group_hom.GA h))` 化成 `monoid.Units (monoid_hom.MA (group_hom.monoid_hom h))`，monoid_hom 的 lemma 直接用得上。
  实例上也先用这种等式化到下层的名字，再取那里的 source（8.2）。
- view 的由 projection 的定义式读出的等式在声明时也对派生封闭（第 14 节）。
  - 情形：header 的这种等式，它的 view 经过一个自己另有这种等式的 view，停在那个 view 上面。
  - 做法：类型层用实例派生 source 的同一个步骤（6.5），给这个 view 补一条这种等式，把这个 view 的两种写法接起来；反复做，直到没有新的。
  - 例：`concept 'a ee = od: "'a order" + v: "'a ordered_group" where ord = od`，`concept 'a gw = w: "'a ordered_group" + c: "'a ee" where v = w`
    补 `ee.od (gw.c ?S) = ordered_group.ord (gw.w ?S)`。
  - 例：`D = G: "'a group" + h: "('a,'b) group_hom" where GA = G` 补 `monoid_hom.MA (group_hom.monoid_hom (D.h ?S)) = group.monoid (D.G ?S)`。
  - 每条由已有的这种等式组合证出，不读 field；方向与别的这种等式相同。
  - 存哪些：照 6.5 同一个过滤。声明时的这种等式都不带前提，所以存的是路径不能再换名、又不在这个 view 另一条这种等式下面的那些。
    同一条路径上做出几个项时存先做出的那个，先后照所到的那个 view 存下的这种等式的次序；
    两条子句在同一条路径上做出两个项，就是一个 field 被两条子句给两次，声明时报错（第 7 节），所以 6.5 里由子句次序定的情形在声明时不出现。
  - 封闭会停：每一步把一个带名字的 view 的 projection 换成声明得更早的 projection，路径上各 projection 声明先后的多重集严格减小；
    同一个理由说明 simp 与 selector Simpset 不会因这些等式打转。做出哪些等式不取决于子句的次序。
  - 导入在补出的 view 上不做副本，由补出的这种等式右边那个 view 处的副本管（凡系统给了等式的 view 都这样，E 区文件）；补出的 view 的路径照写出来的 view 的路径一样记下。
- group 的规则（陈述在 `group.monoid ?G` 上）在 `group_hom.GA h` 上怎样用得上：
  - concept intro rule：intro table 的补全把它与由 projection 的定义式读出的等式合起来的结果存下（B 区文件）；
  - simp 规则：group 的块里挂 `[simp]` 的，由导入在 `GA` 处做副本，副本导入时已化成下层的写法；theory 层写的、只有一条 concept 前提的，也由导入在 `GA` 处做副本（E 区文件）。
    group_hom 自己的块里照上层写法写的 simp 规则，进 simpset 之前先化成下层的写法（7.2）；
  - intro、elim、dest、iff 规则：导入在 `GA` 处做副本，theory 层写的、只有一条 concept 前提的也做；group_hom 的块里写的，块在自己的结构变量上再做一份（E 区文件）；
  - 按名字用（`rule`、`OF`、`subst`）：要写 `r[xOF …]` 或 `r[of_concept "group (group_hom.GA h)"]`（第 14 节）；
  - 不带这几种声明、也没标 `[concept_export]` 的 lemma 没有副本：simp 之后在 `GA h` 上对不上，只能照上一条按名字用。
- 定义在 hom 上的构造（如像）不带着半群的结构，每一层自己再声明。
- 不想要这条链的库，可以直接在两个群上声明 `group_hom`。

### 7.2 concept 的等式的用处

- 类型层用一个函数列出一个 concept 的等式（由 projection 的定义式读出的等式与映射的 field 的等式）。一个 concept 的定义给出的这些等式算一个声明。
- 用这些等式的有四处。列出来的那个函数只由第一处读；后三处不读它，照 selector simproc 的办法按项去查同样的等式
  （由 projection 的定义式读出的等式；一个 view 上的 field 的值），类型层为此给"这个项里有没有可化的地方"与"把它化掉"两个函数：
  - intro table 的补全（B 区文件）：表里的 concept intro rule 与这些等式合起来的结果存一次。
  - simp 规则先化成下层的写法（第 14 节）：一条 simp 规则进 simpset 之前，它的左右两边各自化成 simp 在一个项上试规则那一刻这个项已有的样子：
    这一边的每个 proper subterm（除它自己以外的子项，head 只带着前几个参数的那一段也算）照这些等式化到不能再化，这一边里没有 β 可约式，而这些等式不用在整个这一边自己身上；
    simp 的 weak congruence rules 原样留着的参数（`if`、`case` 的分支）除外。
    这样左边与目标被 simp 化过之后的写法对得上，右边就是 simp 用过这条规则之后本来会化成的写法。
    - 化由系统的 simplifier 做：simpset 里只有 selector simproc 的那些步（只在 view 的 projection、field 的 projection 处调用）与规则登记处上下文里的 weak congruence rules；
      所以与 simp 自己一样，不进 `if`、`case` 的分支，条件照化。登记时与使用时的 congruence rules 假设相同。
    - 先做一次精确的检查：两边都没有可化的地方（field 在 skeleton 上查不到值的不算可化）的规则原样留下，不起 simplifier；
      一边里没有可化的地方的部分也不起。
    - 整个一边自己不化：simp 在一个项上先试规则、后试 selector simproc，所以左边自己就是一个 view 或一个映射的 field 的规则，照写的就对得上。
      例：左边是 `group.monoid (group_hom.GA \<S>)` 的规则，左边照写的留着。
    - 例（映射的 field 在 head 上）：header 写了 `m: "'a monoid" where mult = op one = unit` 的 concept `wrap` 里，
      `monoid.mult (wrap.m \<S>) (monoid.one (wrap.m \<S>)) x = x` 存成 `wrap.op ?S (wrap.unit ?S) ?x = ?x`。
    - 两边照同一个办法化：只差变量位置的两边（如交换律）化完仍然只差变量位置，simp 照旧按项的次序用这条规则；`[simp flip]` 掉过头来的规则，左边也已经是下层的写法。
    - 只装在用户的 simpset 里，不进 selector Simpset；始终打开，不设开关。
    - 这一步装在 simp 把 fact 做成改写规则的那一步（mksimps）上，清空 simpset 时不留：`[simp]`、`simp add:` 进来的规则先化；
      `[simp del]`、`simp del:` 删除时也照样先化，删的正是存下的那一条；`simp only:` 清空了 simpset，用写的原样。
      删除与使用一样假设 congruence rules 与声明时相同；不同时删不掉，见第 14 节第 24 项。
    - The steps are those of the selector simproc in the user's simp (8.2), so on an instance too (contrib/concept f4cd257):
      a field of an instance is replaced by its value where the switch opens it (6.6); a field taken over in a family is read on the member; a view becomes its source where the user's simp uses that source.
      A request (8.1) has no effect here.
      Example: after `concept_instance mon0: mon where carrier = "UNIV :: nat set" (transparent) …`, the `[simp]` rule `tag (mon.carrier mon0)` is stored as `tag UNIV`.
    - A step without premises is taken in every rule. A conditional view is a view of an instance whose equation with its source has premises `concept _` (6.4).
      That step is taken only in a rule that is walked: its variables are fixed and its premises assumed, and the step is taken where the context then proves its condition.
      The premises close the conditions only; they are no rewrite rules for the two sides.
      Example: with `nrm` an alias of `subg` that is an instance under a condition, `grp (nrm G N) ⟹ f (grp.mon (nrm G N)) = c` is stored with `f (grp.mon (subg G N))` on the left.
      - Walked: a rule that is not made of a premise that simp itself assumed, if it has premises or has no schematic variable.
        A premise that simp assumes is never walked, with or without premises of its own: `simp`, `simp (asm_lr)`, `clarsimp`, `auto`, `force` and `fastforce` simplify it themselves, under its own premises, before they use it.
        What counts as such a premise is what the simplifier says (`Simplifier.assuming_prem`): a fact that `using` inserts is one, and so are the premises of a subgoal that a solver works on;
        a rule given explicitly, as by `simp add: h`, is walked whatever its hypotheses (contrib/concept d8ad879).
      - A rule without a conditional view in its conclusion, also after the steps without premises, is not walked; this is asked first, by the theory alone.
      - 【作者 2026-12-31「我们可以把 the rule 的 variables 固定了然后 premises 假设进来吗？」，2027-01-01「选收窄版」；
        which premises count as assumed by simp: a Fable agent, `concept_C_normalize_2027-01-02/decision_fable_test_c_scope.md`】
    - A rule of which the simpset takes nothing as it is written, such as `A ⟹ A`, stays as written, so that the simpset leaves it out as it does without this step
      (a Fable agent, 2027-01-02, `concept_C_normalize_2027-01-02/decision_fable_given_rules.md`).
    - The test "does a step apply in this term" and the conversion are a wider pair than the one that the notation tables and the import read: those use the equations of the concepts alone.
      The steps of the concept equations (`concept_equation_conv`) and those of `normalized_rules` have two simpsets, made by one function:
      one simpset with the set of steps on the context was slower for the first (300 applied fields in a term: 2.4 ms against 3.6 ms), since its simproc is also called at the left sides that only the second needs.
    - 化完两边成了同一个项的那条规则原样留着（左边是照上层的写法写的，就永不触发）。
    - simpset 里看到的是下层的写法；`simp only:` 用的是写的原样。
    - 证明里带假设的 fact 也先化：simp 每次调用把它假设的前提做成改写规则时同样化（作者 2026-12-13 定：先有精确的检查，再收这一支，每条前提的时间列出）；
      每次 simp 调用、每条前提都付这份时间（第 14 节第 18 项）。这样的前提只走不带前提的那些步。
  - 块在 concept 自己的结构变量上导入时，挑出要改写的 note（E 区文件）。
  - notation 表的条目存下之前照这些等式化，再做 β、η 化简；不用实例的等式（D 区文件 3.1）。
- 实例的等式（view 等于 source；selector 在实例上的值）也由类型层按需交给补全，与 selector simproc 给的相同：
  项上有由 projection 的定义式读出的等式的 source 不交，那里 simproc 用这种等式（8.2）。什么时候打开在 B 区文件。

## 8. selector Simpset 与 selector simproc

### 8.1 selector Simpset

- selector Simpset 是类型层维护的内部 simpset，没有用户可见的名字；用户只经 `[concept_import_simp]`（E 区文件）往里加、减规则。
- 它的起点：清空的 simpset，加 `HOL_basic_ss` 的两个 solver，加包加载时 Main 里那些让每个参数都能被改写的同余规则（`if`、`case` 的同余规则不在内），
  加 HOL 的一组固定规则：去掉值带来的 `UNIV`，与由此留下的 `True`、`False`（51 条，清单与取舍的标准在 E 区文件 6.6）。
  - 固定规则是 HOL 的 lemma 或它们的实例，不另起名字；`[concept_import_simp del]` 删得掉它们。
  - 不收 Pure 层的 `True_implies_equals` 一类：simplifier 在 `⟹` 上也改写，会删掉顶层的前提、挪动 consumes 的位置。
- 它里面有（实例的值和 source 照 6.6 取）：
  1. selector 读实例上展开的 field，给存下的值：`group.inv int.group = uminus`；经 projection 读也一样。
  2. 被 header 的 `where` 映射的 field 朝声明这个 view 的 concept 的写法改写；由 projection 的定义式读出的等式（第 7 节）。
  3. 实例的 view，有这次能用的 source 时，等于 source（6.4、6.5、8.2）。
  4. 每个 major view 的 projection 一条 `concept (C.P t) = concept t`，朝右改写，声明 concept 时加进去。
  5. 各实例的 `rewrites` 等式（8.4）。
  6. concept 的 mksimps handler（把 simp 的局部假设交给 assumption destruction），手工装进来。
  7. `concept_condition`：一个不安全的 solver，用 `concept_fact` 的搜索证 `concept _` 条件；调用者要求时（下面的 request），任何 concept fact 的条件都证。
     搜索里可以用带条件的规则。
- 它的 subgoaler：规则的条件是不带 schematic 变量的 `concept t` 时，simplifier 手边有一条前提正是它就用那条前提证掉，否则照原样交给 solver，
  不先用 selector Simpset 改写（搜索自己把目标化成 selector-normalized form）；别的条件照 HOL 的 `asm_simp_tac`。所以 `simp_depth_limit` 不管这种条件。
  用户的 simpset 不变。代价在第 14 节第 26 项。
  【Fable agent 定，作者把代价交 Fable agent 逐项判：「先让 Fable subagents 看一下…否则就让 subagents 自决吧」；`contrib/concept` 09ca180】
  - 调用者要求时，不带 schematic 变量的任何 concept fact 的条件都这样处理，不只 `concept t`。
    认 concept fact 用的是用户的 solver `concept_fact` 的同一个判断：命题头上的常量是某个 concept 的 concept predicate。
    【作者 2026-12-28 在 E 区会话批：「可以，照这个改」；2026-12-29 签收代价（第 14 节第 26 项）；`contrib/concept` 17c4afe】
- 不在里面的：source 与实例同类型时的 `X = s`；把 simp 规则先化成下层写法的那一步（7.2）；
  用户的 simpset 里那个把 concept fact 当条件去证的 solver `concept_fact`（selector Simpset 里只有 `concept_condition`，只证 `concept _`；调用者要求时也证别的 concept fact）。
- 类型层自己放进去的等式只带 `concept _` 条件；`rewrites` 等式带着实例的 concept fact 与用户写的前提。
- ML 层的用户可以往里加规则，带不带条件由他负责。
- 第 1 至 3 项的 selector simproc 与第 4 项的规则也在用户的 simpset 里：用户的 `simp` 照 6.6 把实例的 view 化成它的 source
  （导入的副本因此与用户 simp 出来的形式一致），把 `concept (group.monoid G)` 化成 `concept G`。
- 所以 simp 过的 fact 说的是 source：`monoid (group.monoid (group.sub G H))` 化成 `monoid (sub.monoid (group.monoid G) H)`，带的是 source 的 hidden field，
  不再填得上 `concept (group.sub ?G ?H)`，xOF 在那里失败（第 14 节）。
- 用法：selector Simpset 只经类型层几个有步数上限的入口用：改写一个项、一个 conversion（另有把命题前提也化简的一种）、一个 tactic、化简一条定理；
  入口把调用处 simplifier 的前提带进来。
- 用它的：导入时改写副本、模板实例的后处理（B 区文件）、assumption destruction、算 selector-normalized form、`concept_instance` 的 stage one、实例里比较几条路来的值。
  - 导入做副本与模板实例的后处理用同一个入口 `selector_simplify_fixed`：化简一条定理，其 schematic 变量在化简期间固定，不出声；
    剪掉 `True` 前提（`prune_true_premises`）与在前提下改写几个项（`selector_simplify_terms`）也是两者共用的类型层函数。
- request：调用者可以对一次运行提两种要求，放在交给入口的 context 上：
  - 照常量读出实例的值（6.6）：只给结果不存成规则或 form 的运行；
  - 把作为条件的任何 concept fact 都交给搜索（上面的第 7 项与 subgoaler）：`selector_simplify_fixed` 要，所以副本与模板实例都是（E 区文件 6.4 第 3 步）。
    【模板实例照副本要：B 区的 Fable agent 代作者定（`concept_template_rules_record/decisions/TR1/REPORT_fable_2026-12-29.md`）；`contrib/concept` 32fc47a】
  - 要求只管这一次运行：这次运行里 simplifier 自己去证条件仍算这次运行，带着要求；这次运行里再启动的入口不带要求；收尾（closing）两种都没有。
  - 所以一次运行里启动的搜索，不论这次运行带什么要求，结果都一样，搜索缓存的键也不必含要求。
- 另有一个 conversion `meta_true_conv`，不用 selector Simpset，也不经 simplifier，所以不计步：自底向上，用 HOL.thy 的
  `True_implies_equals`、`implies_True_equals`、`False_implies_equals`、`implies_False_swap` 与 Pure 的 `triv_forall_equality`，
  在给它的项里各处（前提里面在内）去掉 `True` 前提，把结论为 `True` 的蕴涵与前提链上任何位置有 `False`、链尾是 `Trueprop` 的蕴涵化成 `True`
  （`False` 前提照 HOL 的 simproc `eliminate_false_implies` 的做法处理），去掉不出现的 `⋀`。
  项里没有这些可改之处时（`has_meta_true_redex`）立即返回。
  由调用者决定用在哪里：导入与模板实例的后处理在每个前提上用，再按位置剪掉 `True` 前提（`prune_true_premises`；E 区文件、B 区文件）；
  `concept_instance` 用在留给用户的子目标上（C 区文件）；
  B 区用在条件上。
- 步数上限：选项 `concept_selector_simp_step_limit`，默认 150。
  - 只有 selector Simpset 的运行计步，起点里的固定规则在内；类型层不经 simplifier 的改写（如 `meta_true_conv`）不计。
  - 嵌在一次运行里的运行共用最外层那次的上限。
  - 到达上限的那次运行算作"没有结果"，不报错；选项 `concept_fact_trace`（在类型层声明）开着时印两行 trace（第 12 节）。
  - simplifier 的 loop detection 在这些运行里开着：`put_selector_simpset` 在这次运行的 context 上把选项 `simp_loop_detection` 定成 `"skip"`，
    不管交给入口的 context 里是什么（这个选项的默认值是 `"none"`），所以一个 form 不随它在哪里做出而不同。
    改写成环时，这次运行停在环里最小的项上，接着做下去，不必走到上限；项在自己的结果里再次出现时，这次运行算作"没有结果"。
    收尾（closing，B 区文件）用的 simpset 也一样定成 `"skip"`（`put_closing_simpset`）。
    ML 层往 selector Simpset 里加的 procedure 要满足 loop detection 的前提（generic_mksimps 的 README，"Loop detection"）。
    【E 区的 Fable agent 代作者定（`concept_E_import/loop_detection_20261229/plan_fable.md`），收尾一行由 B1 选定；`contrib/concept` e36eca3】
  - 环的警告只在入口拿到的 context 可见时印，收尾也一样。入口照传调用处的 context，印不印由调用处定：导入做副本时传不可见的（E 区文件 6.4）。
- 有缓存的只是"一个 selector 在一个结构上读出什么"：缓存随垃圾回收失效，不进 heap；也记"这个键没有值"。
  view 的等式（source 的等式、由 projection 的定义式读出的等式）每次现造。
  缓存里的等式只由代入与传递造出，不走 simplifier、不起搜索；所以一条等式取现成的还是现造的，外面的上限计到的步数相同。
  - 一条"没有值"记在定义这个键里的常量的那个 theory 上，对每个 import 它的 theory 都有效。
  - 键里的变量与类型变量都按出现的次序重新起名，每个实参各用一个变量：只差变量名、或只差哪几个实参碰巧相同的两次读用同一条。
- 另留着的只有"simp 规则先化成下层的写法"那一步（7.2）用的 simpset，随 theory 存，不是进程里的全局量：
  只含 simproc 的那一份在登记一个常量之后重做，几个父 theory 用的是同一份时沿用；
  加上 congruence rules 的那一份每个 theory 留最近的一份，congruence rules 不是同样的几条定理时重做。

### 8.2 selector simproc

- 每个 selector 与每个 view 的 projection 注册一个 simproc，模式是 `c ?x`（`c` 是那个 selector 或 projection）；field 的类型是函数类型的另注册带全部参数的模式。数量与 field 与 view 的总数成线性。
- 触发后看参数的头，现场合成对应的等式（8.1 第 1 至 3 项）；任何一步对不上就立刻返回"不处理"，不做内核操作。
- view 的 projection 作用的地方，先查由 projection 的定义式读出的等式；没有才按 6.6 取"view 等于 source"的等式。
  - 由 projection 的定义式读出的等式不带条件，先用它挡不住什么：化到下层的名字之后，那里存着同一条 source（6.5 的封闭）。
  - 没有 source，或这次不读这条 source（如通常改写时别名的子句不透明），都算取不到。
  - 取到了带条件的等式，条件证不掉时，这一处不改写。
  - 实例命令判 `rewrites` 等式时看左边的第一步（C 区文件），所以左边是一个 view 的上层名字时比的是这条由 projection 的定义式读出的等式：
    带条件的实例上，条件证不出的等式写在上层名字上被拒、写在下层名字上照收；冲突的报错第二行说那条改写来自 concept。
- 有名字的 field 等式在声明实例时生成一次，按 `x.f` 读时移到当前 theory（C 区 6.4）。它不挂 `[simp]`，也不为 field 生成同余定理。
- selector simproc 同时装在用户的 simpset 与 selector Simpset 里；每个 `simp` 里每个 selector 应用都会先查一次。
- 谓词 `concept` 不在其列。
- 合成出带 `concept _` 前提的等式时，原样交给 simplifier 作带条件的改写；条件由 simplifier 的 solver 照原样去证（selector Simpset 里经 8.1 的 subgoaler）
  （selector Simpset 里是 `concept_condition`，用户的 simpset 里是 `concept_fact`）；证不掉时这一处不改写。这是尽力而为，没有完备性保证。
- 值"以模式开头"的 field：simproc 不给原样的等式；参数是显式元组、个数正好是这个 field 声明的参数个数时，给化开之后的结果。
  - 怎样判"以模式开头"：设这个 field 在结构之后取 n 个参数。把值的 head 作用在 n 个变量上往下走：做 β；
    单构造子的 case 碰上显式的构造子应用时化开，`let` 里的也算；这样的 case 或 let 的模式落在某个参数的一部分上时"卡住"。走到卡住为止的值算以模式开头。
  - 所以这些写法都算：模式 λ、把参数拆开的嵌套的 `case`、`let (a, b) = x`。
    只是把几个参数并成元组再原样拆开的（`λx y. case (x, y) of (a, b) ⇒ …`）不算：它不拆任何一个参数。
    对值以模式开头的 field，simp 不单独改写 `monoid.mult s`，`[[concept_selector "monoid.mult s"]]` 不给等式；有名字的等式仍可由 trigger 交出（8.3）。
  - 对不是参数的一部分的项做的 case 不拦等式；夹在两个模式之间时，化开的结果里可能有嵌套的 `case`。
  - 元素的类型是函数类型时，落在声明的参数个数之外的参数上的模式照写的给出：`[[concept_selector "monoid.mult s f g (a, b)"]]` 报 `No selector equation for …`；
    trigger 交给 Sledgehammer 的是没有作用在 `(a, b)` 上的那条等式（`[[concept_selector "monoid.mult s"]]`）。
  - 这种 field 用 `concept_selector` 拿化开后的等式，只在它声明的参数个数上有。
  - 不认的（照旧原样给出）：几个构造子的模式；对算出来的项做的 case；普通的 `let`；不在值的 head 上的 case；别的算子下面的模式 λ。
- 用 `concept_selector` 拿 simproc 合成的等式（8.3），与用 `x.f` 拿字段存下的等式（6.6）不同。
- 凡是由 simproc 交出的等式（selector、view 的 projection、由 projection 的定义式读出的等式、view 等于 source），都有对应的 Sledgehammer fact trigger。

### 8.3 attribute `concept_selector` 与 Sledgehammer 的 trigger

- `concept_selector` 按名字拿 selector simproc 合成的等式，右边再由 selector Simpset 化简（不另外假设什么，前提照留）。三种写法：
  1. 挂在 fact 上：`h[concept_selector f]`，就是 `[[concept_selector "f t"]]`，`t` 是从 `h` 读出的 structure term；`f` 可以是 major view 的 projection：
     `int.group[concept_selector group.monoid]` 给出 `group.monoid int.group = int.monoid`。
  2. 把项写进去：`[[concept_selector "monoid.carrier (group.monoid (ring.add R))"]]`，写法与 `[[concept_fact "P"]]` 同一种；
     structure term 上没有现成的 concept fact 可挂时（`R` 是变量）用它。
     例：`m.of G H` 由具名子句整个取自 `group.sub G H`。这条子句透明时，`[[concept_selector "monoid.carrier (m.of G H)"]]` 先读到 `monoid.carrier (group.monoid (group.sub G H))`；
     `group.sub` 的 `carrier = H` 也透明时，右边再化成 `H`，给出 `monoid.carrier (m.of ?G ?H) = ?H`。
  3. 把一个实例自己写进去：simproc 什么都不给、而这个项是一个实例、它与它的 source 同一个类型时，给它与 source 之间的等式，实例在左。别名的子句不透明也给：
     `[[concept_selector "sub.comm_monoid G H"]]` 给出 `concept (sub.comm_monoid ?G ?H) ⟹ sub.comm_monoid ?G ?H = sub.monoid ?G ?H`；simp 仍不用这条等式。
- simproc 在所给的项上什么都不给、也没有第 3 种等式时，报 `No selector equation for "…"`（第 12 节）。
- 挂在 fact 上的写法从那条 fact 读不出 structure term 时，报第 12 节的两行。
- selector 与 fact 的 structure term 类型对不上时，报 Isabelle 自己的类型错误。
- Sledgehammer 经一个 fact trigger 得到合成的等式：目标里有 selector 或 view 的 projection 作用在任何 structure term 上（含块里的 `\<S>`），
  或有 `concept_instance` 定义出的常量时，产出候选。
- 有字段等式 `x.f` 且 `concept_selector` 不给等式或给的是同一条定理时，trigger 用 `x.f`。
  否则用第 2 种写法 `[[concept_selector "项"]]`；项用读得回来的方式印，没有读得回来的文字时不交这条候选。

### 8.4 `rewrites` 等式

- 实例上用户写的 `rewrites` 等式，存下之前只把左边 head 常量的各个参数用有上限的 selector Simpset 化一遍；head 上的应用、右边、前提照写的留着。
- 化参数用的 selector Simpset 是加进本实例自己的 `rewrites` 等式之前的那个。
- 每条等式按整个左边判，不论哪个实例声明它、左边是不是它自己的 view（规则在 C 区文件 8.2，文案在 16.7）：存下的左边用有上限的 selector Simpset 整个化成 selector-normalized form，
  - 与右边整个化出来的是同一个项：多余，发一条 warning 并忽略：不登记为 simp，不进 `x.rewrites`，没有 proof obligation；
  - 类型层给的等式在左边的头上把它改写成了另一个项：冲突，声明时报错；第二行照 6.4 记下的来历说那个改写来自哪里。
    类型层给的等式是 selector simproc 给的四种：实例的 source 的等式、由 projection 的定义式读出的等式、header 的 `where` 映射的 field 的等式、selector 在实例上的值；
    别的 `rewrites` 等式不算；
  - 其余照收。
- 这样存下的等式印出来的左边不是用户写的样子（第 14 节）。

## 9. `C.equality`

- 每个拥有类型的 concept 有一条 `C.equality`；refinement 用拥有那个类型的 concept 的（比较两个交换群用 `group.equality`）。
- 形状：前两个前提是 `C x`、`C y`；然后逐个列 major chain 上每一层的每个带名字的 field、每个带名字的 view 整体的相等；
  hidden field 不在其中，由 `C x`、`C y` 保证两边都为真。
- 例（项的写法；印出来时 field 里的 major chain 上的 projection 照 D 区的规则隐藏）：
  ```
  group.equality: group x ⟹ group y ⟹
    monoid.carrier (group.monoid x) = monoid.carrier (group.monoid y) ⟹
    monoid.mult (group.monoid x) = monoid.mult (group.monoid y) ⟹
    monoid.one (group.monoid x) = monoid.one (group.monoid y) ⟹
    group.inv x = group.inv y ⟹ x = y
  ```
- 有带名字的 view 时，view 整体相等算一个前提，如 `ordered_group.equality` 里的 `ordered_group.ord x = ordered_group.ord y`；匿名的 field 由此包含进来。
- 挂 `[intro?]`：不带参数的 `proof`、`rule` 会选中它；不挂 `[intro]`、`[intro!]`，`auto`、`blast` 不自己用它。
- 类型层交给包的是以 `concept ?x`、`concept ?y` 为前两个前提的那一条；包把它们换成 `C ?x`、`C ?y` 并挂 attribute。

## 10. 代码生成

- 只做两步：constructor 声明为 code datatype 的构造子；accessor 定理声明为 code equation。每个类型上 `concept` 的定义是它的 code equation。
- 类型层声明的每个常量（accessor、view 的 projection、`concept_instance` 定义出的常量）都有 code equation，parameterized concept instance 除外；它不可执行。
- 参数表为空的 concept instance 照样可算：`value "monoid.mult int.monoid 2 3"`。
- 不做 `equal` 的实例，不做 quickcheck 的生成器。

## 11. 与别的区的接口

- 读取与打印（D 区）：第 5 节的查询；major view 的 projection 登记为 coercion；composite name；
  header 的读取上下文里 `\<S>` 的类型是 concept 自己的类型，继承来的 field 名与 view 名代表经 major chain 上的 projection 读出来的项（`monoid.carrier (group.monoid \<S>)`）。
  点号写法现在不启用。
- 搜索与 activation（B 区）：
  - 第 5 节的三样；concept 信息的 view 的表里列着 major view（它在 header 里没有名字）。
  - concept 谓词的定义里（A 区文件），拥有类型的 concept 的 major parent 那条合取（`group S ≡ monoid (group.monoid S) ∧ …` 的第一条）是说经 projection 取出的 view 的那一种；
    refinement 的那条（`comm_group S ≡ group S ∧ …` 的 `group S`）说的是同一个结构，是 `concept_entailment` 里的一条 entailment。
  - 键由搜索从 structure term 的头读，类型层不给键。
  - 给 activation 的闸的查询：
    - selector Simpset 能不能在这个项自己身上（参数照原样）改写它，"在它身上"含在它的头带着前几个参数的那一段上：
      头是 view 的 projection 时，看这个项有没有 source 或由 projection 的定义式读出的等式、有没有别的条目的左边可能对得上它；头是别的常量时，看有没有条目的左边可能对得上它。
      "可能对得上"：左边的头是这个常量、类型对得上，且把项截到左边的参数个数之后 `Term.could_unify` 说可能（C 区 conflict_strengthening 方案 3.2，contrib/concept 11067d3），
      左边的每个常量都在截出的项里、类型是左边里那个类型的实例；
    - selector Simpset 把一个项化成什么会不会随上下文变：项里有带 source 的实例常量；或把项做 β 化简后，
      在 abstraction 之下、每个头是常量的作用及其参数上（与闸自己走的项相同），有带前提的改写规则、别的 procedure 或会做假设的 congruence rule 的左边可能对得上；
    - selector simproc 之外有没有条目的左边全由给定的常量组成；
    - 一个 structure term 是不是 selector simproc 拆不开的项：既不是作用在全部参数上的实例，也不是作用在一个结构上的 view 的 projection（major view 的 projection 也算），
      如变量、不是实例的常量。
    "会不会随上下文变"只看交给它的那一个项（闸只拿记下的 selector-normalized form 去问），不看化简途中碰到的项；闸因此接受的损失，就是 B 区文件讲闸的一节里"闸接受的三种损失"。
  - 列出一个 concept 的等式的函数 `concept_equations`，与按需给出一个实例的等式的函数 `instance_equations`（7.2）。
  - 带前提的定理化成 selector-normalized form 时"先不放前提化一遍"的入口：selector Simpset 的 subgoaler 第一次要去证条件时就停下；
    一次都没有去证时，这个不放前提的结果成立，否则交回"没有"，由调用方放上前提重化。
    一律放前提的情形：selector Simpset 里有 selector simproc 之外的 procedure（congproc 也算）或有 extended rule
    （extended cong 的规则、关系的 simp 规则、solver slot 里的项都算）；外面开着包的步数或目标数的计数；导入在数它起的搜索。
    The loop around it, over the premises of a theorem in turn and then its conclusion, is one function of the type layer (`premises_in_turn`):
    the form in which the search stores a theorem and the walk of a simp rule (7.2) both use it.
- 语义搜索（`contrib/Semantic_Embedding`）与 E 区：值表 `values_headed_by`、同一个结构的几个名字 `equal_parts`，见 `CONCEPT_A_GOAL_MATCHING_PLAN.md` 第 2 节。
- 实例（C 区）：定义实例的入口（`where` 的子句表）；一条子句的路径所期望的类型；从 `others = t` 推断类型参数；
  一个 concept 的 major chain 上拥有类型的各个 concept；实例的参数交到 family 某个成员手上时的样子；family 的成员的记录；view 等于 source 的等式；
  读 `rewrites` 时假设蕴含的入口；交来"实例成立则 source 成立"的蕴含的入口；
  selector simproc 在一个项的头上（只带前几个参数的头也算）做的那一步：它的等式，连同这条等式来自哪里（6.4 记下的来历）：
  - 某个实例的声明里的一条子句（实例与子句的位置），实例的 source 与 component 的值都是这样；
  - 某个实例：source 或值取自所接的成员时，是那个成员；
  - 某个 concept：由 projection 的定义式读出的等式，以及 header 的 `where` 给出或映射的 field。
    从 selector 往里读，第一个给出或映射这个 field 的 header 就是；只是存着这个 field、header 没有说它的 view 不算。
    所以 `order.carrier (ordered_group.ord X)` 来自 concept `ordered_group`，`X` 是实例时也是。
- 导入（E 区）：一个结构里由别的结构给出的 view（header 整个给出、有由 projection 的定义式读出的等式的；实例取作 source 的只沿 major chain 走的子句给出的），导入在那里跳过相应的 note；
  selector Simpset 的初值单独导出，供导入另起的 simpset 用。导入不做 case 分解：用模式写的 field 值在副本里与在用户的 simp 里一样，只由 8.2 的规则管。

## 12. 用户可见的文字

对所有文案都适用的规则在公共文件讲文案的一节：报错、warning 与 trace 的行末都不带句号；单复数按个数算，不写 `(s)`；句中的名字与项加双引号；`⌂` 在后引号之后，指向用户写的那一处。

声明时（在声明任何常量之前查）：

- 类型变量不是类型参数：
  `Extra type variable 'b in concept "foo": every type variable must be a type parameter of the concept`
  `Extra type variables 'b, 'c in concept "foo": every type variable must be a type parameter of the concept`
- major parent 或 view 的类型实参不满足 sort（引号里照 Isabelle 印类型的样子印那一项的类型）：
  `Ill-sorted type "'b ordmon" in concept "foo": 'b does not have sort order, as the type parameter 'a of "ordmon" requires`
- 类型参数哪儿都没出现：
  `Unused type parameter 'b of concept "foo": a type parameter must occur in the type of a component`
  `Unused type parameters 'b, 'c of concept "foo": a type parameter must occur in the type of a component`
- 类型参数只出现在被 `where` 给全了的 view 里
  （例 `concept ('a,'b) pl = "'a group" + x :: 'a + o: "'b order" where carrier = "UNIV"  le = "λx y. True"`），四版：
  `Unused type parameter 'b of concept "pl". Although 'b occurs in the type of the component "o", every component of "o" that uses it is assigned by "where"`
  `Unused type parameter 'b of concept "pl". Although 'b occurs in the types of the components "o", "p", every component of "o", "p" that uses it is assigned by "where"`
  `Unused type parameters 'b, 'c of concept "pl". Although 'b, 'c occur in the type of the component "o", every component of "o" that uses them is assigned by "where"`
  `Unused type parameters 'b, 'c of concept "pl". Although 'b, 'c occur in the types of the components "o", "p", every component of "o", "p" that uses them is assigned by "where"`
- 两种都有时一个错误里印两行，哪儿都没出现的那一行在前。
- 保留的 field 名或 view 名（`others`、`\<S>`）：
  `Illegal component name "others" in concept "foo": this name is reserved`
- field 或 view 叫 major chain 上一个 concept 的名字（直接的 major parent、经 projection 到达的祖先、经 refinement 才到达的祖先三种情形同一句；命名规则的其余几句在 A 区文件）：
  `You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of "X"`
- 兜底的（经 `concept` 命令通常先由命令或 Isabelle 的类型读入报错）：
  `Duplicate definition of concept "foo"`
  `Duplicate component "carrier" in concept "foo"`
  `Duplicate components "carrier", "one" in concept "foo"`
  `Unknown parent concept "bar" in concept "foo"`
  `Bad number of type arguments for parent concept "bar" in concept "foo": 2 given, 1 expected`

header 的 `where`（路径从新 concept 算起，接上用户在这条命令里给 view 起的名字）：

- 同一条路径写了两遍：
  `The component "ord.carrier"⌂ is specified twice`
- 两条写法不同的路径给到同一个 field，或一条给整个 view、一条给它下面的 field
  （一条子句给出整个 view、而 view 里两个 field 是同一个 field 时同一句式，两条路径各是子句的路径接上 view 内的路径）：
  `The component "og.carrier" is specified twice: by "og.carrier" and by "og.ord.carrier"⌂`
- field 已由这个 view 的 concept 自己的 header 给出（直接给或经 view 给）：
  `The component "x.ord.carrier"⌂ is already specified by "og2" itself as "UNIV"; it cannot be specified again`
- `where` 的其余文案（路径找不到 component、右边类型不符、右边用了后面的或未定义的名字、类型没定下来、循环引用）在 A 区文件。

`concept_selector`：

- simproc 在所给的项上什么都不给，也没有 8.3 第 3 种等式（引号里是用户写的那个项）：
  `No selector equation for "monoid.mult G"`
- 挂在读不出 structure term 的 fact 上（`⌂` 指向用户写 `concept_selector` 的地方；引号里是那条定理的陈述）：
  ```
  Not a concept fact: "?t = ?t"⌂
  The expected form is "C t", such as "group int.group"
  ```

family 的成员与被沿用的成员类型对不上：由类型层印，全文与各种情形在 C 区文件讲 family 文案的一节。

步数上限的 trace（只在 `concept_fact_trace` 开着时印；数是选项的值，单复数照数算；第二行印这次运行当时在化简的项或命题）：

```
the selector Simpset stopped: it reached its bound of 150 simplifier steps
  simplifying: monoid.mult (f G)
```

## 13. 原则

- concept 的设计里不做取巧的检查；这类检查放到 TAT。
- 类型层的 ML 调用者可信：照接口的约定用，类型层不为他们加防御性检查；违约由内核兜底。
- view、projection、规范项是内部用词。对用户，major parent 说 parent，header 里带名字的项说 component；规范项不对用户说（公共文件讲文案的一节）。

## 14. 已接受的代价

1. 封死的名字打印成 `??.` 开头的全名；用户写这样的裸名时读成自由变量。
2. 目标里有 concept 类型的变量时 `quickcheck` 报错（`nitpick` 可用）；concept 类型没有 `equal` 的实例。
3. parameterized concept instance 没有 code equation，不可执行：`if` 的条件是证明义务，不是运行时要算的检查；生成代码时报没有 code equation。
4. 每个 `simp` 里每个 selector 应用都会先查一次 selector simproc。
5. 用户不能给合成的等式起名字，在证明里只能写 `simp`，按名字拿要用 `concept_selector`。
6. 带条件的 selector 等式只尽力消条件，消不掉时那一处不改写。
7. 库在包加载之后为自己的常量声明的 `[cong]` 规则到不了 selector Simpset。
8. 对一切 concept 类型说话的 lemma 带 sort `concept`；外层语法里 class 的名字 `concept` 要加引号；不能以 `concept` 为目标定义实例。
9. hom 层级里定义在 hom 上的构造不带着半群的结构，每一层自己再声明；每一层多一对名字（7.1）。
10. 写了 `(no_type_reuse)` 的 concept：major parent 的结构要先声明成实例才能当它的值用（2.2）。
11. （删去：`where 名字: "t"` 已取消，contrib/concept 80a3c3e）
12. `rewrites` 等式（8.4）：`int.ring` 上写的 `monoid.pow (ring.monoid int.ring) x n = x ^ n` 存下、印出来是 `monoid.pow int.monoid x n = x ^ n`；
    同一个 family 的两个成员不能给 parent 的同一个常量两种不同的写法。
13. 由 projection 的定义式读出的等式的后果里留下的（7.1）：按名字用原规则（`rule`、`OF`、`subst`）对 simp 化过的项对不上，要写 `r[xOF …]` 或 `r[of_concept …]`；
    不带任何声明的 lemma 没有副本，只能这样按名字用。
14. Simp rules are first brought to the form that the user's simp gives (7.2). 化完两边成了同一个项、左边照上层写的那条规则永不触发；`simp only:` 用写的原样。On instances:
    - A rule that did not fire before can fire now. Where it would loop or be too general when written with the values, it does so now, and the user does not see that form in what they wrote.
      Example: `mon (submon G H) ⟹ x ∈ H ⟹ x *⇘submon H⇙ 1⇘submon H⇙ = x`, where the clauses of `submon` take the operations of `G`, is stored with the left side `?x *⇘?G⇙ 1⇘?G⇙`;
      on a goal with one such term a simp call took 1.44 ms in place of 0.72 ms.
    - The simpset shows the rule with the values of the instance.
    - Only the steps of the selector simproc are taken: where other simp rules rewrite the value further, the rule still does not fire.
    - A conditional view stays as written in a rule without premises that has schematic variables, and in every rule made of a premise that simp assumed.
      Where Isabelle uses a premise without simplifying it, such a rule does not fire on a goal in which simp takes the step:
      `(⋀x. grp (nrm G x) ⟹ tE (uu (grp.mon (nrm G x)))) ⟹ grp (nrm G a) ⟹ tE (uu (grp.mon (nrm G a)))` is proved by `simp` and not by `simp (no_asm_simp)`.
      The same holds in every mode for a premise that is an `if` that simp cannot decide: simp does not simplify its branches.
    - The steps prove their conditions `concept _` from concept facts alone. With `grp (nrm a b)` only a `[simp]` lemma, the goal keeps `nrm`, and a rule stored with `subg` does not fire:
      declare the fact `[concept_intro]` (C 区文件 3.5). Other conditions of an instance (`N ≠ {}`) are closed by the simplifier.
    - The switch that the clauses gave decides; opening a field later with `declare x.f [simp]` does not count.
    - A rule declared between `concept_instance` and the `satisfies_concept_axioms` that takes a premise away from the equation of a view, and deleted after it, may not be found.
    - `[intro]`, `[elim]` and `[dest]` rules have no such step.
    - 【作者在 C 区会话签：2026-12-31「1 签收」「2. 签」「接受 第 3 条 | 签收 第 4 条」「赞同 事后 declare x.f [simp] 不算，只看声明时的开关」「第 6 条的时间，签收」；
      2027-01-02「grp 是 a concept predicate 吗？若是，则接受」；the premise with premises of its own: the Fable agent's decision named in 7.2】
15. 值以模式开头的 field 的几条后果与不认的几种写法（8.2）。
16. 声明一个很宽的 concept 花的时间，照现在的样子接受。
17. view 的 `where` 把一个 view 交给 hidden field 不是字面上 `True` 的项时（如 `cring` 的 `cm: "'a comm_monoid" where monoid = \<S>`），
    没有由 projection 的定义式读出的等式（第 7 节）：同一个结构有两个名字（`cring.cm R` 与 `ring.monoid R`），只按 field 接，作用在整个 view 上的常量（如 `monoid.Units`）在两者上 simp 不接起来。
18. simp 规则先化也化证明里带假设的 fact（7.2）：每次 simp 调用，它假设的每条前提付一次；有可化的项的前提每条 40 至 53 µs（`asm_full_simp_tac` 的两组量到 39 至 78，波动大），没有的 0 至 4 µs（量法在第 24 项）。
    换来的是 `simp add:` 给的局部 fact、`asm_simp_tac` 证规则的条件时假设的前提，对得上已化成下层写法的目标（两者都是带假设的定理，分不开）。
    默认的 `simp`、`auto` 先化前提本身，结果不靠这一步；只有一个目标上的第一次调用付较大的那份时间，之后看到的已是下层写法。
    A premise with a field of an instance that unfolds costs as much (one thread, least of 3, CPU minus GC, against the version before contrib/concept f4cd257):
    `asm_full_simp_tac` with one such premise 250 µs a call against 209, with five 841 against 659.
19. 项里带 view 的 projection：major chain 深 d 时，最远的 field 或 view 外面套 d 个 projection；匹配、化简、项的大小都要经过它们。
    打印把 projection 藏起来之后，一条规则因为 projection 对不上 source 而用不上时，印出来的规则与目标里都看不到挡住匹配的那个 projection；要看时用 `show_concepts`。
    看不到这一半也在 D 区文件第 14 节第 17 项；规则用不上本身是 E 区文件第 15 节第 8 项与本节第 13 项。
20. 经过 simp 的 fact 换了说的对象：`monoid (group.monoid (group.sub G H))` 被化成关于 source 的 `monoid (sub.monoid (group.monoid G) H)`，
    它带的是 source 的 hidden field，不再填得上 `concept (group.sub ?G ?H)`，xOF 在那里失败（化之前填得上）。
21. "view 等于 source"的等式留着条件时（6.4 只带实例的条件的、两边各带各的），要起搜索才用得上；条件证不出时那一处不改写，
    extended cong 也只在条件证得出处把两种写法上的关系当作同一个。如 hidden field 不是 `True` 的成员、source 里有结构变量的成员。
    - 比较值（C 区文件第 5 节）里也是这样。比较假设正在声明的实例自己的条件；这些条件给不出所需的 `concept K` 时，
      同一个 component 的两种写法若经不同的 view 到达、外面套着作用在整个 view 上的常量，就比不出相同，哪怕两个值相等；
      交用户证的那条相等也因缺 `concept K` 而证不出（6.1）。
      例：`x3` 写 `G = K (transparent)  others = "y2 K L"  for K L`（`y2` 的 G 也是 `K`）；后一个声明只写 `for K :: "'a group"`、没写 `if K: "'a group"`，
      把 S 写成 `F (c.G (x3 K L))` 与 `F (group_hom.GA (c.h (x3 K L)))`：前者停在 `F (c.G (x3 K L))`，后者到 `F (c.G (y2 K L))`；
      两个 view 由同一组 field 拼成，本来相等。值里只读 field（如 carrier）时两种写法读出的相同，比得出。出路：写上 `if`，或只用一种写法写这个 component，或删掉多余的子句。
      这种声明少写了必要的 `if`，在 concept 假设用户的配置满足的条件（工况）之外（公共文件 3.6 第 9 条）。
      【作者 2026-12-27 签：「签，第 2 条代价写进设计 T 第 21 项」；比较假设实例的条件：「赞同 "值相同"的意思变成"只要实例的条件成立，值就相同"」】
22. view 的由 projection 的定义式读出的等式在声明时补出来（7.1）带来的：
    - 这类 view 化简后是补出的等式右边的写法（`group.monoid (D.G S)`）；写在下层的同态写法上的 lemma 只经导入与补全的副本对得上，
      按名字用要写 `r[xOF …]` 或 `r[of_concept …]`。
    - 导入在补出的 view 上不做副本，由等式右边那个 view 处的副本管：那几层的 note 只从那个 view 处、以它那边的写法得到，那几层上没有 `[concept_export]` 的有名字的副本（E 区文件）。
    - 同一个 view 被两个不同的项给两次时，补的等式会改变它下层某个名字化到哪一种。
    - 像 `D` 这样的 concept 的实例，在同态的 view 上用参数给出一端时，每层多存一条用不到的 source。
    - 时间：声明时每层补一条等式，每条几微秒；concept 的等式喂进补全之后，每条与对得上的规则各补一次，每次 0.12–0.25 毫秒
      （对得上的规则有 100 条时每个 concept 多多少，没有量）。
    - 能通过的 header 也会经一条子句的两条路，在同一个补出的 view 上得到两个项：`hcomp = f: group_hom + g: group_hom where GA = "group_hom.GB f"`，
      `hce = h: group_hom + d: hcomp where g = h`；view `monoid_hom.MB (group_hom.monoid_hom (hcomp.f (hce.d S)))` 上做出
      `group.monoid (group_hom.GA (hce.h S))` 与 `monoid_hom.MA (group_hom.monoid_hom (hce.h S))`。
      存先做出的前一个（7.1），它的右边不是化到底的写法，`concept_selector` 与由它补出的副本里显示的就是它；
      simp 用 `group_hom.GA` 的由 projection 的定义式读出的等式把它化成后一个，两个项整体对得上。
23. 做出来的 source 存哪一条照现在的规则不变（6.5）带来的一处损失：`ee.lf G H` 是把 `v` 的各个 field 逐个写成 `G` 的对应 field 的 `ee` 的实例（所以它在 `v` 上没有 source）；
    实例 `gw.p4` 直接给参数 `c.v = G`、又在外层 `c = ee.lf G H` 里逐 field 给一次时，simp 化成逐 field 的那一种，
    已知 `concept G` 也证不出 `gw.w (gw.p4 G H) = G`；办法是去掉外层的子句（这里内层的子句已给出整个 `c`；不然用后两种），
    或声明 `ee.lf` 时把 `v` 整个给成 `G`，或自己证一次 `ee.v (ee.lf G H) = G`、作 simp 规则或 `rewrites` 等式。（`ee`、`gw` 见 7.1 的例。）
24. simp 规则两边都先化成下层的写法（7.2）带来的：
    - simpset 里规则的右边也是下层的写法：`bar \<S> = units (group.monoid (group_hom.GA \<S>))`（`bar`、`units` 是任意常量）
      在 simpset 与 simp 的 trace 里是 `bar ?S ≡ units (monoid_hom.MA (group_hom.monoid_hom ?S))`；fact 本身不变。
    - 用户写的、说一个 view 本身的 simp 规则（左边是 `group.monoid (group_hom.GA ?S)`），对不上由别的规则的右边带进来的这个 view，那里已经是下层的写法；办法是把这条规则写在下层的写法上。
    - 一条从前用不上、现在用得上的规则，若照下层的写法写本来就会打转，现在也打转。
    - 删除要化出与声明时同一条规则：声明之后，某个常量上留参数的 weak congruence rule 加上、去掉或换成改写全部参数的
      （如 `declare if_cong [cong]`），而它留着的参数里有可化的项时，`[simp del]` 化出的是另一条，simp 报 `Rewrite rule not in simpset`，规则留着。
    - 值以模式开头的函数 field、在一个参数位置上作用于构造子的项（`tag (f (v ?S) (?a, ?b))`），规则照写的留着、用不上。
    - 时间：过了"这个项里有没有可化的地方"那道检查（7.2）的规则，每条起一次系统的 simplifier；规则里没有可化的地方的那些部分不起。
      那道检查放行却什么也不改的只有这几种：值以模式开头的 field，可化的地方只在一边的根上的，可化的项只在 `if`、`case` 的分支里的，
      结构是约束变量的 view 上的 field。
      量到的（contrib/concept 2362e0f 的那一版；8 个线程；这一步装着与摘掉轮流跑，取 8 轮里最少的，CPU 时间不算 GC；
      基准是同一个 theory 里摘掉这一步时的时间，写在括号里；单位 µs）：
      - 把 fact 做成改写规则，每条多花：
        - 没有 concept 的项的：Main 与 Concept 的 4028 条平均 1.2（0.2）；concept 的块里没有带限定的 projection 的规则 1.5（6.3）；nat 上的规则 1.1（4.6）；
        - 已经是下层写法的（view 上只有没映射的 field）：5.4（6.9）；
        - 真的化了的：映射的 field 43.6（3.5），view 44.4（3.2）；
        - 可化的地方只在一边的根上：7.6（4.9）；值以模式开头的 field：31.2（3.1）。
        比照提交之前那一版（`Merely_Rewrite` 做的遍历，b766d47）：映射的 field 24.0、view 28.8、只在根上 13.9、值以模式开头 23.1、已是下层写法 25.7。
      - `[simp]` 加进、删出 simpset：900 条各类混合的规则，每条平均多 16（加：13.7 变 29.9；删：21.8 变 38.5）。
      - simp 调用本身：各组每次相差 −8 至 +13（193 至 1135），在波动之内；用到映射的 field 或 view 的规则的组反而快（1135 变 372、1113 变 366），因为规则化过之后直接对得上。
      - 证明里带假设的 fact（第 18 项）：simp 每次调用，它假设的每条有可化的项的前提多 40 至 53，没有可化的项的 0 至 4。
        例：`asm_full_simp_tac`，5 条要化的前提，每次调用 1821 变 2044（多 12%）；5 条不用化的，974 变 980。
      - On instances (the steps of contrib/concept f4cd257; one thread, CPU minus GC, least of 3 to 5; in parentheses the time for the same fact in the version before, which left it as written):
        a fact made into rules, with a field that unfolds, 28 µs (2.2); with a conditional view and not walked, 11 (3.1); walked with one premise, 690 (3.6), and about 5 more for each further premise;
        a fact without concepts, as before.
        In the library up to Subfield 102 walks took 0.19 s in all.
25. 实例接在 family 的成员上、那一层已有 source 时，由 projection 的定义式读出的等式派生的 source 不触发（6.5）：`MA Y` 与 `group.monoid K` 是同一个 view 的两种写法，
    作用在整个 view 上的常量在两者上 simp 不接起来。不只 family 的成员：路径的一段真前缀上有一条用户的 simp 用的、不带前提的 source 时都一样
    （如 family 之外的子句 `monoid_hom = Y`，或在这个 view 之上整个给出的带名字的 view）；那条 source 带前提时，派生的 source 照存，前提证不出时由它接上。
    办法是声明 `Y` 时给出 `MA = K`，或自己证一次 `monoid_hom.MA Y = group.monoid K` 并标 `[simp]`。
26. selector Simpset 的 subgoaler 把条件 `concept t` 照原样交给搜索（8.1）带来的，都只在包自己的化简里（比较值、导入的副本、request、stage one、算 selector-normalized form）：
    - 要求把任何 concept fact 交给搜索的运行里（做副本与模板实例的后处理，8.1 的 request），下面几条对任何 concept fact 的条件也成立。
      例：selector Simpset 里有 `fld (vc S) = fld (vd S)` 或 `fld (ve S) = True` 时，副本与模板实例里以 `fld (vc S)`、`fld (ve S)` 为条件的等式不再改写：
      原来先把条件化成手边的前提或 `True` 再证掉，现在条件照原样交给搜索。
      出路：把蕴含 `fld (vd S) ⟹ fld (vc S)` 或那条 fact 声明成 `[concept_intro]`；等式可以留着，没有这项要求的运行里它照旧先改写这种条件。
      【作者 2026-12-29 在 E 区会话签收：「所以你是要改成只用 concept fact 而没有 simplification fallback 是吗？若是，我支持，并签收代价 4」；
      E 区 `NAMED_PREMISE_PLAN.md` 第 6 节代价 4；`contrib/concept` 17c4afe】
    - 用户经 `rewrites` 或 `[concept_import_simp]` 放进去的、左边是 `concept _` 的规则（包自己的 `concept (C.P t) = concept t` 除外），与 ML 层放进去的 extended rule，
      只改写命题里写着的 concept fact，不再帮着证这种条件；这样的规则先改写了一个前提时，以这个前提的原样为条件的规则在那里用不上，导入的副本里也是。
      例：selector Simpset 里有 `concept (w x) = concept (u x)` 与 `concept (w x) ⟹ l x = r x` 时，`concept (w T) ⟹ P (l T)` 的副本原来是 `concept (u T) ⟹ P (r T)`，现在是 `concept (u T) ⟹ P (l T)`。
      出路：把蕴含 `concept (u x) ⟹ concept (w x)` 声明成 `[concept_intro]`，这样的等式不放进 selector Simpset。
    - 只为一次调用加的规则、这次运行途中假设的前提变成的规则、生效的 request 读出的值，都不再作用在这种条件上：条件照运行做出的样子交给搜索，搜索照开关读。
      前提字面上就是这个条件时仍由它证掉。stage one 为一次调用加的 `X = s` 不因此少证什么：
      条件里会出现 `X` 的只有类型层自己的等式，它们的条件 `concept X` 照原样由 proof obligation 的上下文证掉，source 的条件里没有 `X`。
      request 的出路：把值写进子句，或给子句标 `(transparent)`，或把要的 fact 照条件的写法写出来。
    - 写法不是 selector-normalized form、表里的规则又不能照原样证掉的条件，多一个目标：证不出时约 0.03 毫秒，只照 selector-normalized form 证得出时约 0.10–0.14 毫秒
      （一次 `selector_conv`，关缓存，9 轮各 1 万次的中位数）；照原样证得掉时不多。
    - 【作者把这些代价交 Fable agent 逐项判，不需要他看的由它们定：「先让 Fable subagents 看一下…否则就让 subagents 自决吧」；
      判断与实测在 `concept_A_audit_2026-12-25/subgoaler/`（`cost1_fable_v2_report.md` 至 `cost7_fable_report.md`、`measure2_report.md`、`sg_fin5_report.md`）】

第 18 至 25 项原是"已知、暂未签收的代价"第 2 至 7、9、10 项：作者 2026-12-26 接受（第 20 项「接受」；其余经 Fable agent 逐项判为合理后「可以，7 项写进设计 T」）。

## 15. 还没有实现的部分

1. 宽 `where`（映射的 field 的头是 `carrier` 这类常见常量）时每定义一个 concept 花在"映射的 field 没对上的候选"上的时间：
   超过约 100 ms 时先经一张 net 找出现处再匹配。第 1 步打开时量过、还不用建；第 4 步打开之前与第 5 步各再量（B 区文件讲补全的施工次序的那一节）。

## 待定

（无）

## 已知、暂未签收的代价

1. （删去：改成先在项上挑出要存的、只证存下的，见 6.5；Fable agent 受作者委托定，2026-12-26「费用 1 你交给一个 Fable agent 去决策吧」）
2. （已接受，见第 14 节第 18 项）
3. （已接受，见第 14 节第 19 项）
4. （已接受，见第 14 节第 20 项）
5. （已接受，见第 14 节第 21 项）
6. （已接受，见第 14 节第 22 项）
7. （已接受，见第 14 节第 23 项）
8. （删去：selector simproc 改成先用由 projection 的定义式读出的等式，见 8.2；作者 2026-12-26「可以，费用 8 照改」）
9. （已接受，见第 14 节第 24 项）
10. （已接受，见第 14 节第 25 项）
