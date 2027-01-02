# concept：实例（C 区）设计

本文件只写 C 区现在的设计：命令 `concept_instance`、`where` 子句、proof obligation、family、instance context、structure term 写在命题位置，
以及实例在 assumption destruction、补强、xOF、导入里与别区相接的那几处。
词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准。别区的机制只写到 C 区需要的那一句，细节在那一区的文件里。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
已定而还没有实现的部分在第 18 节"还没有实现的部分"。
维护：concept C。

## 0. 本质

- `concept_instance` 定义一个 concept instance 的常量，并证明它满足所声明的 concept。
- 一条命令至多定义一个常量；family 里不带条件的 refinement 成员不定义常量，只证明并绑定一条 fact。
- 新实例的 field 值由子句给出：逐个 field 给，或整块取自一个已有的项（`P = t`、`q = t`、`others = t`、`= t`）。
- 子句后面写了 `(transparent)` 的，它给的值在用户的 simp 里展开；没写的不展开，实例在那里是抽象的（3.5）。实例自己的每个 field 的等式有名字 `x.f`，用来手动展开（6.4）。
- 命令是 VCG：它只生成 proof obligation；自动的部分全部跑完之后，把剩下的子目标作为一个目标交给用户。
- 有值相等的 obligation 时（第 5 节），一条声明是两个命令：`concept_instance` 只交这些相等，证完才定义常量；实例的 concept fact 由紧接着写的 `satisfies_concept_axioms` 证（2.1）。
- 证明结束后，命令绑定实例的 fact、destruction lemma 与 `of_concept`，存下 `rewrites` 等式，登记实例的 intro rule 并对实例的 fact 做 activation；
  是否自动导入，看这条声明让用户的 simp 改写什么，不按参数、条件或声明的位置分（9.6）。
- 每个实例有一个 instance context：与 concept 的块同一种 named target，不是 locale，证明结束后用 `context x begin … end` 打开。
- structure term 写在命题位置时读作它的 concept 谓词（第 12 节）。

## 1. 用词

- concept instance：一个 concept 的具体实例，不论来历：`concept_instance` 定义的常量、view、上下文里有 concept fact 的 structure term。`concept_instance` 只是定义它的一条命令。
- "`concept_instance` 定义出的常量"与"view 的 projection"照字面说，不另起术语。
- nested concept instance：写在 concept C 的块里或带 `(in C)` 定义的 concept instance；常量是 `C.x`，第一个参数是 ambient structure。
- global concept instance：在 theory 层定义、不属于任何 concept 的块的 concept instance。
- parameterized concept instance：参数表不空的实例（`if x: "类型"` 引入的参数也算，不看写没写 `for`）；nested concept instance 都算带参数。
- ambient structure：nested concept instance 所在的那个 concept 的结构 `\<S>`；它的 concept fact 是 `C \<S>`。
- 实例的 structure term：实例的常量作用在全部参数上的项（`group.sub \<S> H`）；family 里不定义常量的成员，是它所接的成员作用在参数上（`a.P 参数`）。
- 实例的条件：用户写的 `if` 子句。"带条件的实例"指有这样的条件的实例；"不带条件"指没有。
  nested concept instance 的 premise list 在这些条件推不出 `C \<S>` 时另以 `C \<S>` 打头，所以它的 hidden field 从不是字面的 `True`；
  没有条件时存的就是 `C \<S>`（7.4）。
- hidden field：concept 类型里存实例条件的那个 field；`concept t` 读出它。
- premise list：一个实例的条件照先后排成的表（7.4）。
- view：一个或多个 field 组合成的 concept record。结构的 concept 的 parent 与 header 里每个类型是 concept 的带名字的项各给出结构的一个 view，一层层往下也算（类型层文件）；结构自己也是它自己的一个 view：空路径上的那一个，不经 projection（作者 2026-12-27「算」）；refinement 的 major view 就是结构自己，没有 projection 取它。
  本文件里说得最多的是 major chain 上的那几个：major chain 上每个 concept 对应结构的一个 view。
- source：新实例的某个 view 整个取自一个已有的项时，那个项（6.1）。
- family、member（成员）、cover、attach、common base、所接的成员 `a.P`：第 10 节；inherited value：第 5 节。
- field、view 与 component：设计里说 field 与 view；用户可见的文字里一律说 component。view 与 projection 是内部的词，用户可见的文字里不出现。
- parent 只指 major parent；header 里带名字的项，类型是普通类型的是 field，类型是 concept 的是 view。view `q` 有它的 projection `C.q`，下文说"view `q` 的 projection"。
- "实例的 intro rule"指每个实例在 intro table 里的那一条 `前提 ⟹ D (实例的 structure term)`；它不是用 `[concept_intro]` 登记的规则。
- stage one、stage two：proof obligation 的两个自动阶段（8.4、8.5）。
- 透明的子句：后面写了 `(transparent)` 的 `where` 子句或短写 `= t`（3.5）。一个 field 展开：用户的 simp 把实例上的这个 field 改写成它的值。
- 开关：实例的每个 field 展不展开，在声明时由各条子句透明与否算好、记在实例的记录里（3.5）。
- 别名：子句给出一个与实例同类型的 source 时，实例是这个 source 的别名（3.5）。
- 读值的申请：类型层的 `request_values`；覆盖 x 的申请让一次 selector Simpset 的运行把 x 当作每条子句都透明来读（3.5、8.4）。

## 2. 命令的写法

- 写法：`concept_instance [(in C)] x: D [= t] [where …] [rewrites e₁ and … and eₙ] [if c₁ and … and cₙ] [for v₁ … vₙ]`，后面接证明。
- 每种子句都可以不写，至多写一次，只能照这个先后。
- `where` 的各项只用空格分隔；不加引号的项只能是单个词：`where group = "sub H"  ord.le = ord.le`。
- `where` 里的子句都是"路径 `=` 项"：路径后面跟 `:`（`where subgroup: "sub N"`）报 Bad syntax，位置在那个路径，写在第一条或别的子句后面都一样。
- `where` 的每条子句与短写 `= t` 的项后面可以跟 `(transparent)`（3.5）：`where carrier = H (transparent)  mult = mult`、`x: D = t (transparent)`。
  读法同 `function (sequential)`：`transparent` 不是关键字，照样可以作 field 名、view 名、变量名。
  括号里写别的、写两次 `(transparent)`：报 Bad syntax，位置在那个括号；`(transparent` 没有右括号时也报 Bad syntax。
- `if` 子句之间用 `and`；每条 `if` 子句必须有名字（没有名字是 Bad syntax，文案在 A 区文件），名字后可以写 attribute：`if conj [template [simp]]: "…"`（7.5）。
  只写 attribute 不写名字（`if [simp]: "…"`）照旧是 Bad syntax。
- `rewrites` 是自己的一个子句，写法照 Isabelle 的 `interpretation … rewrites`：等式用 `and` 连，每条可以带名字与 attribute。
  没有 `where` 也可以单写 `rewrites`。
- `rewrites` 是关键字：fact 写全名不用引号，只写短名要加引号（`thm "rewrites"`）。
- mark 的写法：`for G :: T (structure)`；`if` 子句后面可以跟一个 `(structure)`。
  类型写法的 `if G: "'a C" (structure)` 的 mark 照写出来的类型名取 concept，与它的条件 `C G` 相同。
  括号里别的东西（`(is …)` 在内）报 Bad syntax，位置在那个括号；`(structure)` 后面又跟一个括号时，位置在 `(structure)`。mark 的规则在 D 区文件。
- `D` 写 concept 的名字时，类型参数由推断定（第 4 节）；也可以写成带类型实参的类型（`x: "int comm_group"`）。concept 一律按写出的类型名认，不展开类型缩写。
  类型实参里有 `_`（或 `_::S`）时与只写名字相同，由推断定，写出的部分照样约束（`x: "(_ list) monoid"`、`x: "('a, _, 'c) pairing"`）；`for` 与 `if` 的类型里的 `_` 同此（第 4 节）。
  【作者 2027-01-02「准许把 _ 的读法写进设计 C，并实现那三处」；Fable 定，`concept_C_dummy_type_2027-01-01/decision_fable.md`】
- 命令只交证明目标，不带 `begin`。用户用 `by …` 或 `proof … qed` 收尾；什么都不剩时写 `.`。
- 命令只有两种落脚处：theory 层，得到 global concept instance；concept 的块里或带 `(in C)`，得到 C 的 nested concept instance。
- 写在 locale、class、不带名字的 context（`context begin … end`、`context fixes … assumes … begin`、`context includes … begin`，在 theory 层或 concept 的块里都算）
  或别的包做的 target 里：报错（第 16 节）。
- 写在 instance context 里：不带 `(in …)` 报错；`(in group.normal)`（指这个 instance context 自己）同样报错；
  `(in group)` 照 `(in N)` 的意思读，先离开这个上下文，在 group 的块里跑这条命令，命令里用不到上下文固定的变量。
- 要在一个 instance context 的结构上再建实例时写在外面：新实例所在的 concept 是那个实例的 ambient structure 的 concept，
  上下文固定的变量写成 `for`，上下文假设的那条写成一条 `if`。
  例：`concept_instance (in group) quotient: … if normal: "normal N" for N` 得到 `group.quotient \<S> N`。报错里不印这个改写。
- `private concept_instance` 与 `qualified concept_instance`：命令不为它们做任何事。
  在 theory 层与 concept 的块里是 Isabelle 自己的报错；在不带名字的 context 里是命令自己的"cannot be used inside an unnamed context"那一句。
- dot syntax 现在不启用（公共文件）。启用时 nested concept instance `C.x` 写作 `c.x`，即 `C.x c`。
- `命令 (in N) …`（N 是实例的名字：`group.sub`、`int.group`、不定义常量的成员 `int.comm_monoid`）的意思就是 `context N begin 命令 … end`；
  凡能带 target 的命令都行（`lemma`、`definition`、`declare`、`notation` …）。
  - 能写的地方与 Isabelle 对 locale 的 `(in L)` 相同：theory 层，以及有名字的块的最外一层；别处是 Isabelle 自己的报错。
  - N 是名字，照 theory 层解析：在 group 的块里也写 `group.sub`，不写 `sub`。
  - 写在块里时的做法与 Isabelle 的 `(in L)` 相同：先离开这个块，在 N 里跑完命令，再重开这个块；
    重开之后，前面只留在块里、没有登记到名下的数据没有了（例：同一个块里前面定义的 `function`，后面不带参数的 `termination` 拿到的目标说的是任意 structure term）。不另报错。

### 2.1 `satisfies_concept_axioms`

- 一条声明有值相等的 obligation（第 5 节）时，`concept_instance` 只交这些相等；它的证明结束时定义常量，声明的其余部分等着 `satisfies_concept_axioms`
  【作者 2026-12-27 16:16:07 UTC（concept A 会话）提出拆成两个命令；约 16:35 UTC（本会话）「可以取第二个命令，签收代价1 2」；
  17:16:55 UTC 定名「就 `satisfies_concept_axioms` 好了，长就长点吧，至少可读」】。
  没有值相等的 obligation 的声明照旧是一个命令，写了 `satisfies_concept_axioms` 也找不到它。
- 写法：`satisfies_concept_axioms`，不带参数，后面接证明，同 `concept_instance` 用 `by …`、`proof … qed` 或 `.` 收尾。
  它取同一个 theory、同一个落脚处（theory 层，或同一个 concept 的块；`(in C)` 照它的意思算作 C 的块）里最近一条还等着它的声明，像 `termination` 不带参数时取最近的 `function`（只是 `termination` 还可以写名字，它不能）。
  证完的那条就不再等着，所以先后有几条等着时，接连写几次就从后往前一条条取到；import 进来的 theory 里等着的不算。
  - 例：
    ```
    concept_instance zr: ring where mult = "(*)"  add = zadd  carrier = "{x. True}"
      by auto
    satisfies_concept_axioms
      by (auto simp: …)
    ```
  - 写在别处时与 `concept_instance` 同样报错（第 16 节）；没有等着它的声明时报错（16.5）。
  - 它在 instance context 里只能带 `(in …)` 写，同 `concept_instance`。
- 它交的目标就是没有值相等的 obligation 时 `concept_instance` 交的那些（8.3），上下文同 8.1；它的证明结束时做第 9 节的事。
- 两个命令之间：常量已经定义，`x.f` 的名字已经绑上（6.4），块里 nested 实例的短名已经写进 static notation table（7.2），family 的成员表里已有它（10.6），`rewrites` 等式已经读过、判过（8.2）。
  实例还没有 fact、destruction lemma、`of_concept`，不进 intro table，不导入，不能用 `context x` 打开；后来的声明用到它的 concept fact 的，到证明里才看到证不出的目标。
  `satisfies_concept_axioms` 一直不写也不报错，实例就停在这里（第 17 节第 22 项）。

## 3. `where` 子句

### 3.1 各种写法

| 写法 | 意思 | 带不带条件 |
|---|---|---|
| `f = v` | 给一个 field | 不带 |
| `P = t`（P 是实例的某个 view 的 major chain 上一个 concept 的名字） | P 那个 view 的 field 取 t 的；P 那个 view 以外的 field 仍要逐个写 | 不带 |
| `q = t`（q 是一个 view） | 整个 view 取 t | 不带 |
| `others = t` | 别的子句都没给到的 field 取 t 的 | 不带 |
| concept 后面的 `= t`（不在 `where` 里） | 同 `others = t` | 不带 |

- 条件只由 `if` 带；`where` 里只有"路径 `=` 项"（3.4）。
- 例，正规子群：

```
concept_instance (in group) normal: group = "sub N"
  if subgroup: "sub N" and conj: "⋀x h. x ∈ carrier ⟹ h ∈ N ⟹ x * h * inv x ∈ N"
  for N :: "'a set"
```

  - field 全部取 `sub N` 的；条件 subgroup 读作 `group (group.sub \<S> N)`（第 12 节）。
    所以 normal 的 intro rule 有前提 `group (group.sub ?G ?N)`，destruction lemma `group.normal.subgroup` 从"N 是正规子群"推出"N 是子群"。

- 每种子句后面都可以写 `(transparent)`，它定这条子句给的值在用户的 simp 里展不展开（3.5）。
- `where` 给出的值不登记成 simp 规则（field 的等式的名字见 6.4）；用户的 simp 读 field 与 view 的等式由 selector simproc 现场合成，照 3.5 的开关。

### 3.2 `P = t`

- P 是直接的 major parent 时指 major view；更远的祖先连着走几步：`int: ordered_group where monoid = t` 与 `where group.monoid = t` 同义。
- 经 refinement 才到得了的那一层两个名字都认：`X = "'a comm_monoid" + …` 的结构上，`comm_monoid = t` 与 `monoid = t` 指同一个 view。
- 没有 major parent 的 concept 的结构上没有这样的名字。
- `super` 不是关键字，也不是保留的 field 或 view 名；路径第一段写 `super` 而 concept 没有叫 `super` 的 field 或 view 时，报"没有这个 component"那一句（第 16 节）。
- `P = t` 只设置 field，不带 t 的条件。要带上 t 的条件，另写一条 `if`：

```
concept_instance (in ordered_group) subog: ordered_group
  where group = "sub H"  ord.le = ord.le
  if subgroup: "sub H" and convex: "…"
  for H
```

  - `sub H` 在 `ordered_group` 的块里读成 `group.sub (ordered_group.group \<S>) H`，类型正是 group 那个 view 的类型。
  - 新实例的 hidden field 是它自己的 premise list 的合取，不沿用 t 的。
  - 块自己的 structure term 写 `\<S>`。

### 3.3 `others = t` 与 `= t`

- `others = t`：每个别的子句没给到的 field f 取 `f t`；漏写的 field 不报错，悄悄取 t 的。
- 它管 t 的类型里有的那些 field；hidden field 不照抄。
- 让步：别的子句（`P = t` 在内）与 family 里的 inherited value 给到了的 field，`others` 不管，t 上那个 field 不用，它的类型也不看。
  family 里的 inherited value 先定下，`others` 只补剩下的。
  那个 field 只在 6.1 认"整个结构的等式"时比较一次：对不上就不认，从不报错。
- t 必须是 structure term，而且它的 concept 在 D 的某个 field 的路径上也有 field：只看 t 的类型与 D，不论 `others` 补不补得上 field。
  别的 t 一律报错（16.4）。
  - 报错的有：
    - 类型的 type constructor 不属于任何 concept 的（`= int`、`= "UNIV :: int set"`、类型是 `'a set` 的参数 `H`、块里的 `= carrier`、`= "[]"`）；
    - 类型是类型变量的（没写类型的 `for` 变量、`'a`、sort 是 `concept` 的 `'s` 在内），句末说明它是类型变量；
    - concept 与 D 一个同路径的 field 都没有的（`group` 的实例写 `= p`，p 的类型是 `int only_tag`，`only_tag` 只有一个 field `tag`）：
      不论别的子句怎么写，t 都给不出任何东西。
  - 先后：
    - 不是参数的自由变量（`= z`）先报"未定义的常量"那一句（16.4）；
    - type constructor 不属于任何 concept 的、concept 与 D 一个同路径的 field 都没有的，立即报错，不先要类型标注：标注改变不了它；
    - 整个类型是一个还没定的类型变量的（`= undefined`），先要类型标注；
    - concept 与 D 有同路径的 field、类型参数还没定的（`= "undefined :: 'b monoid"`），先要类型标注，标了之后照常收下。
  - 报错之后，同一条报错接着列出别的子句与 family 都没给的 component，用"component 没给全"那一句（16.4）；一个都不缺时不列。
  - 不做"只剩一个 field 或 view 时 t 就是它的值"：那样 `others` 的意思随剩几个 field 与 view 而变，而剩几个看不出来；剩下的那一个是 view 时还有歧义；
    这个意思写 `where f = t`。
- t 的 concept 与 D 有同路径的 field 而一个 field 都没补上时等于没写：不报错、不比较，也不认 t 为 source。
  例：family `int` 里 `int: comm_group = int.group` 接在 `int.group` 上，接受；写成 `= int_mult.group` 也接受，field 照旧全取自 `int.group`，
  那个项没有起作用，用户在证明里看到的目标说的是 `int.group`。
  - 这与上面的让步是同一条：别处给了的 field 不拿 t 比；只在一个 field 都没剩时才比的话，多写几个 field 反而会报错。
- 同名 field 类型对不上的报错只对 `others` 实际补上的 field 报：用 A 区的"`where` 右边类型不符"那一句，句中是要补的那个 field 的路径与在 t 上读出的值，
  `⌂` 指向 `others` 那条子句，短写时指向 `=` 后面的项。
- 至多一个 `others`。`others` 可以与 `P = t` 同用：`P = t` 给到的 field 算已经写了，`others` 只补别的子句都没给到的。
- `others` 现在不许写在路径里（`add.others = t`），也不许出现在 concept 的 header 里。
- `others` 是保留的 field 或 view 名，不是关键字。保留的 field 或 view 名还有 `\<S>`、`ambient`、`of_concept` 与 `rewrites`（A 区文件 12.12）。concept 也不能叫 `others`。
- `concept_instance x: D = t` 是 `others = t` 的短写：
  - t 是一个 structure term（上面）；family 的 qualifier 不是项：`int: comm_group = int.group` 可以，`int: comm_group = int` 不行。
    family 的名字是常量时照那个常量读：`= int` 读作 HOL 的函数 `int :: nat ⇒ int`，它的类型不是 concept 的类型，报"t 不被收下"那一句（16.4），在 family `int` 里也是；
    不是常量时（`z: comm_group = z`）读作自由变量，报"未定义的常量"那一句。
  - 后面还可以接 `where`：`where` 里写出的 field、view 与 `P = …` 先算，`= t` 只补剩下的；有了 `= t` 就不能再在 `where` 里写 `others = …`。
  - 例：`concept_instance int: ring = int_mult.monoid where add = int_add.group` 等于 `where others = int_mult.monoid  add = int_add.group`。
  - 例：`concept_instance zadd: comm_group = int_add.group`：field 都取自 `int_add.group`，实例不带条件，用户只证交换律。
  - `= t (transparent)` 是 `others = t (transparent)`。
- 界线：`= t` 只给值，不带条件（3.4）。

### 3.4 值与条件分开写

- 子句只给值；条件只由 `if` 带。要 field 取自 t、又要 t 的 concept fact 作条件，写 `= t`（或 `P = t`）再加 `if 名字: "t"`（3.1 的 normal、3.2 的 subog）。
- 这条 `if` 与别的 `if` 一样：照书写的先后排进 premise list；按"带不带条件"分的地方都算上它。
- 它读作 source 的 concept fact 时，类型层得到"实例成立则 source 成立"（9.3），view 的等式只带实例那一个条件（6.2）。

### 3.5 `(transparent)`

- 透明的子句给的 field 在用户的 simp 里展开成值；不透明的子句给的不展开：
  `zm: monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"` 上用户的 simp 把 `monoid.one zm` 留着，用户用名字手动展开（`simp add: zm.one`，6.4）。
- 例：
  - 全部展开：`zint: monoid where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)`；
  - 商群：`where eq = "eq_mod (coset_rel N)"  others = \<S> (transparent)`：`eq` 不展开，别的 field 展开成在 `\<S>` 上读出的值；
  - `normal: group = "sub N" (transparent) if subgroup: "sub N" and conj: "…" for N`；
  - `zadd: comm_group = int_add.group (transparent)`。
- 开关在声明时算好、记在实例的记录里（类型层文件）。一个 field 照下面三条中第一条用得上的：
  1. family 里沿用的 field（10.3）：用户的 simp 总是把它读到所接的成员上，再照那个成员的开关。
     - 本条命令里重述这种 field 的子句只拿来比较（10.4），它透明与否不起作用。不定义常量的成员的 field 全是沿用来的。
     - view 那条等式的前提没证出来时也读到成员上。
     - 例：sub.monoid 里给 carrier 的子句不透明时，`monoid.carrier (sub.comm_monoid G H)` 化成 `monoid.carrier (sub.monoid G H)`；透明时化成 `H`。
  2. 存下的值是这个 field 在子句给出的一个 source 上的读法：
     - source 使实例成为别名，或是跟着别名的子句走的带名字的 view 的 source（下面）：照这条子句透明与否；
     - source 在比实例浅的 view 上（取自别的类型的结构：view 上的 `P = t`、`q = t`、别名之外从 `others` 认出的）：用户的 simp 总是把它读到那个 source 上（6.2），
       再照 source 自己的开关；给这个 view 的子句透明不透明都一样。
     - header 从 `q = t` 的 view 里映射出去、又没有别的子句给的 field 也在内：`zr4: ring where mult = …  one = …  add = za` 的 carrier 读到 `za` 上。
  3. 其余每个 field：本条声明里给它值的子句中有一条透明，它就展开。直接给、经整个 view 给、经 header 的映射给、由 `others` 补上，都算。
     - 理由：几条子句给同一个 field 时存下哪个值由第 5 节的先后定，用户看不见，开关不该随它。
     - 给比实例浅的 view 的子句上的 `(transparent)` 只在这里看得出：`carrier = "UNIV"  ord = int.order (transparent)` 让 carrier 展开成 `UNIV`；
       只有 `ord = int.order` 给 carrier 时，carrier 照第 2 条读到 `int.order` 上。
     - 落到这一条的还有：写在 `q = t` 之前的子句给的 field、从 `others` 认出 source 的 view（实例自己也算）里写下的 field。
- 别名：子句给出一个与实例同类型的 source（给出整个结构的 `= t` 或 `others = t`、refinement 上与实例共用类型的 `P = t`）时，
  实例是这个 source 的别名。
  - 只由这条子句给出全部 field 时，别名整个照它透明与否：不透明时用户的 simp 在 x 上什么都不改写，major chain 的 view 也不动；
    透明时 view 与 field 都读到 source 上，再照 source 自己的开关。`X = s` 本身照旧从不是改写规则（6.2）。
  - 存下的是别的子句写下的值的 field 照第 3 条：`zadd: comm_group = int_add.group where inv = "uminus" (transparent)` 的 inv 展开，view 不动。
  - 别名由 `others = t`、`= t` 给出时，从这条子句的值上另认出的带名字的 view 的 source（6.1）也跟这条子句走。
  - family 里与所接成员同类型的成员不是别名，照第 1 条。
  - 理由：别名的 view 等式是 `X = s` 套上 projection 的结果；`X = s` 有意不用（6.2），只让 view 改写会把别名拆成两半。
  - 例（`int_add.group` 是它的 family 里唯一的成员，它与 `group.sub` 的子句都不透明；`group (normal G N)` 在上下文里已知）：

| 声明 | `group.monoid x` | `group.inv x` |
|---|---|---|
| `zadd: comm_group = int_add.group` | 不动 | 不动 |
| `zadd: comm_group = int_add.group (transparent)` | `group.monoid int_add.group` | `group.inv int_add.group` |
| `normal: group = "sub N" if subgroup: "sub N" …` | 不动 | 不动 |
| `normal: group = "sub N" (transparent) if subgroup: "sub N" …` | `group.monoid (group.sub G N)` | `group.inv (group.sub G N)` |

- source 带条件而 simplifier 消不掉时，那条等式不生效，写下的值在 x 上照它自己的开关读；不另设规则（沿用的 field 照第 1 条，不在此列）。
- The user's simp rules follow the switch too: concept's mksimps handler brings both sides of a simp rule to the writing that the user's simp gives them (design T 7.2).
  So a rule written with a field or a view that the switch opens meets the goal that simp has rewritten; a step with premises is taken on the rule where the context proves its condition under the rule's premises.
  - Cost accepted by the owner (2027-01-02, relayed by C2: 「grp 是 a concept predicate 吗？若是，则接受」): the selector steps prove their concept conditions from concept facts only.
    A concept fact about an instance is therefore to be known as one (`[concept_intro]`, an assumption, what the search finds), not only as a `[simp]` lemma:
    with `grp (nrm a b)` only a `[simp]` lemma, the goal keeps `nrm`, and a rule that the handler wrote with `subg` does not fire.
    Other conditions of an instance (`N ≠ {}`) are closed by the simplifier and have no such gap.
- 碰不到任何 field 的 `(transparent)` 照收，不报错、不警告。
- 透明的子句给的值只是一个类型不是 concept 类型的参数时（子群的 `carrier = H`）也不警告：
  这样写成值的目标（整数上的 `a + b ∈ H`）找不到 theory 层的规则；抽象的 `a ⊗⇘G⇙ b ∈ H` 也找不到：import 不给子群处太一般的副本挂声明，副本只留名字（E 区文件第 5 节）。
  但这与透明与否无关；这个条件也对不准哪些规则受影响，而这种声明很常见。
  用户在证明里用 `use_concept`（用在固定的子结构上时为那个集合声明这些规则）、有名字的副本、`r[of_concept …]`。
- 开关只在声明时定。之后的 `declare x.f [simp]` 只改用户的 simp，不改开关。
  `declare x.f [simp del]`、`simp del: x.f` 对展开的 field 不起作用：名字是动态 fact，从不在 simpset 里，Isabelle 报 `Rewrite rule not in simpset:`；
  展开的 field 在用户的 simp 里收不回（第 17 节）。
- 不申请时处处照开关读：用户的 simp、selector Simpset、intro table 与搜索的形式与条件、导入的副本、`[[concept_selector]]`（类型层文件）。
  只有结果不存成规则或形式的运行申请读值：第 5 节的比较、stage one（8.4）。名字的等式由类型层从记录造，读的是存下的值（6.4）。

## 4. 类型

- 实例的类型就是它所声明的 concept 的类型。ambient structure 比实例所声明的 concept 多出来的 field 与 view 不带到实例上：
  ordered_group 的块里 `sub H` 读成 `group.sub (ordered_group.group \<S>) H`，结果是群，没有序。
- `concept_instance x: concept` 不存在。
- `if`、`for` 里的 concept 参数照写的类型读：`if G: "'a group"` 或 `for G :: "'a group"` 的参数是一个群；
  交进去的是后代类型的 structure term 时，交的是它的 view（`ordered_group.group O`），读取时补上。
- `P = t`、`q = t`：t 可以是 P 那个 view（或 view `q`）的类型，也可以是 major chain 上更靠后代的类型，类型层替用户套上那串 projection：
  `\<S>` 是群时 `monoid = \<S>` 与 `monoid = group.monoid \<S>` 读出同一个项；`ord = g`（g 是格）读成 `ord = lattice.order g`。没有这样一串 projection 时是普通的类型错误。
- `if K: "'a group"` 展开成 `for K :: "'a group" if K: "group K"`，子句名取变量名：
  - concept 按写出的类型名认，不展开类型缩写：`if K: "'a comm_group"` 得 `comm_group K`，不是 `group K`。
  - 用户自己的 `type_synonym` 不指任何 concept：`if K: "'a cg"` 按"不是 concept 的类型"报专门的一句，句末举的例子是缩写展开之后的类型。
  - 引号里的字符串先按类型读，读不成再按命题读；读成不是 concept 类型的类型（`if x: "nat set"`）时报错，不退回去当命题读。
  - 这样引入的参数在常量的参数里排在 `for` 变量之前，照书写的先后；nested concept instance 的 ambient structure 仍排第一。
    例：`… if G: "'a group" and H: "'b group" for ι` 得常量 `emb G H ι`。
  - 引入的参数与某个 `for` 变量重名时，报 Isabelle 自己的 `Duplicate fixed variable(s)`。
- 没写类型的参数连同 `where` 的各条一起推断（`inv = "group.inv G"` 给出 `G :: 'a group`）；
  D 只写名字时类型参数也由这次推断定（`zint: monoid where carrier = "UNIV :: int set" …` 得 `int monoid`）。
  - D 的类型实参里有 `_` 时同此：每个类型参数都是带着那个类型参数的 sort 的推断参数，写出的实参、`_` 外面的类型（`_ list`）、写出的 sort（`_::S`）约束它
    （`"_ uw" where g = "id :: nat ⇒ nat"` 得 `nat uw`；`"(_, 'b::elt, _) pairing" where pair = Pair …` 得 `('a, 'b, 'a × 'b) pairing`）；
    什么也定不下的 `_` 成为带那个 sort 的新类型变量（`"('a::elt, _, 'c::elt) pairing" where pair = undefined …` 得 `('a, 'b::elt, 'c) pairing`）。
    Isabelle 自己对 `_` 的读法（isar-ref：匿名的推断参数）；原版凡连同别的文字一起读类型的命令都这样推断。
  - `if K: "_ C"` 就是 `for K :: "_ C" if K: "C K"`：K 的类型也由这次推断定，记下的条件带推断出的类型实参。
  - 推断是一次读入。必须读得通的部分：D 的类型参数、各 `for` 变量、各条 `if`、各个值照写的样子；读不通时报 Isabelle 自己的类型错误。
    - `where` 的值只在声明里有没写出的类型时才在这一步读；类型都写明了时只由类型层读。
    - 类型是 concept 类型的值，约束到那个 concept 的类型上，类型参数取新的。
  - mark 的结构里用到没写全类型的 `for` 变量时，那里按没有声明类型的变量读（D 区文件 5.5），它的类型由这次推断定。
    这样的 mark 提供的符号另有候选（别的 mark 的，或 original constant）、推断又定不下取哪一个时报歧义；只给操作数写类型不一定够。
    给变量写全类型（如 `for K L :: "'a group"`）之后，照 mark 的规则取最靠前、类型对得上的那个。
  - 其余是线索，照下面的先后一条一条加，加了之后整个声明还读得通的才留下；
    被放下的那一条所说的错由类型层报（"`where` 右边类型不符"那一句，或第 16 节 family 的"类型对不上"那一句）。
  - 线索依次是：
    - `where` 的各条子句（值取路径所期望的类型；不成立而值是 major chain 上更靠后代的 concept 的类型时，取值自己的 concept 在路径所指那个 view 上的类型）；
    - family 成员所接的 `a.P`。接在成员上的声明里，路径只沿 major chain 走的子句不参加这次读入；`a.P` 这条线索被放下时，10.3 的 4b 不查；
    - `others = t`、`= t` 的项给出的每一对"应当相同"的 field 类型。
  - 两条子句各自成立、合在一起冲突时，后一条被放下，由类型层报那个 field 或 view。
  - 试线索时怎样算读得通，依赖 D 区读入时的检查（D 区文件）：
    - "类型未定"（一个符号有几个候选、类型还定不下来）与分不开的歧义算读得通；
    - 类型相抵、"没有候选对得上"、当场报出的错算读不通。
    - 这些试读里，类型推断之后的检查那一段不跑；别的 node kind 的 node 先定不下时（如 dot syntax 启用之后），这条线索算读不通
      （D 区文件 5.9，那里标着【未签】）。
    - 最后那一次读入照常，还未定的由 D 区在用户写的符号上报。
    - 这一批的每一次读入（最后那一次在内）都在 hook `Concept_Instance.Value_Reading` 给的上下文里读，参数是 `where` 的值在这一批里的位置；
      D 区在那里让每个值各成一条陈述（D 区文件 4.6）。
    - 除最后那一次以外，带线索的读入都在这之上再加 hook `Concept_Instance.Link_Reading` 给的上下文，D 区在那里挂上它的读法。
- 条件里出现不是参数的自由变量时不另查：内核拒绝那个定义。

## 5. 同一个 field 经几条路给到时

- 本质：一个 field 不论经几条路得到几个值，这些值必须相同。自动比较比出相同的就此接受；比不出相同的，相等作为 proof obligation 交给用户证。
  两条子句直接给同一个 field 也是这样。
- 各种子句怎样给值：
  - `f = v` 直接给它那个 field，不论路径怎么写：`carrier`、`ord.carrier`（ordered_group 把它映射到 `carrier`）、`group.carrier` 说的是同一个 field。
  - `q = t` 直接给这个 view 自己存的每个 field，值是在 t 上读出的那个 field（如 `order.le int.order`）；
    view 里被 header 映射到别的 field 上的 field，这条子句是经映射给那个 field 一个值。
  - `P = t` 直接给 P 那个 view 的每个 field。
  - family 里所接的 `a.P` 给它所在那个 view 及以下每个 field 它存着的值（inherited value）。
  - `others = t`、`= t` 只补上面都没给到的 field，所以从不参与比较。
- 不看值就拒绝的：子句给到了 header 用项定死的 field（直接给或经整个 view 给都算；最先查，文案在 16.4）；第二个 `others`。
- family 里本条命令写的、路径只沿 major chain 走的子句与 inherited value 之间不比较，归 10.3 的 4b。
- 其余凡是一个 field 有两个及以上的值，每个值都与"存下的值"比较：
  两条子句直接给同一个 field、同一条路径写了两次、view 与它自己存的 field 各给一次，都在内。hidden field 不比较。
- 自动比较：两个值都取类型检查之后、在实例最终类型上的形式；先比 aconv；不同就各自用 selector Simpset 化简、做 beta-eta 之后再比 aconv，类型也算在内。
  不用 theory 的 simpset，不用任何证明方法；上下文是定义这个常量时的，参数（ambient structure 在内）固定，块里有块的 fact。
  selector Simpset 里有一组固定的 HOL 规则，声明之前的 `[concept_import_simp]` 也往里加、从里删规则（8.4），比较的结果随之而定：`UNIV ∩ A` 与 `A` 比成相同。
  比较的运行申请读所有实例的值，不看开关（3.5）；前面已有一条 `rewrites` 等式改写这个 field 时，比较读到的是它给的写法（规则在 selector simproc 之前试，8.2）。
  这次运行里用到的规则若有条件 `concept t`，条件照运行化出的样子交给搜索，搜索照开关读（`contrib/concept` `09ca180`，类型层文件第 14 节第 26 项）：
  只有申请读得到的值帮不上证这种条件。
  用模式写的 field 值隔着两个结构读出来也要比成相同：比较时 selector Simpset 改写两遍，第二遍连以模式开头的值也化开
  （selector simproc 平时不给这种 field 原来的等式，比较里要用上；类型层文件）。
- 比出来不相同（不同或比不出来）而实例有条件时，在实例的条件之下再比一次，结果以这一次为准：
  - 实例的条件就是 proof obligation 也假设的那些（8.1）：每条 `if`；不定义常量的成员是 8.3 假设的 `concept (a.P 参数)`，所接成员的 hidden field 字面是 `True` 时没有。合起来正是 `concept X` 给的。
  - 参数的类型不给条件：只写 `for K :: "'a group"`、没写 `if` 的，什么也不假设。
  - 条件 `concept _` 由 selector Simpset 已有的 solver `concept_condition` 从这个上下文消掉，不另加改写。
  - 所以"相同"是：只要实例的条件成立，值就相同【作者 2026-12-27 09:06:12 UTC（concept A 会话）「赞同 "值相同"的意思变成"只要实例的条件成立，值就相同"」】。
  - 漏写了必要的 `if` 时，经两个 view 写的相等的两个值仍可能比不出相同，那时相等成了要证的目标（类型层文件第 14 节第 21 项）；
    这样的声明在 concept 的工况之外（公共文件 3.6.1 第 9 项）。
- 自动比较的结果有三种：
  - 相同：接受。本文件说的等式这时都证得出（view 等于 source 的等式，`q = t` 给出的在内）；只靠展开定义证不到时，类型层用比较得到的那条定理。
    只在实例的条件之下才相同时，那条定理带着这些条件，靠它证出的 view 等于 source 的等式带前提 `concept X`（6.2）。
  - 不同：两边化成了两个项。HOL 里相等、而 selector Simpset 化不成同一个项的两个值就是这样（`UNIV` 与 `{x. True}`：固定规则不把 `{x. True}` 化成 `UNIV`）。
  - 比不出来：比较时 selector Simpset 的一次调用到达步数上限。
  - 比了两次时，结果是在条件之下那一次的。
- 不同与比不出来都不报错：命令把"存下的值 = 这个值"作为值相等的 obligation 交给用户
  【作者 2026-12-27 14:38:11 UTC（concept A 会话）「在 concept_instance 中如果自动检查发现一个 field 的多个来源无法自动证明相等时，能否给用户生成 proof obligations 让用户去证明？」；
  方案 concept C 定，作者 2026-12-27 约 15:54 UTC（concept C 会话）签】：
  - 命题是 HOL 的等式，左边是存下的值，右边是这个值。两边各取比较留下的样子：selector Simpset 只做了 beta、eta 的照原样，否则取化简之后的
    （比了两次时是在条件之下那一次化出来的）；比不出来的那一对，两边都照原样。
  - 它在 proof obligation 的上下文里证（8.1）：参数固定，实例的条件已假设。所以"相同"就是"只要实例的条件成立，值就相同"；自动比较只是替用户证掉它证得掉的那些。
  - 每个没比出相同的值一条，照 field 在 concept 里的先后，同一个 field 的照子句书写的先后；aconv 相同的只留一条。
  - 这些相等是 `concept_instance` 交的全部目标；它们不提新实例的常量，所以先证。证明结束时才定义常量，证出的定理交给类型层，
    与在条件之下比出相同的值一样用（靠它们的 view 等于 source 的等式带前提 `concept X`，6.2）；声明的其余部分由 `satisfies_concept_axioms` 交（2.1）。
    所以 source、等式、名字、开关都与自动比出相同时一样，`satisfies_concept_axioms` 的目标与用到的规则里不出现这些相等。
  - 不另出提示。写错的值就是一条证不出的目标（如 `0 = 1`）；Isabelle 的 `function` 对重叠的等式也只交 compatibility 的目标。
  - 从值上认 source（6.1）只看自动比较：还没有证的相等不算对得上，认不出也不为此交目标。
  - 仍不用 theory 的 simpset 或证明方法来比：selector Simpset 里规则的多少只定用户要证几条相等（第 17 节第 15 项末条），不定声明接受与否。
- 时机：family 里在 10.3 第 4 步的类型检查之后；family 之外同样做，只是没有 inherited value。
- 存下的值（定义里用的那个）依次取：inherited value；路径只沿 major chain 走的子句给的值；别的直接给的值里书写在先的那个；
  经映射来的第一个值（照书写的先后）；`others` 的值。
- 几条路径只沿 major chain 走的子句值相同时，记作 source 的是沿 major chain 走的步数最少的那条，与书写的先后无关；
  步数相同（`monoid = t` 与 `group.monoid = t`）时取先写的，另一条只拿来比较。从一个 concept 到它的 major parent 算一步，那个 concept 是 refinement 时也算。
  例：`ordered_group` 的结构上 `group = int.group` 先于 `monoid = int.monoid`。
- 同一个比较函数也用在：family 里不定义常量的成员写了的 field 与 `a.P` 的值之间，没比出相同的同样成为值相等的 obligation（10.5）；
  从值上认 source（6.1），只看自动的结果。
- 例：
  - `int: ordered_group where carrier = "UNIV" … ord = int.order`：carrier 直接得 `UNIV`，经 ord 的映射得 `order.carrier int.order`，化简成 `UNIV`，接受，存下 `UNIV`。
  - `carrier = "UNIV" … ord.carrier = "UNIV"` 接受；写成 `ord.carrier = "{x. True}"` 时存下 `UNIV`，第一条目标是 `UNIV = {x. True}`。
  - `ord = int.order  ord.le = "(≤)"`：`order.le int.order` 化简成 `(≤)`，接受。
  - family `int` 里已有 `int.monoid`，再写 `int: ring where add = int_add.group …`：inherited 的 `UNIV` 与 `int_add.group` 的 carrier 比较，接受。
  - `int: ring where others = int_mult.monoid  add = int_add.group`（family 之外）：carrier 已由 `add` 经映射给到，`others` 只补 mult 与 one，不比较；
    两边 carrier 不同时也不报错，只是认不出 monoid 那个 view 整个取自 `int_mult.monoid`，monoid 的公理留给用户。

## 6. source 与等式

### 6.1 source

- 新实例的某个 view 整个取自一个已有的项时，这个项是那个 view 的 source。给出 source 的写法：
  - `P = t`、`q = t` 的 t（套上 projection 之后）；
  - family 里所接的成员。
- `others = t`、`= t` 的 source 从值上认：新实例在 major chain 上没有别的 source（没有 `P = t`，在 family 里也不接在成员上）时，
  类型层沿 major chain 从实例的 concept 自己起往祖先找，取第一个这样的 Q（实例在 major chain 上的一个 view）：Q 里面每个 field 存下的值都与在 t 上读出的相同
  （第 5 节的比较；即离实例最近、最大的那个），把 t 在 Q 上的那个 view 记作 Q 的 source。
  `others` 至少补上了一个 field 时才认。之后与 `P = t` 相同，只有导入的排除（E 区文件 6.9）只看明写的 `P = t`。
  - 例：`zadd: comm_group where others = int_add.group` 与 `where group = int_add.group` 结果一样，用户只证交换律。
  - 例：`zadd: comm_group = int_add.group where carrier = "UNIV"  mult = "(+)"  one = "0"  inv = "uminus"`：
    四个 field 都明写，`= int_add.group` 一个也没补上，群的公理由用户证。
- 新实例在 major chain 上已有别的 source（`P = t'`，或 family 里所接的成员）时，`others = t`、`= t` 不认作 source，另看整个结构：
  `others` 至少补上了一个 field、t 套上 major chain 上的 projection 后（记作 `V t`）正好是实例的类型、
  实例每个 field 存下的值都与在 `V t` 上读出的相同（第 5 节的比较，别的子句与 inherited value 给的在内）时，类型层另存一条 `concept X ⟹ concept (V t) ⟹ X = V t`。
  - 对不上或比不出就不存，不报错。
  - 它不是 source，只给这条声明的 proof obligation 用（8.4 顶上那一试）：不进 selector Simpset、用户的 simpset、表与搜索，不改 view 等式、开关与打印。
  - 例：family `k` 里接在 `k.monoid` 上的 `k: group = zg if g: zg`：monoid 那个 view 沿用 `k.monoid`，`zg` 只补 inv；值都对得上，存下 `k.group = zg`，证明只写 `.`（8.4）。
  - family 之外与 major chain 上的 `P = t'` 同写时也一样。
- view `q` 也从值上认 source：每个 view 单独看；它的每个 field（经 header 映射、与外层共用的 field 在内）存下的值都与在 `C.q t` 上同一路径读出的相同时
  （C 是声明这个 view 的 concept），`C.q t` 是这个 view 的 source，与用户写了 `q = "C.q t"` 一样。
  - 有 `P = t` 或 family 的 source 时照样认：major chain 上只有一个 source，view 各有各的。
  - `others` 至少补上了这个 view 的一个 field 时才认；用户把这个 view 的 field（与外层共用的在内）都明写出来时不认。
  - 不认的：已有 source 盖住的 view（那个 source 的路径不空，是 view 路径的前缀；整个结构的 `X = s` 不算盖住）；子句整个给出的 view；
    header 里把某个 field 写成定值的 view（这种 view 也不能写 `q = t`）；view 里面嵌套的 view。
  - 例：ring（major parent 是乘法 monoid，加法群是 view `add`）的反环 `rop: ring where mult = "λx y. mult y x"  others = R`：
    实例在 major chain 上的 view 没有哪一个的 field 都相同；view `add` 的 field 都相同，`ring.add R` 是它的 source，加法群的公理不用重证。
- 上面几处从值上认，用的都是第 5 节的比较，连同它在实例的条件之下的那一次：只在条件之下才对得上的也认，这时 source 的等式带前提 `concept X`（6.2）。
  - 所以声明里有 `others = t` 与条件、某条子句写的值只在条件之下才与 t 上读出的相同时，这条声明照"那条子句直接写成 t 上读出的样子"的声明处理：
    认出的是在条件之下每个 field 都与 t 相同的那个最大的 view，可以大到整个实例
    【concept A 定：接受，认 source 时照样看条件；作者 2026-12-27 14:36:30 UTC（concept A 会话）交它自决：「那就你自决吧」】。
  - 认出的是整个实例时，实例是 t 的别名，跟着 `others` 的开关走（3.5）：没写 `(transparent)` 时用户的 simp 不在它上面改写，`others` 给的 field 不展开，
    实例也不自动导入（9.6）；每个 field 都有名字 `x.f`（6.4）。
  - 认出的是比实例浅的 view 时，这个 view 以下的 field 没有名字 `x.f`（6.4）；在 `concept X` 之下，用户的 simp 把这个 view 化成 t 的 view。
  - 认出的 view 的公理不再是要证的目标。
  - 例（pb 是 pa 加一个 field `T`，pa 只有 field `S`；`b0: "'a pb" where S = "sxf K" (transparent)  T = "sxf K" (transparent)  for K :: "'a group"`）：
    `xr: "'a pb" where T = "sxf (wrapg.G (idw K))"  others = "b0 K"  if K: "'a group"` 里 `wrapg.G (idw K)` 在 K 是群时就是 K，
    所以 xr 是 `b0 K` 的别名，simp 证不出 `pa.S (pb.pa (xr K)) = sxf K`。
    用户写 `simp add: xr.S`，或写 `others = "b0 K" (transparent)`：那时 simp 证得出这一条，实例也自动导入。
  - 没有采用的：认 source 时不看条件。那样直接写 `q = "C.q t"` 与让 `others = t` 补出同一个值会得到两种结果，"相同"也有了两种意思。

### 6.2 等式

- source 在比新实例浅的 view 上：等式是"view 等于 source"，在 selector Simpset 里，也在用户的 simpset 里（simp 把实例的 view 化成它的 source），
  给它的子句透明不透明都一样（跟着别名的子句走的带名字的 view 的 source 除外，3.5）；不起名，由 selector simproc 给出，配 Sledgehammer 的 fact trigger。
  它从常量定义出来的那一刻起就在 selector Simpset 里。
- source 与新实例同一个类型（带条件的 refinement 成员；refinement 的 concept 上与它共用类型的 `P = t`；给出整个结构的 `= t`、`others = t`）：
  等式是 `X = s`。它不登记成改写规则，simp 不用它，`concept_fact` 的搜索也不沿它走：给一个实例起别名是有意的，两者视作不同。
  命令只在新实例自己的 proof obligation 里用它（8.4）；用户要它时写 `[[concept_selector "X"]]`（6.4）。
  实例已有别的 source 时 6.1 另存的 `X = V t` 也只在那里用，而且不带下面这些 view 的等式。
  X 在 major chain 上比它浅的 view 各有"view 等于 source 的 view"的等式（`group.monoid zadd = group.monoid int_add.group`）。
  family 的成员的这些等式总在 selector Simpset 与用户的 simpset 里；别名的跟给出 s 的那条子句走：透明时在，不透明时都不在，别名整个不动（3.5），
  只有申请读值的运行（第 5 节的比较、8.4）照透明读。
- 等式带的条件：两边各带一个 `concept _`；某一边的 hidden field 字面上是 `True` 时那一边没有条件。
  major chain 上的 projection 不动 hidden field（`concept (C.P x) = concept x`，类型层文件），所以 view 那一边的条件写在 view 下面的项上；
  带名字的 view 那一边字面是 `True`（下面"source 是带名字的 view 的项"那一条）。
  - 类型层存着"实例成立则 source 成立"的蕴含（9.3）时，只带实例那一个条件。存着这条蕴含的有：family 的成员；
    实例给出的一条前提（ambient structure 的 concept fact 或一条 `if`）读作 source 的 concept fact：参数、`= t` 或 `P = t` 配上的 `if 名字: "t"` 都是这样。
    最后这一种只对 major chain 上的 view 与整个结构成立；source 给的是 view `q` 时，等式留着 source 的条件：
    `concept K ⟹ group_hom.H (id_hom K) = K`。
    例：`concept (sub.group G H) ⟹ group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`；
    3.2 的 subog 是 `concept (subog H) ⟹ ordered_group.group (subog H) = sub H`，3.1 的 normal 是 `concept (normal N) ⟹ normal N = sub N`。
    view `q` 的 source 只在实例的条件之下才与值对得上（第 5 节）时，source 的条件不留：等式本来就带 `concept X`（下面第二条），蕴含不再添条件（类型层文件 6.4）。
  - 没有这条蕴含时两边各带各的。例：8.4 的 subcg 没写 `if subgroup: "sub H"`，是 `concept (subcg H) ⟹ concept (sub H) ⟹ subcg H = sub H`（类型层文件 6.4，那里标着【未签】）。
  - source 只在实例的条件之下才与值对得上（第 5 节）时，实例那一边总带 `concept X`，view `q` 的等式也带；source 那一边照上面两条。
  - source 靠值相等的 obligation（第 5 节）才与值对得上时，与上一条相同（X 的 hidden field 字面是 `True` 时没有 `concept X`）：
    那几条相等在常量定义之前就已证出（2.1），没有哪条等式带着它们作前提。
  - source 是带名字的 view 的项 `C.q u` 时，`concept (C.q u)` 字面上是 `True`，等式不带条件、总生效（只在实例的条件之下、或靠值相等的 obligation 才对得上的除外：带 `concept X`，上面两条）。
    后果：给一个带条件的实例起别名而不假设那个条件时（`others = zmod_ring n` 而没写 `prime n`），那个 view 成了目标 `monoid (C.q u)`，
    可能比逐个 field 拆出的公理难证；用户要避开时把这个 view 的 field 都明写出来，类型层就不认它的 source。
- 要保住的性质：把新实例的一个 view 改写成别的 structure term t 的等式，只在 `concept t` 成立时生效：
  t 的 hidden field 字面上是 `True` 时，t 那一边不带条件（上一条带名字的 view 的项就是这样）；
  类型层存着"实例成立则 t 成立"的蕴含时，由实例的条件经这条蕴含带出；其余带条件 `concept t`，由 selector Simpset 的 solver `concept_condition` 查表消掉。
  所以 view 取自一个没人知道性质的 structure term 时（`where ord = some_order`），等式只在 `concept some_order` 查得到时生效；
  查不到时 view 的项不变，stage one 照构造拆。以后新加的"把新实例的一个 view 换成别的 structure term"的等式或步骤都带这个条件。
- 这些"view 等于 source"的等式还喂给 intro table 的补全（B 区文件 33.1；门槛与量到的在 B 区文件 38.3）。
  同类型的 `X = s` 不喂；不透明的别名的 view 等式也不喂，补全与搜索一样把别名与它的 source 当两个结构。
  用它们给规则的变量代值补出来的规则，stage one 不算可用的规则（8.4）。

### 6.3 整个 view 由一个项给出

- `where ord = int.order`：类型层抽出 view 的 field，检查被映射的 field 一致（第 5 节），给出 view 等于 source 的等式 `ordered_group.ord int.ordered_group = int.order`；
  不挂 `[simp]`、不起名，由 selector simproc 给出，用户写 `simp` 就得到。obligation `order (ordered_group.ord X)` 经它由已有的 fact 关掉。
- 给出的是没有前提的 global concept instance：等式没有条件。
- 给出的是参数或依赖参数的项：等式带条件 `concept K`，不是 `group K`。例：

```
concept_instance id_hom: group_hom where G = K  H = K  ι = "λx. x" if K: "group K" for K :: "'a group"
```

  得到 `concept K ⟹ group_hom.G (id_hom K) = K` 与 `concept K ⟹ group_hom.H (id_hom K) = K`
  （这里的 group_hom 直接声明在两个群上，没有 major parent，view 是 `G`、`H`，field 是 `ι`，A 区文件）。
- 这个 view 下面的 view 有由 projection 的定义式读出的等式时（hom 的层级，类型层文件），类型层给每个这样的 view 各记一条 source，是给出的那个项下面对应的 view。
  例（这里的 group_hom 是类型层文件的 hom 层级里的那个，major parent 是 monoid_hom）：`X: group_hom where GA = K` 时
  `monoid_hom.MA (group_hom.monoid_hom X)` 的 source 是 `group.monoid K`。
  从 K 到那个 view 的 projection 都是 major chain 上的 projection 时，等式带 K 的条件；中间有带名字的 view 的 projection 时两边的 hidden field 都是 `True`，等式不带条件。

### 6.4 selector 等式

- 常量定义不做 simp。"selector 作用在实例上等于什么"的等式
  （`monoid.carrier (group.monoid int.group) = UNIV`、`monoid.carrier (group.monoid (group.sub G H)) = H`）不预生成成 simp 规则、不进任何 simpset；
  用户的 simp 里每个 selector 与每个 view 的 projection 各一个 selector simproc，照 3.5 的开关现场合成（机制在类型层文件）：不展开的 field 上它不给存下的值。
- 谓词 `concept` 不在其列：`concept t` 的等式不进任何 simpset；要 `concept t` 时用 `concept_fact`。
- 用模式写的 field 值：原形不给，只在参数写成显式元组时给分解后的形式（`mul (prod \<S> H) (x1, x2) (y1, y2) = (x1 * y1, x2 *⇘H⇙ y2)`）。
  哪些值算"以模式开头"由类型层判。导入做的副本用同一个 simproc，导入不另做 case 分解（E 区文件）。
- 带条件的 selector 等式的条件都形如 `concept _`：整个 view 由依赖参数的项给出（6.3）；view 等于 source 而两边的 hidden field 不都是 `True`；hom 层级下的 view。
  selector simproc 返回带条件的改写，只消掉类型层由声明推出的定理消得掉的前提（hidden field 是 `True`；由等式的另一条前提经存着的蕴含推出），不调 `concept_fact` 的搜索；
  其余前提交给 simplifier 的 prover（用户的 simp 里是 solver `concept_fact`，selector Simpset 里是 solver `concept_condition`）。条件消不掉时这一处不改写。
- 实例自己的每个 field 的等式有名字 `x.f`（f 是这个 field 在 `where` 里最短的路径，类型层导出）：`zint.carrier`、`zint.mult`、`zint.one`，
  nested concept instance 是 `group.sub.carrier`。
  - 名字给 x 自己的 field：它不是 family 里沿用来的；从 x 到这个 field 的路径上，没有哪一段非空的前缀上站着一个 view 的 source（3.5 第 2 条）。
    别名的 source（空路径上的那个，以及跟着别名的子句走的带名字的 view 的 source）不算；不看开关、不看前提证没证出。
  - 所以别名的 field 透明不透明都有名字；沿用来的 field 没有，用户写所接成员的名字；比实例浅、有 source 的 view 以下的 field 没有，用户写 source 的名字
    （`zr2: ring where monoid = zm …` 没有 `zr2.mult`，写 `zm.mult`）。
  - header 映射掉的 field 只有一个名字：`zr: ring where … add.inv = "uminus"`（view `add` 逐个 field 给）有 `zr.add.inv`；`add.carrier` 映射到 `carrier`，只有 `zr.carrier`。
  - 等式由类型层从记录造：`读这个 field (x ?xs) = 存下的值`，照写的样子，值以模式开头的也一样；参数是 schematic 的，不带前提，
    带条件的实例与 nested concept instance 也一样（实例常量的定义没有条件）。别名的 field 右边是在 source 上的读法（`group.inv zadd = group.inv int_add.group`）。
    所以 `simp add: x.f`、`unfolding x.f`、`[unfolded x.f]` 都用得上。
  - 名字是动态 fact：等式在声明时造一次、存下，读到时搬进读它的 theory；它不在任何 simpset 里。
    名字从常量定义出来那一刻起就有，proof obligation 的证明里也可以写 `simp add: zint.mult`。
  - 用户不能给这些等式另起名字，也不能改名字；要别的名字时写 `lemmas`。
  - "view 等于 source"、由 projection 的定义式读出的等式、`X = s` 照旧不起名（6.2）。
- 在证明里用 `simp`、`simp add: x.f`，按项拿用 attribute `concept_selector`。
- `[[concept_selector "t"]]` 给出 selector simproc 在 t 上的那条等式，右边再由 selector Simpset 化简下去，`concept _` 前提照留；
  simproc 什么都不给（不展开的 field 在内）、t 又不是与 source 同类型的实例（下面那一条）时报错（A 区文件）。
  `h[concept_selector f]` 就是 `[[concept_selector "f t"]]`，t 从 fact h 里读。
- Sledgehammer 由一个 fact trigger 拿到它们：field 有名字、而 `concept_selector` 在那里什么都不给或给出同一条定理时写名字，
  `int.group.inv` 读回 `group.inv int.group = uminus`，不展开的 field 也这样给；其余写项的形式 `[[concept_selector "<项>"]]`。view 的 projection 作用在任何 structure term 上（块里的 `\<S>` 在内）也触发。
- 把一个与 source 同类型的实例写成项（`[[concept_selector "sub.comm_monoid G H"]]`）得到它与 source 之间的等式；命令不为它绑 fact 名。
- selector 在实例上的值也喂给 intro table 的补全（B 区文件 33.1）：每个展开的 field 一条 `f (c ?xs) = value`（`f` 是这个 field 的 projection），由类型层给出；值以模式开头的、实例没有定下的 field 不给。
  带条件的实例上每条前面放 `concept (c ?xs)`，与它的 `rewrites` 等式一样；补出来的规则不拆。用它们给规则的变量代值补出来的规则，stage one 同样不算（8.4）。

## 7. 实例的常量、名字与 fact

### 7.1 三种实例，三种名字

| | nested concept instance（`concept_instance x: D … for a: A`，在 C 的块里或带 `(in C)`） | global，x 没有声明为 family | global，`concept_family x` 之后 |
|---|---|---|---|
| 常量 | `C.x :: C ⇒ A ⇒ D` | 普通常量 `x`，有无参数一样 | `x.D :: D`，不建祖先的常量 |
| 裸名上的 fact | `C.x` | `x` | `x.D` |
| instance context | `context C.x` | `context x` | `context x.D` |
| 继承（一致性检查、view 等于 source、沿用 field） | 无 | 无；同一个 theory 里再写一次 `x: D'` 是常量的重复声明，Isabelle 报错；别的 theory 里写同名的实例，定义的是那个 theory 名下的另一个常量，不继承前一个 | 有（第 10 节） |
| 有名字的导入副本 | `C.x.E.fact` | `x.E.fact` | `x.D.E.fact` |
| field 的等式的名字（6.4） | `C.x.f` | `x.f` | `x.D.f` |

- global concept instance 没有 `ambient`。
- 一条命令只定义一个常量，不建祖先的常量：`int: group` 只定义 `int.group`，不顺手建 `int.monoid`；`monoid (group.monoid int.group)` 由 `concept_fact` 经 parent rule 推出。
  用户先声明了 `int.monoid` 时，simp 把 `group.monoid int.group` 化成 `int.monoid`，写法只有一个。
- 实例在 major chain 上各个 view 上的 fact 不静态绑名字，由 `concept_fact` 推出。
- 实例上的派生结构不生成常量：`int.ring.add` 是项 `ring.add int.ring`。
- 常量名和 fact 名是两个名字空间：`thm int.group` 是"int.group 是群"，与导入的副本 `int.group.assoc` 并存。
- 一个 nested concept instance 的名字只对应一个实例；nested 的没有 family。带参数的实例要成一座塔，用 global 的 family。
- global 的 parameterized concept instance 合法但不推荐，推荐写成 nested concept instance；没有 `concept_family sub` 时常量叫 `sub`，有了叫 `sub.group`。
- global concept instance 可以只有条件、没有参数（`concept_instance f: field … if p: "prime (37::nat)"`）：hidden field 是条件的合取；
  裸名上是 iff `D x ⟷ 条件的合取`；intro rule `条件 ⟹ D x` 挂 `[intro]`；每条条件一条 destruction lemma，没有 `ambient`；有 `of_concept`；
  `context x` 不固定变量，假设 `concept x`，lemma 导出成 `concept x ⟹ …`。
- 子结构不跨类型：`group.sub` 只造群；每个要有自己子结构的 concept 在自己的块里声明实例。
  `group (group.sub G H)` 就是"H 是 G 的子群"的写法，不另造谓词；要兼容别处的名字时写一行 `definition subgroup H G ≡ group (group.sub G H)`。
  `normal`、`ideal`、`quotient` 同样是 nested concept instance。
- 后代要自己的实例的三种情形：结果要是后代的类型（有序群的子结构要有序）；后代要更多条件与更强的 ambient structure；后代加的数据要随 carrier 变。
  后代拥有自己的类型时，可以沿用祖先的实例名，也可以另起名字（`monoid.submonoid`、`group.subgroup`）。

### 7.2 nested concept instance 的名字

- 它是 ambient structure 的 concept 的 static notation table 里的一个名字（D 区文件）；同一个类型上，一个名字只有一个意思。
- 拥有自己类型的 concept 里的实例名可以与祖先的类型来的名字相同：它盖住那个名字，只对自己的类型生效，两条声明谁先谁后都一样。
  例：monoid 里有 `sub`，group 里再声明 `sub`，接受；群上的 `sub` 是 `group.sub`，monoid 的写长名 `monoid.sub G H`。
- refinement 里的实例名只能是新名字：这个名字在它的类型上已有意思时，这条 `concept_instance` 被拒绝
  （group 有 `sub` 时，`concept_instance (in comm_group) sub …` 被拒绝）。
- 一个名字在某个 structure term 上指哪一个，由 mark、所在的块与 structure term 的类型定，不看关于这个 structure term 的 fact。
- 证明之前命令调 D 区的"声明处的检查"：在定义常量之后、陈述 proof obligation 之前；它拒绝时这条命令报错，常量不留在 theory 里（文案在 D 区文件）。命令调 hook `Concept_Instance.Defined`，D 区在那里挂上这项检查。
  - 查过就把名字写进 static notation table，与块里的 `definition` 相同（D 区文件 3.7）：此后读的 `rewrites`、`shows`、它们的 attribute 与证明在块里用短名 `sub H` 写新实例，与块里后来的命令一样；
    `if` 子句上 attribute 的参数在证明之后才算（7.5），也读成新实例。
    `for`、`if` 的命题、`where`、`= t` 在常量定义之前读，照旧读不到它。证明失败时什么都不留下。
    【作者 2026-12-31 11:47:03 UTC 在 D 区会话「准许并签」】
  - 先定义常量再查：查的就是随即写进 static notation table 的那个常量，命令不另造一个还不存在的常量；块里的 `definition` 也是定义之后查。
  - 一条声明另有错时（`define_instance` 报的子句的错），先报那些，改好之后才报名字被拒绝；被拒绝时定义常量所做的工作白做。
    块里的 `definition` 也是这个先后（先定义，再由 hook 查）。
- 同一个 concept 在同一个 theory 里把同一个名字声明两次：Isabelle 自己拒绝（两个常量全名相同，定义常量时报 `Duplicate constant declaration`，在 D 区的检查之前）。
- 在后来的 theory 里再声明同一个名字：新的取代旧的，此后短名与长名指新的常量；
  ambient structure 的 concept 自己的 component（field 的 accessor、view 的 projection）不在此列，照下面的名字检查报常量重名。
  例：group 的块在 theory T1 里定义了 `foo`，后来的 theory 里 `definition (in group) foo` 也接受，此后 `foo` 与 `group.foo` 指新的常量。
  互不相干的两个 theory 各取代一次时，合并之后两个都留着，用到这个名字时报歧义。
- 不是这条命令自己写下的冲突（经 major parent、header 的假设、view、nested concept instance 带进来的两个意思；theory 合并之后才出现的两个意思），
  声明处不拒绝，读到这个名字的地方才报歧义。导入不碰 notation。
- 被盖住的常量写长名（`monoid.pow \<S> x n`）。
- 常量的覆盖只管 `definition` 与 nested concept instance，不管 field 与 view：header 的 field 与 view 照旧不许与继承来的 field、view、带名字的项同名；
  field 或 view 与祖先里的 `definition`、实例同名时不查、不报错，后代的 field 或 view 盖住它。
- 证明之前命令调 A 区的名字检查，先查是不是 concept 名，再查另两样：
  - 不是 family 成员的实例（concept 里外都算），照写的名字是任何 concept 的名字时被拒绝（`(in comm_group) group`、`(in comm_group) monoid`）；family 成员不查。
  - nested concept instance 的名字是 ambient structure 的 concept 自己的 component（field 的 accessor、view 的 projection）时，报常量重名那一句。
  - 实例的 fact `C.x` 与 concept 的声明造的 fact 同名：同一个 theory 里，系统起的名字报 A 区的那一句，用户写的名字由 Isabelle 在存 fact 时报重复；
    后来的 theory 里 flex mode 报"hides the existing fact"那句 warning，strict mode 报错。
  - 叫 `item_rules` 时报 A 区保留名那一句（句末是 `a theorem`）。

### 7.3 裸名上的 fact、实例的 intro rule、classical attribute

- 每个 `concept_instance` 恰有一条实例的 intro rule，在 intro table 里。
- 没有前提的实例：裸名上绑这条规则本身，如 `int.group: group int.group`；family 里不定义常量的成员是 `x.D : D (x.P)`，
  `x.P` 的 hidden field 不是 `True` 时是 `x.D : concept (x.P ?xs) ⟹ D (x.P ?xs)`。
- 有前提的实例（nested concept instance、带条件的 global concept instance）：裸名上绑 iff `D (C.x ?S ?a) ⟷ ⟨premise list 的合取⟩`，不挂任何 attribute；
  分开前提的规则 `⟨premise list⟩ ⟹ D (C.x ?S ?a)` 只在 intro table 里，没有名字。
- 没有 `.intro`、`.iff` 名。
- 用户要引入 `D (C.x S a)` 有三种写法：`proof concept_fact`（用实例的 intro rule，规则里的 concept 前提全由它闭合，不是 concept fact 的条件留成子目标；
  有一条 concept 前提闭合不了时失败，不留部分进展）；`C.x[xOF …]`；`unfolding C.x`。
- classical attribute 按带不带条件分：
  - 不带：`[intro!]`。(a) 不带参数的 global 实例的原子 fact，如 `group int.group`；(b) 带参数、不带条件的 global 实例，如 `ring (int_mod ?n)`；
    (c) 不带条件的 nested concept instance `C ?S ⟹ D (C.x ?S ?a)`；family 里不定义常量的成员的 fact。
  - 带：`[intro]`，挂在只在 intro table 里的那条分开前提的规则上。
  - 原子 fact 不挂 `[simp]`；iff 不挂任何 attribute。
- 后果：
  - 带条件的规则只在 `auto` 的搜索阶段用，`auto` 不把条件拆给用户看；要看写 `apply concept_fact`。
  - 普通规则用合一：目标的 structure term 是未知量时会被实例化成实例的 structure term 去试，可回溯。
  - (c) 类挂 `[intro!]` 时，用户另写的、结论相同的普通 `[intro]` 规则要到 safe 阶段之后才有机会，那时目标已变成 `C S`。
  - `safe`、`clarify` 只用 `[intro!]` 的；`blast`、`fast` 与 `auto` 的搜索阶段两种都用。
- `auto` 先跑 simp，各条条件都能由 simp 证掉时目标在那里就证完；这些规则补的是 simp 证不出的部分。

### 7.4 premise list 与 hidden field

- 实例的 premise list：用户写的各条 `if` 照书写的先后；
  nested concept instance 在用户写的条件推不出 `C \<S>` 时，最前面加 `C \<S>`。用户写的条件从不删、不换序，即使其中一条是多余的。
- hidden field 存 premise list 各条的合取：空表是 `True`，一条就是那一条，几条是右结合的合取；hidden field 不拆分。
  唯一的一条是字面的 `True`（`if c: "True"`）时 hidden field 字面是 `True`：凡看 hidden field 字面是不是 `True` 的地方
  （instance context 的假设、`rewrites` 等式的前提、view 等式的条件）都算没有条件；
  iff、intro rule 与 classical attribute 仍照有这条条件造（裸名上是 iff，规则挂 `[intro]`）。
- iff 的右边、intro rule 的前提、xOF 的位置都照 premise list 造；用户写的某条条件本身是合取时，xOF 照存下的表拆，位置对得上。
- 判断 `C \<S>` 推不推得出：
  - 在从 theory 建起的上下文里固定 `\<S>` 与 `for` 变量，只假设用户写的条件；ambient structure 的块里的假设不在里面。
  - 用户写的每条条件照先后各作为一次拆（assumption destruction 连同 activation），然后对 `C \<S>` 跑不留条件的搜索（B 区文件；与 selector Simpset 的 solver `concept_condition` 用的是同一个）；证得出就判为推得出。
  - 这几次拆的上限固定为 50，不可配置；到了就停，不报错、不出 warning，只在开着 `concept_extraction_trace` 时由 B 区文件 15.4 的第一条说出；被拦下的后果只是判为推不出，`C \<S>` 照旧留着。用户写的几条条件共用这一个上下文。
  - 判断是确定的：selector Simpset 限的是步数，同一份输入、同一个 theory 内容判出同一个结论。
  - 它不是逻辑蕴含：两条条件合起来才推得出、或 ambient structure 只在 view 之下的情形判为推不出。
  - 结果随声明处 theory 的内容而定，定下之后不变：之后登记的规则与 theory 合并都不改变已声明的实例；
    同一段声明在内容不同的 theory 里可以得到不同的 iff、intro rule 与 xOF 位置，两种都正确（第 17 节第 1 项）。
- 判为推得出时：iff 的右边没有 `C \<S>` 那一项；hidden field 里也不存它；xOF 少一个位置。
- 两种结果下都不变的：常量、它的类型与参数（ambient structure 仍排第一）；proof obligation 的上下文与 obligation；instance context；`of_concept` 的陈述；
  导入的副本；`rewrites` 等式的前提；view 等式带的条件；classical attribute（按有没有用户写的条件定）；`C.x.ambient` 的名字与陈述。
- nested concept instance 的 hidden field 从不是 `True`：没有条件时存 `C \<S>`，有条件时至少存一条用户写的条件；没有条件时判断总是推不出。
- 用户自己写了 ambient structure 的 fact（`if g: "group \<S>" and p: "…"`）：判为推得出，表是 [g, p]；`C.x.ambient` 与 `C.x.g` 陈述相同，两条都在。
- 不存标记、不加提示、不加检查；命令结束时印的 iff 与 `thm C.x` 显示是哪一种结果。
- 例：`normal` 判为推得出：表是 [subgroup, conj]；iff `group (group.normal ?G ?N) ⟷ group (group.sub ?G ?N) ∧ (∀x h. …)`；
  规则 `group (group.sub ?G ?N) ⟹ (⋀x h. …) ⟹ group (group.normal ?G ?N)`；`group.normal.ambient : concept (group.normal ?G ?N) ⟹ group ?G` 照旧；
  手写时是 `group.normal[xOF s c]`。`sub` 的条件都不是 concept fact，判为推不出，规则带 `group ?G`。

### 7.5 destruction lemma、`of_concept` 与保留名

- 每条条件一条 destruction lemma，名字是实例名加条件名，前提写成 `concept (实例的 structure term)`：`group.sub.closed : concept (group.sub ?G ?H) ⟹ …`。
  所以关于这个 structure term 的任何 concept fact 都拆得开它。
- nested concept instance 另有 `C.x.ambient : concept (C.x ?S ?a) ⟹ C ?S`（`group.sub.ambient : concept (group.sub ?G ?H) ⟹ group ?G`），在判断的两种结果下都在。
- destruction lemma 声明的先后是 `ambient` 第一，然后用户写的各条条件照 premise list 的先后；它管 assumption destruction 拆的次序。
- `if` 子句上写的 attribute 属于它的 destruction lemma，含义与 concept header 的假设上的相同（A 区文件 4.5、7.5）：
  - It is evaluated once in the context of the obligation, its arguments read there.
    The theorem it is given is the condition as that context assumes it, the fact that the proof has under the condition's name:
    the outer `⋀` opened, the condition's own variables schematic, its own premises premises (`subset: ?x ∈ H ⟹ ?x ∈ carrier`),
    as Isabelle's `assume` gives it and as a header assumption is given (design A 4.5).
    So intro, elim, dest, trans, sym, symmetric, of, where, OF, THEN count the condition's own variables and premises, never `concept t` or a parameter of the instance:
    `if subset [dest]: "⋀x. x ∈ H ⟹ x ∈ carrier"`, `if le [of 5]: "⋀k. k < card H + 9"`.
    What they leave of the condition leaves as the destruction lemma does (premise `concept t`).
  - For the template rules package, `concept t` is a template parameter where these attributes are evaluated: a condition is a law of the instance.
    So `template […]` and `template_chain […]` without a pattern take `concept t` as the trigger premise, whatever premises the condition has:
    `if conj [template [simp]]: "⋀x h. x ∈ carrier ⟹ h ∈ N ⟹ x * h * x⁻¹ ∈ N"`, `if mult_in [template [intro, simp]]: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H"`.
    A condition with a premise about a predicate marked `[template_parameter]` then has two such premises and needs a pattern (the template package's error for several template parameters).
    This is the one point where an `if` clause differs from a header assumption and from a lemma of a block, where a rule with a premise of its own needs `on`.
    The mark is made in the context of the evaluation only (`Template_Declaration.parameter_add`); the rule that the theory keeps has `concept t` as its first premise.
  - An attribute that refuses the condition says so when the proof is finished, as for `rewrites` (section 17 item 16).
  - 声明性的部分作用在存下的那条上，在 theory 与块的每一层上（9.2）；
  - 命令自己的证明里条件照旧是不带 attribute 的假设；包自己对条件的用法（premise list、iff、intro rule、assumption destruction、交给类型层的蕴含）用 attribute 之前的那条。
  - 不写 attribute 的条件不声明任何东西，与 locale 的假设、concept header 的假设一样；要它在实例的每条 fact 上作规律用时写 `template […]`，只写 `[simp]` 是把一般的 lemma 放进 simpset。
  - 来历：case 18（`concept_C_case18_2026-12-30/decision_fable.md`，D1–D3）；作者 2026-12-30「准许，写进设计 C 并实现」。
    The condition opened and `concept` marked: `concept_C_if_attributes_2027-01-02/decision_fable.md` (option 1); the owner 2027-01-02, relayed by C2: 「赞同你的建议」.
- 每个有自己常量的实例另存一条 `x.of_concept : concept (实例的 structure term) ⟹ D (实例的 structure term)`，D 是声明时写的 concept：
  `group.sub.of_concept : concept (group.sub ?G ?H) ⟹ group (group.sub ?G ?H)`。形状对每个实例都一样；hidden field 是 `True` 时前提恒成立。
- `of_concept` 不进 intro table；它用于补强（第 13 节）、用户按名字手动用、导入（给出 import site 的 concept fact）。
- 实例的 intro rule 与 iff 由 `of_concept` 与 hidden field 的等式做出，所以它们的前提正是 premise list。
- 手写 `group.sub.closed[xOF s]` 时，s 是 `group (group.sub G H)` 或祖先的 view 上的 `monoid (group.monoid (group.sub G H))` 都可用。
- family 里不定义常量的成员没有 `of_concept` 与 destruction lemma（它的 fact 自己就是那个形状）。
- `ambient`、`of_concept`、`rewrites` 对每个实例都保留，不论这个实例绑不绑它们（global concept instance 没有 `ambient`，不定义常量的成员没有 `of_concept`）。
  `if` 子句的名字三个都不能用，`rewrites` 的等式不能叫 `rewrites`。
- D 里路径只有一个词的 field 的名字（`carrier`、`inv`，沿用来的在内）也对每个实例都保留，不论这个实例给不给它名字（6.4）：
  `if` 子句、`rewrites` 的等式都不能用，报 16.7 保留名的两句。
  理由：A 区文件 5.3 的总规则"系统替用户造的名字被再用一次时报错"；保留的名字只由 D 定，不随 family 与 source 变。
- 反过来，`ambient`、`of_concept`、`rewrites` 也是保留的 component 名（A 区文件 12.12）。concept 的 header 里，field 和 view 都不能用，加引号也一样。
  否则 field 的等式可能与实例自己的 fact 重名：`x.ambient` 是 destruction lemma，`x.of_concept` 给出实例的 concept fact，`x.rewrites` 是留下的那组 `rewrites` 等式。
- 命令不定义别的常量；除 field 的等式的名字（6.4）之外不绑定别的 fact。

## 8. proof obligation

### 8.1 proof obligation 的上下文

- 固定 `for` 变量（与 `if x: "类型"` 引入的参数）；把 `C \<S>`（nested concept instance 才有）与实例的各条 `if` 作为假设引入。
- 实例的 structure term 的头常量在这个上下文里按它在 structure term 里的类型读（不定义常量的成员是所接成员的常量），
  所以多态实例上 `rewrites` 等式、等式上 attribute 的参数与用户的证明里写的这个常量，都与 obligation 说同一个类型。
- 这些假设经 assumption destruction 进 intro table，不随 `auto_concept_extraction` 的设置（它们是命令自己的假设）；
  拆的上限是 `concept_extraction_limit`（默认 100），撞上限时一个声明至多一行 warning，怎样数与文案在 B 区文件。
- 它们像 `assume` 引入的 fact 一样可以按命题取到（`by fact`、`‹命题›`），有名字的也可以按名字取。
- 由类型层交回的本次实例自己的等式 `concept X = …`（X 是本次实例）加这些假设得到 `concept X`，记进上下文，不插进子目标的前提。
- 这一套假设与 instance context 的（至多一条 `concept t`）不同：这里实例的 fact 正是要证的。
- 值相等的 obligation（第 5 节）在这个上下文里陈述、证明，那时常量还没有定义；`satisfies_concept_axioms` 的目标也在这个上下文里（2.1）。

### 8.2 `rewrites` 等式

- 写法、名字、fact `rewrites` 与存下的形状在 E 区文件；这里只写 proof obligation 这一侧。
- 在 proof obligation 的上下文里、常量定义之后读，等式里可以写新实例自己，块里也可以用它的短名（7.2）；别的没见过的名字是这组等式的变量，不报错。
  有值相等的 obligation 时，常量在 `concept_instance` 的证明结束时才定义：等式在那时读、判，本节的报错与 warning 也在那时出；它们的 obligation 由 `satisfies_concept_axioms` 交（2.1）。
- 每一项都必须是"前提 ⟹ 左 = 右"的形状（HOL 的 `=`，前提可以没有）；别的形状在声明时报错（文案在 16.7），先于下面各项检查。
  - 报错的有：写在量词底下（`∀x. …`、`⋀x. …`）、结论是合取（`l = r ∧ …`）、写成 `≡`、不是等式的命题。
  - 理由：命令的其余部分（判多余、左边的检查、存下时化左边、补全读左边的 head 常量）都假定这个形状；
    不报错时，`∀`、合取在证完之后以 Isabelle 的内部异常结束，`≡` 跳过左边的检查与化左边。
    用户不失去什么：没见过的名字本来就是变量，几条等式用 `and` 隔开。stock 的 `interpretation … rewrites` 也只收等式。
- 等式在 8.1 的上下文里读，实例的常量的类型是它在 structure term 里的类型，所以多态实例上等式与它的前提说同一个类型；等式上 attribute 的名字也在这里查。
- 每条等式按整个左边判：不论哪个实例声明它、左边是不是它自己的 view，判法相同。左边取它存下的样子（头上那个常量的各个参数用 selector Simpset 化过，9.4），
  再用有上限的 selector Simpset 把整个左边化成 selector-normalized form：
  - 化出来与右边整个化出来的是同一个项：多余；
  - 类型层给的等式在左边的头上把它改写成了另一个项：冲突，在声明时报错（16.7），两种模式相同。
    类型层给的等式是 selector simproc 给的四种：实例的 source 的等式、由 projection 的定义式读出的等式、header 的 `where` 映射的 field 的等式、selector 在实例上的值。
  - 其余照收；别的 `rewrites` 等式在头上把左边改写成了另一个项的也照收，两条都留着（E 区文件 6.5）。改写成同一个项的按第一条算多余。
  - 上面三条说的"同一个项""另一个项"都不计 eta 的差别，与第 5 节比较值时相同：
    `mult = "(+)" (transparent)` 之后的 `monoid.mult e = (λx y. x + y)` 多余，不冲突；`mult = "λx y. x + y" (transparent)` 之后的 `monoid.mult e = (+)` 也一样。
  - "头上"包括头上那个常量连同它的前几个参数（函数值的 field：`monoid.mult X x y` 里的 `monoid.mult X`），与类型层判"可能在头上改写"的读法相同。
  - 合取那一条（下文）先于这里的判断。
  - 化的时候 view 等式取证明结束之后的那种形式（6.2）（读的时候把 9.3 将要交给类型层的蕴含当作假设，只用来比较项，不存；类型层文件），
    selector Simpset 取加进本实例自己的 `rewrites` 之前的，正在声明的实例自己的 source 已经在里面（不透明的别名的 view 等式不在，3.5）。
  - 每条多余的等式在它的位置上发一条 warning，并忽略：没有 obligation，不登记 simp，不进 `x.rewrites`，用户给它起的名字也不绑。
    一条等式多余与否只看 theory 与这条等式自己。
  - 冲突报错的理由：类型层给出值的项（一个有 source 的 view、`where` 给了值的 component）只有一种 selector-normalized form。用户的等式若把它改写成另一个项，simp 先试用户的规则，
    这条等式声明之后存下的条目取用户的 selector-normalized form，声明之前存下的条目与照 `where` 子句的值写的目标仍是类型层给的 selector-normalized form，按先后分成两种 selector-normalized form，
    写成另一种的目标从这些条目证不出。这里不像第 5 节那样把相等交给用户证：两个值证出相等之后只存下一个，selector-normalized form 仍只有一种；
    这条等式证出来之后仍是 simp 里的一条规则，两种都留着。
    改写函数值的 field 时，simp 先改写头上的 `monoid.mult X`，用户的等式永远不生效。
  - 例：family `int` 里 `int.ring` 接在 `int.monoid` 上，`rewrites "Units int.ring = Units int.monoid"` 的左边读成 `monoid.Units (ring.monoid int.ring)`，
    头上那个常量的参数用 selector Simpset 化过是 `int.monoid`，两边相同：多余。
  - 例：`concept_instance zc: "int comm_group" where monoid = zint  inv = "uminus"` 里 `group.monoid zc` 化成 `zint`：
    `rewrites "group.monoid zc = zint"` 多余；`rewrites "group.monoid zc = zadd"` 冲突（`zadd` 是另一个 monoid）；
    `rewrites "group.monoid (f int.x) = foo"` 的左边没有东西改写，照收。
  - 例：`zint2: "int monoid" where carrier = "UNIV" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)` 上
    `rewrites "monoid.carrier zint2 = {x. True}"` 冲突；`= UNIV` 多余。
    用户的出路：改 `where` 的值，或删掉这条等式；改写别的实例的 component、或带前提时，写成 `rewrites` 外面的 simp lemma。
  - 判多余、冲突用不带申请的 selector Simpset，照开关读（3.5）。所以不展开的 field 上：
    - 重述值的等式（子句都不透明的 zint2 上 `rewrites "monoid.carrier zint2 = UNIV"`）不多余：留下，有 obligation，登记 simp，进 `x.rewrites`；
    - 给另一个值的等式（`= {x. True}`）不冲突：照收，有 obligation；之后用户的 simp 把这个 field 写成用户选的样子。
    - 不透明的别名上 major chain 的 view（`rewrites "group.monoid X = M"`）同此：照收，不判多余、不判冲突。
    - 理由：不展开的 field 在用户的 simp 里没有别的写法，`rewrites` 给的就是唯一的一种。收下的等式是规则，规则在 selector simproc 之前试
      （`Pure/raw_simplifier.ML` 4010-4011），所以读值的那些运行（第 5 节的比较、stage one）读到的也是用户的写法。
    - 后果：上面那条 `= {x. True}` 之后再写 `zg: group where monoid = zint2  carrier = "UNIV"`，多出一条目标 `{x. True} = UNIV`（第 5 节）；
      不想证它就删掉多余的子句。
- 左边是一个变量经 major chain 上的 projection 取出的 view（变量是实例的参数、块的结构 `\<S>`、等式自己的变量），或是一个头上是变量的项的这种 view 时，在声明时报错（16.7），两种模式相同。
  - 例：`concept_instance e: … rewrites "group.monoid K = base K" if K: "'a group"`。
  - 理由：存下之后 K 成了 schematic variable，这条等式改写的是这个类型上每一个结构的那个 view，不只是这个实例的：
    它是一条关于这个类型的一般的 lemma，不是哪一个结构的等式。
    - 经 major chain 上的 projection 取出的 view 带着底下那个结构的 concept（`concept (V t)` 就是 `concept t`）。把这种 view 改写掉的 `rewrites` 等式另登记一条关于 `concept` 的规则，
      被它改写的 fact 才仍推得出底下那个结构的 concept（B 区文件 3.6 末条）。
    - 这里那条规则是 `concept (base ?K) ⟹ concept ?K`：结论的 structure term 是变量，没有头常量可以作它的键，它说的是任意结构。
    - 所以收下它，这个类型上被它改写的每条 fact 都不再给出底下那个结构的 concept，在每个导入它的 theory 里都如此，哪里都不报错。
    - 报错不拦下什么：关于实例的话一句没有少，同一条定理照下一条写在 `rewrites` 外面。
  - 用户想要这个改写，就在 `rewrites` 外面写成 simp lemma：simp 照样用它，表里的条目不随它改写。
    要它也进 selector Simpset 的，给这条 lemma 再写 `[concept_import_simp]`（E 区文件 6.6）：那是用户直接改 selector Simpset 的入口，不查这个形状。
  - 这一条在合取那一条与判多余、冲突之前查：报了这个错的等式不再往下查。
  - 读等式时查一次，查的是左边存下的样子（头上那个常量的参数用 selector Simpset 化过）：`group.monoid (marked.group (vm K))` 化成 `group.monoid K` 的也报。
    证完之后再对 attribute 留下、存下的那条等式查一次（`[symmetric]` 掉转左右的、`[THEN eq_reflection]` 写成 `≡` 的也在内），报错的位置是用户写的那条等式。
- 等式上的 attribute 照 A 区文件 7.5 那条规则（作者定）：用户写的 attribute 连同系统加的 `simp`，在 proof obligation 的上下文里、对证完的等式算一次。
  - 它们留下的不是等式时，证完之后报错（16.7），位置是用户写的那条等式。前提可以有，`≡` 也算等式；写在量词底下的不算，与用户这样写时相同。
  - 参数在那里读：实例的参数按它们的名字，块里的 nested concept instance 上 `\<S>` 是块的结构、短名照块里的 lookup chain，D 区的 notation 照常。
  - 改写定理的 attribute 就作用在那里证完的等式上：实例的参数是固定的，左边还没有化（9.4），前面还没有 `concept (c ?xs)`。
  - 然后等式照 9.4 存下（左边 head 常量的参数用 selector Simpset 化一遍，化的是 attribute 留下的等式），再按命令自己的导出离开（9.4 的"导出的形状"）；
    它是刚证出的结果，不照"已有的 fact"的规则。
  - 留下的声明性 attribute 的参数经通往 theory 的 morphism 离开：参数里固定的实例参数与等式里的一样成 schematic variable；
    参数里的 fact 照"已有的 fact"的规则：没有 hyps 的原样，只带块的假设 `C \<S>`（nested concept instance）的把它变回前提，一次；
    其余与等式一样离开：这样的 fact 只有实例的条件，它离开时就是这条条件的 destruction lemma（`capped3` 的条件 `nonneg` 成 `concept (capped3 ?n) ⟹ 0 ≤ ?n`）。
    A 区文件 7.5 把这一种写成"照 stock 的导出"，因为块里刚证出的定理就照 stock 的导出离开；这里刚证出的等式照命令自己的导出离开。
  - theory 存一次，块的每一层登记同一份：同一条存下的等式、同一组离开之后的参数。
  - 后果（与块里 `lemma`、stock 的 locale 上的 attribute 相同）：
    - `[OF th]` 填的是等式自己的第一条前提，不是 `concept (c ?xs)`；`[rotated]`、`[unfolded …]`、`[simplified]` 碰不到 `concept (c ?xs)`。
    - `[of …]`、`[where …]` 数的是等式自己的变量；给实例的参数代值（`[where n = 1]`）在这里不行，要在声明之后对存下的定理写（`x.e[where n = 1]`）。
    - 声明性的 attribute 先在 proof obligation 的上下文里对证完的等式执行一次；拒收它的，错报在这里。
  - 与 stock 的 `interpretation … rewrites` 不同：那里等式先导出，attribute 在导出之后的定理上算。
    stock 的 interpretation 没有条件、没有加上的前提、左边也不化，这里的先后不能照搬。
- 等式的一条前提是合取（顶层的 `∧`，嵌套的摊平），而某个合取支整个是一个 concept 谓词作用在一个项上（`concept` 与每个声明出来的 concept 的谓词都算）：
  flex mode 报 warning、等式照写的存下；strict mode 报错。量词与蕴含底下的不查。这条规则与 concept 的 header 里的假设那一处是同一条。
  这样的等式在 selector Simpset 里不触发；写成两条前提就触发。
- 左边是实例自己的 structure term 外面套着 major chain 上的 projection 的等式（`rewrites "group.monoid int.group = int.monoid"`），照本节按整个左边判的那一条判，不另设限制：
  - 这个 view 有 source（6.1）时：右边与 source 化出来的相同的多余，不同的冲突（不透明的别名除外，见上）；
  - 没有 source 时（逐个 field 给出的在内）照收，带前提的也收（`rewrites "c ⟹ group.monoid X = M"`，这是 `where` 子句写不出的）。
  - 这样收下的等式不丢 `concept X`：带条件的实例的等式前面有 `concept (c ?xs)`，只在已知 `concept X` 处生效；不带条件的实例，`D X` 是表里的 fact（9.5）。

### 8.3 陈述的命题

- 通常是 `D X` 加每条留下的 `rewrites` 等式的 obligation，形状是"实例的 concept fact ⟹ 等式"，照用户写的样子陈述；obligation 列表按 aconv 去重。
  `rewrites` 的 obligation 不经 stage one，用户的 simp 照开关读：不展开的 field 要用名字展开（`simp add: x.mult`，6.4）。
- family 的成员定义自己的常量、而所接的 `a.P` 的 hidden field 不是 `True` 时，多陈述一条 A
  （祖先实例成立，即 P 说在 source 上的那句话，如 `monoid (sub.monoid (group.monoid G) H)`）：依次陈述 `A ⟹ D X`、`A`、各条 `rewrites` 的 obligation。
  自动的部分先把它们拆成各自的子目标，先后不变。A 始终是第一条陈述的 `⟹` 前提，不用 focus 移进上下文。
  A 要列为陈述，因为证明结束时要用它做交给类型层的蕴含（9.3）。
- family 里不定义常量的成员没有 X：假设 `concept (a.P 参数)`（a.P 的 hidden field 是 `True` 时没有这条；它没有名字，只能按命题取），
  目标是 `D (a.P 参数)` 加 `rewrites` 的 obligation。
- 有值相等的 obligation（第 5 节）时，`concept_instance` 只陈述它们，一条相等一个命题；上面各条由 `satisfies_concept_axioms` 陈述（2.1）。不定义常量的成员也一样。

### 8.4 stage one

- stage one 把关于新实例自己的常量的语句照语法拆开，只有下面顶上那一步例外；关于别的 structure 的语句交给搜索（下面"其余 obj"）。
- 顶上的目标取自同类型的 source 时先试一次：新实例定义自己的常量、有同类型 source s 时，
  由 `X = s` 造出 `D s ⟹ D X` 作用在顶上的目标上，再用一次不留条件的搜索证 `D s`，必须一次证完。
  证不出就照下面构造，不留子目标。
  - 6.1 另存了 `X = V t` 时同样试一次，s 是 `V t`；本节下面说的"同类型 source"也包括它。
- family 里不定义常量的成员：顶上的目标 `D (a.P …)` 先用一次不留条件的搜索试，必须一次证完；证不出就照下面构造。
- 这两处与下面"其余 obj"的搜索是同一种：不留条件、不实例化，必须一次证完；证不出时不留东西。
  一般的证不出不出 warning，也不说为什么；撞上 `concept_fact_goal_limit` 时发 B 区文件 15.1 那句 gave up 的 warning，与 stage two 相同（8.5）。
  拆不拆因此随上限与 simplifier 而定（第 17 节第 15 项）。
- 构造：对目标 `D X` 作用 D 的 construction rule，再用 selector Simpset 改写一次，得到 D 自己的公理（写在给出的 field 值上）与若干条 concept 子目标 `P obj`。
  陈述了 A 时，stage one 做在第一条陈述的结论上，第二条陈述 A 直接交 stage two。
- stage one 里 selector Simpset 的运行（构造之后的改写、用 `X = s` 的改写）申请读正在声明的实例与它的 family 的各个成员的值，不论开关（3.5）：
  公理写在给出的值上。别的实例照它们自己的开关，与用户的 simp 停在同一处。
  - 例：`zg: group where monoid = zm  inv = "uminus"`（zm 的子句都不透明）：`group.monoid zg` 化成 `zm`（比实例浅的 view，3.5 第 2 条），就此停下，
    左逆元写成 `x ∈ monoid.carrier zm ⟹ monoid.mult zm (- x) x = monoid.one zm`；用户用 `zm.mult`、`zm.one` 或关于 zm 的引理。
  - family 是同一个结构一步步建起来的，所以连 family 的各个成员一起读值：`int: cring` 接在 `int.ring` 上时，交换律写在 `int.ring` 的值上，
    不论 `int.ring` 的子句透明与否。
  - stage one 里的搜索不继承这个申请：它的形式照开关读，与 intro table 一致。
    改写用到的规则的条件 `concept t` 也照运行化出的样子交给这样的搜索（第 5 节）：只有申请读得到的值帮不上证它。
    例（tc 有 field `tcar`、`tone` 与公理 `tone ∈ tcar`，pr 是 tc 加一个 view `q: "'a tc"`；`yc: tc where tcar = A  tone = "0" if z: "0 ∈ A" for A`）：
    family `zt` 的 `zt.tc` 的子句都不透明（`tcar = "UNIV :: nat set"`），`zt: pr where q = "yc (tc.tcar zt.tc)"` 里 view `q` 的 source 的条件 `concept (yc (tc.tcar zt.tc))`
    要 `0 ∈ tc.tcar zt.tc`，搜索读不到 `UNIV`，`q` 照构造拆成公理。出路：写 `q = "yc UNIV"`，或把 `tcar` 的子句写成透明的，或先证一条说 `0 ∈ tc.tcar zt.tc` 的 simp lemma。
- 对每条 concept 子目标 `P obj` 看 obj：
  - obj 是 X 外面套着一串 projection（major chain 上的 projection 在内）：改写之后仍是这个形式就再对它作用 P 的 construction rule；变成别的 structure term 就照下一条。
  - 其余 obj：有可用的规则就留给 stage two；没有就先用一次不留条件的搜索试，必须一次证完，证不出才构造。
  - 化简之后剩下的裸的 `P X` 照"X 外面套着 projection"处理：构造，不查表。
- "可用的规则"就是搜索在这条子目标上能用的规则，照写出来的样子或 selector-normalized form 对得上（写出来的样子指子目标的 β-η 范式，与搜索相同，B 区文件 5.2）：
  - intro table 里的 introduction rule about an arbitrary structure（结论是 `D ?S`）只有登记成安全的（写了 `!`）、
    并且 concept 距离为 0（规则的 concept 就是子目标的 concept，或是子目标的项 presuppose 的 concept；B 区文件 5.3）时才算，对得上即算，不另查。
    距离大于 0 时 stage two 只在它的前提全部关掉时用得上（8.5），所以不算，照"其余 obj"先搜索，证不出才拆成公理；
    结论以常量开头的规则标没标 `!` 都算。
  - 规则的 concept 给不给出子目标的 concept，照搜索的匹配判：定义给出的 entailment 与 user-registered entailment 都读，后者登记时写没写 `!` 不论。
    登记了 `fd: fin_domain ?S ⟹ field ?S` 之后，`mkfd: P ?x ⟹ fin_domain (mk ?x)` 在 obligation `field (mk a)` 上算可用：
    `P a` 关得掉时 stage two 证掉；关不掉时 `field (mk a)` 原样留给用户，不再拆成 `field` 的公理（B 区文件第 30 节）。
  - refinement 的 parent rule（如 `acg ?S ⟹ comm_group ?S`）不在 intro table 里，不算；
    refinement 的 concept 上的子目标，只在它的项自己有一条更强的 concept 的 fact 时才有可用的规则（有 `acg s` 时 `comm_group s` 有）。
    所以没有用 `[concept_intro!]` 登记的那种引理时，多数"把已有实例加强成更强的 concept"的声明里，顶上那一步的 `D s` 没有可用的规则。
  - 规则的某条 concept 前提正是此刻正在构造的目标时，这条规则不算可用。值写成 `λn. F n` 而不是 `F` 时也是这样：比的是 β-η 范式。
    "正在构造的目标"指顶上的目标，以及从它到这条子目标一路上构造的各个目标；有同类型 source 时，source 上自己没有可用规则的 `D s` 也算。
  - 补全补出来的规则里，深度记录已经关上的不算（B 区文件 32.3：补出它的某一步用一个实例的等式给规则的变量代了值；拆这样一条规则得到的同此）。
    顶上那一步证不出时，同类型 source 的 `D s` 算不算正在构造的目标，看的也是这个"可用的规则"，同此。
    这样一条规则是原来那条规则读在那个实例上：它的 concept 前提说的是那个实例，不是这条子目标的项。
    补全给每个 view 有 source 的实例都补这样一条，不论那个实例是不是前提说的那个 concept，所以有这样一条规则，不说明表里知道这条子目标。
    原来那条规则照旧自己判；concept 的等式补出来的规则、只照原样改写而没有代值的补出来的规则照旧算。
    别的实例的 activation 存下的是表里自己的规则，照旧算。
- 有可用的规则就交 stage two；它证不出，子目标原样留给用户，不再构造。
- 递归到根剩下 `concept (V X)`（逐个 field 给的带名字的 view 是 `concept (C.q X)`），由 selector Simpset 的 solver `concept_condition` 关掉：
  `concept X` 是记进上下文的 fact，`concept (C.q X)` 是 view 那条不带前提的 fact。用户看不到 `concept` 子目标。
- 取自 source 的 view 怎样不必重证公理：
  - source 在比新实例浅的 view 上：view 等式（条件 `concept X`、`concept s`，照 selector Simpset 里别的条件消）把 `P (V X)` 化成关于 source 的语句，
    照"其余 obj"处理；条件消不掉时等式不生效，那个 view 照构造拆成公理。
  - source 与新实例同一个类型：`X = s` 只用在两处：construction rule 留下的裸前提 `P X`（refinement parent，header 里同类型的 `assumes`），
    条件消得掉时改写成 `P s`，消不掉时照构造；以及上面"顶上的目标"那一步。proof obligation 之外命令不用这条等式。6.1 另存的 `X = V t` 同此。
- selector Simpset 里除了 `concept_condition`，solver 只按假设、按自反、按 `True`、按前提 `False` 关子目标，没有算术之类的判定过程：stage one 不证公理。
  它改写用的只有类型层的等式、各实例的 `rewrites` 等式、一组固定的 HOL 规则（去掉值带来的 `UNIV` 与由此留下的 `True`、`False`；类型层文件 8.1），
  以及 `[concept_import_simp]` 加进去的规则（E 区文件 6.6）。
  - 一条子目标拆开时，拆出哪些公理、写成什么样，看声明怎么写，也看声明之前 `[concept_import_simp]` 加了、删了哪些规则；化成 `True` 的公理不交给用户（8.6）。
  - 哪些子目标拆开，还看声明之前登记了哪些规则（第 17 节第 15 项）。
  - 例：`zint: monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"` 交给用户 monoid 的三条公理（结合律与两条单位元律），写在给出的值上，
    不带前提 `x ∈ UNIV`；说 carrier 对 `mult` 封闭、`one` 在 carrier 里的两条化成了 `True`。
- selector Simpset 的每次调用受配置项 `concept_selector_simp_step_limit`（默认 150 步）限制，命令不设、不改；
  到达上限的那次调用交回它的输入，这一处就当没有改写；不出 warning。
- 构造之前不先对新实例自己的常量试 `concept_fact`；实例的 fact 不以 `= True` 放进任何 simpset。
- 例（comm_group 是 group 加 `assumes cm: "comm_monoid \<S>"`，cring 是 ring 加同样一条）：
  - `int: group` 沿用已有的 `int.monoid`：`monoid (group.monoid int.group)` 经 view 等式变成 `monoid int.monoid`，有可用的规则，stage two 一步关掉。
  - family 里不定义常量的成员 `int: comm_monoid`：目标 `comm_monoid int.monoid` 搜索证不出，构造一次，裸的前提 `monoid int.monoid` 有可用的规则，stage two 关掉。
  - `zadd: comm_group where group = int_add.group`（family `int_add` 里只有 `int_add.group`）：裸的 `group zadd` 改写成 `group int_add.group`，stage two 关掉；
    `comm_monoid (group.monoid zadd)` 化成 `comm_monoid (group.monoid int_add.group)`，对得上的 `comm_group ?S ⟹ comm_monoid (group.monoid ?S)` 的前提是
    source 上自己没有规则的 `comm_group int_add.group`，不算可用，搜索证不出，构造；用户只证交换律。
  - `int: cring`（family `int` 里有 `int.ring`、没有 `int.monoid`）：目标 `cring int.ring` 搜索证不出，构造；
    `comm_monoid (ring.monoid int.ring)` 对得上的规则的前提正是顶上的目标，不算可用，搜索证不出，构造；用户只证交换律。
  - `zcg: cgrp = zg`（cgrp 是 group 加 `assumes cm: "comm_monoid (group.monoid \<S>)"`），表里已有 `(in group) same: group where monoid = \<S>  inv = "group.inv \<S>"`：
    补全存着 `concept (group.same ?S) ⟹ cgrp (group.same ?S) ⟹ comm_monoid (group.monoid ?S)`，对得上 `comm_monoid (group.monoid zg)`，它关上了，不算；
    `cgrp ?S ⟹ comm_monoid (group.monoid ?S)` 的前提是 source 上自己没有规则的 `cgrp zg`，也不算；搜索证不出，构造，用户只证交换律。
  - `normal: group = "sub N" if subgroup: "sub N"`：顶上那一试的 `D s` 是 `group (sub N)`，就是假设 subgroup，证明只写 `.`。
  - `m: monoid = "group.sub G H" if h: "group.sub G H" for G H`：`D s` 是 `monoid (group.monoid (group.sub G H))`，由 parent rule 接到假设 h，证明只写 `.`。
  - `zg: group = int_add.group`：顶上的目标由 `group int_add.group` 关掉，什么都不留。
  - family `k` 里接在 `k.monoid` 上的 `k: group = zg if g: zg`：6.1 存下 `k.group = zg`，`D s` 是 `group zg`，就是假设 g，证明只写 `.`。
    不写 `if g` 时由 `zg` 自己的 fact 关掉。
  - `(in group) same: group where monoid = \<S>  inv = "group.inv \<S>"` 逐个写 field、没有同类型 source，留群的两条公理；
    `same': group = "\<S>"` 什么都不留。结果跟着写法走。
  - `(in group) subcg: comm_group where group = "sub H" if comm: … for H` 没写 `if subgroup: "sub H"`：`concept (group.sub \<S> H)` 证不出，等式不生效，
    group 那个 view 拆成公理；写了就由那条假设关掉。

### 8.5 stage two

- 对每条剩下的 concept 子目标分别调 `concept_fact`，只取生效距离为 0 的方案（生效距离、leap、concept 距离见 B 区文件 5.3）：
  留下的条件只来自 leap 为 0 的规则（系统标安全的，与 `[concept_intro!]` 登记、concept 距离为 0 的）；不安全的规则只在不留条件时用得上。
  只有生效距离大于 0 的方案的子目标原样留下。
- `concept_fact` 要么闭合这条子目标的全部 concept 前提，要么失败；失败的子目标原样留下，没有部分进展。
- 成功时留下所用规则的条件里它自己消不掉的那些；用户的 simplifier 在那一步证得掉的条件不算（B 区文件），
  所以用户拿到哪几条条件随这一处的 simpset 与上下文里的 fact 而定。
  留下的条件可能是几个距离最小的方案的条件的"或"（个数上限 `concept_fact_max_solution_number`）；有不留条件的方案时只取它。
- 碰到 `concept_fact_goal_limit` 时出 warning（文案在 B 区文件）。
- 不实例化 schematic variable（obligation 里没有）。
- 搜索读 intro table 里全部的规则；8.4 里不算可用的那一种（深度记录已经关上的补出来的规则）它照常用。

### 8.6 交给用户

- 先公理，再祖先实例的条件，最后 `rewrites` 的 obligation；aconv 相同的子目标并成一个
  （从头给出的 cring 实例里，幺半群的公理在 `ring X` 与 `comm_monoid (ring.monoid X)` 之下各构造一次，并掉一次）。
- 交出之前，每条子目标用类型层的 `meta_true_conv`（类型层文件 8.1）去掉前提 `True` 与不出现的 `⋀`；化成 `True` 的子目标（有前提 `False` 的在内）就此关掉。
  去掉之后相同的子目标再并成一个。
- 什么都不剩时证明写 `.`。

## 9. 证明结束时做的事

### 9.1 先后

- 有自己常量的实例依次：
  1. 做出并绑定 destruction lemma（`ambient` 在内）与 `of_concept`；
  2. 把蕴含交给类型层；
  3. 绑定裸名上的 fact 或 iff，声明 classical attribute；
  4. 存下 `rewrites` 等式；
  5. 登记实例的 intro rule 并做 activation；
  6. 按 9.6 判是否自动导入；
  7. 打印结束时的提示。
- 原因：activation 存下的 concept intro rule 与导入的副本都用 selector Simpset 化简之后存下，
  所以实例自己的 `rewrites` 等式与只带一个条件的 view 等式必须先在里面；晚了，存下的东西的 selector-normalized form 以后再也查不到，而且没有任何报错。

### 9.2 声明在 theory 层

- 这一步做出的东西（裸名上的 fact 或 iff、intro rule 与它的 classical attribute、destruction lemma、`of_concept`、各条 `rewrites` 等式与 fact `rewrites`）
  都绑在、声明在 theory 层，名字在实例名之下，不经 ambient structure 的 concept 的 target：不进那个 concept 的表（E 区文件），不随它被导入到别的实例上。
- 命令写在一个块里时，这些东西所声明的（`[intro!]`/`[intro]`、`[simp]`、用户写在等式与 `if` 子句上的 attribute、进 selector Simpset）
  在块的每一层上下文里也各声明一遍、不起名，所以块里后面的命令用得上；名字仍只绑在 theory 层。
  用户写在等式与 `if` 子句上的 attribute 在各层登记的与 theory 的是同一份，参数不在各层重读（8.2）。

### 9.3 交给类型层的蕴含

- 不给用户添 obligation：
  - family 的成员、所接的 `a.P` 的 hidden field 不是 `True`：`concept (a.C ?xs) ⟹ concept (source)`，source 是 `a.P` 作用在成员的参数上、每个结构参数套上它的那串 projection
    （`concept (sub.group ?G ?H) ⟹ concept (sub.monoid (group.monoid ?G) ?H)`），由陈述过的 A 做出。
  - 实例给出的各条（ambient structure 的 concept fact，加用户写的各条 `if`）里，凡是顶上读作 `Q u` 的（Q 是 `concept` 或一个 concept 谓词），
    各交一条 `concept (实例的 structure term) ⟹ concept u₀`，u₀ 是 u 去掉头上的 major chain 上的 projection；同一个命题只交一次。
    `C \<S>` 不在 premise list 里时也照样交。nested concept instance 的 `P = \<S>`、`= t` 配上的 `if 名字: "t"`（3.4）由此得到。
- 类型层只留说某个 source 的条件的那些；交了之后，view 等式只带实例一个条件。
  例：`concept_instance at_one: "'a pointed" where monoid = K  pt = "monoid.one K" if K: "'a monoid"` 交 `concept (at_one ?K) ⟹ concept ?K`，
  之后 `concept (at_one K) ⟹ pointed.monoid (at_one K) = K`。

### 9.4 存下 `rewrites` 等式

- 留下的等式一律登记为 simp，绑成 fact `rewrites`，存下之前只把左边 head 常量的各参数用 selector Simpset 化一遍；名字、形状与理由在 E 区文件讲 `rewrites` 子句的一节。
  这一遍不带申请，照开关读（3.5），与用户的 simp 一致。
  化的是用户写的改写定理的 attribute 留下的那条等式（8.2），所以掉转了左右的 `[symmetric]` 存下的左边也化过。
  attribute 留下 `≡` 的也一样；命题之间的 `Trueprop P ≡ Trueprop Q`（`[THEN eq_reflection, THEN Meson.TruepropI]`）head 常量是 `Trueprop`，P 整个化一遍。
  - 不这样化，左边里的 view 先被"view 等于 source"化掉，等式永远不触发。
  - 后果：`int.ring.rewrites` 印出来左边是 `monoid.pow int.monoid x n`，不是用户写的；同一个 family 的两个成员不能给 parent 的同一个常量两种不同的写法。
- 导出的形状：最前面一条单独的前提 `concept t`（t 是实例的 structure term，参数都成 schematic；不定义常量的成员是 `a.P ?xs`），
  t 的 hidden field 是 `True` 时当场消掉；用户写的前提跟在后面，从不与 `concept t` 并成合取。
  例：`concept (group.sub ?G ?H) ⟹ 等式`；`int.group` 的没有前提。
- 这一条定理同时是绑在名字上的、登记成 simp 的、导入时用的那一条；在用户的 simp 里它是普通的带条件规则，条件由 `concept_fact` 去证，证不出就不改写，不报错。
- 存下的同一刻加进 selector Simpset（theory 与块的每一层）。
- 同一刻喂给 intro table 的补全（B 区文件）：表里写在等式左边上的 concept intro rule，与这条等式合起来的结果存一次。
  补全只在 theory 层做，不在块的各层，也不在证明里。
  次序：等式先进 selector Simpset，再把实例自己的规则与定理登记进表，然后补全；所以补全也找得到实例自己的规则（contrib/concept fd5d00c，B1）。
  例：库里有 `monoid ?M ⟹ group (units ?M)`，实例写了 `rewrites e: "units int.monoid = int_units"`，补全存下 `monoid int.monoid ⟹ group int_units`，
  目标 `group int_units` 照字面对得上。
- 左边的头上是 major chain 上的 projection 的等式，补全之后另给表登记它推得出的关于 `concept` 的规则（不登记的几种在 B 区文件），
  使被它改写的 fact 推得出 view 底下那个结构的 concept。

### 9.5 activation 与导出

- 声明时，实例的 fact 交给 assumption destruction，它的最后一步是 activation；机制在 B 区文件，命令只调 B 区的函数。
- activation 用实例所属 concept 的 activation list。
  user-registered entailment 与 introduction rule about an arbitrary structure 在 activation 里带来的部分，与它们晚于实例登记时怎样补，在 B 区文件。
- activation list 里不带标记、有 item rule 的条，声明实例时照 B 区文件的规则处理：多数跳过，由 item rule 在表里替它们；
  在实例上被 selector Simpset 改写的、向前用的规则对得上的照旧存。
  没有 item rule 的条（B 区文件列的三类）每次照常化成 selector-normalized form、补强，新的才存（structure term 的头是 schematic 变量的不存：表不收这种键）。
- 实例的 fact 带前提 `concept x`（x 是实例的 structure term）时，被 selector Simpset 改写的条凡带标记的，存成标记它的规则在 x 上的实例，
  不带 `concept x`，不安全；标记它的是 item rule 还是登记在 view 上的规则都一样（B 区文件第 26 节）。
  例：`cond: "int group" where monoid = zint  inv = "uminus" if c: "b ∨ ¬ b" for b` 的 view `group.monoid (cond b)` 被改写成 `zint`，
  存下的是 group 的 view 的规则在 `cond ?b` 上的实例 `group (cond ?b) ⟹ monoid zint`，不是 `concept (cond ?b) ⟹ monoid zint`。
- 其余 activation 存下的 concept intro rule 带着 `x.of_concept` 的那条前提 `concept (实例的 structure term)`，导出到 intro table 的 static part；不是实例的 premise list。
  hidden field 字面是 `True` 时这条前提当场消掉，存下的就是不带前提的 fact（`int_mod` 的不带 `concept (int_mod ?n)`）。
- 声明时的 activation 在从 theory 建起的上下文里做，不在 ambient structure 的块里，所以导出的只带 `concept (实例的 structure term)`，不带 `C ?S`。
- 导出这次拆真正存下的全部，有两处收窄：
  - 这次拆的根（由 `x.of_concept` 从假设的 `concept t` 得到的 `D t`，t 是实例的 structure term）不导出、不进表；
  - structure term 去掉头上的 major chain 上的 projection 之后、头是临时上下文（从 theory 建起、固定实例的参数的那个上下文）固定的变量的那些，
    放进临时的表但不做 activation
    （声明 `X.cen` 时拆出的 `X S` 不对它算 X 的 activation list）。
- activation 存下的 concept intro rule 不起名，留在 intro table。
- 存成标记它的规则的实例的那些一律不安全（上文）；其余每条带前提的，存下时照 B 区文件的"声明时的判断"定安全不安全：判得过的记系统给的安全，与实例的 intro rule 同样对待；判不过的记不安全。
  在项上查，不做证明，不报错、不警告。
- 化简后结论的 structure term（去掉头上的 major chain 上的 projection）是变量的、带前提的不进 intro table；
  前提里的变量在化简后的结论里不出现的照样进（`P ?a ⟹ lattice int.order`）。
- 实例的 intro rule 写进 intro table 的 static part（系统给的安全，不算用户登记的），与 activation 一起做；规则本身不做 activation。
- 用 `[concept_extraction]` 登记的规则声明时的检查不看实例；`concept_instance` 不因这种规则的回环报错。
- 名字在证明之前已过 D 区的声明处的检查、写进 static notation table（7.2），这里不再查也不再写。
  实例不带来它的 concept 的符号，带不带参数都一样（D 区文件 3.6）。
  printing table 不由命令写，由表算出（D 区文件）。
- 后来的声明不重做早先 fact 的 activation；intro table 由补全保持完整（B 区文件）。

### 9.6 自动导入

- 证明结束时，命令存下 `rewrites` 等式、登记实例的 fact 并做 activation，然后调用 `Concept_Instance.Declared`。导入在这里判这个实例是不是 import site（E 区文件 2.2–2.4）。
  带不带参数、带不带条件、是不是多态、是不是 nested concept instance，判法一样。
- 定义常量的实例满足下面任意一条就自动导入：
  - 有 field 展开，或用户的 simp 把实例的某个 view 改写到它的 source 上（3.5、6.2）。这两种由 `Concept_Type.rewritten_by_simp` 判。
    例：`zg: group where monoid = zm  inv = "uminus"` 没写 `(transparent)`，但 `group.monoid zg` 化成 `zm`，所以导入；
    `zg2: group = zg` 只给整个结构起了别名，`zg2 = zg` 不是 simp 规则，别名的子句不透明，所以不导入。
  - 至少留下一条 `rewrites` 等式。匿名的也算；写了但全因多余而被忽略的不算（8.2）。命令把这一项作为 `has_rewrites` 交给 hook，不查有没有名为 `x.rewrites` 的 fact。
- 不定义常量的 family 成员：所接的成员是 import site，或本条声明自己留有 `rewrites` 等式，就自动导入。
- 成为 import site 时，参数都是 schematic 变量，nested concept instance 的第一个参数是 ambient structure（如 `group.sub ?G ?H`）。
  副本是否加前提 `concept t` 与 instance context 是否假设它是同一个判断，看 structure term t 的 hidden field 是不是字面的 `True`（11.4，E 区文件 6.2）。
- 导入只读 lookup chain 上的表；user-registered entailment 与 introduction rule about an arbitrary structure 不引起导入
  （user-registered entailment 影响 activation、搜索与 xOF、`of_concept` 的填法，B 区文件第 30 节；
  introduction rule about an arbitrary structure 影响 activation 与搜索，B 区文件第 29 节；E 区文件）。
- `[concept_export]` 不使实例成为 import site。已经是 import site 时，随标记写下的声明按 E 区文件 3.2 挂到副本上，可能让 `concept_instance` 报错或让之后的 simp 不停机。
- 不是 import site 的实例没有自动导入的副本。要一条规则用 xOF 或 `of_concept`，证明里也可以用 `use_concept`（第 14 节）。

### 9.7 结束时的提示

- 先说有没有定义新常量，再说证明了哪条 concept fact（文案在第 16 节）。常量那一行照 stock `consts` 输出的格式；
  带前提的实例印出裸名上那条 iff 的完整命题，照 Isabelle 平常的样子印（iff 印成 `=`）；与 Main 的常量同名的谓词印成带 theory 名的长名。
- 分成两个命令时（2.1），`concept_instance` 的证明结束时印常量那一段，再加一行叫用户写 `satisfies_concept_axioms`；concept fact 那一段由 `satisfies_concept_axioms` 结束时印（16.2）。

### 9.8 family 里不定义常量的成员

- 只做：绑定它的 fact（`[intro!]`）；登记这条规则并做 activation（同一处，用的临时上下文就是它的 instance context）；
  可以存 `rewrites` 等式（在 activation 之前）；按 9.6 判是否导入；打印第三种提示。
- 不建类型层的记录，不交蕴含，没有 `of_concept`，没有 destruction lemma，所接 `a.P` 的记录不动。
- 它的 fact 已经在 theory 里时（更早的实例放进去的）不再做 activation，它自己的 `rewrites` 碰不到那时已存下的东西；
  intro table 一侧由补全补上，E 区导入的 simp、intro、elim、dest、iff 副本照旧不重做。
  例：更早的实例已放进 `comm_monoid int.monoid` 与 `group (Units int.monoid)`，之后 `concept_instance int: comm_monoid rewrites e: "Units int.monoid = int_units"`，
  补全存下 `group int_units`。要副本也用上这条等式，把这种成员声明在它所在的那个 view 之上的成员之前。

## 10. family

### 10.1 `concept_family` 与两条 print 命令

- `concept_family a` 声明 qualifier a 从此是一个 family；之后 `concept_instance a: D` 定义 `a.D`，有本节的继承规则。
  没有这条声明的 global `concept_instance a: D …` 只定义普通常量 `a`。
- family 的名字只能是一个不带点的标识符，不能是任何 concept 的名字
  （有 concept `ring` 时，`concept_family ring` 的成员 `ring.monoid` 会与 view 的 projection 同名；文案在 A 区文件）。
- a 已经是一个普通 global concept instance 的名字时报错，什么都不声明；导入进来的 theory 里的也算，HOL 自己的常量（`int`）不算；合并 theory 时不查。
  a 已经是 family 时再写一次不报错，也不改变什么。
- family 按写下的 qualifier 认：两个 theory 各自写的 `concept_family sub` 在合并时是同一个 family。
- qualifier 命名的是一个结构，不是一个类型：int 的乘法塔与加法塔用两个 family（`int`：`int.monoid`、`int.ring`…；`int_add`：`int_add.group`…），
  `int.ring` 的加法 view 可以写 `where add = int_add.group`。同一个 family 下可以有不相关 concept 的成员（`int.group` 与 `int.order`）。
- `print_instances_of_concept <concept>`、`print_instances_of_family <family>`：调试用，只印实例的名字，一行一个，没有句子；没有实例时什么都不印。
  后者列出实际定义过的成员（`int.monoid`、`int.group`），未定义的 view 不显示；不定义常量的成员也印（`int.comm_monoid`）。

### 10.2 塔、view、cover、attach

- family 是一座相容的塔：同一 family 的成员说的是同一个结构；成员 cover 的每个 view 只有一份 field 值。
- 成员的类型就是它所声明的 concept 的类型。一个成员 cover 它的类型的 major chain 上每个 concept 的那个 view（`int.group` cover group 与 monoid 两个 view）。
  "cover"按那个 view 的 concept 判，不看类型实参。
- 新成员 `a.C` attach 在哪个 view 上（记为 L，拥有 L 的类型的 concept 记为 P）：
  - C 是 refinement：它的类型自己的那个 view，不论那个 view 有没有成员；
  - C 拥有自己的类型：沿 major chain 从它的 major view 往下，第一个已被 family a 的成员 cover 的 view；
    没有这样的 view 时 `a.C` 不 attach，不受 10.3 的限制。
- 只经带名字的 view 相关的两个成员之间没有这种关系（`int.order` 与 `int.ordered_group` 只经 `where ord = int.order` 相关，不走继承）；
  类型没有公共 view 的成员互不相干。

### 10.3 attach 的那个 view 必须有自己的常量（common base）

- common base：新成员与已有成员都要接上的那个 view L 上、类型正是 L 的类型的成员 `a.P`。
- 新成员 attach 的那个 view L 必须有自己的常量，即成员 `a.P`（类型正是 L 的类型）；没有就报错。`a.C` 接在 `a.P` 上，L 及以下各个 view 沿用 `a.P` 的 field。
- 三种情形都报错：
  - 分叉：已有 `int.group`、没有 `int.monoid`，再写 `concept_instance int: ring …`；要把 `int.monoid` 定义在 `int.group` 之前，作两者的 common base。
  - refinement 的成员带条件：`concept_instance sub: comm_monoid … if …`，family 里没有 `sub.monoid`。
  - refinement 的成员不带条件：`concept_instance int: comm_monoid …`，family 里没有 `int.monoid`。
- 后两种各有两种状况：那个 view 还没有任何成员时，当场补上 `a.P` 的定义即可；那个 view 只被更深的成员 cover 时，`a.P` 要定义在那个成员之前（事后补不进去，10.6）。
- 只沿一条链往上长、没有别的成员来接时不受限制：family 里什么都没有时可以直接写 `int: group`。
- 判断的先后，先中的先报：
  1. `a.C` 已经声明过（常量，或不定义常量的成员绑的 fact；导入进来的成员也算）：报重复声明。
  2. C 拥有自己的类型，而它自己那个 view 已被本 family 的成员 cover：报"不得插入祖先"。
  3. 找 L；不 attach 时接受。
  4. L 有自己的常量 `a.P`：沿用 `a.P`，依次查，先不过的先报，都过了才接受：
     - 4a. 参数表与 `a.P` 的相同：名字相同、先后相同；只看名字。
     - 读子句时推断没写的类型（第 4 节）；没有类型满足时报 family 的"类型对不上"那一句，后面几项不再查。类型都写明了的声明也一样。
     - 4b. 本条命令写的、路径只沿 major chain 走的子句（`monoid = t`、`group.monoid = t`）给出的 view 里只要有一个是 L 或在 L 以下，
       给的就必须正是路径所指那个 view 自己的常量（作用在本成员自己的参数上）：那时与不写相同，命令把这条子句去掉；否则报错，文案点名的恒是 L 与 `a.P`。
       路径所指的那个 view 没有自己的常量时总是报错。
       判"给的正是它"：这一项照平常读项那样读（读入与类型检查，D 区的读法在内，不化简），在声明的上下文里读：参数已固定、类型已定，
       这条子句不参与类型推断（第 4 节）。读出的项要正是那个常量作用在本成员的参数上、照所接的成员取参数的样子
       （参数外面套着通到那个常量的参数类型的 major chain 上的 projection），只差 eta 的也算（`fe.monoid (λx. f x)` 是 `fe.monoid f`）。
       所以 `sub.monoid G H` 与 `sub.monoid (group.monoid G) H`、composite name 的写法（D 区文件 7.3）、
       Isabelle 的 `alias` 给那个常量起的名字、abbreviation、用户给它的 notation 都认得出。
       读不通时报 Isabelle 自己的错：套的 projection 与参数的类型对不上（`s.monoid (cmark.monoid G) H`，G 是群）是类型错误，没定义的名字报未定义。
       那个常量的名字恒带着 family 的 qualifier（`sub.monoid`，成员只定义在 theory 层，7.1）；头写成裸写的短名时读出的不是它：
       读得通就报 16.6 的那一句（那一句里写着该写的项），读不通报 Isabelle 自己的错。
     - 4d. 类型：隐含的 `P = a.P 参数` 通得过类型检查（10.4）。
     - 4e. 每个有两个及以上值的 field 的各个值照第 5 节比较。这一项不报错：没比出相同的成为值相等的 obligation。
  5. L 还没有任何成员（只有 refinement 的成员走到这一步）：报"family 里还没有 `a.P`"。
  6. L 是别的成员用路径只沿 major chain 走的子句（路径所指的那个 view 是 L 或在 L 之上）从别处拿来的：报"那个 view 是另一个成员从别处拿来的"两行，
     印那条子句照写的样子。那个成员经 `others = t`、`= t` 得来的走第 7 步。
  7. 其余（L 只被更深的成员 cover）：报 common base 那一句；refinement 的成员与拥有自己类型的成员用同一个句式。
- 第 5 至 7 步不看本条命令写没写路径只沿 major chain 走的子句：先让用户补上 `a.P`，4b 的错留到那时再报。
- 由此：被沿用的成员恒是 L 自己的常量 `a.P`，是真正的祖先的实例，也是 cover L 的成员里最先定义的那个。
- 路径只沿 major chain 走的子句给出的 view 上不能接：`int: ring where monoid = int_mult.monoid …` 之后，family int 的 monoid 那个 view 取自另一个 family，
  family int 里不会有 `int.monoid`，之后写 `int: group …` 报错。
  出路：先定义 `int.monoid`，再定义不写 `monoid = int_mult.monoid` 的 `int.ring`，它的 monoid 那个 view 自动沿用 `int.monoid`；
  或者把这个群放进 monoid 所在的 family（`int_mult: group`）。文案只说前一条。
- 新成员自己写的、路径只沿 major chain 走的子句给出了本 family 已有的 view 时（4b），每个 view 只能有一个 source。
  例：已有 `int.monoid`，再写 `int: ring where monoid = int_mult.monoid …` 报"monoid 那部分必须是 `int.monoid`"；
  family 里只有 `int.semigroup` 时报"semigroup 那部分必须是 `int.semigroup`"；
  只有 `int.group` 时写 `int: ordered_group where monoid = int_mult.monoid` 报"group 那部分必须是 `int.group`"。
  子句给出的 view 都没有被本 family cover 时照常接受（空的 family 里的 `monoid = int_mult.monoid`）。
  给的正是那个 view 自己的常量时（`monoid = int.monoid`）放行，source 照普通成员由 family 的记录定，可能比这条子句所指的那个 view 深。

### 10.4 继承规则

- attach 在 `a.P` 上就是隐含的 `P = a.P 参数`，其中每个结构参数套上从它的类型到 `a.P` 要的类型的那串 projection：
  `sub.group G H` 的 source 是 `sub.monoid (group.monoid G) H`。这一步由类型层做。
- 参数表必须与 `a.P` 的相同：名字相同、先后相同、个数相同，没有例外。
  成员的参数表指它的常量的参数表（`if x: "类型"` 引入的在前，`for` 的在后，各照书写的先后），参数怎样引入的不论；不定义常量的成员的参数表就是它的 `for`。
  于是按位置配对与按名字配对是一回事。
  - 例：`sub.monoid` 是 `… for G H`；写 `for G K`、`for H G`、多一个或少一个参数都报参数表那一句。
    `a.P` 写 `if G: "'a monoid" for H`、新成员写 `if G: "group G" for G :: "'a group" and H`：两张表都是 G、H，通过。
  - 不许多出参数：`sub.group G H K1` 与 `sub.group G H K2` 会共用 monoid 那个 view；要这样的实例放在 family 之外，用 `where monoid = "sub.monoid G H"`。
- 类型：就是那条隐含的 `P = a.P 参数` 的普通类型检查。
  多态的 `a.P` 接一个写在具体类型上的新成员通过（`sub.monoid` 在 `'a` 上，新成员 `for G :: "int group" and H :: "int set"`）；反过来不通过。
  对不上时用专门的文案（那条隐含的项不是用户写的），两行印实际拿来比的类型：`a.P` 的类型，与 `a.P` 作用在新成员的参数上时各个参数实际交进去的类型
  （结构参数是套上 projection 之后的）。接在哪个成员上先按 concept 与 family 定，不看类型；定了之后类型对不上就报错，不换成员。
- 两边对参数说的 concept 不比较；`a.P` 对参数的条件照样到用户面前
  （"祖先实例成立"那条 obligation 里的条件，或不定义常量的成员的前提 `concept (a.P 参数)`），新成员的条件推不出它时，用户在证明里看到一条证不出的目标。
- field：L 及以下各个 view 的 field 写了的要与 `a.P` 的相同（第 5 节：自动比不出相同的，相等交给用户证），没给的沿用；hidden field 不比较。
  沿用的 field 在用户的 simp 里读到 `a.P` 上，再照 `a.P` 的开关；本条命令里重述它的子句写不写 `(transparent)` 都一样（3.5 第 1 条）。
  例：已有 `int.monoid`（`mult = "(+)"`）与 `int.group`，再写 `int: ring where … mult = "(*)" …`，第一条目标是 `(+) = (*)`，证不出；
  不写那几个 field 就沿用 `int.monoid` 的，monoid 的 obligation 由 `monoid int.monoid` 关掉。
- 新成员的 view 等于 source：`group.monoid (sub.group G H) = sub.monoid (group.monoid G) H`，由 selector simproc 现场合成，
  在 selector Simpset 与用户的 simpset 里，配 Sledgehammer 的 fact trigger，不起名。
  family 里的 source 恒是祖先，蕴含都交得进来，所以它只带实例一个条件（hidden field 是 `True` 时没有条件，如 `group.monoid int.group = int.monoid`）；
  证 obligation 时用的是带两个条件的那条（蕴含证明结束才交）。
- proof obligation 的流程（`concept_family sub`；`sub: monoid … for G H`；`sub: group … for G H`；s 为 `sub.monoid (group.monoid G) H`）：
  1. 上下文固定 G、H，假设 `sub.group` 的各条条件；
  2. `concept (sub.group G H)` 记进上下文；
  3. 陈述 `monoid s ⟹ group (sub.group G H)` 与 `monoid s`；
  4. 第一条：构造得 `monoid (group.monoid (sub.group G H))` 与 group 的公理；selector Simpset 化简时前提 `monoid s` 成为本地假设，
     view 等式的两个条件由上下文的 fact 与这条本地假设消掉，目标成为 `monoid s`，就是那条前提；
  5. 第二条：`concept_fact` 用 `sub.monoid` 的 intro rule，`monoid (group.monoid G)` 由上下文里的 `group G` 证掉，关于 H 的条件里它消不掉的留下。
- 用户拿到 group 自己的公理（前面带着前提 `monoid s`）与 `sub.monoid` 那几条关于 H 的条件里留下的，不必重证幺半群的公理。

### 10.5 refinement 的成员

- 写了 `(no_type_reuse)` 的 concept 拥有类型、不是 refinement，它的成员照拥有类型的 concept 定义自己的常量（`int.topology`）。
- 不带条件的 refinement 成员不定义常量：`concept_instance int: comm_monoid` 证明并绑定 `int.comm_monoid : comm_monoid int.monoid`。
  `where` 里可以不写 field 与 view；写了的要与 `int.monoid` 的相同：自动比不出相同的，相等交给用户证（第 5 节）。
  这种成员不存值，证出的相等只是核对用户写的，命令之后不再用它。
- 带条件的 refinement 成员定义自己的常量，条件只说所接的成员时也一样（`sub: comm_monoid if s: "sub.monoid G H" for G H`）。
- 一条命令定义的常量恒以写的 concept 命名：没有 `int.monoid` 时，`int: comm_monoid` 不定义一个叫 `int.monoid` 的常量，照 common base 报错。
- 不带条件、带参数：obligation 在 `a.P` 自己的条件之下证；fact 带前提 `concept (a.P 参数)` 当且仅当 `a.P` 的 hidden field 不是 `True`。
  例：已有带条件的 `frac.ring D`，`concept_instance frac: field for D` 绑定 `frac.field : concept (frac.ring ?D) ⟹ field (frac.ring ?D)`；
  不带条件的 `int_mod.ring n` 上的不带前提。
- 不定义常量的成员的名字 `a.D` 是一个实例的名字，指 structure term `a.P 参数`，从来不是项：
  要 structure term 的地方写 `int.comm_monoid` 是未定义的常量（Isabelle 的报错），用户写 `int.monoid`。
  - 它可以用 `context a.D` 打开（第 11 节）。
  - 它按 9.6 成为 import site 时，导入的是 D 那条 lookup chain，副本做在 `a.P 参数` 上，有名字的副本叫 `a.D.E.fact`。
  - 它可以带 `rewrites`：obligation 是"`a.D` 的 fact ⟹ 等式"，绑成 `a.D.rewrites`。
    导入时用 selector Simpset 里左边对得上的全部 `rewrites` 等式，所以同一个 structure term 上两个实例各自的等式不必分开挑。
- 带条件的 refinement 成员定义自己的常量：field 沿用 `a.P` 的，条件存在它自己的 hidden field 里，所以从 `comm_monoid (sub.comm_monoid G H)` 反推得出每条条件。
  - 两个常量同一类型，等式 `concept (sub.comm_monoid ?G ?H) ⟹ sub.comm_monoid ?G ?H = sub.monoid ?G ?H` 不是 simp 规则，也不是搜索的路；
    用户要它时写 `[[concept_selector "sub.comm_monoid G H"]]`。它的各个 view（它自己除外）照常化成 source 的 view。
  - 用户不想要新常量时自己写一条挂 `[concept_intro]` 的 lemma：`comm_monoid G ⟹ monoid (sub.monoid G H) ⟹ comm_monoid (sub.monoid G H)`。
  - 它同样要求 `sub.monoid` 先存在。
  - 例：`concept_instance sub: comm_monoid if submonoid: "sub.monoid G H" and G: "'a comm_monoid" for H :: "'a set"`，
    intro rule `monoid (sub.monoid ?G ?H) ⟹ comm_monoid ?G ⟹ comm_monoid (sub.comm_monoid ?G ?H)`。

### 10.6 先后

- 只受依赖的限制：成员在它所接的 `a.P` 之后（`int.comm_ring` 在 `int.ring` 之后）。
  只提供 fact 的 parent 不要求先存在：`int.comm_ring` 不要求 `int.comm_monoid` 先存在；有它，交换律由 `concept_fact` 关掉，没有，用户在这条命令里自己证。
  已有 `int.monoid` 与 `int.ring` 时再写 `int: comm_monoid` 可以，写在 `int.ring` 之前也可以。
- 不得插入祖先：新成员自己那个 view 不得已被本 family 的成员 cover。`int.semigroup`、`int.group` 已有时再定 `int.monoid` 报错；只有 `int.group` 时同样报错；
  带不带参数都一样（已有 `sub.group` 再定 `sub.monoid` 报错）；不可比的分支照常可加（`int.order`）。
  refinement 没有自己的 view（结构自己就是它的 major view），不受这一条限制（已有 `int.monoid`、`int.ring`、`int.comm_ring`，再写 `int: comm_monoid` 可以）。
  文案只点名提供那个 view 的那一个成员。
- 后果：先写了深的成员，比它浅的成员就补不进这个 family；别人的库里只有深的成员时只能另起 family。

### 10.7 theory 合并

- 类型层为每个 family 记着哪个 view 由哪个常量提供，以及每个成员的名字指哪个成员（每个成员都记，不论提不提供某个 view、有没有常量）。
- 规则：每个 family 里，两个及以上 theory 都有的每个 view、每个成员名，在这几个 theory 里必须指同一个成员；否则拒绝合并。
  两个记录是同一个成员：都有自己的常量且常量相同，或都不定义常量且定义在同一个 theory。
- view 上的冲突的三种（两边各有一个更深的成员；两边各自定义了 `int.monoid`；一边有 `int.monoid`、另一边的 `int.group` 没有接在它上面）用同一句文案。
- 一处冲突指互相不一致的那些成员共用的最深的那个 view：逐个 view 算，取在它上面互相不一致的成员共用的最深那个 view，结果相同的合成一处。
  例：theory A 有 `int.group`，B 有 `int.ring`，C 只有 `int.semigroup`：报 monoid 那个 view（A、B 各一行）与 semigroup 那个 view（A、B、C 各一行）两处。
- 所有冲突合成一条报错：view 上的冲突按 family 的名字排，同一个 family 里离根远的在前；名字冲突排在 view 上的冲突之后，按字母序；
  一处名字冲突已被某一处 view 上的冲突完整列出、并且那几个成员的类型都正是那个 view 的类型时，不再单列。
- 不定义常量的成员重复（两个 theory 各自在共用的 `int.monoid` 上写了 `int: comm_monoid`）也算冲突；
  同一条 fact 被证两次本身（如两边各写一条挂 `[concept_intro]` 的 lemma）不查。所以两个各自声明了同一个成员的库要有一方改掉才能一起导入。
- 10.3 第 1 步（重复声明）也查成员名字的记录，所以看得见导入进来的成员，后一个 theory 再声明一次是报错。
- 每一行写出那个成员定义在哪个 theory，它可能是被合并的 theory 的祖先。

## 11. instance context

### 11.1 是什么

- 每个 `concept_instance` 自动有一个可以打开的 instance context，名字就是实例的名字（`group.sub`、`sub.group`、`int.group`、不定义常量的成员 `int.comm_monoid`）。
  证明结束之后用 `context x begin … end` 打开，可以反复打开；concept 的块里声明的 nested concept instance，要等那个块结束之后。
- 它不是 locale，与 concept 的块是同一种 named target：固定变量，至多一条假设，导出用 stock 的，可以重开。
  打开时不给 lemma 造本地副本，靠 global form 与 lookup chain；assumption destruction 的最后一步（activation）在打开时照常做。
- 它取代 HOL-Algebra 的关系 locale：`(in subgroup)`、`(in normal)`、`(in ideal)` 对应 `context group.sub`、`context group.normal`、`context ring.ideal`。
- 与手写一个 light locale 的差别只有三处：谓词是已有的 `group (group.sub G H)`，不是新造的；
  lookup chain 接着 ambient structure 的 concept 的链（global 的实例接所声明 concept 的链，11.5）；不写下标的符号与名字先读实例的、再读 ambient structure 的。
  其余一样（固定变量、唯一的假设、里面的 definition 以右边用到的固定变量为参数、名字落在 `group.sub.` 下）；开销是常数的，没有任何 fact 被复制。

### 11.2 名字与声明

- 里面做出的东西都声明在 theory 层、名字在实例名之下，不经 ambient structure 的 concept 的 target：不进它的表，不随它被导入；标 `[concept_export]` 没有效果。
- "名字在实例名之下"的算法与 locale 的上下文相同：所在 theory 当时的 naming，加上实例 binding 的各段
  （`group.sub` 是 `group`、`sub`；`int.comm_monoid` 是 `int`、`comm_monoid`），不是加常量的全名。
  - 例：theory T 里写了 `setup ‹Sign.mandatory_path "alg"›` 之后，`sub` 的常量是 `T.alg.group.sub`；
    `context alg.group.sub` 里短名 `closed` 找到 `T.alg.group.sub.closed`，新的定义叫 `T.alg.group.sub.foo`。
  - 在后来一个没有这条路径的 theory U 里打开，新的定义叫 `U.group.sub.foo`，与实例自己的 fact 不在同一个名字下；短名照旧找得到实例自己的 fact。
- 里面的 `definition foo` 得全局常量 `group.sub.foo`，参数是右边用到的那些
  （只用到 H 时是 `group.sub.foo ?H`；global 实例同理，是 `for` 变量里右边用到的；`int.group.foo` 没有参数）。
- lemma 导出为 `group.sub.bar : concept (group.sub ?G ?H) ⟹ …`，只有这一条 concept 前提；`rule`、`concept_fact` 照旧可用。
- `definition`、`abbreviation`、`notation` 写的是这个实例自己的 notation table，不写 ambient structure 的 concept 的；printing table 由它算出（D 区文件）。
  - 实例的表只添新的符号与名字：不能把 structure term 的类型上已有意思的符号或名字绑到别的项上，否则那条命令被拒绝。
    例：`context group.sub begin notation foo (infixl "⊚" 70) end` 接受，里面的 `x ⊚ y` 是 `group.sub.foo \<S> H x y`；
    `notation smul (infixl "*" 70)` 与 `definition inv …` 被拒绝。检查是 D 区的，写下之前调。
  - 挂在同一个常量上的几张实例的表（`int.monoid` 与 `int.comm_monoid`）不要求一致；在 instance context 里按 lookup chain 的先后试，
    第一张有这个符号或名字的表胜出，不比较项；上下文之外两张都对得上时，用到时报歧义，用户写全名。
- 常量的短名：块内裸写 `foo`；块外写 `foo⇘group.sub G H⇙` 或全名 `group.sub.foo G H`；语句里写了 `group.sub G H` 的 mark 时也可以裸写。
  它走实例自己的表里的一条 `foo ↦ group.sub.foo ?S ?H`，只用在头是这个实例的常量的 structure term 上，不看 fact；
  按 monoid 读 `group.sub G H` 的 mark 与 `foo⇘monoid (group.sub G H)⇙` 够不着它。没有 dot 写法。
- 名字的到达范围：
  - nested concept instance 声明时存下的 fact 在 ambient structure 的 concept 名下，ambient structure 的块里（后来的 theory 也算）用短名 `sub`、`sub.closed` 找得到；
  - instance context 里后来存下的东西只在实例自己的 lookup chain 上。`context group.sub` 里存的 lemma `l`，在 group 的块里用短名 `sub.l`：
    在存下它的那个 theory T 里找得到；在后来的 theory 里，只有 T 的前缀记在 group 的 lookup chain 上时才找得到，否则写全名 `group.sub.l`。
    T 自己打开过 group 的块，或导入在 T 里给 group 的 view 或 nested concept instance 绑了有名字的副本时，都会记下这个前缀。
    在 `group.sub` 处绑副本时，group 与 `group.sub` 各记自己的前缀（A 区文件 7.4，E 区文件 7.4）。

### 11.3 fixes

- 固定实例的常量参数表里的全部变量：`for` 变量、`if x: "类型"` 引入的参数、nested concept instance 的 `\<S>`；不定义常量的成员是它自己的 `for` 变量。
  例：`concept_family sub` 之后，global 的 `concept_instance sub: group where … if G: "group G" and … for G H` 打开成 `context sub.group`，固定 G、H；
  `context int.group` 不固定变量。
- 固定的类型变量是常量的类型里出现的全部类型变量（各参数的类型里的，连同实例的 structure term 的类型里的：没有参数的多态实例 `fu :: 'a pmon` 固定 `'a`）。
- 不打开 ambient structure 的 concept 的上下文；`group \<S>` 就是从 `sub_axiom` 拆出来的一条普通 concept fact（没有本地名字），照常进 intro table、照常做 activation。

### 11.4 假设与 `_axiom`

- 记 t 为实例的 structure term。上下文取实例存着的从 `concept t` 到 `D t` 的定理（有自己常量的是 `x.of_concept`，不定义常量的成员是它的 fact）：
  - 带前提 `concept t`、t 的 hidden field 字面是 `True`：当场消掉前提，什么都不假设；
  - 带前提、hidden field 不是 `True`：假设 `concept t`，用它消掉前提；
  - 不带前提：什么都不假设。
- 得到的 `D t` 绑在本地名"实例名的最后一段加 `_axiom`"上：`context group.sub` 里 `sub_axiom : group (group.sub \<S> H)`；
  `context sub.group` 里 `group_axiom : group (sub.group G H)`；`context int.group` 里 `group_axiom : group int.group`；
  `context int.comm_monoid` 里 `comm_monoid_axiom : comm_monoid int.monoid`；`context int_mod` 里 `int_mod_axiom : ring (int_mod n)`。
- 交给 assumption destruction 的是绑在 `_axiom` 上的那条 `D t`；假设的 `concept t` 本身不拆。
  绑 `_axiom` 的这一条总要拆，不随 `auto_concept_extraction` 的设置；用户在里面陈述的 fact 照用户的设置。
- 导出是 stock 的：假设了 `concept t`，lemma 就带这一条前提；没有假设就不带。
- "字面是 `True`"与 view 等式带不带条件、`rewrites` 等式带不带前提、成员的 fact 带不带前提是同一个判断；看字面，不看证不证得出：
  `if p: "prime (37::nat)"` 算有条件；唯一的条件是字面 `True` 的算没有条件。
- 各种实例：
  - nested concept instance、带条件的 global（带不带参数都一样）：假设 `concept t`；
  - 没有参数也没有条件的 global（`int.group`）：不假设；
  - 带参数而没有条件的 global（`int_mod … for n`）：不假设，lemma 不带前提；
  - 不定义常量的成员：所接成员的 hidden field 不是 `True` 时假设 `concept (a.P 参数)`，否则不假设。
- 拆出的部分不起名；照旧进 intro table、照旧做 activation；destruction lemma 的先后（`ambient` 第一）管拆的次序。
- 证明结束时的 activation 在同样的规则下做，所以没有条件的实例存下的是不带前提的 fact。

### 11.5 lookup chain 与短名

- 短名只经名字空间解析：lookup chain 是一串 default fact qualifiers，在上下文打开时由声明与到那时为止记下的前缀算出；
  所以后来打开块、添成员之后再打开，它会长一些。
  先查这个上下文自己的名字（它自己的名字与它做的别名），再按次序加 qualifier 去查，第一个命中的胜出。
  fact、bundle、attribute、method 的短名都照这一条（公共文件）。activation 与 user-registered entailment 不往里加任何东西。
- nested concept instance：自己的 qualifier，接着 ambient structure 的 concept 的 lookup chain：`context group.sub` 是 `[group.sub, group, monoid, …]`。
- global concept instance：自己的 qualifier，接着所声明 concept 的 lookup chain：
  `context int.group` 是 `[int.group, group, monoid, …]`，`context int_mod` 是 `[int_mod, ring, …]`。
- family 里不定义常量的成员：自己的 qualifier，接着它所接的成员 `a.P` 与同样接在 `a.P` 上、concept 是它祖先的成员（近的在前），再接所声明 concept 的 lookup chain：
  `context int.comm_monoid` 是 `[int.comm_monoid, int.monoid, comm_monoid, monoid, …]`。
  读声明时记下的"接在哪个成员上"，不比较 structure term。
  后果：成员写在 `a.P` 的不同类型上时，短名可能找到用不上的 lemma，用它时在证明里报错。
  例：`p.comm_monoid` 写 `for x :: int`、`p.acm` 写 `for x :: 'a`，`context p.acm` 里的 `foo` 是只对整数成立的 `p.comm_monoid.foo`；
  要 `p.monoid` 名下的写全名 `p.monoid.foo`。
- 短名照 lookup chain 落到 global form 上：`context group.sub` 里的 `closed` 是 destruction lemma `group.sub.closed : concept (group.sub ?G ?H) ⟹ …`，
  它的前提与块里 lemma 导出后的前提一致。
- lookup chain 上 `group.sub` 排在 `group` 前面，实例自己的 `closed` 盖住 group 的同名 fact。这是 fact 名字空间的遮蔽，打开上下文不复制任何 fact。
- `context X` 里写 `E.fact`（E 是一个 concept）：
  - X 有这条 fact 的有名字的副本时，指那条副本；没有时，指 E 自己的那条。带 theory 名的名字（`Group.group.closed`）总是指 E 自己的那条。
  - 例：`group.sub` 是 import site，group 的 `closed` 在这里有名为 `group.sub.group.closed` 的副本时，
    `context group.sub` 里的 `group.closed` 指这条副本，`closed` 仍指实例自己的 destruction lemma `group.sub.closed`。
  - 这是 lookup chain 的规则本身：X 的前缀排在最前，逐个去试（A 区文件 7.4）；不为副本另设规则（第 17 节第 17 项）。
- `if K: "group K"` 这类别的 concept 参数不导入任何东西：它是一条假设，`concept_fact` 能关 `group K`，通用 lemma 以 `?S := K` 直接作用于它。

### 11.6 `of_concept` 的本地形式

- 要不带前提的本地形式写 `closed[of_concept _]`，`_` 指这个实例的 structure term t；不写参数的 `closed[of_concept]` 与它等价。
- 规则要的前提是 `concept t` 时（destruction lemma）用上下文假设的那一条；要的是 `D t` 时（`inv_inv[of_concept _]`）用绑在 `_axiom` 上的那条。
  t 的 hidden field 是字面的 `True` 时，上下文不假设 `concept t`（11.4）。
- 给规则填第一条 concept 前提时，`r[of_concept _]` 与 `r[of_concept "D t"]` 一样现做副本，从不交回 import site 存着的那条（E 区文件 10.3）。
  - 声明过的副本按它的名字取、按名字删：`declare int.group.inv_inv [simp del]`（E 区文件 10.4）。
  - `context int_mod`（带参数）：现做的副本里 `n` 是固定的；有名字的副本带 `?n`。
  - 假设了 `concept t` 的上下文（`context group.sub`；只带条件而没有参数的 `context f`）：现做，得到固定的项上、不带前提的形式。
- r 是没有 concept 前提的规则时，或在副本不加 `concept t` 前提的实例里（`context int.group`、`context int_mod`）r 是这个实例有名字的副本时（11.5），
  `r[of_concept _]` 去掉导入的标记，原样交回 r（E 区文件 10.5）。所以 `context int.group` 里短名 `foo` 指有名字的副本时，`simp del: foo[of_concept _]` 删得掉声明过的副本。
  短名 `foo` 指原规则还是指副本，`foo[of_concept _]` 只在现做的副本正是这个名字下的定理时相同（E 区文件 10.5）。
  lemma 在 `concept_export` 里写了改动命题的 attribute 时（`lemma (in group) foo [concept_export [symmetric]]`），实例上的名字绑的是这些 attribute 留下的那条，不是副本：
  `context int.group` 里 `foo`、`group.foo`、`int.group.foo` 是同一条，`foo[of_concept _]` 原样交回它；
  不带这些 attribute 的、现做的副本写带 theory 名的规则名 `Thy.group.foo[of_concept _]`，context 外是 `group.foo[of_concept "group int.group"]`。
  写了命题的 `r[of_concept "P"]` 在没有 concept 前提的 r 上照旧报错。
- 要指别的 structure term 时写那条 concept fact：`group.sub.closed[of_concept "group (group.sub G K)"]`；手上有 fact 的名字时用 xOF：`group.sub.closed[xOF s]`。

### 11.7 notation

- 不写下标的符号与名字先读实例的 structure term，再读 ambient structure；这两个 implicit structure 都是块自己的 structure term，不从 fact 读出，不做任何 destruction。
  本节靠 D 区的读入。
- 一个 implicit structure 是一个 structure term 加读它用的 concept：`context group.sub` 里依次是 `(group.sub \<S> H, group)` 与 `(\<S>, group)`；
  `context ring.units` 里是 `(ring.units \<S>, group)` 与 `(\<S>, ring)`；global 实例没有 ambient structure，`context int.group` 里只有 `(int.group, group)`。
  ambient structure 的 concept 取自声明里的 `(in C)`。语句里写的 mark 排在这两个之前。
- 实例的 structure term 与 ambient structure 是两级，实例的一级在前（D 区文件 4.7 第 5 级）。
  实例自己有的符号与名字（它的 concept 的表里第 1、2、5 类的 entry，连同实例的表的）两边都有、实例化之后类型也相同时读实例的，不出声；
  实例只经其他 view 或 instance 带来的（第 3、4 类），ambient structure 另有对得上类型的意思时报歧义（D 区文件 4.7 的例外）。
  同一个符号或名字而类型不同的两条都留着，由类型挑
  （`context group.quotient` 里 `sub K`：`K :: 'a set set` 读成商群的，`K :: 'a set` 读成 ambient structure 的）；只有 ambient structure 有的读它的。
  - 例：`context module.submodule` 里 `u + v`、`a ⋅ v`、`carrier`、`R` 读成实例的；标量的 `a + b` 报歧义，写 `a +⇘R⇙ b` 或 `a +⇘module.R \<S>⇙ b`。
  【作者 2027-01-01 17:06:40 UTC 在 D 区会话「好的，赞同两级」（D 区文件 4.7、第 14 节第 127 条）】
- 例：`context group.sub` 里 `x * y` 是实例的运算，ambient structure 的写 `x *⇘\<S>⇙ y`；裸写的 `carrier` 是 H，ambient structure 的写 `carrier⇘\<S>⇙`
  （HOL-Algebra 的 `(in subgroup) subset: "H ⊆ carrier G"` 搬过来右边写 `carrier⇘\<S>⇙`）；裸写的 `sub K` 是 H 的子群。
  `context ring.units` 里 `carrier` 是单位群的，`+` 读成环的加法。`context int.group` 里 `x * y` 是 `int.group` 的乘法，simp 后是 `x + y`（`int.monoid` 里给 mult 的子句透明时；不透明时停在 `monoid.mult int.monoid x y`，写 `simp add: int.monoid.mult`）。
- global 的 parameterized concept instance 的参数不是 implicit structure：`context sub.group` 里 G 不是 ambient structure，
  要 G 的运算写下标 `x *⇘G⇙ y`，或在语句里写 mark。`if K: "group K"` 的 K 也不给 notation。
- 声明里的 mark 不让 instance context 多出 implicit structure（mark 的规则在 D 区文件）。

### 11.8 不能用的命令与打印

- `concept_instance` 不带 `(in …)`：报错（第 2 节）。
- `global_interpretation` 与 `sublocale`：报错（第 16 节），出现在 interpretation 的证明结束、登记的时候；`interpretation` 可以用。
  - 带假设的 instance context 里，证明不用这条假设的 `interpretation` 不被支持，与块里相同（A 区文件 7.10，用户文档的文字见 A 区文件 12.27）：
    它的定理再经 `lemmas`、`declare` 或 bundle 登记时，存成带不带前提 `concept (实例的 structure term)`，取决于那条证明怎样跑；代码里不检查、不报错。
- 打开 instance context 不另设 import site。证明里要在某个 structure term 上导入时用 `use_concept`，只在当前证明块里有效（E 区文件第 9 节）。
- 打开 instance context 时与 `context C begin` 一样印 target 的几行，`print_context` 也印：
  头一行是 `instance`、实例名、`::` 与实例的类型，下面照 Isabelle 的格式列固定的变量；有假设时列那条假设、不带名字，没有假设时不列（16.8）。
  - 类型是 structure term 的类型，照所声明的 concept 写、不展开：refinement 的实例写 refinement 的名字（`z.comm_group :: int comm_group`）。
    不加引号，下面 fixes 行的类型照 Isabelle 加引号。
  交互模式下其后接 D 区的符号列表（A 区文件 7.12，D 区文件 8.7）。

## 12. structure term 写在命题位置

- 本节靠 D 区读入时的一步（D 区文件 5.10）；`if 名字: "t"` 的条件由它读出。
- `Trueprop e` 里 e 的头是 `concept_instance` 定义出的常量或 view 的 projection 时，e 读作 `C e`：C 是定义这个头常量的那条 `concept_instance` 里写的 concept；
  头是 view 的 projection 时，C 是这个 projection 所投到的 concept（`ordered_group.ord G` 读作 `order (ordered_group.ord G)`）。
  例：`assumes "group.sub G H"` 读作 `assumes "group (group.sub G H)"`；`int.monoid` 上后来又声明了不定义常量的成员 `int.comm_monoid`，`Trueprop int.monoid` 仍读作 `monoid int.monoid`。
- 只看头，不看类型（类型给不出 refinement：`comm_monoid.sub G H` 的类型是 monoid 的类型）。变量不在范围内：`assumes "K"` 不读，要写 `group K`。
- 头已经明确的（`Trueprop (group.sub G H)`、`Trueprop int.group`、`Trueprop (X.G \<S>)`）：check 阶段当场包上谓词。
- 头是有候选的名字或符号（`assumes "sub K"`、`sub⇘G⇙ K`）也读作命题，不另设占位：每个候选分别判断，
  带齐参数的 `concept_instance` 定义出的常量或 view 的 projection 的候选包上它的谓词，别的候选不动，然后照常由类型在候选之间挑（细则在 D 区文件）。
- dot 形式 `G.sub H`（dot syntax 启用时）：插一个占位，类型推断之后再定：e 的类型是 `bool` 就擦掉占位；头是这两种常量就换成它的谓词；
  都不是就擦掉占位，交回 stock 的类型检查，报 Isabelle 自己的类型错误，不另拟文案。占位是内部的，不进内核，不打印。
- 这样读出来的命题不给 notation；要它的 structure term 作 implicit structure 时在后面写 mark（`"sub H ⟦structure⟧"`）。
  concept 的 header 里整条是一个 structure term 的假设例外，与写明 `C K` 的假设同样给 notation（D 区文件）。
- `assumes sub: "group.sub G H"` 先读成 `group (group.sub G H)`，再走 assumption destruction；`if 名字: "t"` 也用这个读法。
- `where` 子句的值与 `rewrites` 等式里写的注解 `t ⟦structure: C K⟧` 不报错，只管它注解的那个项 t。

## 13. 补强、xOF 与 `of_concept`（实例那一侧）

- 补强（规则在 B 区文件）：一条结论为 `C (V u)` 的 concept intro rule 进 intro table 时（V 是零层或几层 major chain 上的 projection，u 是按 D 声明的实例的 structure term），
  表里也放结论为 `D u` 的那一条，前提不变，经 `C ?S ⟹ concept ?S` 与 `x.of_concept` 接上。
  - `C (V u)` 沿 parent 边已经给得出 `D u` 时什么都不加。
  - `D u` 给得出 `C (V u)` 时，放进去的这一条取代原来的、沿用它的安全标记；否则两条都留，放进去的记不安全。
  - 每条进表的路上都做：`[concept_intro]` 登记的规则、进上下文的 fact、activation 存下的、导入的副本、补全补出来的规则。
  - u 不是实例的 structure term 时不补强，而在 V 不空、u 的头不是 view `q` 的 projection、也不是 schematic 变量时另存 `concept u`。
- xOF 填一条 concept 前提时，任何推得出那个 concept 的、关于同一个 structure term 的 fact 都可以填：后代填祖先（`concept` 在内），也沿 user-registered entailment 走；
  只走"后代填祖先"一个方向；前提的谓词是变量时照 OF 原样合一（机制在 A 区文件、B 区文件）。
- `r[of_concept "P"]`：先用 `concept_fact` 证出 P，再照 xOF 的做法用这条 fact 去填 r 的第一条 concept 前提（E 区文件）。
- `r[of_concept _]`、`r[of_concept]`：11.6。

## 14. 与导入的关系

- 哪些实例自动导入、何时导入：9.6；导入的内容与规则在 E 区文件。
- header 里带名字的 view 在 concept 声明时自动导入；major view 不是 import site。实例只在声明时判一次（9.6）。
  以后添的 note 自动补到该读它的每个 import site，已经判过的副本不重做（E 区文件第 8 节）。
- nested concept instance `C.x` 是 import site 时，它的一部分副本成为 C 的 notes，随 C 导入到别处；经过一个 nested concept instance 的 note 不再导入到另一个 nested concept instance 上。
  例如 `group.sub` 的副本可以随 group 到 `int.group`，但 `group.sub int.group ?H` 和子群的子群都不另设 import site（E 区文件 3.5）。
- 证明里用 `use_concept`，它不改变 field 展不展开。要把一条规则里的某个 field 写成值，用 `r[of_concept "…", unfolded x.f]`（E 区文件第 9 节）。
- 导入为哪些规则做副本、哪些 note 不必再导入、intro table 里的 concept intro rule 怎样由补全保持完整，见 E 区文件第 3 节、4.3、6.9 与 B 区文件第 33 节。
- 有名字的副本：标了 `[concept_export]` 的、以及没标但按 E 区文件 3.2 该起名的副本都在内。名字按 fact 给；平凡的与空的副本不起名。
  binding 是 `X.E.fact`（7.1 的表），X 必写；E 是这条规则的 note 所属的 concept，通常可以省略（E 区文件 7.4）。
  例：`int.group` 有名为 `int.group.monoid.assoc` 的副本、`monoid` 可省时，`context int.group` 里经 lookup chain 写 `assoc` 就指它。
  - 例：group 的块里给 monoid 的定理起别名 `lemmas bar [concept_export] = monoid.assoc`，它登记在 monoid 名下，副本叫 `int.group.monoid.bar`，短名 `int.group.bar`。
- 同一个 import site 两条有名字的副本重名时，短名通常归查名字的顺序里排在前面的 concept，与副本到达的先后无关。
  例：group 与 monoid 的 `foo` 在 `int.group` 上都有名字时，短名归 group，monoid 的写全 `int.group.monoid.foo`；只有后者有名字时，短名就归它。
  例外：两个互不导入的 theory 各绑一条副本，被第三个 theory 合并时，短名归谁随 imports 的先后；两条都能用全名引用（E 区文件 7.4）。
  经 view 或 nested concept instance 来的，那个 qualifier 必写：`ring.add.monoid.assoc` 可写 `add.assoc`，不能写 `ring.assoc`；`int.group.sub.foo` 里的 `sub` 也不能省。
- 实例自己的 fact 永远占有它的短名：实例 X 有一条自己的 fact 叫 `X.n` 时
  （destruction lemma，含 `ambient` 与 `if` 子句的名字；`of_concept`；`rewrites` 与各条等式的名字；field 的等式的名字 `X.f`（6.4）；
  在 `context X` 里得到的一切），
  `X.n` 指它，不论谁先登记；会占这个名字的副本的 E 设成必写，只叫 `X.E.n`；不给提示。
  - 反过来先有副本、后在 `context X` 里证出同名 lemma 时，短名归这条 lemma，副本仍可写 `X.E.n`。
  - `context X` 里证出与 field 的等式同名的 lemma（`X.carrier`）：与实例自己别的 fact 一样，同一个 theory 里是 Isabelle 的重复声明，
    后来的 theory 里照 flex mode、strict mode 的规则（7.2）。
  - 两个互不导入的 theory 一个绑副本、一个在 instance context 里证同名 lemma，被第三个 theory 合并时短名归谁随 imports 的先后；
    两条都还叫得出（副本带 E，lemma 带 theory 名）。
- activation 存下的 concept intro rule 不起名，不参与名字的这些规则。

## 15. 给 TAT 的使用说明

- 给 TAT 的使用说明与 TAT 的 node 在公共文件讲 TAT 的一节；C 区要它写进去的只有两点：
  - 用例子提醒：只写 `where group = "sub H"` 不会带上 `sub H` 的条件，要另写 `if subgroup: "sub H"`；
    两种写法连同 `= "sub N"` 加 `if subgroup: "sub N"`（设置 field 并加条件）都举出来。
  - 用例子提醒：子句不写 `(transparent)` 时它给的值在用户的 simp 里不展开，要展开时写 `simp add: x.f`；
    想让 simp 处处把实例读成值时每条子句都写（`where carrier = "UNIV" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)`）。
  - family 的成员从浅到深声明；family 的实例尽量定义在 family 所在的 theory 里，concept 晚于 family 时定义在 concept 的 theory 里。
  - `concept_instance` 交出的目标是值相等（结束时提示要写 `satisfies_concept_axioms`）时，紧接着写 `satisfies_concept_axioms` 及其证明（2.1）；
    TAT 的 `concept_instance` 的 node 要容得下这第二个命令。
    TAT 用的 ML 接口：`Concept_Instance.axioms_cmd` 就是这个命令；`Concept_Instance.waiting_here`（参数是证明之外 `Toplevel.generic_theory_of` 给的上下文；
    在证明里问，答的是外面那个落脚处）给出此处等着它的声明的名字，最近的在前，名字与声明做完后登记的相同（`contrib/concept` `4b6e30e`）。
    `Concept_Instance.equalities_of` 在 `concept_instance` 交出的值相等目标的上下文里，按子目标的先后给出每条相等关于哪些 field：
    field 的路径；存下的值由哪条子句赋（照写出的子句数，`= t` 的项算第 0 条；被搁下的子句照样占号），或取自所继续的成员（成员名同报错里的写法）；
    另一个值由哪条子句赋；同一条子句给出两个值时，两个值各自的路径。别的目标上下文里是空表。
  - 条件可以带 attribute（7.5）：TAT 的 `concept_instance` 的 node 要给条件留写 attribute 的地方；
    说明里用例子提醒：条件不写 attribute 时只是它名字下的 fact，要它在实例的每条 fact 上作规律用时写 `template […]`，只写 `[simp]` 是把一般的 lemma 放进 simpset。
    这句与 node 上的描述是 agent 可见文案，要作者逐字批准。
    ML 接口：`Concept_Instance.spec` 的 `if_` 是 `(Attrib.binding * string) list`，与 `rewrites` 一样。
- `concept_instance` 的条件是闭命题时 TAT 给 notice（公共文件 7.4）；包这一层照旧接受（3.4）。

## 16. 用户可见文案

### 16.1 规则

- 对所有文案都适用的规则在公共文件讲文案的一节；这里只列与 C 区的文案有关的几条。
- 报错、warning、trace 与结束时的提示的每一行行末不带句号；同一行里两句之间的句号保留。
- 叫用户去做什么的句子以 "Please" 开头；`You must define …` 一类不是祈使句，不改。
- 设计里说的 field 与 view 在文案里一律叫 component。
- 嵌在句子里的名字（concept 名、field 名、view 名与路径、实例名、family 名、theory 名、参数名、保留字 `others`）与值、项加双引号；
  `⌂`（位置标记）写在后引号后面；一段文案里只用一种引号。
- "the monoid part" 这种说法里的 concept 名不加引号；已经在引号里的不再加（类型；照抄用户写的子句，如 `"monoid = int_mult.monoid"`、`submonoid: "sub.monoid G H"`）。
- 照抄用户写的子句时不带它后面的 `(transparent)`。
- 单独成行的"名字 :: 类型"与"路径 = 值"：左边不加；右边的类型在引号里，值不加。单独成行而本身是一句话的照句子处理。
- 单数与复数照个数算。
- 下面引号里的名字、项、类型都是例子，用时填实际的。
- 与别区共用、写在别区的：`concept_instance` 的 Bad syntax、`where` 右边类型不符、view 路径找不到、未定义常量与需要类型标注、假设重名、
  保留名 `ambient` 与 `item_rules`、保留的 component 名（A 区文件 12.12）、常量重名、`The assumption "a"⌂ is not a formula of HOL: "…"`、`Not a concept fact: …`、
  实例与 family 的名字撞上 concept 的名字的两句、nested concept instance 的 fact 名的检查与 flex mode 下"遮住已有 fact"的 warning（A 区文件）；
  保留名 `rewrites` 的两句（E 区文件）；`concept_fact` 搜索上限与 `concept_extraction_limit` 的 warning（B 区文件）；名字的声明处的检查（D 区文件）。

### 16.2 结束时的提示

```
Defined the new constant
  int.group :: "int group"
Proved the concept fact
  int.group: group int.group
```

```
Defined the new constant
  group.sub :: "'a group ⇒ 'a set ⇒ 'a group"
Proved the concept fact
  group.sub: group (group.sub ?S ?H) ⟷ group ?S ∧ (∀x y. x ∈ ?H ⟶ y ∈ ?H ⟶ x * y ∈ ?H) ∧ … ∧ ?H ⊆ carrier
```

```
Defined no new constant: comm_monoid shares the type of monoid, so the existing int.monoid is used
Proved the concept fact
  int.comm_monoid: comm_monoid int.monoid
```

- 第三种只用于 family 里不定义常量的成员。
- 第二个样例里的 `⟷` 是示意：实际照 Isabelle 平常的样子印，iff 印成 `=`（9.7）。
- 分成两个命令时（2.1），`concept_instance` 的证明结束时，前两行照上面，第三行（名字是常量，或不定义常量的成员的名字）
  【作者 2026-12-27 17:17 UTC「批准文案1，2」（批时名字已改成 `satisfies_concept_axioms`）】：

```
Defined the new constant
  zr :: "int ring"
Please prove the concept fact of "zr" with satisfies_concept_axioms
```

  `satisfies_concept_axioms` 结束时印上面样例的后两行（`Proved the concept fact` 与那条 fact）。

### 16.3 field 的值

- 没有文案：一个 field 的几个值没比出相同时不报错，相等成为值相等的 obligation（第 5 节）【作者 2026-12-27 约 15:54 UTC 签：原来的三段文案作废】。
- 目标两边的样子照第 5 节。例：成员是用 `ord = int.order` 定义的，目标里写的是化简之后的 `(≤)`，不是 `order.le int.order`；
  成员存着 `{x. 0 ≤ x}` 时写的是 `{x. 0 ≤ x}`，不是 eta 化之后的 `Collect ((≤) 0)`。
  照原样只对有打印翻译的写法起作用（如 `{x. …}`）；没有打印翻译的 λ 由 Isabelle 的打印器自己缩写，`f (λx. 0 ≤ x)` 总是印成 `f ((≤) 0)`。

### 16.4 `where` 子句

- 路径第一段找不到 component（第一段写 `super` 而没有这个 component 时也是这一句）：

```
The concept "group" has no component named "foo"⌂
Its components are "carrier", "mult", "one", "inv"; its base is named "monoid"
```

  - 第二行另两种：`Its component is "carrier"; its base is named "carrier_struct"`、`It has no components; its base is named "foo"`；
    `; its base is named "…"` 只在有 major parent 时带。
  - 路径在一个普通 field 下面还往下写时，余下的路径整个当作找不到的名字：`The concept "group" has no component named "carrier.x"⌂`，第二行照旧。
- 路径进到 view 里才找不到（类型层印）：

```
The component ord: "int order" of concept "ordered_group" has no component named "foo"⌂
Its components are "carrier", "le"
```

- `where` 给了 concept 的 header 已经定死的 component（直接给，或经整个 view 给；类型层印）：

```
The component "ord.carrier"⌂ of "int.group" is already specified by "og2" itself as "UNIV"; it cannot be specified again
```

- `others` 的项用了未定义的名字、或需要类型标注：用 A 区的原句，component 的位置写 `"others"`，
  如 `The assignment of the component "others"⌂ uses undefined constant "foo"`；`⌂` 指向 `others` 子句，短写时指向 `=` 后面的项。
- `others = t`、`= t` 的 t 不被收下（3.3）：

```
The component "others"⌂ of "int.comm_group" expects a concept type, but the assigned value "int" has type "nat ⇒ int"
```

  - 它是 A 区"`where` 右边类型不符"那一句在实例上印的样子，`type "T"` 换成 `a concept type`。
  - `⌂` 指向 `where others = t` 里的 `others` 那个词；短写 `concept_instance x: D = t` 时指向 `=` 后面的项。
  - t 的类型是类型变量时，句末加半句：

```
The component "others"⌂ of "e" expects a concept type, but the assigned value "K" has type "'s", which is a type variable
```

  - t 的 concept 与 D 一个同路径的 field 都没有时：

```
The component "others"⌂ of "e" expects a concept type that shares a component with "group", but the assigned value "p" has type "int pointed"
```

    例中的 `pointed` 只有一个 field `pt`；9.3 的 `pointed`（`"'a monoid" + pt`）与 `group` 共有 carrier、mult、one，不报这一句。

  - 别的子句与 family 都没给的 component 接在同一条报错的后面，用下面"component 没给全"那一句；例
    `concept_instance e: "int group" = "UNIV :: int set" where carrier = "UNIV"  inv = "uminus"`：

```
The component "others"⌂ of "e" expects a concept type, but the assigned value "UNIV" has type "int set"
These components of "e"⌂ are not specified:
  mult :: "int ⇒ int ⇒ int"
  one :: "int"
```

- component 没给全（view 里的印路径 `ord.le`）：

```
These components of "int.group"⌂ are not specified:
  mult :: "int ⇒ int ⇒ int"
  one :: "int"
```

```
This component of "int.group"⌂ is not specified:
  mult :: "int ⇒ int ⇒ int"
```

- 两个 `others`（`= t` 之后又写 `others = …` 也算）：

```
The component "others" of "int.ring" is specified twice⌂
```

- concept 叫 `others`：

```
Illegal concept name "others"⌂: this name is reserved
```

### 16.5 命令与位置

```
Bad syntax⌂. The correct syntax of concept_family is:
  concept_family int
```

```
Bad syntax⌂. The correct syntax of print_instances_of_concept is:
  print_instances_of_concept group
```

```
Bad syntax⌂. The correct syntax of print_instances_of_family is:
  print_instances_of_family int
```

```
Unknown family "int"⌂
```

- `satisfies_concept_axioms` 在同一个 theory、同一个落脚处找不到等着它的声明时（2.1）【同上】：

```
No concept_instance here is waiting for satisfies_concept_axioms
```

- `concept_family x` 而 x 已是普通 global 实例的名字（第一个 `⌂` 是命令里的名字，第二个是那个实例的定义处）：

```
Cannot declare the family "int"⌂ because "int"⌂ is already an instance of "group"
Please declare the family before that instance, and the instance will be named "int.group". Or use another name for the family
```

  - 那个实例是导入进来的时，首行末尾是 `… is already an instance of "group", defined in "Int_Group"`，第二行是 `Please use another name for the family`。
  - 有两个及以上这样的实例时：

```
Cannot declare the family "int"⌂ because 2 instances are already named "int":
  "int"⌂ defined in "Int_A" as an instance of "group"
  "int"⌂ defined in "Int_B" as an instance of "ring"
Please use another name for the family
```

- 命令写的位置（第五句用于叫不出名字的 target）：

```
concept_instance⌂ cannot be used inside the context of the instance "group.normal"
```

```
concept_instance⌂ cannot be used inside the locale "foo"
```

```
concept_instance⌂ cannot be used inside the class "foo"
```

```
concept_instance⌂ cannot be used inside an unnamed context
```

```
concept_instance⌂ cannot be used in this context
```

- `D` 不是 concept：名字根本不是类型时是 Isabelle 自己的 `Undefined type name: "grup"⌂`；是类型但不是任何 concept 的类型时：

```
Unknown concept "nat set"⌂
```

  - 用户自己的类型缩写、展开后是某个 concept 的类型时，用下面 16.7 类型缩写那一句，句首换成这条声明里写的"名字: 类型"
    （`e: "int cg"⌂ seems to refer to a concept, but no concept is named "cg". Please write the type name of the concept you mean, such as "int group"`）；
    只写缩写的名字时句末也只写名字（`such as "group"`）。
    `print_instances_of_concept` 没有这一种：缩写的名字在那里报 `Unknown concept "cg"⌂`；它收的是类型的名字，带参数的类型报 `Undefined type name: "nat set"⌂`。

### 16.6 family

- 插入祖先（只用于拥有自己类型的新成员）：

```
Cannot define "int.monoid"⌂ because "int.group" has already provided "monoid"
```

- 重复声明：

```
Cannot define "int.group"⌂ because it has already been defined
```

- attach 的那个 view 没有自己的常量，即没有 common base（后两句 `before` 后面是提供那个 view 的成员）：

```
Cannot define "sub.comm_monoid"⌂ because the family "sub" has no "sub.monoid" yet. Please define "sub.monoid" first
```

```
Cannot define "sub.comm_monoid"⌂. You must define "sub.monoid" before "sub.group" to serve as the common base of "sub.comm_monoid" and "sub.group"
```

```
Cannot define "int.ring"⌂. You must define "int.monoid" before "int.group" to serve as the common base of "int.ring" and "int.group"
```

- 那个 view 是另一个成员用路径只沿 major chain 走的子句从别处拿来的（第二行引号里是那条子句照写的样子）：

```
Cannot define "int.group"⌂ because "int.ring"⌂ takes its monoid part from "int_mult.monoid", but the monoid part must be "int.monoid" so that "int.group" can share it
You must define "int.monoid" first, and then define "int.ring" without "monoid = int_mult.monoid": "int.ring" will then take its monoid part from "int.monoid"
```

- 新成员自己写的、路径只沿 major chain 走的子句给出了本 family 已有的 view
  （依次：已有 `int.monoid`；只有 `int.semigroup`；只有 `int.group`；带参数时 `must be` 后面是带着参数的项 `"sub.monoid G H"`）：

```
Cannot define "int.ring"⌂ with "monoid = int_mult.monoid". The monoid part of "int.ring" must be "int.monoid"
```

```
Cannot define "int.ring"⌂ with "monoid = int_mult.monoid". The semigroup part of "int.ring" must be "int.semigroup"
```

```
Cannot define "int.ordered_group"⌂ with "monoid = int_mult.monoid". The group part of "int.ordered_group" must be "int.group"
```

- 参数表不同（按 `a.P` 的参数个数三种；不加提示）：

```
Cannot define "sub.group"⌂: it must take its monoid part from "sub.monoid", so it must have the same parameters in the same order
  "sub.monoid" has the parameters "G", "H"
  "sub.group" has the parameters "G", "K"
```

```
Cannot define "frac.field"⌂: it must take its ring part from "frac.ring", so it must have the same parameter
  "frac.ring" has the parameter "D"
  "frac.field" has the parameter "E"
```

```
Cannot define "int.group"⌂: it must take its monoid part from "int.monoid", so it must have no parameters
  "int.monoid" has no parameters
  "int.group" has the parameter "n"
```

- 类型对不上（成员不带参数时两行各一个类型；带参数时第一行是被沿用的成员作为函数的类型，第二行是新成员交给它的各个参数的类型与新成员在所接的那个 view 上的类型；
  结构参数到不了 `a.P` 要的类型时那一格印参数自己的类型）：

```
Cannot define "z.ring"⌂: its monoid part must equal z.monoid, but:
  z.monoid :: "int monoid"
  the monoid part of z.ring :: "nat monoid"
Please check your type declarations
```

```
Cannot define "sub.group"⌂: its monoid part must equal sub.monoid, but:
  sub.monoid :: "'a monoid ⇒ 'a set ⇒ 'a monoid"
  the monoid part of sub.group :: "'a monoid ⇒ 'a list ⇒ 'a monoid"
Please check your type declarations
```

- theory 合并，一处 view 上的冲突（`"A"`、`"B"` 是正在被一起导入、互相冲突的 theory；`defined in` 后面是成员定义所在的 theory）：

```
Cannot merge theories "A" and "B": they disagree on the monoid part of the family "nat"
  "A" uses "nat.monoid"⌂ defined in "Nat_A"
  "B" uses "nat.monoid"⌂ defined in "Nat_B"
You must define "nat.monoid" in a theory that both "A" and "B" import, to serve as the common base
```

- 两处及以上（都在同一个 family 时首行写 `2 parts of the family "int"`）：

```
Cannot merge theories "A" and "B": they disagree on 2 parts of families
  the monoid part of the family "int" (common base: "int.monoid")
    "A" uses "int.group"⌂ defined in "A"
    "B" uses "int.ring"⌂ defined in "Ring_Base"
  the monoid part of the family "nat" (common base: "nat.monoid")
    "A" uses "nat.monoid"⌂ defined in "Nat_A"
    "B" uses "nat.monoid"⌂ defined in "Nat_B"
You must define each common base in a theory that both "A" and "B" import
```

- 三个及以上 theory（首行与末行列出全部，三个及以上写成 `"A", "B" and "C"`，`both` 换成 `all`）：

```
Cannot merge theories "A", "B" and "C": they disagree on the monoid part of the family "int"
  "A" uses "int.group"⌂ defined in "A"
  "B" uses "int.ring"⌂ defined in "Ring_Base"
  "C" uses "int.monoid"⌂ defined in "C"
You must define "int.monoid" in a theory that "A", "B" and "C" all import, to serve as the common base
```

- 名字冲突，只有一处：

```
Cannot merge theories "A" and "B": they disagree on "sub.comm_monoid"
  "A" uses "sub.comm_monoid"⌂ defined in "A"
  "B" uses "sub.comm_monoid"⌂ defined in "B"
You must define "sub.comm_monoid" only once, in a theory that both "A" and "B" import
```

- view 上的冲突与名字冲突同时有：

```
Cannot merge theories "A" and "B": they disagree on 2 parts of families and 2 names
  the monoid part of the family "int" (common base: "int.monoid")
    "A" uses "int.group"⌂ defined in "A"
    "B" uses "int.ring"⌂ defined in "Ring_Base"
  the monoid part of the family "nat" (common base: "nat.monoid")
    "A" uses "nat.monoid"⌂ defined in "Nat_A"
    "B" uses "nat.monoid"⌂ defined in "Nat_B"
  "sub.comm_group"
    "A" uses "sub.comm_group"⌂ defined in "A"
    "B" uses "sub.comm_group"⌂ defined in "B"
  "sub.comm_monoid"
    "A" uses "sub.comm_monoid"⌂ defined in "A"
    "B" uses "sub.comm_monoid"⌂ defined in "B"
You must define each common base, and each name only once, in a theory that both "A" and "B" import
```

  - 个数为一时写 `1 part of a family`、`1 name`；多处 view 上的冲突都在同一个 family 时写 `2 parts of the family "int" and 1 name`；
    只有名字冲突、两个及以上时首行是 `they disagree on 2 names`，末行是 `You must define each name only once, in a theory that both "A" and "B" import`。

### 16.7 条件、类型与 `rewrites`

- `if` 子句起了 `of_concept` 或 D 里路径只有一个词的 field 的名字（7.5；`ambient`、`rewrites` 的同一句在 A 区、E 区文件）：

```
The name "of_concept" is reserved and cannot be used as the name of an assumption
```

- `rewrites` 的等式起了 D 里路径只有一个词的 field 的名字（`rewrites` 的同一句在 E 区文件）：

```
The name "carrier" is reserved and cannot be used as the name of a rewrite equation
```

- `if x: "类型"` 的类型不是 concept 的类型：

```
x: "nat set"⌂ is not a valid assumption. If you meant to declare a variable, write: for x :: "nat set"
```

- 类型是用户自己的类型缩写、展开后是某个 concept 的类型（句末是展开之后的类型）：

```
K: "'a cg"⌂ seems to refer to a concept, but no concept is named "cg". Please write the type name of the concept you mean, such as "'a group"
```

- `rewrites` 的一项不是"前提 ⟹ 左 = 右"的形状（8.2；报错，两种模式相同，发在那一项的位置上，第一个引号里是用户写的）：

```
The rewriting "∀x. dbl e x = x + x"⌂ must have the form "left = right" or "premises ⟹ left = right"
```

- 多余的 `rewrites` 等式（warning，每条一句，发在那条等式的位置上，引号里是用户写的等式）：

```
The rewriting "Units int.ring = Units int.monoid"⌂ is redundant and thus ignored
```

- `rewrites` 等式的前提是含 concept fact 的合取（flex mode 的 warning；strict mode 的报错把 `should not have` 换成 `cannot have`；查出不止一条时用复数）：

```
The rewriting "group K ∧ x ∈ carrier K ⟹ f (sub K) x = g x"⌂ should not have the concept fact "group K" inside a conjunction. Please write it as a premise of its own
```

```
The rewriting "group K ∧ concept (sub.monoid K H) ∧ x ∈ H ⟹ f (sub.group K H) x = g x"⌂ should not have the concept facts "group K" and "concept (sub.monoid K H)" inside a conjunction. Please write each as a premise of its own
```

- `rewrites` 等式与已有的改写冲突（8.2；报错，两种模式相同，发在那条等式的位置上；第一个引号里是用户写的等式，
  第二个引号里是左边与 selector Simpset 把它化成的项，写成等式；第二行说在左边的头上改写的第一步来自哪里）：

```
The rewriting "group.monoid zc = zadd"⌂ conflicts with the existing rewriting "group.monoid zc = zint"
The existing rewriting comes from "monoid = zint"⌂
```

  - 第二行按来源三种写法：
    - 这条声明里的子句：照写的样子印（16.1），`⌂` 指那条子句；短写的 `= t` 印成 `"others = t"`，`⌂` 指 `=` 后面的项（同 16.4）；
      给 component 值的子句同此（`The existing rewriting comes from "carrier = UNIV"⌂`）；
    - 别的实例的声明（family 里所接的成员、别的实例上 component 的值也是）：`The existing rewriting comes from the instance "int.group"⌂`，`⌂` 指那个实例的声明；
    - 一个 concept 的由 projection 的定义式读出的等式或 header 的 `where` 映射的 field 的等式（类型层照由 projection 的定义式读出的等式给下面的 view 记下的 source，它的等式也是，6.3）：
      `The existing rewriting comes from the concept "group_hom"⌂`，`⌂` 指那个 concept 的声明。

- `rewrites` 等式的左边是一个变量经 major chain 上的 projection 取出的 view（8.2；报错，两种模式相同，发在那条等式的位置上；第一个引号里是读等式时用户写的等式，
  证完之后查出的是 attribute 留下、存下的那条等式；`part` 前面是左边的类型的 owner concept 的名字；第一种写法末尾引号里是那个变量的类型）：

```
The rewriting "group.monoid K = base K"⌂ cannot have the monoid part of the variable "K" as its left side, since it would rewrite that of every "'a group"
Please state it as a simp lemma instead
```

  - view 底下是头上为变量的项时：

```
The rewriting "group.monoid (F a) = base a"⌂ cannot have the monoid part of "F a" as its left side, as "F" is a variable
Please state it as a simp lemma instead
```

- `rewrites` 等式上的 attribute 留下的不是等式（8.2；报错，证完之后，发在那条等式的位置上；第一个引号里是用户写的等式，第二个引号里是 attribute 留下的命题）。
  用户只写了一个 attribute 时（例：`[THEN in_singleton]`，`in_singleton` 是 `x = y ⟹ x ∈ {y}`）：

```
The attribute of the rewriting "vbase G = group.monoid G"⌂ turns it into "vbase G ∈ {group.monoid G}", which is not an equation
Please remove it
```

  - 写了两个以上时（例：`[symmetric, THEN in_singleton]`）：

```
The attributes of the rewriting "vbase G = group.monoid G"⌂ turn it into "group.monoid G ∈ {vbase G}", which is not an equation
Please remove the attribute that does so
```

### 16.8 instance context

```
global_interpretation cannot be used in the context of the instance "group.sub"
Please use interpretation instead, whose facts last until the end of this context, or write global_interpretation outside the context of the instance
```

```
sublocale cannot be used in the context of the instance "group.sub": an instance is not a locale
Please use interpretation instead, whose facts last until the end of this context
```

- `print_context` 的头一行（11.8）；下面的 fixes 与 assumes 照 Isabelle 的排法，不缩进，项照 D 区折回：

```
instance group.sub :: 'a group
fixes \<S> :: "'a group"
  and H :: "'a set"
assumes "concept (sub\<^bsub>\<S>\<^esub> H)"
```

- 别的几种的头一行：`instance zg :: int group`、`instance shifted :: int monoid`（`for k`）、`instance capped :: int monoid`（带条件）、
  `instance z.comm_group :: int comm_group`（family 里不定义常量的成员，structure term 是 `z.group`）。

## 17. 已接受的代价

1. 判断 `C \<S>` 推不推得出的结果随声明处 theory 的内容而定（7.4）：同一段声明在内容不同的 theory 里可以得到不同的 iff、intro rule 与 xOF 位置，两种都正确，定下之后不变。
2. 下游 theory 不能替整个实例改开关；事后把 `x.f` 加进用户的 simpset 不会让实例成为 import site，也不重做已有的副本（3.5、9.6，E 区文件第 15 节第 3 项）。
3. 导入不随 user-registered entailment 走，也不随 introduction rule about an arbitrary structure 走：
   D 的规则改写过的副本不会出现在只经这种规则才是 D 的实例上，要用时写 `of_concept` 或 `use_concept`（9.6；E 区文件）。
4. `rewrites` 等式存下时左边 head 常量的参数被化过：印出来的左边不是用户写的；同一个 family 的两个成员不能给 parent 的同一个常量两种不同的写法（9.4）。
6. 先写了深的成员，比它浅的成员就补不进这个 family（10.6）。
7. 给一个带条件的实例起别名而不假设那个条件时，实例的带名字的 view 成了一条可能更难证的目标（6.2）。
8. classical attribute 带来的几条后果（7.3）。
9. 后来的声明不重做早先 fact 的 activation：family 里不定义常量的成员的 fact 已在 theory 里时，它自己的 `rewrites` 碰不到已存下的东西；
   intro table 一侧由补全补上，E 区导入的 simp、intro、elim、dest、iff 副本不重做（9.8）。
10. family 里不定义常量的成员的 lookup chain 按声明时记下的"接在哪个成员上"算，不比较 structure term：
    成员写在 `a.P` 的不同类型上时，短名可能找到用不上的 lemma，用它时在证明里报错（11.5）。
11. 两边对参数说的 concept 不比较：新成员的条件推不出 `a.P` 对参数的条件时，用户要到证明里才看到一条证不出的目标（10.4）。
14. nested concept instance 的名字在定义常量之后、证明之前查（7.2）：一条声明另有错时先报那些，改好之后才报名字被拒绝；被拒绝时定义常量所做的工作白做。
    - 接受的理由：
      - 两种错各自在第一处停下，换先后只换哪一句先出现；
      - 白做的只是一条本来就失败的命令的机器时间；
      - 与 Isabelle 的 `definition` 同一个先后。
15. stage one 里关于别的 structure 的语句先搜索、证不出才拆（8.4），留下这几条：
    - 一条子目标只有深度记录已经关上的、安全的补出来的规则给得出，而那条规则的条件要留给用户时，照旧拆成公理
      （stage one 不算这种规则可用，那次搜索不留条件），虽然 stage two 留下那条条件本来也证得掉这条子目标。
      拆开不会让证得出的东西证不出：拆出的每一条都由原来的子目标推得出。
      出路：先把这条 fact 登记成 concept intro rule（`lemma [concept_intro]: …`，那条条件在 lemma 的证明里证）。
      - 自动导入在各类 import site 上都不因 `[concept_intro]` 本身登记副本，只有标了 `[concept_export]` 的 note 才可能带这条声明（E 区文件 4.3）。
        所以块里用 `[concept_intro]` 登记、没标 `[concept_export]` 的规则在实例上的那一份只由补全给出，同此。
    - 拆不拆看那次搜索在上限之内证不证得完，也看 simplifier 在 obligation 的上下文里关掉了什么：
      同一段声明在规则多少不同的 theory 里、或上限设得不同时，结果可以不同。
      证不出时不出 warning，也不说为什么；只在撞上 `concept_fact_goal_limit` 时发那句 warning（8.4）。
      想知道为什么没证掉，在 obligation 的证明里写 `have "…" by concept_fact`：那里有实例的条件与 `concept X`（不定义常量的成员是 `concept (a.P …)`），
      这个方法带条件搜索，关不掉的条件成为子目标。
      - 接受的理由：关条件的办法、上限都与 stage two、`concept_fact` 方法相同；一般的证不出每条打印一行只是噪音（Isabelle 的 simp 撞上深度上限也只在 trace 里说）；
        撞上 goal limit 多半是规则在绕圈，一次搜满上限，所以要说。
    - 时间：基准是只在 `D s` 有可用规则时才试顶上那一步、别处不搜索的做法。比它多做的，是下面几处各一次不留条件的搜索：
      没有可用规则、关于别的 structure 的每条子目标，不定义常量的成员的顶上目标，与 `D s` 没有可用规则时有同类型 source 的顶上那一步；
      每次受 `concept_fact_goal_limit` 限制；只在声明时花，不在之后的证明里。
      量过（各类声明各一条，与基准交替量三轮）：基准 3.1–15.0 ms，现在的做法 2.8–17.3 ms，每条声明两边的范围重叠。
    - 声明之前登记的规则、`[concept_import_simp]` 加的规则（8.4）可以让这条声明要证的子目标变少，甚至一条不剩：为较多子目标写的证明可能失败
      （如按编号指子目标、给已经没有的子目标写的 `show`、一条不剩时的 `by (auto …)`），要删掉多出来的几步；一条不剩时证明写 `.`（8.6）。
      这与在前面加一条 `[simp]` 规则使后面的 `apply simp` 失败是同一类事。
16. `rewrites` 等式上的 attribute 照 A 区文件 7.5 的规则在 proof obligation 的上下文里算（8.2）：
    - `[OF th]` 填等式自己的第一条前提，不是 `concept (c ?xs)`；`[rotated]`、`[unfolded …]`、`[simplified]` 碰不到 `concept (c ?xs)`；
    - `[of …]`、`[where …]` 不能给实例的参数代值，要在声明之后对存下的定理写；
    - 拒收这条等式的声明性 attribute 在 proof obligation 的上下文里报错，证完之后才报。
    - 接受的理由：
      - attribute 若在存下的定理上算，就会碰到前提 `concept (c ?xs)` 与化过的左边，参数里也读不到实例的参数与块的 `\<S>`；
      - 第二条只换了写的地方（`x.e[where n = 1]`）。
17. `context X` 里，带 concept 名的 `E.fact` 在 X 有这条 fact 的有名字的副本时指副本（11.5）：要 E 自己的那条，得写带 theory 名的名字。
    lemma 在 `concept_export` 里写了改动命题的 attribute 时，指那些 attribute 留下的那条（11.6）。
    以后给 E 的一条 lemma 加上 `[concept_export]` 或别的声明，使它在 X 上的副本有了名字，可能改变已写好的证明中 `E.fact` 的意思（E 区文件第 15 节第 34 项）。
    - 接受的理由：
      - 这是 lookup chain 逐个试前缀的规则本身，Isabelle 的上下文里 fact 遮蔽同名的全局 fact 也是这样；
      - 只看名字分不开这种情形与该指副本的情形（ring 的块里的 `add.assoc`）；
      - `thm`、`find_theorems`、Sledgehammer 在那里印出的名字都读得回来。
18. selector simproc 没有名字，`[[simproc del: …]]` 关不掉它；展开的 field 在用户的 simp 里收不回，`[simp del]` 不起作用（3.5）。
    只能用 `simp only:`（从清空的 simpset 起步、不带 simproc，`Pure/raw_simplifier.ML` 的 `clear_simpset`），或对写出的项用 `unfolding`、`subst`、`rule`；
    一个证明里也可以 `subst x.f[symmetric]` 折回。
19. 声明里有 `others = t` 与条件时，从 t 认出的 view 照条件之下的比较定，可以大到整个实例（6.1）：
    实例成了 t 的别名而 `others` 没写 `(transparent)` 时，用户的 simp 不在它上面改写，实例也不自动导入，出路是给 `others` 写 `(transparent)`；
    认出的是比实例浅的 view 时，它以下的 field 没有名字 `x.f`，用户写 t 的名字。
    - 接受的理由：这正是"那条子句直接写成 t 上读出的样子"的声明今天得到的处理；认 source 时不看条件，会让两种写法得到两种结果。
20. 一个 field 的两个值写得不同（写错了的在内）时不当场报错：用户看到的是一条等式目标，没有 field 的名字与子句的位置，也没有提示（第 5 节）
    【作者 2026-12-27 约 15:54 UTC「好」】。
    - 接受的理由：命令只生成 proof obligation；两个值都写在目标里；Isabelle 的 `function` 对重叠的等式也只交目标。
    - 要证几条相等随 selector Simpset 里的规则而定，与第 15 项末条同一类事。
21. 一条声明要不要写 `satisfies_concept_axioms`，看自动比较比不比得出相同（2.1）：前面多一条或少一条 `[concept_import_simp]` 规则，
    同一条声明就可能从两个命令变成一个，或者反过来，写好的证明要跟着改【作者 2026-12-27 约 16:35 UTC「签收代价1 2」】。
22. `concept_instance` 交出值相等之后，`satisfies_concept_axioms` 一直不写也没有人报错：实例停在只有常量、没有 concept fact 的状态（2.1），
    毛病到后面用这个实例时才露出来；本来写给公理的 `by auto` 证掉了意外冒出的相等时也是这样，`concept_instance` 结束时那一行提示是唯一的线索【同上】。

## 18. 还没有实现的部分

现在没有。值相等的 obligation 与 `satisfies_concept_axioms` 已实现（`contrib/concept` `5256cd0`）。

## 待定

现在没有。

## 已知、暂未签收的代价

现在没有。
