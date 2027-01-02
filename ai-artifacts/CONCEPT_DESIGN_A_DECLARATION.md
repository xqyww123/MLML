# concept：声明与块（A 区）设计

本文件只写 A 区现在的设计：`concept` 命令与它的 header、声明的生成物、名字的规则、`where` 的两边、concept 的块、名字与 lookup chain、块里的定理怎样存、
填 concept 前提的那一步、哪些东西做 concept、隐藏已有的 locale、对 Pure 的改动与给别的区的接口、用户可见的文案。
属于别的区的内容只留一句指路。

词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准；本文件自己用的词在第 0 节。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
已定而还没有实现的部分在文末"还没有实现的部分"一节。
维护：concept A1（隐藏 locale 的第 10 节：concept F）。

## 0. 用词

- concept：一元的结构定义，只有一个固定的变量 `\<S>`；它不是 locale，谓词由 `concept` 命令自己定义。
- concept fact：形如 `C t` 的命题，`C` 是某个 concept 的谓词。
- structure term：类型是某个 concept 的类型的项。
- parent：只指 major parent，即 header 里第一个不带名字的项。
- field：concept record 的字段：atomic 的、单个的，通常直接存着。header 里类型不是 concept 的带名字的 `+` 项是带名字的 field，也叫"普通的 field"。
- view：一个或多个 field 组合成的 concept record。header 里类型是某个 concept 的带名字的 `+` 项是一个 view；major parent 那一项给出 major view。
  结构自己也是它自己的一个 view：空路径上的那一个，不经 projection（作者 2026-12-27「算」）；refinement 的 major view 就是结构自己，没有 projection 取它。
  面向用户的文字里，header 里带名字的项（field 与 view）一律叫 `component`；面向用户的文字不说 view。
- projection：取出一个 field 或 view 的函数。major view 的 projection 是 `C.P`，view `q` 的 projection 是 `C.q`。面向用户的文字不说 projection。
- major chain：从一个 concept 沿 major parent 一路往上的那串 concept。
- composite name：major chain 上两个及以上 projection 连成的 abbreviation，名字是最外层 projection 的，如 `group.semigroup`。
- refinement：不拥有自己的类型、与 major parent 共用类型的 concept。
- parent 边：major parent，以及形如 `D u` 的 header 假设，其中 `u` 是 `\<S>` 外面套着零个或多个 major chain 上的 projection（2.3）。
- `concept_entailment`：声明 concept 时写下的、定义给出的 entailment 的表（B 区文件）。
- 祖先、后代：沿 parent 边算，major chain 是其中的一条路；只沿 major chain 时写明"major chain 上的"。
- 块：`concept C … begin … end`，以及之后的 `context C begin … end` 与 `(in C)`。
- 层：块里 local theory 的各层 context；块最底下是第 1 层。
- global form：theory 里存的定理的样子，`C ?\<S> ⟹ P ?\<S>`，没有 hyps。
- local form：`\<S>` 固定、开头的 concept 前提已消掉的样子，`P \<S>`。
- lookup chain：feature `default_fact_qualifiers` 的机制：上下文带着一串前缀，短名依次在这些前缀下找。它管 fact 的短名，也管 bundle、attribute、method 的短名。
- term binding：`?x = "t"` 这样给 schematic 变量 `?x` 定下的项，Isar 的 `let`、`(is …)` 绑的就是它；header 里由 `+ abbrevs` 与 `assumes` 子句的 `where` 写（2.5）。
  与 `abbreviation` 定义的常量无关。
- activation、导入、名字是三个各自独立的机制。本文件管名字（lookup chain）；activation 在 B 区文件，导入在 E 区文件。

## 1. `concept` 命令的语法

### 1.1 形状

```
concept [(no_type_reuse)] ('a, 'b) C = "'a P"
  + q: "'b Q" where p = t  r = u
  + x :: T + y :: U (infixl "⊕" 65)
  + abbrevs ?u = "…" and ?v = "…"
  + assumes ax [simp]: "…" and cm: "comm_monoid \<S>" for z where ?w = "…"
  [begin]
```

- 关键字的种类是 `thy_decl_block`，只能写在 theory 层；`begin` 可有可无，写了就进入这个 concept 的块。
- 类型参数照 `record` 的写法：可以带 sort，可以一个都没有，全部明写。
- 项与项之间用 `+`；`assumes`、`abbrevs` 前面的 `+` 必须写。
- `begin` 前不收 `opening`。

### 1.2 `+` 项

- 第一项可以是一个不带名字的类型，那就是 major parent。
- 其余每一项都是 `name (":" | "::") Type [mixfix] [where …]`；`:` 与 `::` 同义。
- 冒号右边一律按类型读，按用户写出的最外层的类型构造子认，不展开类型缩写：
  - 它是某个 concept 的类型构造子（`'a group`、`nat monoid`、`'a comm_group`）：这一项是 view，后面可以跟 `where`。
  - 不是（`'a set`、`'a ⇒ 'a`、`'a group list`，以及用户自己的 `type_synonym`）：这一项是普通的 field，后面可以跟 mixfix。
  - 例：`"'a comm_group"` 说的是 `comm_group`，不是 `group`，尽管两者展开之后是同一个类型。
- `+` 项的类型里，块里声明的类型写长名（`monoid.tr`）：块外不给类型短名（D 区文件第 10 节）。
- parent 写类型，带类型参数，参数可以代入（`"nat monoid"`、`"'a list monoid"`）；sort 由类型层检查。
- major parent 处写了不是 concept 的类型的类型（含用户的 `type_synonym`）报错（12.3）。
- 第一项就带名字时，这个 concept 没有 major parent。
- 只有 major parent 不带名字。"本结构还满足另一个 concept"用 `assumes` 写（2.3）。
- 只有一个 major parent、别的都没有的 header 合法：`concept 'a C = "'a group"` 得到 `C_def: C ?\<S> ≡ group ?\<S>` 与 parent rule `C.group`；
  不写 `(no_type_reuse)` 时它是 refinement。
- 没有 `fixes` 关键字。
- 不提供给继承来的 field 与 view 改名的写法；要别的符号就在块里写 `notation`，标识符仍是原来的 field 或 view 的名字。
- view 不收 mixfix。
- 普通的 field 后面写了 `where`、view 后面写了 mixfix：读完类型才看得出，读完后报 Bad syntax（12.1），`⌂` 指那个 `where` 或那个 mixfix。
- `+` 项的 mixfix 的位置上写了 `(structure)`：不论这一项是哪一种，都报 Bad syntax（12.1），`⌂` 指那个 `(structure)`。
- `\<S>` 是 field 与 view 的保留名（12.12）。

### 1.3 `where`

- 本节与第 6 节说的是 view 的 `where`；`assumes` 子句末尾的 `where` 写 term binding（1.4、2.5）。
- 只能跟在带名字的 view 后面。
- `where` 比 `+` 结合得紧：`ord: "'a order" where carrier = carrier` 是一个整体。
- 各条之间只用空格分隔；每条是"路径 `=` 一个项"；不加引号的项只能是单个词。
- header 里 `where` 的列表遇到 `+`、`begin` 或命令结束为止（`assumes` 之前必须先有 `+`）。
- 路径的每一段是标识符。左边与右边的意思见第 6 节。

### 1.4 `assumes`

- `assumes` 子句写在 field 与 view 之后，可以与 `+ abbrevs`（2.5）任意交错；各条用 `and` 连；attribute 照 locale 的写法。
- 每条假设都必须有名字；没有名字报 Bad syntax。所以不能写 `assumes [simp]: "…"`。
- 一个名字下可以写几个命题：`assumes ax: "A" "B"`。
  - `A`、`B` 各是谓词定义里的一个合取，按书写的先后。
  - fact `C.ax` 是两条定理（各自的 global form）；`ax` 的 attribute 作用在这两条上。
- header 可以有几个 `assumes` 子句，每个子句以 `+ assumes` 开头，末尾可以写自己的 `for`：`+ assumes a: "P x" and b: "Q x" for x :: 'a`，
  这个子句各条命题里的 `x` 是同一个变量、同一个类型。`for` 可写可不写（没声明的变量怎样读见 2.2）。
  - `for` 只写在一个 `assumes` 子句的末尾；`for` 之前的 `and` 连假设，之后的 `and` 连变量，照 Isar 的 `assume … for`。
  - 子句最后还可以写 `where ?u = "…" and ?v = "…"`，在 `for` 之后（可以没有 `for`），管整个子句；`where` 之后的 `and` 连 term binding（2.5）。
  - `for` 照 Isabelle 的写法收变量（几个名字共一个类型、类型、mixfix）。
    header 的 `for` 变量上不能写 `(structure)`（文末代价 8），mixfix 里不能写 `\<index>`（D 区 2.11、12.4）。
    固定变量之前，经 `For_Variables` 调 D 区的这两道检查；写了 `(structure)`、类型是 concept 时，报错里说的是 `for`。
    别处的 `for` 能否写 `(structure)`、怎样报错，见 D 区 4.6、12.4。
  - `for` 变量在自己的子句里遮住同名的名字（field、view、`\<S>`），与 `⋀` 相同；
    只遮住这个名字，不碰 structure 带来的符号。【未签】
    header 假设上的 attribute 里 `[of t for z]` 的 `z` 不同：仍不能与 field、view 同名（文末代价 5）。
  - 一个子句的各条命题一起做一次类型检查（2.2）。
- `(is …)`：语法上照 locale 收，写了报 stock 的 `Illegal term bindings in context element`，与 locale、class 的声明相同。
  header 里不让它起作用：每条假设各自封闭之后存成 global form，读 header 的上下文随后丢掉，绑出来的项没有可以用的地方。【未签】
  要为后面的命题简写一个项，写 term binding（2.5）。
- 可以把一个 structure term 直接写成命题：`assumes sub: "group.sub \<S> H"` 读作 `group (group.sub \<S> H)`（D 区的读法）。

### 1.5 选项 `(no_type_reuse)`

- 紧跟命令名，写在类型参数之前，照 `typedef (overloaded)` 的写法：`concept (no_type_reuse) 'a topology = "'a set carrier_struct" + assumes …`。
- 有 major parent、没有新 field 的 concept 写了它，就拥有自己的类型；凡对拥有类型的 concept 的规定全部适用，不另设规定；它不是 refinement。
- 写在本来就拥有类型的 concept 上：接受，不起作用，不出声。不写时一切照旧。
- 它不给继承来的 field 与 view 改名：要自己的名字，就给它自己的 field 或 view。
- 括号里读一个名字再与 `no_type_reuse` 比较，不把它设成关键字；写了别的词报 concept 命令的 Bad syntax，没有新文案。
- 后果：major parent 的一个结构不能直接当它的结构用，要经 `concept_instance` 声明一个实例（例如写 `carrier_struct = t` 的实例）；反方向不受影响。

### 1.6 Bad syntax

- concept 命令自己的语法出的错一律报 Bad syntax，并给出正确写法的例子（12.1）：
  `=`、项与项之间的 `+`、名字后面的 `:` 与 `::`、`where` 与它的各条、`assumes` 与 `and`、假设的名字、
  `for` 的位置（只在一个 `assumes` 子句的末尾）、子句之间的 `+ assumes`、`abbrevs` 与子句的 `where` 和它们的各条。`and` 之后少了名字的假设也是。
- Isabelle 自己的子语法内部出的错，保留 Isabelle 自己的报错：mixfix、类型参数里的 sort、attribute 的参数、`(is …)`、
  `for` 之后的变量表（其中的 `and`、`::` 与 mixfix 在内）。【未签】
- `⌂` 指向读不下去的那个最小结构的第一个词，或能读的部分结束之后的那个词。例：无名的 `assumes "x = x"`，`⌂` 指向那个命题。

## 2. 读 header

### 2.1 次序与固定的名字

- 类型层先按 `+` 项造出类型，同时登记好类型的拥有者与 major view 的 projection。
- 然后把 field、view 的名字与 `\<S>` 固定成变量，读 `assumes` 与 `where` 的右边。
- header 处理结束时，这些变量导出成 `\<S>` 的成分。继承来的 field 与 view 不固定，读成经 major chain 上的 projection 读出的项（下一条）：群的 `carrier` 是 `monoid.carrier (group.monoid \<S>)`。
- header 里一个名字读成什么，以新 concept 的 static notation table 为准（读 header 用的表就是这个 concept 定义完之后的表）：
  - 固定成变量的是 `\<S>`、这个 concept 自己的 field 与 view 的名字
    （读第 i 个 view 的 `where` 时，表里有写在它前面的那些 view 带来的符号；这些名字本身仍是固定的变量，
    读完之后写在前面的那些才代换成 `\<S>` 的这些 view，写第 i 个或其后的名字报"循环引用"（12.11）、"尚未定义"（12.9）那两句）；
  - 不经表读、是没有固定的自由变量、由 A 区封闭成 `⋀` 的：不在 overloaded name table 里的名字，以及在 overloaded name table 里、而这个 concept 的表与这条命题里的 mark 都不提供的名字（D 区文件第 6 节）；
  - 继承来的名字不固定，经表读成它在表里的那个项：没有被盖住时就是继承来的 field 或 view 经 projection 读出的项，与把它固定成变量再导出的结果相同；
    被盖住时读成盖住它的那个，要用原来的 field 或 view 就写长名（如 `monoid.carrier \<S>`）；
  - major parent 与一条说 `\<S>` 的 header 假设在同一个名字下带来不同的常量时，这个名字在表里是歧义的，用到时报（D 区文件）。
  - 例：`ordered_group` 的块里定义过常量 `carrier` 之后，`concept 'a og2 = "'a ordered_group" + assumes a: "𝟭 ∈ carrier"` 里的 `carrier` 经表读成那个常量，
    不是继承来的 field。
- header 里不带下标的符号与名字怎样读、哪些 header 假设给 notation，在 D 区文件；只有整条就是 `C K` 的 header 假设给 notation。

### 2.2 假设怎样读

- 没有固定、也没有用 `for` 声明的自由变量全称封闭：每个命题各自 parse、各自封闭（按第一次出现的先后，最先的在最外），然后做类型检查。
  - 所以两个命题里同名的、没有声明的自由变量各自定类型；locale 里是一起推断的。要同一个类型就写 `for`（1.4）。
- `_` 当作不起名的全称变量。
- 各项的类型（major parent 与各个带名字的项）一起读一次：写在一个类型里的 sort 对别的类型同样成立。
- header 的项（`assumes` 的命题、`where` 的右边）里的类型照块外读：块里声明的类型写长名（D 区文件第 10 节）。
- 写在一条命题里面的 mark 只管这一条命题，同一个假设名下别的命题不受它影响；
  写在 view 的一条 `where` 的右边里面的 mark 只管这个值（mark 的规则在 D 区文件；子句的 `where` 见 2.5）。【未签：代价见 D 区文件】
- 一个 `assumes` 子句的各条命题一起做一次类型检查，view 的每个 `where` 的右边各查各的：
  子句的 `for` 变量在检查时固定，检查之后在每条命题里各自封闭；没有声明的变量在检查之前各自封闭，所以对它们推出的类型与逐条查相同。
  - 检查一个子句用的上下文带着 Pure 的标志 `Proof_Context.separate_statements`（一起检查的各个项各是一条语句；`inductive`、`fun` 等命令的各个 clause 也用它，D 区文件 4.8），
    D 区的检查据此把子句里的每条命题当作单独检查时的样子；子句里共用的只有类型推断与 placeholder（连同对它们的决定）。
  - 同一个子句里共用的 `for` 变量只有一个类型，所以一条命题的读法（包括它的 mark 带来的读法）可以经这个类型改变同一子句里别的命题的读法；
    mark 本身不进别的命题（与 `lemma … for x` 相同；D 区文件第 6 节）。【未签】
- 假设里写了正在声明的 concept 自己的名字时报错（12.21），否则它会被悄悄封闭成一个变量。
- 一条假设是合取、某个合取支整个是 concept 谓词作用到一个 structure term 时，flex mode 下印 warning，strict mode 下报错，提示单独写成一条假设（文案在 D 区文件 12.3）。
  在 parse 之后、检查之前判，看的是照写出来的形状：经 abbreviation 写出的 concept fact 写在合取里面，不报。
- 所有子句先各自 parse、封闭，D 区的钩子随后读一次全部假设（交回同样形状的假设与读的上下文），之后再一个子句一个子句地检查；
  header 假设上的 attribute 的参数、A 区关于 header 假设的报错，都在这个交回的上下文里读、印。
- 不是 concept 的类型参数的类型变量，在定义谓词之前报出：
  - 用户明写的（`∀f :: 'b ⇒ 'b. …`）：报类型层的 `Extra type variable …` 一句（12.21）。
  - 类型推断留下的（`fin: "finite UNIV"`）：`⌂` 指假设的名字，点出该标类型的项（12.21）。
- `\<S>` 用在不对的类型上，得到 Isabelle 自己的 `Type unification failed`；写的 concept 不在 major chain 上时同样（如在不是有序结构的 concept 里写 `order \<S>`）。
- 用在 major chain 上祖先的 concept 的位置上不算错：`comm_monoid \<S>` 在环的 header 里读作 `comm_monoid (ring.monoid \<S>)`，projection 由读入时的那一步补上（D 区文件）。
- 写不成 HOL 公式的命题（`PROP P`、`OFCLASS(…)`）报错（12.21）。
- schematic 变量报 Isabelle 自己的 `Unbound schematic variable`。不提 `\<S>`、也不提任何 field 或 view 的命题照收。
- 假设的名字：
  - 与系统造的规则同名（parent rule、view 的规则），或在拥有类型的 concept 里叫 `equality`：报 12.14。
  - 两条假设重名：报 12.20。
  - 叫 `item_rules`：报 12.17。
  - 普通的 field 的名字、concept 自己的名字、`intro`、`axioms`、`C_axiom` 不拦。

### 2.3 parent 边

- header 里的一条合取 `D u` 是 parent 边，当且仅当 `D` 是一个 concept（不是谓词 `concept`），`u` 是 `\<S>` 外面套着零个或多个 major chain 上的 projection。
- 别的形状都是普通的假设：`D \<S> ∧ P`；说 view 的 `D (C.q \<S>)`；`group (group.sub \<S> H)`。
- "本结构还满足另一个 concept"这样写：`concept 'a cring = "'a ring" + assumes cm: "comm_monoid \<S>"`。
  - 它只是一条假设：不定义常量，没有新的 projection，声明时不做副本、不开 import site。
  - comm_monoid 由此进 cring 的 lookup chain（7.4），它的短名在 cring 的块里可用，它的规则随 cring 的每次导入一起导入（E 区文件）。
  - `\<S>` 是环，`comm_monoid` 说的是幺半群，所以它读作 `comm_monoid (ring.monoid \<S>)`，生成 `cring.cm: cring ?S ⟹ comm_monoid (ring.monoid ?S)`。
- `u` 就是 `\<S>` 时（`D` 与本 concept 同一个类型），这条边是 `concept_entailment` 里的一条 entailment。
- `u` 套着 projection 时，它的蕴含作为一条规则放进 intro table，记在 projection 的常量名下（B 区文件）。
  concept 除这条之外还有别的假设时，这条规则标作不安全；安全标记的其余规则在 B 区文件。
- 同一个 `D` 已经是祖先、或同一条边用两个名字各写一次，都接受、不出声；各有自己的合取与 global form；要用"第一条"的地方取书写在先的。
- 这条边的 fact 被 attribute 改写过时（如 `[simplified]`），登记的蕴含用改写之前的定理。
- 对照：`cm: "'a comm_monoid" where monoid = \<S>` 是一个 view，有 projection `cring.cm`，声明时自动导入（E 区文件）。
  comm_monoid 的 lemma 因此在 `cring.cm \<S>` 上复制一份，去重认不出；这是已接受的。

### 2.4 说别的结构的 header 假设

- 每条 header 假设在声明时都走 assumption destruction，用当时看得见的普通的 extraction rule（`mp`、`bspec` 在内）。
  向前用的规则、introduction rule about an arbitrary structure 与 user-registered entailment 在这里不作用（B 区文件）。
- 走到的 concept fact 进这个 concept 的 activation list；拆不动的丢掉。
- activation list 怎样用、怎样登记成 item rule，在 B 区文件。
- 例：`ordered_group` 有 view `ord: "'a order"`，header 再写 `assumes tot: "total_order ord"`，读作 `total_order (ordered_group.ord \<S>)`。
  - 它不是 parent 边。
  - global form 是 `ordered_group.tot: ordered_group ?S ⟹ total_order (ordered_group.ord ?S)`。
  - 这条 concept fact 进 activation list。

### 2.5 term binding：`+ abbrevs` 与子句的 `where`

- `+ abbrevs ?x = "t" and ?y = "u"` 写在 field 与 view 之后，与 `+ assumes` 子句任意交错，可以没有 `assumes`；field 与 view 的类型、view 的 `where` 里用不到 term binding。
- 同一个 `abbrevs` 里用 `and` 连的各条同时绑定，右边互相看不见。
  一个右边里的 mark 不管同组别的右边：Pure 的 `Expression.finish_elems` 检查一组时带着 `Proof_Context.separate_statements`（2.2）。
- 右边在 header 的上下文里单独检查一次：没有绑定的 `?q`、类型不对、右边多出的自由变量都报错，用 Isabelle 原有的句子
  （`Unbound schematic variable: ?q`、`Extra variable on rhs: "j"`）。
- 作用到写在它之后的 header（命题与 attribute 的参数）、这个 concept 的块（声明时的块、重开的块、`(in C)`、它的实例的 instance context）与子 concept；
  没有 `begin` 也存下。
  - 带名字的 view、导入、user-registered entailment 不带 term binding：`concept u = data: d` 的块里没有 `d` 的。
  - 子句的 `for` 变量不出这个子句：`+ assumes a: "x = p" for x + abbrevs ?y = x` 报 `Extra variable on rhs: "x"`。
- 同名时：
  - header 开头看得见 major parent 的 term binding（经 projection 换到 `\<S>` 上）；之后按书写的先后，自己的 `+ abbrevs` 盖住写在前面的。
  - 是 parent 边的假设（2.3）在 header 里还不是 parent 边，它的 concept 的 term binding 在 header 里看不见。
  - 块里读到的 `?x` 与 header 末尾相同。查的次序：自己的（每个名字取最后一条），major parent 的块里的，
    各条是 parent 边的假设的 concept 的块里的（按假设的先后）；取第一个找到的。所以这些假设只补上还没有的名字，不改已有的。
  - 例：`concept e0 = f :: bool + abbrevs ?e = f`，`concept e1 = e0 + abbrevs ?e = "True"`，`concept e2 = e0 + assumes s: "e1 \<S>"`：
    `e2` 的 header 与块里 `?e` 都是 `f`。要 `e1` 的，写 `concept e2 = e1 + …`，或自己再写 `+ abbrevs ?e = "True"`。
  - 理由：与 locale 相同，块里看到的就是 header 末尾的；普通的名字在子 concept 里不能重新定义，term binding 可以，所以不照搬 lookup chain（7.4）的次序。
  - 实例的 instance context 里是实例的 concept 的 term binding，换到实例上；块里声明的实例（7.8）的 instance context 里，实例的盖住它所在的 concept 的。
- 子句的 `where`（1.4），如 `+ assumes a: "…" and b: "…" for x y where ?u = "…" and ?v = "…"`：
  - 右边就是 `?u` 在这个子句各条命题里代表的文字，像直接写在那里一样读：
    能用这个子句的 `for` 变量、写在前面的 `+ abbrevs` 与 major parent 的 term binding、命题里的 mark 带来的名字与记号；右边自己也可以写 mark，与写在命题里相同。
  - 同一个 `where` 的各条互相看不见；与 header 的同名时，在这个子句里盖住 header 的。
  - 不另做检查：右边只随用到它的命题一起检查。
    没有声明的变量随命题一起封闭（2.2），也在 `declare'` 交回的 `undeclared` 里（11.2）；
    没有命题用到的只 parse、不检查（语法错误与 `_` 仍报）。这一点与 `lemma` 的 `abbrevs` 不同：那里没用到的也检查。
  - 别处都看不到：不进 attribute 的参数，不进后面的子句、块与子 concept。
  - 已知的限制：只有知道 `?x` 的类型才能消除歧义的记号报 `Ambiguous input`，与 `lemma` 的 `abbrevs` 相同。

## 3. 类型

### 3.1 拥有类型的 concept 与 refinement

- 拥有自己的类型的 concept：存新 field 的、没有 major parent 的、写了 `(no_type_reuse)` 的。
  - 它的类型由类型层做一次 `typedef` 得到；类型构造子的名字就是 concept 的名字，类型参数就是声明的那些：`'a group`、`('a,'b) group_hom`。
  - 写在哪里意思都一样：`lemma fixes G :: "'a group"` 说的是所有的群。
- refinement：有 major parent、没有新 field、没写 `(no_type_reuse)`。
  - 它沿用 major parent 的类型，名字是那个类型的 type abbreviation：`'a comm_group` 就是 `'a group`。
  - 以代入了类型的 concept 作 major parent、不加 field 的（`natm = "nat monoid" + assumes …`）同样是 refinement。
- 类型照本名打印，没有打印规则；refinement 的名字打印成展开之后的类型（`'a comm_group` 印成 `'a group`，`natm` 印成 `nat monoid`）。
- 拥有类型、有 major parent 的 concept 有 major view 的 projection `C.P`，名字用 parent 的名字：`ordered_group.group :: 'a ordered_group ⇒ 'a group`。
  - 它在 header 里没有名字，所以没有短名，不是 dot 写法的 field；它的名字不作前缀：major parent 的名字（field、view、块里的 definition、nested concept instance）
    不加前缀地继承下来（view 的名字则作前缀，7.4）。
  - 读入时自动补上，打印时隐藏（D 区文件）。
  - 它不是 import site。
- major parent 及其整条链的 lemma 经 projection 用在 `\<S>` 上：`monoid ?S ⟹ …` 用在群 `G` 上，代入 `?S := group.monoid G`，不复制。
- 把一个群当幺半群用写 `group.monoid G`；major chain 上更远的一层写 composite name，如 `group.semigroup G`。这是那个 view 唯一的写法，它没有短名。
- 带名字的 field 的 projection 是常量 `C.f`，qualifier 是必选的。
  - 祖先的 field 与 view 只经 projection 到达，项是 `monoid.carrier (group.monoid G)`；用户写的 `monoid.carrier G` 由读入时的那一步补上 projection（D 区文件）。
  - dot 写法现在不启用；启用时怎样登记在 D 区文件。
- concept 这一层不为类型里的 `_` 加任何规则；用户在类型里明写的 `_` 是 Isabelle 原来的行为。
- concept 的设计里不做取巧的检查；这类检查放在 TAT 的接口层。
- concept 不能以 stock 的 locale 作 parent；反过来 locale 也不能以 concept 作 parent、不能导入 concept；
  也不提供把已有的 locale 转换成 concept 的命令（公共文件 5.6）。

### 3.2 view 与它的 projection

- view `q: "'a Q"` 一律经 projection `C.q` 访问；不写 `where` 是"一个 field 都没被映射"的特例。
- 映射可以任意深；映射是定义式的等同，不存拷贝。
- 共用也可以用 `assumes` 的等式表达（存拷贝），由写 concept 的人选；等式的方向的惯例：限定名一侧写左边，主结构一侧写右边，这样 simp 总是往主结构归一。
- notation table 里有 `q ↦ C.q \<S>`；`Q` 的名字不进表，`Q` 的 field 与 view 写成普通的常量作用在 view 上，如 `order.le (ordered_group.ord \<S>)`。
- 类型怎样铺开、projection 怎样定义、由 projection 的定义式读出的等式与映射的 field 的等式由谁给出，在类型层文件；同态一类的层级怎样搭也在那里。

### 3.3 hidden field 与 type class `concept`

- 每个结构有一个 hidden field，类型是 `bool`；读它的是谓词 `concept`（类型层文件）。
- 每个谓词都要求 `concept S`：
  - 没有 major parent 的，谓词以 `concept S` 开头；
  - 有 major parent 的，经 major parent 的那条合取要求它（拥有类型的是 `P (C.P S)`，refinement 是 `P S`）。
- 判断一个类型是不是 concept 的类型，看它是不是 sort `concept`；对一切 concept 的类型说话的 lemma 写 `'s::concept`。
- `concept` 不是 dot 写法的 field，不是 static notation table 里的名字；不能以 `concept` 为目标定义实例。
- 结论为 `concept X` 的 lemma，除 4.3 的 `C.q.concept` 之外，不给用户绑；要时由 `concept_fact` 推出。
- `concept` 同时是命令的关键字与 class 的名字；外层语法里要这个 class 名的地方加引号（`instantiation … :: (type) "concept"`）。

### 3.4 封掉的东西

- typedef 的 `Abs`、`Rep` 与它的 fact、每个 concept 的 constructor、`concept` 在每个类型上的定义式，都解析不到；
  不生成 update、make、fields、extend、cases、induct、split；没有 `(| … |)` 一类 notation（细节在类型层文件）。
- 值只有两个来历：`concept_instance` 定义的常量（及其应用）与 projection 取出的 view。
- 没有用到的类型参数拒绝。
- quickcheck 对 concept 类型的变量不可用（目标里有这样的变量时报 `No type arity … :: full_exhaustive`）；nitpick 正常。

## 4. 声明的生成物

以 `concept 'a ordered_group = "'a group" + ord: "'a order" where carrier = carrier + assumes mono: …` 为例。

### 4.1 谓词与 `C_def`

- concept 命令自己定义谓词，不经 locale，不登记进 locale 的表：
  `ordered_group S ≡ group (ordered_group.group S) ∧ order (ordered_group.ord S) ∧ ⟨mono⟩`
- major parent（有的话）、每个带名字的 view、每条假设各是一个合取，按 header 的顺序，右嵌套。
- 每条假设先化成 HOL 的公式：`⋀`、`⟹` 写成 `∀`、`⟶`。
- major parent 的合取写在 `S` 的 major view 上；refinement 的那一条直接说 `S`（`comm_group S ≡ group S ∧ …`）；
  没有 major parent 的以 `concept S` 开头（`monoid S ≡ concept S ∧ …`）。
- 常量与 `C_def` 一有，谓词就登记进 Pure 的 concept 谓词表（structure `Concept`，INDEX 5.1），早于 header 假设的任何 attribute 执行、早于 header 假设存下；
  所以这条声明存下的每条规则里，`C ?S` 从一开始就是 concept 前提。
  B 10 在登记时就定下规则的 key，理由是更早的规则提不到这个谓词；header 的规则在声明中途登记，这个理由靠的正是这个先后。
  【Fable agent 受作者委托定，2026-12-23：`concept_A_registration_2026-12-23/decision_fable_2.md`；先前的决定见 `concept_simplicity_audit_2026-12-22/registration_r1/decision_fable.md`】
- concept 唯一的定义性的 fact 是 `C_def`。
  - 不在裸名上绑 iff，不绑 `C.intro`，不绑 `C.axioms`。
  - intro 方向的那条定理只给 construction 的表作来历，不起名。
  - 用户要 intro 方向时写 `C_def[xOF …]`，或 `unfolding C_def`。
- `print_locales` 里看不到 concept。
- `interpretation`、`interpret`、`global_interpretation`、`sublocale` 以 concept 为目标时，得到 stock 的 `Undefined locale`；有同名的可见的 locale 时作用在那个 locale 上。

### 4.2 parent rule、view 的规则、parent 边的规则

- 从谓词定义的合取拆出的普通的引理，不挂 attribute：
  - parent rule：`ordered_group.group: ordered_group ?S ⟹ group (ordered_group.group ?S)`，名字是 `C.⟨parent 的 concept 名⟩`。
  - view `ord` 的规则：`ordered_group.ord: ordered_group ?S ⟹ order (ordered_group.ord ?S)`，名字是 `C.q`。
  - parent 边的假设给出的规则，名字就是那条假设的名字（`cring.cm`）。
- 这些规则与同名的常量（projection）在两个名字空间里，不冲突。
- 这些名字与块里的 lemma、header 假设、nested concept instance 的裸名 fact 同在 `C.` 名字空间里。
- 在搜索里，view 的规则与拥有类型的 concept 的 parent rule 都记在 projection 的常量名下，是系统加的安全的规则；
  refinement 的 parent rule 说的是结构自己，是 `concept_entailment` 里的一条 entailment（2.3，B 区文件）。
- 每个 concept 在 `concept_entailment` 里有通往谓词 `concept` 的一行 `C ?S ⟹ concept ?S`：没有 major parent 的 concept 的这一行就是它的 `concept S` 那条合取，别的 concept 的经 major parent 得到。
  这一行都不起名，也不进 intro table；`concept t` 由 `concept_fact` 推出，xOF 与 `of_concept` 填 `concept (…)` 前提时沿它走（第 8 节）。
  4.3 的"都有名字"说的是声明时登记进 intro table 的规则，不含这一行。【未签】
- 保留名 `ambient` 不借来给 parent rule 用。
- concept fact 进入一个上下文时，assumption destruction 不把祖先的 fact 逐条拆出来；祖先的 fact 由 `concept_fact` 按需推出：
  同一个类型里沿 `concept_entailment`，跨类型沿 projection 的规则，每过一个 projection 一步。

### 4.3 系统登记进 intro table 的规则都有名字

- 除 4.2 的几种之外：
  - 每个 view `q` 的 `concept (C.q ?S)` 叫 `C.q.concept`（`ring.add.concept`，块里写 `add.concept`），一个 view 一条定理。
  - item rule 与某条 header 假设陈述相同的，仍叫 `C.a`；其余照 activation list 的次序合成一个 fact `C.item_rules`，没有就不绑（B 区文件）。
  - `item_rules` 在每个 concept 里都是保留名，不论这个 fact 有没有绑（12.17）。
- 派生出来的规则（补强、activation、补全的）与导入的副本不记名字。
- 用户自己的 `[concept_intro]` 规则可以没有名字。

### 4.4 `C.equality`

- 每个拥有类型的 concept 绑一次：`C x ⟹ C y ⟹ x.f = y.f ⟹ … ⟹ x.q = y.q ⟹ … ⟹ x = y`。
  - 前提逐个列 major chain 上每个带名字的 field、每个带名字的 view 整体（view 的匿名的 field 由此包含进来）。
  - hidden field 不在其中，由 `C x`、`C y` 保证两边都为真；没有 `more`。
- 挂 `[intro?]`。
- refinement 用 parent 那条：比较两个交换群用 `group.equality`。
- 例（打印的样子；field 里的 major chain 上的 projection 打印时隐藏）：
  ```
  ordered_group.equality:
    ordered_group x ⟹ ordered_group y ⟹
    monoid.carrier x = monoid.carrier y ⟹ monoid.mult x = monoid.mult y ⟹ monoid.one x = monoid.one y ⟹
    group.inv x = group.inv y ⟹ ordered_group.ord x = ordered_group.ord y ⟹ x = y
  ```

### 4.5 header 假设的 global form 与 `≡ True` 规则

- global form 是用户写的命题原样、前面加前提 `C ?\<S>`，不做 rulify：写成 `∀x. P x ⟶ Q x` 的仍是这个样子。
- header 假设上的 attribute，与块里的 lemma（7.5）、locale 的 `assumes` 同一个做法【未签：代价见文末】：
  - 先在照写出来的那条假设上执行一次：结构 `\<S>` 是固定的变量，`C \<S>` 是上下文里的假设，不是前提。
    改写定理的 attribute（`OF`、`of`、`where`、`THEN`、`rotated`、`unfolded`、`simplified`、`symmetric`…）只在这里生效，
    所以 `OF` 填的、`of` 与 `where` 数的是假设自己的前提与变量，碰不到 `C ?\<S>`、结构与类型参数。
  - 参数在读 header 正文的那个上下文里读：field 或 view 的短名指这个 field 或 view，`\<S>` 指这个结构，长名照旧；header 不认得的名字照旧是自由变量。
  - 执行完，每条定理与它留下的 attribute 的参数经同一个导出离开这个上下文（参数里的 fact 照 7.5 的"已有的 fact"的规则）：`\<S>` 成 `?\<S>`，`C ?\<S>` 成第一个前提，变量从 0 编号，
    每条定理带它那条假设的名字与序号。各合取的规则（4.2）也由这同一个导出得到，所以没有改写定理的 attribute 的假设，存下的就是它那条合取的规则。
  - 声明性的 attribute（`simp`、`trans`、`cong`、`intro`…）作用在存下的 global form 上。
  - 存下时由 concept 前提算出的东西，与块里同一条 lemma 相同（B 10；谓词已在 Pure 的表里，4.1）：
    - `elim`、`dest`（连同 `!`、`?`）与 `sym` 生成的 `elim?`：主前提是第一个不是 concept 前提的前提，`C ?S` 留作 subgoal；
    - `consumes n`：存下的数连前面的 `C ?S` 一起算（7.5），`consumes 1` 存 2，`consumes 0` 存 1；
    - `cases pred`、`induct pred`：key 是第一个自己的前提，`consumes` 默认 2；
    - `cases type`、`induct type`：`consumes` 默认 1；`cases type` 的 key 是第一个自己的前提里、不出现在 concept 前提中的第一个变量的类型；
    - `[concept_intro]`、`[concept_extraction]` 把 `C ?S` 当 concept 前提读：归类、warning 与报错与在 concept 之后写同样的声明相同，下面的限度除外。
      例：`cond ⟹ D S` 是关于任意结构的引入规则（B 29）。
  - 限度：那时包自己关于这个 concept 的数据还没写：它在 `concept_entailment` 里的行、它的记录、activation list、parent 与 view 的规则、`C.equality`、`≡ True` 规则、导入的 note，
    都在 header 假设存下之后才写；读这些数据的 attribute 看到的是还没有这个 concept 的状态。
    由此的一处后果：header 里一条说 `S` 本身的 parent 边（`D S`，没有前提，2.3）标了 `[concept_intro]` 或 `[concept_extraction]`，
    登记成一条用户登记的 entailment，与定义性的那条重复、被它遮住，不报 `… is redundant and thus ignored`（第 14 节第 35 条）。
  - 存进 theory 的那次作用不在看得见的上下文里，有的 attribute（如 `cong`）在那里不报错，不声不响地丢掉这条声明；
    所以存进 theory 之前，留下的声明性 attribute 先在一个看得见的、随后丢掉的 theory 上下文里对存下的 global form 作用一次，让这类错误照样报在 header 上。
  - 声明性的 attribute 在第一次执行时也要接受照写出来的那条假设：没有前提的假设上写 `dest`、`elim`、`sym`、`dest!`、`elim!` 被拒绝，与块里相同；
    要这样登记的，声明之后对 global form 写 `declare C.a [dest]`。
  - 各条假设按 header 的先后执行；`[trans]` 与 `[cong …]` 谁先谁后都可以：simplifier 在用到一个关系时才找它的传递规则（extended cong）。
  - `[cong "R"]` 的 `R` 在读 attribute 时就读：开头必须是常量或固定的变量，header 不认得的名字被拒（`Bad relation zz: its head must be a constant or fixed variable`）。
  - 一个 `assumes` 子句自己的 `for` 只在这个子句的命题里绑变量，执行 attribute 时不固定，attribute 里用 `?x` 指它们；执行仍是一次，按 header 的先后走过全部子句。
- 不是 concept fact 的 header 假设，包自动往 theory 的 simpset 里加一条 `C ?S ⟹ A ≡ True`，三个条件都满足才加：
  - 导出之后除了 `C ?S` 没有别的前提；
  - 它不是 concept fact；
  - 结构 `?S` 出现在这句话里。
  - 不满足的，由写 concept 的人自己写 `[simp]`。
- 例：`concept 'a ring_ideal = "'a ring" + I :: "'a set" + assumes iI: "ideal I (ring_ideal.ring \<S>)"`
  得到 `ring_ideal ?S ⟹ ideal (ring_ideal.I ?S) (ring_ideal.ring ?S) ≡ True`。
  规则 `ideal ?I ?R ⟹ ring ?R ⟹ ring (rquot ?R ?I)` 用在 `ring (rquot (ring_ideal.ring J) (ring_ideal.I J))` 上留下的条件
  `ideal (ring_ideal.I J) (ring_ideal.ring J)`，于是由 simplifier 证掉。
- 对一条关系，它就是 `[simp]` 会生成的那一条；对一条等式不同：`≡ True` 只证这条等式本身，不拿它去改写别的项。
- 假设写成 meta 层的等式（`≡`、`&&&`）时，先化成 HOL 的公式，得到的规则与写成 `=` 时相同。
- 第三个条件的理由：`concept 'a fz = c :: "'a set" + assumes fu: "finite (UNIV :: 'a set)"` 若加规则，左边会对上任何类型的 `finite UNIV`。
- 包不给 header 假设自动加 `[intro]`；要的人自己写。
- 实例上这条规则的副本由导入做；左边认不出是哪个实例的副本不标 simp。
  关掉这条规则连同副本：假设是关系时写 `declare (in C) a [simp del]`；
  等式、否定、合取这类 `[simp]` 另作处理的假设写 `declare (in C) a[THEN eqTrueI, simp del]`（`eqTrueI`：`P ⟹ P = True`；假设写成 HOL 的公式时这个写法对哪种形状都管用；
  写成 meta 层的 `≡`、`&&&` 时先 `unfolded atomize_eq atomize_conj`，E 区文件 3.6）。

### 4.6 activation list

- 声明时把 `C \<S>` 的各个合取（parent、带名字的 view、header 假设）拆开，得到的 concept fact 记成这个 concept 的 activation list（2.4）。
- 列表里留下哪些条、怎样用、哪些登记成 item rule、怎样标记，在 B 区文件。

### 4.7 命令结束时的输出

- 印 target 的三行（7.12）。
- 印新常量的清单（12.28），格式照 stock 的 `consts` 的输出，措辞照 `concept_instance` 的那一句。
  - 只列用户写得出的名字：先谓词；再 major view 的 projection 与各个 composite name（拥有类型的 concept 才有）；
    再按 header 的先后列普通的 field 与 view 的 projection。
  - 只有一个常量时说 `Defined the new constant`。
  - 印不印照 stock 的 `definition` 的开关 `show_results`，不看是不是交互模式。
  - 不列 fact：`print_theorems` 列得出。

## 5. 名字

### 5.1 命名规则 R1 至 R5

比的都是不带限定的名字；都在声明任何常量之前查。

- R1：field 或 view 不能叫它所在的 concept 的名字（`concept 'a carrier = carrier :: "'a set"` 报错）。
- R2：concept 不能叫它沿 major chain 继承来的任何一个 field 或 view 的名字（`concept 'a mult = "'a semigroup" + …` 报错）。
- R3：concept 不能叫 `others`。
- R4：concept 不能与它 major chain 上任何一个 concept 同名（`concept 'a group = "'a Lib.group" + …` 报错）。
- R5：field 或 view 不能叫它 major chain 上任何一个 concept 的名字，经 refinement 才到得了的也算；不论这一项是 field 还是 view
  （`concept 'a X = "'a comm_monoid" + monoid :: 'a` 报错）。
  composite name 的末段就是这样一个名字，所以 field 或 view 用 composite name 也报 R5。
- 合起来保证：一个 view 上，它的 field、view 与它 major chain 上各个 concept 的名字两两不同。
  - 用处：`where` 左边的段只指一样东西；谓词不被同名的 field 或 view 遮住；项里的名字不会误导。
  - 用户因此失去的：只有一个 field 或 view 的 concept 不能与这一项用同一个自然的名字；不能有叫 `others` 的 concept；不能在库里的 concept 上叠一个同名的 concept。
- R1、R2 的报错建议的新名字是 concept 名加 `_struct`（如 `carrier_struct`）；系统别处不用这个后缀。
- 文案在 12.15。
- 另外，header 的普通的 field 与 view 的名字，也不能与沿 major chain 继承来的名字（祖先的 field 与 view）重合（12.4）。

### 5.2 保留名

- field 与 view 的名字：见 12.12。带引号也照查。
  `x.ambient`、`x.of_concept`、`x.rewrites` 留给实例命令，不能再作为字段等式的名字（C 区 7.5）。
- 拥有类型的 concept 里，view 不能叫 `equality`（12.16）；普通的 field 叫 `equality` 不拦。
- `item_rules`：header 假设、view（不论 concept 有没有自己的类型）、块里的 lemma、在 concept 里声明的实例都不能用（12.17）；
  普通的 field 叫 `item_rules` 照收（常量与 fact 是两个名字空间）。

### 5.3 名字相撞的总规则

- 系统替用户造的名字被再用一次时报错；用户自己写的名字之间相撞，照 Isabelle 平常的规矩，至多给一个 warning。
- 系统造的名字：parent rule `C.⟨P⟩`、view 的规则 `C.q`、`C.equality`、major view 的 projection `C.⟨P⟩`、composite name。
- concept 带来的常量都在必选的 qualifier 之下，裸短名够不着：major view 的 projection、类型层造的其余常量、块里定义或缩写的常量。
- 例：`ordered_group` 的 major parent 是 `group`，它有 view `ord`。
  - header 假设叫 `group`、`ord` 或 `equality`：报 12.14。
  - header 的 field 或 view 叫 `group`：报 R5。
  - 声明这个 concept 的 theory 里，块里的 lemma 叫 `group`、`ord` 或 `equality`：全名就是那条规则的全名，报 12.14。
  - 声明这个 concept 的 theory 里，块里的 lemma 与 header 里用户写的假设同名：全名相撞，得到 Isabelle 自己的 `Duplicate fact declaration`。
  - 别的 theory 里重开的块里，lemma 名与声明时造出的任何一条定理相同（parent rule、view 的规则、`equality`、header 里用户写的假设）：
    全名不撞，lemma 照常存下，此后短名读成这一条；给一个 warning（12.18），只在上下文可见时印。
    strict mode（`concept_strict_mode`）下改为报错、拒绝这个名字（12.18）。
  - 别的 theory 里的块里，lemma 与另一个 theory 的块里证的 lemma 同名：这是 lookup chain 本来的用法，不出声。
- 常量：
  - 拥有类型、有 major parent 的 concept 的块里，定义或缩写一个与 major parent 同名的常量
    （`ordered_group` 的块里 `definition group`、`abbreviation group`、`fun group` 等）：全名就是 major view 的 projection `ordered_group.group`，报 12.13。
  - 与 composite name 同名（`ring` 的块里 `definition monoid`）、与 concept 自己的 field 的常量（`monoid.carrier`）
    或 view 的 projection（`holder.part`）同名：同样拦，同一句。
  - 块里的定义与 nested concept instance 都拦；别的 theory 里重开的块里也拦。
  - 不拥有类型的 concept（如 `comm_group`）没有 major view 的 projection，它的块里照常可以定义与 major parent 同名的东西。
- nested concept instance（`concept_instance (in C) x: …`）的名字照块里的 lemma 办，它的 fact 存在 `C.x`：
  - 声明 concept 的 theory 里，`x` 是系统造的规则名时，在证明之前报 12.14；与 header 里用户写的假设同名时，存 fact 时得到 `Duplicate fact declaration`。
  - 别的 theory 里同名的：flex mode 给 12.18 的 warning，strict mode 报错。

### 5.4 实例与 family 的名字

- 不是 family 成员的实例（nested 的与 global 的都算），名字是某个 concept 的名字时一律拒绝，在证明之前报错（12.19）；
  不管两者有没有关系，它所在的 concept 自己的名字也算。
- family 的成员不查：成员名 `int.group` 由系统用 family 与 concept 拼成。
- family 自己的名字是某个 concept 的名字时，`concept_family` 同样拒绝（12.19）。

## 6. `where` 的两边与 `concept_selector`

### 6.1 左边：路径与段

- 左边是点分的路径，从那个 view 的根出发；段是 field 名、它内部的 view 的名字，或所在的 view 的 major chain 上某个 concept 的名字。
- 落在 field 是单个 field 的映射；落在整个 view（含 major chain 上的名字所指的 view）展开成那个 view 下每个 field 的映射。
- major chain 上的名字作段：
  - 直接的 major parent 的名字：这个 view 的 concept 拥有类型时，是这个 view 的 major view
    （concept 为 `ordered_group` 的 view `n` 的 `group` 是 `ordered_group.group n`）；这个 view 的 concept 是 refinement 时，是整个 view，按 major parent 的 concept 看，不加 projection。
  - 更远的祖先：沿 major chain 连着走几步；从一个 concept 到它的 major parent 算一步，那个 concept 是 refinement 时也算。
    concept 为 `ordered_group` 的 view 上 `monoid = t` 与 `group.monoid = t` 是同一个意思。
  - 经 refinement 才到得了的那一层，段两个名字都认：concept 为 `X = "'a comm_monoid" + …` 的 view 上 `comm_monoid = t` 与 `monoid = t` 指同一个 view；
    项里只有 `X.comm_monoid`。
  - concept 没有 major parent 的 view 上没有这样的段；写了报"没有这个 component"（12.5）。
  - 段可以在路径的任何位置（`a.b.monoid`、`a.group.c`）。
  - 因为 R1 至 R5，先查哪一种段结果都一样。
- `super` 不是段，也不是保留名；写了报"没有这个 component"（12.5）。
- 这些段只在 `where` 的左边，不是项。项的写法不变：major view 写 `ordered_group.group \<S>`，更远的写 composite name `group.semigroup G`，没有短名；
  下标里也写全项（`x *⇘group.semigroup G⇙ y`）。
- 例：`concept 'a cring = "'a ring" + cm: "'a comm_monoid" where monoid = \<S>`。
  - comm_monoid 是 monoid 的 refinement，`cm` 这个 view 的 `monoid` 是整个 view、按 monoid 看。
  - 右边的 `\<S>` 是环，类型层替它套上 projection，读作 `ring.monoid \<S>`，与这个 view 逐个 field 对上。

### 6.2 右边

- 右边是一个项，可以用：major chain 的 field 与 view、本 header 自己的 field（写在后面也行，header 整体读）、写在它之前的 view、`\<S>`。
  - 用了写在它之后的 view：报 12.9 第一句。
  - 用了正在声明的这个 view 自己：报 12.11。
  - 用了没有定义的名字：报 12.9 第二句。带点的标识符读的时候就按常量解析，不归这一句。
- 右边的类型是左边的 view 的类型，或 major chain 上更靠后代的类型；后一种由类型层套上那串 projection。
  - 所以 `where monoid = \<S>` 与 `where monoid = group.monoid \<S>` 读出同一个项。
  - 没有这样一串 projection 时报 12.8。
- 整个 view 被给出时，每个 field ℓ 取 `D.ℓ`（`D` 是声明 ℓ 的 concept）作用在套上 projection 之后的项上，直接用 selector 读。
- 右边裸写 major chain 上的名字（`monoid`）只是谓词。
- 右边有类型没定下来时报 12.10：
  - 每个没定下来的类型变量只点一个项，取类型最小的那个；并列时取先出现的；标注了它，同一个类型变量的其余项也就定了。
    `{x. card {} = 0}` 点 `{}`；`SOME r. …` 点 `r`。
  - 数字的字面量整个算一个项，照用户写的样子印：`{x. - 2 = 2}` 点 `"- 2"`。
  - 语法分析器自己起的变量名不点；只有别的项都没有那个类型变量时才退回去点它。
  - 列表、集合的枚举写法里藏着的常量照点（`{x. length [of_nat 1, of_nat 2] = 2}` 点 `"[]"`）。
  - 两个印出来一样的项按项去重，各印一次：`needs type annotations on the terms "{}", "{}"`。
  - 什么算没定下来：读完右边后，不在被定义的常量的类型里的类型变量；与内核拒绝定义式的判据相同。
  - 这个检查是可复用的接口，不依赖 concept 的类型层：一个函数返回该标注的项，一个函数返回 `needs a type annotation on the term "…"` 或复数的那一句，
    主语由调用方接在前面。header 与实例共用。
- 左边落在这个 view 的 concept 的声明已经用一个项定死的位置上：不论直接写到，还是经整个 view 写到，一律报 12.6；`⌂` 标在用户写的那一条上。
- 同一个 field 给了两次：报 12.7。

### 6.3 只沿 major chain 走的路径

- 每一段都沿 major chain 走、没有一段是 field 或 view 的路径。它管到哪里，看沿 major chain 走了几步，不看写了几段。
- 几条这样的子句值相同时，记作 source 的是步数最少的那条（与书写的先后无关）；步数相同（`monoid = t` 与 `group.monoid = t`）时取先写的。
- 在 `concept_instance` 的 `where` 里：`monoid = t` 只设置 field，不带 `t` 的条件；实例的那个 view 等于 `t`（C 区文件）。

### 6.4 实例的 view 等于 source

- 实例在 major chain 上的某个 view（实例自己也算）有 source 时，那个 view 等于 source，如 `ring.monoid int.ring = int.monoid`；
  等式由 selector simproc 给出，不绑名字。source 与实例同一个类型时的等式 `X = s` simp 不用。细节在 C 区文件与类型层文件。

### 6.5 `concept_selector`

- 凡是走 simproc 的等式都必须有对应的 Sledgehammer 的 fact trigger。
- `concept_selector` 有三种写法，都是按名字取 selector simproc 合成的等式：
  1. 挂在 fact 上：`h[concept_selector f]`，意思是 `[[concept_selector "f t"]]`，`t` 是从 `h` 读出的 structure term。
     `f` 可以是 major view 的 projection：`int.group[concept_selector group.monoid]` 给出 `group.monoid int.group = int.monoid`。
  2. 把项写进去：`[[concept_selector "monoid.carrier (group.monoid (ring.add R))"]]`。
     - 它给出 simproc 在这个项上的那条等式，连同它的 `concept _` 前提；右边再由 selector Simpset 化简，不另外假设什么，前提照留。
     - 所以要化简几步才读到值的 field 也是一条等式：`m.of G H` 整个取自 `group.sub G H` 时，
       `[[concept_selector "monoid.carrier (m.of G H)"]]` 给出 `monoid.carrier (m.of ?G ?H) = ?H`。
     - 结构上没有现成的 concept fact 可挂时（`R` 是变量）用它。
  3. 把一个实例自己写进去：simproc 什么都不给、而这个实例与它的 source 同一个类型时，给出两者之间的等式，成员在左、source 在右：
     `[[concept_selector "sub.comm_monoid G H"]]` 给出 `concept (sub.comm_monoid ?G ?H) ⟹ sub.comm_monoid ?G ?H = sub.monoid ?G ?H`。
     simp 仍不用它改写。两样都没有才报错。
- 交给 Sledgehammer 的名字一律用第 2 种写法。
  - 项用读得回来的打印印出；印不出读得回来的文字时，不交这条候选。
  - attribute 读第 2、3 种写法里的项时，先用同一套读法，读不出再用系统的读法。
  - 这与 `[[concept_fact "P"]]` 是同一种做法，两边共用类型层的印与读的函数（B 区文件）。
- 报错：
  - simproc 在所给的项上什么都不给：12.23 第一句。
  - 挂在读不出 structure term 的 fact 上：12.23 第二句。
  - selector 与 fact 的 structure term 类型对不上：Isabelle 自己的类型错误；`No selector equation` 只用于类型通、但没有等式的项。

## 7. concept 的块

### 7.1 块是什么

- concept 不注册成 locale。Pure 的 `Named_Target` 有一个通用的扩展点，让外部的包登记另一种命名的 target；concept 的块的 target 全在 session `Concept` 里。
- concept 有自己的名字空间（kind 是 `concept`）。`context C begin`、`(in C)` 的名字先在里面解析；认不得的原样放过，由 Isabelle 当 locale 解析
  （既不是 concept 也不是 locale 的名字得到 `Undefined locale`）。
- instance context（`context C.x begin`）是同一种命名的 target（C 区文件）。
- 声明时的块与重开的块行为相同；块里与块外得到的 fact 相同，只差名字。

### 7.2 打开时做什么

- 打开块（声明时与重开）时，放进上下文的是五样（另有一格内部用的"这是哪个 concept 的块"）：
  - 固定 `\<S>`，类型是 `'a C`；
  - 假设 `C \<S>`，名字是 `C_axiom`（如 `ordered_group_axiom`）；
  - 绑好这个块看得见的 term binding（2.5）；
  - 打开 `global_form` 的开关；
  - 放好 lookup chain。
- 另往 theory 里记一样：这个块的前缀（7.4）。
- "这是哪个 concept 的块"那一格在 `C_axiom` 进上下文之前放好：在那一刻起作用的函数（如 template rules 的包登记在 `Proof_Context.Indexed_Facts` 上的）已经认得这个块。
- 打开处的 theory 里开着 `auto_apply_templates_at_context` 时，`C_axiom`（实例的 context 里是实例的那条 fact）在"头部"的记号之下进上下文，与原版 `context … begin` 里的 `assumes` 一样；
  从那里开始的遍历读高上限 `forward_app_limit_at_context`（B 区文件 38.1）。
  - 每一次打开都读：声明时、`context C begin`、实例的 `context x begin`，命令上写的 `(in C)`、`(in x)` 也读
    【作者 2026-12-26 16:08:46 UTC「我改变主意了，接受 lemma (in group) 享受高上限」】。
  - 开关在 theory 里读：`context C opening b begin` 里由 `b` 打开开关，对这次打开不起作用。
- 没有另外的"打开 concept"的机制：`C_axiom` 照常走 assumption destruction。
- `C_axiom` 是 classical 的 safe introduction rule（`intro!`），不挂 `[simp]`；simp 一侧由 solver `concept_fact` 负责（B 区文件）。
- 祖先的 fact、parent 边的 fact、view 的 fact、header 里说别的结构的 concept fact，都不预先放进上下文、不挂 `[intro!]`、不起名。
  - 用到时由 `concept_fact` 推出：前三类同一个类型里沿 `concept_entailment`、跨类型沿 projection 的规则（4.2），最后一类靠 activation。
  - 后果：这些 fact 不挂 `[intro!]`，`blast`、`fast`、`safe` 关不掉它们；`concept_fact`、`simp` 照常。
  - `auto`, `blast` and `fast` may not end on a goal that needs such a fact: in the block of `group`, `auto` on `carrier = {c} ⟹ 𝟭 = c`.
    `fastforce` and `force` prove these goals; `fastforce` fails where a hypothesis is `¬ C t` of an ancestor (`¬ monoid G ⟹ ¬ group G`).
    Measured in `ai-artifacts/concept_A_classical_ancestors_2027-01-01/`: `measure_report.md` item 1 and `a2/measure_report_a2.md`.
  - No solver for concept facts goes into `blast` (the owner 2027-01-01 「那就别做了，用 fastforce 就够了」).

### 7.3 global form 与 local form

- 块里只用 global form：块里的 `assoc` 就是 `group ?S ⟹ …`，不像 locale 那样导回成 local form。
- `rule`、`erule`、`drule`、`frule`、`OF` 不查表实例化，也不自动关掉 `C \<S>`；任何 proof method 都不自动关掉 concept 前提，它们照留成子目标。
  - 例：`by (rule assoc)` 留下 `group \<S>`，写 `by (rule assoc) (rule group_axiom)`，或由 `concept_fact`、`simp`、`auto` 关掉。
  - 在 `ordered_group` 的块里，群的 lemma 用在 `ordered_group.group \<S>` 上，留下 `group (ordered_group.group \<S>)`，
    写 `concept_fact` 或 `ordered_group.group[OF ordered_group_axiom]`。
- 块里按名字取到的就是存下的 global form，短名长名都一样；名字不自动变换。
- 要 local form 时手写 `foo[of_concept _]`，也可以写成 `foo[of_concept]`。
  - `_` 指块自己的结构（在 instance context 里指那个实例的 structure term）。
  - 对开头那条 concept 前提，它等于 `foo[xOF C_axiom]`。
  - 在块与 instance context 之外写 `_` 或不写参数报错。
  - `of_concept` 本身在 E 区文件。
- The rules above are about the block's own level. An unnamed context nested in the block or in an instance context, `context fixes … assumes … begin … end`,
  with any elements of Isabelle's (`fixes`, `assumes`, `defines`, `notes`, `includes`), has levels of its own (`contrib/concept` a63ce53):
  - A level that assumes or defines something, itself or a level around it: every fact noted there is in force as in an unnamed context of a locale.
    - Its short name and the attributes written there have the local form, with the assumptions as hyps and the variables fixed;
      so do `lemmas`, `declare`, bundles and what the packages note.
    - The long name `C.foo` and a fact of the block give the global form there too.
    - A level further out that assumes or defines something gets the form that Isabelle's export to it gives: what the inner level assumes is a premise,
      what it defines is expanded. A fact that has the assumption of the block alone gets no premise there.
  - A level that assumes and defines nothing, nor does a level around it: as the block, global forms only.
  - After the `end`, in the block, in the theory and in a block opened again: the global form. Its premises are the concept premise,
    then the assumptions of all nested levels, the outer ones first, whether the proof used them or not.
  - Example: in the block of `mon`, `context fixes H assumes sub: "H ⊆ carrier" begin lemma m: "H ∩ carrier = H" … end`.
    Inside, `m` is `H ∩ carrier = H`. After the `end`, `m` is `mon ?\<S> ⟹ ?H ⊆ mon.carrier ?\<S> ⟹ ?H ∩ mon.carrier ?\<S> = ?H`, and so is `mon.m` everywhere.
  - There is no header form `context C + fixes … assumes … begin` (the owner 2027-01-01 「别了吧」).
  - Decided by the owner, 2027-01-01 (「好」, 「按你建议来」). It lifts the deferral of 2026-11-22.
    Design and reviews: `ai-artifacts/concept_A_nested_context_2027-01-01/` (`fable_decision_report.md`, `review_judge.md`, `rereview/judge.md`, `final/review/code_review_report.md`).
  - Tests: `tests/Declaration/Nested_Context_Test.thy`.

### 7.4 名字与 lookup chain

- 块里的短名只由名字空间决定，即 lookup chain。activation 从不打开名字空间；user-registered entailment 不改变短名。
  - 例：登记了 user-registered entailment `cc: cyc ?G ⟹ comm_group ?G` 之后，在 `cyc` 的块里写 `comm_group` 的 fact 仍要写全名 `comm_group.inv_mult`。
- 查找的次序，fact、bundle、attribute、method 的短名 `x` 都照这一条：
  1. 它是这个上下文自己的名字（上下文本地的名字，或上下文做的别名）：读成它；
  2. 依次当 `q.x` 读，`q` 取 lookup chain 上的各个前缀，第一个找到的算数；
  3. 都没找到时照 Isabelle 平常的规矩按全局的名字读（全局恰好有同名的就读成它）。
  - 靠前的前缀遮住靠后的，前缀遮住全局的名字，都不报歧义、不出 warning。
  - 块里声明的 attribute 或 method 用了内建的名字（`standard`、`simp`）时，在 lookup chain 上有这个 concept 的各个块与 instance context 里它取代内建的那个。【未签】
  - `context C opening b begin` 里的 `b` 仍要写长名。别的种类的名字、打印、名字的 completion 不变。
- lookup chain 上有哪些 concept，由声明定下：本 concept，然后是沿 parent 边到得了的各个 concept，每个排在它所有的祖先之前。
  - 按到它最长的那条路的长度排；长度相同的按 header 的书写先后（长度为 1 的按本 concept 的 header 的先后，往后是上一个长度的先后、再各自 header 的先后）。
  - 例：`comm_group2 = "'a group" + assumes cg: "comm_group \<S>"`，本 concept 之后是 `comm_group, group, monoid`。
  - 例：`X = "'a cmon" + assumes s: "semigroup \<S>"`（`cmon` 经 `mon2` 到 `semigroup`），本 concept 之后是 `cmon, mon2, semigroup`。
  - 这里的 parent 边是 major parent 与是 parent 边的假设；带名字的 view 不算，谓词 `concept` 不算。
  - 它不读 `concept_entailment`，也不随 user-registered entailment 走。导入读的正是这条链上的表（E 区文件）。
- 链上每个 concept 放的是往它名下存过东西的各个前缀，都是带 theory 名的完整的前缀，不放裸的 qualifier
  （否则 `monoid` 的块里 `intro` 会读成 `Groups.monoid.intro`）：
  - concept 的前缀在三处记下：
    - concept 声明时；
    - 它的块一打开时（不论块里存的是 fact、bundle、attribute 还是 method）；
    - 导入在它的 view 上、或在它里面的实例上绑有名字的副本时（E 区文件 7.4）。
  - 实例的前缀记在它自己的名字下，供它的 instance context 的 lookup chain 用，不记进它所在的 concept 的链。
    也是三处：它的声明结束时；它的 instance context 打开时；导入绑它的有名字的副本时。
  - 例：theory B 里写 `lemma (in comm_group) r [concept_export]`，不打开 `ring` 的块。
    B 把副本存在 `B.ring.add` 下，也把前缀 `B.ring` 记在 `ring` 名下；所以后来的 theory 里，`ring` 的块读得到 `add.r`。
  - 当前这个块的前缀恒在、恒在最前；
  - 其余的，记它的 theory 的 ancestor 多的在前，再是段数多的在前，再按名字。
    段数这一条管的是 theory 的 naming 多一段路径时：块存在 `T.alg.C` 下，导入的副本不带这段路径，存在 `T.C` 下；块里存的排在副本之前。
  - 前缀取自存的时候用的那个 naming：`setup ‹Sign.mandatory_path "alg"›` 之后，块里的 fact 叫 `T.alg.C.foo`，前缀也是 `T.alg.C`。
- 每个 concept 下面有哪些名字，是在当前的 theory 里现查的：祖先的块后来又开一次、存了同名的新 fact 时，块里同一个短名改指那个新 fact。
- concept 的 fact 盖住 stock 的同名 fact（如 `order.trans`）。
- view 的名字作前缀：在 `ring` 的块里 `add.x` 照上面的次序读成 `ring.add.x`，没有别的读法。
  不读成这个 view 的 concept 的 `comm_group.x`：带名字的 view 不在 lookup chain 上（Fable agent 2026-12-14 受作者之托定）。
  - `add.` 下面读到的都是存在 `ring.add` 名下的 fact，说的都是 `ring.add ?\<S>`：`add.concept`（4.3），与标了 `[concept_export]` 的 lemma 在这个 view 上的有名字的副本（E 区文件）。
  - `ring.add` 名下没有 `x` 时照第 3 步按全局的名字读：没有副本时 `add.assoc` 是 HOL 的 `add.assoc`。
  - 要这个 view 的 concept 的 lemma，写它自己的名字（`comm_group.inv_mult`），得到 global form；
    要它在这个 view 上的那一条，写 `monoid.r_one[xOF ring.add]`（E 区文件 10.4），或给它标 `[concept_export]`。
  - 理由：名字说不出结构。`ring = "'a monoid" + add: "'a comm_group"` 的块里，`add.assoc` 若读成 `comm_group` 名下（沿它的链即 `monoid.assoc`），就与 `assoc` 是同一条，`[of_concept _]` 填上的是乘法；
    它还会遮住 HOL 常用的 `add.assoc`、`mult.commute` 这一类名字。

### 7.5 块里的定理怎样存

- 一条新证出的定理照 stock 的导出存：块的假设成为前提，恰好一次，得到 `C.foo: C ?\<S> ⟹ P ?\<S>`；块里不留本地的副本。
  陈述或 `[OF …]` 里本来就有的 concept 前提不去掉。
- 只是重新登记已有的定理的命令打开 Pure 的一个通用的标记：`lemmas`、`declare`、`bundle`、`open_bundle`、`unbundle`。带着这个标记来的定理：
  - 没有 hyps 的：原样存，只把固定的变量换成 schematic 变量，不贴任何前提；
  - 只带块的假设这一条 hyp 的：先把它变回前提，再原样存，规则的标签抄回，已有的 `consumes` 加 1；
  - 其余照 stock 的导出。
  - A theorem with the tag of `forward_format` (B 区文件第 10 节) gets the premises put in front behind its major premises again, the tag kept,
    on both paths: a fact that exists already, also as an argument of an attribute, and a result (`contrib/concept` e228328).
  - 所以前提带且只带一次；本来不依赖块的定理不带前提：块里 `declare group.assoc [simp]` 登记的就是 `group.assoc` 本身；
    `lemmas bar = foo` 与 `lemmas bar = foo[OF C_axiom]` 存下的命题相同。
- attribute 在块的上下文里（带 lookup chain）算一次，参数也在那里读：field 与 view 的短名、`\<S>`、D 区的 notation 都照块里的读法（作者 2026-12-13）。
  - 改写定理的部分（`OF`、`of`、`simplified`、`rule_format`…）作用在交来的那条定理上、导出之前：
    `lemma foo [OF bar]: "A ⟹ B"` 里 `OF` 填的是 `A`，与 locale 相同。
  - 声明性的部分（`simp`、`intro`、`cong "R"`…）与标签（`case_names`、`consumes`）留下来，作用在存下的 global form 上。
  - 留下的 attribute 的参数与定理经同一个导出离开块：`\<S>` 成 `?\<S>`。
    参数是 fact 的照"已有的 fact"的规则：没有 hyps 的原样，只带块的假设的把它变回前提，一次；header 相同（4.5；作者 2026-12-14）。
    其余的与在那个上下文里新证出的结果一样离开：块里与 header 里是 stock 的导出；`rewrites` 上是等式的导出，实例的条件因此成为它的 destruction lemma。
    参数的值只是按名字取到的那条 fact；它后面方括号里的改写定理的 attribute 存作源文本，在每一处重新执行、重读自己的参数（stock 的 `Attrib.gen_thm`）。
  - theory 登记一次，块的每一层各登记一次，各处登记的是同一份：同一条 global form、同一组导出之后的参数。
    所以这条声明在本块剩下的部分生效，定义的块里有的与重开的块里有的相同。
  - A nested level that assumes or defines something (7.3) gets its own form instead: the theorem and the arguments of its attributes as they are exported to that level.
    - So `declare m [simp del]` there deletes the rule at every level, in the block and in the theory.
      `declare mon.m [simp del]` leaves the local rule of the level, with Isabelle's warning `Rewrite rule not in simpset:`.
  - 声明性的 attribute 在第一次执行时也要接受交来的那条定理，那时它的参数是块里读出的样子；与 header 假设相同（4.5）。
    `lemmas`、`declare`、`bundle` 交来的是按名字取到的 fact，也就是 global form（7.3）；参数说到 `\<S>`、而 attribute 又要拿它与定理对上的（`cong "rx"`），因此在第一次执行被拒绝，证明里的 `note` 相同。
    先取 local form：`declare foo [of_concept _, cong "rx"]`。【未签】
  - 包替用户作用 attribute 的每一处都照这一条：
    - header 假设（4.5），与经 `notes` 存的一切（块与 instance context 里的 `lemma`、`lemmas`、`declare`、`unbundle`、`open_bundle`，`(in C)`），都经 `Concept_Package.Global_Facts` 的值；
    - bundle 的定义经同一个模块给出的块往 theory 的 morphism 离开块（7.6）；
    - `concept_instance … rewrites` 上的 attribute：参数在读等式的上下文里读，改写定理的在那里作用，留下的经同一个模块（`Global_Facts.transform` 与 `leaving`）随等式离开（C 区，`contrib/concept` ce89244）；
    - `concept_instance` 的 `if` 子句上的 attribute，属于它的 destruction lemma：在证条件的 obligation 的上下文里、条件作为假设时算一次，改写定理的作用在它上面；
      声明性的作用在存下的 lemma 上，theory 里与块的每一层都作用；包自己用的是这些 attribute 作用之前的 lemma（C 区设计 7.5，`contrib/concept` 08d243c）。
  - For the template rules package (`Concept.template_rules`), concept tells, where the attributes are given a theorem before it is stored,
    which premises will stand in front of it then, in order, as stated (`Concept_Package.coming_premises`):
    - at a result, evaluated on its local form and in its local results: the assumptions that its export puts in front (`Global_Facts.result_premises`);
    - at the header: `C \<S>`; at `concept_instance`'s `if` clauses and `rewrites`: what zone C sets (`put_coming_premises`);
    - where Pure evaluates the attributes of `lemmas`, `declare` or `bundle` on a level of a block: those that leaving puts in front of that theorem
      (none for a fact by its name, `C \<S>` for the block's assumption alone as hyp, otherwise as a result);
    - at a local form of a nested level (7.3), also where a bundle that holds it is applied: its hyps say them, in the same way;
    - of a theorem with the tag of `forward_format`, the concept premises among them go behind its major premises; none elsewhere.
    - So `lemmas v [template [simp]] = foo[of_concept _]` in a block reads its list at the trigger premise `C ?\<S>` (`contrib/concept` 14eadbe; template rules 51e21e9).
- 块的各层不用本地的名字再记一次；短名由 lookup chain 解析到 `C.foo`。
  - A nested level that assumes or defines something does bind the short name, to its local form (7.3).
  - A `private` fact is bound at every nested level in its scope, since its name cannot be read from the theory: to the local form or to the global form, as the level has.
- 存定理的函数交回给调用方的是 local form，与 stock 相同：`lemma` 拿它再记总名，`fun`、`inductive` 等包拿它接着算。
- 规则上存的 `consumes` 是规则开头被消耗的前提的条数（Isabelle 的 major premises），开头的 concept 前提算在内；用户写的 `consumes n` 数的是不是 concept 前提的前提，
  存的是第 n+1 条这样的前提之前的前提条数（B 区文件第 10 节）。
  所以块里与 header 假设上 `[OF th, consumes 1]` 的 `OF` 与 `consumes` 数的是同一些前提：存 2，即 `C ?\<S>` 与 `OF` 之后剩下的第一条前提。
- The assumptions of nested contexts are counted too, for the attributes written at the fact itself:
  in `context fixes H assumes sub: "H ⊆ carrier"`, `lemma cased [consumes 1, case_names one]: "x ∈ H ⟹ …"` has `consumes 1` inside and is stored with `consumes 3`.
  - A list that a package keeps and runs later on another theorem, `template [...]` or `concept_export [...]`, finds them there as ordinary premises:
    write the tags beside the list, or in it `consumes -n`, n the number of the cases.
  - Only the number and the case names are corrected. The rest is as after the `end` of Isabelle's unnamed contexts: chained facts fill the premises by position,
    and `[cases pred]`, `[induct pred]` register the rule under its first premise that is no concept premise, which is the assumption of the nested context
    (the owner 2027-01-02 「这个问题本质跟我们的 concept/template 机制无关，那为何不就按标准 Isabelle 的行为来？」, 「可以」).
  - How: the premises that the export puts in front and that are no concept premises are marked on the theorem (`Rule_Cases.context_prems`, 11.1) until its attributes have run.
- 块存下的规则有 case 名而没有 `consumes` 时，在它自己的 attribute 都作用完之后补上 `consumes`：
  数是它第一条自己的前提之前的 concept 前提的条数（嵌套的 context 的假设同样算在内），是 0 就不补；两种标记都没有的规则不补（B 区文件第 10 节，连同已接受的限制）。
  这一步在 `Global_Facts` 把 global form 存进 theory 的那一处，所以 `lemma`、`lemmas`、`fun` 与 `inductive` 的 fact、`(in C)`、header 假设都经过它。
- 那个标记是 ML 调用方守的约定，不加运行时的检查。
- 块里的 `declare [[…]]` 对整个 theory 生效，块关了还在。
- 块存下一条 intro、elim、dest、iff 或 extended cong 的规则时，concept 自己的结构变量上另得一份照 concept 的等式改写过的、不带名字的副本（E 区文件）。
  代价：别的 import site 可能多做出重复的 classical 副本（E 区文件第 15 节第 20 项，已接受）。
- 仍会存成两个 concept 前提的写法：
  - 用户自己把 `C \<S>` 写进陈述；
  - `[OF …]` 里用 global form 的 fact（写 `[OF a[of_concept _]]` 或 `[OF a[OF C_axiom]]` 就是一个前提）。【未签】
  - "第一条前提正是块的假设时先消掉"不做。
- 块里 `lemma foo` 证完时 Isar 印的是本地的陈述，`thm foo` 给的是 global form。

### 7.6 declaration

- 包的 declaration 不在打开块时重放。
- 每个 declaration 都照样抄进 theory，也放进块的每一层，与 stock 的 theory target 相同，不看它标没标 `syntax`、`pervasive`。
- 带着 7.5 的标记来的 declaration（定义 bundle）整个经块往 theory 的那一个导出，不论目标是 theory 还是块的哪一层：
  定理照 7.5 的"已有的 fact"的规则，项与类型里固定的变量成 schematic 变量。
  所以一个 bundle 里的定理与它们的 attribute 的参数，在 theory、块的各层、重开的块里是同一份。
  Exception: to a nested level that assumes or defines something it goes by the export to that level, as the facts do (7.3, 7.5).
- 别的 declaration 照 stock：到每个目标用通往那个目标的 morphism。
- 带 `(in …)` 的命令会让块从 theory 重建；从那以后它与一个重开的块没有区别。
- 后果：
  - 块里 `datatype`、`primrec` 的 code 设置进 theory，块关了之后 `value`、`export_code` 可用。
  - 块里的每条声明都对整个 theory 以及 import 它的 theory 生效，块关了还在：新 lemma 与重新登记的定理上的 attribute、`[simp del]`、对无关的定理的声明、
    `declare [[…]]`、`unbundle` 与 `unbundle no`、各个包的数据。这与 stock 的 theory target 相同，与 locale 不同。
  - 要限制作用的范围，有三种写法：`context C opening C.b begin … end`
    （这样的块里写带 `(in …)` 的命令报 stock 的 `Non-reinitializable local theory context`）；证明里的 `include`、`including`；
    a nested `context notes foo [simp] begin … end` or `context includes C.b begin … end`, whose attributes end with it.
  - This holds for an attribute written in a nested context as well: after its `end` it is in force in the block and in the theory, on the global form.
  - bundle、`named_theorems`、`attribute_setup`、`method_setup` 起的短名照 7.4 的次序，在 lookup chain 上有这个 concept 的各个块与 instance context 里都读得到。

### 7.7 块里的定义

- `definition`、`datatype`、`codatatype`、`primrec`、`datatype_compat`、`copy_bnf` 在块里包在 `global_form` 里跑，结果不带 concept 前提。
  - `definition double where …` 得到全局的常量 `monoid.double`，第一个参数是 `\<S>`：`monoid.double ?\<S> ?x = …`。
  - 右边不用 `\<S>` 的定义，参数照 stock 的规则只取用到的固定的变量，得到 `C.two` 这样不带 `\<S>` 的常量。
  - The package does not change a definition. A predicate defined in a block entails the block's assumption only where its author writes
    the conjunct `C \<S> ∧` (or a conjunct that gives it); TAT's back end writes it for agents (the owner 2027-01-01).
    - When a `definition` makes a predicate, zone B reads its definition and stores `p … ⟹ C x` as an extraction rule for each concept fact of a parameter
      that stands there as a conjunct, through other such predicates and through instance facts (`contrib/concept` 04f9dd0, `concept_reasoner.ML`; B 区文件第 28 节;
      plan `ai-artifacts/concept_B7_guarded_definitions_2027-01-01/PREDICATE_DEFINITION_RULES_PLAN.md`).
    - It hooks into `Generic_Target.add_foundation_interpretation`, which `background_foundation` calls; the block's `foundation` is unchanged.
    - Code generation for such a predicate: 7.9.
  - `record`（`localized_record`，已合进 concept 树，测试在 `contrib/localized_record/tests/Concept`）同样包进去。它在 background theory 里建常量，到不了块的定义入口，所以经 Pure 的钩子 A（11.1）登记：
    - 块与 instance context 里，A 区应答钩子 A，只登记字段的 selector。应答做定义入口在常量建好之后做的事：先 `check_constant`（concept 的块里），再调 `Defined`。
      所以字段在块里有短名，字段的 mixfix 进 concept 的表，theory 得 `NoSyn`，与块里的 `definition` 相同。
    - record 的其余常量（`px_update`、`p.more`、`p.more_update`、`p.make`、`p.fields`、`p.extend`、`p.truncate`、`p_ext`）不登记，块里也写长名：
      每个 record 都有同名的 `more`、`make` 等，登记了，一个块里的第二个 record 就被拒绝；
      update 与 `p_ext` 带 record 的打印翻译，登记了，块里就印不成 record 的写法。
    - record 语法里裸写的字段名（`⦇px = 1⦈`、`r⦇px := 1⦈`）经 Pure 的钩子 B 由 D 区读（D 区文件）。
    - theory 层与 stock 的 locale 里没有人应答钩子 A，record 照 stock。
    - Fable agent 受作者委托定，2026-12-16（`concept_D_open_items_2026-12-15/fable/block_record.md`）。
- 判据：一个命令在 `global_form` 之下运行，当且仅当它不向用户要证明，它的证明也不去上下文的规则集里找 fact；
  它用到的 fact 只有描述它所处理的类型的那些（typedef 的定理、登记的 BNF、datatype 自己的规则）。
  - 入选之后，交给它一个依赖块的假设的这类 fact，属于不支持的用法，不检查。
  - 照此不包：`fun`、`function`（`termination` 由用户证）、`inductive` 一族（`monos`）、`free_constructors`、`lift_definition`、`bnf`、`lift_bnf`、`primcorec`、
    `lemmas`、`declare`；它们存下的规则照常带 `C ?\<S>`（`lemmas`、`declare` 照 7.5）。
  - `copy_bnf` 对 quotient 类型走的那条路用到上下文的 simpset，与判据不符。【未签】
- `global_form` 是独立的 feature，由一个布尔的配置选项控制：concept 的 target 在打开时打开它，instance context 同样；用到它的命令不认识 concept；stock 的 locale 一字不改。
- 块里的 `define` 与 `abbrev` 复用 stock 的做法，只换掉"在 theory 里落地"那一步；不给块的各层加短名的 abbreviation，不给 theory 声明 mixfix。
  新名字作为本地的变量只活到这条命令结束。
- `abbreviation` 成为一个全局的 abbreviation 常量 `C.sq`，参数照 stock 的规则，用用户写的 print mode；块里不留本地的 abbreviation。
- A constant or abbreviation that uses a variable of a nested context takes it as an argument after those of the block: `definition dH where "dH = H ∩ carrier"`, in a context that fixes `H`, gives `mon.dH ?\<S> ?H`.
  - Inside one writes `dH`, after the `end` `dH H`, as with a locale. On each level that fixes one of these variables the package gives the constant Isabelle's abbreviation
    (`Generic_Target.standard_const`, as a locale's nested context has it), with the mixfix written at the definition; the mixfix has no other place, so it is gone after the `end`.
  - The levels further out get no abbreviation: there the name comes from the concept's table, and an abbreviation would be read before it, past a structure marked at that level.
  - `Defined` (below) gets the constant on the parameters of the block alone, without the mixfix. How the bare name is read is in design D 2.4.
  - A constant that uses none of these variables is one of the block, with its mixfix in the block.
  - The owner 2027-01-01: 「层里应该写 dH，层外才写 `dH H` 这样才自然吧？」, 「可以」, and on the mixfix 「好」.
- 钩子 `Concept_Package.Defined`：块里每定义或缩写一个没有 concealed 的常量，调一次，给出是谁的块（concept 的块或 instance context）、
  用户写的 binding 与 mixfix、"常量作用在它的参数上"这个项。
  - 经块的定义入口定义的都算：`definition`、`abbreviation`，与 datatype 包经 target 定义的构造子、`case_`、`rec_`、`size_` 常量；record 只有字段，经钩子 A（见上）。
  - 块里的短名挂在它上面（D 区文件）；块里 `definition`、`abbreviation` 上写的 mixfix 只交给它。
  - dot 写法启用时，它的登记也挂在这里：同一套常量也登记 dot 写法，不用 `\<S>` 的常量登记成 `λ_. const`，读得到但不印回。
    【待定：dot 写法启用时一起定的几件，见文末待定 1】
- header 里普通的 field 的 mixfix 只进 D 区的表。

### 7.8 notation 与 nested concept instance

- `notation t (infix "+")` 往本 concept 的 notation table 登记；`t` 可以是复合的项（ring 的块里 `notation add.mul (infix "+")`）；
  拥有类型的 concept 可以覆盖已有的 entry（同一个符号、同一个类型的，或同一个名字的），refinement 只能新增。检查由 D 区提供的函数做，A 区在写下一条绑定的地方调它；
  header 只是带进来的冲突，用到时才报（D 区文件）。
- 块里的 `concept_instance x: D where … for a: A` 定义一个全局的常量 `C.x :: C ⇒ A ⇒ D`（C 区文件）；它的名字的检查照 5.3、5.4。

### 7.9 函数包与 inductive

- 函数包的数据只在定义函数的块里可用，中间不能隔带 `(in …)` 的命令。
- `fun` 的自动的终止性证明在定义函数的块里照常。
- `termination` 必须写在定义函数的那个块里、在 `function` 之后。
- `fun_cases` 只在定义函数的块里、对不用 `\<S>` 的函数可用；用到 `\<S>` 的函数处处不能用（stock 的 locale 同样）。
- `inductive_cases` 在块里可用，得到的规则先是 concept 前提、再是主前提（concept 树 083d286，测试 `tests/Methods/Methods_Test.thy`）。
- `inductive_simps` works in a block, also in the one that defines the predicate: the equation is stored with the concept premise once, and its local form has none
  (concept tree 75e3a7f; tests in `tests/Methods/Methods_Test.thy`, `contrib/concept` 51f866b).
- `inductive_set` and `coinductive_set` in a block give their rules in set form (concept tree 75e3a7f; the same tests).
  - After the defining command, the conversion rule of a set defined in a block is not in `inductive_set`'s data:
    a later `[to_set]`, `[to_pred]` or `mono_set`, or an `inductive_set` that uses the set around its own recursive set, does not convert it.
    A user's `[pred_set_conv]` on the stored rule warns. 【未签】
- 块里 `fun` 定义的函数不能直接执行：它的等式带着 `C ?\<S>` 前提，在实例上得到的等式也被代码生成拒绝。
  行得通的写法：在块里用 `primrec`；把 `fun` 写在块外、结构作参数；或在实例上定义一个常量、给它自己的 `[code]` 等式。
- A predicate with the conjunct `C \<S> ∧` (7.7) cannot be run by the code generator, nor a definition that calls it:
  `value`, `by eval` and `export_code` stop with `No code equations for ring`.
  - On a concrete instance one states the equation without the conjunct:
    `lemma [code_unfold]: "comaximal⇘ring_tc⇙ I J ⟷ (∃a∈I. ∃b∈J. a + b = (1 :: int))"`.
    The instance must be a constant without a numeral in it, and each predicate that is called needs its own equation.
  - Signed by the owner 2027-01-02 (the plan of 7.7, 2.4 item 5; run on a copy of the library: `measure/MEASUREMENTS.md` section E, same directory).
- 从已有的定理推出新定理的命令（`simps_of_case`、`case_of_simps` 等）不设 7.5 的标记，结果会再贴一次 `C ?\<S>`；用到时逐个在这些命令里打开标记。

### 7.10 不支持的用法（文档里写明；代码里不检查、不报错）

- 块与 instance context 里证明不用块的假设的 `interpretation`（instance context 的假设是实例的规则的那一个前提；instance context 的部分作者 2026-12-14 约 07:25 UTC 同意写进来，经 C 区）。
  - 块里对 stock 的 locale 的 `interpretation` 照 stock：到块结束为止的本地的 interpretation。
  - 证明不用块的假设时，它的定理再经 `lemmas`、`declare` 或 bundle 登记，或作为留下的 attribute 的参数（7.5），存成带不带前提 `C ?\<S>`，取决于那条证明怎样跑（例如并行与否）；
    两种都是正确的定理。
  - 用户可以开或不开并行证明，两种运行方式都必须支持；所以不被支持的是这种 interpretation 的用法，不是某种运行方式。
  - 用户文档的文字见 12.27。
- 块与 instance context 里的 `typedef`（用户文档的文字见 12.27）。写了之后 `typedef` 本身成功，定理带 `C ?\<S>`；
  之后同一个块里对它的 `copy_bnf`、`setup_lifting` 会失败。
- Unnamed contexts nested in a block or in an instance context are supported (7.3). The first item of this list holds there too:
  an interpretation whose proof does not use the assumptions of the block and of the nested contexts is not supported.
- 块里的 `simproc_setup`。
- 交给在 `global_form` 之下运行的命令一条依赖块的假设的 fact（7.7）。
  - The same with an assumption of a nested context: `definition d where d_eq [unfolded HC]: …`, where the fact `HC` has that assumption, fails with Isabelle's internal THM error.
    Write `lemmas d' = d_def[unfolded HC]` after the definition.
- 在定义函数的块之外、或隔了带 `(in …)` 的命令之后写 `termination`。
- 块里登记的 `[transfer_rule]`：存下的 global form 带前提 `C ?\<S>`，`transfer` 不用这样的规则，也不报错，目标里的那个常量原样留着；块里与实例上都如此。
  - 导入不为 `transfer_rule` 做副本。实例上要用，自己登记消掉前提的那一份：`lemmas [transfer_rule] = C.r[OF 实例的 concept fact]`。
  - 块里的 `transfer` 默认泛化目标里的全部自由变量，`\<S>` 也在内，泛化之后目标与块的假设脱钩；写 `transfer fixing: \<S>`。
  - 实测（2026-12-16，12-14 构建的 Concept heap）：块里 `dbl_transfer [transfer_rule]: "rel_fun (=) (=) (λx. op x x) dbl"` 在块里与实例 `zm` 上都没有换掉 `dbl`；
    另登记 `mon.dbl_transfer[OF zm]` 之后，实例上换成了 `op⇘zm⇙ x x`。

### 7.11 块里别的命令

- `global_interpretation` 与不带名字的 `sublocale` 报错（12.26），在它们的证明结束时报。
- stock 里五处问"当前的 target 是 theory 还是 locale"的代码，在块里都按"两者都不是"；其中 `time_fun` 在块里不能用，写在块外可用。
- 块里别的要自己开块的命令（`instantiation`、`class`、`locale`、嵌套的 `concept`、有名字的 `context D begin`）得到 stock 的 `Bad context for command`。

### 7.12 打印

- target 印三行，`fixes` 与 `assumes` 两行不缩进（instance context 同样，C 区文件 16.8）：
  ```
  concept ordered_group
  fixes \<S> :: "'a ordered_group"
  assumes "ordered_group_axiom": "ordered_group \<S>"
  ```
- `concept` 命令结束时、`context C begin` 时、`print_context` 时印；`lemma (in C)` 不印。
- header 的假设不列在 `assumes` 下面，免得被读成块里的本地的假设。
- 交互模式下，这三行之后接 D 区的符号列表，没有标题，没有可列的时不接；`print_context` 也是。批构建不印列表（D 区文件 8.7）。
- `print_concept C` 按名字印 concept `C` 由什么构成（作者 2026-12-14 批）：
  - 印的是由存下的数据重新合成的，不是声明的原文。
  - 收 concept 的名字，短名、长名都收；不是 concept 的名字时报 Isabelle 名字空间的 `Undefined concept: "foo"`，带位置。
  - 一切项在 `C` 的块的上下文里印，结构写 `𝒮`；所以印出的与在哪里问无关。
  - 在块里印的项（`assumes` 的命题、`instances` 的 `if`）里，等于块的某条 term binding（2.5）的项的子项印成 `?x`，与块里印任何项相同。
    - `show_term_bindings` 固定开着，不随 theory 或问的地方的设置。
    - `?x` 各是什么，由输出末尾的那几行写明（下面）：二者都取 `C` 的块的 term binding，所以输出里的每个 `?x` 都在这份输出里有定义。
    - 认的是项相等，不是 header 的写法：header 里照原样写出的项也印成 `?x`；两条 term binding 的项相同时印哪个名字由绑定的先后定。
    - 【作者 2026-12-30 12:05:19 UTC：「其实我觉得 折回，末尾列 可能更好？你觉得呢？」，12:06:05 UTC：「同意；全部接受」，连同固定开着这一处；
      两个 Fable agent 的报告 `concept_A_print_concept_abbrevs_2026-12-30/fable_decision_report.md`、`fable_fold_decision_report.md`】
  - 头一行：`concept`、类型参数、名字；有 major parent 时接 `= ` 与加引号的 parent 的类型。
    只因 `(no_type_reuse)` 才拥有自己的类型的，照声明的写法印出 `(no_type_reuse)`。
  - component：一个平坦的列表，缩进两格；major chain 上的祖先的在前，各 concept 之内照 header 的先后；不标来自哪个 concept。
    - 普通的 field 与 view 都在其中，一律写短名：`短名 :: "在块里写它得到的值的类型"`。
    - 代表这一项的符号标在后面，照 mixfix 的写法，下标照 D 区 2.3 插在第一个定界符之后：`mult :: "'a ⇒ 'a ⇒ 'a" (infixl "*⇘𝒮⇙" 70)`；几个符号并排；名字本身不标。
    - view 印声明时写的 concept（`'a comm_group`，不印展开之后的类型），后接 `where`，各条照存下的样子印。
    - major view 的 projection 与 composite name 不列：它们没有短名，读入时自动补上。
  - `assumes`：只列 `C` 自己 header 里的假设，每条 `名字: 命题`；继承来的不列。
    - 命题在块里印，开头的 `C 𝒮` 不印，变量不带 `?`；不印 attribute。
    - 一个名字下几个命题时，每个命题各占一行，都带这个名字。
  - `instances`：此处看得见的、在 `C` 的块里定义的 nested concept instance，每个以 `- ` 开头，其余的行缩进两格：
    `短名: "concept 的类型" where …`，各条写出 source 与没被 source 覆盖的字段；`if` 列条件，在块里印；`for` 列变量。
    - 整个结构由一个项给出的实例照命令自己的写法印（作者 2026-12-14 批）：在实例自己上认出的 `others = t`、`= t`
      印成 `- full: "'a group" = sub⇘𝒮⇙ carrier`。
    - 实例按短名的字母序。
    - `if` 里的结构子句照命令自己的写法印 `K: "'a comm_monoid"`：写的 concept，不展开（作者 2026-12-14 批）。
  - `where` 的右边（component 的与实例的）在没有 implicit structure、只固定 `𝒮` 的上下文里印，所以写出结构：`carrier = carrier⇘𝒮⇙`、`mult = (*⇘𝒮⇙)`。
  - `other symbols`：块里生效、不代表上面任何一行的符号（如 ring 的 `+`），照 D 区符号列表的版式（D 区文件 8.7）；类型自带的那一条不列。
  - 最后是 `C` 的块的 term binding：D 区符号列表末尾的那几行（D 区文件 8.7），与 `print_concept_notations C` 末尾的逐字相同。
    - 列哪些：块里绑着的全部，`C` 自己的与从各个 parent 拿到的，同名只有一条，就是块里读 `?x` 得到的那一条（2.5）；不标来自哪个 concept，与 component 相同。
    - 不列：子句的 `where` 写的（不出那个子句，2.5）；header 里被写在后面的同名 `+ abbrevs` 盖住的；nested concept instance 的 instance context 里的。
    - 版式照 D 区：顶格，没有标题；第一条以 `abbrevs ` 开头，其余与第一条的变量对齐，不写 `and`，项不加引号，项里不把子项印成 `?x`。
      这几行不照下一条的子句的排法。没有新的文字。块里没有 term binding 时不印。
    - 做法：`Concept_Notation.abbrevs_lines ctxt (Concept_Notation.abbrevs ctxt)`，`ctxt` 是印别的各节用的那个块的上下文；它们用 A 区导出的 `Concept_Package.block_abbrevs`。
    - 例：`mz` 的 header 写了 `+ abbrevs ?C = carrier and ?N = "{x ∈ carrier. x ≠ 𝟬}"`，`mzc` 是 `"'a mz" + unit :: 'a + abbrevs ?C = "carrier - {unit}" + assumes …`：
      ```
      concept 'a mzc = "'a mz"
        carrier :: "'a set"
        mult :: "'a ⇒ 'a ⇒ 'a" (infixl "*⇘𝒮⇙" 70)
        zero :: "'a" ("𝟬⇘𝒮⇙")
        unit :: "'a"
      assumes
        unit_in: unit ∈ ?N
        sq: x ∈ ?N ⟹ x * x ∈ ?C
      abbrevs ?C = carrier - {unit}
              ?N = {x ∈ carrier. x ≠ 𝟬}
      ```
    - 【作者 2026-12-30，同上一条的出处】
  - 一个子句（`where`、`assumes`、`if`、`for`）只有一项时，关键字与这一项写在同一行；几项时关键字独占一行，各项缩进两格。没有内容的节不印。
  - 不印：`C` 的实例（`print_instances_of_concept`）、声明生成的 fact（`print_theorems`）、块里的 lemma 与 definition。
  - 例（示意；假设 order 有 `carrier` 与带符号 `≤` 的 `le`，group 的块里定义了 `sub`）：
    ```
    concept 'a ordered_group = "'a group"
      carrier :: "'a set"
      mult :: "'a ⇒ 'a ⇒ 'a" (infixl "*⇘𝒮⇙" 70)
      one :: "'a" ("𝟭⇘𝒮⇙")
      inv :: "'a ⇒ 'a" ("_⁻¹⇘𝒮⇙" [1000] 999)
      ord :: "'a order" where carrier = carrier⇘𝒮⇙
      norm :: "'a ⇒ real"
    assumes mono: x ≤ y ⟹ z * x ≤ z * y
    other symbols
      infix ‹≤› 50    'a ⇒ 'a ⇒ bool  ↝  order.le (ordered_group.ord 𝒮)
    ```
    ```
    instances
    - sub: "'a group" where
        carrier = H
        mult = (*⇘𝒮⇙)
        one = 𝟭⇘𝒮⇙
        inv = inv⇘𝒮⇙
      if
        closed: ⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H
        one_in: 𝟭 ∈ H
      for H :: "'a set"
    ```

### 7.13 同名的 locale

- 声明 concept 时不为同名的 locale 发 warning，不绑占位的 fact。
- concept 的目标是完全取代 locale 系统；与库里的 locale、class 同名不算问题。
- 没有调用 `Locale.hide_all` 的 theory 里：
  - concept 叫 `order`、`ring`、`lattice`、`field` 时，`context order begin` 打开的是 concept；要 class 写 `context Orderings.order begin`。
  - concept 没有而 locale 有的带前缀的名字（`monoid.intro`、`monoid.left_neutral`）在 theory 层读成 locale 的定理。
  - 与 Main 的常量同名的谓词（`monoid`、`group`、`semigroup`、`comm_monoid`）在目标里印成带 theory 名的长名，如 `Lib.monoid G`；这是已接受的。
- 调用过 `Locale.hide_all` 的 theory 里（第 10 节）：locale 的短名都没有了，concept 的谓词印作 `monoid G`，`monoid.left_neutral` 不再读成 locale 的定理。

## 8. 填 concept 前提（A 区负责的那一步）

- xOF、`of_concept`、导入、B 区向前的那一半共用一个填 concept 前提的函数（上下文、前提的序号、规则、fact）。
- 它匹配并换谓词，不只是代入一个结构变量：
  - 同一个类型里沿 `concept_entailment`，也沿 user-registered entailment，照搜索读 parent 边的读法（B 区文件第 30 节）；
    `concept_entailment` 本身仍只存定义给出的 entailment，user-registered entailment 另存在 concept 的数据里（contrib/concept 6af53be）；
  - 跨类型时，structure term 外面那串 projection 由类型层给，谓词沿登记在 projection 上的规则走。
  - 例：`monoid.assoc[xOF g]`，`g: group G`，填进去的是 `?S := group.monoid G`。
- 只走"后代的 fact 填祖先的前提"这一个方向；前提的谓词是变量（`?C ?G`）时照 `OF` 原样合一。
- 填 `concept (…)` 前提时，用 `concept (V t) ≡ concept t` 把 structure term 头上的 major chain 上的 projection 全部去掉，再不改写地匹配。
  - 例：给的 fact 是 `monoid (group.monoid (group.sub G H))` 时照样填得上 `concept (group.sub ?G ?H)`。
  - 前提的参数是变量（`concept ?S`）时去到变量的类型为止：是 sort `concept` 的类型变量时全部去掉（`?S := t`）；
    是某个 concept 的类型时，填进去的是结构外面套上从它的类型到那个类型的那串 projection。
- xOF 与 `of_concept` 对 concept fact 的行为完全一样；两者都不做 case 分解（导入也不做），用模式写的 field 的值在结果里原样留着。
- xOF 留着规则的 case 标签，如 Isabelle 的 `of`、`where` 用 `Rule_Cases.save` 留着，按填掉的前提改（作者 2026-12-26：「xOF 和 xwhere 也是」，所提的做法「可以」）：
  - 填掉 consuming number 数到的一条前提，数减 1；fact 自己的前提留在那个位置上，也算进这个数。
  - 填掉一个 case 的前提，这个 case 连同它的假设名去掉；fact 自己的前提留在那个位置上，case 名为空（Isabelle 不为空名建 case），后面的 case 名仍对着各自的前提。
  - 结论读成规则时结果没有前提，不留 case 标签。
  - 第一条 concept 前提由副本改标签（E 区文件），以后各条沿 parent 边填时照上面改。
- 填完之后的改写（selector Simpset，含 `rewrites` 等式）调 E 区做副本的函数，不另写。
- `r[of_concept "P"]`：先用 `concept_fact` 证出 `P`，再照 xOF 的做法用它填 `r` 的第一条 concept 前提。
- 填不上时：
  - 前提与 fact 都是谓词为常量的 concept fact，而 fact 的 concept 给不出前提的 concept（沿 parent 边与 user-registered entailment 都到不了）：
    报 12.24 的第一句（`of_concept` 用第二句）。这里的后代沿 major parent 往下数，隔几代都算，refinement 也算；
    只把前提的 concept 当作带名字的 view 的（`ordered_group G` 对 `order ?S`）也报这一句。
  - 其余情形交给 `OF` 自己的报错。
  - `r` 根本没有 concept 前提，`of_concept` 报 12.24 第三句。
  - xOF 给的 fact 比位置多、或一条 fact 填不进它的位置：12.25。

## 9. 哪些东西做 concept

- concept 只给结构：有成分（尤其函数类型的成分）、要在其上发展 background theory、要有专属的 notation、实例是有名字的对象。
  monoid、group、ring、module、group_hom 都是。
- 结构之间的关系，三条路：
  1. 从属的构造（子群、正规子群、理想、商群、商环）：写成它所在的 concept 的块里的 parameterized concept instance。"H 是 G 的子群"就是 `group (group.sub G H)`。
  2. 双方平等、关系自身带实体（同态、同构、嵌入，实体是那个映射）：写成 concept，每一方是一个 view，映射是普通的 field；继承由内容决定。
     - 库里的同态是一条 major chain：`hom`、`semigroup_hom`、`monoid_hom`、`group_hom`，`group_hom` 的 major parent 是 `monoid_hom`（搭法在类型层文件）。
     - 不想要这条链的库可以直接在两个群上声明，没有 major parent：
       `concept ('a, 'b) group_hom = G : "'a group" + H : "'b group" + ι :: "'a ⇒ 'b" + assumes hom: … and into: …`。
     - 例：`concept ('a, 'b) group_emb = "('a, 'b) group_hom" + assumes inj: "inj_on ι (monoid.carrier G)"`（projection 由读入时的那一步补上，D 区文件）。
  3. plain definition：通常以多个 concept 的对象为参数的谓词，而且在它之下不会有要当作 local theory 对待的东西（没有要在它的上下文里陈述的 lemma）。
     一旦需要上下文，就按前两条写。
- 块里 definition 出来的导出的常量（`Units`、`center`）是那个 concept 的内容，谈它们的 lemma 就在那个 concept 的块里。

## 10. 隐藏已有的 locale

### 10.1 入口

- 目的：把 Isabelle 里已有的 locale 隐藏起来，名字让给 concept；type class 照常能用。
- 只给 ML 接口，没有 Isar 命令：
  - ML 函数 `Locale.hide_all`：隐藏调用时当前的 theory 里已有的全部 locale。用户写 `setup ‹Locale.hide_all›`。
  - 配置选项 `hide_class_locales`（默认 `false`）：打开之后，此后每条 `class` 命令替 type class 建出来的 locale，一建好就隐藏。
    用户写 `declare [[hide_class_locales]]`；在 theory 层打开的，import 这个 theory 的 theory 里也开着。
  - 两者互不牵连：ML 函数只管调用时已有的 locale，选项只管此后 `class` 建的 locale。
  - 另有 `Locale.hide`：按全名隐藏一个 locale。
- 不受影响：
  - type class 本身：`'a::order`、`class`、`instantiation`、`instance`、`subclass`、class 的体里写的 `definition` 与 `lemma`。
  - interpretation 的结果（`add.left_neutral`、`sum.cong`、`add.monoid_axioms`）：名字不隐藏。

### 10.2 隐藏什么

- 一个 locale `L` 的名字共四类，全部隐藏：
  1. locale 自己的名字（`Groups.monoid`）；
  2. 声明 locale 时定义的谓词常量与它们的定理：`Groups.monoid`、`Groups.monoid_axioms`、`monoid_def`、`monoid_axioms_def`、`monoid.intro`、`monoid_axioms.intro`、
     `monoid.axioms`；class 的谓词 `class.C` 与 `C.intro_of_class`；
  3. 在 `L` 的 target 里定义的常量与 abbreviation，在哪个 theory 定义的都算（`Orderings.ord.max`、`List.ord.lexordp`）；
  4. 在 `L` 的 target 里存下的定理，含 class 声明时它的 `assumes`。
- 在 `L` 的 target 里声明的类型（如 `typedecl`）也算。
- class 只隐藏 locale 这一侧（常量 `Orderings.ord.max`）；type class 这一侧（`max`，即 `Orderings.ord_class.max`）与 type class 的名字空间不动。
  class 的体里证的 lemma 同样：locale 一侧的那条隐藏，type class 一侧的那条不动。
- locale 的参数（`fixes`）没有全局的常量，无所谓隐藏。

### 10.3 隐藏到什么程度

- 每个名字只能写、也只印成带 theory 名的全名：能写 `Groups.monoid`、`Groups.monoid.left_neutral`、`Orderings.ord.max`；
  不能写 `monoid`、`monoid.left_neutral`、`left_neutral`、`ord.max`、`comm_monoid_set.F`。
- 比 stock 的 `(open)` 严：`(open)` 留下的 `monoid.left_neutral` 会与 concept `monoid` 自己的定理撞。
- 隐藏一个名字是一个函数，三步，凡要隐藏的地方都调它：
  1. 全藏（常量、fact、类型、locale 的名字空间）；
  2. 给它起一个别名，别名就是它的全名，每一段 qualifier 都是 mandatory；
  3. 在 feature `search_visibility` 里把它设为两侧都 invisible。
  - 对同一个名字再做一次，结果不变。
- 后果：
  - `context order begin`、`lemma (in order)` 不再找到这个 locale：有同名的 concept 时打开的是 concept（名字先在 concept 的名字空间里解析，7.1），
    没有时报 stock 的 `Undefined locale`。`interpretation monoid …` 只查 locale 的表，报 `Undefined locale`。
  - 写全名仍然可以：`context Orderings.order begin` 打开 class，`interpretation Groups.monoid …` 照 stock。
  - concept 的谓词印作 `monoid G`。

### 10.4 怎样知道一个名字属于哪个 locale

- 不按名字的样子认（`Finite_Set.finite.induct` 是 inductive 的，不是 class `finite` 的）；在名字产生时记下。
- 每条记录有 locale 名、theory 的 long name、一段 serial 区间、一个可以没有的路径。
- 一个名字属于 `L`，当且仅当有 `L` 的一条记录，使这个名字在名字空间里的那一项：serial 落在区间里；theory 的 long name 等于记录的 theory；
  记录有路径时，全名以路径加 `.` 开头。
- 记录在三处产生：声明 locale 时（不带路径）；`class` 存 `intro_of_class` 的前后（不带路径）；
  打开与关闭 locale、class 的 target 时（路径是 target 的 background naming，`lemma (in L)` 也算一次）。
- 记录按 theory 建索引；判断一个名字的代价与记录的总数无关。算出一组 locale 的名字要扫一遍常量、定理、类型的名字空间，只在 10.5 的时刻扫。

### 10.5 什么时候隐藏

- 不变式：每个 theory 里，每个被隐藏的 locale 的每个名字都隐藏了。在四个时刻保持：
  1. `Locale.hide_all`：这一组是 theory 里已有的全部 locale；另把"调用过 `hide_all`"设为真。
  2. 选项开着时的 `class` 命令：存完 `intro_of_class` 之后、打开 class 的体之前，隐藏新 class 的 locale。
  3. 被隐藏的 locale 的 target 关闭时，隐藏这个 target 新产生的名字；在关闭之前，这些名字仍能用短名写。
  4. theory 合并之后：合并会让一边隐藏、另一边没隐藏的名字又露出来，所以对"在某个 parent theory 里被隐藏、不是在每个 parent theory 里都被隐藏"的 locale
     在 theory 开头补隐藏一次，用合并后的记录算出名字，一定结束。
     各个 parent theory 对被隐藏的 locale 意见不一的 theory 都有这一步，典型的是 import 了隐藏过的 theory、又 import 了别的库的 theory 的每个用户的 theory；
     这一步要扫一遍名字空间再隐藏全部名字。
     实测：要把全部 locale 再隐藏一遍时，Main 上 243 个 locale、5549 个名字一次约 0.19 至 0.24 秒，Main 加 Multiset 约 0.15 至 0.18 秒；每个这样合并的 theory 开头付一次。
     调用 `hide_all` 的 theory 自己已经 import 了这些库 theory 时，之后 import 它与这些库的 theory 只剩一个 parent theory，不合并，不付。
- 隐藏是单向的，不提供恢复。

### 10.6 声明新 locale 的命令

- 调用过 `Locale.hide_all` 的 theory 及它的后代里，`locale`、`experiment`、HOL-Statespace 的 `statespace` 报错（12.30）。
- 检查在读用户文本的那个声明 locale 的函数里，`locale`、`experiment`、`statespace` 调的是它；`class` 调的是收已检查过的输入的另一个，不受影响。
- 只看 theory 的数据里的布尔值"调用过 `hide_all`"，不看选项，也不看被隐藏的 locale 的集合；对一个没有 locale 的 theory 调 `hide_all` 也禁。
- 只开了选项、没调 `hide_all` 的 theory 里，这三条命令照常可用。
- 使用已有的 locale 的命令保留，写全名可用：`interpretation`、`context … begin`、`lemma (in …)`、`interpret`、`sublocale`。

### 10.7 检索

- 检索的工具不给出被隐藏的名字。
- 语义检索还不给出命题里提到被隐藏的常量的定理，也不给出 locale 本身；
  `find_theorems` 与 Sledgehammer 仍给出 interpretation 的结果（`sum_def`、`add.monoid_axioms`）。
- 后果：
  - 在建在被隐藏的 locale 上的上下文里，语义检索仍列出继承来的局部的定理，但不再给出"它是某个模板定理的实例"那条说明。
    这样的定理没有自己存下的解释，那条说明是它唯一的文字；所以它只按名字列出（没有陈述、没有解释），按默认的分数排。
  - 语义检索不改写文字，已经存下的语义解释不变：看得见的实体存下的解释与源文本里，仍可能提到被隐藏的名字。
  - 隐藏过 locale 的 theory 里此后做的解释：被隐藏的实体与提到被隐藏的常量的定理不解释；解释别的实体时，被隐藏的常量不作为注解交给做解释的 agent
    （受影响的只有 Main 之外的 locale 的常量，Main 的常量本来就不注解）。
- 检索的可见性是单独的 feature `search_visibility`，放在 concept 正下方（feature 的次序在公共文件）。
  - 它分两侧，每个名字两侧分别设：find_theorems 一侧（`find_theorems`、`find_consts`、Sledgehammer 的候选）；语义检索一侧。
  - 本区只把被隐藏的 locale 的名字设为两侧都 invisible；提到它们的定理不给出，是语义检索一侧的事。
- stock 用 `(open)` 隐藏的名字（`List.product`、`List.coset`、`Set.member`、`Map.empty`、`Finite_Set.fold`）不当作被隐藏的，照常检索得到。

### 10.8 别的命令

- `print_locales` 不列被隐藏的 locale，`print_locales!` 列出全部。
- `locale_deps` 不画被隐藏的 locale，每个点的 parent locale 只留在要画的集合里；所以建在被隐藏的 locale 上、自己没被隐藏的 locale 画成没有 parent locale 的点。
- `print_locale`、`print_interps` 写全名照常。
- 不用 concealed，所以 completion、`print_theorems`、`thm_deps` 照 stock。
- 找不到 locale 时都是 stock 的报错；新的用户可见的文案只有 12.30 一句。

### 10.9 ML 接口、数据、代码的位置

- `Locale.hide_all: theory -> theory`；`Locale.hide: string -> theory -> theory`（一个 locale，按全名）；
  `Locale.hide_class_locales: bool Config.T`（`"hide_class_locales"`，默认 `false`）。
- 不提供"某个名字是否被隐藏"的判断：检索的工具问 `search_visibility`。记录用的函数只给声明 locale、声明 class、命名 target 的代码用，不对外。
- theory 的数据：每个 locale 的记录（合并取并）；被隐藏的 locale 的集合（取并）；"调用过 `hide_all`"（取或）；
  要补隐藏的 locale 的集合（两边的并，再并上两边"被隐藏的集合"的对称差）。不存被隐藏的名字：只由记录算出。
- 代码在 concept 的 Isabelle 树里：`locale.ML`、`named_target.ML`、`expression.ML`、`class_declaration.ML`。
- 已知的限制：
  - locale 的定义在 theory 的 axiom 表里另有一条，不隐藏（Isar 里不能按名字引用 axiom）；
  - 不经声明 locale 的函数、`class`、也不在 `L` 的 target 里为 `L` 产生的名字不记录，所以不隐藏（HOL 里没有找到这样的代码）；
  - 用户给被隐藏的 locale 的名字起的别名留不住：再隐藏这个名字时（theory 合并后补隐藏，或之后的 `Locale.hide`、`Locale.hide_all`）别名被去掉，不出声；
    在被隐藏的 locale 的 target 里新产生的名字，它们的别名到 target 关闭时去掉。要短名就另起一个（`abbreviation`、`lemmas`）。
- 测试里没有直接断言"各 parent theory 隐藏了同一组 locale 时，开头不再补隐藏"：隐藏的数据不导出。
  这里出错的代价只是这样的 theory 各多补隐藏一次（约 0.2 秒）；合并后名字仍隐藏这一点有测试。

## 11. 对 Pure 的改动与 ML 接口

### 11.1 Pure（通用，不认识 concept）

- `Named_Target` 的通用的扩展点：外部的包登记另一种命名的 target（naming、setup、operations）；名字解析先问一个钩子，认不得再当 locale；
  退出与重开保留整个 target。
- 通用的 `Hooks` functor。
- 重新登记定理的标记 `Local_Theory.redeclaring`（7.5）：`lemmas`、`declare` 与 bundle 的两处设它；导出 stock 的存定理的函数。
  stock 的 theory、locale、class 的 target 行为不变。
- xOF 经 Pure 的钩子调到 session `Concept`（钩子的形状在公共文件）。
- theory 层存定理的函数末尾的一个钩子 `Generic_Target.Theory_Noted`，与 `clasimp.ML` 导出的 `Clasimp.iff_classical`：导入用（E 区文件）。
- 隐藏 locale 的改动见 10.9。
- lookup chain 对 fact、bundle、attribute、method 的短名的支持在 feature `default_fact_qualifiers` 里，它在 concept 之下，不在 concept 自己的树里。
- header 的 term binding（2.5）用 feature `abbrevs_element` 的 Isar `abbrevs`（`Parse_Spec.abbrevs`、`Expression.check_abbrevs`、`Variable.bind_abbrev`），
  它是 concept 的 Isabelle 树的第三个 base，不在 concept 自己的树里。
- 登记常量的钩子 A，`Local_Theory.Local_Const_Names`：参数是一个 local theory，
  要自己管这里的常量的短名的包，交回登记一个常量的函数（照写的 binding 与 mixfix、常量），否则交回 `NONE`。
  在 background theory 里建常量的包（`localized_record` 的 `record`）问它（7.7）。读名字的钩子 B 是 `Proof_Context.Short_Name_Consts`，归 D 区（D 区文件）。
  两个钩子在 concept 的 Isabelle 树 0d4a2b7。
- For nested contexts (7.3, 7.5), in the concept tree 74b7b4b:
  - `Rule_Cases.context_prems` and `put_context_prems`: a tag on a theorem, how many of its premises stand in front because an unnamed context was left.
    `Rule_Cases` adds it to the number that an attribute writes, where that number is not negative; nothing else reads it.
  - `Assumption.resume_all`: a context with everything back in force that `global_form` has put aside, to ask whether a level assumes something.

### 11.2 `Concept_Package` 给别的区的接口

- `Declared`：一个钩子，参数是 concept 的名字，状态是 theory；concept 声明完时调。导入从它读 header 假设与它们的规则。
- `Noted`：一个钩子，状态是 `local_theory`，参数是 `{concept, kind, facts}`（facts 是这次存进 theory 的带名字的定理与它们的 attribute 的源文本）；
  定理存进 theory 之后调它，只对 concept 自己的 target（块、`(in C)`、`context C`），instance context 不调。
  导入在这里记 note、处理各个 import site，并做块在自己的结构变量上的那一次导入。
- `Defined`：见 7.7。A 区对钩子 A 的应答也经它登记，所以 record 的字段在 D 区那边与块里的定义一样。
- `Block_Printed`：一个钩子，参数是块的 `local_theory`，状态是接在 target 印的几行之后的 `Pretty.T` 的列表，从空的起；
  concept 的块与 instance context 都调。每次打开块、每次 `print_context` 都调，批构建里也调，所以应答要先判断印不印。D 区在这里接符号列表（7.12）。
- `Header_Symbols`：一个钩子，参数是 concept 的全名、它自己的 field（带类型与 mixfix）与它自己的 qualifier，照 header 的次序，状态是 theory；
  类型造出之前调。D 区在这里登记 field 的写法，使 header 的项照这个 concept 将来的表读（2.1、7.7）。
- `For_Variables`：一个钩子，参数是上下文、照写的关键字与照写的 `for` 变量，状态是 `unit`；固定这些变量之前调。D 区在这里拒绝 `(structure)` 与 `\<index>`（1.4）。
- `Header_Reading`：一个钩子，参数是 concept 的全名，状态是读 header 的上下文与各子句里各条假设的名字和命题（parse 过、封闭、没检查）；
  全部子句 parse 完、检查任何一条之前调一次。D 区在这里建这个 concept 的表，交回的上下文用来检查各子句，交回的命题代替写出的（2.2）。
- `Header_Checked`：一个钩子，状态是 `unit`；全部子句检查完之后调，交给它 `Header_Reading` 交回的上下文、concept 的全名、结构 `S`，
  与各条假设的名字（带位置）和命题，正是 `define` 拿到的那些：检查过、封闭、写在 `S` 上，照 header 的次序。
  D 区在这里比较它按写出的形状认出的假设与这个 concept 的表（设计 D 第 6 节，12.3 的报错）。
- `header_assumes: theory -> string -> Attrib.fact list`：声明时存下的、还带着声明性的 attribute 的 header 假设。
- `header_rules: theory -> string -> thm list`：包替 header 假设加的 `C ?S ⟹ A ≡ True`，各带它那条假设的名字的提示；
  变量的编号不归零，所以 `simp del: C.a` 删得掉它（假设是关系时；各种形状都可写 `simp del: C.a[THEN Eq_TrueI]`）。
- `note_fact`（在一个已声明的 concept 名下存一个 fact，不挂 attribute）、`item_rules`（保留名）、`view_facts`（各个 `q.concept` 与定理 `concept (C.q ?S)`）。
- 名字的检查：`check_constant`、`check_fact_name`、`check_instance_name`、`check_family_name`、`check_reserved_name`；strict mode 的开关 `strict_mode`。
- `printed_const`：报错里引一个常量时用的写法，照 `extern_const`；后来的常量占去了它的全部短名时印它的全名。D 区的报错也经它印（`contrib/concept` 02ee787）。
- lookup chain：`parent_chain`、`qualifiers`、`recorded_prefixes`、`record_prefix`（唯一的写入处）。
  concept 声明、concept 的块或 instance context 打开、实例的声明结束、导入绑有名字的副本（E 区）时经它记。
- 填前提：`fill_concept_premise: Proof.context -> int -> thm -> thm -> thm option`；
  `refuse_fill: Proof.context -> {first: bool} -> Position.T -> int -> thm -> thm -> unit`；`no_concept_premise: Proof.context -> thm -> 'a`。
- `conjoined_concept_facts`：判合取里面的 `C K`（D 区与 C 区共用）。
- `declare'`：给以数据声明 concept 的调用者（TAT）。`declare` 就是什么都不加的 `declare'`。
  - 它收的 header 里，`assumes` 子句（连同 `for` 与 `where`）与 `abbrevs` 照书写的先后放在 `elements` 里（`Assumes`、`Abbrevs`）。
  - 假设读完之后、attribute 执行之前，逐条问调用者要加哪些 attribute：给它检查假设时的上下文（结构在那里是固定的变量，绑着这条假设看得见的 term binding）、
    这条假设的名字，与它的命题（已封闭，写在结构上）。
  - 加的 attribute 照写出的那些检查，排在写出的之后；结果与写在 header 里相同。
  - 每条假设交回 `undeclared`（每个命题里命令自己封闭的变量，`_` 与 `for` 的变量除外，在检查过的命题上判，所以继承来的名字不在其中）、
    `unused_for`（每个命题里不出现的 `for` 变量）与 `added`（调用者加的 attribute）。
- `Global_Facts`：global form 的 fact（定理与它留下的 attribute，参数已随定理导出）。
  只有 `transform`（定理与参数经同一个 morphism）与 `export`（块的导出）做得出；`morphism` 是块往 theory 的导出，定义 bundle 用它；
  `leaving` 是离开一个假设着 `A` 的上下文的 morphism，fact 照"已有的 fact"的规则（header 用它）；`dest` 只读；只有 `store`、`declare` 作用它（7.5、7.6）。
  `to_level` is the morphism from the working context to a nested level that assumes or defines something (7.3). `A` is a term in all of them.

## 12. 用户可见的文案（逐字）

通用的规则：行末不带句号；叫用户去做什么的那句以 "Please" 开头；名字、项在会读歧义的地方加双引号；`⌂` 表示附位置；
面向用户说 component，不说 field、view、projection、mapping。

### 12.1 Bad syntax：concept

```
Bad syntax⌂. The correct syntax of concept is:
  concept 'a ordered_group = "'a group"
    + ord: "'a order" where carrier = carrier
    + norm :: "'a ⇒ real"
    + assumes mono: "x ⊑⇘ord⇙ y ⟹ x * z ⊑⇘ord⇙ y * z"
    + assumes nonneg: "0 ≤ norm x" and zero: "norm x = 0 ⟷ x = 𝟭" for x
    + abbrevs ?sq = "λx. x * x"
    + assumes square: "norm (?sq x) ≤ ?n + ?n" for x where ?n = "norm x"
The parent has no name; every component and every assumption has one
```

### 12.2 Bad syntax：concept_instance（与 C 区共用）

```
Bad syntax⌂. The correct syntax of concept_instance is:
  concept_instance int: group where carrier = "UNIV"  mult = "(+)"  one = "0"  inv = "uminus"
  concept_instance (in group) sub: group
    where carrier = H (transparent)
          mult = mult (transparent)
          one = one (transparent)
          inv = inv (transparent)
    if closed: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H" and one_in: "𝟭 ∈ H"
    for H :: "'a set"
Every if clause has a name
```

- 作者 2026-12-18 批准这一版（`(transparent)`，每条等式一行），代码在 C 区的 5e18241。

### 12.3 major parent 的类型不是 concept 的类型

```
The parent type "'a list" of concept "foo" must be a concept type, such as "'a group"
```

### 12.4 field 或 view 的名字与沿 major chain 继承来的名字重合

```
The name "carrier" is already bound to "monoid.carrier" in concept "monoid"
Concept "foo" inherits this name and cannot define it again
Please use a different name
```

### 12.5 `where` 的路径找不到 component

```
The component ord: "'a order" of concept "og" has no component named "foo"⌂
Its components are "carrier", "le"
```

- 第二行只列真正的 field 与 view（这个 view 的 concept 的 field 与 view，含它从 major chain 继承来的）；major chain 上的名字不进清单。
- 只有一个时：`Its component is "carrier"`。
- 这个 view 的 concept 有 major parent 时，清单后面加半句，说直接的 major parent 叫什么：
  ```
  The component g: "'a group" of concept "X" has no component named "foo"⌂
  Its components are "carrier", "mult", "one", "inv"; its base is named "monoid"
  ```
  单数时：`Its component is "carrier"; its base is named "carrier_struct"`。
- 一个 field 或 view 都没有时：`It has no components`；有 major parent 时：`It has no components; its base is named "foo"`。
- 路径不止一层时，`The component ` 后面写走到出错的那个结构为止的完整的路径，冒号后面是那个结构的类型，第二行列同一个结构的 field 与 view：
  ```
  The component v.ord: "'a order" of concept "X" has no component named "foo"⌂
  Its components are "carrier", "le"
  ```
- 写了 `super`，或在 concept 没有 major parent 的 view 上写了一个 concept 的名字，用同一句，名字填用户写的那个。

### 12.6 已被 view 的 concept 自己定死

```
The component "x.ord.carrier"⌂ is already specified by "og2" itself as "UNIV"; it cannot be specified again
```

（路径从新 concept 算起，接上用户给这个 view 起的名字；`by` 后面是定死它的 concept。）

### 12.7 同一个 component 给了两次

```
The component "ord.carrier"⌂ is specified twice
```

```
The component "og.carrier" is specified twice: by "og.carrier" and by "og.ord.carrier"⌂
```

### 12.8 类型不符（major chain 上的那个 view 整个由一个项给出时同一句）

```
The component "og.ord.le"⌂ expects type "'a ⇒ 'a ⇒ bool", but the assigned value "λx y. x" has type "'a ⇒ 'a ⇒ 'a"
```

```
The component "g.monoid"⌂ expects type "'a monoid", but the assigned value "carrier" has type "'a set"
```

### 12.9 用了排在后面的名字、没有定义的名字

```
The assignment of the component "ord.carrier"⌂ uses "add", which is not defined yet. Please move "add" before "ord"
```

```
The assignment of the component "carrier"⌂ uses undefined constant "foo"
```

### 12.10 类型没定下来

```
The assignment of the component "ord"⌂ needs a type annotation on the term "undefined"
```

```
The assignment of the component "carrier"⌂ needs type annotations on the terms "{}", "[]"
```

### 12.11 循环引用

```
The assignment of the component "ord.carrier"⌂ uses "ord" itself, which is a circular reference
```

### 12.12 保留的 component 名

```
Illegal component name "others" in concept "foo": this name is reserved
```

（保留的是 `others`、`\<S>`、`ambient`、`of_concept` 与 `rewrites`。）

### 12.13 常量名已被占用

```
The constant name "group" is already bound to the constant ordered_group.group
```

（也用在 composite name、field 的常量、view 的 projection 上，如 `The constant name "monoid" is already bound to the constant ring.monoid`。）

### 12.14 名字已绑在系统造的 fact 上

```
The name "group" is already bound to the fact ordered_group.group: ordered_group ?S ⟹ group ?S
Please use a different name
```

（fact 的项照 D 区的打印规则印，major view 的 projection 隐藏。）

### 12.15 命名规则 R1 至 R5

R1（第二行的名字是 concept 名加 `_struct`）：
```
You cannot name a component as "carrier"⌂ as it is the name of the concept itself
Please use a different name for one of them, for example "carrier_struct" for the concept
```

R2（第二行的名字是 concept 名加 `_struct`）：
```
You cannot name a concept as "mult"⌂ as it inherits a component of this name from the concept "semigroup"
Please use a different name, for example "mult_struct"
```

R3：
```
Illegal concept name "others"⌂: this name is reserved
```

R4：
```
You cannot name a concept as "monoid"⌂ as this name is reserved for its monoid part
Please use a different name
```

R5（直接的 major parent、经 projection 到达的祖先、经 refinement 才到达的祖先，三种情形同一句）：
```
You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of "X"
```

### 12.16 `equality`

```
You cannot name a component as "equality"⌂ as it is reserved for a fact of the concept "bigroup"
```

### 12.17 `item_rules`

```
The name "item_rules" is reserved and cannot be used as the name of an assumption
You cannot name a component as "item_rules"⌂ as it is reserved for a fact of the concept "twin"
The name "item_rules" is reserved and cannot be used as the name of a theorem
```

（第一句给 header 假设；第二句给 view；第三句给块里的 lemma 与在 concept 里声明的实例。）

### 12.18 遮住声明时造出的 fact

warning：
```
The theorem name "group"⌂ hides the existing fact ordered_group.group⌂
```

strict mode 下报错：
```
The theorem name "ord"⌂ hides the existing fact ordered_group.ord⌂
Please use a different name
```

（第一个 `⌂` 指新名字，第二个指被遮住的 fact 声明的地方；nested concept instance 的名字同样用这两句。）

### 12.19 实例名、family 名是 concept 的名字

```
You cannot name an instance as "monoid"⌂ as it is the name of a concept
```

```
You cannot name a family as "ring"⌂ as it is the name of a concept
```

### 12.20 假设重名（header 的 `assumes` 与实例的 `if` 子句共用）

```
The name "closed"⌂ is already used by another assumption⌂: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H"
```

```
The name "G"⌂ is already used by another assumption⌂: "group G"
```

先用了这个名字的那一条在一个名字下写了几个命题时，照书写的先后用逗号隔开：
```
The name "a"⌂ is already used by another assumption⌂: "x = x", "y = y"
```

### 12.21 header 的假设读不下去

```
The assumption "a"⌂ uses "ordered_group" itself, which is a circular reference
```

```
The assumption "fin"⌂ needs a type annotation on the term "UNIV"
```

```
The assumption "a"⌂ is not a formula of HOL: "PROP P"
```

用户明写的、不是类型参数的类型变量，用类型层的这一句：
```
Extra type variable 'b in concept "foo": every type variable must be a type parameter of the concept
```

### 12.22 `ambient` 保留（`if` 子句，与 C 区共用）

```
The name "ambient" is reserved and cannot be used as the name of an assumption
```

### 12.23 `concept_selector`

```
No selector equation for "monoid.mult G"
```

```
Not a concept fact: "?t = ?t"⌂
The expected form is "C t", such as "group int.group"
```

### 12.24 一条 fact 填不上规则的 concept 前提

xOF：
```
"group G"⌂ cannot fill the premise, which needs a fact of "ring" or of a descendant of it
```

`of_concept`：
```
"group G"⌂ cannot fill the rule's first concept premise, which needs a fact of "ring" or of a descendant of it
```

规则根本没有 concept 前提：
```
The rule "?t = ?t" has no concept premise at all
```

### 12.25 xOF 自己的两句

```
xOF is given 1 fact, but the rule "True" takes none
xOF is given 3 facts, but the rule "A ⟹ B ⟹ C" takes at most 2
```

```
"3 ∈ UNIV"⌂ cannot fill premise 2, which is "?x ∈ monoid.carrier ?S"
```

### 12.26 块里的 `global_interpretation` 与 `sublocale`

```
global_interpretation cannot be used in concept "monoid"
Please use interpretation instead, whose facts last until the end of this context, or write global_interpretation outside the concept
```

```
sublocale cannot be used in concept "monoid": a concept is not a locale
Please use interpretation instead, whose facts last until the end of this context
```

### 12.27 用户文档里的五段（讲块的那一节）

> Inside a concept block or an instance context, `typedef` is not supported. A type cannot depend on the structure of the block, so nothing is lost by writing the `typedef` before the block.

> Inside a concept block or an instance context, an interpretation whose proof does not use the assumption of the block is not supported. It is neither checked nor reported.
> When a fact of such an interpretation is declared again by `lemmas`, `declare` or a bundle, the stored theorem may or may not get the premise `C ?S`,
> depending on how the proof of the interpretation was run (for example, in parallel or not).
> Write such an interpretation outside the block, or use `interpret` inside a proof; a lemma proved from its facts is not affected.

> Inside a concept block, a fact taken by its name is the stored theorem, `C ?S ⟹ …`. An attribute that compares its argument with the theorem, such as `cong "R"`, therefore refuses an argument that mentions the structure of the block.
> Take the local form first: `declare foo [of_concept _, cong "R"]`, or in a proof `note foo [of_concept _, cong "R"]`.

> A record defined inside a concept block or an instance context is used there as at the theory level.
> Its fields are written by their bare names, both as selectors (`px r`) and in the record syntax (`⦇px = 1, py = 2⦈`, `r⦇px := 1⦈`, `⦇px :: nat, py :: nat⦈`).
> A mixfix annotation on a field is a notation of the concept, like that of a definition in the block.
> The other constants of the record have no bare names. Write their long names, also inside the block: `C.px_update`, `C.p.more`, `C.p.make`, `C.p.fields`, `C.p.extend`, `C.p.truncate`.
> Where the structure of the concept is not available, write the long name of a field: `C.px r`, `⦇C.px = 1, py = 2⦈`, `r⦇C.px := 1⦈`. In the record syntax, a structure marked inside the same term does not provide the field names.

> Inside a concept block or an instance context, an unnamed context (`context fixes H assumes sub: "H ⊆ carrier" begin … end`) works as it does inside a locale.
> A fact proved there is used under its short name without handing over the assumption, and a constant defined there that depends on `H` is written without `H`.
> After the `end`, the fact has the assumptions of the context as premises, used or not, and the constant takes `H` as an argument; a mixfix given at its definition is gone.
> An attribute written on a fact in such a context stays in force after the `end`, on the fact with these premises. For a rule that is meant for the context alone,
> leave the attribute out and name the rule where you use it (`blast intro: foo`), or open a further context `context notes foo [intro] begin … end`.

（`C` 换成文档里例子的 concept 名，`p` 换成 record 名。第四段由 Fable agent 起草（7.7），等 record 在块里做好再放进用户文档。）

### 12.28 `concept` 命令结束时的常量清单

```
Defined the new constants
  ordered_group :: "'a ordered_group ⇒ bool"
  ordered_group.group :: "'a ordered_group ⇒ 'a group"
  ordered_group.monoid :: "'a ordered_group ⇒ 'a monoid"
  ordered_group.ord :: "'a ordered_group ⇒ 'a order"
  ordered_group.norm :: "'a ordered_group ⇒ 'a ⇒ real"
```

### 12.29 target 的打印

见 7.12。

### 12.30 隐藏 locale 之后声明新 locale

```
Locales are disabled and replaced by the concept command
```

## 13. 还没有实现的部分

没有。

## 14. 已接受的代价

声明：
1. 每条 header 假设都必须有名字，所以不能写 `assumes [simp]: "…"`。
2. `(no_type_reuse)` 的 concept：major parent 的一个结构不能直接当它的结构用，要经一个实例（1.5）。
3. concept 不能以 locale 作 parent；locale 不能以 concept 作 parent，也不能导入 concept（3.1）。
4. 两条假设里同名的、没有用 `for` 声明的自由变量各自定类型，与 locale 不同（2.2）。
5. `+` 项与 header 的项里，块里声明的类型要写长名（1.2、2.2）。
6. quickcheck 对 concept 类型的变量不可用（3.4）。
7. 命名规则 R1 至 R5 让用户失去的三样（5.1）。
8. view 用 `where … = \<S>` 写"本结构还满足另一个 concept"时，那个 concept 的 lemma 在这个 view 上复制一份，去重认不出（2.3）。
9. `print_locales` 里看不到 concept（4.1）。

块：
10. 祖先的 fact、parent 边的 fact、view 的 fact 不挂 `[intro!]`，`blast`、`fast`、`safe` 关不掉它们（7.2）。
11. 块里只用 global form：`by (rule assoc)` 留下 `group \<S>`，要再写 `rule group_axiom`，或由 `concept_fact`、`simp`、`auto` 关掉（7.3）。
12. 块里的每条声明都对整个 theory 以及 import 它的 theory 生效，块关了还在（7.6）。
13. Unnamed contexts nested in a block are supported since `contrib/concept` a63ce53 (7.3). What they cost after their `end`:
    - A fact is stored with all assumptions of the nested contexts, used or not. `fpow.simps` of a function defined there cannot be used by plain `simp` outside where `?H` occurs in the premise alone.
    - `lemmas z = mon.m[OF _ sub]`, written inside with the long name, is stored with the concept premise twice (7.5).
    - Whether a fact of an `interpretation` there, declared again, gets the premises depends on how the proof was run, where the proof uses no assumption (7.10).
    - Declarations stay in force: `declare [[…]]`, `[simp]`, `[simp del]` (7.6).
    - A rule with `[intro]` stays in the claset of the theory with the assumption as a premise (`⟦mon ?\<S>; ?H ⊆ mon.carrier ?\<S>; ?x ∈ ?H⟧ ⟹ …`), and `blast` may not end with it.
      The way out is in 12.27.
    - Signed by the owner 2027-01-01 15:54 UTC (「这些代价我都签收」).
14. 用户自己把 `C \<S>` 写进陈述时，存下两个 concept 前提（7.5）。
15. 块里 `lemma foo` 证完印本地的陈述，`thm foo` 给 global form（7.5）。
16. 块在自己的结构变量上做的副本没有名字，证明里的 `auto del:` 删不到（7.5，E 区文件）。
17. 块里 `fun` 定义的函数不能直接执行（7.9）。
18. `simps_of_case`、`case_of_simps` 一类命令的结果多贴一次前提（7.9）。
19. `termination` 必须写在定义函数的那个块里、在 `function` 之后，中间不隔带 `(in …)` 的命令（7.9、7.10）。
20. `fun_cases` 只在定义函数的块里、对不用 `\<S>` 的函数可用；用到 `\<S>` 的函数处处不能用（7.9）。
21. Withdrawn: `inductive_simps` works in blocks since concept tree 75e3a7f, `inductive_cases` since 083d286 (7.9).
22. `time_fun` 在块里不能用（7.11）。
23. 短名照 lookup chain 读带来的：靠前的前缀遮住靠后的与全局的名字，不出声（7.4）。
24. 与 Main 的常量同名的谓词，在没有隐藏 locale 的 theory 里印成带 theory 名的长名（7.13）。

隐藏 locale：
25. 被隐藏的 locale 的 target 里新产生的名字，到 target 关闭时才隐藏（10.5）。
26. 隐藏不能撤销（10.5）。
27. `locale_deps` 把建在被隐藏的 locale 上的可见的 locale 画成没有 parent locale 的点（10.8）。
28. 语义检索的前两处后果（10.7）。
29. theory 合并后，在某个 parent theory 里被隐藏、不是在每个 parent theory 里都被隐藏的 locale，在 theory 开头再隐藏一遍（10.5）：
    这一组是 Main 的全部 locale（243 个、5549 个名字）时约 0.15 至 0.24 秒，每个这样的 theory 一次。
30. 隐藏的两处已知的限制（10.9）：locale 的定义在 axiom 表里的那一条不隐藏；不经声明 locale 的函数、`class`、也不在 `L` 的 target 里为 `L` 产生的名字不隐藏。
31. 用户给被隐藏的名字起的别名，再隐藏时不出声地去掉（10.9）。
32. 没有测试直接断言"各 parent theory 隐藏了同一组 locale 时，开头不再补隐藏"（10.9）。
- 第 29 至 32 条：作者睡前授权 Fable agent 决策，由一个 Fable agent 签收。

块里的 record（7.7）：
33. 只有字段有短名：`px_update f r`、`p.make` 之类在块里也要写 `C.px_update`、`C.p.make`。
34. record 没有登记的常量不与 concept 的常量比名字：concept 有叫 `make`、`more`、`fields`、`extend`、`truncate` 的 component 或定义时，
    长名 `C.make` 被 record 的同名常量占去（theory 层的 record 对 `T.make` 也是这样）。
- 第 33、34 条：Fable agent 受作者委托定块里的 record 时接受（2026-12-16）。

header 假设的 attribute（4.1、4.5）：
35. header 里一条说 `S` 本身的 parent 边标了 `[concept_intro]` 或 `[concept_extraction]` 时，登记一条被定义性的 entailment 遮住的重复 entailment，不报 redundant 的 warning（4.5）。
36. `[cases type]` 或 `[induct type]` 加在一条规则上，规则说的变量的类型是 concept 的类型参数（header 假设或块里的 lemma 都一样）：key 是类型变量，
    于是此后整个 theory 及 import 它的 theory 里，对任何类型的 `cases x` 都先选这条规则，而不是那个类型自己的；与 stock 在 theory 层这样声明相同（在 locale 里则只在 locale 内）。
    办法：不加这个 attribute，写 `cases x rule: C.ct`。细化第 12 条。
- 第 35 条：作者 2026-12-23 选「接受」。第 36 条：Fable agent 受作者委托签收（2026-12-23，`concept_A_registration_2026-12-23/decision_fable_2.md`）。

`print_concept` 的 term binding（7.12）：
37. 印出的 `?x` 不一定是 header 写的那个：两条 term binding 的项相同时，印哪个名字由绑定的先后定（header 处处写 `?g`，最后又写 `?z = "?g"` 时印 `?z`）。
38. term binding 的项是一个 field 时（`?C = carrier`），命题里每处 `carrier` 都印成 `?C`，header 里照原样写的也是。
39. term binding 的项是一个结构时（`?M = "group.monoid \<S>"`），运算印成带下标的 `*⇘?M⇙`。
40. 同一份输出里两种印法：`assumes` 与 `if` 的命题把子项印成 `?x`；D 区的符号列表、`other symbols` 与末尾的那几行不印成 `?x`。
41. 末尾的那几行在 `print_concept C`、`print_concept_notations C` 与 `context C begin` 三处都印。
42. 末尾的那几行不分自己的与继承来的，不标来自哪个 concept；header 里被盖住的 `+ abbrevs` 与子句的 `where` 不列，要看只有读声明的原文。
43. 同一份输出里两种排法：`assumes` 等照 7.12 的子句排法，末尾的那几行照 D 区的对齐。
44. 时间：每条 term binding 多印一个项，`print_of` 每次都算（TAT 在每次声明之后调它，只用其中的 component）。
    量到的（单线程，CPU 时间的中位数，每格 202 次，机器空闲、load 1.7 至 3.7；`concept_A_print_concept_abbrevs_2026-12-30/timing_report.md`）：
    - 自己的 10、50、100 条：`print_of` 多 0.8、4.6、7.5 ms（原来 1.5、2.9、3.6 ms）；声明本身约 75、80、105 ms。
    - 继承来的 10、100 条：多 1.1、12 ms（原来 1.1、3.3 ms）；声明本身约 57、62 ms。
    - 没有 term binding 时不变。多出的时间几乎都是印各条的项（`abbrevs_lines`）；排版成字符串不另外多花。
- 第 37 至 44 条：作者 2026-12-30 12:06:05 UTC「同意；全部接受」。

## 待定

1. dot 写法推后到启用的时候，届时一起定的四件：块里 `declare [[dot_syntax]]`、`[[dot_field …]]` 作用到哪里；块里 field、view 与 definition 的 dot 访问何时登记；
    用户在块里写 `[[dot_field …]]` 算不算支持；块里的 `record` 登记什么。

## 已知、暂未签收的代价

1. `[OF …]` 里用 global form 的 fact 时，存下两个 concept 前提（7.5）。
2. `copy_bnf` 对 quotient 类型走的那条路用到上下文的 simpset，与 `global_form` 的判据不符（7.7）。
3. 块里声明的 attribute 或 method 用了内建的名字（`standard`、`simp`）时，在 lookup chain 上有这个 concept 的各个块与 instance context 里取代内建的那个（7.4；C 区文件）。
4. 块在自己的结构变量上导入（7.5）：别的 import site 可能多做出重复的 classical 副本（E 区文件 3.9）。
5. header 假设上的 attribute 先作用在照写出来的假设上（4.5）带来的：
   - `OF` 填假设自己的前提：`r_imp [OF TrueI]: "True ⟹ rx x x"` 可行；想用 `[OF th]`（`th : C t`）填 `C ?\<S>` 的不再可行，声明之后写 `C.r_imp[OF th]`。
   - `of`、`where` 数假设自己的变量：`[of a b]` 的第一个位置不再是结构；在 header 里代换结构或类型参数（`[of t]`、`[where \<S> = t]`、`[where 'a = nat]`）不再可行。
   - `rotated`、`unfolded`、`simplified`、`folded` 不碰 `C ?\<S>`：`[unfolded C_def]` 不再展开这个前提。
   - 没有前提的假设上 `dest`、`elim`、`sym`、`dest!`、`elim!` 被拒绝，不再以 `C ?\<S>` 作主前提接受它们。
   - 同一个 attribute 写在假设上与事后按名字用，效果不同：`C.r_imp[OF TrueI]` 面对的是 `C ?\<S>`。
   - attribute 里 `[of t for z]` 的 `z` 不能与 field、view 同名，也不能叫 `\<S>`（`Duplicate fixed variable`）。
   - 改写定理的 attribute 打的 tag（`[tagged …]`）不保留（块里相同）；报错里印的是照写出来的假设；同一条 warning 可能报两次。
   - 参数里 field 的短名指这个 field，view 的短名指 `?\<S>` 的这个 view（`two = l: "'a kc" + r: "'a kc" + …` 里的 `l` 是 `two.l ?\<S>`），
     theory 里有同名的常量时也是这样（那个常量在参数里写不到短名）。
     例：field `rx`、`ry` 是两个关系，写在说 `rx` 的假设上的 `[cong "ry"]` 被拒绝（结论不是关系 `ry` 的命题），不再不出声地把它登记成 `rx` 的。
   - 时间：这个做法整条约 2 至 2.5 ms，至多是一次声明（约 170 至 200 ms）的 1.2%；
     其中量到的增量，即声明性 attribute 在丢掉的 theory 上下文里多作用的那一次，0.3 至 0.4 ms。
6. 通往谓词 `concept` 的那一行不起名（4.2）：
   - `C t ⟹ concept t` 这一步没有 fact 可引；要它作定理时经 `concept_fact`、xOF 或 `of_concept`，没有 major parent 的 concept 也可以从 `C_def` 得到。
   - "系统生成的 concept intro rule 都有名字"带着范围读：声明时登记进 intro table 的规则。
7. header 假设里的 `(is …)` 不起作用（1.4）：
   - `(is …)` 不能为后面的假设简写一个项；要简写，写 term binding（2.5）。
   - 报错是 Isabelle 的句子：说的 "context element" 不是 concept 文案里的词，也不告诉用户去掉 `(is …)`。
8. header 的 `for`（1.4、1.6、2.2）带来的：
   - `for` 之后的变量表写错时报 Isabelle 的原话，不报 concept 的 Bad syntax：`for x x` 报 `Duplicate fixed variable(s): "x"`；
     `for` 后面直接写 `begin` 报 `Outer syntax error⌂: name expected, but keyword begin⌂ was found`。
   - `for` 之后接着写假设（`… for x and b: "Q x"`）时，`⌂` 指在 `b` 后面的 `:` 上，不在 `and` 上：`b` 先被读成第二个变量。
   - header 的 `for` 变量上不能写 `(structure)`；要一个 mark 管一个子句的每条命题，就在要它的命题里各写一次。
   - 每个子句一次类型检查，有 `for` 的子句多固定一次变量。量到的（同样的 16 条假设写成 16 个子句对 1 个子句，一次声明约 210 至 230 ms）：
     不带 `for` 时差在波动之内；每个子句都带 `for` 时每多一个子句约 0.9 ms，16 个子句多 6%。
   - 一条命题的 mark 可以经共用的 `for` 变量的类型改变同一子句里别的命题的读法：
     `a: "… x ⊗ y …" and b: "… x * x …" for x` 里 `a` 的 mark 定下 `x :: 'a`，`b` 里裸写的 `*` 就照这个类型读。
   - `for` 变量与 field、view、`\<S>` 同名时不出声地遮住它们：
     `+ assumes a: "0 ≤ norm x" for norm x` 说的是对一切 `norm`、`x` 都有 `0 ≤ norm x`，不成立，这个 concept 是空的。
9. 块里留下的 attribute 的参数随定理导出（7.5）带来的：
   - 把项参数留下来、在块里当具体的项用的声明，在定义它的块里拿到的是带 `?\<S>` 的项，与重开的块里相同。
   - 以 fact 作参数的声明，用到块的假设的那条 fact 在块的各层也带前提 `C ?\<S>`。
   - 按名字取到的 fact 上写说到 `\<S>`、又要与定理对上的参数（`declare foo [cong "rx"]`，证明里的 `note` 相同），被拒绝；先取 local form（7.5、12.27）。
     报错说出结论实际是哪个关系：`This rule is about the relation "rx\<^bsub>\<S>'\<^esub>", not about the relation "rx":`，下一行是规则（extended cong 1864d51，已合并进 concept 的 Isabelle 树）。
   - fact 参数里再写的改写定理的 attribute 不随参数导出，在每一处重新执行、重读自己的参数（stock）：
     `[recorded_fact refl[of rx]]` 在 theory 那一处把 `rx` 读成自由变量，`[recorded_fact foo[of_concept _]]` 在 theory 那一处被拒绝。
   - `for` 里有、子句的命题里都没有的变量不出声地收下，类型写的是什么都一样（与 `lemma … for x` 相同）：
     `+ assumes a: "0 ≤ norm y" for x :: 'b` 收下，本想写 `y` 却写了 `x` 的人得不到提示，不是类型参数的 `'b` 也不报；
     同一个 `'b` 写在命题里的 binder 上（`"∀x :: 'b. 0 ≤ norm y"`）报 `Extra type variable`（12.21）。
10. The conversion rule of a set defined in a block is not in `inductive_set`'s data after the defining command (7.9):
    a later `[to_set]`, `[to_pred]`, `mono_set`, or an `inductive_set` around it does not convert the set; supporting it needs `inductive_set` to accept conditional conversion rules.
11. Nested unnamed contexts (7.3), three limits told to the owner 2027-01-02:
    - An attribute of a `definition` that is given a fact with an assumption of the nested context fails with an internal error (7.10).
    - Numbers inside `template [...]` and `concept_export [...]` count such an assumption as an ordinary premise (7.5).
    - `[consumes n]` written after the `end` on the copy that a `named_theorems` attribute took inside counts one more for each such assumption.

