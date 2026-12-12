# concept：`where` 左边用名字指 major parent 那部分；命名规则；`(no_type_reuse)`【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_A_DECLARATION.md` 与 `CONCEPT_DESIGN_T_TYPE_LAYER.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

- 维护：concept E。这是一份专题计划：它动的是 A 区、类型层、C 区的规定，通过之后由各区的维护会话照第 8 节改各自的计划。
- 来由：作者 2026-12-09 09:39:05 UTC 问「现在所有 concept 的 super 都有名字了是吗？那么我们在 where clause 中还需要 the super keyword 吗？是否可以直接用其名字来访问/specify？」；
  10:32:06 UTC「那么现在还有未决问题了吗？没有的话请你单独写一个计划，然后走方案评审」。
- 状态（2026-12-09 16:57 UTC）：设计已定，文案都已批，没有待定问题；已过方案评审；已实现。
  第二次方案评审（`wf_f0a45f80-1b8`）判"照列出的改动改后通过"；作者 12:41:12 UTC「改法都同意，请继续」；改过的几节由一个 reviewer 复查，判"带更正通过"，更正已改入本稿。
  各区的计划与公共文件已照第 8 节改（concept A1、B2、C、D、concept 0、concept E 各改各的），改动由四个 Opus agent 对照本文件校对过。
  代码已照第 9 节实现：`contrib/concept` `7c30518`，concept A1（类型层、命令）、concept C（实例命令）、concept E（导入的测试与一处注释）的改动合成一个提交
  【作者 2026-12-09 15:53:29 UTC「下令 where 左边的名字和命名规则由 A1 和 C 做，(no_type_reuse) 由 A1 做」；16:54:28 UTC 在 concept A1 的会话里「批准提交与推送」】。
  第 1 节说的是实现之前的做法，第 9 节是当时列的实现要点。
- 标法：【已定】作者已批；【已定：作者提出，concept E 赞同】作者以建议或问句提出、concept E 赞同、作者此后确认或没有改口。
- 词义以公共文件 `CONCEPT_PLAN_INDEX.md` 第 0 节的术语表为准。parent 只指 major parent，header 里带名字的项叫字段；"视图"是内部的词，不进用户可见的文字。
  refinement 照设计（`CONCEPT_NO_EXTENSION_PLAN.md`）第 0 节，本计划第 5 节改它的定义。
- 本文件里的事实都是读代码与读计划得来的，没有一条是跑出来的；代码读的是 `contrib/concept` 的 `ed7c95f`。

## 0. 本质

一个节点里"major parent 那部分"今天在 `where` 的左边叫 `super`。它在项里已经有名字：视图常量 `group.monoid`，隔层的合成名 `group.semigroup`。
本计划让 `where` 的左边用这些名字的末段（`monoid`、`semigroup`）指那部分，取消 `super`。项的写法、`where` 的右边、D 区的规定都不变。它有三部分：

1. **`where` 左边用名字**（第 3 节）：`SA: "'a semigroup" where carrier_struct = A`，取代 `where super = A`。
2. **命名规则**（第 2 节）：保证一个节点上的名字两两不同，第 1 部分因此没有歧义。
3. **`(no_type_reuse)`**（第 5 节）：没有新叶子的 concept 默认沿用 major parent 的类型；写了这个选项就造自己的类型。

第 3 部分与前两部分互不依赖，可以分开实现。

贯穿的例子：

```
concept 'a carrier_struct = carrier :: "'a set"
concept 'a semigroup = "'a carrier_struct" + mult :: "'a ⇒ 'a ⇒ 'a" + assumes …
concept 'a monoid = "'a semigroup" + one :: 'a + assumes …
concept 'a group = "'a monoid" + inv :: "'a ⇒ 'a" + assumes …
concept 'a comm_group = "'a group" + assumes …                         （refinement，与 group 同一个类型）
concept 'a ordered_group = "'a group" + ord: "'a order" where carrier = carrier + assumes …
```

## 1. 现在的做法

1. **`super`**（A 区计划 3.5）：`where` 左边的一个路径段，指"这个节点所属 concept 的 major parent 那部分"。
   - 节点的 concept 拥有自己的类型时，它是节点经 major parent 的视图看到的节点；是 refinement 时，它就是整个节点、按 major parent 的 concept 看；没有 major parent 的 concept 的节点没有这一段。
   - 它不是项：右边不能写（作者 2026-11-16）。
   - 代码：`Concept_Type.resolve` 先在节点的字段里找这一段，找不到而这一段是 `super` 时走到 major parent，一段走一步。
     另有几处直接拿段与字符串 `"super"` 比，或按段数算走了几步：`concept_type.ML` 的 `read_given`、`gives_directly`、`mapped_leaf`、`define_instance` 里的两处；
     `concept_instance.ML` 的 `super_only`、`super_layer`（一段走一步），以及按路径的段数排先后的那一处。
   - `super` 真正起作用只在路径的末尾（把那部分整个用一个项给出）。到某个叶子的路径用不着它：沿 major 链继承来的字段在节点上直接写得出（`cm.carrier`）。
   - 一个实例里几条只由 `super` 组成的子句值相同时，记作来源的是段数最少的那条，与书写的先后无关（`define_instance`；C 区计划 5.4）。
2. **`where` 的右边**（A 区计划 2.1、3.5；`read_given`）：左边是一个节点时，右边的类型可以是这个节点的类型，也可以是 major 链上更靠后代的类型；后一种由类型层套上到节点的类型的那串视图。
3. **那部分在项里的名字**（A 区计划 2.2；`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md`）：
   - 拥有类型的 concept `C` 到它的 major parent `P` 有视图常量 `C.P`（`group.monoid`）；
   - major 链上两个及以上视图的一串有合成名，是一个 abbreviation，名字是最外层那个视图的：`group.semigroup G` 就是 `monoid.semigroup (group.monoid G)`；
   - 一个视图一个名字：refinement 没有 major parent 的视图，经 refinement 才到得了的那一层没有另外的名字；
   - 这些名字都带着必选的前缀，没有短名：不能带着结构写成 `monoid⇘G⇙`，也不能在块里裸写。
4. **保留的字段名**：`super`、`others`、`\<S>`（A 区计划 10.1；`check_declaration`）。
5. **major 链上的名字已经部分保留**（A 区计划 2.6；`check_declaration`）：concept 自己的字段不能叫 major parent 的 concept 名，
   报 `You cannot name a component as "group"⌂ as it is reserved for the base of the concept "bigroup"`；refinement 也拦。
   合成名同样拦，报 `… as it is reserved for the monoid part of the concept "ring"`。
   经 refinement 才到得了的那几层不拦。例：`concept 'a X = "'a comm_monoid" + monoid :: 'a` 里的字段 `monoid` 今天不拦。
6. **没有拦的三种重名**：
   - 字段与它所在的 concept 同名，如 `concept 'a carrier = carrier :: "'a set"`。设计自己的例子在照本计划改之前就是这样写的（`CONCEPT_NO_EXTENSION_PLAN.md` 2.9 的 `hom = A: "'a carrier" + …`；公共文件里的 `carrier.carrier K`）。
   - concept 与它沿 major 链继承来的字段同名。
   - concept 与它 major 链上的另一个 concept 同名（要两个 theory 才写得出）。这时以这个名字为名的合成名都不登记（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.1）。
7. **拥有类型与否**（A 区计划 2.2、3.7；`concept_type.ML` 的 `declare`）：只有一处分支 `case (parent, bleaves)`。
   有 major parent 而没有新叶子的是 refinement，声明一个类型缩写（`Typedecl.abbrev_global`），打印时展开；别的情形调 `add_type` 造类型。
   "没有新叶子"包括两种：只加假设的；带名字的字段的叶子全由 `where` 给出的。

## 2. 命名规则

【已定。R1、R2、R3：作者 2026-12-09 11:08:51 UTC「1. 确认。错误文案中要提醒用户可以尝试加 `_struct` 后缀来 deconflict」。
R4、R5 随"更远的祖先的名字也是路径段"：11:24:23 UTC「赞同 where 左边也认更远祖先的名字」。五条一起：11:52:17 UTC「确认，请重写计划并送评审」。
问过"字段优先"能否取代它们之后：12:30:51 UTC「好的，我赞同继续要求不冲突」】

- **R1**：字段不能叫它所在的 concept 的名字。`concept 'a carrier = carrier :: "'a set"` 报错。
- **R2**：concept 不能叫它沿 major 链继承来的任何一个字段的名字。`concept 'a mult = "'a semigroup" + …` 报错，因为它继承了字段 `mult`。
- **R3**：concept 不能叫 `others`。`others` 在实例的 `where` 左边是保留的路径词，而 concept 名也出现在那个位置。
- **R4**：concept 不能与它 major 链上的任何一个 concept 同名。`concept 'a group = "'a Lib.group" + …` 报错。
- **R5**：字段不能叫它 major 链上任何一个 concept 的名字。直接的 major parent 与经视图到达的各层今天已经拦着（第 1 节第 5 条）；
  这一条把经 refinement 才到得了的也算上：`concept 'a X = "'a comm_monoid" + monoid :: 'a` 报错。
- 比的都是不带限定的名字（`Long_Name.base_name`），与现有的保留同一种比法。

**保证：一个节点上的名字两两不同。** 这里的名字指节点的字段，与它 major 链上各个 concept 的名字（不算节点自己的 concept）。

1. 字段与字段：现有的检查（header 各项之间不重名；继承来的名字不能再定义）。
2. 字段 `f` 与链上的 concept `Q`。设声明 `f` 的 concept 是 `X`：
   - `Q` 在 `X` 的上游：R5 用在 `X` 上；
   - `Q` 就是 `X`：R1 用在 `X` 上；
   - `Q` 在 `X` 的下游，于是 `f` 是 `Q` 继承来的字段：R2 用在 `Q` 上。
3. 链上的两个 concept：一个在另一个的上游，R4 用在下游的那个上。

**这些规则有三个目的**（作者 12:11:20 UTC 问「为什么仍然要求不冲突，目的仅仅是为了 where 这里没有歧义吗？」）：

1. `where` 左边的一个名字只指一样东西（第 3 节）。
2. 谓词不被同名的字段盖住。D 区现有的规定：concept 的短名同时是结构里的名字时，header 里以它开头的假设整条被拒绝、要写长名；在提供这个名字的块里这个谓词印成长名。
   字段与 concept 同名时，这落在这个 concept 自己与它所有后代的块里，而那里最常写的正是这个谓词。
3. 项里的名字不骗人。concept 叫 `carrier` 时，`semigroup` 到 major parent 的视图常量是 `semigroup.carrier`，看着像取集合，取出的却是一个结构；
   集合要写 `carrier.carrier (semigroup.carrier \<S>)`。改名之后是 `carrier_struct.carrier (semigroup.carrier_struct \<S>)`。

**用户因此得不到什么**：

- R1、R2：只有一个字段的 concept，concept 与字段最自然的名字往往是同一个；规则要其中一个改名。
  两种改法都行：给 concept 换名（`carrier_struct`），或给字段换名（`concept 'a topology = opens :: "'a set set" + …`）。
  HOL-Algebra 的根就是换了名的：`record 'a partial_object = carrier :: "'a set"`（`Congruence.thy:16`）。
- R3：不能有叫 `others` 的 concept。
- R4：不能在别的 theory 里的同名 concept 上再建一个同名的 concept。
- R5：字段不能叫它 major 链上任何一个 concept 的名字。

**例子里 major 链顶上那个 concept 的名字**【已定：作者提出，concept E 赞同】：各计划的例子里它改叫 `carrier_struct`。
作者 10:16:20 UTC 提了两个候选：「例如 `concept 'a carrier_st = carrier :: "'a set"` 或者 `concept 'a carrier_struct`？」；concept E 取后一个（`st` 看不出是什么的缩写），列在 11:08:51 UTC 他答「1. 确认」的那一条里。
这只是例子里的名字，系统不认识它；系统只在 R1、R2 的报错里拿 `_struct` 这个后缀举例。

## 3. `where` 左边用 major 链上的名字

【已定。用名字取代 `super`：作者 2026-12-09 11:08:51 UTC「2. 确认」。更远的祖先的名字也认：11:24:23 UTC「赞同 where 左边也认更远祖先的名字」。
只动左边：11:47:31 UTC「于是我们就只是特殊地给 where 加上 LHS 允许 major parents' name 这种特殊写法／然后 term language 不变，还是用 `group.semigroup`／
然后 where 的 RHS 是在 majore parents 上透明的，可以自动 truncate 你觉得如何？」；concept E 赞同并列成六点，11:52:17 UTC「确认，请重写计划并送评审」】

1. **段**：在一个节点上，它 major 链上任何一个 concept 的名字（不带限定）是一个路径段，指这个节点里那个 concept 那部分。
   - 直接的 major parent 的名字，意思与今天的 `super` 完全相同（第 1 节第 1 条的三种情形照旧）。
   - 更远的祖先的名字，意思是连着走几步：`ordered_group` 的节点上 `monoid = t` 与 `group.monoid = t` 是同一个意思，都取代今天的 `super.super = t`。
   - 没有 major parent 的 concept 的节点上没有这样的段。
2. **怎样走**：类型层走一条路径时，一段要么是节点的一个字段，要么是 major 链上一个 concept 的名字；后一种从当前的节点沿 major 链往上走到那个 concept，走到的节点就是那部分。
   从一个 concept 到它的 major parent 算一步，那个 concept 是 refinement 时也算。
   第 2 节的保证使这两种段不会同名，所以先查哪一种结果都一样。
3. **只沿 major 链走的路径**：走这条路径时每一段都沿 major 链走（没有一段是字段）。今天的规定里"只由 `super` 组成的路径"都读作它。
   它管到哪里，看沿 major 链走了几步，不看写了几段。今天凡是按段数或按路径长短算的地方（第 9 节第 2 条"用步数的"与"用走到的节点的"那几处；C 区计划 5.4 的"路径最短的那条"与类型层计划第 10 节的"路径最短的那一句"）都改成按步数：
   几条这样的子句值相同时，记作来源的是沿 major 链走的步数最少的那条（走到的 concept 离节点自己的 concept 最近，它管的节点最多），与书写的先后无关；
   步数相同（走到同一个 concept，如 `monoid = t` 与 `group.monoid = t`）时取先写的。
   例：`ordered_group` 的节点上 `group = t` 先于 `monoid = u`；`X = "'a comm_monoid" + …` 的节点上 `comm_monoid = t` 先于 `monoid = u`。这与今天的行为相同。
4. **`super` 不再特殊**：不是路径段，也不再是保留的字段名。写了 `super` 就是"没有这个 component"的那句报错。
5. **两处都照此**：header 的 `where` 与 `concept_instance` 的 `where`。除了这一段的写法，`where` 的语义一处不变，`others = t` 也不变。
6. **这些段就是项里那些名字的末段**：`monoid` 对应 `group.monoid`，群的节点上的 `semigroup` 对应 `group.semigroup`，正如字段 `mult` 对应 `semigroup.mult`。
   只有一处多出来：经 refinement 才到得了的那一层在项里没有另外的名字，路径段却两个名字都认。
   例：`X = "'a comm_monoid" + …` 的节点上，`comm_monoid = t` 与 `monoid = t` 指同一部分，项里只有 `X.comm_monoid`。

**右边不变**（这就是第 1 节第 2 条的现行规定；出处同本节开头）：
右边是一个项，那部分在右边照项的写法写。右边的类型是 major 链上更靠后代的类型时，类型层替它套上视图，所以下面两句读出同一个项（`\<S>` 是群时）：

```
where monoid = \<S>
where monoid = group.monoid \<S>
```

major 链上的名字不能在右边裸写：右边裸写的 `monoid` 仍只是谓词。

例：

| 现在 | 改后 |
|---|---|
| `SA: "'a semigroup" where super = A` | `SA: "'a semigroup" where carrier_struct = A` |
| `ord: "'a order" where carrier = carrier` | 不变（给的是字段） |
| `cm: "'a comm_monoid" where super = \<S>` | `cm: "'a comm_monoid" where monoid = \<S>` |
| `concept_instance int: ring where super = int_mult.monoid` | `concept_instance int: ring where monoid = int_mult.monoid` |
| `int: ordered_group where super.super = int_mult.monoid` | `int: ordered_group where monoid = int_mult.monoid`，或 `where group.monoid = int_mult.monoid` |

C 区照抄用户子句的报错随之读成 `Cannot define "int.ring"⌂ with "monoid = int_mult.monoid". The monoid part of "int.ring" must be "int.monoid"`，句子本身不用改。

## 4. 项的写法不变

【已定，作者 2026-12-09 11:47:31 UTC：「算了，我觉得还是用 `group.semigroup` 这些 abbreviations 好了最简单清晰」「然后 term language 不变，还是用 `group.semigroup`」；
11:48:25 UTC：「然后下标里还是要写 x *⇘group.semigroup G⇙ y」；11:52:17 UTC「确认，请重写计划并送评审」】

- 那部分作为项，写法就是今天的：视图常量 `group.monoid G`，合成名 `group.semigroup G`。它们留着，不改名。
- 它没有短名：不能写 `monoid⇘G⇙`，不能在块里裸写 `monoid`。项里裸写的 concept 名只有谓词一个意思。
- 带结构的写法里，结构是一个普通的项：`x *⇘group.semigroup G⇙ y`。
- D 区的规定一处不动：名字怎样读、static notation table 怎样建、视图怎样自动补上与隐藏，都照现在。
- 这取代作者同日 11:08:51 UTC 对"项里要不要短写"的答复（「应当允许 carrier_struct⇘𝒮⇙」「不要搞特殊」）；理由见第 6 节第一条。

## 5. `(no_type_reuse)`

**问题**【作者 2026-12-09 10:23:40 UTC：「我感觉本质问题是，我们是不是需要一个机制/语法来允许用户显示要求去创建一个新的类型，而不重用已有类型？」】：
一个 concept 有没有自己的类型，今天由"它存不存新叶子"决定，不由用户的意图决定。"只有 major parent 加几条假设"这一种形状对应两种意图：

- 同一种对象，多几条定律（`comm_group` 之于 `group`）。共用类型正是目的。
- 另一种对象，数据碰巧相同（建在集合族上的 `topology`；数据与 `monoid` 相同、想用 `+` 与 `0` 的加法幺半群）。应当是新类型。

第二种今天没有写法，只能加一个本来不需要的字段把类型逼出来。

1. **选项的名字与默认**【已定：作者提出，concept E 赞同；作者 2026-12-09 10:32:06 UTC：「`concept (new_type)` 会让人误解，建议 `concept (no_type_reuse)` 你觉得如何？」「赞同 默认不变」】：
   选项叫 `no_type_reuse`。不写它时一切照现在：没有新叶子的 concept 沿用 major parent 的类型。
2. **写法、效果、用不着时**【已定，作者 2026-12-09 11:08:51 UTC：「5. 确认」；他确认的是下面三点】
   - 写法：括号选项紧跟命令名，在类型参数之前，照 Isabelle 的 `typedef (overloaded)`、`record (overloaded)`：

     ```
     concept (no_type_reuse) 'a topology = "'a set carrier_struct" + assumes …
     ```
   - 效果：有 major parent、没有新叶子的 concept 写了它，就成为拥有类型的 concept；现有对拥有类型的 concept 的规定全部适用，不另设规定。
   - 写在本来就拥有类型的 concept 上（有新叶子，或没有 major parent）：接受，不起作用，不出声。
3. **"现有的规定全部适用"展开来是**（读代码与各区计划列的）：
   - 表示类型只有 major parent 的值这一个分量；类型照本名打印（`'a topology`）；
   - 有 major parent 的视图常量 `topology.carrier_struct` 与它上面各层的合成名，读取时自动补、登记成 coercion；
   - 有 `topology.equality`；它的类型是 type class `concept` 的实例，视图不动隐藏字段；
   - 有自己的 static notation table，可以盖住继承来的 notation（D 区：拥有类型的 concept 可以覆盖已有 key，不拥有的只能新增）；
   - 它的实例定义自己的常量（`int.topology`），不像 refinement 的成员那样只登记一条 fact；
   - 它不是 refinement。
4. **它不做什么**：不给继承来的字段改名（作者 2026-11-16「批准"不提供给 major parent 的字段改名的 syntax"」原样留着）。
   所以 `(no_type_reuse) 'a topology = "'a set carrier_struct"` 的开集族仍叫 `carrier`；想要自己的字段名，就给它自己的字段。
5. **用户付的代价**：从 major parent 的值到新类型的值要造一次（一个带 `carrier_struct = t` 的实例）；共用类型时没有这一步。
   反方向不受影响：major parent 的 lemma 经视图直接用，不复制。什么时候该用，写进 TAT 的使用说明（第 8 节）。
6. **refinement 的定义随之改**：refinement 是"不拥有类型、与 major parent 共用类型的 concept"；不写 `(no_type_reuse)` 时它就是不存新叶子的 concept。
   写了 `(no_type_reuse)` 的 concept 不存新叶子，却不是 refinement。按"存不存叶子"来定义 refinement 的地方要照改，位置在第 8 节。

## 6. 没有采用的

- **让那部分在项里有短名**（`monoid⇘G⇙`，块里裸写 `monoid`）：不做，项的写法不变（第 4 节）。
  那样 `monoid` 既是那部分又是谓词。照 D 区现有的规定：header 里以这类名字开头的假设（`cm: "comm_monoid \<S>"`）整条被拒绝、要写长名；
  标记 `group G ⟦structure⟧` 读不出；谓词在后代的块里印成长名；类型没定的单独一个 `monoid` 报歧义。
  作者 11:24:23 UTC：「`monoid⇘𝒮⇙` 会与 `monoid S` 冲突对吗／这是一个严重的问题」；11:34:26 UTC：「`monoid⇘𝒮⇙` 与 `monoid S` 太像了」。
- **给那部分一个派生的名字，处处用它**（`to_monoid`）：左边要写 `where to_monoid = t`。
  作者 11:34:26 UTC：「to_monoid⇘G⇙ 的想法很好，但 where 那边的 LHS 是不会写 to_monoid 这么丑的 key 的，对吗？」；concept E 11:38:45 UTC 答"对"。
  项里也不给它派生的名字：项的写法不变（第 4 节）。
- **项里的专用语法**（`CONCEPT monoid OF S`、`CONCEPT(group -> semigroup)`，撤掉合成名）：作者 11:47:31 UTC 取了已有的合成名，「最简单清晰」。
- **major 链上的名字也能写在 `where` 的右边**（作者 11:24:23 UTC 赞同过）：右边是项，项的写法不变，随之撤回（concept E 11:49:03 UTC 列的六点里的第 2 点，作者 11:52:17 UTC「确认」）。
- **重名时字段优先，不设 R1、R2、R5**（作者 12:11:20 UTC 问）：被盖住的那部分在路径里没有别的写法，"这部分整个取自一个已有的实例"就写不出；
  发现得晚（在别人的 `where` 上，报的是类型错误，类型相同时不报错）；第 2 节的后两个目的也照顾不到。作者 12:30:51 UTC：「好的，我赞同继续要求不冲突」。
- **concept 名首字母大写**（`Carrier` 与 `carrier`）【作者 2026-12-09 11:08:51 UTC：「4. 不做」】。
  - 它与 Isabelle 的 theory 名落在同一种写法里：theory `Group` 里的 concept `Group`，成员写作 `Group.x`，这个 theory 顶层的 `x` 全名也是 `Group.x`，后声明的悄悄占住这个名字。
  - 它单独不够：字段也可以大写（A 区计划的例子 `group_hom = G : "'a group" + H : "'b group" + …`），所以仍要第 2 节那样的规则。
  - 它本来最大的好处是不与 HOL 库里小写的 locale、class 同名。作者 10:20:50 UTC：「这不是问题。concept F agent 在讨论禁用并隐藏 typeclasses 所派生的 locales」「理想情况下 concept 机制是完全取代了 locale 系统的」。
- **重名时按右边的类型分**（右边是 `'a set` 读成字段，是 `'a carrier` 读成那部分）：路径只按名字找；这样读的人从子句上看不出指的是哪个。
- **例子里顶上那个 concept 叫 `carrier_concept`、`carrier_st`**：前一个的后缀不说明任何东西，后一个的 `st` 看不出是什么。

## 7. 用户可见文案（都已批）

`⌂` 是位置标记。句末不带句号。引号里的名字是例子。

**R1 至 R4**【作者 2026-12-09 11:20:34 UTC：「批准 规则一二三」；对 R4 那一句：「批准」】

R1，字段与它所在的 concept 同名（第二行的名字是 concept 名加 `_struct`）：

```
You cannot name a component as "carrier"⌂ as it is the name of the concept itself
Please use a different name for one of them, for example "carrier_struct" for the concept
```

R2，concept 与继承来的字段同名（第二行的名字是 concept 名加 `_struct`）：

```
You cannot name a concept as "mult"⌂ as it inherits a component of this name from the concept "semigroup"
Please use a different name, for example "mult_struct"
```

R3，concept 叫 `others`：

```
Illegal concept name "others"⌂: this name is reserved
```

R4，concept 与它 major 链上的 concept 同名：

```
You cannot name a concept as "monoid"⌂ as this name is reserved for its monoid part
Please use a different name
```

**R5：字段与 major 链上的 concept 同名，三种情形用一句**
【作者 2026-12-09 12:30:51 UTC 拟：「You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of X」；
concept E 建议句末的 concept 名加引号、三种情形统一用它；作者 12:41:12 UTC「赞同三种统一用这一句」】

```
You cannot name a component as "monoid"⌂ as it clashes with the monoid concept of "X"
```

三种情形是：与直接的 major parent 同名；与经视图到达的祖先同名；与经 refinement 才到达的祖先同名（`concept 'a X = "'a comm_monoid" + monoid :: 'a`）。
它取代前两种情形今天用的两句已批文案：`… as it is reserved for the base of the concept "bigroup"` 与 `… as it is reserved for the monoid part of the concept "ring"`。

**"没有这个 component"那一句第二行末尾的半句**【作者 2026-12-09 12:09:00 UTC：「第一句文案批准」】。现在是 `; "super" stands for its monoid part`，改成下面三版，照 component 的个数选：

```
Its components are "carrier", "mult", "one", "inv"; its base is named "monoid"
Its component is "carrier"; its base is named "carrier_struct"
It has no components; its base is named "foo"
```

第三版备用：今天写不出一个 component 都没有的 concept（A 区计划 10.1）。

**那部分整个由一个项给出、类型不符**【作者 2026-12-09 12:09:00 UTC：「第二句建议把 The part 改成 The component 你觉得好吗？」，concept E 赞同；12:41:12 UTC「改法都同意」】：
用已批的那一句，不设变体。现在专为 `super` 设的那一句（`"g.super"⌂ stands for its monoid part, of type …`）取消。

```
The component "g.monoid"⌂ expects type "'a monoid", but the assigned value "carrier" has type "'a set"
```

实例里是同一句的实例形式（A 区计划 10.1 已列，同一个函数 `wrong_type` 报）：`The component "monoid"⌂ of "int.group" expects type …`。

**不用新拟的**：
- `Illegal component name "super" in concept "foo": this name is reserved` 句子不变；`super` 不再在保留之列，这一句只剩 `others` 与 `\<S>` 两个名字。
- `(no_type_reuse)` 没有新文案。括号里写了别的词时是 concept 命令已批的 `Bad syntax` 那一段。

## 8. 各区要改什么（各区的维护会话自己改）

- **A 区声明计划**：2.1、2.2（拥有类型与否，加选项）；2.6（R1 至 R5）；3.5（`super` 一节改写）；3.7 第 1 条（refinement 的定义）；
  10.1（第 7 节的文案：加 R1 至 R4 的四句；两句 `reserved for the base`、`reserved for the … part` 换成 R5 的那一句；"没有这个 component"第二行的半句与用到它的几个例子；`super` 类型不符的那一句取消；保留名的清单）。
- **`CONCEPT_NO_EXTENSION_PLAN.md`**（设计）：第 0 节 refinement 的定义与 2.1 照第 5 节第 6 条改；凡写 `super = t`、`super.super` 的地方；
  2.9 的例子（`"'a carrier"` 改 `"'a carrier_struct"`，`where super = A` 改 `where carrier_struct = A`）。
- **类型层计划**：第 0 节的用词（"拥有类型的 concept：存叶子的 concept""refinement：不存叶子的 concept"）与 2.2；造类型的条件；路径怎样走；
  第 10 节"路径最短的那一句"改成本文件第 3 节第 3 条的说法。
- **C 区计划**与 **`CONCEPT_INSTANCE_WHERE_PLAN.md`**：凡写 `super = t`、"只由 `super` 组成路径的子句"的地方；5.4"路径最短的那条"；10.1 的例句与"保留字 `super` 与 `others`"一句。
- **`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md`**：3.1 说"`X` 保留的名字，是它 major 链上所有视图的 base name"，并说两处检查都用这张单子。
  R5 只把字段那一处检查的单子扩成 major 链上所有 concept 的名字，报错换成 R5 的那一句；块里 `definition` 等那一处仍只查是常量的名字（`X.Q` 与合成名），不变；
  "一个 base name 属于链上两个视图时都不登记"的情形，有了 R4 不再出现。
- **D 区计划**与 **`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`**：规定不用改。要改的是用词：D 区计划 6.2 把"拥有一个类型的 concept"定义成"存字段的"、把"没有新叶子的 concept"定义成"不存新叶子、与它的 major parent 共用类型的"，
  `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 第 2 节（术语）取用这两个词，并把后一个的定义重说了一遍；都改成按拥有类型与否来说。D 区计划里 `cring2 … where super = \<S>` 的例子换写法。
- **用 `super = t` 指这类子句的**（例子，以及规定里的措辞；规定的实质不变）：`CONCEPT_E_IMPORT_PLAN.md`、`CONCEPT_DEFINING_CONTEXT_PLAN.md`、`CONCEPT_ITEM_RULES_PLAN.md`、`CONCEPT_E_COPY_REUSE_PLAN.md`、`CONCEPT_FACT_SEARCH_NO_EXTENSION_PLAN.md`、`CONCEPT_TAT_NOTES.md` 第 2 条与第 4 条。
- **写着"没有新叶子"的行**（今天各文件里的行数）：`CONCEPT_D_NOTATION_PLAN.md` 25 行，`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 7 行，`CONCEPT_A_DECLARATION_PLAN.md` 4 行，`CONCEPT_C_INSTANCE_PLAN.md` 2 行，`CONCEPT_DEFINING_CONTEXT_PLAN.md` 1 行。
  各区逐行看；指"不拥有类型"的改用 refinement，或者在定义处改一次（上面 D 区那一条）之后原样留着。
  同样要看的还有按字段说的句子，它们不在上面的行数里：如"每个存字段的 concept 有自己的 type constructor"（应是"拥有类型的 concept"）、"不加字段的 refinement"（去掉"不加字段的"）。
  只说"存叶子的 concept 拥有类型"的句子仍然对，不用改。
- **公共文件**（照它的约定，由让作者定了这件事的会话改，即 concept E）：术语表的 `super` 一行；第 9 节里写 `super = t` 的一行与引作者关于 refinement 怎样打印的一行；`carrier.carrier K` 的例子。
  术语表加 refinement 一行，只指向设计第 0 节，不重述定义。
- **`CONCEPT_TAT_NOTES.md`**：R1、R2 及两种改名的办法；什么时候用 `(no_type_reuse)`（另一种对象、要类型照自己的名字打印或要自己的 notation 时）。
- 冻结的文件（`CONCEPT_UNARY_PLAN.md`、`CONCEPT_FACT_SEARCH_PLAN.md`、`CONCEPT_OWN_TYPE_PLAN.md`）不改。B 区的规定不用改。

## 9. 实现要点与测试

实现归各文件的维护会话（`concept_type.ML`、`concept_package.ML` 归 concept A1，`concept_instance.ML` 归 concept C）；下面只列要点。

1. `check_declaration`：加 R1 至 R5，都在声明任何常量之前；保留名的清单去掉 `super`。
   有了 R4，`composite_chains` 里滤掉链上重名的那一步再也滤不掉东西，可以去掉。
2. 路径：`resolve` 与 `mapped_leaf` 里"这一段是 `super`、走一步"改成"这一段是 major 链上一个 concept 的名字、走到它"。
   类型层把走路径的这个函数导出（名字由 concept A1 定），`concept_instance.ML` 用它处理照写的子句。它交出三样：走到的节点；哪几段是沿 major 链走的；沿 major 链一共走了几步。
   别处不再拿段与字符串比，也不再数段数：
   - 问"哪几段是沿 major 链走的"的：`define_instance` 里看末段的那一处（末段是不是）；`gives_directly`（去掉这样的段）；`super_only`（是不是每一段都是）。
   - 用步数的：`define_instance` 选来源的那一处（它先要每一段都是沿 major 链走的）、`concept_instance.ML` 里排先后的那一处（第 3 节第 3 条）。
   - 用走到的节点的：`super_layer`。
   - `read_given` 算的 `part` 与 `misfit` 里专为 `super` 的那一支随第 7 节去掉，类型不符一律由 `wrong_type` 报。
3. `(no_type_reuse)`：
   - 括号里读一个名字再与 `no_type_reuse` 比，不把它设成关键字；这样写了别的词报的是 `Bad syntax` 那一段。
   - header 多一个布尔，一直传到 `Concept_Type.declare`（测试里有 7 个 theory 直接调它，跟着改）。
   - `declare` 的分支在"有 major parent、没有新叶子"之外再看它，为真就调 `add_type`。
     `add_type` 的表示类型是"第一个分量加各个叶子"的平衡元组，叶子为零时只剩第一个分量。
     今天 `declare` 对"没有 major parent 也没有新叶子"的 concept 调的就是这种一个分量的 `add_type`；这样的 concept 有没有测试覆盖，没有查。
   - `concept_type.ML` 文件头注释里"A concept without leaves of its own is a refinement"一句跟着改。
4. 测试：
   - R1 至 R5 各一个负例，R5 三种情形各一个，文案逐字比对；`super` 用作字段名不再报保留，用作路径段报"没有这个 component"。
   - 用名字的 `where`，header 与实例各一组：拥有类型的节点；refinement 的节点；更远的祖先（`monoid = t` 与 `group.monoid = t` 结果相同）；
     经 refinement 才到得了的名字（`comm_monoid = t` 与 `monoid = t` 结果相同）；没有 major parent 的节点；
     右边写 `\<S>` 与写出视图（`group.monoid \<S>`）结果相同。
   - 选来源：现有的测试 og.both 换成名字（`ordered_group` 上 `group = G` 与 `monoid = group.monoid G`，来源是 group 那个节点，两种书写先后各测一次）；
     再加经 refinement 的一对：`comm_monoid = t` 与 `monoid = u`，`t`、`u` 是值相同的两个不同的项；两种书写先后各测一次，记下的来源项都是 `t`
     （`provided_nodes` 对这两条报的是同一个节点，分不出，所以比的是来源项）。
   - `(no_type_reuse)`：类型照本名打印；视图常量与合成名存在；`C.equality`；实例定义常量；写在本来就拥有类型的 concept 上不出声、结果与不写相同；不写时仍是类型缩写；括号里写错词报 `Bad syntax`。
   - 现有测试里要换的：`git grep -wc super ed7c95f -- 'tests/*.thy'` 给出 15 个 theory 文件、136 行（`154ae65` 是 140 行），其中不少是注释与比对用的文案；逐处换成所在节点的那个名字。
     测"`super` 是保留的字段名"的那一条（`Type_Layer_Test.thy`）照本条第一点改，不是换名字。
     现有测试里没有字段与自己的 concept 同名的；`cm`、`m`、`pt`、`vq` 四个名字既是某个 concept 的名字、又是别的 concept 的字段名，有没有违反 R2、R5 的要逐个看。
5. 构建、提交照规矩，要作者下令。

## 10. 待定问题

没有。
