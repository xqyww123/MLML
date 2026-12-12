# concept：`concept_instance … where` 里的 `others` 与 `名字: "项"`（专题文件）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_C_INSTANCE.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

本文件记 `concept_instance` 的 `where` 子句里几种写法的规则：`P = t`、`others = t` 与它的短写 `= t`、`名字: "项"`。
`P = t` 的词义照类型设计第 0 节：`P` 是节点 major 链上一个 concept 的名字（群的节点上 `monoid = t`），取代原来的 `super = t`
【已定，专题计划 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md`（下文叫"major 链名字计划"）第 3 节；作者 2026-12-09 在 concept E 的会话里定，14:29:47 UTC 令各区照它改计划，concept C 在它的转录里核过】。
它由 concept C 维护【作者 2026-11-21 对 concept C：「那份专题文件由你接手」】，属于 C 区 `CONCEPT_C_INSTANCE_PLAN.md` 3.6、5.1、5.4；下文的"C 区"指那份文件，"类型设计"指 `CONCEPT_NO_EXTENSION_PLAN.md`。

- 状态标法：**【已定】**作者明确说了，后面引原话；**【已定：作者提出，concept B 赞同】**作者以建议或问句提出，concept B 赞同，作者此后没有改口；
  **【concept C 定】**作者授权之下由 concept C 定，后面引授权的原话。时刻都是 UTC。
- 2026-11-20 的几条是作者在 concept B 的会话里说的（原话导出在 `ai-artifacts/concept_unary_partition_B_owner_messages_2026-11-19_after_fork.md`，不提交），2026-11-22 的是在 concept C 的会话里说的。
- 本文件只写现行的规则；怎样走到这里的经过在讨论记录 `ai-artifacts/concept_unary_C_probes/ancestor_constants_discussion_2026-11-21.md`，
  2026-12-02 照类型设计重写之前的全文在同一目录的 `CONCEPT_INSTANCE_WHERE_PLAN_before_no_extension_2026-12-02.md`（都不提交）。
- 这里的写法都实现了：`others = t`、`= t`、`名字: "t"`、`P = t`，都有测试（`contrib/concept/tests/Instance/`）。
  `P = t` 用 major 链上的名字写（contrib/concept `7c30518`），`super` 不再认。
  第 2 节第 8、9 项的测试在 `Core_Test2.thy` 的 complaints 一节（2026-12-09）：路径里的 `others`（`part.others = zint`）与 header 里的 `others` 报类型层那一句
  `The component part: "int monoid" of concept "holder" has no component named "others"⌂`；`others` 作字段名报 `Illegal component name "others" in concept "fo": this name is reserved`。

## 1. 起因

- 作者 2026-11-20 12:32 定了继续用 `G.sub H` 表达子群，不改成"两个结构之间的关系"：「好的，那就继续 G.sub H」。
- 正规子群照此写成 `group` 体内的实例。只用 major parent 的名字写出来是
  `concept_instance (in group) normal: group where monoid = "sub N" inv = inv if subgroup: "sub N" and conj: …`（当时写作 `super = …`）。
  `monoid = …` 只管 monoid 那个节点的字段，所以 group 自己的 `inv` 要另写，`sub N` 的条件也要另写一条 `if`。作者 14:51 觉得这样「很奇怪」，于是有了下面的 `others` 与 `名字: "项"`。
- major 链上的名字在 `where` 左边是路径段；右边写的是项，项的写法不变，裸写的 `monoid` 只是谓词（major 链名字计划第 3、4 节）。

## 2. 写法与规则

`where` 里各种写法的分工：

| 写法 | 意思 | 带不带条件 |
|---|---|---|
| `f = v` | 给一个字段 | 不带 |
| `P = t`（`P` 是 major 链上一个 concept 的名字） | `P` 那个节点的字段取 `t` 的；`P` 那部分以外的叶子仍要写 | 不带 |
| `q = t` | 整个带 qualifier 的视图取 `t` | 不带 |
| `others = t` | 所有没写的字段取 `t` 的 | 不带 |
| concept 后面的 `= t`（不在 `where` 里） | 同 `others = t`（第 12 项） | 不带 |
| `名字: "t"` | 全部字段取 `t` 的；不能再写任何 `… = …`（第 6 项） | 带，名为 `名字` |

正规子群因此写成：

```isabelle
concept_instance (in group) normal: group
  where subgroup: "sub N"
  if conj: "⋀x h. x ∈ carrier ⟹ h ∈ N ⟹ x * h * inv x ∈ N"
  for N :: "'a set"
```

1. **`others`**【已定：作者提出，concept B 赞同】：`where others = t` 表示所有没写的字段 `f` 都取 `f t`。
   作者 2026-11-20 14:51：「我进一步建议不给 super keyword 而是给 `others` keyword 表示未描述的所有其他字段 f 从 `f RHS` 中来」。
2. **漏写的字段不再报错**【已定】：有 `others = t`（或 `= t`、`名字: "项"`）时，没写的字段悄悄取 `t` 的。作者 2026-11-20 15:00：「接受漏写的字段不再报错，而是悄悄取了右边的」。
3. **major 链上那部分用名字写**【已定，作者 2026-12-09 11:08:51 UTC「2. 确认」（用名字取代 `super`），11:24:23 UTC「赞同 where 左边也认更远祖先的名字」；major 链名字计划第 3 节】。
   它取代 2026-11-20 15:00 的「2. I see, 那就保留 super 好了。那我们只是新增了 others 字段？」：`super` 取消，也不再是保留的字段名；路径第一段写 `super`、而这个 concept 没有叫 `super` 的字段时报"没有这个 component"那一句（C 区 10.1）。
   直接的 major parent 的名字与原来的 `super` 同义；更远的祖先的名字连着走几步（`int: ordered_group where monoid = t` 与 `where group.monoid = t` 同义）；经 refinement 才到得了的那一层两个名字都认。
   `P = t` 只设置字段，不带 `t` 的条件【作者 2026-11-16：「我感觉 `super = sub H` 只是单纯设置字段的语义」；2026-11-30 12:28:17：「确认 super = t 仍只设置字段，不要这个变体」，类型设计 5.3；原话里的 `super` 今天写成名字】。
4. **`名字: "项"`**【已定：作者提出，concept B 赞同】：
   作者 2026-11-20 15:00：「1. 那我建议这样吧 `concept_instance (in group) normal: group where subgroup: "sub N" if ...` 你觉得如何？」。
   - 它带一条名为 `名字` 的条件，内容是这个项的 concept fact 成立（上例是 `subgroup: group (\<S>.sub N)`）
     【已定，作者 2026-11-22 05:24 对 concept C：「where subgroup: "sub N" 是同时让"N 是子群"成为新实例的一条条件」】。
     所以 `normal` 的 intro rule 里有前提 `group (group.sub ?G ?N)`，从"`N` 是正规子群"推得出"`N` 是子群"（destruction lemma `group.normal.subgroup`）。
     这条前提已经推得出宿主的 `group ?G`，所以 `normal` 的规则里没有 `group ?G` 这条前提（C 区 5.2"体内实例的宿主前提"）。
   - 它与 `if` 一样算数【作者 2026-11-22 06:37 对 concept C「赞同」】：只由它带条件的 refinement 成员也定义自己的常量；C 区按"带不带条件"分的地方（定义不定义常量、classical attribute）都把它算作带。
   - 它带的条件排在各条 `if` 的前面，照书写的先后【已定，作者 2026-11-22 07:06「25. 赞同你的建议」】。
   - `… is "sub N"` 这个糖不要【已定，作者 2026-11-22 07:06「29. 赞同你的建议」】：`名字: "项"` 取代它。
5. **`others = t` 管哪些字段**【已定，作者 2026-11-22 07:06「22. 赞同」】：`t` 的类型里有的那些字段；隐藏字段不照抄；同名字段类型对不上时报错。
   **`others` 对别处有来源的字段让步，一个字段都没补上时等于没写**【已定，作者 2026-11-22 13:38：
   「others 指的是未被描述的其他，对吗？所以但凡别处有来源 others 这里就让步对吗？然后我建议 others 如果实际赋值为空，也直接不报错，就当什么都没发生？」】。
   凡是别的子句（`P = t` 在内）、family 里沿用来的值给到了的字段，`others = t`（或它的短写 `= t`）不管，`t` 上的那个字段不用，也不拿来比。它一个字段都没补上时不报错，也不比较。
   例：`concept_instance int: comm_group = int.group` 在 family `int` 里接在 `int.group` 上，字段全是沿用来的，`= int.group` 一个字段都没补上，接受。
   写成 `= int_mult.group` 也接受：字段照旧全取自 `int.group`，用户写的项没有起作用；用户在证明里看到目标说的是 `int.group`。
   concept C 由"让步"推出的一点（作者没有单独说）：同名字段类型对不上的报错只对 `others` 实际补上的字段报；它让步的字段，`t` 上那个字段的类型也不看。
   同名字段类型对不上时报的是 A 区 10.1 的 A4 那一句（"`where` 右边的类型和字段的类型不符"），不另拟文案：句中的字段是 `others` 要补的那个叶子的路径，值是在 `t` 上读出的那个字段。
   `⌂` 指向用户写的 `others` 那条子句，短写 `= t` 时指向 `=` 后面的项。
   句中点名叶子、标记站在用户写的子句上，先例是 A 区 10.1"经整个节点碰到被定死的字段时同样报这一句"（concept C 与 concept A1 2026-12-02 的读法；已告诉作者，他没有另说）。
   `t` 的类型不是任何 concept 的类型时，它没有字段，一个字段都补不上，照上面"等于没写"，不为它单独报错；字段因此没给全时报 C 区 10.1"实例没给全字段"。
6. **几种写法能否同用**【已定】：`others` 至多一个；`others` 可以与 `P = t` 同用；有了 `名字: "项"` 就不能再写任何 `… = …`。
   作者 2026-11-22 07:06：「23. 赞同 others 至多一个，但建议 others 可以与 super 同用。有了 名字: "项" 就不能再写 super = …、others = … 或其他任何 ... = ...」；
   2026-11-20 15:05：「1. 我建议的是，但凡有了 subgroup: "sub N" 就不能写 `field = term` 你觉得如何？」。
   `others` 与 `P = t` 同用时，`P = t` 给到的字段算已经写了，`others` 只补别的子句都没给到的字段【作者 2026-11-22 12:31 对这个读法：「16. 对的」】。
7. **family 里沿用来的字段排在 `others` 之前**【已定，作者 2026-11-22 07:06「26. 赞同」】：成员从它所接的 `a.P` 沿用来的字段先定下，`others` 只补剩下的。
8. **`others` 暂不许写在路径里（`add.others = t`），也不许出现在 concept 的 header 里**【已定，作者 2026-11-22 07:06「27. 赞同」】。
9. **`others` 是保留的字段名**，不是关键字【已定，作者 2026-11-22 07:06「28. 保留的字段名，与 more、super 一样」；`more` 随类型设计没有了，`super` 随 major 链名字计划取消，保留的字段名现在是 `others` 与 `\<S>`（A 区 10.1）】。
   concept 也不能叫 `others`：concept 名也出现在 `where` 的左边，报 `Illegal concept name "others"⌂: this name is reserved`
   【已定。规则是命名规则 R3，作者 2026-12-09 11:08:51 UTC「1. 确认。错误文案中要提醒用户可以尝试加 `_struct` 后缀来 deconflict」；
   文案 11:20:34 UTC「批准 规则一二三」；major 链名字计划第 2、7 节】。
10. **可以写几条 `名字: "t"`**【concept C 定；作者 2026-11-22 07:06「24. 按你建议来，建议 run Opus agent team 专门讨论」】：每条都给全部字段、各带一条条件，值照 C 区 5.4 比较，相同就接受。
11. **不另设对 `名字: "t"` 右边的限制**【concept C 定，授权同上；判的时候照作者 2026-11-22 09:23 的尺度，只为早报错、报得清楚而加的限制不加】。
    - 这一条带来的条件就是 `if 名字: "t"` 会说的那句话（结构项读作命题，只看头，`CONCEPT_INSTANCE_CONTEXT_PLAN.md` 第 3 节）。
      `t` 的头不是 `concept_instance` 定义的常量或视图常量时，与 `if 名字: "t"` 一样得到 Isabelle 自己的类型错误，不另查，不另拟文案。
    - 名字照 `if` 子句的命名规则（必写；保留名与重名的检查同 `if` 子句）。
    - 闭项不拒绝：全局实例可以只有条件没有参数（C 区 5.2）。
12. **`concept_instance x: D = 项`：`others = 项` 的短写**【已定，作者 2026-11-22 10:49 至 10:50】。在 concept 的后面写 `= 项`，就是 `others = 项`：没写的字段全部取自它，不加任何条件。
    作者 10:50：「等一下我建议语法 `concept_instance zadd: comm_group = zadd if ... for ...` 废弃语法 `concept_instance zadd: comm_group where zadd if ... for ...`」；
    例子里等号右边的 `zadd` 他 12:40 更正：「是的，我写错了。应该是 concept_instance zadd: comm_group = int_add.group」，
    并补充：「concept_instance int: comm_group = int.group 这个也行但不能是 concept_instance int: comm_group = int」。
    - 等号右边是一个结构项；family 的 qualifier `int` 不是项，不能写在那里。
    - 例：`concept_instance zadd: comm_group = int_add.group`，`zadd` 的字段都取自 `int_add.group`，`zadd` 是不带条件的实例，用户只证交换律。
    - 子句的先后：`concept_instance x: D = 项 where … if … for …`。它是 `others` 的另一种写法，所以后面还可以有 `where`：`where` 里写出的字段与 `P = …` 先算，`= 项` 只补剩下的
      【concept C 提的；作者 12:40：「很好的，想法。可以」】。有了 `= 项` 就不能再在 `where` 里写 `others = …`（`others` 至多一个）。
      例：`concept_instance int: ring = int_mult.monoid where add = int_add.group`，等于 `where others = int_mult.monoid  add = int_add.group`。
    - 界线：`名字: "项"` 带一条 assumption；`= 项` 只是值的来源，不带。

## 3. 类型、来源、等式与证明义务

1. **项的类型**（类型设计 2.6、5.9）。
   - `P = t`、`q = t`：`t` 的类型可以是那个节点的类型，也可以是 major 链上更靠后代的类型，类型层替用户套上从 `t` 的类型到节点的类型的那串视图；没有这样的一串就是普通的类型错误。
     所以 `\<S>` 是群时 `monoid = \<S>` 与 `monoid = group.monoid \<S>` 读出同一个项（major 链名字计划第 3 节"右边不变"）。
   - `名字: "t"`：**结果的类型是所声明的 concept 的类型**【已定，作者 2026-12-01 13:34:45「确认」，答的是"`concept_instance x: group where 名字: "t"` 的结果类型只能是所声明的 concept 的类型"】。
     `t` 的类型可以正是这个类型，也可以是 major 链上更靠后代的类型（类型层套上视图）；是祖先的类型时是普通的类型错误，因为它给不出新实例的全部字段。
     代价【作者 2026-12-12 09:12:14 UTC 在会话 B3 里签收：「签收 1,3,4,5」，第 5 条是它】：祖先的结构要写成两句，`where group = "sub H" … if subgroup: "sub H"`（第 4 节 `subog` 一行）。
     family 的成员同样【已定，作者 2026-11-30 08:30:41「同意放开 family 里对 t 的类型的限制」】。
   - 命令照用户写的样子读 `名字: "t"` 的 `t`，不给它期望的类型，所以 `t` 按它自己的类型读，读取时不在 `t` 外面插视图（`t` 里面照常）。
     `名字` 带来的条件从这样读出的 `t` 按头读出，如 `group (group.sub G H)`；之后类型层才套上视图，来源是 `V t`。
     给了期望的类型的话，读取那一步会在写出来的项外面插入视图，条件就照视图的头读成较弱的 parent concept。
2. **来源**（类型设计第 0 节）。新实例的某个节点整个取自一个已有的项时，这个项是那个节点的来源：
   - `P = t`、`q = t` 的 `t`（套上视图之后）；family 里所接的成员；`名字: "t"` 的 `V t`，是整个结构的来源。
   - **`others = t`（或 `= t`）的来源从值上认**【已定，作者 2026-11-22 12:40「赞同 others = 项 也由类型层认出来源」】：
     新实例在 major 链上没有别的来源（没有 `P = t`，在 family 里也没有接在哪个成员上；带 qualifier 的视图由 `q = t` 给出不碍事）时，类型层找 major 链上最靠上的节点 Q，使 Q 及以下每个字段存下的值都与在 `t` 上读出的相同
     （比较用 C 区 5.4 的那个函数），把 `t` 在 Q 上的部分记作新实例在 Q 这个节点的来源。之后的事与 `P = t` 完全相同（C 区 5.1 第 4 步）。
     所以 `zadd: comm_group where others = int_add.group` 与 `where group = int_add.group` 结果一样：字段相同，用户只证交换律。
     `others`（或 `= t`）至少补上了一个字段时才认；一个字段都没补上时它等于没写，不认那个项是来源【已定，作者 2026-11-22 16:12：「3. 建议不认那个项是来源」】。
     例：`zadd: comm_group = int_add.group where carrier = "UNIV"  mult = "(+)"  one = "0"  inv = "uminus"`，四个字段都明写了，`= int_add.group` 一个也没补上，群的公理由用户证；去掉那四条明写的子句，群的部分就自动关掉。
     有 `P = t` 或 family 的来源时，major 链上不再为 `others` 另记来源；带 qualifier 的视图照样认（下一条）。
   - **带 qualifier 的视图也从值上认来源**【已定，作者 2026-12-06 13:31:46 UTC 对 concept C：「1. 按你建议来 2. 接受 赞同这个补充」】：
     每个带 qualifier 的视图单独看：它的每个叶子（经 header 映射、与外层共用的叶子在内）存下的值都与在 `C.q t` 上同一路径读出的相同时（`C` 是声明这个视图的 concept），
     `C.q t` 是这个视图的来源，与用户写了 `q = "C.q t"` 一样（C 区 5.4）。
     例：计划里的 ring（major parent 是乘法 monoid，加法群是视图 `add`）的反环 `rop: ring where mult = "λx y. mult y x"  others = R`：
     乘法换了，major 链上没有哪个节点的字段都相同；视图 `add` 的叶子都相同，`ring.add R` 是它的来源，加法群的公理不用重证（没有这条规则时要重证 8 条，参数 `R` 上 `auto` 关不掉；concept C 2026-12-06 实测）。
     - 有 `P = t` 或 family 的来源时照样认：major 链上只能有一个来源，视图各有各的来源。
     - `others` 至少补上了这个视图的一个叶子时才认（上面 2026-11-22 16:12 那一条用到每个视图上）；用户把这个视图的叶子（与外层共用的，如 `carrier`，在内）都明写出来，它就不认。
     - 不认的：已有来源盖住的视图（那个来源的路径不空，是视图路径的前缀；整个结构的来源 `X = s` 不算盖住）；子句整个给出的视图；
       header 里把某个叶子写成定值的视图（这种视图也不能写 `q = t`）；视图里面嵌套的视图（少见，不在范围内）。
     - 视图的等式不带条件：`concept (C.q t)` 字面上是 `True`，是 C 区 5.1 第 4 步"要保住的一条性质"的例外（那里写明）。
     - 代码在类型层的 `define_instance`，归 concept A1。
   - 给类型层入口的约定：`where` 的参数分成两种，原来的子句列表，或一列（名字，项）；`名字: "t"` 在 family 之外另记一种来源（不借用 `P = t`，免得报错去引一条用户没写的 `P = …`）；接在 family 成员上时来源仍是那个成员。
3. **等式**（类型设计 2.5）。来源在比新实例浅的节点上时是"视图等于来源"，在 selector Simpset 里；来源与新实例同一个类型时是 `X = 来源`，不登记成改写规则，simp 不用它，搜索也不沿它走。
   - `名字: "t"`（family 之外）：证明结束之后是 `concept X ⟹ X = V t`，只带一个条件（`t` 成立是 `X` 的条件里的一项；命令由第一条 `名字` 条件做出交给类型层的蕴含，C 区 5.1 第 7 步）。
     证义务时蕴含还没有交，类型层交回的是 `concept X ⟹ concept (V t) ⟹ X = V t`；family 的成员写了 `名字: "t"` 时也是这个形状（它的来源仍是所接的成员）。
   - `P = t` 而 `t` 不是宿主、也不是实例的某条条件说了它的 concept 的参数，以及 `others = t`、`= t`：两边各带各的条件，`concept X ⟹ concept 来源 ⟹ …`；某一边的隐藏字段字面上是 `True` 时那一边没有条件。
     `t` 是这样的参数、给的是 major 链上的节点时只带实例一个条件，因为命令交了"实例成立则这个参数成立"的蕴含（C 区 5.1 第 7 步的 `at_one`）；
     给的是带 qualifier 的视图时仍带 `concept t`，因为那一侧的隐藏字段字面上是 `True`，类型层不拿实例的条件去换它（C 区 5.4 的 `id_hom`）。
   - 另几种来源的等式写在 C 区：接在 family 的成员上（5.6"继承规则"里"新成员的视图等于来源"）、体内实例的 `P = \<S>`（5.1 第 7 步，只带实例一个条件）、整个带 qualifier 的视图由 `q = t` 给出（5.4）。
4. **证明义务**【已定，作者 2026-11-22 12:40「赞同 名字: "项" 的实例先把目标里的新实例换成那个项」；此前他就这一块说过「这里我交给你去自主设计了」（10:43）】。
   - `名字: "t"` 的实例：命令在阶段一开始之前先用 `concept X ⟹ concept (V t) ⟹ X = V t` 把目标里的新实例换成 `V t`（两个条件都在义务的上下文里消掉：`concept X` 记在上下文里，`concept (V t)` 由假设着的 `名字` 条件推出），然后照常走阶段一。
     这只是开头的一次改写，不是新的搜索步骤；写了几条 `名字: "t"` 时用第一条的项。
     换完之后顶上的目标 `D (V t)` 先看有没有可用的规则，有就留给阶段二，没有再构造（C 区 5.1 第 4 步"写了 `名字: "t"` 的实例，换完之后来源站在 `X` 的位置上"）。
     family 的成员写了 `名字: "t"` 时照样做这一步；那里的等式还要用到沿用来的字段与 `t` 的比较得到的定理（C 区 5.1 第 3 步）。
   - `P = t`、`others = t`、`= t` 与"接在 family 的成员上"这几种来源不引出这一步，照 C 区 5.1 第 4 步"取自来源的那一部分，怎样不必重证公理"与 5.6 的流程。
     它们给出同类型的来源 `s` 时，顶上的目标先照 C 区 5.1 第 4 步"顶上的目标取自同类型的来源"试一次：`D s` 证得出就由它关掉，什么都不留（`zg8: group = zg`）。
   - 讨论小组主张的更一般的"阶段一加一步"没有采用，记在 C 区 11.5。
5. **读一个字段要两步化简**（`carrier (G.normal N)` 先成 `carrier (G.sub N)` 再成 `N`）：按名字拿到的等式是一条，直接到 `N`。
   `[[concept_selector "t"]]` 与 `h[concept_selector f]` 给出 selector simproc 在 `t` 上的那条等式，右边再由 selector Simpset 化简下去；不另外假设什么，等式的 `concept _` 前提照留。
   Sledgehammer 的 trigger 交出的就是这一条【已定，作者 2026-12-10 13:24:00 UTC 对 concept A1「批准 两件都批」；写法、理由与没采用的做法在 A 区文件 3.5 `concept_selector` 的第 2 种写法，由 concept A1 维护】。
   例（contrib/concept `tests/Declaration/Instance_Test.thy`）：`m.of G H` 整个取自 `group.sub G H`，`[[concept_selector "monoid.carrier (m.of G H)"]]` 是 `monoid.carrier (m.of ?G ?H) = ?H`。
6. `where subgroup: "sub N"` 与 `if subgroup: "sub N"` 只差一个关键字，后者只加条件、不给字段；写错成后者时会报"字段没给全"，能发现。

## 4. 例子

| 例子 | 取自 `t` 的字段 | 来源与等式 | 证明义务 |
|---|---|---|---|
| `(in group) normal: group where subgroup: "sub N" if conj: …` | 全部字段 | `concept (normal N) ⟹ normal N = sub N` | 目标换成 `group (sub N)`，由假设 `subgroup` 关掉，证明只写 `.` |
| `m: monoid where h: "group.sub G H" for G H` | 全部字段；`t` 是群，类型层套上 `group.monoid` | `concept (m G H) ⟹ m G H = group.monoid (group.sub G H)` | 目标换成 `monoid (group.monoid (group.sub G H))`，由视图的规则接到假设 `h`，证明只写 `.` |
| `(in ordered_group) subog: ordered_group where group = "sub H"  ord.le = ord.le if subgroup: "sub H" and convex: …` | group 那个节点的字段；`sub H` 是群，给不出序，所以不能写成 `where subgroup: "sub H"` | `concept (subog H) ⟹ concept (sub H) ⟹ ordered_group.group (subog H) = sub H` | 群的部分由假设 `subgroup` 关掉；序的公理与 `mono` 留给用户 |
| `int: ring where others = int_mult.monoid  add = int_add.group`（family 之外） | `mult` 与 `one`；`carrier` 已经由 `add` 给到 | 值相同时类型层认出 monoid 那个节点取自 `int_mult.monoid`，`ring.monoid int = int_mult.monoid` | monoid 的部分由 `int_mult.monoid` 的 fact 关掉，与写 `monoid = int_mult.monoid` 相同 |

## 5. 别的文件里与它相连的地方

- C 区 3.6（`P = t` 的"分开写"与 `subog` 的例子）、5.1 第 1、3、4、7 步、5.4（各种子句怎样给值、怎样比）、10.1（"实例没给全字段"、两个 `others`、`名字: "t"` 与别的子句同写的文案）。
- A 区 2.5（"没给的字段一律报错"）、3.5（路径段与保留名的清单）。
- major 链名字计划：第 2 节（命名规则，R3 不许 concept 叫 `others`）、第 3 节（major 链上的名字作路径段，几条值相同时按步数选来源）。
- 类型层：定义实例的入口要认识 `others` 与 `名字: "t"` 两种写法，记来源，套视图；路径段认 major 链上的名字；保留的字段名查 `others` 与 `\<S>`。
- 公共文件术语表里 `others`、`= 项`、"映射"与"major 链上的 concept 名（`where` 左边的路径段）"几行；`CONCEPT_TAT_NOTES.md` 第 2 条（例子用现在的写法）。
