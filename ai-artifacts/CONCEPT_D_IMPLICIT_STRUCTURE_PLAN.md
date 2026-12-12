# concept：由用户显式指定 implicit structure（D 区）【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_D_NOTATION.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

由会话 concept D 写并维护。2026-11-27 起稿，2026-11-29 按主题重写。

**状态**：设计中，没有实现。
notation 的来源以本文件为准；D 区文件 `CONCEPT_D_NOTATION_PLAN.md` 已于 2026-12-03 照本文件、"同一个类型上一个意思"与"没有 record extension"全文改写，两份文件合起来是 D 区的设计。
本文件按"没有 record extension"写（作者 2026-11-29、11-30 定，第 12 节）。直接写长名时自动插入视图的那一步已定，它的规格是 `concept_D_step_design_team_2026-11-30/round6/SPEC_v4.md`（12.1）；打印规则作者 2026-12-01 已批，它读复合参数的那一条 2026-12-03 已确认，性能 2026-12-03 已批。

每一条后面的方括号说明它的来历：
- 【作者 日期】：作者定的，「」里是他的原话。
- 【自决，小组 编号】：照作者 2026-11-22 的授权由 concept D 定的，出自哪个小组。四个小组的报告在第 11 节。
- 【待定】：等作者，集中列在第 9 节。
- 【待核】：concept D 的想法，还没有经过小组或探针。

讨论的经过（谁先说了什么、哪些说法后来被推翻）不在本文件里，在 `concept_D_implicit_structure_discussion_log_2026-11-29.md`（不提交）。

## 1. 本质

不带下标的符号与名字（`x * y`、`carrier`）指哪个结构的运算，只由用户写出来的标记决定。
【作者 2026-11-27「我建议完全取代」】
例外是 Isabelle 的默认结构（不是标记）：已有库里被顶替的 indexed 常量作用在它上面作候选，排在所有标记与块的结构之后（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 第 1 节、3.4）。
- 没有标记的 concept 假设（`assumes "group G"`）不给 notation。
- 没有任何标记的地方，`x * y` 是 Isabelle 自己的乘法，不 warning。
  【作者 2026-11-27「在未设置 concept notation 时会把 `+` 等符号一律解析为系统符号。……我建议就这样接受了」】
- 读符号不看任何 concept fact，也不做任何 destruction。
  【作者 2026-11-27「the assumption destruction 从此与 notation, syntax 毫无关系」；2026-11-29「批准带下标的写法不再看 concept fact」】
  本文件的设计里没有一处用到 concept extraction：读符号、读 concept 的 header（4.6）、打印（4.5）、自动插入视图的那一步（12.1）都只用写出来的标记、表与类型层的数据。
  这与作者 2026-12-01 对整个设计定的原则一致【14:53:52 UTC 在会话 concept B2「我们要尽量减少 concept extraction 的量，这个非常慢的！性能非常糟糕的！滥用的话最后就会像 locale 一样 don't scale!」，concept D 在它的转录里核过】。
  D 区旧文件里在项上拆假设的那几节（syntactic destruction；清单在第 8 节）已被本文件取代，不再是设计的一部分。
- 共用一个 record 类型的 concept 对每个符号与短名不会悄悄不一致，不一致处用到时报歧义（第 6 节），所以写了结构的写法在结构没有标记时按类型读也是准的。

## 2. 术语

其余照公共文件 `CONCEPT_PLAN_INDEX.md` 的术语表。
- **implicit structure**：不写下标时，裸写的符号与名字可以指它的运算的那个结构。
- **标记**：把一个结构声明为 implicit structure 的写法（第 3 节）。
- **structure 子句**：语句头上以关键字 `structure` 开头的子句。
- **注解**：写法 `t ⟦structure: C K⟧`，给项 `t` 套上标记 `C K`，只管 `t`（3.4）。
- **写了结构的写法**：`x *⇘K⇙ y`、`center⇘K⇙`（D 区文件里的 explicit form）。`x *⇩∅ y` 也带下标，但不是这种写法：它读成类型自带的那一条，不看任何结构（D 区文件 6.1"带下标的写法里的下标"）。
- **拥有类型的 concept**、**refinement**：照 D 区文件 6.2 的用词，按拥有类型与否分（`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节）。
  refinement 不拥有类型，与它的 major parent 共用类型；不写 `(no_type_reuse)` 时就是不存新叶子的 concept：只加假设的；以代入了类型的 concept 作 major parent 而不加叶子的；视图的叶子全由 `where` 给出的。

## 3. 标记的写法

### 3.1 一个标记说什么

一个标记说两样东西：结构项 `K`，和读它用的 concept `C`。有两种写法：
- **项加类型** `"K" :: "T"`。`T` 写出来的类型名指哪个 concept，就用哪个。
  每个 concept 都有自己的类型名 `C`；refinement 的名字是它所共用的类型的缩写（第 12 节），
  所以 `"M" :: "'a div_monoid"` 可以写，用 div_monoid 的表，哪怕 `'a div_monoid` 只是 `'a monoid` 的缩写。
  【自决，小组 `wf_181986a4-d2d`；写出来的类型名在读符号时还没有展开，探针 6】
  `T` 里可以写 `_`。用户自己的 `type_synonym` 不指 concept，按展开后的类型的拥有者。
- **concept 谓词加项** `C K`。等于 `"K" :: "_ C"`。

`T` 的头（展开用户自己的 `type_synonym` 之后）不是某个 concept 的类型时报错；`"K" :: "_"`、没有写类型、`'a group set` 都在其内。
例外：变量上的 `fixes X :: T (structure)`，`T` 写了、不是 concept 类型时，不是标记，是 Isabelle 的结构（块外 "obsolete usage" warning，strict mode 下报错；块里报错；`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2、3.5）。
其余没有定下的类型不报错，照 Isabelle 的常规变成类型变量。
【作者 2026-11-27「确认没定下的类型不报错，照 Isabelle 的常规变成类型变量；只有类型里没有 record 名字时报错」】

### 3.2 语句头上的三种

| 写法 | 意思 |
|---|---|
| `fixes G :: T (structure)` | fix `G`，并标记 `"G" :: "T"`。必须带类型；`T` 不是 concept 类型时是 Isabelle 的结构，不是标记（3.1） |
| `structure "K" :: "T" and …` | 只标记，不是假设 |
| `assumes "C K" (structure)` | 标记 `C K`，同时是一条普通假设 |

- `Parse.propp` 读的每一条命题后面都可以接 `(structure)`，与在那里写 `"C K ⟦structure⟧"` 同义：`shows "C K" (structure)`、短格式的结论与 `if`、证明命令的命题（3.5 表下）；命题不是 `C K` 时报错。
  【作者 2026-12-05「可以的」，答的是评审 `concept_D_overdesign_review_2026-12-05` 的问题 2，其中写明"凡这个 parser 读的命题后面都能写 `(structure)`（如 `shows "group (sub H)" (structure)`）"；实现在 7.2】

- 【作者 2026-11-27「fixes G :: type (structure) 必须带有 type，采用 the type 所对应的 concept 来」】
- structure 子句不是假设。【作者 2026-11-27「不是。如果用户想让它是，必须写 assumes "group G" (structure)」】
  它的内容是"项加类型"。【作者 2026-11-27 提出「建议改变 structure clause 为 `structure "G or some compound term" :: "'a group"`」，此后一直照此写】
- 带标记的假设作为假设，与没有标记的假设由 B 区同样处理；这与它作标记是两件互不相干的事。
  【作者 2026-11-27「确认 assumes "group G" (structure) 保留，等于 structure "G" :: "(_, _) group_scheme" 加一条普通假设，此假设还是要走 assumption destruction 去提取 concept facts 进 the intro table」】
  一条普通假设何时走 assumption destruction 归 B 区：2026-11-30 起默认不自动拆（选项 `auto_concept_extraction` 默认关），见 `CONCEPT_FACT_ENTRY_PLAN.md` 1.3。
  所以上面那句原话在这里的效力是"标记不改变它作为假设的待遇"（concept D 的读法）。
  取消 record extension 之后没有 `_scheme`，它等于的是 `structure "G" :: "_ group"` 加一条普通假设。
  它与 3.4 的 `assumes "C K ⟦structure⟧"` 同义，两种写法都留。【作者 2026-11-30「我觉得留着挺好的？」】

### 3.3 没有语句头的命令

```
fun f :: "…" where (structure "G" :: "'a group") "f G x = x * x"
term (structure "G" :: "'a group") "x * y"
```
- 只标记，不是假设（这些命令的项没有前提的位置）。
- 位置：有 `where` 的命令写在第一个 `where` 之后；没有 `where` 的写在命令名之后。
  【作者 2026-11-27「我建议全部扩展其语法……甚至包括 `term (structure "group G") "some term"`」；2026-11-29「建议 fun f :: "…" where (structure "G" :: "'a group") "f G x = x * x"」；
  知道它要改 Pure 六个文件、约 100 到 150 行（7.3、7.4）之后，2026-12-05「建议留」】
  这个位置规则跟着关键字 `where` 走，几处位置因此照写进文档：`interpretation I: L where (structure "K" :: "T") G = "t"`；没有 `where` 而带 `(in C)` 的命令写在 `(in C)` 之前。
  写错位置、写了两处：不另设报错，留下的 `( structure "…"` 由命令自己的 parser 拒绝（`Pure/Isar/parse.ML:336-353`）【自决，评审 `concept_D_overdesign_review_2026-12-05`】。
- `lemma` 一族不接受它，用语句头上的标记：先扫的那一遍不处理关键字种类是 `thy_goal_stmt` 的命令，括号留给命令自己的 parser 拒绝，不另拟文案。
  【自决，小组 `wf_3373713c-431`：否则 `lemma obtains a where (structure …) …` 会管到整条 lemma；做法：评审 `concept_D_overdesign_review_2026-12-05`】
- 括号只在命令自己的函数运行期间存在。命令把证明交给用户时，括号里结构项的变量在证明的 context 里都已固定的标记，成为外层语句的标记：第 4 级、排在别的外层标记之前、照括号里的书写先后；
  这正是 `lemma` 头上的标记在它的证明里的位置。结构项里有证明里没有固定的变量的标记不进证明（3.4"范围"），如 `fun`、`function` 每条等式各自封闭的 `G`、theory 层命令的自由变量；
  那里要用的话在证明里写 `fix G :: "'a group" (structure)`。证明结束后什么都不留。
  `termination` 是另一条命令：结构的变量在它的证明里固定时（在固定了 `G` 的 context 里）它自己带括号；每条等式各自的 `G` 在它的证明目标里是被绑住的，要在证明里写 `fix … (structure)`。
  `notepad` 自己不读项，括号只在交出时检查一次；结构里有没有固定的变量时报错，与 `context … begin` 同一句（3.5 表）【作者 2026-12-08「好」，答"theory 层 `notepad` 上括号里的变量没有固定时，报错吗"】。
  【交出的做法：作者 2026-12-08 把这一条交给一个 Fable agent 决定（`concept_D_bracket_handover_decision_2026-12-08/DECISION.md`，不提交）；原先"证明里括号仍然生效"是小组 `wf_e7b82bcf-181` 自决的】
- 括号里的名字指括号所在处的那个变量；项里面的 binder 不截走它。【自决，小组 `wf_3373713c-431`】
  例：`term (structure "G" :: "_ group") "λG. 𝟭"` 里 `𝟭` 是外面那个 `G` 的。`fun` 的等式里的自由变量 `G` 与括号里的 `G` 是同一个，由那条等式一起封闭。
- 级别【自决，评审 `concept_D_marks_positions_review_2026-12-06` S2】：括号的结构项里的变量被 `fun`、`inductive` 给 clause 加的封闭绑住时，照 3.4"范围"它是第 1 级、范围是那条 clause，排在同一范围的标记之前；否则是第 3 级、排在最前（4.1）。这是命令自己读的项；在它开的证明里括号是第 4 级（上一条）。
  所以括号在每条命令里都胜过同一范围或更宽范围的标记，与 `lemma structure "G" :: "'a group" shows "group H ⟦structure⟧ ⟹ x * y = …"` 读 `G` 相同，不随用户看不见的封闭变。
- 在全新的 theory context 里读项的命令（`axiomatization`、HOL 的 `specification`、`sublocale A ⊆ …`，以及 AFP 里同类的命令）通道够不着。
  **括号写在它们上面报错，不另用 theory data 支持。**
  【作者 2026-12-03 07:56 UTC「好」，答的是"`axiomatization` 与 HOL 的 `specification` 这两个命令上不能写 `(structure …)` 括号，写了报错，这收窄了「全部扩展其语法」那句，写在项里面的 `C K ⟦structure⟧` 照常可用，这样可以吗"；
  `sublocale A ⊆ …` 属 locale 一族，随 3.5 他同日的「不为它升级任何功能」；AFP 里同类的命令照同一个机制被拒绝，是 concept D 的读法。建议出自小组 `wf_290322ef-a5f`】
  - 理由：这个拒绝是通道本来就有的（7.3），不花任何东西；用 theory data 支持要给括号第二个存放处，并在每个 theory 层命令与它开的证明结束处清掉。
  - 写在项里面的标记（3.4）不经通道，这三个命令靠它（读源码得出，没有实测）：
    `axiomatization` 的全部命题是一次检查，管整条语句的标记管到每一条前提与结论；
    HOL 的 `specification` 每个命题各自读，标记只管它所在的那一个命题，也到不了它开的证明（与 `typedef` 相同，3.4），别的命题里要再写；
    `sublocale A ⊆ …` 的表达式里只有被 binder 限住的标记可用（3.5），要整条的就改写成 `context A begin sublocale … end` 再带括号，两种写法做的是同一件事。

### 3.4 写在一段项的文本里面的

**`k⇘C K⇙`**：只管这一个符号，按 `C` 读 `K`。例：`x ⊑⇘div_monoid M⇙ y`。【作者 2026-11-29，见 6.5】
- 文法不用改：下标的位置接受任意项（D 区文件 6.1）；concept 谓词的值是 `bool`，真正的结构项的头不会是它。
- `K` 被约束到 `C` 的类型。某张表里有个名字恰与 concept 谓词同名时，在这个位置把谓词也作为一个候选，由类型定。【自决，小组 `wf_3373713c-431`】

**`C K ⟦structure⟧`**：命题 `C K` 照旧是命题，同时标记 `C K`。
【作者 2026-11-29 提出：「或者要么就 `group M ⟦structure⟧ ==> f x`」】
- `lemma "group M ⟦structure⟧ ⟹ f x"` 等于 `lemma structure "M" :: "_ group" shows "group M ⟹ f x"`，证明体里也有这个标记。
  【作者 2026-11-29「相当于 `lemma structure M :: group shows "group M ==> f x"`」；「我想……后的 proof block 中也有是 structure "M" :: "(_, _) group_scheme" 的」】
- `⟦structure⟧` 比各个连接词结合得紧，正好管它前面那个应用：`group M ⟦structure⟧ ⟶ P` 里它管的是 `group M`。
  `⟦A; B⟧ ⟹ C` 照旧；`⟦group M ⟦structure⟧; x ∈ carrier M⟧ ⟹ P` 可以写。【自决，小组 `wf_3373713c-431`】
- 范围【自决，同上】：管到它的结构项里的变量还有意义的最大范围。
  结构项里没有被绑定的变量：整条语句，`lemma` 一族与证明里的语句还包括它的证明体。
  concept 的 header 里，每条假设、每个 `where` 的右边各是一条语句，写在里面的标记只管它自己（D 区文件 6.9 的 H1.2）。
  【作者 2026-12-11 经会话 TAT concept 转来「把"管的是整个 header"这个行为仅作用于 lemma 之类的」；`where` 的右边：同日「赞同 where 的右边照同样的规则」】
  结构项里有被绑定的变量：最靠里的那个 binder 的体；这样的标记进不了证明体（证明里 `fix M` 之后是一个新的变量）。
  结构项里有 −200 定不下来的符号或名字时（它有几个候选、要等类型推断来挑），范围按 −200 读出来的结构项定，其中每个还没定的候选的结构项都算在内：只要某个候选提到被绑定的变量，就照它定。
  【自决，小组 `wf_290322ef-a5f`，2026-12-03；小组 `wf_3373713c-431` 的裁定里原有这一句；代价作者 2026-12-12 09:03 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 3 条）】
  例：`∀M :: nat group. group M ⟦structure⟧ ⟶ comm_group (quotient N) ⟦structure⟧ ⟶ …`，外面另有一个标记过的群 `G`。`quotient` 的候选是 `M` 的与 `G` 的，所以第二个标记的范围是 `∀M` 的体，哪怕类型推断最后挑的是 `G` 的。
  要它管整条语句，就写 `comm_group (quotient⇘G⇙ N) ⟦structure⟧`。
  这样定的理由：每个标记的范围与先后在 −200 就定下，不随后来的类型推断变，加减一个类型标注不会改变远处一个符号的读法；不在任何 binder 之内的标记不受影响。
  `fun`、`inductive` 的等式里说到被那条等式的封闭绑住的变量的：那一条等式；别的管整条命令（D 区文件 6.3.7"多个 clause 的命令"）。`term "…"`：那一个项。
- 一个标记的结构项里不能再写标记，写了报错（D 区文件 10.1）；结构项里可以写注解 `t ⟦structure: C K⟧`，读这个结构项时当场读。
  【自决，裁定 `concept_D_marks_reading_team_2026-12-07/RULING.md` 1.11；文案作者 2026-12-07 16:03:37 UTC「可以」】
  它到不了 `typedef`、`function` 自己开的证明（那些证明的目标是由检查过的项另造的）；结构的变量在证明里已固定时（在固定了 `G` 的 context 里的 `typedef`、`interpretation`）那里用 3.3 的括号；
  没有固定时（`function` 每条等式自己的 `G`），在证明里写标记。
- 证明里可以写：`fix M assume "group M ⟦structure⟧"` 给它后面的证明文本设表。【作者 2026-11-29「赞同 fix M assume "group M ⟦structure⟧"」】
  这是对作者 2026-11-22 "表由带语句的命令定下，证明里的命令不添来源"开的口子：写出来的标记可以添，别的照旧不添。
  别的证明命令【自决，小组 `wf_3373713c-431`】：`have`、`show` 的标记管这条语句与它自己的证明；`obtain K where "group K ⟦structure⟧"`、`define` 管它后面的证明文本；
  `assume … for K`、`obtain … for K` 里说到 `for` 变量的标记不往后带（那个变量之后不存在）；`consider` 的各个分支不往后带。
  `use_concept K: "C t" …`（E 区的证明命令：等于 `have K: "C t"` 加上在 `t` 处导入，导入的规则留到块结束；
  作者 2026-12-02 在会话 concept E 定了要做，03:41:38 UTC「要做证明体里的 import_concept」、05:16:16「批准」，concept D 核过）【自决，答 concept E 的询问】：
  它自己不给任何 notation，与带参数的 `import_concept sub`、全局的 `import_concept int.group` 不往表里加条目（作者 2026-11-15）一致，也与"只看写出来的标记"一致；
  语句里写了标记时（`use_concept K: "group (G.sub H) ⟦structure⟧"`），标记管这条语句、它自己的证明、以及它后面直到块结束的证明文本，与 `obtain` 相同，因为它导入的规则也留到块结束。
  没有标记时，`G.sub H` 上的符号照常可以写带下标的（`x *⇘G.sub H⇙ y`，按类型读，4.4）。

**`t ⟦structure: C K⟧`**：只标记，不加前提。采纳。
【写法是作者 2026-11-29 提的「我们能否写 `f x [structure: group M]` 这样的写法」；采纳与否作者 2026-12-02「交给你自决了」，concept D 定为采纳；细则出自小组 `wf_3373713c-431`】
- **它只管它注解的那个项 `t`，处处如此，没有特例。** `t` 之外的文本不受它影响；它不进任何证明的 context。这与之前 light_locale 的注解 `t ⟦structure: S⟧` 相同。
  【作者 2026-12-03「"(λx y. x * y) ⟦structure: group G⟧" 这很清楚啊，就是只限定于这个引号内的内容啊」；「`t ⟦structure: C K⟧` 这个影响 the context 是可有可无的，犯不着为此专门 dirty hack」「好的，不设特例。」】
  - 例：`concept_instance … where mult = "(λx y. x * y) ⟦structure: group G⟧"`：这个值里的 `*` 是 `G` 的，声明的别处不受影响。
    `rewrites "Units = {1, - 1} ⟦structure: monoid int.monoid⟧"`：这条等式里的 `Units` 是 `int.monoid` 的。
    `lemma "P x ⟹ x * y = z ⟦structure: group G⟧"`：标记管 `x * y = z`，不管 `P x`，不进证明。`have "x * y = y * x ⟦structure: group G⟧"`：管这条等式，它自己的证明里没有这个标记。
  - 要标记管整条语句、进证明，用带命题的 `C K ⟦structure⟧`（上一条）或语句头上的写法（3.2）。
  - 做法【自决，实现】：stage −200 读到它时，把 `C K` 这条来源只加在 `t` 这一段里；常量留着，到 Pure 的出口才去掉（7.1），所以 `C K` 里写的类型一直约束着复制出去的结构项。
    在 `t` 里它与被 binder 限住的标记同一级（4.1 第 1 条），范围靠里的在前；所以它排在语句的标记、块的结构之前，写在一个项上的注解说了算。
    没有模式，没有记号；`Syntax.check_terms_marks`（7.1）不为它做任何事，从不把它交回。
    3.3 的括号也是"给一个项套上标记"，但它的范围随它的结构项（3.3），注解的范围总是 `t`；两者要分得出，所以各用一个常量（7.1）。
- 用在只想让一个式子照某个结构读、又不想加前提的地方：`C K` 已是上下文里的 fact 时证明里的一条 `have`、方法与 attribute 的参数、字段的值。
- 来历是 light_locale 的注解写法（其计划的决定 17）。单方括号与 list 的写法相撞，用 `⟦…⟧`。第一版只读不印。
- 它的优先级照 Isabelle 自己的类型约束 `t :: T`：`A ⟹ B ⟦structure: m⟧` 只挂在 `B` 上，要挂在整条上加圆括号：`(A ⟹ B) ⟦structure: m⟧`。

### 3.5 第一版哪里能写

| 位置 | 第一版 |
|---|---|
| 长格式的 `lemma`、`theorem`、`corollary`、`proposition` | 3.2 的三种、命题后面的 `(structure)`（`shows "C K" (structure)`）与 3.4 的都行 |
| 短格式的 `lemma "…" if "…" for x :: T (structure)` | `for` 上的 `(structure)`、结论与 `if` 的命题后面的 `(structure)`、3.4 的都行 |
| `context … begin` | 同长格式；标记里的变量要先 `fixes` |
| `notepad` | 3.3 的括号；结构里的变量要已固定（在固定了它的 context 里），否则报错，与 `context … begin` 同一句 |
| concept 的块、实例的块里的语句 | 同上，标记排在块的结构前面 |
| Isar 证明里 | 命题后面的 `(structure)`（`assume "C K" (structure)`，标准写法）与 3.4 的两种都行；`fix`、`obtain`、`define` 的变量上的 `x :: T (structure)` 也行；证明里语句的 `for` 与 `consider` 的变量上的报错（见表下） |
| `fun`、`definition`、`inductive`、`term` 等 | 3.3 的括号与 3.4 的都行 |
| `concept_instance` | 3.3 的括号；`for` 变量上的 `(structure)`；`if` 子句后面的 `(structure)`；各处项里面 3.4 的两种，都不报错（见表下）：`if` 子句里的 `C K ⟦structure⟧` 管整条声明；注解 `t ⟦structure: C K⟧` 写在哪里都只管 `t` |
| `locale`、`experiment`、`class`，`interpretation` 等的表达式 | 管整条语句的标记报错，不支持（见表下）；被 binder 限住的标记可用；非 concept 类型上的 `(structure)` 是 Isabelle 的结构（块外 warning，strict mode 下报错；`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2） |
| concept 的 header | 整条 `C K` 的假设本来就给 notation（4.6），写在它上面的标记不另起作用；写在一条假设或一个 `where` 的右边里面的标记只管它自己（3.4；D 区文件 6.9 的 H1.2）；字段的 mixfix 位置上的 `(structure)` 报错 |
| `obtains` 的变量、每条等式后面的 `for`、`interpretation … for` 上的 `(structure)` | concept 类型上的报错；非 concept 类型上的是 Isabelle 的结构（块外 warning、strict mode 下报错，块里报错）；没写类型的报错（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2） |

- `context fixes G structure "G" :: "_ group" begin …` 要能写。【作者 2026-11-27「要允许 `context fixes G  structure "group G" begin ...` 这种语法」】
  同一天他把 structure 子句改成"项加类型"（3.2「建议改变 structure clause 为 `structure "G or some compound term" :: "'a group"`」），所以这里写成 `"G" :: "_ group"`；
  不带类型的 `structure "group G"` 报 10.1 的 `The structure "…"⌂ must be annotated with a concept type`（7.2"没写类型由 −200 报错"）。
- **证明里两种写法都收，意思相同；`assume "group G" (structure)` 是标准写法**，`assume "group G ⟦structure⟧"` 是它的同义写法。
  【作者 2026-12-04「为什么不两种都收，意思相同？」「`assume "group G" (structure)` 这才是标准写法呀」】
  - 范围【证明命令：自决，把他的话推到别的证明命令上；语句头与短格式：作者 2026-12-05「可以的」，3.2 表下】：凡 `Parse.propp` 读一条命题的地方，命题后面都可以接 `(structure)`，与 `"C K ⟦structure⟧"` 同义，管到哪里照 3.4。证明命令里是：
    `assume`、`presume`；`have`、`show` 的命题与它们的 `if` 部分；`obtain … where "C K" (structure)`。命题不是 `C K` 时报错，与 `assumes "…" (structure)` 相同。
    `fix G :: "'a group" (structure)` 与语句头上的 `fixes G :: "'a group" (structure)` 同义（必须带类型），管它后面的证明文本，同 `obtain`。
    `obtain G :: "'a group" (structure) where …`、`define G :: "'a group" (structure) where …` 同样：变量此后仍是固定的地方都收【自决，评审 `concept_D_marks_positions_review_2026-12-06` S9】。
    变量上的 `(structure)` 在命令做完时才生效：它不管 `obtain` 自己的 `where` 子句，也不管 `define` 自己的等式（否则等式右边会借正被定义的这个变量来读）；
    要管 `where` 子句，用命题后面的写法 `obtain G where "group G" (structure) and "x * y = y * x"`。【自决，评审 `concept_D_stored_vs_computed_audit_2026-12-08` 第 9 条；代码本来如此】
    证明里语句的 `for`（`have … for G :: "'a group" (structure)`、`assume … for …`）上 concept 类型的报错：那个变量之后不存在（3.4），用 D 区文件 10.1"写在不接受它的地方"那句，引号里是 `for`。
    `consider` 的变量（`consider G :: "'a group" (structure) where … | …`）同样报错，引号里是 `consider`【作者 2026-12-06 12:12 UTC「可以」】。
  - 给 agent 与文档讲的是引号外的写法；引号里的 `⟦structure⟧` 用在没有语句头可写的地方（一行写完的 lemma、被绑定的变量底下）。
  - 实现：`fix` 的 parser 今天就收 mixfix（`Parse.vars`，`parse.ML:387`），只要 `Proof.fix_cmd` 用 7.2 的函数把 `(structure)` 取走、往槽里添一个标记。
    标记这样造：`T` 只 parse 不 read，写出来的类型名留着；固定 `x` 之后，用 `Syntax.check_terms_marks` 检查 `Pure.implicit_structure (x :: T)`，头上带 `Mixfix.Structure` 的位置（7.4），交回的标记经 7.1 的"添"进槽。
    `obtain`（`Obtain.obtain_cmd`）与 `define` 各一处同样的调用；两个文件都在 7.4 的单子上，那里本来就写槽。
    命题后面的 `(structure)` 见 7.2：`Parse.propp` 读到它，记在命题字符串的输入标注上【作者 2026-12-05「可以的」】。
- 不能写的地方一律报错，不会悄悄不起作用。【自决，小组 `wf_a0d5ea22-902`】
- 表里说"管整条语句的标记报错"的那一行（locale 一族），说的是语句头上的标记与带命题的 `C K ⟦structure⟧`。
  注解 `t ⟦structure: C K⟧` 只管它注解的项（3.4），从不管整条语句，所以在这些地方照常可用，命令不必为它做任何事。【自决，随作者 2026-12-03 对 3.4 的决定】
- `context assumes "group G ⟦structure⟧" begin` 而没有 `fixes G`：Isabelle 把 `G` 绑成 `⋀G`，标记指的变量不存在，报错。【同上；探针 10】
- **`locale`、`experiment`、`class` 的元素里，以及 `interpretation`、`global_interpretation`、`sublocale`、`interpret` 的 locale 表达式里（实例项与 `rewrites` 等式），管整条语句的标记报错，不支持。**
  【作者 2026-12-03 07:48 UTC，答"`locale` 里写管整条语句的标记，第一版报错还是支持"：「我们不管 locale 的认为，不为它升级任何功能」。
  concept D 的读法：不为 locale 一族做任何支持，写了就报错；"以后放开"也不列为要做的事。报错与改写的办法出自小组 `wf_290322ef-a5f`（裁定 `concept_D_notation_rewrite_team_2026-12-03/RULING_small_questions.md`）】
  `locale L = fixes G :: "'a group" (structure)` 也在其内，它是用惯 HOL-Algebra 的人最先会写的。下面是为什么不报错不行，与报错之后的改写办法。
  - 理由：这样的标记在检查之后没有地方存。locale 的体每次打开都由 `Locale.init` 从存下的参数、谓词、defines 与 notes 重建；interpretation 的证明开在由检查过的项另建的 context 上。
    不报错的话，标记在声明的那一次检查里起作用、在体里悄悄失效，违反上面"不会悄悄不起作用"。
  - 支持它是一项单独的设计：每个 locale 要存一份标记，重新进入时加回来，还要回答"扩展一个 locale 时继不继承它的标记、排在自己的前还是后""`sublocale` 给不给""class 的参数成了常量之后标记指什么"。这些都不做。
  - locale 表达式不能照 `typedef` 那样"只在这一次检查里起作用"：一个表达式不是一次检查，实例项按 locale 逐个检查、`rewrites` 另外检查、最后又整个读一遍（`expression.ML:383-441`），同一个标记会在其中几次起作用、另几次不起作用。
  - 改写的办法：用 `concept` 代替 `locale`；locale 里面套一层 `context L begin context structure "G" :: "_ group" begin … end end`；单条 lemma 写 `lemma (in L) structure "G" :: "_ group" shows …`；
    `experiment` 换成 `context fixes G :: "'a group" (structure) begin … end`；证明里的 `interpret` 之前写一条标记（`assume "group G ⟦structure⟧"`）；
    `interpretation`、`global_interpretation`、块里的 `sublocale` 用 3.3 的括号，或写下标。
    （这些办法是读源码得出的，没有实测。）
- **`concept_instance`**【自决，小组 `wf_2c2c1cff-6fa`，裁定 `concept_D_instance_marks_team_2026-12-03/RULING.md`；`where` 子句的值与 `rewrites` 里的注解不报错：作者 2026-12-03，第 9 节第 13 条。读源码与计划得出，没有实测】
  命令的写法是 `concept_instance [(in C)] x: D [= 项] [where …] [rewrites …] [if …] [for …]`（C 区文件 5.1）。
  - 括号照 3.3 写：有 `where` 的写在第一个 `where` 之后；没有 `where` 的写在命令名之后、`(in C)` 之前。命令经 `Toplevel.local_theory_to_proof'`，通道够得着（7.3），命令不为它写代码。
  - `for G :: T (structure)` 与 `fixes` 上的同义（3.2），必须带类型；命令用 7.2 的同一个函数先把 concept 类型上的 `(structure)` 从变量上取走。
    `T` 不是 concept 类型的照 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2：块外是 Isabelle 的结构、带 warning（strict mode 下报错），`concept_instance (in C)` 里报错；没写类型的由 D 区文件 6.15 的钩子报错。
  - `if g: "C K" (structure)` 与 `if g: "C K ⟦structure⟧"` 同义，同 `assumes "C K" (structure)`（3.2）。
  - 类型的写法 `if G: "'a group" (structure)` 等于 `for G :: "'a group" (structure)` 加 `if G: "group G"`；标记与条件的 concept 都照写出来的类型名认。这种子句引号里是类型，写不了项里面的标记，所以要有这一种写法。
  - `名字: "t"`、`where` 子句的值、`rewrites` 等式后面不接 `(structure)`，照旧是命令自己的语法错误；要 `名字: "t"` 的结构 `t` 作整条声明的 implicit structure，用括号。
  - 例：`concept_instance sub: group where carrier = H  mult = mult  one = one  inv = inv if G: "'a group" (structure) and closed: "⋀x y. x ∈ H ⟹ y ∈ H ⟹ x * y ∈ H" and … for H :: "'a set"`：`mult`、`*`、`carrier` 都是 `G` 的。
  - **范围**：这条命令里管整条语句的标记，管整个声明、类型层逐个再读的 `where` 子句的值、`rewrites` 等式与命令开的证明；命令结束之后没有。
    理由：类型层逐个再读 `where` 子句的值（C 区文件 5.1 第 1 步），标记不带过去，同一个值就两次读得不同；带过去之后，`rewrites` 与证明不另花什么。
  - **`where` 子句的值（`路径 = "…"`、`others = t`、`= t`）、`名字: "t"` 与 `rewrites` 等式里写的标记只管那一段文本，不报错**
    【作者 2026-12-03，原话在 3.4 的 `t ⟦structure: C K⟧` 一条】。
    例：`mult = "(λx y. x * y) ⟦structure: group G⟧"`：这个值里的 `*` 是 `G` 的，条件与别的值不受影响；要 `G` 管整条声明，把标记写在参数或 `if` 子句上，或用括号。
    注解 `t ⟦structure: C K⟧` 处处只管 `t`（3.4），所以这个值无论是在第 1 步里与条件一起读、还是由类型层单独读，读法相同，不需要别的做法。
    已知的角落【待核】：带命题的 `C K ⟦structure⟧` 写在一个值的里面（如值是一个含它的集合表达式）时，它管它所在的那一批文本；值与条件一起读时这一批是整个声明，单独读时只是这个值。
    这种写法没有见到用处；真要处理，命令给每个值套一个只在这次检查里存在的界线即可（session `Concept` 自己的常量，不改 Pure）。
  - **实例的块不因此多来源**：`context sub.group`、`lemma (in sub.group)` 的来源照旧是实例项（体内实例再加宿主，4.1）；声明里写的标记是这一条声明的，不出这条命令（3.3"证明结束后没有"；3.4 的范围）。
    所以全局带参数实例的块里，参数 `G` 不是来源，即使声明里给它写了标记。要它的运算：写下标 `x *⇘G⇙ y`；在语句里写标记；
    在块里套一层 `context structure "G" :: "'a group" begin … end`（它排在实例项前面，`carrier` 因此是 `G` 的）；或把实例写成体内实例 `concept_instance (in group) …`，宿主排在实例项之后。
  - C 区别的命令不另立规则：`concept_family` 不读项；`context C.x begin` 不接受元素，块里的语句照表里"concept 的块、实例的块里的语句"一行；`命令 (in C.x)` 照那条命令自己的一行；`import_concept` 不读项；`use_concept` 照"Isar 证明里"一行。

## 4. 读法

### 4.1 先后

一个符号的候选按下面的次序排，先由类型挑（D 区文件 6.6 的 R4、6.7 的引擎）。
类型挑不开时，列表的先后在两处起作用：key 重合（名字相同、实例化之后 pattern 相同）时只留靠前的；类型已定、几条来源都有条目对得上时取最靠前的那条来源（D 区文件 6.3.10、6.6 的 R4）。类型定不下来时不按先后兜底（本节末"类型定不下来时"）。
1. 被 binder 限住范围、范围盖住这个符号的标记：范围靠里的在前，范围相同的按书写先后。注解 `t ⟦structure: C K⟧` 在这一级，范围是 `t`（3.4）。
2. 当前证明块里已经写下的标记，按书写先后。
3. 正在读的这条语句里管整条语句的标记，按书写先后；语句头上的与引号里的算同一层。
   3.3 的括号在命令自己读的项里算在这一层、排在最前；括号的结构项里的变量被 `fun`、`inductive` 的封闭绑住时，它在第 1 级（3.3"级别"）。
4. 外层的语句与块的标记，靠里的在前。
   进入一条语句的证明时，读这条语句时用的第 2 至 4 级原样成为证明里的第 4 级，先后不变（第 1 级不进证明，3.4）；所以语句与它自己的证明读得一样。
   命令的括号照同一条：在命令开的证明里它是第 4 级的第一个（命令读项时它是第 3 级的第一个，theory 层命令没有第 2 级）。
5. 所在块自己的结构（concept 的块、实例的块）。实例的块里先是实例项，再是它的宿主。
- （不编号）块外有 Isabelle 的默认结构时：已有库里被顶替的 indexed 常量作用到它上（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.4）。它不是标记，是第 1 节的例外。
6. 类型自带的常量。
   例外（只对名字）：Isabelle 此处对这个短名的读法，若是在某个标记生效之后、在它管的范围里才有的（在标记管的 context 里 `definition inv`），它排在这个标记之前；两边类型都对得上时读刚定义的那个。
   在标记生效之前就有的常量照旧排最后。只在类型挑不开时起作用。细则与判定的做法在 D 区文件 6.1"名字类 trigger"后果第 3 条。
   打印照同一个先后：Isabelle 的读法排在前面的标记，不让这个常量印成长名（D 区文件 6.4"打印"第 4 步）。
   【作者 2026-12-06 14:09:03 UTC 在会话"Pure 加局部类型缩写"里「赞同也改成读刚定义的那个」，答的是那个会话转来的问题"项一侧……在标记管的 context 里 definition inv，之后裸写 inv，两边类型都对得上时现在读 concept 的"；concept D 在那个会话的转录里核过（排队的消息）】

来历：
- 实例的块里宿主也是来源，排在实例项之后。【作者 2026-12-03 08:04 UTC「按你建议来」；concept D 的建议是"宿主也算，排在实例之后"】
  宿主的 concept 取自实例声明里的 `(in C)`，不看任何 fact。
  例：`concept_instance (in ring) units: group …`，`context ring.units begin lemma "x ∈ carrier ⟹ x + y = y + x"`：`carrier` 是单位群的（实例在前）；`+` 单位群没有，读成环的加法。
  宿主自己的、被实例盖住的写 `carrier⇘\<S>⇙`。`context group.sub` 这种实例与宿主同一个 concept 的块里，同一个 key 都是实例的。
  理由：实例是在宿主的块里声明的，它的块里要说实例与宿主的运算之间的关系；带名字的 `context` 不接受 structure 子句，没法给整个块另加一次标记。
  这与 4.2（标了商群，它的宿主不自动成为 implicit structure）不相抵：那一条说的是标记，这一条说的是块。
- 同一层先写的胜。【作者 2026-11-27「(a) 跟我们以前讨论的机制一样，左边的胜出」】
- 语句头上的与引号里的同一层。【作者 2026-11-29「很好，赞同同一层按书写先后」】
  例：`lemma fixes M :: "'a group" structure "G" :: "'a group" shows "group M ⟦structure⟧ ⟹ (x::'a) * y = y * x"`，`G` 先写；`G`、`M` 同类型，两条 `*` 是同一个 key，`x * y` 是 `G` 的
  （写出来的 `'a` 排除了 Isabelle 的 `times`；`x`、`y` 不标类型时照下面"类型定不下来时"报错）。要 `M` 的写 `x *⇘M⇙ y`，或把 `M` 的标记写到语句头上 `G` 的前面。
- 标记排在所在块的结构前面，块的结构仍是 implicit structure。【作者 2026-11-27 对"覆盖指排在前面还是完全替换"答「(a)」，即排在前面】
- 第 1、2、4 条是把上面三句推到 binder 与证明上【自决，小组 `wf_3373713c-431`】。
  同一个证明块里先写的在前，所以后写的标记不会悄悄改掉块里已经读得出的符号；代价是后写的同类型的标记对两者都提供的符号不起作用，要写下标。
- 直接套在一起的 binder 算一个（`⋀G H.`、`∀x. ∃y.`、`fun` 与 `inductive` 给每条等式加的封闭）【自决，同上】。
  否则 `inductive R where "group G ⟦structure⟧ ⟹ group H ⟦structure⟧ ⟹ R G H (x * y)"` 里谁胜出，取决于 Isabelle 封闭变量的次序，那个次序用户看不见。

先写的标记影响后写的标记自己的结构项的读法，反过来不影响。
例：`structure "G" :: "'a group" and "H ((x::'a) * y)" :: "_ some_concept"` 里 `*` 是 `G` 的；`lemma "group G ⟦structure⟧ ⟹ comm_group (quotient N) ⟦structure⟧ ⟹ …"` 里 `quotient` 是 `G` 的。
【作者 2026-11-27「先左边生效，然后可影响右边的」】
语句的其余部分用全部标记读。同一段文本在某个标记里面与在语句别处因此读得不同时，不出声。【自决；代价作者 2026-12-12 09:03 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 2 条）】

**类型定不下来时**（一个符号的几个候选类型不同，而文本没有把它的类型定下来，如群的块里操作数没写类型的 `x * y`，候选是群的乘法与 Isabelle 的 `times`）：
报错，不按先后兜底。
【作者 2026-11-09 定「仍未决定的占位一律报错，不按优先级兜底」，并接受了后果：借用 `+`、`*` 的 concept 的块里，元素类型没被别处定下的语句要标注（D 区文件 6.4 第三步）。
报错是他自己提的，A[7700]（2026-11-09 01:12 UTC）：原常量参与解析，「若结束时还无法唯一确定 the notation constant 则照旧报错」；同日 A[8179] 他对「"G 胜"不是一条规则，是合并或类型的结果」答「没错」】
所以类型定不下来时先后不起作用。

"书写先后"的算法【自决，小组 `wf_3373713c-431`】：各条命题按 Isabelle 读它们的次序，一个项里先函数后参数、从左到右。它与文本的次序有两处不同：
- 带 `if` 的写法：Isabelle 先读 `for` 与 `if`、再读结论，与等价的长格式 `fixes x assumes "A" shows "C"` 相同。
  这样的写法有：短格式的 `lemma "C" if "A" for x` 一族；证明里带 `if` 的 `have`、`show`、`assume`、`presume`；`fun`、`function`、`primrec`、`inductive` 写成 `"C" if "A"` 的 clause；`axiomatization … where … if "A"`。
  唯一反过来的是 `definition … where "C" if "A"`：它先读结论（`specification.ML:143-147`）。
  `concept_instance` 也照命令读的次序【自决，小组 `wf_2c2c1cff-6fa`】：括号在最前（D 区文件 6.3.7 第 3 条）；然后参数上的标记（`if K: "类型"` 引入的在前，然后 `for` 变量）；
  然后条件（`名字: "t"` 在前，然后各条 `if`，同 C 区文件 5.2 实例的前提表）；最后 `= t` 与 `where` 子句的值。`rewrites` 不在这一批里，第 3 步才读。
  **这些写法里照 Isabelle 读的次序算，不照文本算**【作者 2026-12-03 07:40 UTC「按你建议来」；concept D 与小组 `wf_3373713c-431`、`wf_290322ef-a5f` 的建议是照 Isabelle 读的次序，并向他说明了这在带 `if` 的写法里与「左边的胜出」的字面相反】。
  所以 `if` 里的标记排在结论里的标记之前，也可以帮着读结论里的标记。
  例：`lemma "comm_group (quotient N) ⟦structure⟧ ⟹ x ⊙ y = y ⊙ x" if "group G ⟦structure⟧" for G :: "'a group" and N :: "'a set"` 里，`quotient` 读成 `G` 的，与长格式 `assumes "group G ⟦structure⟧" shows "comm_group (quotient N) ⟦structure⟧ ⟹ …"` 相同。
  理由：短格式与它的长格式读法相同；"`if` 引入结论要用的结构"是最常见的写法；不用把位置信息带进检查。
- 会调换参数的写法（`[x←xs. P]` 内部是 `filter (λx. P) xs`）。

### 4.2 标记不带出别的结构

标了商群，它的宿主不自动成为 implicit structure；要的话再写一条标记。【作者 2026-11-27 第 5 问「(a)」】

### 4.3 类型

标记与语句的命题在同一次类型检查里读。【作者 2026-11-27「确认标记与语句的命题放在一起检查」】
读符号之前要知道的只有每个标记的 concept，它是写出来的；其余类型由推断与语句的命题一起定。
单独先检查标记会把它的类型提前定死（探针 4），所以不那样做。
同一个结构项被放到几个符号旁边时，各份拷贝共用同一个推断参数（探针 14）。

### 4.4 写了结构的写法 `k⇘r⇙`

【不看 fact：作者 2026-11-29；细则：自决，小组 `wf_181986a4-d2d`】
1. `r` 写成 `C K`：按 `C` 读 `K`。
2. `r` 是上下文里的 implicit structure（按项比较）：用它的标记给的 concept 的表。
3. 第 2 条没有这个 key 名：按 `r` 的类型读（6.3）。
4. 第 1 至 3 条都加上形状对得上的实例的表（比的是复合之后的结构项，D 区文件 6.6 的 R1 第 3 步）：添上，不排在前面，也不漏掉，两个不同的项是歧义（D 区文件 11.2 第 11 条）；实例的表只添 key（第 6 节），所以通常不会撞。
   第 1 条（写了 `C K`）里 `C` 与这些实例的表都没有这个 key 名时报错，不转去按类型读（D 区文件 6.4 第一步 (c) 第 1 条）。
读出两个意思时报歧义，报错里写出该写的 `k⇘C r⇙`（6.5）。
报歧义之前不去查 intro table 里关于 `r` 的 fact【自决，小组 `wf_290322ef-a5f`，2026-12-03；与作者 2026-11-29「批准带下标的写法不再看 concept fact」一致。他同日问过「此外我们还可以查一下 concept_fact intro table 中 `concept_predicate M` 看有哪些 concept_predicates 注册了，来看看能否唯一确定。你觉得如何？但这样是否又会导致 parsing 时候需要 assumption destruction？」，concept D 当时答不建议，他随后定了报歧义的规则（6.5），没有再提查表】：
- 语句自己的假设在读语句时还不在任何表里（它们与结论在同一批里检查，之后才激活）；要用就得恢复对未检查的项的扫描。
- 证明里一条 fact 进不进 intro table，取决于选项 `auto_concept_extraction`（默认关）与它带不带 `[extract_concepts]`、`[concept_intro]`；
  查的话，同一段文本在语句里报歧义、在它的证明里读得出，开着选项读得出、关着报错，文本上看不出来。
- 打印跟着读法走（4.5），查的话打印也要查，与「批准打印不再要求有 concept fact」相抵。
- 改法很短，报错里就有：写 `⊑⇘div_monoid M⇙`，或写一条标记 `div_monoid M ⟦structure⟧`，之后裸写的也读得出。

### 4.5 打印

一个运算印成写了结构的写法后读回去得到同一个项，就这样印，不再要求结构有 concept fact。
【作者 2026-11-29「批准打印不再要求有 concept fact」】
`k⇘K⇙` 读不回去而 `k⇘C K⇙` 读得回去时印后者。不带下标的写法照旧只在读回去是它时才省。细则随 D 区文件 6.8 重写。

### 4.6 concept 的 header

header 里整条就是"concept 谓词作用到一个结构项"的假设（`C K`），不论有没有写 `(structure)`，都给 notation：`C` 的表以 `K` 为结构，并进正在声明的这个 concept 的表。
【作者 2026-11-30「我感觉规则太复杂了，要不就 concept header 中的所有 assumes 都默认直接给吧，无论有无 `(structure)`」】
- `K` 是 `\<S>`（或 `\<S>` 外面套着 major 链视图）时，这条假设同时是 parent，符号与名字都并：`cring` 的 `assumes cm: "comm_monoid \<S>"` 使 `comm_monoid` 的块里定义的名字在 `cring` 的块里能裸写。
- `K` 是别的结构时（`assumes q: "comm_group (quotient N)"`），`C` 的表按 `K` 并进来，只并符号；名字不并，写 `carrier⇘quotient N⇙`。
- major parent（符号与名字都并）与视图（只并符号）照旧总是给。
- 并符号还是连名字一起并，是作者 2026-11-15、2026-11-21 定的（D 区文件 6.3"构造"；`CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 2732、2733 行），本节没有改它；本节改的只是哪些假设算数。
  不并名字的理由：名字也并的话，`carrier` 会有 `'a set` 与 `'a set set` 两条，`x ∈ carrier` 定不下 `x` 的类型。
- 整条是一个结构项、照"结构项写在命题位置"读成 `C K` 的假设（`q: "\<S>.quotient N"`，读成 `group (\<S>.quotient N)`；D 区文件 6.11）同样算：它读出来就是 `C K`。
  【自决，2026-12-03：他说的是 header 里所有 assumes 都给，而各处举的"说别的结构的假设"的例子正是这种写法】
- 不做 destruction，不去找：不是这个形状的假设（`\<S>.normal N`、`finite carrier`）不给任何 notation；要的话另写一条标记。
  只认整条假设，合取里面的 `C K` 不认；这种写法在 flex mode 下报警、在 strict mode 下报错。
  【作者 2026-12-03 08:06 UTC：「此时我觉得是不是可以报警/报错 例如在 strict 模式下报错？」「然后按 (a) 走？」；(a) 是 concept D 所问的"合取里面的不认"，concept D 赞同他的提议。
  它撤回他 2026-11-23 02:56 UTC 对"说 `\<S>` 满足某个 concept 的合取支也算进表"的「赞同 (a)」】
  - 查什么：header 的一条假设是合取（顶层的 `∧`，嵌套的摊平），它的某个合取支整个是"concept 谓词作用到一个结构项"，也就是单独写成一条假设就会给 notation 的那种。说 `\<S>` 的与说别的结构的都查；量词与蕴含底下的不查。
    例：`assumes c: "comm_monoid \<S> ∧ finite carrier"`；`assumes "group (quotient N) ∧ finite N"`。
  - 报什么：这个合取支不给 notation（对 A 区，它也不是 parent 边），请把它单独写成一条假设（`cm: "comm_monoid \<S>"` 与 `f: "finite carrier"`）。
    文案已批，在 D 区文件 10.1"header 的一条假设把 concept fact 写在合取里面"（作者 2026-12-05）。
  - 两个模式就是包里已有的选项 `concept_strict_mode`（`CONCEPT_FACT_ENTRY_PLAN.md` 3.6）：默认是 flex mode，报警之后照旧（不给 notation）；TAT 与 AoA 在 strict mode 下，那里是报错。
  - 判断只看 parse 出来的形状，由 `concept` 命令在读 header 时调：对每个顶层合取支，用 D 区文件 6.9 H1.1 认"整条就是 concept 谓词作用到一个项"的那个判定；
    认 parent 边的判定（H1.8 的 A-7，整条是 `D (V \<S>)`）是它在参数为 `V \<S>` 时的特例。【评审 `concept_D_marks_positions_review_2026-12-06` S10】
- 先后【作者 2026-11-20 16:11 在会话 concept B：「最优先的是 the major parent 然后是 assumptions 中直接描述 \<S> 的，然后是视图，然后是其余的 assumptions」】：
  major parent 与说 `\<S>` 的假设在前（它们之间不排先后，6.3）；然后是视图；然后是说别的结构的假设，彼此按书写先后。视图与说别的结构的假设只补还没有的符号，它们之间先并的赢。
  说别的结构的假设，它自己的结构项用"前面这些加上写在它前面的同类假设"来读【作者 2026-12-03「按你建议来」；D 区文件 6.9 的 H1.2】。
- 没有"不要某条假设的记号"的写法。说 `\<S>` 的两个来源带进同一个符号而意思不同时照 6.5，声明处不拒绝，用到时报歧义、写下标；
  说不同结构的两条假设带进同一个符号时，先写的那条的算数（与两个标记之间一样）。细则在 D 区文件 6.3.3。
- lemma 等语句不变：没有标记的假设不给 notation（第 1 节）。

## 5. TAT 与 AoA

- 没有标记时符号悄悄读成系统符号，Isabelle 不 warning；由 TAT 提示：
  【作者 2026-11-27「对每个 Theorem node 等，如果用户没指定 structure clause，且用户给的 term 中出现了 concept_predicate 以及可以被 concept 解释的符号 `+` 等，要对每个 node 一条 notice 并对每个 node 唯一地显示一次直到 the term 发生改变」】
- 触发条件按两点细化【作者 2026-12-01「同意」；两点是 concept D 提的】：
  (a) 按每个符号的出现处判断，不按"整条语句有没有标记"判断：项里有 concept 谓词 `C K`，某一处符号被读成了系统符号，而 `C` 提供这个符号，就提示。
      所以标了一个结构、漏了另一个的情形也提示（`assumes "group G ⟦structure⟧" and "ring R" shows "x * y = a + b"` 里的 `+`）。
  (b) 只有那一处按 concept 读在类型上也说得通时才提示（`assumes "group G" shows "card (carrier G) + 1 > 0"` 的 `+` 在 `nat` 上，不提示）。
  判断只用读符号时已有的东西（表里哪个 concept 提供哪个符号、类型），不做 concept extraction。
- 名字同样：名字类 key 在没有标记的地方读成 Isabelle 在那里的常量，而项里的 concept 谓词提供这个名字时，也提示（`CONCEPT_TAT_NOTES.md` 第 17 节）。
  【待定：concept D 2026-12-05 自定，没查到作者的委托；会话 B3 的待问清单第 39 条，建议采纳、只提示不拒绝】
- 判断由 D 区提供函数；"每个 node 一次"是 TAT 的实现。记在 `CONCEPT_TAT_NOTES.md` 第 15、17 节。

## 6. 同一个 record 类型上，一个符号或短名只有一个意思

【作者 2026-11-27「确认采纳"同一个 record 类型上，符号与短名必须一致"」；细则：自决，小组 `wf_181986a4-d2d`】

### 6.1 规则

对建好之后的表说，继承来的条目都算。
1. refinement 不把它从来源拿到的 key 绑到别的项。新增 key 可以。
   符号还包括变相的覆盖：自己的条目的 type pattern 等于或是拿到的条目的 pattern 的实例、而项不同。
   拿到的条目是 refinement 在自己的类型参数上拿到的样子（经 major parent 或视图，哪条路都算）；比的时候两边的类型变量都当变量。
   比的时候在同一个结构上比：两边共用 refinement 的类型参数（可以取任何类型），拿到的条目自己的类型变量也可以取，新条目自己的类型变量不动、类型参数取的类型里也不能有它们（D 区文件 6.16 第 1 条）。
   例：群的 refinement 声明 `*` 于 `nat ⇒ nat ⇒ nat`，拒绝；标量作用 `'b ⇒ 'a ⇒ 'a` 是另一个 key，允许；`*` 于 `'a set ⇒ 'a set ⇒ 'a set`，允许。
   `nat monoid` 上的 refinement 拿到的 `+` 是 `nat ⇒ nat ⇒ nat`，它另声明 `+` 于 `nat set ⇒ nat set ⇒ nat set`，允许。
2. 同一个 record 类型上的两个 concept，在条目重叠处不把一个 key 绑到不同的项。
   重叠：把两个条目当作结构的函数，名字比结构类型、符号比"结构类型 ⇒ 条目的类型"，两边的类型变量都当变量，能合一（与两个 concept 的类型参数叫什么无关）。
   `natm = "nat monoid" + assumes …` 算在 monoid 的类型上；`natm` 与 `intm` 各有一个 `half` 不重叠，不冲突。
3. 实例的表只添 key：实例的块里不能把结构的类型上已有意思的 key 绑到别的项。
   挂在同一个常量上的几张实例的表不要求一致，按实例上下文的查找链的先后取，自己的在前（D 区文件 6.3.5）【作者 2026-12-06「可以」，取代"要一致"】。
   （`context group.sub begin definition inv … end` 因此被拒绝；撤掉 D 区文件 6.10 的 (4) 与 2026-11-23 "实例 context 里的 `notation`"一条，那两条是 concept D 自己定的。）
   "已有意思"包括按类型读得到的：`comm_group = "'a group" + cm: "comm_monoid \<S>"`，group 没有 `finprod`，`finprod⇘group.sub G H⇙` 按类型读成 comm_monoid 的；`context group.sub begin definition finprod … end` 因此也被拒绝（6.4）。

有自己 record 类型的 concept 照旧可以覆盖上面各个类型来的 key（`group` 重新定义 `monoid` 的 `finprod`），只对它自己的类型生效。

谁可以取代一个条目：只有声明它的那个 concept 自己。它再绑一次，新的取代旧的（同一个 theory 里把同一个名字定义两次是 Isabelle 自己拒绝的，因为是同一个全名）。
同一类型上别的 concept 只能新增 key，改绑已有的 key 时那条命令报错。
【作者 2026-11-30「或者是改成在同一个 concept 内可覆盖，之外就不能覆盖（此时报错）只能新增？」，与此相同】
取代怎样记【自决；做法出自会话"Pure 加局部类型缩写"的辩论 `wf_249a26cf-3c5` 的裁定 K5，`contrib/local_type_abbrev/ai-artifacts/debate_2026-12-02/JUDGE.md`】：
- 每个条目记着它取代的条目的集合：登记时同一个 concept、同一个 key 还活着的那些。
- 一个条目活着，当且仅当没有存下的条目把它列为被取代的。表的数据只增，theory 合并是并集。
- 所以：一支 theory 取代了、另一支还带着旧条目，合并后读新的；两支各自取代，合并后两个都活着，用到时报歧义（6.5）；之后再声明一次，取代这两个。
- 只记"取代了哪一个"不够：一条连着取代三次的链上，最旧的会复活。
- 名字（含类型的短名，第 9 节第 11 条）另记声明它的 theory：同一个 theory 里再声明报错。符号在同一个 theory 里再绑是允许的。

不取"表挂在类型上、同一类型上任何 concept 都可以覆盖"：下游的 refinement 会改掉上游 concept 的块里的记号，并沿 major parent 传到别的类型（`comm_monoid` 的一句 `notation` 改掉每个群、每个环的块里的 `*`）；
改绑的人想要的范围（自己的 concept）与生效的范围（整个类型）不一样；两个互不相干的 theory 各改一次时谁赢没有定义。

### 6.2 key 归 concept，不归类型

`comm_group` 声明的 key 只在 `comm_group` 及其后代的块里、或标记成它们的结构上能裸写，不进每个群的块。
【作者 2026-11-30「好吧，保持」；他问过是否改成按类型、让这个类型的所有块都看得见】
理由：按类型都看得见的话，一个 refinement 里新增的符号会悄悄改变别的块里已有写法的读法。
例：按类型都看得见的话，`comm_monoid` 的块里把乘法也记作 `+`（新增 key，允许）之后，`context int.monoid` 里的 `(m::int) + n` 会从 Isabelle 的加法悄悄变成这个幺半群的乘法（D 区文件 6.6 的 R4）。
写了结构的写法 `k⇘r⇙` 没有"原来的意思"可被改变，所以它按类型读（6.3）。

### 6.3 建表与按类型读，用同一条先后

- major parent 的表经它的视图并进来，符号与名字都并。
  拥有类型的 concept 自己的声明按 key 顶替并进来的条目（名字相同；符号还要 type pattern 相同），所以它可以在已有的 `*` 之外另声明一个 pattern 不同的 `*`【作者 2026-11-20 16:24 在会话 concept B 确认"X 自己的字段、definition、notation 仍然按 key 覆盖全部"】。
  按 key 名挡住的只有一种：major parent 的类型的拥有者的表里有这个 key 名时，从更上面的类型来的同名条目都不进来，不论 pattern（D 区文件 6.3.3）。
- refinement 之间不排先后；意见不同而一处读法同时碰到时报错。
- 按类型读 `k⇘r⇙`：`r` 的类型的拥有者绑了 `k`，用它的；否则用这个类型上各个 concept（拥有者与共用它的 refinement）里绑了 `k` 的条目，不排先后。
  拥有者绑了 `k`、而共用类型的 refinement 自己声明的 `k` 改绑了它拿到的拥有者的那条时（6.1 第 1 条；只在 theory 合并之后），两者都是候选、报歧义（D 区文件 6.3.9）【作者 2026-12-05「赞同」】。
- 于是一个 concept 的表与按类型的读法不会给出不同的项。
  例：comm_monoid 与 group（有自己的类型）各有 `finprod`，`comm_group = group + cm: comm_monoid \<S>`；comm_group 的表与 `finprod⇘K⇙` 都读 `group.finprod`。
- 取代 D 区文件 6.10 的 (2)"后代的声明盖住祖先的"与来源之间的"先并的赢"。

### 6.4 声明处的检查

D 区提供一个函数，凡是命令自己写下一条绑定的地方都调它，冲突时拒绝这条命令：
块里的 definition、abbreviation（含包生成的常量）、`notation`；块里声明的实例名；实例的块里的同类声明。
调用方是 A 区、C 区的命令。
header 里的字段与 qualifier 不用查：有它们的 concept 拥有自己的类型（类型层把 view 的叶子算作它的叶子），它下面还没有别的 concept。

**拿这条绑定与什么比**【自决】。设命令给 concept `C` 写下 key `k`：
1. 与同一个类型上别的 concept **自己声明的** `k` 比（6.1 第 2 条，结构类型有重叠处）；
2. `C` 是 refinement 时，与 `C` 从它的来源拿到的 `k` 比（6.1 第 1 条）；
3. 别的 refinement 自己声明过 `k`、又会因这条声明多拿到一条时（经 major parent 或视图，哪条路都算），同样算冲突（第 1 条从另一边看；所以拥有者或上面的类型后来声明 `k` 时，两种先后都查得到）。
三样的关系【自决，评审 `concept_D_overdesign_review_2026-12-05` 2.7】：
- 同一个类型的拥有者与共用它的 concept 之间，第 1 样已经比到（拥有者的例外只管从上面的类型来的 key，6.1）。
- 第 3 样补的是 key 从上面的类型来、或经第 2 类 header 假设来的情形。例：`comm_group` 已声明 `center`，之后加 `(in monoid) center`。
  不拒绝的话，没标记的 `G :: 'a group` 上的 `center⇘G⇙` 此后有两个候选（D 区文件 6.3.9），本来读得出的文本用到时报歧义；被拒绝的那条命令的作者是唯一还能改名的人。
  互不导入的两个 theory 各写一条、合并之后才相遇的，没有命令同时看得见两条，用到时报歧义（6.3、6.5）。
- 第 2、3 样是同一个检查，在这条绑定登记之后对相关的每个 refinement 跑一次。
实例上下文里写下 key `k`【自决，评审 `concept_D_marks_positions_review_2026-12-06` S5】：用按类型读的那个函数（D 区文件 6.3.9）问，在类型是这个实例的结构类型的结构上 `k` 有没有候选；有，且新条目的项与它不同，就拒绝。
- 只查这一边是有意的【作者 2026-12-08「可以」，D 区文件 11.2 第 11 条】：concept 是上游、实例是下游，concept 的作者管不着以后的实例，别的 theory 里的实例合并进来时也查不到。
  反过来的先后（实例先有 `k`、concept 后声明）不拒绝：在那个实例上用到 `k` 时两个意思都是候选，报歧义，写长名（实例的表添上、不排在前面，D 区文件 6.4 第一步 (c)）。
一个 concept 只是经它的 header 从别的类型拿到、自己没有声明的 `k`，不拿来与同一类型上不相干的 concept 的声明比；这种冲突用到时才报（6.5）。
- 例：`cm` 是 `'a monoid` 上的 refinement，声明了 `k`；`both = "'a group" + assumes "cm (group.monoid \<S>)"` 经 header 拿到它；`r2` 是 `'a group` 上另一个 refinement，与 `both` 不相干，也声明 `k`。
  `r2` 的声明被接受，不论它写在 `both` 之前还是之后。`both` 的块里 `k` 是 `cm` 的，`r2` 的块里是 `r2` 的；`k⇘G⇙`（`G :: 'a group`，按类型读）碰到两个意思，报歧义并提示写 `k⇘both G⇙` 或 `k⇘r2 G⇙`。没有哪个读法悄悄改变。
- 为什么不拿建好的表里拿到的条目比：那样结果随先后而变（`both` 先建好，`r2` 的声明被拒绝；`r2` 先声明，`both` 的 header 是"带进来的冲突"、被接受；最后的状态一样）；
  而且一个 concept 经 header 拿到两个意思之后，这个类型上谁都不能再声明这个 key，连与其中一个意思相同的也不行。
- 6.1 开头"继承来的条目都算"说的是读的时候：一张建好的表、一次按类型的读法碰到两个意思就报错，拿到的条目与声明的同样算。

### 6.5 不是命令自己写下的冲突，用到时才报

随 header 里的 parent、假设、视图、`import_concept` 带进来的条目之间的冲突，不在声明处拒绝。
【作者 2026-11-29「两个 concept 带进同一个符号时：接受声明，用到时报歧义并提示写 ⊑⇘div_monoid M⇙。是这样」】
例：`div_monoid` 与 `suffix_monoid` 都建在 `'a monoid` 上，各带一个字段全由 `where` 给出的 `order` 视图，`⊑` 随 `order` 进各自的表、项不同。
各自的块里、标记成各自 concept 的结构上，`⊑` 读各自的；没有标记的 `x ⊑⇘M⇙ y` 报歧义，提示写 `⊑⇘div_monoid M⇙` 或 `⊑⇘suffix_monoid M⇙`。
theory 合并之后才出现的冲突同样处理：导入时不查，读到有两个意思的 key 时报错，只碰到一个意思的读法不受影响。

### 6.6 它改掉的旧决定与接受的后果

- 改掉：作者 2026-11-15「依旧允许 refinement concepts 声明任何的 notations，包括 override」里"包括 override"的部分；
  作者 2026-11-22「常量覆盖是必须被接受的」在祖先与后代共用 record 类型时的效力。采纳之前 concept D 向他说明过。
- 一个 record 类型的名字空间里也包括包生成的常量。
- 上游后来给拥有类型的 concept 加了名字，下游共用类型的 concept 已有同名定义时，下游报错。
- 点号写法 `G.x`：D 区文件 6.10 的 (8) 担心的登记报错不再由同一条 theory 线上的声明引起；剩下的不同处留到启用点号时照 (8) 的提案解决。

## 7. 实现

【自决，四个小组；本节以最后一个小组 `wf_3373713c-431` 的裁定为准，它改了前两个小组的哪些地方列在它的报告第 13 节】

### 7.1 一个机制管各种标记

- **在一次检查里，标记是套在项外面的 Pure 常量。** 三个，名字待定：
  `Pure.implicit_structure :: 'a ⇒ 'a`（引号里的标记、语句头上的标记）；
  `Pure.implicit_structure_scope :: 'a ⇒ 'b ⇒ 'a`（3.3 的括号）；
  第三个，类型同上，给注解 `t ⟦structure: C K⟧`。
  括号与注解各用一个常量：注解的范围总是 `t`，括号的范围随它的结构项（3.3"级别"），−200 要分得出两者【自决，评审 `concept_D_overdesign_review_2026-12-05`】。
  类型是 `'a ⇒ 'a` 而不是 `prop ⇒ prop`，因为标记会写在 `∀M. … ⟶ …` 里 `bool` 的位置上。
  在 `pure_thy.ML` 里声明，因为去掉它们的是 Pure 自己（`check_terms` 的出口，下文），Pure 要认得这三个常量。
  类型变量要是最一般的 sort：在 HOL 的 theory 里照常声明会得到 sort `type`，套不到 `prop` 上（探针 1）；写成 `'a::{}` 也行（探针 1c），所以 sort 不是放在 Pure 的理由。
- **语法直接产生它。** session `Concept` 里声明 `notation Pure.implicit_structure (‹_ ⟦structure⟧› [999] 999)`。
  注解 `t ⟦structure: C K⟧` 是两条产生式 `logic ⇒ logic ⇒ logic` 与 `prop' ⇒ logic ⇒ prop'`，优先级 `[4, 0] 3`，与 `_constrain` 的那一对相同（`pure_thy.ML:101-102`；所以它照 `t :: T` 结合，3.4）；
  目标是第三个常量的 `\<^const>` 名字，不经翻译；在 session `Concept` 里用 `Sign.syntax_global` 声明（先例：`pure_thy.ML:229` 的 `const "Pure.prop"`）。【自决，评审 `concept_D_marks_positions_review_2026-12-06` S6】
- **stage −200（Concept）读标记。** 按书写先后逐个：先用前面的、范围盖住它的标记读它自己的结构项，再按读出来的结构项定它的范围。
  读出来的结构项里，一个还没定的符号带着它每个候选的结构项的拷贝（D 区文件 6.6 的 R6）；这些拷贝里被绑定的变量也算（3.4"范围"）。
  −200 只在常量的参数留在项里时当场去掉它：只有范围被 binder 限住的 `C K ⟦structure⟧`（命题 `C K` 留着）。注解与括号的常量过了类型推断，到 Pure 的出口才去掉。
  所以过了 −200 还带着 `Pure.implicit_structure` 的，恰好是管整条语句的标记。【自决，评审 `concept_D_marks_positions_review_2026-12-06` S2】
  结构项复制到别的 binder 深度上的符号旁边时照常移 de Bruijn 下标。
- **Pure 在每一次项检查的唯一出口把常量去掉**（`Syntax_Phases.check_terms`）。同一步去掉因此变空的最外层 `⋀`。
  `Syntax.check_terms_marks` 是同一个函数，另外把去掉的管整条语句的标记交回来；调它的是读语句的两处（`Expression.check`、`Proof_Context.prep_propp`）、`concept` 命令逐条检查 header 的假设与 `where` 的右边的那几处（交回的丢掉，D 区文件 6.9 的 H1.7），以及证明里的 `fix`、`obtain`、`define`（3.5 表下）。
  不需要任何开关：忘了调它的读法，最多是标记出不了它自己那段文本，不会把常量留在项或定理里。`(is …)` 模式匹配的是去掉常量之后的命题。
  它交回的只有带命题的标记 `C K ⟦structure⟧` 与语句头上的标记；注解 `t ⟦structure: C K⟧` 与括号的常量按常量名分得出，从不交回（3.4），这个函数不为它带任何模式或记号【作者 2026-12-03 13:12 UTC「犯不着为此专门 dirty hack」】。
  `concept_instance` 也调它，在第 1 步的最后一次检查上【自决，小组 `wf_2c2c1cff-6fa`】：交回的标记照 `context` 块的读法放进下一条说的槽（添进去，再并进外层语句与块的那一部分），然后才调类型层。
  类型层再读 `where` 子句的值、读 `rewrites`、开证明，都在由这个 context 延伸出的 context 上做，不从 theory 另建；所以每一次读看到的先后都是"括号、声明里的标记、外层的、块的结构"，与第 1 步相同。
  （放进当前证明块的那一部分不对：那样在类型层的读法里，声明里的标记会排到括号前面。）
- **管整条语句的标记存在 proof context 里 Pure 的一个槽里**，分两部分：当前证明块的；外层语句与块的。
  类型短名还要第三部分"正在读的这条语句"（7.4；它什么时候设、什么时候清，见 `CONCEPT_TYPE_WORLD_NOTATION_PLAN.md` 8.5 第 1 条）。
  添标记的地方各一处调用：语句激活之后、`context` 块的读法、`assume` 与 `presume`、`fix`（变量上的 `(structure)`，3.5 表下）、`obtain`、`define`、`have` 与 `show`（`Proof.local_goal`）。
  每个证明开始处（`Proof.generic_goal`）与 `context` 块把前一部分并进后一部分。"添"加在当前证明块那一部分的末尾；"并"把那一部分原样放到外层那一部分的最前面（4.1 第 4 级）。
  带括号、开证明的命令：命令的函数返回之后，`Toplevel.local_theory_to_proof'` 在证明状态的每一个 context 里把括号的标记（在那里检查过）放到外层那一部分的最前面，并清空括号（`Proof_Context.merge_bracket`）。
  每一个 context 都要做：`notepad` 的 `next` 回到下面一层 context 重新开始。
  `{ … }`、`next`、`qed`、`subgoal` 不用另管：proof context 的数据本来就跟着证明块进出。

### 7.2 语句头

- structure 子句：`Element.ctxt` 新增一个 constructor `Structures of ('term * 'typ option) list`。
  躲不开：parser 只给字符串；旁挂一个列表会改 AFP 用到的函数的类型。
  `parse_elem` 为它单开一支（项用 `parse_term`，类型用 `parse_typ`，后者不展开缩写）。
  每条进总检查时是 `Pure.implicit_structure (K :: T)`；−200 照 `T` 写出来的类型名把它改成 `C (K :: T)`。读完之后这个子句变成 Isabelle 自己的空元素 `Constrains []`。
  parser 里类型是可选的，没写类型由 −200 报错，这样报错能带提示。
- `fixes x :: T (structure)`：读语句时，`T` 写了且是 concept 类型的，先把 `(structure)` 从变量上取走，照上一条的形状进总检查。
  是不是 concept 类型，问 Pure 多出的一个通用 `Hooks` 实例，答案由类型层给（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2）。
  留在变量上的（没写类型，或不是 concept 类型）经 `read_var` 到 D 区文件 6.15 的 `Syntax.New_Mixfix` 检查，照那份方案 3.2、3.5 分：没写类型的报错，非 concept 类型的成为 Isabelle 的结构。
- **命题后面的 `(structure)`**（`assumes "C K" (structure)`、`assume "C K" (structure)`、`have`、`show`、`obtain … where` 等，3.2、3.5）只经 `Parse.propp` 一处【作者 2026-12-05「可以的」，答的是评审 `concept_D_overdesign_review_2026-12-05` 的问题 2】：
  - `Parse.propp`（`parse.ML:416`，今天命题后面的 `(` 只认 `(is …)`）读到 `(structure)`，把它记在命题字符串的输入标注（`Markup.input`，今天带着位置与是否加了引号，`token.ML:326-328`）上；
  - 读命题的那一步（`syntax.ML`、`syntax_phases.ML`）看到这个记号，把命题当作写了 `"C K ⟦structure⟧"` 来读；命题不是 `C K` 时报错。
  - 约 20 到 25 行，三个文件；不加新的 `Element.ctxt` constructor，不改任何 ML 类型，AFP 里自己构造语句的工具与 Isa-Mini 不受影响。
  - 输入标注第一次带上位置之外的意思；它只来自用户写的字，没有调用方设模式。ML 代码把命题字符串拆开重建时这个记号会丢（ML 用户可信，不设防）。
  - `locale` 一族里照旧报错（3.5）。
- 不接受标记的读法（`locale`、`class`、`experiment`，`interpretation` 等的表达式）拿到管整条语句的标记时报错。
  做法【concept D 判断，告诉作者】：Pure 在这些读法用的 context 上设一个旗子（`Proof_Context.refuse_marks`，读它用 `marks_refused`）；报错的是 D 区，它看到旗子就报 10.1 那句，引号里的命令名从 thread 的标签取。
  设了旗子时，变量上的 `(structure)` 也不被 7.2 的函数取走，留给 `Syntax.New_Mixfix` 查（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.5）。
- **没有导入 `Concept` 的 theory 里**【自决，评审 `concept_D_marks_positions_review_2026-12-06` S7】：Pure 里一个函数把写出来的标记造成标记常量，读这些写法的三处都调它：带 `(structure)` 记号的命题的读法、`parse_elem` 的 `Structures` 一支、通道读括号。
  "这个写出来的类型是不是 concept 类型"的 `Hooks` 实例为空时（没有加载 `Concept`），它报错，不让标记悄悄不起作用（3.5 表下"不能写的地方一律报错"）。
  文案用作者已批、在这时也成立的句子：命题后面的 `(structure)` 用 `The proposition "finite M" marked with "(structure)"⌂ must be a concept fact`（作者 2026-12-06 批；加载了 `Concept` 时 D 区分不出两种写法，改用 D 区文件 10.1 合成的那一句，这里 Pure 知道是哪一种，仍用这句）；structure 子句或括号写了类型的用 `… must have a concept type, but its type is …`；没写类型或写 `_` 的用 `… must be annotated with a concept type`。
  Pure 因此带着这三句文案，是"Pure 不认识 concept"的一处例外（公共文件第 9 节例外清单）。变量上的 `(structure)` 没有 `Concept` 时照 Isabelle 原样（`CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.2）。
- 计划过的 `Augment_Statement`、`Proof_Context.augment_statement` 撤掉；D 区文件 6.15 的钩子留着（规则在 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md`）。

### 7.3 没有语句头的命令

- 通道【小组 `wf_e7b82bcf-181`，不变】：括号存在 transition 的一个字段上；`Toplevel` 的 `keep`、`local_theory'`、`local_theory_to_proof'` 把它放进交给命令的 context；这三个都不经过的命令报错。
  报这个错的是 Pure（`Outer_Syntax`），用 D 区文件 10.1 已批的 `The structure "G"⌂ is marked in "axiomatization", which is not allowed`。这句不提 concept，所以不在 7.2 那三句例外里。
  它存在 Pure 的一个 Proof_Data 槽里，只写在命令拿到的辅助 context 上；命令结束、失败、`oops` 时由 Isabelle 自己的收尾步骤丢掉；命令开证明时，命令的函数一返回就清空（7.1）。
  `Local_Theory.begin_nested` 里一处调用把它带过包内部开的嵌套 target（探针 P4）。
  Pure 与 HOL 的 local-theory 命令与诊断命令都不用改；AFP 自己定义的 290 个命令里约 150 个也能带。
- 位置：`Outer_Syntax.parse_span` 在命令自己的 parser 运行之前先扫一遍这条命令的 token。
  找括号深度为 0 的第一个 `where`，它后面紧跟 `(` `structure` 就把这一组切出来；没有括号深度为 0 的 `where` 时，接受紧跟命令名的那一组。约 30 行。
  `[where x = …]` 在方括号里，不会被当成；HOLCF 的 `fixrec … where (unchecked)` 不受影响。
  （文档标记不是先例：它们是注释类的 token，parser 本来就看不到；括号是普通 token，要专门切。）
- 含义：括号的内容在命令的 context 里 parse 一次。此后（只在通道的括号槽不空时，即这条命令写了括号）Pure 在 `Syntax_Phases.parse_term` 里给这条命令 parse 的每个项都套上 `Pure.implicit_structure_scope`（括号里第 1 条在最外），不看项的形状【自决，评审 `concept_D_marks_positions_review_2026-12-06` S8】。
  所以 `T` 处处像 structure 子句那样约束结构项，−200 看得到每个括号；用不到 `G` 的 clause 留下的空 `⋀` 由出口那一步去掉（实现时用新的套法重跑探针 P10）。
  括号里的标记算写在这个项之前，范围随它的结构项，不出这一次检查；命令由通道的槽带着，它开的证明由存标记的槽的外层那一部分带着。
- `fun`、`inductive` 的每条等式在检查之前就被各自用 `⋀` 封闭，括号里的 `G` 与等式里的 `G` 按名字一起被绑住；`definition` 不封闭，`inductive … for G` 的 `G` 是固定的，更简单。
- `T` 的作用：给出 concept；它里面的类型变量按名字就是等式的类型变量；每个 `_` 每次各是一个新的，等式之间不共用。
  括号交进它开的证明时（3.3）只检查一次，`_` 在那时定下；要括号管证明的，写出类型，除非固定的变量已定下它。

### 7.4 对 Pure 的改动

【作者 2026-12-06 批的是改动的量：「我可以接受这么多的修改量，但具体与实现相关的我不想负责，应该是你去负责」「我只批准这些量级的修改量是可以的。但具体怎么做，怎么改，这些全都交给你」。
报给他的是下面的单子，按用途分五组，15 个文件，约 300 到 400 行（评审 `concept_D_overdesign_review_2026-12-05` 的估算）。单子里各处怎样做、怎样改由 concept D 定】
【实际的量：标记部分加 701 行、删 128 行（不计空行加 616 行），评审 `concept_D_marks_pure_review_2026-12-06` 之后量的。作者 2026-12-07 02:22 UTC「接受」，答的是"能否接受这个量"；超出的原因（原估计偏低；估计之后加的要求约 190 行）一并报给了他】
【已提交：Isabelle 私有树（分支 `Isabelle2026/concept`）的 `9d7ef58`，已推送。它连 notation 一侧的 Pure 改动（D 区文件 6.1"Pure 侧的改动"、indexed 计划第 3、4 节）与 local theory 的两个钩子一起，共 16 个文件，加 845 行、删 150 行。
提交前的代码评审与复审在 `concept_D_pure_commit_review_2026-12-07/`（含 `recheck/`）】

`pure_thy.ML`（三个常量）；
`Syntax/syntax.ML`、`Syntax/syntax_phases.ML`（多一个字段、去常量的那一步、书写先后的遍历、`parse_term` 里一处调用）；
`Isar/proof_context.ML`（槽；`prep_propp` 交回标记；`stmt` 与 `statement` 两个 record 多一个字段；括号的读与带）；
`Isar/proof.ML`、`Isar/obtain.ML`（各处添标记的调用；`fix`、`obtain`、`define` 另各有 7.2 的取走、`check_terms_marks` 与"添"三处调用，3.5 表下）；
`Isar/element.ML`（`Structures`）；`Isar/parse.ML`（`Parse.propp` 读命题后面的 `(structure)`，记在输入标注上，7.2）、`Isar/parse_spec.ML`；读命题的那一步认这个记号（`Syntax/syntax.ML`、`Syntax/syntax_phases.ML`，7.2）；`Isar/expression.ML`；`Isar/target_context.ML`（一处调用）；`Isar/class_declaration.ML`（补全分支）；
`Isar/outer_syntax.ML`（先扫的那一遍）；`Isar/toplevel.ML`、`Isar/local_theory.ML`（通道）。
- 类型短名（第 10 节"type world 的 notation table"）要的两处，也在这张单子上的文件里：读语句时在每个带 `(structure)` 的变量之后、structure 子句的每个标记之后切开 element（`Isar/expression.ML`）；槽的第三部分"正在读的这条语句"（`Isar/proof_context.ML`）。
  量小，算在作者批的量里【concept D 2026-12-06 判断，已告诉作者】。
- HOL、任何 `.thy`、Scala、`locale.ML` 不动。
- 超出"只加钩子或一处调用"的：去常量的那一步与那个字段；`expression.ML`；`proof_context.ML` 的两个 record；`toplevel.ML`（几十行）；先扫的那一遍。
- 另有 D 区文件 6.15 的钩子 `Syntax.New_Mixfix`、它的五处调用与 `expression.ML` 的修改，以及 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 第 4 节"这个写出来的类型是不是 concept 类型"的钩子（7.2 那个函数里一处调用）：
  作者 2026-12-06「批准」（批的是量，做法交 concept D，同本节开头）。
- 标记处的 `⌂`（D 区文件 10.1 各句，如 `(from "ring R"⌂)`）【自决，评审 `concept_D_marks_positions_review_2026-12-06` S6】：
  每个标记常量进检查时头上带 Isabelle 的位置约束，由造这个常量的地方放上；−200 用 D 区文件 6.1"Pure 侧的改动"第 3 条的函数查回。各种标记的位置从哪里来：
  - `⟦structure⟧` 与注解：定界符的位置，来自它们的 `\<^const>` 产生式（`syntax_phases.ML:223-226`）；
  - 命题后面的 `(structure)`：`Parse.propp` 在它已经设的输入标注里也记下 `(structure)` 的 token 的位置（7.2）；
  - 变量上的 `(structure)`（`fixes`、`fix`、`for`）：`Mixfix.Structure` 带着的位置范围（`mixfix.ML:15`），7.2 那个函数取走 `(structure)` 时拿着它；
  - structure 子句与括号里的每个标记：它的 `K` 的位置【concept D 判断，告诉作者：一个括号里可以用 `and` 写几个标记，`K` 分得开它们；10.1 那几句的 `⌂` 也在 `K` 处】。
    没有命令接住的括号（7.3）报错时，`⌂` 在括号处（10.1 已批）。
- 管整条语句的标记的位置要活过这次检查，记位置的是 Pure【concept D 判断，告诉作者；评审 `concept_D_marks_pure_review_2026-12-06` 1.4】：
  D 区读标记的 −200 经 Pure 的 `Syntax_Phases.marks_term_check` 登记（阶段号与名字由 D 区给）；Pure 每次检查只调它一次，在它交回的 context 里记下它交回的项里余下的每个标记的位置。
  D 区只要让余下的每个标记的头上留着位置约束。位置只能在 −200 取：过了 −100 的 coercion 推断，位置约束都被剥掉了（`subtyping.ML` 末尾的 `Type_Infer.finish`）。
  标记的个数与位置的个数对不上时位置留空、不报错：一个缩写把参数写两遍，在 stage 0 展开后标记就多一个，这是合法的输入。
  位置按列表的下标配对：缩写或 `case` 的写法在 stage 0、1 把两个管整条语句的标记所在的参数换了次序时，个数不变、配对错开（位置对调，证明里两者的先后与语句读时相反）；少见，接受。【已知，暂未签收：作者 2026-12-12 09:24 UTC 在会话 B3「请把所有的代价都列为已知，暂不签收」】
  【自决，评审 `concept_D_stored_vs_computed_audit_2026-12-08` 第 10 条】
  `Syntax.check_terms_marks` 留下检查流程最后的 context（今天 `check` 丢掉它，`syntax_phases.ML:968`），把每个标记连同位置交回；槽存下位置，给 10.1 里 `⌂` 指向槽里的标记的那些句子。
  这些在单子上的 `parse.ML`、`syntax_phases.ML` 与 session `Concept` 里，量小，算在作者批的量里【concept D 判断，告诉作者】。
- 评审 `concept_D_marks_positions_review_2026-12-06` 之后多的两样也在单子上的文件里、量小，算在作者批的量里【concept D 判断，告诉作者】：
  证明里 `fix`、`obtain`、`define` 的变量上的 `(structure)`（3.5 表下，`proof.ML`、`obtain.ML`）；没有加载 `Concept` 时报错的那个造标记常量的函数与它的三句文案（7.2，`syntax.ML` 或 `syntax_phases.ML`）。
- `Proof_Context.printable_const` 里一个通用钩子 `Proof_Context.Printable_Const`：登记的包可以否决常量的一个短名，约 8 行，没有登记时照原版
  （D 区用它让 concept 机制接管的短名印限定名，打印时从 context 现算；D 区文件 6.4"打印"第 4 步）
  【作者 2026-12-08 01:12:42 UTC「可以」，答的是"在 `printable_const` 里加这一个钩子，那两个已批的钩子暂不进 Pure"】。已提交：私有树的 `cfc7197`（与下面两条同一个提交），未推送。
- 括号交进它开的证明（3.3、7.1）：`proof_context.ML` 加 `merge_bracket`（与 `merge_marks` 并列，约 15 行），`toplevel.ML` 的 `local_theory_to_proof'` 在命令的函数之后多一行
  `Proof.map_contexts Proof_Context.merge_bracket`；没有括号时是恒等【作者 2026-12-08 交给 Fable agent 决定，`concept_D_bracket_handover_decision_2026-12-08/DECISION.md`】。已提交：`cfc7197`。
- `(structure)` 是不是标记，在声明那个变量的 context 里问（第 9 节第 14 条）：`proof_context.ML` 导出逐个变量的 `take_structure_var`，`expression.ML` 删掉 `cut_elem`、`prep_elem` 逐个变量问；两个文件加删合计约 60 行。
  【作者 2026-12-08「这个要修的。能接受改 Pure」】已提交：`cfc7197`（测试全过，两处先后各有一个故意改坏的对照被测试抓到）。
- 原先为印限定名批的 `add_marks` 末尾的钩子（作者 2026-12-07 13:10:26 UTC）与 `read_bracket` 末尾的钩子（2026-12-08 00:29:06 UTC）不进 Pure。
  它们的另一个用途"在标记生效处打印符号列表"仍要 Pure 的一个通知，做符号列表时定形状、报作者（D 区文件 11.2 第 9 条）。
- `concept_instance` 在 Pure 之外调槽的"添"与"并"、调 7.2 从变量上取走 `(structure)` 的那个函数：这几个要在 signature 里导出（报作者时写明了）。它们所在的文件都已在上面的单子里，不多改别的。

### 7.5 已知的限制与后果

- 一段文本有几棵语法树时，Isabelle 在 parse 时逐棵树单独检查。写在同一段文本里的标记与括号里的标记那时看得到；语句头上的标记与写在别的命题里的标记看不到。
  某棵树用到只有后者提供的符号时，每棵树都失败，这条语句读不出来（不只是歧义）。绕法是消掉歧义或写下标。第一版保留这条限制。【作者 2026-12-12 09:03 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 4 条）】
- 会调换参数的写法里，书写先后与文本不同（4.1）。【已知，暂未签收：作者 2026-12-12 09:24 UTC 在会话 B3「请把所有的代价都列为已知，暂不签收」】
- `⟦structure⟧ ⟹ P`（变量名恰是 `structure`、紧贴方括号）读不出，加空格。
- 抄了读语句代码的 AFP 工具（AOT 等）：引号里的标记只管那条语句；structure 子句抛 `Match`。
- 带下标而结构没写类型、文本里也没有任何位置要它是某个 concept 时，报"类型未定"，要写类型或标记（D 区文件 6.6 的 R2.3）。
  例：`definition "hom G H = {h. ∀x∈carrier⇘G⇙. h x ∈ carrier⇘H⇙}"`。
  `lemma assumes "monoid G" shows "pow⇘G⇙ x n = x"` 不在此列：`monoid G` 把 `G` 定成幺半群，读成 `monoid.pow G x n`。
- 作者 2026-11-22 定过"每次设表都打印符号列表"；证明里每条带标记的 `assume` 之后因此也打印一次。
- `t ⟦structure: C K⟧` 的定界符与 light_locale 的注解相同，两者同时加载时有两条产生式。
- 开着 `pattern_aliases` 时，被括号套住的等式里的 `=:` 留着，`fun` 拒绝这条等式（`Pattern_Aliases.thy:98-100` 只认最外层的 `Trueprop (lhs = rhs)`）。
  例：`fun f where (structure "G" :: "'a group") "f G (x # (xs =: ys)) = x * x # ys"`。绕法：在右边写注解 `t ⟦structure: group G⟧`，或写下标。【评审 `concept_D_marks_positions_review_2026-12-06` S16】

## 8. 对别的文件的影响

- **D 区文件** `CONCEPT_D_NOTATION_PLAN.md` 已于 2026-12-03 全文改写（照小组 `wf_3307468d-b55` 的三份裁定手写，评审 `wf_f045b628-a6e` 与一次复核之后换上）；节号与规则的编号不变，6.3 分成十段，新增 6.16。
  改写之前的全文留在 `concept_D_notation_plan_before_rewrite_2026-12-03.md`（不提交）；别的文件引的若是旧文的句子，到那里对照。
  它的 6.13、6.14 整节作废；6.11 只取消了"这样读出来的命题也作来源"；6.6 的 R7.1、R7.2、R7.3、R7.7 作废，R3 是重述，R7.4、R7.5、R7.6 留着。
  别的文件里还靠着旧设计的句子，清单在 `concept_D_notation_rewrite_team_2026-12-03/RELAY_LIST.md`，由 concept D 转给各区的会话，各区自己改。
- **A 区、C 区**：不再成立的句子列在小组 `wf_181986a4-d2d` 的报告第 14 节；公共索引第 11 节登了两条跨区的；还没有转告那两个区的会话。
- **B 区**：`CONCEPT_DEFINING_CONTEXT_PLAN.md` 里"语句或 header 的假设带来 notation"的句子要核对。

## 9. 待定（等作者）

1. （已定，见 3.2：`assumes "C K" (structure)` 留着。）
2. （已定，见 3.4：`t ⟦structure: C K⟧` 采纳。）
3. （已定，见 4.1 末尾：带 `if` 的写法里照 Isabelle 读的次序，`if` 的标记在结论的标记之前。作者 2026-12-03。）
4. （已定，见 4.4：写了结构的写法读出歧义时不查 intro table。）
5. （已定，见 4.6：header 里整条是 `C K` 的假设都给 notation，不去找别的。）
6. （已定，见 3.5 表下：`locale`、`experiment`、`class` 与 locale 表达式里管整条语句的标记报错，不为 locale 做支持。作者 2026-12-03。）
7. （已定，见 3.3 末条：通道够不着的命令上写括号报错。作者 2026-12-03。）
8. （已定，见第 5 节：TAT 提示的两点细化，作者 2026-12-01 同意。）
9. （已定，见 7.4：作者 2026-12-06 批了改动的量，做法交 concept D。）
10. （已定：标记的各句作者 2026-12-06 逐句批了，在 D 区文件 10.1：结构子句的类型不是 concept 类型、被标记的不是 concept fact、`context` 里没 fix 的变量、写在不接受标记的地方与够不着的命令上。
    写错位置、写两处的括号与 `lemma` 一族上的括号由命令自己的 parser 拒绝，不另拟文案（3.3）。）
11. （不再在这里等：type world 的 notation table，即块里声明的类型的短名（`type_synonym q = "'a list"`，`'a` 是 concept 的类型参数）也按标记来读，
    已有计划 `CONCEPT_TYPE_WORLD_NOTATION_PLAN.md`，由会话"Pure 加局部类型缩写"写并维护
    【作者 2026-12-03 08:41:35 UTC 在那个会话「可以」，答的是由它接着做、与 concept D 的分界照它草案的第 4、11 节；concept D 在它的转录里核过】。D 区要做的列在第 10 节。）
12. （已定，见 4.1 末尾"类型定不下来时"：报错，不取最先的。作者 2026-11-09。）
14. （已定，要修：作者 2026-12-08「这个要修的。能接受改 Pure」；做法经 Opus agent 核过，`concept_D_cut_elem_check_2026-12-08/REPORT.md`，不提交。）**`(structure)` 是不是标记，在声明那个变量的 context 里问**：
    - 错在哪：`fixes G :: "nat monoid" (structure) and H :: q (structure)` 里，`expression.ML` 的 `cut_elem` 在整个 element 之前一次定下各变量是不是标记、标记的类型；声明却是逐段读的（`prep_piece`），读 `H` 时 `G` 的标记已经在了。
      "Pure 加局部类型缩写"第二段开始读语句里的标记读类型短名之后，`H` 的标记会读不出 `q`，有全局的 `q` 时与 `H` 的声明悄悄读成两样；今天还不会出错。
    - 只此一处：`fix`、`define`、`obtain`、`concept_instance` 取标记与声明用的是同一个 context（`obtain` 差一个 `thesis`，不影响类型）。
    - 读两遍是设计（标记要写出的类型的名字，声明要检查过的类型），错只在两遍看到的 context 不同。
    - 做法：`Proof_Context` 导出逐个变量的 `take_structure_var`，`take_structure_vars` 改成在它上面 map；`expression.ML` 删掉 `cut_elem`，`prep_elem` 逐个变量在当时的 context 里问，遇到标记就切一段。
      不按"剩下的变量"一次取（那样后面的变量仍在旧 context 里读）。
    - 不等第二段：今天看不出差别，进下一次 Pure 的提交即可，在第二段读语句的标记之前进 Pure。回归测试随第二段（今天测不出）。
    - `concept_instance` 的 `for` 在同一个 context 里读所有变量的类型，`H` 看不到 `G` 的标记；该是哪种读法，归"Pure 加局部类型缩写"的计划 8.2 定（已告诉那个会话）。
13. （已定，见 3.4 的 `t ⟦structure: C K⟧` 一条与 3.5 表下 `concept_instance` 一组：不报错；`t ⟦structure: C K⟧` 处处只管它注解的项，没有特例。作者 2026-12-03。）

## 10. 待办（concept D）

- 用户文档里要写一句：coercion 开着的 theory 里，binder 的变量是结构时写出它的类型（12.1"视图登记成 Isabelle 的 coercion"一条；第一版就登记，新引擎做好之前没写类型的会悄悄读弱）。文案待拟、待批。
- `concept_instance` 第 1 步里一处与标记无关的衔接【concept C 2026-12-03 对着它的原型核过，成立；做法：自决】：
  它的类型线索是一条一条用"加了它整个声明还读不读得通"试的；D 区接上之后，"类型未定"也让试读失败，每条线索都会被放下，本来读得出的声明报错。
  做法是 D 区给一种只问"类型对不对得上"的读入，试线索时用它，最后一次读入照常（D 区文件 6.7 的 E1 (d)）。
- type world 的 notation table 要 D 区做的（设计在 `CONCEPT_TYPE_WORLD_NOTATION_PLAN.md`，下称类型短名的计划；看它的第 6 节、7.4、7.5、8.4、8.5、第 11 节）：
  - 表：类型的短名是名字，进一个 concept 的表只随 major parent 与说 `\<S>` 的 header 假设，规则照本文件第 6 节与 D 区文件 6.3.3 第 1、2 条；项一侧的名字与它共用存法与查法。
    类型一侧要用的那部分表的代码由会话"Pure 加局部类型缩写"先写、放单独的文件，concept D 做 D 区代码时并过去；形状上的五点记在类型短名的计划第 6 节末。【两个会话 2026-12-03 商定】
  - 与项一侧不同的一处：一处生效的标记给同一个短名不同的读法时报错，标记的先后对类型不起作用
    【作者 2026-12-03 在那个会话，07:15:37 UTC「如果我们此时报错如何？」，08:02:34 UTC「可以」；concept D 在它的转录里核过】。所以"给出此处生效的标记"的那个函数，给类型用时只取集合。
  - 读法接到 D 区读标记的代码上的部分：7.1 的槽加第三部分"正在读的这条语句"；读语句时在每个带 `(structure)` 的变量之后、structure 子句的每个标记之后切开 element；
    −200 里含类型短名的批怎样走（类型短名的计划 7.4）；标记的类型参数未知时建推断参数（它的 8.4）；7.3 的括号本来就套每个项，含类型短名的项也在内。这一部分由哪个会话接，到时与那个会话定。
    其中切开 element 与槽的第三部分是对 Pure 的改动，已列进 7.4。带标记常量的批里的先后、推断参数与视图的插入，要在自动插入视图那一步的模型上量。
  - 类型的 mixfix 第一版不做【作者 2026-12-03 05:04:49 UTC 在那个会话「那我建议还是先别做 type 的 mixfix 了，我感觉不是很好，会出事」，concept D 核过】，所以 D 区登记模板的函数不必管类型的记号。
- 记号的占位挂在 feature coercion 的 deferred node 接口上：怎样挂、依赖会话 coercion 的哪几件，见 D 区文件 6.7 的 E1 (b)、E1 (c)；结构项怎样进候选，见 D 区文件 6.6 的 R6。
  【作者 2026-12-10「可以」，答的是占位改由这个接口来定】

## 11. 依据

都在 `ai-artifacts/`，不提交。
- 小组 `wf_a0d5ea22-902`（语句）：`concept_D_implicit_structure_mechanics_team_report_2026-11-27.md`；探针与结果 `concept_D_implicit_structure_probes/`。
- 小组 `wf_e7b82bcf-181`（没有语句头的命令）：`concept_D_structure_option_on_commands_team_report_2026-11-27.md`；探针与结果 `concept_D_structure_option_probes/`。
- 小组 `wf_181986a4-d2d`（第 6 节）：`concept_D_one_meaning_per_record_type_team_report_2026-11-27.md`。
- 小组 `wf_3373713c-431`（引号里的标记、"项加类型"、`where` 之后的括号）：`concept_D_marks_second_pass_team_report_2026-11-29.md`；
  探针与结果 `concept_D_marks_second_pass_probes/`（14 个全部相符；其中一个要把常量声明成最一般的 sort 才成立，已写进 7.1）。
- 讨论的经过与作者各句原话的出处：`concept_D_implicit_structure_discussion_log_2026-11-29.md`。
- light_locale 的注解写法：转录 `32128657-98bc-4cfc-997e-a854a287142a.jsonl`，2026-10-16 01:00 UTC 前后。

## 12. 没有 record extension 时的 D 区

**作者定的**【2026-11-29 17:06:18 UTC「确认方向与第三节」；2026-11-30 02:17:52「赞同沿用整个结构的隐藏字段」、02:22:37「赞同不留，class 叫 concept，谓词沿用 concept」、02:24:33「赞同用 parent 的名字」；都在会话 concept 0 里，设计在 `CONCEPT_NO_EXTENSION_PLAN.md`】：
- 每个拥有类型的 concept（存新叶子的、没有 major parent 的，或写了 `(no_type_reuse)` 的，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 5 节）是一个自己的 type constructor，没有 more 槽、没有 `_scheme`、没有截断；都是 type class `concept` 的实例，谓词 `concept` 是这个 class 唯一的操作。
- major parent 是一个视图，常量用 parent 的名字：`group.monoid :: 'a group ⇒ 'a monoid`。群用在幺半群的东西上，写的是 `monoid.Units (group.monoid G)`。
- refinement 与它的 major parent 共用类型，它的名字（`'a comm_group`）是类型缩写。


**对 D 区的后果**（标记的写法、先后、范围与实现机制不受影响）：
- 表：major parent 的表经它的视图并进来，符号与名字都并（6.3）。所以群的块里的 `Units`、带下标的 `Units⇘G⇙`（`G` 是群）读成 `monoid.Units (group.monoid G)`，这个项也印回 `Units⇘G⇙`。不需要任何插入。
- header 里结构项是 `\<S>` 外面套一串 major 链视图的假设（`comm_monoid (group.monoid \<S>)`），与说 `\<S>` 的假设同样处理，符号与名字都并。【concept D 提，写在 `CONCEPT_NO_EXTENSION_PLAN.md` 2.3、2.10；那份设计 2026-12-02 已经方案评审通过，作者定由方案评审定】
  证明一侧另有决定，不改变这一条：这类假设的蕴含（`cring ?S ⟹ comm_monoid (ring.monoid ?S)`）作为安全规则进 intro table。
  【作者 2026-11-30 09:11:56 UTC 在会话 concept 0「确认第 3 点，赞同进表」；concept D 在它的转录里核过原话与"第 3 点"的内容】
- major parent 不写 qualifier。【作者 2026-11-30 08:25:13 UTC 在会话 concept 0「赞同先不放开，major parent 不写名字」，核过】
- 把一个结构按祖先 concept 读（`structure "G" :: "_ monoid"`、`Units⇘monoid G⇙`，`G` 是群）：D 区把从 group 到 monoid 的那串视图复合到 `G` 上。类型层提供"两个 concept 之间的那串视图"这个函数。
  被点名的 concept 没有自己的类型时（`structure "G" :: "_ comm_monoid"`，comm_monoid 的类型是 `'a monoid`），复合到它的类型的拥有者为止，这里也是 `group.monoid G`。
  【自决，小组 `wf_3307468d-b55`，2026-12-03；规格 `SPEC_v4.md` 3.4 的 A2 已照此补了一点】
- TAT 备忘第 18 节（提示 agent 想清楚要不要写 `_scheme`）没有对象了。
- D 区文件 2026-12-03 全文改写时已照此改了：6.3 的构造、6.4"类型更具体的在前"、6.5 的点号字段登记、6.10 的 (9)、10.1 里带 `_scheme` 的文案（清单在 `concept_no_extension_2026-11-29/inventory_plans.md` 的 b-4）。

### 12.1 不经 D 区的记号、直接写长名时，自动插入视图

问题：`monoid.Units G`（`G` 是群）是类型错误。

**作者定的**【2026-11-30「要自动插入视图。小组裁定的那一步要开。但若 Isabelle coercion 开启了，则基于 coercion 的也要开。你觉得如何？」；最后一句问 concept D 的看法，concept D 赞同】：
- D 区在 stage −200 的那一步总是开，与 Isabelle 的 coercion 并存。
  【作者 2026-11-30 再次确认「可以保留。然后你启动 Opus agent team 去自行迭代设计。毕竟我们要支持 coercion 没有被启动的环境」】
  所以 coercion 没有打开的环境（Main 上的 theory）是那一步首先要服务好的环境。
  细则在下面"D 区的那一步"与本节末尾的清单里；它们由 concept D 带小组迭代设计、自决，只有偏离作者原话的地方才请作者定。
  设计小组的文件在 `ai-artifacts/concept_D_step_design_team_2026-11-30/`。
- major parent 的视图同时登记成 Isabelle 自己的 coercion，`Concept.thy` 不打开 `coercion_enabled`。
  所以在开关开着的 theory 里（Complex_Main 上的都是），stage −100 的 coercion 检查再补上 D 区那一步管不到的位置：参数里有只靠 concept 知道、没有声明类型的结构的（下面"给的项是复合的式子"一条里"不读的"）。
  `G` 声明了类型时 `monoid.Units (id G)` 由那一步自己读（同一条）。
- 先后：D 区的那一步在前。变量直接作参数的位置先由它按整批文本定好、不依赖书写先后；Isabelle 的 coercion 只碰到它留下的位置。

**这样定的后果**：
- 同一段文本在开关开着的 theory 里读得出、在没开的 theory 里可能是类型错误（参数里有没声明类型的结构时）。
- 两者都开时，凡是只开 D 区那一步就读得出的文本，读法不变（实测）。
  模型改成每个 concept 一个 type constructor、把三个 major parent 视图登记成 coercion 之后，按三种配置各跑一遍：只开那一步、两者都开、只开 Isabelle 的 coercion
  （`concept_D_view_insertion_probes/judge/RESULTS_Y.md`；theory `View_Insertion_Model_Y.thy`、`View_Insertion_Model_Y_Coercions.thy`；concept D 抽查过，`Hide_Check_Y.thy`）。
  - 只开那一步读得出的每一行，两者都开时读成同一个项；语句、`[of]`、`[where]`、`rule_tac`、`(is …)`、term binding、证明体都照旧通过。
  - 两者都开时多读得出的：`units (id G)`、`fst`、`if` 作参数的；`M = G`；没写类型的 `G` 先出现在 `is_ogrp (id G)` 里的（那一步插 `g2m`，Isabelle 的 coercion 在它下面补 `o2g`）。
  - 只开 Isabelle 的 coercion 读不出、而那一步读得出的：`x ∈ units G ∧ is_grp G`、`∀H. x ∈ units H ∧ is_grp H`、`∀H :: 'a grp. x ∈ units H ∧ is_grp H`。bound 变量的两种次序在那一步下都读得出。
  - 三种配置下都报错的：`G = M`、`if b then G else M`、`map units [G]`、`x ∈ units (id G) ∧ is_grp G`、`∀H :: 'a grp. units H = {}`、`λH :: 'a grp. units H`（后两个见下面"模型不看 binder 上写的类型"；Main 上没有登记 `fun` 的 map 函数）。
- 没写类型的变量既直接作参数、又出现在要推断的位置上时仍可能报错：`x ∈ monoid.Units (id G) ∧ group G` 里 D 区那一步不插（`id G` 的类型它看不出），Isabelle 的 coercion 走到 `monoid.Units (id G)` 时把 `G` 定成幺半群，`group G` 报错。写出 `G` 的类型即可。
  不能靠"把按最靠后代规则算出的类型标到变量上"来治：`ordered_group (id G) ∧ group G` 今天在 coercion 下读得出（`G` 是有序群），标成群之后反而报错。
- **binder 上写的类型**【自决，小组 `wf_1a7ce70f-6d5` 三个成员与裁判一致；作者 2026-11-30 问「这是否是一个 bug，是否可以修复/改进？」并令起小组；
  报告 `concept_D_coercion_typed_binder_team_report_2026-11-30.md`；它的三个探针全部实测，`concept_D_view_insertion_probes/judge/RESULTS.md` 的 Probe 9】：
  D 区那一步的第一个动作，是把 binder 上写的类型抄进 λ 自己的类型槽。
  - 条件：写的类型（展开类型缩写后）里出现 concept 类型；只穿过位置约束去找那个 λ，不穿过别的写出来的类型约束（否则会盖掉里面写的类型）；只填空的类型槽。
    `((λH. b) :: 'a group ⇒ bool)` 这种写在函数类型里的，同样算给 `H` 写了类型；函数类型有几个参数、λ 是 curried 的时，每个 binder 各取自己的那一个（逐个 binder 判断是否出现 concept 类型）。
    【curried 这一点是设计小组第 2 轮查出的：只抄最外面一个时，`[where P = "λX Y. …"]` 在 Main 上报错，在 Complex_Main 上悄悄读弱；实测】
  - 那一步随后从类型槽取 bound 变量的 concept，与从上下文取声明了类型的变量一样。
  - 效果（实测）：写了类型的 bound 变量与 `fixes` 声明的变量读法相同，Isabelle 的 coercion 对它不再悄悄读错；不含 concept 类型的文本一个都不变；
    不开 coercion 时读法不变，只是用错处的报错从 "Failed to meet type constraint" 变成 "Type error in application"。
  - 从读得出变成报错的：`∀H :: 'a grp. H = M`、`∀H :: 'a grp. Qs {H}`，与 `fixes H :: "'a grp"` 时相同。【作者 2026-12-12 09:03 UTC 在会话 B3 签收「第 4 组代价全部签收」（第 1 条）】
  - 那一步"它改动的每一段文本，不改动时都是类型错误"这句性质要加一个例外：或者是 coercion 开着时，把 bound 变量读成了不是 binder 上所写类型的那种读法。
  - 不对所有类型做这个修复。这个缺陷不限于 concept 类型：Complex_Main 上 `∀n::nat. sqrt n ≤ n - 1` 今天读成实数上的减法，加一个无关的 `∧ 0 < Suc n` 就读成自然数上的减法；
    对所有类型修了，现有的数值读法与依赖它的证明会变（实测：AFP 里那种形状的 `by metis` 修后不通过）。
- **视图登记成 Isabelle 的 coercion：保留**【作者 2026-11-30「我 fork 了，新的 agent "coercion" 正在修复 Isabelle 的 coercion 机制。你这边继续保留使用 Isabelle coercion 机制」】。
  concept 的第一版就登记，不等会话 coercion 的新引擎做好【作者 2026-12-02「第一版就登记」；concept D 建议的是等新引擎，作者没有取】。
  Isabelle 的 coercion 的缺陷由会话 coercion 修，D 区不另设防。它修好之前，登记之后仍会悄悄读错的有下面几类（实测，Probe 9；上一条修不了）：
  - 没写类型的 bound 变量，类型来自别的项：`∀H∈S. units H = {} ⟶ H = K`（`S` 是群的集合）读成 `∀x∈S. units (g2m x) = {} ⟶ g2m x = g2m K`，比写的弱，因为视图会丢字段。
    `let`、`map (λH. …) Gs`、作函数参数的 λ、β-redex 同样。D 区那一步开着也一样；`H` 另有一处直接出现在要群的位置时，"最靠后代"规则使它读对。
  - 没写类型的变量只出现在多态位置或要推断的位置：`∀H. units (id H) = {} ⟶ H = K` 里 `H` 取遍幺半群，把两边调换则取遍群。
  - 一条语句拖垮另一条（报错，但报错指的是别处）：`units (id G) = {}` 与 `inverse n = z` 各自读得出，放进同一次检查就报 "No type arity nat :: inverse"。
  - 修好之前给用户的建议：binder 的变量是结构时，写出它的类型（写了类型的由"binder 上写的类型"一条保证读对）。原型的测试要数出上面三类文本。
  - D 区对修好之后的 Isabelle coercion 的要求（给会话 coercion 的验收例子，就是 Probe 9 的三个 theory）：上面三类不再悄悄读错；D 区那一步读得出的文本读法不变（RESULTS_Y.md）。
    D 区"把 binder 上写的类型抄进类型槽"那个动作只填空的类型槽，Isabelle 自己修了 binder 之后它不起作用也不冲突。
    会话 coercion 的小组简报已收进这两条要求（`ai-artifacts/coercion_feature_team_2026-11-30/BRIEF.md` 的 4.2 与 5.1，concept D 核过）。
    它那边还没有实现任何东西，今天的读法都没有变；有读法要变时它先告诉 concept D。
    作者对它的新引擎定的方向（2026-11-30，在会话 coercion 里；concept D 在它的转录里核过原话）：12:52 UTC「不需要遵守 Isabelle 原本的行为。你认为行为合理即可」；
    它问这句话是只对"没写类型的变量取什么类型"一点还是对新引擎整体，作者 13:13 UTC 答「新引擎整体」。
    关于没写类型的变量，作者同时说「这种情况相对不是很重要，我们可以一定程度上要求用始终给 variables 给类型」。
  - 小组 `wf_1a7ce70f-6d5` 的裁判原建议撤回登记（撤回之后这些都是类型错误，实测）；作者定保留，改由修 Isabelle 的 coercion 解决。
- 是否把 Isabelle 的这个缺陷报给 Isabelle 的开发者：归作者与会话 coercion。
- 打印：照 D 区那一步的规则藏，不看开关，使印出来的文本在开关开或关的 theory 里读回去都一样；Isabelle 的 coercion 插进来的视图照原样印出。【concept D 提；随清单第 5 问定】
  实现时的要求：藏与不藏要用读入时同一个"类型推断之前看得出"的判断，不能看项里已有的类型。
  模型的藏法看的是已有的类型，所以 `units (g2m (id G))` 印成 `units (id G)`，只开那一步时读不回去（实测，`Hide_Check_Y.thy`）；这是模型偏离了规则，不是规则的问题。
- D 区原型的 temporary placeholder check 在 coercion 打开时的已知缺口，此后在结构的位置上也会遇到；原型的测试要数出这种情形。

写了结构的写法与标记不受本节影响：`Units⇘G⇙`、`Units⇘monoid G⇙`、块里与标记下裸写的 `Units` 都经表与"两个 concept 之间的那串视图"读出，不靠插入。

**D 区的那一步**【细则自决：设计小组四轮（出规格、对照实测评审、合并与独立核对、对"只对参数做一次推断"的安全性验证），文件在 `ai-artifacts/concept_D_step_design_team_2026-11-30/`；
规格 `round6/SPEC_v4.md`，实现以它的第 3 节为准（它由 `round4/SPEC_v3.md` 加 `round6/DESIGN_v4.md` 第 3 部分、`round6/OPTIMIZE_v4.md` 第 1 部分合成，各处的出处在 `round6/CHANGES_v3_to_v4.md`）；
模型与测试：`round4/RESULTS_v3.md`（343 行），`round6/model_v5/`（87 个 theory）；裁定 `round2/RULING_v1.md`】
- **是什么**：D 区在 stage −200 的检查里的一次改写，在类型推断之前。在一个要某个 concept 的参数位置上，给的项属于它在 major 链上的后代时，套上那一串 major parent 视图。不用占位，不改 Pure。
- **性质**：
  - 普通类型推断读得出的文本，它一个都不改。唯一的例外：一段文本有几棵 parse tree 时，可能从读得出变成 "Ambiguous input"。
  - 重复做，结果不变；结果不依赖书写先后。对一个已经检查过的项再检查一遍，也不改动它（实测，`round3/probes/RESULTS_v2.md` 末尾）。
  - 它单独读得出的文本，后面再跑任何"不改动类型正确的项"的 coercion 引擎，读法不变。
  - 印出来的文本在同一个上下文里读回去是同一个项，coercion 开或关都一样；有几棵 parse tree 时可能报 "Ambiguous input"，不会读成别的项。
- **次序**（都在 −200 的这一次检查里）：先展开整批项里的合成名（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.2）；把 binder 上写的类型抄进类型槽；D 区读标记、下标与记号；在 D 区的输出上算各变量的 concept（占位旁表里的候选也算）；插入（写进占位旁表的候选也走，D 区文件 6.6 的 R6.5）。
  D 区之前不算各变量的 concept：D 区的读入按 D 区文件 6.6 的 R6.1 挑表，不用这一步对这一批的判断（规格 3.4 的 A1 与 A2 第一条不做，A3 是唯一的一张表，9.4 因此不再有；D 区文件 6.4"用到的数据"）。
  D 区把一个结构按祖先 concept 读时（`structure "G" :: "_ monoid"`、`Units⇘monoid G⇙`），把那串视图复合到结构项本身上。
- **一个位置要哪个 concept**，看头自己的类型：常量（含 abbreviation）；上下文声明了类型的变量；类型槽里有类型的 bound 变量与 λ；D 区的占位（按它记下的类型）。
  写出来的类型约束 `(t :: T)` 本身也是一个要 `T` 的位置，所以 `[of G]`、`[where S = G]`、`rule_tac`、标记的类型都管到。
  参数类型是类型变量的位置（`=`、`if`、pair、`concept`）什么都不要，不插；list 与 set 里面也不插。
- **给的项属于哪个 concept**，只看这个项自己：它声明的、写出来的、类型槽里的类型；没有声明类型的变量照下面"没有声明类型的变量"一条。
- **给的项是复合的式子、头的类型说明不了结果时**（`monoid.Units (id G)`、`fst p`、`Gs ! i`、`hd Gs`、`if b then G else G'`、`let`、`case`、`SOME`）：对这个参数本身做一次 Isabelle 的普通类型推断来得知。
  【作者确认：他 2026-12-02 10:22 UTC 定的条件是「run an Opus agent to verify 若通过，我确认」；2026-12-03 03:22 UTC「我的指令很明确。如果 the verification 通过了，就视为我给了确认。」
  第四版 `round6/DESIGN_v4.md` 由两个互不相干的验证者各自判为通过，没有反例（`round6/attack_r4_1.md`、`attack_r4_2.md`）；concept D 用自选的九段文本抽查过】
  - **原则**：只有当"不论文本没定下的类型取什么值，这个参数都属于某个后代 concept"时才套视图。
  - **做法**：先用 stage 0 自己的预处理 `Type_Infer_Context.prepare` 把这一批文本预处理一遍，那一步每跑一遍只做一次；取出预处理后的这个参数作拷贝。
    拷贝里，在这个参数之外也出现的推断参数、变量的类型里的推断参数，各换成一个独立的固定类型变量。然后对拷贝做一次普通类型推断。
    成功且结果是 concept 的类型，这个参数就是那个 concept；失败就不插。推断之后没有别的检查。
  - 变量的类型总算"外面管得着的"：它在这次检查之后还留在上下文里。点号访问的结果、新 coercion 引擎留待以后决定的节点同样。
  - 类型被文本完全定死的位置上的项（`Gs ! i` 的下标是 `nat`，`if` 的条件是 `bool`，写出来的 `(t :: 'a group)`），不论自己有没有声明类型，都按那个类型算。
  - 这次推断永远是不带 coercion 的那一个（`Type_Infer_Context.infer_types`），不看 `coercion_enabled`。
  - **为什么不会靠猜**：外面管得着的类型在拷贝里既填不了、也不能与别的类型等同；哪些算"外面管得着"是在 stage 0 自己预处理过的那一批上读出来的，不是另列的清单。
  - **读得出的**（结构都声明了类型）：`id G`、`fst p`、`Gs ! i`、`hd Gs`、`if b then G else G'`、`let H = G in H`、`case p of (H, y) ⇒ H`、`SOME H. H = G`、`(λH. H) G`；下标与条件没声明类型时照样。
  - **不读的**：参数里有只靠 concept 知道、没有声明类型的结构，如 `group H ⟹ monoid.Units (if b then G else H)`；写 `(H :: 'a group)` 或声明 `H`。
    另有三种：`monoid.Units (fst (G, i + 1))`，`i` 没声明（写 `(i + 1 :: nat)`）；class 的块里作用在没声明类型的变量上的 class 运算；`rewrite` 的 pattern 里 binder 在通往洞的路上的（把类型写在整个参数上）。
  - 普通类型推断读得出的文本读法不变；Main 上不把读得出的文本变成报错。调用会跑已登记的 typ check，所以 D 区与类型层登记的 typ check 不能有副作用。
  - 开着 coercion 引擎时，带不带这一条，引擎读得出的文本读法相同（Isabelle 现有的 coercion 与新引擎原型的五稿，几千段文本实测；没有证明）。
    一处例外：视图丢掉一个类型参数时，现有的 coercion 不带这一条会把那个参数与另一个并成一个，带这一条读成更一般的类型（新引擎带不带都这样读）；`definition` 里因此多一条"多了一个类型变量"的警告。
    验证的"通过"以不把这一处算作读坏为前提。作者没有单独对它表态：concept D 两次把它与 Main 上的代价一起报给他（2026-12-02、12-03），他定的是验证通过即确认；所以它随这一条一起算数。
    另一处由 concept D 自决（细则授权）：pattern 模式下现有的 coercion 留下没化简的 β-redex（`units ((λu. g2m u) t)`），那一步给出 `units (g2m t)`，两者算同一个读法（规格第 10 部分第 5 条）。
  - 新 coercion 引擎做好之后要在它上面重跑 `round6/model_v5/` 的测试。那时还要补两件【会话 coercion 2026-12-03 指出】：
    DESIGN_v4 的纸面论证对引擎的一条前提（coercion 只插在参数位置与约束和项之间）是照 Isabelle 现有的 coercion 写的，新引擎另有两种插入处（写着函数类型的约束底下的 λ 的体；类型不是函数而能转成函数的 operator），论证要对这两种补上；实测用的原型里这两种都在。
    记号的占位挂到 node 接口之后，占位的候选里写着的变量与推断参数也算"外面管得着的"（它们由 D 区在 −200 写下，那一步走候选时数得到，D 区文件 6.6 的 R6.5）。
  - 它要防的事（作者 2026-12-01「我担心的是，你这个调用会不会坏事？」）：`G` 是群、`H` 没有类型，推断若让 `H` 从旁边的 `G` 得到"群"，视图套在整个参数外面，`H` 就被定死成群；
    文本别处若要 `H` 是幺半群（`M = H ∧ monoid.Units (if b then H else G) = {}`），coercion 引擎单独读得出的这段文本反而报错。现在 `H` 的类型在拷贝里是固定的，推断借不到。
  - 现在测不了的：参数里含 D 区自己的占位时（D 区没有代码）；点号访问与新引擎的节点（模型里只有替身）；真的新 coercion 引擎（只测了它的原型）；真的 concept 类型（都是替身）。
  - **开销**见本条之后单列的"读复合参数的开销"。
- **读复合参数的开销**（模型上实测，替身类型；`round6/model_v5/out/V5_Cost5.txt` 与 `round6/session_probe/Session_Cost_Ratio.thy`；比的都是同一条命令里轮流量出的最小值）：
  - 不含 concept 的普通文本：这一条不运行，增量为零（theory List 的 1000 条命题上调用 0 次）。
  - 用得到这一条的一行语句，与"把视图手写出来、由不带那一步的 Isabelle 读"相比，整次读入多 16% 到 31%（`monoid.Units (id G) = {}`：669 对 574 µs）；
    与"手写视图、那一步开着但关掉这一条"相比多 10% 到 25%。
  - 视图已经手写出来的文本，这一条仍要看一眼那个参数（看完发现不用插）：比关掉这一条多 7% 到 28%。
  - 一条语句里并列 k 个这样的参数（k 从 5 到 80）：比手写视图的文本多 8% 到 22%，不随 k 增大。
  - 嵌套：每一层都要把里面所有层连同自己推断一遍，按层数的平方增长。与关掉这一条相比：1 层多 46%，2 层 57%，5 层 121%，10 层 178%，20 层 294%。
  - 推断失败的参数（文本本来就是错的，或要交给 coercion 引擎读）：Isabelle 先把报错信息拼好再抛，一行语句的整次读入多 40% 到 83%（约 0.2 到 0.3 ms）。
  - 打印（藏视图时用同一个判断）：并列 1 到 80 个，比关掉这一条多 20% 到 37%。
  - 绝对数：那一步每遇到一个这样的参数、每跑一遍多 27 到 59 µs；一次读入里那一步跑两遍（它改了文本就再跑一遍）。
- **那一步在常见语句上的开销**（作者 2026-12-03「你有在更多常见 terms 上测试过性能吗？我现在唯一的顾虑就是性能」「尽量在 cslh19 上测试」；模型上实测，本机与 cslh19 各一遍，两边结论相同；
  探针 `round6/session_probe/`：`Session_Common_Terms.thy`、`Session_Common_Fast.thy`、`Session_Common_Read.thy`，本机的结果在 `out/`；
  cslh19 上的那一遍是同样的块合成的 `out_cslh19/CSLH_Perf.thy`，在裸的 ML 进程里跑，结果 `out_cslh19/CSLH_Perf.txt`）：
  - 语料：HOL-Algebra 19 个 theory 的 3036 条定理语句（去掉 record 生成的），schematic 变量改成自由变量，类型全部抹掉；把 HOL-Algebra 的结构类型当作一个没有 parent 的 concept 类型。
    所以每个结构参数都被那一步看过，但从不插视图；"插了视图再跑一遍"的开销是另外加跑一遍那一步量的。
  - **读复合参数的那一条在这 3036 条语句里一次都没有被调用**（按印出来的文本读回去的 2999 条里也是 0 次）；对照：`carrier (id G)`、`carrier (if b then G else H)` 上它确实被调用。
    真实的代数语句里结构参数几乎都是变量或常量作头的项，所以上面"读复合参数的开销"只落在很少的语句上。
  - **开销在那一步自己的遍历上，而且取决于写法。** 模型原样每条语句 90 µs（cslh19），比 Isabelle 自己的类型推断（66 µs）还贵；本机各遍是 121 到 169 µs 对 86 到 101 µs（本机后几遍与别的求值同时在跑，数字偏大）：
    它在每个参数位置重新展开常量的类型，并且为每个变量把整批文本走一遍。
  - **实现的要求（与提前返回同列为必须）**：(1) 每个常量"各参数位置要哪个 concept、作用 n 个参数之后结果属于哪个 concept"算一次存起来（theory 数据）；(2) 各变量的 concept 的表一遍走完。
    原型（`session_probe/HA_Model.thy` 里的开关 `fast`）：那一步降到每条语句 7 到 16 µs（cslh19 上约 7，本机 10 到 16）；3036 条语句的检查结果与打印逐条相同，39 段有插入的文本（30 段插了视图，46 次调用那一条）的项、打印、调用记录相同；没有跑模型的全部回归。
  - 每条语句的相对增量（逐条语句轮流计时、取三轮最小值再求和）。cslh19 上，裸的 ML 进程：

    | | 不带那一步 | 模型原样 | 做了这两处之后 | 再加跑一遍那一步 |
    |---|---|---|---|---|
    | 检查（−200 到类型推断结束） | 234 µs | +40% | +3.2% 到 +3.8% | +6.1% |
    | 整次读入（含 parse） | 924 µs | +8.3% | +1.2% 到 +1.4% | +2.3% |
    | 打印，每条都做隐藏 | 121 µs | +105% | +9.6% 到 +11.6% | |

    本机，PIDE 里：

    | | 不带那一步 | 模型原样 | 做了这两处之后 | 再加跑一遍那一步 |
    |---|---|---|---|---|
    | 检查 | 425 µs | +39% 到 +40% | +3.8% 到 +4.5% | +6.8% |
    | 整次读入 | 1626 µs | +8.5% 到 +9.6% | +2.4% 到 +2.8% | +3.6% |
    | 打印，每条都做隐藏 | 452 µs | +47.5% | +4.9% 到 +6.2% | |

    打印的相对增量两边不同，是因为 PIDE 里打印要带标记、本身更贵；隐藏的绝对开销相近（做了这两处之后每条 12 到 28 µs）。
  - 普通文本（Main 的 25 个 theory 的 12000 条语句，没有一条提到 concept 类型）：提前返回的判断每条 1.7 到 2.4 µs，是检查的 +1.5% 到 +1.6%、整次读入的 +0.6%；打印时的判断约 0.2 µs，+0.1% 到 +0.2%。
  - 用得到"读复合参数"那一条的单条语句，做了这两处之后，比手写视图、不带那一步的读入多 5% 到 23%（cslh19；本机 7% 到 24%）。
    只需在变量外面套视图的语句，不写视图比手写视图读得快（cslh19 上 348 对 487 µs），因为手写的文本更长。
  - 没量的：真的 concept 类型与真的层级（语料里不发生插入，隐藏是在没有视图的项上整个跑一遍）；带位置信息的读入（theory 正文里 Isabelle 自己的开销更大）。
  - 【作者 2026-12-03 06:09 UTC 看过两台机器上的这些数字后「好的，批准这个了」。concept D 的读法：他对那一步唯一剩下的顾虑（性能）到此为止，那一步照现行的做法连同上面两条实现要求做；类型层做出来之后要在真的 concept 类型上重量一遍。】
- 参数是一个造出来的结构时（`fixes G :: "'a group"`）：长名 `monoid.Units (group.sub G H)` 读成 `monoid.Units (group.monoid (group.sub G H))`（常量的结果类型已声明）；
  `sub⇘G⇙ H` 作参数同样读得出（按占位记下的类型；没有实测，D 区没有代码）；
  点号 `G.sub H`：点号启用之前不管；启用时"点号访问的结果属于哪个 concept"要从 dot_syntax 得到，接口未定。
- **没有声明类型的变量**（free、schematic、binder 上没写类型的 bound 变量）：取"直接把它交给的那些位置所要的 concept"里最靠后代的一个，前提是它们在同一条 major 链上；否则不定，报的是 Isabelle 自己的类型错误。
  free 与 schematic 变量看整批文本，bound 变量看它的 binder 的体；D 区读记号造出来的位置也算。这条规则不依赖书写先后。
  例：`x ∈ monoid.Units G ∧ group G` 里 `G` 是群，两种次序都读成 `x ∈ monoid.Units (group.monoid G) ∧ group G`。
  写在这种变量上的类型也只算一个"这里要这个 concept"的位置，不是它的声明：`x ∈ monoid.Units (G :: 'a monoid) ∧ group G` 里 `G` 仍是群。
  算出来的 concept 只用来判断，不写到变量上。
- **binder 上写的类型**先抄进 λ 的类型槽（见上面"这样定的后果"里那一条）；curried 的 λ 的每个 binder 都抄，所以 `[where P = "λX Y. …"]` 里 `X`、`Y` 都得到类型。
  够不着的一个角落：排在一个自己写了类型的 binder 后面的 binder（`λ(X :: 'a group) Y. …` 的 `Y`），报类型错误，把 `Y` 的类型也写上即可。
- **只走 major 链**，带 qualifier 的视图从不自动插。环到幺半群有两条路时取 major parent 的那条、不出声；这与块里裸写的 `Units`、`Units⇘R⇙` 的意思一致。
- **coercion 没有打开时仍要用户写的**：多态位置上两个不同 concept 的结构（`G = M`）；list、set、函数里面的；只靠它所取遍的东西定类型的 bound 变量（`∀H∈S. monoid.Units H = {}`）；
  只出现在多态位置或复合参数里的变量；要靠推断才知道类型的头；带 qualifier 的 parent；类型已被前面的语句定成祖先的变量。
  统一的改法：在看不出 concept 的地方写出类型 `(t :: 'a C)`，变量在它被引入的地方写（`∀H :: 'a group ∈ S. …`）；整个 list、set 用 map 套视图，函数族用 `∘`；带 qualifier 的 parent 写出视图。
  完整的清单与每条的例子在规格第 5 节。
- **不加新的报错**。已有的报错在几处换了样子（规格 3.8）：操作数里出现被插的视图；用错了的带类型 binder 的报错从 "Failed to meet type constraint" 变成 "Type error in application"；`definition`、`fun` 左边因被插了视图而报它们自己的 pattern 错误。
- **打印**：只藏"把印出来的文本读回去时会被原样插回来"的视图。做法是在"把所有候选的视图都去掉"的文本上把这一步的插入整个跑一遍：
  一串视图被原样插回来的，整串藏掉；否则留下最里面的一层、藏掉其余的；别处都不藏。
  判断之前先抹掉项里的类型，与读入时看到的文本一致；不看 `coercion_enabled`。读入与打印用的是同一个判断，不会走样。
  例：`group ?G ⟹ x ∈ monoid.Units (group.monoid ?G)` 印成 `group ?G ⟹ x ∈ monoid.Units ?G`；
  `∀O. monoid.Units (group.monoid (ordered_group.group O)) = {}` 印成 `∀O. monoid.Units (ordered_group.group O) = {}`。
  仍看得到视图的：多态位置与容器里的（`concept (group.monoid G)`、`group.monoid G = M`）；文本别处看不出结构属于哪个 concept 时最里面的一层；
  上下文没有声明的函数变量底下的（导出的归纳规则里的 `?P (group.monoid ?G)`）；带 qualifier 的视图。
  留着的视图不帮别的视图藏：`monoid.Units (group.monoid ?G) = monoid.Units (group.monoid ?G)` 两边都留着。
  这比作者 2026-11-29 说的「打印时把 the ambient chain 隐藏」窄。【作者 2026-12-01「批准打印规则」】
  理由是他给 D 区打印定的保证「打印出来的不一定可以被解析，但绝对不能被解析成另一个不同的 term」：全藏的话，`concept (group.monoid G)` 印成 `concept G`、`?P (group.monoid ?G)` 印成 `?P ?G`，读回来是另一个命题而不报错。
  已知的一个代价：一条规则的结论里是变量套着视图、目标里对应处是实例的来源时，规则用不上，而被藏掉的视图使原因看不出来；靠 `show_concepts` 或 TAT 的提示来补（`CONCEPT_TAT_NOTES.md` 第 22 节）。
- `show_concepts` 打开时不藏任何视图；两个及以上直接套着的印成合成名，下标里也是【作者 2026-12-05「赞同 show_concepts 打开时（含 TAT 的回显），连着两层以上的视图印成合成名、下标里也算」】。
- 合成在这一步之后，是 D 区 uncheck 的最后一件事；隐藏了的视图断开一串（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.3）。
- **给 A 区、C 区**：不需要新函数。header 的假设在 A 区平常的检查里就得到视图，前提是类型层在读 header 之前已登记新 concept 的类型与它的 major parent 视图。
  `where` 里整个节点由后代类型的项给出时，可以在节点类型的约束下读，也可以读完再用类型层的那串视图复合，两种结果相同，由 A 区、C 区选。
- **代码**：D 区的一个 ML 文件，约 300 行；"类型推断之前看得出什么"的判断只有一个，供这一步的插入、隐藏与打印（D 区文件 6.8 的 P1.1）用；D 区的读入不用它（D 区文件 6.4"用到的数据"）；类型缩写用 Isabelle 的 `Proof_Context.cert_typ` 展开；打印用的记号常量放在 `Concept.thy`，不改 Pure。
- **开销**（在模型上实测，替身类型，每项五遍取最小；作者 2026-11-30「能实现一个原型然后测量给我看吗」；全表在 `round3/probes/RESULTS_v2.md` 末尾，theory `View_Step_Speed.thy`）：
  - **两处必须有的提前返回**【自决；不改变任何结果，1000 条上逐条相同】：
    读入时，这一批文本里没有哪个头自己的类型、也没有哪个写出来的类型提到 concept 类型，就原样返回；
    打印时，项里没有任何 major parent 视图常量，就原样返回。
    理由：一个 theory 读的印的项绝大多数不含 concept 类型，而模型照原样写时在这种项上很贵。
    `List` 的前 1000 条定理上：打印每条 332 µs，隐藏的判断另加 394 µs；读入时那一步每条 211 µs，比对同一个项做普通类型推断（156 µs）还多。
    加上提前返回之后分别是 0.3 µs 与 2.4 µs。
  - 含 concept 类型的语句，打印：隐藏的判断占打印本身的一成到四分之一，远小于把印出来的文本真读回去。
    典型的一条语句（37 个节点、7 处视图）：打印 467 µs，判断 87 µs，读回去 1282 µs；200 个合取项：打印 9.6 ms，判断 2.5 ms，读回去 108 ms。
  - 含 concept 类型的语句，读入：那一步占读入的百分之几（典型的一条 29 µs 对 807 µs）；
    读短的文本加那一步，与读把视图都写出来的文本、不开那一步，一样快或更快（807 对 1065 µs；20 个合取项 2.5 对 3.3 ms；200 个合取项 78.7 对 74.9 ms）。
  - 没有测的：在真的 concept 类型上的开销；与 D 区自己的代码（标记、下标、占位）合在一起的行为。模型没有做优化（比如它对每个变量各走一遍项）。

**Isabelle 自己的 coercion：它做什么、做不到什么**【登记视图由作者 2026-11-30 定，见本节开头；小组 `wf_b6d73c7c-585` 的裁定原是不用】。
- 它与 D 区的那一步是同一种探测：一个参数位置要祖先 concept 的类型而给的是后代的，就套上那串视图。区别在何时判断、凭什么判断。
  它在类型推断里面判断（`Tools/subtyping.ML:805-876`，stage −100，只在 `coercion_enabled` 打开时跑）：合一失败的那一刻，按那时已经推出的类型去查登记表。
  所以参数的类型要经推断才知道时它也管得到；D 区的那一步只看类型推断之前文本定下的。两者都只改动本来是类型错误的文本。
  实测（`concept_D_view_insertion_probes/judge/RESULTS.md` 的 Probe 4；`G :: 'a grp` 已声明）：`units (id G)` 在 Isabelle 的 coercion 下读成 `units (g2m (id G))`，`fst (G, x)`、`if`、`let K = G in K`、`SOME` 作参数时同样；在 D 区那一步的模型里这些都是类型错误，要在复合项上写出类型（`units (id G :: 'a grp)`）才读得出。
  Isabelle 的 coercion 也有读不出的：`let K = G in units K`；Main 上的 `map units [G]`（list 与 set 的 map 函数在 Main 上没有登记）。
- 做得到的（实测，用的是探针里同形的替身常量）：一步与两步的链、实例化的 parent、两个类型参数、`[of G]`、`[where M = G]`、写出来的类型。
- 不完备。带类型参数的 type constructor 之间的 coercion 只走"把项走一遍、当场决定"的算法，定了不回头；"收齐整个项的约束再一起解"的算法只管不带参数的 type constructor（`subtyping.ML:438-440`、`:687` 的注释）。
  手册（`Doc/Isar_Ref/HOL_Specific.thy:1916-1920`）只对不带参数的 type constructor 作说明，并说只有登记的 coercion 构成 lattice 时才完备。
  实测：没写类型的变量取第一次出现处的类型，`is_grp G ∧ x ∈ units G` 读得出而 `x ∈ units G ∧ is_grp G` 报错；`M = G` 读成 `M = g2m G` 而 `G = M` 报错；`fixes G :: "'a grp"` 之后与先后无关。
  free variable 的类型全都声明了之后仍读不出的（实测，RESULTS.md 的 Probe 5），三类：
  (1) 多态常量的一个类型变量出现在两个参数位置上、而靠后代的那个先出现：`G = M`、`if b then G else M`、`id G = M`（调过来都读得出）。
  (2) bound 变量：取体里第一次出现处的类型，`∀H. x ∈ units H ∧ is_grp H` 报错；写在 binder 上的类型不起作用，`∀H :: 'a grp. x ∈ units H ∧ is_grp H` 与 `λH :: 'a grp. units H` 都报错，
      因为那个类型是套在整个 λ 外面的约束，而体先被走完。把类型写在第一次出现处才读得出（`λH. units (H :: 'a grp)`）。
      登记了 `fun` 的 map 函数之后（`Real.thy:944`，Complex_Main 上就是这样）不报错而是读错：整个 λ 被当成函数来转换，
      `∀H :: 'a grp. units H = {} ⟶ H = G` 读成 `∀x. units (g2m x) = {} ⟶ g2m x = g2m G`，是另一个命题，没有任何提示，bound 变量的名字也丢了（实测，Probe 7 第 3 节）。
      不带类型参数的 type constructor 在没有登记 `fun` 的 map 函数时没有这些毛病，同样的写法两种次序都读得出（Probe 7 第 1 节）；登记了之后同样读错（Probe 9 的 P1）。
      修法见本节"这样定的后果"里"binder 上写的类型"一条。
  (3) 容器与函数里面：要登记 map 函数。登记了 `Real.thy:943-945` 那三个之后 `map units [G]` 读成 `map units (map g2m [G])`，`let K = G in units K` 读成 `let x = G in units (g2m x)`（bound 变量的名字被换掉）；set 没有登记。
  除 (2) 里登记了 `fun` 的 map 函数的那种情形外，这些读不出的都是报类型错误。
- 开关：`coercion_enabled` 默认关，Complex_Main 打开（`Real.thy:934`）；session `Concept` 只 import Main，`Concept.thy` 不打开它。开着时每个项多做一遍推断、每个类型错误多一段 "Coercion Inference"。
- 它的报错（实测，RESULTS.md 的 Probe 6）：与不开 coercion 时的类型错误相同，后面多一段折叠的 "Coercion Inference: … No coercion known for type constructors: "mon" and "grp""。
  它指的是后一处出现，不说变量的类型是被前一处定下的；折叠段的提示方向与用户该做的相反。文字出自 Isabelle 的代码。
- pattern 模式下它插进来的视图留着一个 β-redex（那一步插的没有）。实测对证明没有影响：`(is …)` 的语句与 `let` 的右边是按默认模式读的，binding 由匹配得出，都不含 redex；`rule_tac` 的实例也按默认模式读（RESULTS_Y.md 的 (d)）。
- 没有核过的：与 D 区的表、标记合用时有没有冲突（D 区没有代码）。
- 打印：它什么都不藏。
- 小组不取它的理由里，"最外层 type constructor 相同的两个类型之间登记不了"随作者定下每个 concept 一个 type constructor 而不再成立；仍成立的是"依赖书写先后"与"要打开开关"两条。

**D 区的那一步里没有再等作者的点。** 那一步自己读 `monoid.Units (id G)` 这类复合参数，已由作者确认（上面"给的项是复合的式子"一条）。
随它一起定下的还有：类型写在文本里的头（binder 上写了类型的 bound 变量与 λ、D 区的占位）也像常量一样"要" concept。

**此前小组报告第 11 节的八问的去向**：第 1 问（收窄的形式）、第 7 问（登记成 Isabelle 的 coercion，开关不由 Concept 打开）作者 2026-11-30 已定；
第 2 问（取最靠后代的 concept）、第 3 问（写出来的类型触发插入）、第 4 问（走 major parent 的、不出声）、第 6 问（`show_concepts` 也显示藏起来的视图）照小组的意见自决，写在上面；
第 5 问（打印时藏到什么程度）作者 2026-12-01 批了上面"打印"一条的规则；第 8 问（`where` 里整个节点由后代类型的项给出）属 A 区与 C 区，那一步对两种做法都支持；
会话 concept 0 已定为由类型层替用户套上视图（`where ord = g`，`g` 是 lattice，读成 `ord = lattice.order g`），取代作者 2026-11-21"由用户写转换"的规则。
【concept 0 自决，依据作者 2026-12-01 15:20:44 UTC 在它那边说的「这个交给你自决了，如有需要可以 run Opus agent 讨论一下」，concept D 核过这句原话；设计在 `CONCEPT_NO_EXTENSION_PLAN.md` 2.6、5.16】
