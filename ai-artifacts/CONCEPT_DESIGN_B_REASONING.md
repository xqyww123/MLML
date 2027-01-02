# concept：推理（B 区）设计

本文件只写 B 区现在的设计，分两部分：
- 第一部分（第 0 至 15 节）：concept fact、intro table、`concept_fact` 的搜索、条件的关闭、assumption destruction 与它的终止、配置选项、用户可见的文字。
- 第二部分（第 20 节起）：fact 与规则怎样进表、item rule、user-registered entailment 与 introduction rule about an arbitrary structure、intro table 的补全、缓存。

词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准；本文件自己用的词在第 0 节与第 20 节。
没有定的地方标【待定】，没有签收的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
作者交给 Fable agent 定、由它接受的代价不标，列在文末"2026-12-15 由 Fable agent 受作者委托接受的代价"一节。
已定而还没有实现的部分与施工次序在文末"还没有实现的部分"一节。
维护：concept B1（搜索、条件与缓存的部分与 concept A1 一起）。

# 第一部分

## 0. 用词

- **concept fact**：`C t`，`C` 是一个 concept 的谓词或谓词 `concept`，`t` 是 structure term。
- **concept intro rule**：结论是 concept fact 的规则，前提可以是零条。intro table 里存的全是它；下文说"表里的规则"指的就是它，不带前提的也算。
- **concept 前提**：规则里形如 `C' t'` 的前提。写成 `⋀xs. H₁ ⟹ … ⟹ Hₙ ⟹ C' t'` 的也算，只要没有一个 `Hᵢ` 的结论是 concept fact。
- **条件**：规则里不是 concept 前提的前提。"带条件的规则"只指带这种前提的规则；只带 concept 前提的规则不算带条件。
- **introduction rule**：用 `[concept_intro]` 或 `[concept_intro!]` 登记的规则。
- **用 `[concept_extraction]` 登记的规则**有两种，下文分开说：
  - **普通的 extraction rule**：第一条前提不是 concept fact、又不是 introduction rule about an arbitrary structure 的（`mp`、`bspec` 这样的）；
  - **向前用的规则**：第一条前提是 concept fact、又不能后向用的（如 `pg: group (prod ?G ?H) ⟹ group ?G`）。
- **introduction rule about an arbitrary structure**：用户登记的、结论是裸结构变量上的 concept fact `D ?S`、
  并且 concept 前提写在结构本身上（某条前提是同一个变量上的 `C ?S`）或都写在从它取出的结构上的规则（3.5、第 29 节）；
  不论用哪个 attribute 登记，都照这个名字叫；把构造拆开的（`pg`）不算。
- **user-registered entailment**：用户登记的、恰好是 `C ?S ⟹ D ?S`、并且对所有类型成立的引理。它不算 introduction rule about an arbitrary structure。
  单说"entailment"只指 concept fact 之间的这一种，与定义给出的那一种。
- **`concept_entailment`**：concept 声明时写下的、定义给出的 entailment 的表。user-registered entailment 不在里面。
- **selector-normalized form**：一个命题或一个项（structure term、值位置上的实参、等式的一边）经 selector Simpset 化简之后的样子（第 4 节）。
- **结构位置**：一条 concept fact `D t` 里 `D` 的实参位置，以及一个 application 里类型是 concept 类型的那些实参位置；
  头是 schematic 变量的 application 整个算一片叶子。**值位置**：一个 application 的其余实参位置，上面的实参整个算，不往里分。
  例：`group (sub G {x ∈ carrier G. P x})` 里 `G` 在结构位置，那个集合在值位置；`group (zmod n)` 里 `n` 在值位置。
  规则与目标配对时照目标一边的类型判。**实参等式**：`目标在一个值位置上的实参 = 规则在那里的实参`。**化简后的样子**：5.10。
- **assumption destruction**：一条 fact 交给包之后做的全部事：第一阶段拆开，第二阶段 activation。用户看到的文字与选项名叫它 concept extraction。
- **activation list**、**activation list 里的一条**（不叫"项"）、**带标记的条**、**闸**、**快的那一步**、**item rule**：第 12 节。
- **补充的 activation**：补强实质发生之后，对新 concept 与旧 concept 的 activation list 的差补做的 activation（第 25 节）。
  "给出"在这里与 31.2 的多出的条同义：两条的命题在项上相同，这条 fact 的前提不算在内。
- **告诉搜索**（一条前提）：把它记成这次搜索里一条起作用的假设，放进 intro table（补强过、带 mask），不对它做 assumption destruction。
- **告诉内核**（一个目标）：把它交给 5.5 的内核：在解法表里查它，没有就开一项并展开；两个目标数上限数的是第一次告诉内核的目标（5.8）。
- **查找表**、**起作用的假设**、**样子**、**condition solver**、**closing**：第 6 节。
- **目标的距离**、**规则数**、**concept 距离 `d'`**、**leap**、**生效距离**、**presuppose**：5.3。
- **并列的解法**：生效距离与第一个解法相同的别的解法。

## 1. 本质

- `concept_fact` 倒着证 concept fact：按目标的 structure term 的头从 intro table 取规则，在结构位置上照字面匹配、值位置上的实参按相等比（5.10），
  把每条 concept 前提作为新目标递归地证；
  要么所有 concept 前提都闭合，要么失败。
- 规则的条件不由搜索去证：交给这次调用的 condition solver 试，试不掉的作为剩下的条件交还调用方。
- concept fact 经 assumption destruction 进 intro table：先拆开，再做 activation。
- 向前的工作由这几样做：concept 的定义（activation list）；用 `[concept_extraction]` 登记的规则；
  introduction rule about an arbitrary structure 与 user-registered entailment 的向前的那一半（第二部分）。introduction rule 由搜索倒着用。
- intro table 在 theory 层由补全保持完整（第二部分）。
- activation、导入、名字三件事各管各的：activation 不打开任何 name space；user-registered entailment 不改变短名的解析，也不引起导入。
- 每一处工作都有界：selector Simpset 与关条件的步数、一次调用与一次关条件的目标数、搜索的深度、生效距离与嵌套（`concept_fact_max_nesting_depth`）、
  assumption destruction 的计数与大小。

## 2. `concept_fact` 的语义

- 它只证 concept fact，即形如 `C t` 的目标；目标不是这个样子时算失败，不报错。
- 语义：要么闭合所有 concept 目标，要么失败；没有部分进展。
- 一条规则不论来自实例还是用户，它的每一条 concept 前提都递归地证；条件不由搜索展开（关一个条件时可以起嵌套的搜索，5.7）。
- 一个解法就是所有 concept 前提都闭合的一个方案；在这样的方案里取生效距离最小的（5.4）。
- 它从不进任何 proof method 的内部，从不用 construction rule；construction rule 只给 `concept_instance` 的 proof obligation 用。
- 造定理只照推导重放，得到 `R₁ ⟹ … ⟹ Rᵣ ⟹ C t`，条件照次序排；它从不调 simp，从不去证 `Rᵢ`；只用实例化、消去前提与等式替换（用推导里带着的等式），不做合一。
- 搜索交出一棵推导树或失败。推导里每一步把一个命题换成与它相等的命题时，都带着那条等式；定理由这些等式造出，不再跑 selector Simpset。
- 结果取决于上下文里有哪些 fact 与起作用的假设；同一个上下文里重放，结果相同。同一次搜索做两遍，结果、花费与记录相同。
- Isabelle/ML 层的调用方是可信的：contextual part 里的规则带着它出自的假设的 hyps，搜索用它之前不查这些假设是否还在上下文里。

## 3. intro table

### 3.1 两部分与 construction rule

- intro table 是 `concept_fact` 唯一搜索的表。它的 static part 是 theory 的数据，contextual part 是上下文的数据。
  intro table 里另有只给 activation 读的规则，存在 concept 名下（第一条前提是关系的规则：关系谓词名下）的键下，搜索不读这些键（31.3、31.6）。
- construction rule（谓词定义的 intro 方向，不绑名字）不在任何表里，存在 concept 的记录里（`Concept_Package.the_concept` 的 field `construction`）；
  只有 `concept_instance` 用它证新的实例，xOF 只读它的前提个数。

### 3.2 键与存法

- 键是结论的 structure term 照写出来的样子的头常量；view 的 projection 不剥掉。例：`monoid (group.monoid G)` 的键是 `group.monoid`。
- family 的各个成员各用自己的常量作键。上下文里的变量也作键。
- introduction rule about an arbitrary structure 存在它们自己的一个键下。
- 每条规则只存一次，不在祖先 concept 下另存；一条规则对一个目标适用与否、距离多少，查 `concept_entailment` 与 user-registered entailment。
- 一个键下的规则按一个固定的次序排；规则没有序号。
- 表里一条规则记着：
  - concept、定理、安全标记、位置；
  - mask：搜索用这条规则之前问它一次，问它在此刻的上下文里还能不能用；
  - 是不是用户登记的；
  - 它出自哪里：某条规则被登记，或交给包的 fact。出自交给包的 fact 的，`[concept_intro del]` 删不掉；
  - 是补全补出来的、或拆一条实例的声明补出来的规则得到的时：它走过的声明与深度记录（第二部分）；
  - `through_body` 标记（E 区文件；第二部分）。
- 表里的规则记下登记时那个 fact 的名字，没有就空着；用的时候不按命题找名字。名字给 TAT 列规则时印（作者 2026-12-13「同意，记名字」）。
  - 用户的规则与实例的规则记它的 name hint。
  - 声明 concept `C` 时登记的规则，记 `C` 的声明存下的、陈述它的那条 fact 的名字（命题相同，schematic 变量的名字不计），在声明时定下：
    parent rule 是 `C.<parent>`，view `q` 的规则是 `C.q`，跨 major chain 的 view 的 header 假设的规则是 `C.a`，
    `concept (C.q ?S)` 是 `C.q.concept`，item rule 是 `C.a` 或 `C.item_rules(i)`（第 26 节）。
    没有 fact 陈述它的没有名字：header 假设的 attribute 改了它的 fact 时。登记与向前列规则（12.1）从同一处取名字。
  - 记名字的只是规则自己的那一条（化成 selector-normalized form 之后的）。
    包补出来的规则（补全、补强、化简后的样子、拆 fact、activation 存下的、导入的副本、`rewrites` 等式证出的关于 `concept` 的规则）没有名字，
    也不记它出自的那条规则的名字（作者 2026-12-09「不必要」）。
  【声明时登记的规则记名字：Fable agent 2026-12-18 受作者委托定（`concept_entry_names_2026-12-18/decision.md`；问题由会话 TAT query 经 concept B1 提出），
  读作 2026-12-13 的决定取代了 2026-11-26 的"条目不存名字"；向作者报告，作者可推翻。已实现：`contrib/concept` 4be24ce（concept B1，作者下令）】
- 位置：用户规则记 `[concept_intro]` 关键字的位置，补强另添的规则用同一个位置；
  系统生成的规则记声明它的地方（concept 声明的名字处，或 `concept_instance` 命令里名字的位置；补全出来的记被补的那条规则的位置）；证明里放进表的 fact 没有位置。
- 命题相同的两条规则只留一条：
  - 取较强的安全标记：系统给的安全 > 用户给的安全 > 不安全。theory 合并时同样。
  - 两条都带 mask 时两条都留；contextual part 里更强的一条放在 static part 里较弱的一条旁边。
  - 一条是表里自己的规则、一条是补全补出来的：留自己的那条。两条都是补出来的：深度记录取更开的。`through_body` 标记取不带的（第二部分）。
  - 名字：留下的那条有名字就用它的，没有就用另一条的。
- mask：simp 收进来的规则的 mask 问的是 simplifier 此刻还许不许用它出自的那条前提；theory 里的规则与 Isar 的 fact 没有 mask。

### 3.3 表里有哪些规则

1. 每个实例唯一的一条定义性的 intro rule。带前提的存成前提分开的样子；实例的名字绑在 iff 上，不另绑；用户写 `rule group.sub[xOF]` 来用它。
   ambient structure 的前提只在判为推不出时出现（C 区文件）。系统给的安全。
2. parent rule 与 view `q` 的规则 `C c ⟹ D (C.q c)`：系统给的安全。
   每个 view `q` 另有一条不带前提的 `concept (C.q ?c)`，名字是 `C.q.concept`；major view 没有这一条，它沿用整个结构的 hidden field。
3. 跨 major chain 的 view 的 header 假设的规则：header 里一个合取项 `D u`，`u` 是 `\<S>` 外面套一层或几层 major chain 上的 projection 时，
   给出规则 `C ?S ⟹ D (V ?S)`，记在 projection 下。标记见 3.4。
4. item rule：activation list 里不带标记的条，在声明 concept 时登记成的规则（第 12 节；第二部分）。
   带名字的 view 上的 header 假设（如 `comm_group (X.G \<S>)`）就是这样进表的。
5. 用户的 introduction rule：`[concept_intro]` 登记的不安全，`[concept_intro!]` 登记的是用户给的安全。
   导入的副本（E 区文件）经系统的入口登记，不算用户登记的，安全标记照原规则的这两种。
6. assumption destruction 得到的 fact。证明里的在 contextual part，带着它出自的假设的 hyps；theory 层做的（登记规则、导入、声明实例）导出到 static part。
   带 schematic 变量的也进，如 `group (G ?i)`。带前提的 fact 进表当一条不安全的规则。
   前提里有、化简后的结论里没有的变量的规则（如 `?i ∈ I ⟹ group K`）照样进表。
7. simp 的 mksimps handler（feature generic_mksimps 给 simp 的钩子：simp 把一条前提做成改写规则时，按模式与优先级把它交给登记的处理函数）
   收进来的规则：只活在那次化简的上下文里，带 mask（11.2、11.4）。
8. activation 存下的规则（第 12 节）、补强得到的规则（3.6）、view 下面那个 structure term 上的 `concept u`（3.6）、补全补出来的规则（第二部分）。
   Also the rules that section 25a makes of a fact formed while a concept-fact condition stays open.
- 不在表里的：
  - destruction lemma；
  - 普通的 extraction rule 与向前用的规则：它们向前作用，作用出的 fact 才进表；
  - 每个实例存的 `x.of_concept : concept (x …) ⟹ D (x …)`；
  - family 的成员证出的蕴含 `concept (a.C ?xs) ⟹ concept (source)`：它只存在类型层，用于"view 等于 source"的等式。

### 3.4 安全标记

- 安全的意思是等价：规则的前提也由结论推得出。parent rule 与 view `q` 的规则按约定当作等价。
- `[concept_intro!]` 写在库作者确信前提由结论推得出的规则上；登记时不检查。
- 这些标记与 classical reasoner 的 `[intro!]`/`[intro]` 那张表互不相干。
- `!` 只标规则自己存下的那一条；由它补强、activation 得到的规则照下面的规矩另定。
- 跨 major chain 的 view 的 header 假设的规则，声明时沿 parent 边、只用定义给出的 entailment 判三种标记：
  - 最里面那层 view 所 presuppose 的 fact 给得出前提：系统给的安全（leap 0）；
  - 那个 fact 只连同规则的结论一起才给得出前提：与 `[concept_intro!]` 一样（leap `d'`）；
  - 其余：不安全（leap `d'+1`）。
- 带前提的存下的规则：theory 层存下的（activation 得到的、登记时得到的）在存下时这样判标记（下文叫"声明时的判断"）：
  已知合法的项是规则的 structure term 本身，与由已知合法的项沿 presuppose、实例的 destruction lemma 得到的项；已知合法的项给出它所 presuppose 的；
  实例的头另给出它的 destruction lemma；一条 concept 前提 `E' v` 由某个得到的 `E v'` 沿 parent 边到达时算给出；别的前提必须在只改它自己的变量名之下相同。
  判得过的是系统给的安全，判不过的不安全，不出声。导入的副本带 `!` 时是用户给的安全，否则不安全。证明里存下的带前提的规则一律不安全。
- 补强时另添的规则不安全；顶替原规则的保留原标记（3.6）。`rewrites` 等式登记的关于 `concept` 的规则（3.6 末条）不安全。
- 带前提的 fact、view 下面那个 structure term 上的带前提的 `concept u` 都不安全。
- 补全补出来的规则：没有添前提时沿用被补的那条规则的标记；添了前提时照声明时的判断另定，但不安全的规则补出来的仍不安全。

### 3.5 登记规则与登记时的 activation

- `[concept_intro]` 与 `[concept_intro!]` 走同一条路、同一个拒绝的检查。
- 搜索依赖的形状规矩（各句文案与细则在第二部分）：
  - 结论必须是 concept fact。
  - 结论的 structure term 不得是变量，除非某个前提是同一个变量上的 concept fact，或所有 concept 前提都写在这个变量的 view 上（`ringI` 那种形状；第 29 节）。
    这样的规则就是 introduction rule about an arbitrary structure；它倒着用时与普通的 introduction rule 一样匹配，另有几处不同（第二部分）：
    只在 theory 里收；登记时不拆它的结论；`concept_instance` 的 stage one 只认写了 `!`、concept 距离是 0 的（7.4）。
  - structure term 的头是 schematic 变量（如 `P ?x ⟹ grp (?F ?x)`）的拒绝；头是固定变量的可以。
  - 在 major chain 上的 projection 下面是作用在项上的 schematic 变量的拒绝。
  - 每条前提整条要能写成一个 HOL 公式，登记时查；写不成的拒绝，`[concept_extraction]` 同此：`PROP P`，里层有它的（`(⋀x. PROP P ⟹ group (f x)) ⟹ …`），
    类型 `prop` 上的 `A ≡ B`。能写成 `x = y` 的 `x ≡ y` 照收。留给用户的条件要合成 HOL 公式（5.4），所以这样的前提关不掉时没有东西可以交回。
    （作者 2026-12-20 14:25:12 UTC：「建议登记时就拒绝这种规则」；文案在第 28 节。已实现，`contrib/concept` b4221e1。）
    代价：目标里有 `PROP P` 时也不能用这样的规则证。
    交给 assumption destruction 的 fact（`[extract_concepts]`、钩子、目标的前提）有这样的前提时不报错，也不当作规则，证明里与 theory 里都如此；
    结论的 structure term 是裸的 schematic 变量（`cyc ?G ⟹ comm_group ?G`）或头是作用在项上的 schematic 变量（`grp (?F ?x)`）的 fact 同样如此。
    裸变量的那一种说的是任意结构：没有哪个结构可拆、可做 activation，它只能当规则用，而关于任意结构的规则只由 `[concept_intro]`、`[concept_extraction]`
    在 theory 里登记（第 29、30 节）；交 fact 不代做这种登记，表也不收 schematic 变量的键（第 26 节）。
    对同一条 fact 写 `[concept_intro]`，用户由此看到该怎么办：有这样的前提的、头是作用在项上的 schematic 变量的，照样拒绝；
    结论是裸变量的，在证明里拒绝（第 29 节证明里的那一句），在 theory 里形状合第 29、30 节的收下、登记成规则，其余的照第 28 节的句子拒绝。
    代价：证明里的局部 fact `⋀G. cyc G ⟹ comm_group G`（假设的、`have` 证出的、目标的前提）包不用；补救：在 theory 里证成引理并标 `[concept_intro]`，或按名字用。
    【裸变量的那一种：Fable agent 2026-12-22 定（concept B1 起的校读提出：原句"照样拒绝"对它在 theory 里不成立）；作者 2026-12-22 15:45:06 UTC「1. 准」准许写入。】
    用户写的 `[extract_concepts]` 因上面三种情形什么都没做时印一条 warning，theory 里与证明里一样；钩子、目标的前提、Minilang 交来的（INDEX 5.5，标着不是用户写的）不出声，
    碰到循环与上限的 warning 照印。按定理原样判，不靠 `leaf_of`：theory 里定理先被固定，跳过发生在往表里放的时候。文案在第 28 节。
    【作者 2026-12-22 15:22:22 UTC「赞同，建议还是要报警的啊这里」；`PROP P` 那句文案作者 15:54:40 UTC「批准」；结论的那两句 Fable agent 受作者委托定（15:45:06「2. 让 the Fable 自决」）。】
    【theory 里的那一半：Fable agent 2026-12-22 定（对 b4221e1、9f5b980、006d886 的代码评审引出）；作者 2026-12-22 15:13:21 UTC 在会话 concept B1「2. 可以」准许写入。测试 `contrib/concept` 6b26991。】
    - 在哪些施加上印：在写的地方说一次（D 区文件 11.4、11.5；第 35 节那句 warning 同此）。
      - theory：施加在看得见的 theory 上时印；第 28 节的第二句"Please declare …"只在这里接。
      - 不在一层上、调用方自己的施加：看得见、并且是证明的体或层数大于 0 时印，写它的那条命令一次：
        `have`、`note`、`using`、`assume`、lemma 的 `assumes`、`simp add:`、Eisbach method 用到时，各一行。
      - `simp add:` 先读的几次是试算，不印。
      - 层数为 0 的陈述的模式（读 locale、class 声明里 L 的 `assumes` 时）不印，由 L 的层上那一行说。
      - locale、class 里写的（`lemma (in L)`、L 里的 `declare`、L 的 `assumes`、L 里的 `unbundle`）：跟在第 35 节那句 warning 之后印一行，按那一层上下文里的定理判；
        之后 `interpretation`、`global_interpretation`、`sublocale`、`interpret`、`subclass`、locale 与 class 的 import 时不印（D 区文件 11.5 不出声的后果）：做这些的人没写这个 attribute。
      - bundle：定义时不印；bundle 带进来的每次一行（`include`、`including`、`lemma includes b`、`context includes b`）；`unbundle` 进 theory 时是看得见的 theory 上的施加，照上面 theory 那条。
      - 包在看不见的上下文里的重放（导入的副本）不印。
      - `use_concept` 算用户写的，印一次：它按定义就是 `have … [extract_concepts]` 再加导入（E 区第 9 节）。`use_concept "⋀K. cgrp K"` 印一行。
      - `have "cgrp K"` 里没固定的 `K` 是自由变量，不印。
      - 接受的重复：L 在 theory 里已有 interpretation 时，往 L 里加一条这样的引理（`[extract_concepts]` 什么都没做的），每个已有的 interpretation 在看得见的 theory 上多印一行；class 总有一个。
      - `locale … opening b` 印两次、`class … opening b` 印四次，与第 35 节那句 warning 相同。
      - 交互模式下 `show foo [extract_concepts]` 在 `show` 处与证明末尾各印一次，批构建里一次。
      - 接受的缺口：locale 里嵌套的块中，块固定的变量或假设到 locale 存下的那份定理里才成为 schematic 变量或前提的 lemma，只得到第 35 节那句 warning；
        theory 层的 `thm foo [extract_concepts]` 不印，证明里的印。
      【Fable agent 2026-12-23 受作者委托定，全文 `concept_B1_mepo_2026-12-20/fable_warning_scope_2026-12-23.md`（作者 06:42:43 UTC 在会话 concept B1「交给 Fable 决策」）。
      `simp add:` 印一次、bundle 定义时不印、`have "cgrp K"` 不印、`use_concept "⋀K. cgrp K"` 印一行由 concept B1 实测；
      决定第 2 问的例子 `use_concept "group K"`（`K` 没固定）在证明里得到自由变量、不印，所以换了例子。写入：作者 2026-12-23 07:03:09 UTC「准许提交」。】
  - 此外前提的形状不限、登记时不查；搜索的上限让它停下。
  - 结论写在 view 上的规则可以登记（`… ⟹ monoid (group.monoid ?G)`）。
    用户规则 `Q ?G ⟹ comm_monoid (group.monoid ?G)` 给出 `comm_monoid (group.monoid G)`，不给出 `concept G`。
- 进表时拆结论、做 activation 的路：实例声明时；`[concept_intro]` 登记时；导入的副本进表时；concept 声明时登记 parent rule 与 view `q` 的规则时；
  存实例的声明补出来的规则里用了 `rewrites` 等式的那一步、与向前用的规则的产物时（32.4）。规则带不带 concept 前提都拆、都做。
- 不拆结论的：introduction rule about an arbitrary structure 登记时；item rule（只登记规则本身）；concept 的声明补出来的规则（32.4）；
  实例的源等式与 selector 的值补出来的规则（32.4、33.1）；
  introduction rule about an arbitrary structure 与 user-registered entailment 存下的多出的条（31.2）。
- 登记时只把规则自己的结论拆一次、做一次 activation；没有哪一步把这条规则再用到别的 fact 上。
- activation 存下的规则带着原规则的前提：不带前提的是 fact；带前提的不起名字，theory 层存下的标记由声明时的判断给出（结论的头是用户函数时不安全），
  证明里存下的不安全（3.4）。
- 实例声明时 activation 存下的规则不起名字，留在 static part 里；证明里的也不起名字。
- 一条规则对于 concept `C` 若只带一条 concept 前提，它不进 activation list，照样留在表里；activation list 只收 concept 的定义给出的。
- introduction rule about an arbitrary structure 与 user-registered entailment：用 `[concept_intro]` 还是 `[concept_extraction]` 登记都做同一件事，倒着用之外另有向前的那一半与晚声明时的补全（第二部分）。

### 3.6 补强与 view 下面的 structure term

- 补强：一条规则 `C (V u)` 进表（`V` 是零层或几层 major chain 上的 projection），`u` 是声明为 `D` 的实例的 structure term、而 `C (V u)` 沿 parent 边给不出 `D u` 时，添一条 `D u`。
  若 `D u` 沿 parent 边（只用定义给出的 entailment）给出 `C (V u)`，新规则顶替原规则并保留原标记；否则两条都留，新的不安全。
  例：`[concept_intro!] P ?H ⟹ monoid (group.monoid (G.sub ?H))` 进表时成为 `P ?H ⟹ group (G.sub ?H)`，仍标 `!`。
- 每一次往表里写都做补强：登记规则、拆 fact、activation、导入的副本、补全补出来的规则。补强出的规则不起名字。
- 补强在进表之前做，交来的 fact、规则或实例给出的 fact、activation 存下的条都一样：规则在表里代它的那一条上取（它自己，或顶替它的那一条），
  被拦下的工作也记在那一条上（13.3，`contrib/concept` 11c2f25）。
  activation 存下的条旁边另存的 `concept u` 与交来的 fact 旁边的一样，进表就取向前作用的规则，这一批照样数、可能被上限拦下
  （13.2、31.5；OS12B，`CONCEPT_STORED_BASE_FACT_PLAN.md`，`contrib/concept` 391f6e0）。
- 一条规则的 structure term 是 `V u`（`V` 是非空的一串 major chain 上的 projection），`u` 不是实例的 structure term 时，另存 `concept u`，带着这条规则的前提；
  带前提时不安全，不带前提时保留原规则的标记；原规则照留。
  `u` 的头是 schematic 变量或 view `q` 的 projection 时不存。这条 `concept u` 不是 activation list 里的一条，不引起补充的 activation。
- `rewrites` 等式登记的关于 `concept` 的规则：等式 `A ⟹ V u = r`（`V` 是非空的一串 major chain 上的 projection）在补全之后另给表登记
  `A ⟹ concept r ⟹ concept (V u)`（由等式代回去证出；`≡` 的等式先化成 `=`），使被这条等式改写的 fact 仍推得出 view 底下那个结构的 concept。
  它化成 selector-normalized form 之后是 `A ⟹ concept r' ⟹ concept u`，在 `u` 的头的键下；`u` 由声明成 `D` 的实例做成时，补强给出 `D u`。
  - 只登记在 theory 上，与把 `rewrites` 放进 selector Simpset 是同一次调用；块的层上不再做什么。
    不安全，不起名字，位置是实例的声明处；实例在 concept 里时带 `through_body` 标记。
  - 走 3.5 的"实例声明时"那条路：结论拆一次，连同 activation，在它的前提之下，受 `concept_extraction_limit` 管。
  - 不登记的几种：`V` 是空的；`u` 是变量或头上是变量（写在 `rewrites` 里的这种等式 C 区的检查已经拒绝；用 `[concept_import_simp]` 加的与 ML 走得到，33.6）；`u` 的头是 view `q` 的 projection；
    `u` 的 hidden field 照字面是 `True`；有一条 concept 前提说的是 view 底下的 `u`；
    有一条 concept 前提带着结论与条件里都没有的变量（8.1：只出现在 concept 前提里的变量留着 schematic）；
    有一条前提写不成 HOL 公式（3.5），不报错，等式照常放进 selector Simpset。
  - 【Fable agent 2026-12-15 受作者委托定（作者 04:23:33 UTC「这些问题全部交给 Fable agent；Fable agent 认为需要我介入时再交给我」），
    全文 `concept_C_core/conflict_strengthening_2026-12-15/DECISIONS.md` 第 1 问；已实现，`contrib/concept` 93cc4a0、bb3d3bc。代价见文末。】
- 实例的 instance context 假设 `concept (\<S>.sub H)`，所以导出的 lemma 带 `concept (group.sub ?S ?H)`；destruction lemma 的前提是 `concept (实例的 structure term)`。

### 3.7 `concept_entailment` 与 user-registered entailment

- `concept_entailment` 只收同一个 structure term 上的 entailment：refinement 到它的 major parent；header 里同一类型的 `D \<S>` 假设；每个 concept 到谓词 `concept`。
- 它按类型分成小块，每块是一个拥有类型的 concept 与它的 refinement。
  每行记一个距离：沿 `concept_entailment` 的边（refinement 到 major parent、header 里同一类型的 `D \<S>` 假设）走的最少步数，每条边 1。
- 到谓词 `concept` 的 entailment：只有拥有类型的 concept 走直接的一步（一层）；refinement 经它的块走最短的路。
- 每行记距离与沿最短路的 entailment 定理；声明时由父辈的表算一次，菱形取较小的距离，距离相同按固定次序取；以后不更新。
- 结论 concept 为 `N` 的规则用在 concept 为 `C` 的目标上，当且仅当 `N = C`（距离 0）或 `N` entail `C`。
- user-registered entailment 另存，只在 theory 里收；它保持传递闭合（合并 theory 时重新闭合），允许成环；存在哪里见第 30 节。
- 搜索在匹配与 concept 距离、前提保持距离、匹配时消前提（第 26 节）三处读 user-registered entailment；声明时判标记只读定义给出的。
- `xOF` 与 `of_concept` 随 user-registered entailment 走。
- activation 经 user-registered entailment 传导，在每一处 activation 都如此（第二部分）。
- 导入不随 user-registered entailment 走；短名的解析不随它变。

## 4. selector-normalized form 与步数上限

- selector-normalized form 的算法：β-η，一次有界的 selector Simpset 运行，再 β-η。
- 谓词 `concept` 的目标：β-η，剥掉头上的 major chain 上的 projection，selector Simpset，β-η，再剥（用 `concept (V t) ≡ concept t`）。
  谓词 `concept` 的目标照写出来的样子取在剥 projection 之前。
- 只有一个函数算 selector-normalized form。selector-normalized form 是封起来的抽象类型（`Form`）；每一步测试、比较、存放 concept fact 都拿这个抽象值，所以跳过算 selector-normalized form 的那一步编译不过。
  键不封：它从写出来的 structure term 上取（`key_of`），因为目标照写出来的样子查表、匹配（5.1、5.2）。
  结构位置上的比较都用 selector-normalized form；值位置上的实参另有几种比法，selector-normalized form 是其中一种（5.10）。
- selector-normalized form 保证是 β-η 范式；登记的定理先 β-η 规范化。
- 化成 selector-normalized form 的地方：规则进表时（连同它的前提）；交给用户的条件；目标不先化，取它的 β-η 范式、照写出来的样子查表，selector-normalized form 是搜索里的一步（5.2）。
- selector Simpset 的一次运行以步数为界，不以时间为界：用户选项 `concept_selector_simp_step_limit`，默认 150。
- 一步是项真的改变一次：一条规则的实例真的用上，或一条改变了项的 congruence rule 或 congproc；一个 simproc 的结果算 1 步，不加权；
  没有改变项的尝试、运行的开始、β 步不算。
- 计数：嵌套的 simproc 里的步也算；一次 selector 运行嵌在另一个有上限的单位里时，"超出"一直传到最外层的单位，只有最外层停下。
  有自己上限的一次关条件只记在自己的上限上（6.6）。
- 到上限的一次运行交回它的输入，从不交回半个结果；那一项或那一条就照写出来的样子用。所以表里可以有没化完的规则，后面的代码不得假设化完了。
- 类型层的固定规则改写（展开定义、projection）不计步，不受任何上限管，但一定结束。
- selector Simpset 的每次运行与每次关条件都把 simplifier 的 `simp_loop_detection` 设为 "skip"，不管调用方的上下文怎么设
  （`put_selector_simpset`、`put_closing_simpset`；`contrib/concept` e36eca3）。
- 到步数上限时不出 warning；开着 `concept_fact_trace` 时，每次到上限的运行印一行（第 15 节）。`[[concept_fact "P"]]` 的报错从不提步数上限。
- 运行之内不固定 `simp_depth_limit`。
- 在用户的 simp 里嵌套的 selector Simpset 化简带着外层的前提；所有用处走类型层同一族有界的入口。这个入口不带外层的 simp 深度。
- selector simproc 从不调搜索；它交回带 `concept _` 条件的等式，条件由用户 simp 里的 solver `concept_fact` 或 selector Simpset 里的 solver `concept_condition` 去证。
  - selector Simpset 里，不带 schematic 变量的条件 `concept t` 由它的 subgoaler 处理：simplifier 手边有一条前提正是它就用那条前提证掉，
    否则照原样交给 solver，不先用 selector Simpset 改写；`simp_depth_limit` 不管这种条件（类型层文件 8.1；`contrib/concept` 09ca180）。

## 5. 搜索

### 5.1 取规则与匹配

- 取规则：目标的键下的规则，加上 introduction rule about an arbitrary structure 的那个键下的；按 mask 筛；
  concept 一侧按 `concept_entailment` 与 user-registered entailment 筛。一条前提与目标本身相同的规则不用。
- 目标的键下的规则按定理的次序一条一条取、一条一条造步；造出一条能当场关掉目标的步就停，键里后面的规则不再读、不再造步，
  交回的与整键造步后只留第一条这样的步时相同（索引见 38.2 第 4 步）。
  停下的那条规则自己的各步照造、照记目标数；它后面的规则不再匹配、不造步，也不记进目标数，所以原来撞到目标上限的调用现在可能走得更远（第 39 节第 33 项）。
- 例外：被 trace 的搜索（15.2）里，照字面匹配的那一遍整键照读，每条规则都匹配，对不上的印原因；停下的那条规则后面的规则只到匹配为止，不造步、不记目标数。
  经值位置的那一步（5.10）开不开 trace 读的都一样。所以结果与目标数同不开 trace 时一样。
- 匹配在结构位置上只照字面：结论为 `N s` 的规则用在 `C t` 上，当且仅当 `s` 在结构位置上照字面对上 `t`（只实例化规则的变量），
  每个值位置上的实参相等（5.10 的几种比法之一成立），并且 `N` 是 `C` 或 `N` entail `C`。
  `s` 整个照字面对上 `t` 是其中最常见的一种，它先试，不经值位置的那一步。
- 匹配时消前提：匹配一条规则时，恰好是 `C' t'`、不带变量的 concept 前提，若一条不带前提、mask 成立的表里的 fact 沿 parent 边（照搜索的走法，3.7）给出它，
  就当场关掉，不提成目标；它只是优化，关掉它不改变能证出什么（细则在第 26 节）。
- 在结构位置上，搜索从不经等式把规则接到目标上：不沿实例的 source 走，不倒着读"view 等于 source"。值位置上的实参照 5.10 比。
- 同一类型的两个名字（`sub.comm_monoid G H` 与 `sub.monoid G H`）对搜索是两个不同的结构；要接起来，用户按名字取那条等式，或写一条 `[concept_intro]` 规则。
- 字面匹配不丢东西所依靠的不变式（现在只为结构位置上的部分所需；改写只落在值位置上时由 5.10 的比法接上）：
  selector-normalized form 的一步在一个系统蕴含留成 schematic 的位置上面改写一个常量时，那个位置上的实例在填进它的项进表时就照 selector-normalized form 存下。
  系统蕴含指系统自己登记的蕴含：`concept_entailment` 里的 entailment、view 的规则与 `concept (C.q ?c)`、跨 major chain 的 view 的 header 假设的规则、
  实例自己的规则、系统存下的带变量的规则。保持它的是：activation 存下 selector-normalized form 与规则结论不同的带标记的条（12.3"存"）、view 下面的 `concept u`（3.6）、补全（第二部分），
  以及 `rewrites` 等式登记的关于 `concept` 的规则（3.6 末条）：它管的是系统唯一一条不存成规则的蕴含 `concept (V t) ≡ concept t`，
  由"放进 selector Simpset 与登记规则是同一次调用"保证；例外是 3.6 列的不登记的几种。
  另一个例外：用 `[concept_import_simp]` 加进来的规则，补全不代值（33.6），所以系统蕴含留成 schematic 的那些位置上不变式对它不成立；丢的在 32.9。
- header 的 `where` 给出的、由 projection 的定义式读出的等式（如 `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`）进 selector Simpset 与 simp，
  所以被 simp 化简过的目标照字面对不上写在 `group.monoid ?G` 上的规则。补全把这样的规则与这种等式合起来的结果存下，目标就对得上（第二部分）。

### 5.2 照写出来的样子查表，与 selector-normalized form 的那一步

【2026-12-30 已定、尚未实现（concept B1，方案 `concept_B1_mepo_2026-12-20/s1_by_step_plan/PLAN_2026-12-30.md`）：12 月 1 日的决定保留，
目标先照写法查规则、再按化简后的写法查（作者 2026-12-30 在 concept B1 会话，B1 转述）；12 月 2 日与 12 月 25 日 D1 在一次搜索里收窄到目标自身的那一步
（`concept_B1_mepo_2026-12-20/leads_back_decision/DECISION_2026-12-30.md`）。代码落地前这一节写的是现在的代码；新文字由 concept B1 随提交交来】

- 交给搜索的目标先取到 β 与 η：搜的是它的 β-η 范式。本文件里"照写出来的样子"都指这个范式；目标写在哪个 projection、哪个实例上不变。
  顶层目标之下的每个目标本来就是 β-η 范式。搜到的证明经两者的等式多一步证出原样交来的目标；这一步在内核之外：不告诉内核任何目标，
  不计入任何上限，缓存里也不记它（`contrib/concept` cd413f6）。
  【作者在 concept B1 会话（B1 转述）2026-12-27「批准把"目标里写 λx. f x 和写 f 算同一个目标"这一项提交并推送」；设计交 B1「ok 这个交给你自决」；
  内容出自 `concept_B1_mepo_2026-12-20/eta_final/REPORT2_2026-12-27.md` 第 6 节】
- 目标照写出来的样子作键、匹配。它的 selector-normalized form 与写法不同时，多一步：一个系统步，leap 0，唯一的前提是 selector-normalized form 目标。所以每个写出来的目标都通向同一个 selector-normalized form 目标。
- 这一步是由等式 `W ≡ F` 惰性造出的规则 `F ⟹ W`；前提保持距离；它是内核里的一步，所以深度上限早一步到；它排在表里的规则给出的各步之后。
- 字面的一步与经 selector-normalized form 目标的一路可能都在生效距离 0 上，两者用"或"合起来。
- 每个目标带着自己的命题与一位"是不是 selector-normalized form 目标"。selector-normalized form 在目标被告诉内核时算一次；selector-normalized form 目标不再化。
- 解法表的键：假设 ⟹ 目标自己的命题，加"必须不留条件地解出"与"只经 selector-normalized form 试"两位。
  selector-normalized form 目标与写出来的目标站在同样的假设之下，继承它"必须不留条件"的那一位。
- 算一个目标的 selector-normalized form 时，selector Simpset 的一条改写可能带 `concept _` 条件，由一次嵌套的搜索去证（第 4 节）。
  这次嵌套的搜索放弃时，selector-normalized form 目标不告诉内核：放弃是因为碰上这条分支上正在解的某个目标时，这条分支挂在那个目标上等它；否则丢掉这条路。
- 一次搜索之内按 selector-normalized form 认目标：一个写出来的目标，它连同假设的 selector-normalized form 等于这条分支上一个正在解的目标的 selector-normalized form 时，只经 selector-normalized form 试，它自己的规则不试；
  比较时不看"不留条件"那一位。"正在解"只指这条分支上的祖先。目标回到自己（键相同）是内核本来的情形。
  搜索的顶层目标在它还没解出时，在这次搜索的每一条分支上都算正在解（`contrib/concept` 4d34df6）。
  代码里只有一处为此变了：做一个目标的各步的地方，当时的处境里有这个目标与还没解出的顶层目标（在那之前只有这个目标，没有它的祖先）；
  分支接手一个目标的地方，顶层目标没解出时本来就在正在解的目标里；给用户读条件的地方，顶层目标已经解出，没有正在解的。
  【作者在 concept B1 会话（B1 转述）2026-12-25 09:14:53 UTC「1. 批准」，答的是"批准 D1（第 1 节的那句规则）吗？"，那句规则就是上面第一句；
  规则出自一个 Fable agent 的决定 `concept_B1_mepo_2026-12-20/simp_search/fable_decision2_2026-12-24.md` 第 3 节】
- 写明的限制：一条从已经是 selector-normalized form 的目标引回它的另一种写法的规则不起作用，因为它的前提只经 selector-normalized form 试。
- 跨嵌套的搜索仍按 selector-normalized form 认：每一层记着它正在解的各目标的 selector-normalized form；外面正在解 selector-normalized form 相同的另一种写法时，嵌套的搜索丢掉这个写出来的目标。
  缓存（第 37 节）的键仍是交给搜索的命题，取它的 β-η 范式（cd413f6）。【待定：selector-normalized form 不带当时成立的假设算；带条件的目标在每一组假设下重解。"只凭 selector-normalized form 认"那一半已定，见下一条】
- 防递归：认目标的办法换掉。已定，还没有实现（次序与门槛在 38.1）。上面两条说的"selector-normalized form 等于"是今天的做法：
  solver 或一次关条件固定了变量之后，用 `aconv` 比 selector-normalized form。所以一个带着调用里面固定的变量的目标，在自己里面、又新固定了一个变量的地方被问时，
  每一层都是新的 selector-normalized form，认不出来。
  - 量到的地方（`concept_B4_recursion_2026-12-25/facts/report_facts_2026-12-25.md` Q2、Q3，`proto/report_proto_part1_2026-12-25.md` 第 3、7、8 节）：
    - 造出来的小世界（一条 rewrite rule 的 concept 条件带着左边定不下的变量）：今天的代码一直套到深度上限，101 个目标、102 次搜索；换了比较之后 2 个。
    - 移植的库里，靠新变量往下套只在待定第 12 项放宽之后出现（`module.thy` 64：套 7 层，3 次关条件到上限，3142 个目标；换了比较之后 697 个）。
      今天的第 12 项规矩在第一次剪掉时就结束那次关条件；今天套在里面的调用用的是外面那次固定的变量（只套一层），`aconv` 认得出。
    - 库里问的不是 `group.subgroup_mem` 自己的 concept 前提，而是左边是 `… ∈ ?H` 的那些副本（`semigroup.closed`、`group.inv_closed`、`monoid.one_closed`、
      `module.scale_closed`），在 simp 改写那条 lemma 开着的前提 `?x ∈ ?H` 的地方用上。带方向检查的导入上，量过的运行里没有一次 solver 调用带 schematic 变量。
  - 怎样认一个目标：照用户会拿到的那个子目标认，就是 6.1 给一个条件的样子 `⋀vs. H₁ ⟹ … ⟹ Hₙ ⟹ G`。
    - `G` 是目标：跨嵌套的搜索比的地方是它的 selector-normalized form，解法表的键里是它自己的命题，都与今天相同。
    - `H₁ … Hₙ` 是它那里成立的假设（6.1）：它的搜索开始处成立的前提、simplifier 在那里假设的、从顶层目标一路上各外层的假设。
    - `vs` 是 `G` 与各 `H` 里在这次调用里面固定的变量：打开的前提的参数；solver 或一次关条件为 schematic 变量固定的变量；
      关条件的 simplifier 或 solver 的子目标的 focus 固定的参数；规则留下的变量（不论下标）。同样方式固定或留下的类型变量是这个子目标的 schematic 类型变量。
    - 用户的变量是它的常量：交给这次调用最外层搜索的子目标里自由的、或上下文里固定的变量。它们在最外层搜索开始处、调用还没有固定任何东西时记下。
    - 所以包自己起的名字都不进比较，全是约束变量。
  - 两个关系：
    1. 同一个目标：两个子目标相等，只差约束变量的名字。
    2. 至少一样一般：目标 T 的子目标当规则用，一步证出目标 U 的子目标。也就是以 T 的 `vs` 为 pattern 的变量做 pattern matching：
       给它们的项使 T 的结论成为 U 的结论，并且在这些项之下 T 的每条假设都是 U 的一条假设。同一个目标也算至少一样一般。
  - pattern 的变量与假设：被告诉的目标里凡是调用里面固定的变量都是 pattern 的变量（参数、为 schematic 变量固定的、规则留下的都算），用户的变量一个都不是。
    说到这种变量的成立的假设不妨碍它取项，但取了之后这条假设照着改写的样子必须仍是一条成立的假设；项没有改动的假设不提要求。
    【作者约 08:08 UTC「这个我想我可以交给你和 Fable agents 去决策」；Fable agent 定，B4 约 08:41 报给作者，作者没有异议】
  - 各处用哪个关系：

    | 用处 | 关系 | 同谁比 |
    |---|---|---|
    | 表的键：一次搜索的解法表与 selector-normalized form 的编号；搜索的缓存；premise state；关条件的备忘 | 同一个目标 | — |
    | 一次搜索之内被告诉的目标 | 至少一样一般 | 这条分支上每个正在解、还没有解出的目标（没解出的顶层目标是其中之一），照那个目标自己的样子、带它自己的假设 |
    | 套在别的搜索里面的搜索告诉的目标 | 至少一样一般 | 外面各层正在解的每个 selector-normalized form，照它放到这个目标被告诉的地方的样子：在那里成立的假设之下 |

    第三行是今天的规矩（上一条，第 16 节第 2 项）把"同一个 selector-normalized form"放宽成"至少一样一般的 selector-normalized form"；除了每层今天记着的 selector-normalized form，不向外层要别的。
    方向是：里面问的目标不能与外面正在解的目标一样一般或更一般；更一般的目标一证出，外面那个当即得到，所以剪掉它不比剪掉相同的目标多丢什么。
  - 命中之后照今天的办法：
    1. 套在里面的搜索告诉的目标，至少与外面某层正在解的目标一样一般时，带着那些层的标记放到一边，与今天 selector-normalized form 相同的目标一样；
       搜索照今天这样结束（有不留条件的解就交回；否则带着标记放弃）。严格更一般的目标与相同的目标同样对待。
    2. 缓存：一条记录的账里有 selector-normalized form 在取用处会被放到一边时，不给也不记，用的是同一个比较（37.1）。
    3. 算目标的 selector-normalized form 或值实参途中的放弃：照今天（分支挂在它自己被点名的最里面那个目标上等，或这个目标不告诉内核）。
    4. 一次搜索之内：与表里一个目标是同一个目标的，就是那个目标，一个键，内核本来的情形（5.5）。
       被告诉的目标至少与这条分支上一个没解出的正在解的目标一样一般、又不是同一个时，不在这条分支上告诉：这条分支丢掉，
       同"目标告诉不了"的分支一样；不出标记、不放弃（没有外面的搜索牵涉其中）。不能等：正在解的那个解出来也解不了更一般的这个。
    5. 不动：`has_applicable_rule`（`concept_instance` 的 stage one）与别的不带假设比 selector-normalized form 的地方。
    关条件途中的放弃见 6.1。
  - 结构项变大不做专门的探测（5.8）。
  - 【作者 2026-12-25 UTC：04:33:50（经 E2 转给 B4）「很好，我认为防 condition solving 递归的机制也是要有的，例如 `concept (subgroup carrier)` 求解时递归再入
    condition solving 不能是相同的 goal，或者是其他更好的能够探测到 structure 递归扩大的机制。这个任务交给 B4 去做，请跟它通讯」；
    在 B4 会话（B4 转述）：「aconv 太蠢了，严厉批评！run a Fable agent 查一下还有没有类似这样蠢的行为」；「我认为 the nested layers 不能比 the initial problems 更一般对吗？」；
    约 08:06「"只差改名" 这个很蠢，为何不直接用 pattern match，用了以后就是 "不能更一般" 对吗？」；
    约 08:50 对"同一个认目标的办法也用在一次搜索之内和表的键上；命中之后照今天的办法放到一边；structure 变大不做专门的探测，由上限兜底"答「Fable 的其余几项决定我无异议」。
    条文照一个 Fable agent 的决定 `concept_B4_recursion_2026-12-25/fable_decision_2026-12-25.md` 2.1、3.1、第 4 节。】
- 每个被告诉的目标都计数，所以 selector-normalized form 与写法不同的目标数两个。同样的假设与同样的位之下，selector-normalized form 目标是一个键。
  可以留条件的目标每个距离进一次，一旦不留条件地解出，各距离都复用；必须不留条件地解出的目标各距离合起来只进一次（5.5；`contrib/concept` c3f3ea1）。
- 对 selector-normalized form 再算一次，得到的是它自己；例外是搜索决定的带条件的 `concept _` 改写，那时这个键第一次被告诉时的结果为准。
  So is the fact with an open condition in front (section 25a): a goal from simp comes rewritten by every equation whose condition holds where the goal is asked.
- 照写出来的样子查表补得回的，是写在 view 或实例的 structure term 上的目标：
  proof method、attribute、`of_concept` 与由规则前提造出的子目标都照写出来的样子交目标。
  它补不回一开始就已化成 selector-normalized form 的目标（simp 与 auto 交来的都是，只差 η：移植的库里有的交来时是 η 展开的），所以 activation 时存下 selector-normalized form 与 view 下面的 `concept u` 仍然需要。
- 不为把 simp 里的目标照写出来的样子交给搜索而加 congruence simproc。

### 5.3 距离

- **presuppose**：一个 structure term `t` presuppose 一条 concept fact `F`，意思是在证关于 `t` 的目标时，`F` 算目标本来就带着的要求，不算规则添的。
  沿头上的 view 一层一层读：每个 view `C.q w`（带名字的 view 也算）presuppose `C w`；最底下的实例的 structure term presuppose 它所声明的 concept 的 fact；
  再加上这些沿 parent 边给出的；别的头什么都不 presuppose。
- **concept 距离 `d'`**：只数目标的项没有 presuppose 的那几层。`d'` 是从 `N` 到 `C`、或到 `t` 在自己身上 presuppose 并给出 `C` 的某个 concept 的最少 entailment 步数；
  不给出 `C` 的那些 presuppose 的 concept 从不作终点。所以 parent rule 与 view `q` 的规则距离是 0。步数取 3.7 的行里记的距离。
  【待定：concept 距离怎样数得更根本；在不成树的块上现在的数法有已知的局限】
- **leap** 只看标记：系统给的安全为 0；用户给的安全（`[concept_intro!]`，与标得与 `[concept_intro!]` 一样的跨 major chain 的 view 的 header 假设的规则）为 `d'`；
  不安全为 `d'+1`（`[concept_intro]`、判为不安全的跨 major chain 的 view 的 header 假设的规则、判不过的 activation 存下的规则）；
  view 下面的带前提的 `concept u` 总是 1。到 selector-normalized form 目标的那一步是 0。
- 带前提的 fact 上有 item rule 的条：被快的那一步或闸跳过的、化成 selector-normalized form 后没被改写的都不存，只经 item rule 到达；
  经它到达时，生效的 leap 是 item rule 那一步与 fact 那一步各自的 leap 之和（不带前提的 fact 那一步 leap 0，和不变）。
  这是 item rule 那一步自己不留条件时的数；带别的前提的 item rule（第 27 节）留下它的 `Q` 时，那一步照下面"生效距离"一条自己另加一次。
  被改写的条怎样存、例子，在第 26 节。
- **一步**：规则 R 用在距离 d、规则数 n 的目标上，每条 concept 前提成为距离 `d + leap`、规则数 `n+1` 的新目标。
  例外：目标连同它的项所 presuppose 的，沿 parent 边给出一条前提时，这条前提保持距离 d。
- **生效距离**：一个带条件的步（条件在试过之后还有剩下）给生效距离加一次 `d + leap`，不论它有几条条件；不带条件的步不加。不带任何条件的方案的距离是 0。
- 方案的距离就是生效距离，一个数，小者胜；不按不安全规则的个数分档，没有惩罚常数。
- 规则数只用于深度上限。
- selector-normalized form 目标所 presuppose 的从它自己的项算；写法所 presuppose 的、selector-normalized form 没有的，不带过去（只影响排序）。

### 5.4 交回哪些方案

- 不带条件的方案总在最前；有了不带条件的解，就提前截止。
- 取所有生效距离最小的方案，每个目标一个"或"（不乘开），然后整理：去掉 `True` 与重复；`A ∨ (A ∧ B)` 成 `A`；各支共有的合取项提到外面；
  被外面一个"或"蕴含的"或"去掉（那一个"或"的每一支都含有这一个的某一支；只比两个"或"的各支）。距离 0 时也取"或"。
  在 `concept_fact_max_solution_number` 之下装进结果的解法可以与不做这一步时不同（都是用户少证）；这一点与"结果不随前提的次序变"都是量出来的，没有证明。
- 方案内部的子目标同样记下并列的解法。
- 一个并列的解法，它要的条件包含某个已收下的解法要的条件时，不记。
  一个并列的解法在"或"与外层之外要的条件，包含同一目标某个只留这种条件的已收下的解法的全部条件时，结果说的东西不变：它照样收下，但不重算整个结果；
  交出的条件、个数与推导取自上一次重算，所以这样收下的解法不出现在交给用户的结果里。
- 整理条件时，在搜索关掉能关的条件之后，一个"或"里多余的分支去掉（`tidy` 里的 `without_redundant`；`contrib/concept` ca3ff1b）。
  - 分支 b 在同一个"或"的分支 c 旁边是多余的：给 c 的变量各取一个项（一个变量在整个分支里取同一个），能使 c 的每个条件都是 b 的一个条件。
    做法是整个分支的 pattern matching（`matches_among`），不逐条比。互相多余的两个留先记下的。
  - 去掉分支之后再整理一次，直到不再有多余的。只剩一个分支时"或"没有了，它的条件各成一个子目标。定理从留下的分支造。
  - 代表自己、不取项的变量：
    - 类型变量，全部。项可以分情况取（`if P then s else t`），类型不行，去掉这样的分支会使用户要证的变多；
    - 也出现在"或"之外的变量：在目标里、在旁边的条件里、在包住它的假设里；
    - 在 `⋀x` 之下，条件提到 `x` 时，这些条件里的变量和其他分支里的变量（一个变量对 `x` 的所有值是同一个项）。
  - 不变的：搜索过程、解法的个数与 `concept_fact_max_solution_number`（拷贝仍占名额）、trace、缓存。合取里的两个拷贝仍是两个子目标。
    上面那一条的两处比较（`contains`、`says_no_more`）照旧按命题比。
  - 代价：第 16 节第 29 项。
  - 【作者在 concept B1 会话（B1 转述）2026-12-25 10:10:35 UTC「修，用整体的 pattern matching，排进第 5 步」，答的是"你要我按这个方向修（用整体的 pattern matching，排进第 5 步）吗？"；
    之前 10:08:49「为什么会有两份拷贝？没有去重吗？」。
    做在整理条件处，不在 `says_no_more` 与 `contains` 里，不等第 5 步；它的四条代价由作者 2026-12-27 在 concept B1 会话签收（B1 转述「签收」）。
    内容出自 concept B1：`concept_B1_mepo_2026-12-20/finding4_final/DESIGN_TEXT_5_4_2026-12-27.md`。
    早先的规格（比两个解法各自留下的全部条件；`concept_B1_mepo_2026-12-20/sameness_weight/finding4_fable/DECISION_2026-12-25.md` 第 2 节）没有照做】
- 每个"或"成为一个子目标，`⋀`/`⟹` 写成 `∀`/`⟶`。
- 交给用户的条件先化成 selector-normalized form（连同它自己的前提），再去重；只化真的交给用户的条件，每条一次。
- 只差约束变量名的两个条件算重复：约束变量的名字改回去，按命题去重。结果的个数是在这最后一次去重之前数的。
- `concept_fact_max_solution_number`（默认 10）是死上限：整理后的结果数 1，每个"或"多出的分支各加 1，跨目标相加；到上限搜索停下，交回已有的。
- 收集：搜索中记下并列的解法（自己的生效距离等于这个目标第一个解法的）。
  第一个方案完了以后，结果里的目标上记下的并列解法按记下的先后逐个判收不收：把它连同它引用的、还不在结果里的目标（各带第一个解法）加进结果，
  照造结果的办法重建条件的式子、整理，照上面的数法重数个数；超过 `concept_fact_max_solution_number` 时不收、搜索停，正好到上限时收下、搜索停。
  每一次收下之后（第一个方案与每个并列的解法都经同一处），结果读出来不留条件就停；此外没有别的提前停的条件。
  结果最后造：一个目标的各解法之间"或"，一个解法之内"与"，造时略去成环的。
- 读出结果时条件全为真（一个读出不留条件）时，不再收集别的方案。
- 推导是一张按编号的表：每个编号下是一个目标连同它的解法，作前提的目标在解法里写它的编号。搜索在一处给一个目标做出的东西只有一个编号，不论有几条前提用它；
  在别处重做的（距离不同而留条件时，或下面碰到正在解的目标时）各有自己的编号，不合并。
- 定理沿这张表一趟造完（`tidy`）：每个目标由它第一个前提都成立的解法造出。造出的定理记在编号下，它依据的那些条件在手时直接取用；没造出的，手上的条件不比那时多时不再走。
  只有条件里的"或"要分情形走：条件里有 n 个解法时至多 2^(n−1) 趟（n 不超过 `concept_fact_max_solution_number`）；在另一层说同样话的 `⋀` 下重读的"或"只由搜索的深度管。
  【`contrib/concept` 3ee176b（concept B1），作者 2026-12-28 准许提交，连同它的代价：「可以」（concept B1 转述）】
- 一个 `⋀xs. Hs ⟹` 之下的每个条件各带自己的这一层；在"或"里显示成 `(Q ⟶ A) ∧ (Q ⟶ B) ∨ D`。

### 5.5 内核

- 骨架：BFS，加一张表 目标 → （等待队列 | 最经济的解法）。分支是（生效距离，（目标 | 这个目标的收尾记号）列表）。
  收尾记号：一条分支用一条规则展开一个目标时，排在这一步的各个前提目标之后的一项；分支走到它时，这一步的前提都已关上，这个目标的解在这里记下。
  表里没有的目标开一项并展开；这一项还在等待时挂起这条分支（不重入）；已解的目标套用它的解；解出一个目标就放出等它的分支。
- 分支带着生效距离、带条件的步数、用过的规则数与推导；队列按（生效距离，带条件的步数，用过的规则数，入队先后）取。
- 解法表的键带着可以留条件的目标的距离；不带条件的解各距离共用。
  必须不留条件地解出的目标各距离共用一项：它的解都不带条件，没有哪个解会因为距离而变贵（`contrib/concept` c3f3ea1）。
  - 不论搜索由谁起都如此（6.7、7.4）：需要这种目标的条件收尾失败时，`concept_fact` 把这个条件留下，`concept_instance` 留下一条 axiom；
    在值位置上 method 失败；条件需要这种目标的 selector 等式不被应用。
  - 量到的（移植的库的 252 个计时目标，改之前对之后）：69.57 秒对 9.76 秒；告诉的目标 437,113 对 81,731；撞到目标数上限的搜索 6 对 0；结果没有一行不同。
  - 代价：第 16 节第 1、3、7、10、30 项里标着 c3f3ea1 的几处。
  - 【内容出自 concept B1：`concept_B1_mepo_2026-12-20/s1_p1_final/DESIGN_TEXT_P1_2026-12-27.md`、`s1_p1_final/REPORT_2026-12-26.md` 第 5 节。
    作者 2026-12-27 在 concept B1 会话签收代价 A 到 F 并批准提交（B1 转述「那就签收吧」「批准」）】
- 每个目标依次：有不带条件的解就用；在这个键上解过就用，队列的键变大了就重新入队；正在等就挂起；这条分支上有同命题的未解祖先就等它；
  否则开一项，展开所有适用的规则。
  等同命题的未解祖先这一步现在只对可以留条件的目标、在另一个距离上起作用；各距离共用一项的目标，表里那一项已经使这条分支挂起。
- 一个目标的各步的次序：能当场闭合目标的一步单独走；否则先是不留目标的步，再是留目标的步，然后是到 selector-normalized form 目标的那一步，
  最后是经值位置的那一步（5.10）；给变量取了值的步排在没取值的步前面。
- 用不上的分支可以在走到收尾记号之前就丢掉。
- 次序稳定：一个键下的规则按固定的次序，打平按入队先后。这不保证规则最少的方案。
- 用户规则与系统规则不分先后，只按代价比。
- 内核的失败只有两种：没有方案；被上限停下。
- 表里一个目标在一个距离上的那一项有三种状态：正在解（还没有解）；provisional（有一个解，但这个解的那一步的条件还没有试，或它靠着的某一项是 provisional；
  它记着记下这个解的那条分支）；已解（不再改）。provisional 只出现在必须不留条件地解出的目标上，顶层目标从不 provisional；
  这种目标各距离共用一项，所以一个 provisional 的项管所有的距离；它不跨假设共用。试不过时，这一项与靠着它的各项在同一次搜索里回到"正在解"。
  没有第一个解的搜索在队列空了时确认条件，再决定放弃还是安静地结束。

### 5.6 何时试条件："只搜一次"

- 一步在匹配时不关它的条件（带 concept 前提的那几组变量的取值运行除外，它们的值决定提出哪些目标，8.1；
  实参等式也除外，它们在匹配时比、交 closing 的在匹配时关，关不上这一步就不造，5.10）。
  所以条件注定开着、还没有试的一步不在匹配时丢掉；它下面的目标一直被提出，直到一次关条件或最外层的搜索的目标数计数器到了上限，
  靠近目标数上限时证得出的可能因此丢掉。
- 每一步带着一个惰性的"试条件"；没试过的步在队列里不算带条件。
- 条件到搜索要做收不回来的决定时才试：顶层目标的解记下之前；可以留条件的目标的一个解记下时；没有第一个解的搜索在队列空了时。
- 匹配时，一次试条件若已在这次搜索的备忘里有答案，就当场用；必须不留条件地解出的目标上，已知关不掉的步不入队。
- 必须不留条件地解出的目标可以带着没试过的条件先记下，别的分支照样用它；试不过时，它与靠着它的各项在同一次搜索里回到"正在解"。顶层目标从不这样先记下。
- 只搜一次：不搜第二遍，不重启；队列的键不改。
- 核对一个解时外面的一步先试，在第一个不成立处停。
- 一次关条件的结果在一次搜索之内记一份备忘（6.1）。

### 5.7 嵌套的搜索

- 化简可以起嵌套的搜索。嵌套的搜索接着外层的距离与规则数往下数；`simp_depth_limit` 管不住这种递归。
- 嵌套的搜索在入口查深度：起点（距离加规则数）已到 `concept_fact_max_search_distance` 时不结束；起它的那次关条件所在的目标（深度是起点减 1）
  已到上限时（也就是起点超过上限），以"没有方案"结束。这与内核"到了上限的目标不再出目标"是同一条规则，入口记进账里的也是那个目标的深度
  （`contrib/concept` b90ea06；原先比的是起点，比内核早一格）。
  这种在入口的深度检查处结束的搜索连同它的起点深度记进缓存（第 37 节），只在同样的深度上重用。
- 嵌套的搜索用自己的解法表，不读外层的解法表；整次搜索的重用只经缓存（第 37 节）。
  碰到外层一个未解的祖先时，只丢这一路；所有路都走不通才放弃。
  外层搜索还没解出的顶层目标，在那次搜索的每一层都算未解的祖先（5.2；作者 2026-12-25 09:14:53 UTC；`contrib/concept` 4d34df6）。
- 嵌套的每一层给规则数加 1。
- 嵌套另有自己的上限 `concept_fact_max_nesting_depth`（默认 32；5.8、15.6；`contrib/concept` 30de091）。
  - 数的是一次搜索外面套着的搜索的个数：一次调用的最外层搜索是 0；算目标的 selector-normalized form、化简值位置上的实参、关条件、
    给用户读条件或假设时起的搜索，比起它的那次搜索多 1。哪一种嵌套都一样数。
  - 外面套着的搜索会多于上限的那次搜索不做：在入口与上面的深度检查并排查，以"没有方案"结束。
    它不是放弃（没有哪个正在解的目标是原因，不带标记），也不是"被上限停下"（那是目标数的计数器的事，会结束整次调用），不告诉内核目标。
  - 起它的那次关条件照常往下走：solver 在这个子目标上失败，问这个条件的那条 rewrite rule 不适用，化简继续；
    不安全的 solver 接着照常从 fact 取值。Isabelle 到 `simp_depth_limit` 时也是这样（规则不适用，只有 trace 说）。
  - 每层给规则数加 1 照旧，`concept_fact_max_search_distance` 不变；两个检查都在入口，到了哪一个都不做。只是一层套一层的链先到嵌套的上限。
  - 关条件的备忘、前提化简的结果、值实参的表不受影响：它们活在一次搜索里，这次搜索的工作起的搜索外面套着的个数都相同。缓存见 37.1。
  - 不印 warning，不报错；`concept_fact_trace` 之下有一行（15.2）。
  - 【作者在 B4 会话（B4 转述），2026-12-25 UTC：约 05:29「需要一个 concept solving 嵌套的上限，建议默认 32」；
    约 05:31「可以，就叫 concept_fact_max_nesting_depth」；约 08:43 对"选项的说明、trace 的那一行、待定第 12 项何时放宽"三问答「1. 批准 / 2. 好 / 3. 按你建议来」。
    数什么、到了之后怎样，照批过的说明与一个 Fable agent 的决定（`concept_B4_recursion_2026-12-25/fable_decision_2026-12-25.md` 第 5 节）。】
  - 量过（同一份决定第 5 节，原型）：默认 32 时，移植的库的两条链上目标、标记、上限、失败各行与不设上限时逐行相同
    （那里最深的嵌套 3 到 7）；包的测试里 `Goal_Bound_Test` 钉着的四行会变（调用数 499 → 177 与 103 → 45，最深的嵌套 100 → 33）。

### 5.8 上限

- `concept_fact_max_search_distance`（默认 100；下文叫深度上限）：一个目标的规则数加它的距离到了它，就剪掉这一支；在用一条产生目标的规则之前查。这个上限保证终止。
  各距离共用一项的目标（5.5）按先到的那条分支的距离与规则数判（第 16 节第 1 项）。
- `concept_fact_max_leaps`（默认 20）：生效距离到了它就剪掉；生效距离每增长一次查一次。
- 碰到这两个上限只剪掉这一支；搜索失败且有分支被剪时不告诉用户（trace 例外，第 15 节）。
- `concept_fact_max_nesting_depth`（默认 32）：一次搜索外面套着的搜索会多于它时，这次搜索不做，它的目标在那里没证出（5.7）。
  同样不告诉用户（trace 例外，15.2）。
- 搜索的入口可带一个"最大生效距离"；不给时用选项的值。proof method 上写作 `distance:`。
- 一次调用的目标数：一个目标第一次被告诉内核时数一个，在算它的 selector-normalized form 之前；
  给规则留下的变量取值时，每取一个解、每一步取值也各数一个（8.1）。
  整次调用开一个计数器，上限 `concept_fact_goal_limit`（默认 10000）；每次关条件另开一个，上限 `concept_fact_condition_solver_goal_limit`（默认 1000），套在它的步数上限外面。
  关条件里起的嵌套的搜索告诉内核的目标，记到这个计数器和外面每一层的计数器上。
- 数到的不退还：一次没有交回结果的化简或关条件，它数掉的目标不退。
- 一次关条件的计数器到了：这次运行停下，这个条件留着，搜索接着走。
- 整次调用的计数器到了：最外层的搜索停下；已有走完的方案时交回它（收集被打断），没有时以"被上限停下"失败。
  外面有计数器已到上限时，嵌套的搜索不交回值。"停没停"从计数器读。
  算目标的 selector-normalized form 或改写值位置上的实参时到了上限，搜索同样停下：即使途中的 simproc 接住了那个异常，
  也不再靠字面匹配或数字写法的比较完成这一步（`contrib/concept` 92de545）。
- 两个目标数上限由最外层的搜索读一次，整次调用用同一组值。
- 到目标数上限时，告知里列出可能循环的规则：搜索停下那一刻正在证的目标，从顶层到它的一路上出现不止一次的规则，按次数从多到少，至多三条；没有就不加。
  系统生成的规则也列、也带位置。
- 已知的限制：两条规则的 concept 前提说的项都比结论的更大时（如 `vv (up (up ?S)) ⟹ vv (up ?S)` 与 `vv (up (dn ?S)) ⟹ vv (up ?S)`），
  目标成倍展开，直到目标数上限；只有一条时不翻倍，走到深度上限为止（第 16 节）。
- 结构项变大不做专门的探测【作者 2026-12-25 约 08:50 UTC，5.2】：套在里面的搜索问的目标，structure term 里含着外面正在解的目标的 structure term 时，照搜。
  这是结构的库里的常态（商群的子群、子群的商群），按项的形状剪会剪掉这样的证明。这样一层层变大的链由 `concept_fact_max_nesting_depth`
  与两个目标数上限停下；一次搜索之内的由深度上限与目标数上限停下。量到的只有一种：`group Q` 里面问 `group (subgroup_Q carrier_Q)`，一层深，都在证得出的目标里。
  出现下面任何一种时重开：真实的库里有目标一路套到嵌套的上限而途中的目标没被比较剪掉；变大的调用里面又有变大的调用；一个失败目标的代价来自这样的链。

### 5.9 带外层假设的 concept 前提

- 写成 `⋀xs. Hs ⟹ C' t'` 的 concept 前提：给 `xs` 取新的固定变量，证 `C' t'`；它剩下的条件包回 `⋀xs. Hs ⟹ c`。
- 外层假设里有 concept fact 的前提，第一版算作条件，交给用户【待定：去掉它的办法（每个目标带自己的上下文，装着它那里成立的 concept fact）设计了，没有评审】。
- 新取的参数名在一次搜索里互不相同；推导里记着参数与假设；整理时，外面已成立的条件在这一层里去掉。
- 两个这样的外层在把第二个的参数改名成第一个的之后假设相等，就算同一个；整理与造定理用同一个函数。
- 造定理的后一半（5.4）沿推导对"或"分情形时，在这样一个外层处，别处打开的、说同一件事的外层下成立的"或"也读得进来。三条规矩：
  - 这种读进来的"或"不在外层处分情形，一直带到下面的目标；
  - 只在一个有几个解法、一个也证不出的目标处，才对带着的"或"分情形，只重走这个目标；
  - 分情形时，第一支下造出的定理不用这一支的假设，就对每一支都成立，直接交回，别的支不走。
  造一条定理时证出的带外层的 concept 前提记下来，再碰到它、它的假设都在手上时直接用。
- 这一层之下的条件，不论用户把前提写成规则的写法还是显示的写法，都关得掉：第一次运行关不掉、结果里有显示的写法与规则的写法不同的地方、某条前提显示的写法与它写出来的不同时，
  把前提换成显示的写法再跑一次；定理还原成用户的前提；每条前提显示的写法一次搜索至多算一次。
  显示的写法指读给用户的样子（下一条：selector Simpset 化简之后再去掉空的部分），所以只是去掉了空的部分的前提也算"与写出来的不同"。
  【作者 2026-12-04 对 concept A1 以代价几乎没有为条件接受；2026-12-26 12:17:33 UTC 再问"维持，还是去掉"，答「维持」。
  理由：两种写法是包自己把条件显示成另一种写法造成的；没有这一条，会留下与用户的前提一字不差却关不掉的条件。
  代价：第一次就关掉的调用不多花；都关不掉的调用里，第二次约占这次调用的 5%（手上一条前提）到 25%（六条前提），2026-12-05 量的相对数，没有记绝对时间】
- 条件读给用户时是 selector Simpset 化简之后的样子，连同它自己的前提。关条件先试化简后的写法，关不掉且规则的写法不同时再试规则的写法，关得掉就留那种写法。
  - 化简之后再去掉空的部分，用类型层给的共用的转换 `Concept_Type.meta_true_conv`（T 区文件 8.1）。它不经 simplifier，不计步；
    用的是 HOL 的 `True_implies_equals`、`implies_True_equals`、`False_implies_equals`、`implies_False_swap` 与 Pure 的 `triv_forall_equality`：
    `True` 的前提去掉，结论是 `True` 的蕴含式是 `True`，不出现的参数去掉；
    前提链上任何位置有 `False`、链尾是一个 HOL 命题的蕴含式是 `True`（`False` 不在最后时照 HOL 的 simproc `eliminate_false_implies` 的做法先换到最后）。
    `⋀x. x ∈ A ⟹ True` 因此是 `True`，算成立，不交给用户、不必关；
    `True ⟹ P` 读成 `P`，关的也是 `P`。起作用的假设读给用户的样子同此，只动一条假设的里面：整条成了 `True` 的假设留在原位。
  - 做在算这个样子的那一处（一个条件、一条假设各是一个命题），所以判是不是 `True`、两个条件说的是不是同一件、交给 solver 的子目标、
    造定理时换回规则的写法，都照去掉之后的样子，不另写证明。selector Simpset 自己不放这几条规则
    （放了，导入做副本的那一遍会删掉副本顶上的前提，E 区文件 6.6）。
  - 起因：selector Simpset 的初值里放进一组固定的 HOL 引理（讲 `UNIV` 与真值常量的，名单在 E 区文件 6.6；作者批的，E 区与类型层的事）。
    之后 `carrier zr = UNIV` 时条件 `⋀x. x ∈ A ⟹ x ∈ carrier zr` 化成 `⋀x. x ∈ A ⟹ True`；
    现成的 solver `simplifier` 与"只查"（用 `TrueI`）本来就把它关掉，只有"不关"一档之下它原样留在结果里。
    现在三档之下它都不成为一次关条件：没有 solver 的运行，trace 里没有它的一行。
  - 已提交：`contrib/concept` bed3fe2（2026-12-17，四个区合成的一个提交，concept A1 推送）。concept B1 的那一部分：
    `selector_equation` 在快速检查说可能改写时先跑 selector 的转换，再 `meta_true_conv`，再 beta-eta，给出一条等式；
    `Closing_Test` 末尾新的一节 17 项检查（`False` 不在最后的在内）。
    评审的裁定在 `concept_B1_forward_half_2026-12-10/univ_true_selector_2026-12-17/pruning_review_ruling.md`。
  - 时间（concept B1 2026-12-17，同一目录的 `pruning_timing_4039_summary.md`；基准是 bed3fe2 加一个开关、把 `selector_equation` 换回 d8d61b2 的那一份，
    两种设置在一个进程里轮流，单线程，8 轮，不含 GC 的 CPU 毫秒，最小 / 中位数；1 分钟负载起跑时低于 3，5 分钟负载约 4）：
    - 重放（第 39 节第 34 项的材料，104 项）与交 fact（28 行）：各行各轮都重叠，没有一项的结果不同
      （重放不带规则的那一行 190.9 / 199.1 → 188.1 / 193.8，两种规则都带的 211.2 / 228.8 → 210.8 / 226.8）。
    - selector Simpset 把条件化成 `True` 的一次调用：1.321 / 1.369 → 1.262 / 1.319（不再关它），重叠；把一条前提化成 `True` 的：1.734 / 1.793 → 1.602 / 1.774，重叠。
    - 没有可去掉的东西、selector Simpset 也不改写的条件（只做事先的那个判断）：0.585 / 0.599 → 0.584 / 0.595。
    - 只有这个转换起作用的条件（selector Simpset 不改写它，它自己带着空的部分：`⋀y. dr 6`；`True ⟹ dr 8` 与 `dr 9 ⟹ True`）：
      0.869 / 0.948 → 1.308 / 1.413 与 1.006 / 1.027 → 1.447 / 1.490，各轮不重叠，每次调用多约 0.44 毫秒。
      规则的条件自己写着 `True` 的前提或不出现的 `⋀` 的才到这一行。数过了（concept B1，每行一次调用里的计数），分两部分：
      - 多一次关条件的尝试，约 0.3 到 0.6 毫秒：显示的写法（`dr 6`）关不掉时，照本条开头的规矩再试规则的写法（`⋀y. dr 6`）。
        这一次照留：只差空的部分的两种写法也算不同的写法（上一条），用户的前提写成哪一种都关得掉，不为这种条件另立一条规矩；
        它与 selector Simpset 改写过、又关不掉的条件付的是同一笔。【concept B2 2026-12-17 定；向作者报告，作者可推翻】
      - 造那条等式，每个条件约 60 到 75 微秒（原先这样的条件什么也不造），大半是固定变量，而这个转换不需要它：
        现在 selector Simpset 不改写时直接在条件上做转换，不固定变量（`contrib/concept` bdf8205，2026-12-17，作者下令）：
        上面两行多出的 0.439 与 0.441 毫秒降到 0.360 与 0.373（最小值），造等式的部分 125 → 57 微秒与两个条件的 159 → 105 微秒。
        剩下的约 50 微秒是转换自己，不再改。
  【concept E 2026-12-17 经 concept B1 问；concept B2 同日定：向作者报告，作者可推翻。
  先写的是三条规则、`False` 不在内而随共用的转换走；共用的转换定下来之后照它改：提交的那一份前提链上任何位置的 `False` 都管。
  "只查"一档本来关得掉、上一条里"显示的写法"的意思，是评审的裁定指出后改的】

### 5.10 值位置上的实参

- 一条条目的结论在结构位置上照字面对上目标、整个却不照字面相同时，目标另有一步：经值位置。
  它是一个系统步，leap 0，唯一的前提是"经值位置"的那个目标（同一个命题，计数，键里多一位），排在别的各步之后。
  只有已是自己的 selector-normalized form、带着值位置上的实参的目标才有这一步；没有一步当场关掉目标、键下又有照字面读不到的条目时才造。
- 每个值位置给一条实参等式 `v = u`（`v` 是目标的实参，`u` 是条目的，代入已经取到的值）。一条等式依次这样比，前一种成了就不看后面的：
  1. 照字面相同；
  2. `u` 化成 selector-normalized form 之后与 `v` 照字面相同；
  3. 拿 `v` 的化简后的写法 `v'` 再照 1、2 各比一次。`v'` 是那一刻的系统的 simpset 化简 `v` 一次得到的（步数上限是 `concept_fact_condition_solver_step_limit`，
     记在它自己的计数器上，到上限时没有 `v'`），一次搜索里每个不同的实参只算一次，
     用的只是 simplifier 已经假设的前提。simp 交来的顶层目标（solver `concept_fact` 起的搜索的顶层目标、它的 selector-normalized form 目标与它经值位置的那个目标）不做：simp 刚写过它；
  4. 还开着的等式（`v = u`，有 `v'` 时是 `v' = u`）：
     - 目标一侧含变量（目标里的自由变量，子目标的参数也算）、条目一侧也含变量（自由的或 schematic 的）时，交给这次调用的 closing 去证，步数上限见 6.6 的例外；
     - 其余的不求解：两边各化成固定的数字写法（`Suc` 叠在 `0`、`1` 或数字上的自然数写成数字；固定的几条规则，不用任何 simpset）之后照字面相同才算。
  有一条等式哪一种也关不上的条目不算对上，不造步。
- 条目一侧，化简后的样子：条目在 theory 层登记时，结论里值位置上的实参用那一刻的系统的 simpset 化简一次（有步数上限，到上限的那个实参照原样）；
  化简改了东西时，改过的那一条在它的键下另存一行，是表里独立的条目：与来源同一个来源、没有名字、随来源一起删、照别的条目一样被补全。
  证明里交来的 fact 也这样得到它的化简后的样子。不做的：concept 前提；带 mask 的登记；带外层（`⋀x. H ⟹ D s`）的前提；
  类型是 type variable、sort 容得下 concept 类型的位置（算结构位置）。
  - 后果，作者接受【2026-12-17 16:16:02 UTC「K6 K7 接受」】：表里有什么随声明与 fact 在源文本里的先后而定（不是运行时的先后，并行与重跑相同）：
    一条规则的化简后的样子只与它之后的声明一起补全；之后交来的 fact 恰好是表里已有的某个化简后的样子时算已有，它的 activation list 不走（那些条由 item rule 倒着证得出）。
  - 一条条目被再写一次时（再声明一次；之后一条声明的遍历走到它；证明里 `note foo [simp]` 之后同一条 fact 再交来；
    合并两个在不同的 simpset 下写过它的 theory），化简后的样子照那一刻的 simpset 重新做；先前做的那一条留在表里，
    仍是写它的那个来源的一行，来源删掉时一起删，之后的写入不去掉它。
    包为一条条目只记最后写的那个样子：经值位置时条目只与它成对，先前的那一条照没有化简后的样子的条目一样被试。
    合并时两边的样子都留下；两边记的不同时用第一个 parent 的。
    例（`pset_eq: Pow A = pset A`，`qset_eq: pset A = qset A`，规则 `sxo_pow: grp G ⟹ cgrp (sxo G (Pow A))`）：
    `declare pset_eq [simp]`、`declare sxo_pow [concept_intro]`、`declare qset_eq [simp]`、再 `declare sxo_pow [concept_intro]`，
    表里是 3 条（Pow、pset、qset），记的是 Pow 对 qset；`[concept_intro del]` 三条都去掉。
    删掉一条 simp 规则之后再登记不修复：`declare pset_eq [simp del]` 之后再登记，这一次不做出新的样子，记的仍是 Pow 对 pset，
    规则仍让给 pset 的那一条；手上有 `B = Pow A` 时 `cgrp (sxr G B)` 证不出。补救是先 `[concept_intro del]` 再登记。
    代价在文末第 41 项。
    【审查的 R4。作者 2026-12-26 13:01:37 UTC 把较容易的问题各交一个专门的 Fable agent 代定；本项定：照现在这样，不改代码，
    不取"一条条目记多个样子的表"、"写新的就去掉旧的"、"只留第一个"；都跑过（包的快照 34f8984）；
    全文 `concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/AR4/REPORT_fable_2026-12-26.md`；已告诉作者，他可以推翻。】
- 经值位置试哪些条目：一个来源只要有一种写法已经照字面给了目标一步，它的两种写法经值位置都不试；
  别的来源里，selector-normalized form 关不完等式而又有化简后的样子的，让给它的化简后的样子（记着的那一个，见上）。
- 读一条、比一条：键下的条目按定理的次序读，第一条当场关掉目标的就停（5.1）；比一条条目会造 selector-normalized form、化简实参，那会起搜索，所以不先把键上的条目都比一遍。
- 不参与目标一侧化简的：method 自己那个子目标的前提、子目标的假设。靠这样一条假设（`n = 5`）才相等的值证不出；先对目标用 simp，它会用假设把值改写掉。
- 按设计证不出的（代价，文末第 41 项）：值靠一条不在 simpset 里的事实才相等的（上一条；规则登记之后才声明的 `[simp]`；要 `simp add:` 一个定义的）；
  只有一边含变量的等式（`6` 对 `?n + 1`）。补救：把目标或规则写成 simp 的写法，或把那条事实声明成 `[simp]` 之后再登记规则。
- 用户看得见的：
  - 经化简后的样子走的一步，结果与 trace 里用它的命题标它（`by {grp ?G ⟹ cgrp (txv ?G (txp ?A))}`）；`backward_rules` 把它列成没有名字的一条；
  - 关掉的实参等式是一条关掉的条件，写成 `v = u`（`cond 2 + 6 = 8 = True`），有 `v'` 时左边是 `v'`；交给 closing 而没关掉时这一步不成，等式不会留给用户；
  - 【待作者定文案】trace 里 "its structure does not match that of the goal" 一句，对结构位置对上、只是值照字面不同的规则也印，不再准确。
- 缓存：搜索的顶层目标是不是 simp 交来的，是缓存的键的一项（第 37 节）。这个标记只放在 solver 交给它自己那次搜索的上下文上，
  搜索在开头读一次就关掉；搜索之外造的 selector-normalized form、给变量找值的那一步、搜索里起的搜索都看不到它。
- 时间（最终的代码对它之前的 main，cslh19，2026-12-18，每次调用不含 GC 的 CPU 毫秒，中位数；全部各行与量法在计划 11.4）：
  一次 simp 问 50 个目标、50 个候选 43.9 → 13.0（原来留 1 个，现在证出）；十个子目标的链 0.786 → 0.861；HOL-Algebra 的重放 3905 → 3906；
  50 个候选都对不上（原来当场失败）0.02 → 0.36 至 1.09，两边都含变量、要求解的 17.2；1000 个候选证不出 0.013 → 9.95；留着一个目标的搜索多约 0.12。
  搜索之外：十份替身上分不出；300 个实例的世界里声明实例与 theory 的开头多 2% 到 4%。
- 已实现：`contrib/concept` 95753fc（2026-12-18，作者下令）；测试 `tests/Search/Skeleton_Matching_Test.thy`。
  设计的来历、量过的各种变体、四次评审的裁定与全部数字在 `CONCEPT_SKELETON_MATCHING_PLAN.md`（现行的是它的 11.3、11.4）。
  【作者 2026-12-14 提出；2026-12-17 定方向：入表时化简值位置，只在两边都含变量时求解，其余照字面加固定写法的判断，目标一侧也化简（原话在计划第 9 节）；
  其余各点 concept B2 定并经评审，向作者报告，作者可推翻】
- 没有做的：少存（计划第 3 节的第二段）：补全与 activation 为值位置存下的 selector-normalized form 还照旧存。

## 6. 条件的关闭

### 6.1 condition solver 与一次关条件

- **起作用的假设**（对一个目标说）：搜索开始处已经假设下来的前提（simplifier 手里假设着的前提、证明目标自己的前提、声明实例时用户写的条件），
  加上通到这个目标的路上各层包着它的假设（5.9）。
- 搜索用上一条规则的一步算不算带条件，看它的条件试过之后还剩不剩，不看规则怎么写。条件什么时候试，照 5.6。
- 关条件是设计的一部分，不是可选的优化。
- 一个条件连同它那里起作用的假设，作为一个普通的 Isabelle 子目标 `⋀params. hyp₁ ⟹ … ⟹ hypₙ ⟹ condition` 交给 condition solver（一个 tactic）。
  原则：solver 拿到的正是用户会拿到的那个子目标；先化成 HHF 范式，证完再换回。
- 证明目标自己的前提与用户写的实例条件（`concept_instance` 判 ambient structure 的前提那一处）是这个子目标的前提，化简后供 solver 用；
  其中的 concept fact 在入口拆进这次调用的 intro table。
- simplifier 已经假设下来的前提从不丢，它们是子目标的前提，算术读得到。
- solver 假设下来的前提（起作用的假设、条件自己的前提、条件里蕴含式的前件）固定进 solver 的上下文，在下面起任何搜索之前拆开，与方法入口、用户的 simp 里一样。
  现成的 solver `simplifier` 里，起作用的假设与条件自己的前提在一次搜索里按批重用，关条件有自己的步数上限与没有的分开（6.3 第 2 项、37.2）；
  条件里蕴含式的前件仍在改写那个条件时假设。
- 例外：包自己算 selector-normalized form 或一条 fact 的样子时（selector Simpset 算 selector-normalized form；钩子化简一条 fact），假设下来的前提只告诉搜索，不拆。
- 搜索对条件本身什么都不做，只看它给用户看的写法是不是 `True`（给用户看的写法已去掉空的部分，第 5 节末条）。一个目标由它的 selector-normalized form 连同起作用的假设认出。
- 一次关条件从不实例化条件里的 schematic 变量（它们被固定），所以只有对每个值都成立的条件关得掉；实例化规则留下的变量是另一种运行（8.1）。
- 一次关条件在它自己的搜索的那一层里跑。包放进 simpset 的东西一样不拿掉
  （selector simproc、`concept_condition`、`concept_fact`、concept 的 mksimps handler）；
  solver 里起的搜索是嵌套的搜索，由已有的防重入的机制管。
- concept 不在系统 simplifier 的 solver slot 里登记项（那张表是 extended cong 加的，管 extended cong rule、reflexivity、transitivity 的条件，不是 simplifier 标准的 solver）。
  这些条件是 concept 前提时照每个条件的证法证：先在条件的根上试一步改写，不成就交给 simplifier 的 prover，
  由 concept 登记在标准 solver 里的 `concept_fact` 证，与条件改写规则的 concept fact 前提走同一条路。
  2026-12-13 令接的那一项不带自己的求解函数，extended_cong 1c0b672 之后不再让任何条件多证得出，去掉
  【作者 2026-12-14 12:53:53 UTC 交 concept B2 自决；一个 Fable agent 复核后 concept B2 定】。
  没有它时能证出的包含有它时能证出的全部（两条路最后是同一个 prover）；concept 前提从此也走根上的那一步。
  量过（`contrib/concept` b57d72d，有它与没它各跑全部测试）：没有一个检查从证不出变成证得出，没有钉着的计数变；
  concept fact 假设在手时每次 simp 少一次嵌套的 simp 调用（1232 → 1004 微秒，各 8 轮每轮 200 次的中位数），别的情形在测量的波动之内。
- 嵌套的搜索不看自己的 `closing`，跟最外层的走；最外层的 `closing` 放在整次调用的数据里。
- 关条件的结果在一次搜索里记一份备忘，键是（起作用的假设的条数，子目标）。给了定理的到处取用；没给定理、那次运行没有起搜索的，到处取用；
  起了搜索的，只在同一个情形下取用（同一个距离、规则数、正在解的目标）。嵌套的搜索放弃也记下。
  嵌套的搜索在条件化简途中放弃时，整次关条件什么都不交回。
  这一条已定要放宽，还没有实现（38.1；原待定第 12 项）：放弃带的每个标记说的都是拥有这次关条件的那次搜索自己的目标时，
  放弃的那次搜索算作什么都没找到，这次关条件的运行接着走（问这个条件的 rewrite rule 不适用，别的规则还能证它）；
  带着更外层搜索的标记的放弃，照今天这样结束 solver 的那一次应用。
  【作者在 B4 会话（B4 转述）2026-12-25 UTC：约 08:07「赞同放宽 #12，其计算代价如何？」；听了代价之后，约 08:43 对"何时放宽"答「3. 按你建议来」
  （建议是：在新的比较与带方向检查的导入都进了包之后）。】
  现成的 solver `simplifier` 另记一批前提化简之后的结果。键是起作用的假设的条数与子目标的前提，不含结论，所以不同条件也能共用（6.3 第 2 项、37.2）。
- 在一步里，试到第一个关不掉的条件就停。读出时，进入结果的那些解法的条件照给用户看的写法再试一次，包括先前没试的。
- 合并了几个并列解法的"或"条件，在搜索之后照显示的写法、在搜索起点的前提之下再交 solver 一次。显示为 `True` 的条件不送；字面是 `True` 的前提不是条件。
- 一个条件全部关掉的步不加生效距离、不算带条件，与不带条件的分支同排；只由这种步组成的解法立刻结束搜索。不留条件的搜索可以用这种步。
  一条条件全关掉的不安全规则可以胜过一条带条件的安全规则。
- 条件只在读出时才关掉的解法，搜索时按带条件算；收集到的每个解法都严格地读出。

### 6.2 `closing` 参数与现成的值

- 关条件用什么是每次调用的参数，ML 层的用户可以任意配置；Isar 没有选 solver 的写法，也不加。
- `closing` 有两项：一个 solver，与一个可有可无的 simplifier 步数上限；每个调用点两项都写，没有默认值。
- 没有关掉关条件的配置选项。
- 现成的值：不关；只查；`simplifier`（包的每个调用点都用它）。从轻到重三档，留给 ML 层的调用方选。
  原先的"改写加查"（`simplifier` 之前的做法）不再是现成的值，只留在测试里作对照【concept B2 2026-12-14 定，作者交 B2 自决】。
- 包告诉一次调用的每个 solver 一个数：子目标的参数之后头几条前提是起作用的假设，其后才是条件自己的前提（6.1 的子目标）。
  ML 层用 `Concept_Search.hypotheses_in_force ctxt` 读它；不在 solver 的上下文里时是 0。
- 查：把子目标的一条前提当规则用，它的前提再由子目标的前提解决；结论就是一条前提的子目标在任意深度上关得掉，`P ⟹ P` 在任何深度都关得掉。

### 6.3 solver `simplifier` 与查找表里的 fact

- 关条件的那一层（对每个 solver 都一样）先把条件在写出来的合取处拆开，每个合取支一个子目标，依次解，可以回溯；第一个合取支失败时后面的不试；
  它们的闭合原本会顺手证进这次调用的缓存（37.1）里的 concept fact 也就没有了。
- solver `simplifier`（trace 里的名字 `the simplifier`）对每个子目标做两件事，结果接成一个序列：
  1. 查 fact：把写出来的条件与子目标的前提、simplifier 的前提、查找表里的 fact 与它们的各部分合一；在 `∧ ⟶ ∀ ∀∈ ∨ ∃ ∃∈` 处分解；
     等式与 `≠` 两个方向都读（`≤`、`<` 不调头）；每条路至多用两条假设规则；值只来自 fact。这一步不在 simpset 里。
     这一步一定停：拆条件的步子有预算，等于条件到达时结论的大小（作一条规则的前提到达时重给），每拆一步减一；
     取到的值带进的连接词多于剩下的预算时拆不完。
  2. 化简，做的是 `asm_full_simp_tac` 做的事，分成三段（`contrib/concept` 7cc0422）：
     - 子目标的前提（起作用的假设加条件自己的前提）在一次搜索里按批重用，按关条件有没有自己的步数上限分开记（6.6、37.2）。
       没有适用的结果时，由 `Simplifier.asm_full_simp_premises` 照 `asm_full_simp_tac` 的办法化简前提。已有的上下文容不下这次固定的变量时也要重做；
     - 有留下的上下文时，条件单独在里面改写，结果放回化简过的前提之下。前提的化简已经去掉结论时直接用所得等式；
     - 收尾照 `asm_full_simp_tac` 的收尾，在这次关条件自己的上下文里做：收尾的 solver（查 fact 是剩下的东西上第一个试的）、looper。
     simplifier 证条件改写规则的条件时，查 fact 不在。化简改动了条件、而收尾处查 fact 有结果时，simplifier 不再试 looper。
     没有前提，或化简前提的结果不能用来改写这个子目标时，直接跑 `asm_full_simp_tac`（例如改写把代表结论的变量移到了前提里）。
     走上面三段时，用户声明的、左边是 meta 蕴含式的改写规则与 simproc，以及作用在参数的 `⋀` 上的，不再对每个条件各在"前提 ⟹ 条件"上试一次；
     Isabelle 自己的照旧起作用（化成 `True` 的条件关掉，化成 `True` 的假设去掉，化成 `False` 的假设关掉它之下的条件；文末第 31 项）。
- 没有一条 fact 是改写规则。查找表里的 fact 只作合一的对象，在证一个子目标的那一刻，在两处：包的查找；HOL 的 unsafe solver，
  它在每次关条件时把查找表里的 fact 作为额外的 simplifier 前提，排在原有的前提后面。所以条件改写规则的条件证得出，规则留下的变量也取得到值。
- 改写、simproc、算术、用户的 solver、会起搜索的包的 solver 都看不到这些 fact。
- 不加 `if_P`、`if_not_P`。每次调用只有一份 simpset。上下文里用户的 simpset（上下文里 `simp` 用的那份，与类型层文件同名）不改，用户自己的 simp 看不到查找表。没有 fact 被别的 fact 化简，没有第二遍。
- 成立的假设是等式时，solver 的化简会改写条件，intro table 里的 concept fact 仍是改写前的写法，可能对不上【待定：intro table 一侧怎样规范化，没有设计】。
- 后果（第 16 节）：
  - 只在查找表里、没有 `using` 的 fact 不能在命题里面起作用（`if` 的条件、simp 规则条件的一个析取项、条件改写规则触发后把条件改离了 fact 存下的样子）；
  - 查找表里的等式不改写任何东西；算术与序的 fact 不交给算术；结果取决于陈述的先后。
    例：`have lt: "1 < n"` 交给了包，规则 `0 < m ⟹ kc (sq m)`，`concept_fact` 证 `kc (sq n)` 留下 `0 < n`。
    补救（都跑过，2026-12-26，包的快照 34f8984；`concept_simplicity_audit_2026-12-22/b63_arith/` 与 `held_runs_2026-12-26/`）：
    - `using lt`：对哪一种 fact 都行（算术、序的传递、该起改写作用的等式、要在命题里面起作用的 fact）。
      要串进约 20 条算术 fact 的条件仍留下：碰的是 simplifier 的 400 步上限（上限放到 100000 就关掉）。
    - `lt [arith]`（Isabelle 自带的声明）：只对线性算术读的类型管用；`order` 类的类型上不管用（留下）。
      它有代价：作用域里之后每一次 `simp` 都读全部 `[arith]` 的 fact。
      量到（机器负载约 12；Isabelle 自己的 `simp` 证一个不是算术的目标，各一次运行）：0、10、20、40 条 `[arith]` 的 fact 时
      0.555、0.906、3.324、37.570 毫秒；证不出的 `0 < a1`，`concept_fact` 1.4、3.1、12.0、116.4 毫秒。
    - `[simp]` 对该起改写作用的等式管用；对算术与序的 fact 不管用（`lt [simp]` 之后 `0 < n` 仍留下，Isabelle 自己的 `simp` 也一样）。
    【作者 2026-12-26 12:32:04 UTC 交 Fable agent 定：维持，不把查找表交给算术与序的 solver
    （`concept_simplicity_audit_2026-12-22/b63_arith/REPORT_fable_2026-12-26.md`；13:50 UTC 已告诉作者）。
    量到的理由（负载 10 到 17；今天每次关条件 0.6 到 2 毫秒）：把关系式都交给算术，每次关不掉的条件在 10、40、100、160 条互不相干的 fact 时
    2、38、1164、7238 毫秒。原先这里写的"补救是 `using` 或 `[simp]`"对算术的 fact 是错的，已照运行改正。】
  - 一条假设不再被用两次；取值只来自 fact、随次序而定；带前提的、蕴含式的、有界全称的 fact 从不当规则用；
  - 步数的计数管不住一直在试的运行；前提多时算术慢。

### 6.4 查找表

- 包自己的表，在证明上下文里；内容不再记成 Isabelle 的 fact。
- 钩子（上下文索引一条 fact 的那一处，`Proof_Context.Indexed_Facts`）对每条到得了表的 fact（见下面"哪些 fact 到得了表"）立刻处理，不惰性：
  1. 用 selector Simpset 改写它；
  2. 用那一刻用户的 simpset（在 selector 运行之内是被换下的那一份）化简一次，步数上限是关条件的步数上限；到上限的 fact 只以前面的样子进表；
     这次化简里 mksimps handler 只告诉搜索、不拆。
- 一条 fact 的**样子**：表里记的原样、selector 改写后的样子、化简后的样子。表记这三样，各只在与前面的不同时记。合取拆成各支（整个的不另记）；化简成 `True` 的不进；
  开头的 HOL `∀` 打开成 schematic 变量。出错时不印，原样进表；两步各有自己的退路；中断从不接住。
- concept fact 从不进查找表（逐支判），包括 activation 的结果与钩子交来的 concept fact；带 meta 层前提的 fact 不进。
  钩子交来的 fact 经 assumption destruction 得到的结果进表，concept fact 与带前提的除外；只在钩子处这样。
- 一批 fact 整批拆完才进表。再来一条各部分都已在表里的 fact 什么都不做（对合取与 `∀`，"在"指原来的各部分都在）。
  代价：一个新的合取式，各部分都在时，整体不化简。
- 哪些 fact 到得了表取决于 `auto_concept_extraction`（默认关）：开着时是钩子处的每条 fact；
  关着时只有交给包的（`[extract_concepts]`、`[concept_intro]`、代码里调的 `extract_concepts`）。Minilang 在选项关着时用后一种，一次 note 交一批（第 22 节）。
  选项关着时，没有交给包的 fact 关不掉条件；用户写 `using` 或那个 attribute。
  块的假设与 instance context 的 `_axiom` 总要拆（不随这个选项），它们里面不是 concept fact 的部分因此到得了表。
- 不经钩子、不在表里的：simplifier 假设下来的前提、目标的前提与实例条件（它们都是子目标的前提）、theory 的定理、普通 locale 的假设与 lemma。不为 locale 改 Pure。
- 一个带前提的规则的结论化成 selector-normalized form 时，它的前提放不放进这次化简（每条前提化的时候，它前面的前提同样对待；`contrib/concept` fd5d00c）：
  - 放的时候：前提是 simplifier 的前提，并临时进那次运行的查找表；其中的 concept fact 只告诉搜索，什么都不拆，运行完全都没了。次序：告诉搜索，设前提，进表。
  - 这几种情形一律放：外面开着步数或目标数的计数；导入在数它起的搜索；
    selector Simpset 里有 selector simproc 之外的 procedure（congproc 也算），或有 extended rule（extended cong 的规则、关系的 simp 规则、solver slot 里的项都算）。
  - 别的情形先不放前提化一遍；selector Simpset 第一次要去证条件时就停下。一次都没有去证时，这个结果就用；去证过，就放上前提重化一遍。
    两种做法结果相同（论证过，没有证明）。
- 性质：样子用登记那一刻的 simpset，从不重算；一条 fact 的样子取决于先来的 fact；调用之内不记 fact，所以一次调用用的表是最外层上下文的表；
  钩子处的拆与化简在保护之下跑。
- 已知的限制：标 `[simp]` 的等式 fact 没有化简后的样子。
  代价：每条到得了表的 fact 付一次化简（选项开着时是钩子处的每条），不论用不用 `concept_fact`。

### 6.5 用哪份 simpset

- 关条件用最外层调用处上下文里用户的 simpset（规则、simproc、cong），所以 `[simp]` 声明起作用，结果像 `by simp` 一样随它变。
  整次调用（含嵌套的搜索）用同一份。最外层的搜索由一次 selector Simpset 运行起的，用那次运行换下的那一份。
  最外层的搜索由 solver `concept_fact` 在最后剩下的子目标上起的，用 simp 交给 solver 的那一份（7.2）。
- 关条件用的各个 solver 取自用户层那次 simp 调用时记下的 simpset；关条件装自己的 subgoaler（不带查 fact 的那个 solver 的 `asm_simp_tac`），
  它取代用户自己设的 subgoaler。
- theory 层的内部调用（`concept_instance` 判 ambient structure 的前提、登记与导入时存规则）用声明那一刻 theory 的 simpset，
  所以实例的规则可以随先前的 `[simp]` 声明而不同。
- 一次关条件从 simplifier 深度 0 起；嵌套由嵌套的搜索在入口处的深度检查管（5.7）。

### 6.6 步数上限

- 两个用户选项：`concept_selector_simp_step_limit`（默认 150，selector Simpset 的一次运行）；
  `concept_fact_condition_solver_step_limit`（默认 400，有界的调用点上的步数上限，以及钩子化简每条 fact）。
- 有自己上限的一次关条件，只把它的步数记在自己的上限上，不记在别的计数器上；它从不抛"超出"，到上限时留下这个条件。钩子化简一条 fact 同样。
- 没有自己上限的关条件（只有用户 simpset 里的 solver `concept_fact`）把步数记在它所在的那次化简的计数器上，不开也不拆计数器。
  所以在钩子的化简里它分那 400，在用户 simp 里的一次 selector 运行之内分那 150，在用户自己的 simp 里不设上限。
- 例外：一步的实参等式（5.10）的关条件总有自己的步数上限：这次关条件的上限，没有时是 `concept_fact_condition_solver_step_limit`，
  只记在它自己的计数器上（`CONCEPT_SKELETON_MATCHING_PLAN.md` 2.6；37.2）。
- 用户 simpset 的入口只在搜索不留条件时成功；它的 closing 是 `simplifier`，不设自己的步数上限；目标数的两个上限照样管它。
- 现成的 solver `simplifier` 化简一批前提花的步数与目标数记在那一份结果上，每次用它的关条件各付一次，造它的那一次也只付这一次。
  造它超出这次关条件的余量时，这次关条件算到了那个上限（步数或目标数），被拦下的这一次记在同一张表里。
  之后的关条件在那个上限上的余量与记下的相同、在另一种上的余量不少于那一次数到的，就直接算到那个上限，不重做；
  它付的是那一次数到的，所以结果与各个计数同重做一遍相同。余量不同的照原来重做。
  记录的范围同留下的那一份：造它时没有起搜索的整次搜索里都可用，否则只在同样的处境里。
  只在拦下它的那一种计数到了上限、另一种没有到时才记。
  【concept B2 2026-12-17 定，向作者报告，作者可推翻；两轮代码评审；`contrib/concept` d8d61b2，作者下令提交】
  条件化成 `True` 之后不再为每条假设各花一步，一条化成 `True` 的假设去掉之后也不重做先前做过的。
  所以在步数上限或目标数上限边上，一次关条件至少走得与原先一样远：
  400 条无关的假设之下 simplifier 证得出的条件，原先撞 400 步的上限，现在关得掉。

### 6.7 各个调用点

- 每个起最外层搜索的地方明写自己的 `closing`，solver 都是 `simplifier`：
  - proof method `concept_fact` 与 attribute `[[concept_fact "P"]]`：用户的上下文，步数上限取选项（默认 400）；
  - 用户 simpset 里的 solver `concept_fact`：那次 simp 的上下文，不设自己的上限，步数记在所在的化简上；
  - 包自己的化简里起的搜索（化简一条交来的 fact、带前提的规则化成 selector-normalized form、登记规则）：那次化简的上下文，不设自己的上限，记在那次化简的上限上（化简一条 fact 是 400）；
  - selector Simpset 里的 solver `concept_condition`：最外层调用的 simpset，没有搜索包着时是被换下的那一份；选项（默认 400）；
  - `concept_instance` 判 ambient structure 的前提：声明那一刻的 theory；选项（默认 400）；
  - 导入的判据问"证不证得出"的那一次必须不留条件的搜索（E 区文件）；
  - Sledgehammer 的 trigger：用户的上下文；选项（默认 400）。
- 一次调用之内，从最外层到嵌套的搜索用同一份 simpset、同一个 `closing`。
- 一整次 simp 或 auto 外面打开的缓存在第二部分。
- simp 规则的 concept 条件（`mon ?G ⟹ …`）由 `concept_fact` 的入口证，所以标 `[simp]` 的 concept 子句在关条件里也起作用。
- simp 照规则上写的次序试它的条件，包不动这个次序：concept 条件写在哪里就在哪里试（导入的副本上在最前）。
  - 问过要不要把 concept 条件挪到后面试，不改【作者在 concept B1 会话（B1 转述）2026-12-25 10:49:38 UTC「第一件不改。第二件不改」的第二件；
    来历：一个 Fable agent 的决定 `concept_B1_mepo_2026-12-20/simp_search/fable_decision_2026-12-24.md` 的 D5】。
  - 哪一边快随目标变（E 区在改动之前的代码上量的）：证不出的 `x ∈ carrier ⟹ x * y ∈ carrier`，在前 0.65–1.08 秒、在后 0.005–0.017 秒；
    证得出的 `x ∈ carrier ⟹ y ∈ carrier ⟹ x * y ∈ carrier`，在前 0.007–0.019 秒、在后 0.21–0.24 秒。
    贵的是证不出的那次搜索；防递归的原型上差的是毫秒（E 区的第四个目标在前 0.0055 秒、在后 0.0008–0.0018 秒）。
  - 次序还决定哪个条件给 schematic 变量取值，改了结果会变；concept 条件带着左边定不下的变量的规则（`subgroup_mem`）要它在前。
    这样的 concept 条件在写着的位置上由 fact 关掉，不为它起搜索（8.2 的例外）。
  - 留着没有定的一条规矩，移植真实的库时量到次序要紧才拿出来：变量全在左边出现的 concept 条件，排到不是 concept 前提的条件之后试，其余照写的。

## 7. `concept_fact` 的各个入口

### 7.1 proof method `concept_fact`

- 目标没有 schematic 变量、或写了 `(no_inst)` 时，至多一个结果，不回溯；失败时交回空序列，不报错，所以 Isar 的 `|`、`?`、`+` 照常用。
- 失败的原因：子目标不是 `C _` 的样子；搜索找不到方案；在找到任何方案之前到了 `concept_fact_goal_limit`。
- 成功时 concept 子目标关掉，方案剩下的条件以化简后的样子成为新的子目标（可以带"或"）。
  为把结果抬回子目标，concept 给 Pure 的补丁让 `subgoal.ML` 多导出两个函数（`lift_import`、`lift_subgoals`），每次升级 Isabelle 都要重查。
- 它用子目标里 `⟹` 左边的前提，与 simp 一样，所以 `group G ⟹ x ∈ carrier G ⟹ monoid G` 上 `by simp` 与 `by concept_fact` 一致。
  子目标的全部前提先假设下来、交给 assumption destruction，拆进这次调用的 intro table 的拷贝；不是 HHF 的子目标先化成 HHF。
- 写法：`apply (concept_fact)`；`apply (concept_fact (no_inst))`；`apply (concept_fact distance: 0)`；`apply (concept_fact (no_inst) distance: 2)`。
  `distance:` 是最大生效距离。实例化目标变量的那一路见 8.2。
- ML 层的入口有四个开关：实例化不实例化目标的变量；结果可否把条件留成新的子目标（proof method 可以，solver 不可以）；最大生效距离；
  到目标数上限时发不发 warning（用户的 proof method 与 `concept_instance` 发，simp 的入口与 trigger 不发）。
- warning 只在看得见的位置上发。

### 7.2 simp 里的两个 solver

- 在用户的 simp 里与在 selector Simpset 里，都是 solver，不是 simproc；两处都不产出带条件的改写，只在搜索不留条件时证掉。
- 用户 simpset 里的 solver `concept_fact` 同时登记为 safe 与 unsafe（`auto` 的收尾只看 safe 的）。
  - 子目标的结论是 concept fact 时它动手；前提里有 schematic 变量不妨碍；schematic 类型变量不算（搜索从不实例化目标的类型变量）。
  - unsafe 那一个总是实例化目标的 schematic 项变量；safe 那一个从不实例化，结论带 schematic 变量时只照原样去证（变量固定）。
    例外：改写规则的条件，至少有一个变量不出现在 simp 改写的项里的，unsafe 那一个不照原样搜，只由表里没有前提的行或手头的 fact 关掉（8.2，c1e876b、2085431）。
  - 包自己算 selector-normalized form 或一条 fact 的样子时（6.1），unsafe solver 不接结论带 schematic 变量的目标。
  - 最后剩下的子目标的前提，照 simp 与 auto 假设子目标前提的办法假设下来：每条先交给 mksimps handler，全部交完再一起成为 simplifier 的前提；
    由前提做出的改写规则不留。
    它们只在这次搜索自己的上下文里是 simplifier 的前提（mask 因此成立，搜索把它们读作起作用的假设）；
    这次调用关条件用的 simpset（6.5）是 simp 交给 solver 的那一份，里面没有它们：
    关条件的 simplifier 从子目标的那一份假设它们、做出它们的改写规则，与 proof method 的入口、与嵌套的搜索一样。
    原因：前提既在子目标里、又在关条件的 simpset 的前提里而没有规则时，HOL 的算术 simproc 从 simpset 里的那一份把子目标里的那一份证成 `True`，
    它就做不成规则：`Q z ⟹ g y = z ⟹ Q (g y)`（`g y`、`z` 是 nat）证不出（2026-12-15 量，
    `concept_B2_skeleton_matching_2026-12-14/measure/breakdown/probe2.ML`；proof method 的入口 2026-11-29 为同一件事改用了单独的槽）。
    【Fable agent 2026-12-16 受作者委托定，不改 Isabelle：向作者报告，作者可推翻；
    全文 `concept_B1_forward_half_2026-12-10/fable_solver_premises.md`；已提交（`contrib/concept` 96ced36）】
  - mksimps handler 在包自己的化简之内只告诉搜索；前提有缓存时取存好的结果；否则拆。每条有缓存的前提都取得到。
  - solver 与方法都交"照原样假设下来的前提"；方法证得出的，simp 从带量词的前提也证得出，从不抛异常。
  - `simp only:` 之下 concept 的 mksimps handler 也在（它留在清掉的 simpset 里，`contrib/concept` 36facbe）：simp 假设下来的前提照常拆。
    【Fable agent 的裁定：原先证不出、留下之后干净就留下；concept B2 2026-12-16 照此定，向作者报告，作者可推翻；量的数在文末未签清单第 4 条】
  - 带 schematic 变量的前提也假设下来（stock 的 simp 跳过这种前提；证出的只多不少）。
  - 选项 `concept_fact_solver_in_simp`（默认 `true`）关掉它；selector Simpset 那一处没有开关。
- selector Simpset 里的 solver `concept_condition` 是 unsafe solver，用必须不留条件的搜索证掉 `is_concept_condition` 认的条件：
  平时是 `concept t`，做副本与改写 template 实例的那一遍里是任何 concept 谓词的 fact
  （concept E 的 `NAMED_PREMISE_PLAN.md`，`contrib/concept` 5ac9f93；template 实例见第 40 节）；
  见到带 schematic 变量的条件就不证，从不实例化。
  条件照原样到它这里：selector Simpset 的 subgoaler 不先改写它（第 4 节）。
- 这两个 solver 不产出带条件的改写，因此有三种损失（第一种作者已接受，第 16 节；后两种 Fable agent 2026-12-15 接受，文末第 3 项）：
  - 目标是含 concept fact 的 HOL 组合（如 `(grp K ⟶ cgrp (center K)) ∧ …`）时单用 `simp` 证不出，先打开连接词；
  - 交来的 fact 里 concept fact 作蕴含的前件时，查找表里没有那个后件的样子；
  - 规则的一条前提是结论为 concept fact 的 HOL 蕴含时，关条件证不掉它（写成 `⟹` 与 `⋀` 就由搜索证）。
- 写成含 `concept t` 的合取式的条件不支持。selector Simpset 的等式里 concept 条件是一条单独的前提；`rewrites` 的前提分开存（合取前提的检查在 C 区文件）。

### 7.3 attribute `[[concept_fact "P"]]` 与 `of_concept "P"`

- attribute 作用在 dummy theorem 上，不看传进来的定理；读命题 P（允许 schematic 变量），用 `concept_fact` 证；P 的前提当子目标的前提用（用、也拆）。
- 它与 `r[of_concept "P"]` 共用一个入口；`of_concept` 证出 P 之后像 `xOF` 那样填进 `r` 的第一条 concept 前提，剩下的条件成为结果的前提。
- 还剩条件时不报错，交回 `conditions ⟹ P`：只有一个方案时每条条件是一条前提；几个方案时共有的条件各是一条前提，每个"或"是一条前提。
  每条剩下的条件都带着 P 的前提。
- P 先化成 HHF 再证，证完结论换回 P 的样子；"结论不是 concept fact"按 HHF 最里面的结论判。剩下的条件以 HHF 的样子交回。
  结论换回 P 的样子，对 P 里的 η 与 β redex 也成立（cd413f6）。
- P 总在 schematic 模式下读，不论上下文的模式。P 里写的 `?thesis` 与 `let` 绑的变量指上下文里绑的项。
- 系统的 reader 与包自己的 reader（第 9 节）都读不了 P 时，放出系统 reader 自己的报错，不另写文字。
- attribute 与 proof method 都把前提交给同一个 solver 消条件（6.7），搜索之后不另拿剩下的条件与前提照字面比。
  照字面就是一条前提的条件由 solver 查 fact 的那一步关掉，不受一次关条件的步数上限与目标数上限影响。
  另外，规则留下的变量从 P 的前提取值（8.1）。
- 仍报错的情形：P 完全证不出；在任何方案之前到了目标数上限；P 的结论不是 concept fact。
  找到了方案、但上限打断了收集别的方案时，交回定理并发 warning，只在看得见的位置。
- attribute、`of_concept`、`concept_instance` 判 ambient structure 的前提那一处与 trigger 从不实例化目标的 schematic 变量；
  陈述里的 schematic 变量的意思是"对任何项都成立"。

### 7.4 `concept_instance` 用它的地方

- stage one 用 construction rule 与 selector Simpset。
  写在另一个结构上的子目标没有可用的规则时，拆成定义的公理之前先试一次不留条件的 `concept_fact`，证出就不拆；
  顶上那一步来自同类型 source 的目标、不定义常量的 family 成员的目标也先这样试。
  原则：关于新实例自己的常量的语句照语法拆开，关于别的 structure 的语句交给搜索；那一次搜索不留条件、不实例化，必须一次证完，证不出时不留东西；
  一般的证不出不出 warning，撞上 `concept_fact_goal_limit` 时印 15.1 的 gave up 那一句（`contrib/concept` 13105df）。
  "有没有可用的规则"的判法（下面第三条）不变
  【C 区 2026-12-15，`contrib/concept` 343dd48：Fable agent 受作者委托定，C 区文件第 17 节第 15 项；原文是"不先试 `concept_fact`"；细则在 C 区文件】。
- stage two 对每个剩下的 concept 子目标分别调 `concept_fact`，最大生效距离 0（C 区文件 8.5）；证不出的留着不动；结果可以带"或"。
- stage one 问"这条子目标有没有可用的规则"：一条规则照写出来的样子或经 selector-normalized form 那一步对得上、并且实例化后的前提都不在"正在构造的目标"里（按 selector-normalized form 比，不带假设），就算有。
  补全用实例的等式代值补出来的规则（32.3 关上的）不算。这个问题问的是子目标的 β-η 范式（cd413f6）。
  introduction rule about an arbitrary structure 只算写了 `!`、并且 concept 距离是 0 的（规则的 concept 就是 obligation 的 concept，
  或是它的项 presuppose 的那一个，5.3）；距离更大时不算，obligation 照上面先搜索一次、证不出才拆成定义的公理。规则的 concept 给不给出 obligation 的 concept，照搜索读 entailment，
  user-registered entailment 在内（第 30 节）。不在构造路径上、证不出的前提仍算；stage two 把它留给用户。（细则在 C 区文件。）
- 判 ambient structure 的前提：从 theory 造一个上下文，在那里拆用户的条件（上限常数 50），对 ambient structure 的 concept fact 跑不留条件的搜索（C 区文件）。

### 7.5 Sledgehammer 的 trigger

- `concept_fact` 的 trigger 已合入（`contrib/concept` f81cf15）。名字 `"concept_fact"`；MePo 每一轮用新变得相关的常量调它。
- 【本节以下规则：作者在会话 concept B1 两次令交 Fable agent 用不带倾向的提示讨论
  （2026-12-20 14:01:50 UTC「这六条规则全部跟 a Fable agent with unbiased prompts 再讨论一下」；2026-12-21 09:05:06 UTC「交给 Fable 用不带倾向的提示重新讨论」），
  2026-12-21 13:32:26 UTC「1. 赞同 / 2. 先做 / 3. 好」批准其结论并令写进本节。已实现（`contrib/concept` ba5741a、9f5b980、006d886、ef83925、6e3c0f9）。】
- 候选：关于一个 structure term `t` 的 `C t`，是 `concept_fact` 对这个目标给出的那个结果，条件与"或"照带。搜索失败就不给。它没有自己的表。
- structure term 从这些地方取，含 loose `Bound` 的项不取，也不造实参：
  - 目标前提与结论中闭的 structure term（beta-eta 正规形），即使包含它的前提或结论本身不闭；闭指不含 loose `Bound`；
  - 名字单独就确定的项，在名字相关时：自己就是 structure term 的常量（类型按 MePo 给的类型参数取，是某个 concept 的类型才算），
    不论是 `concept_instance`、`definition` 还是 `axiomatization` 定义出的；类型已知的固定变量。
    带参数的常量不算，它的应用照目标与 fact 的规则取。
    【Fable agent 2026-12-22 定（ef83925 的实现引出：不由 `concept_instance` 定义、只出现在已接受的 fact 里的常量此前从不试）；
    作者 2026-12-23 09:42:08 UTC「这三件准许写进 B 区设计」。】
  - 已接受的 fact 里的项，见下下条。
- 用 `using` 带进来、不含 schematic 变量的 fact 算作目标前提，取项与搜索的假设都包括它们；MePo hook 的 `facts` 给出 stature 为 `Chained` 的 fact（concept 的 Isabelle 树 8085d04 起）。
- MePo 每接受一条 fact，不论 stature，在接受它那一轮之后的下一次调用里，从中取闭的复合 structure term：不含 loose `Bound`、没有 schematic 项变量、自由变量都已固定。
  - 这样的项只在那一次算新，之后当作目标里的项，但只是这些项本身，不走它们的原子子项：fact 里的原子项只按上面"名字单独就确定的项"那条取。
    带 schematic 变量的项从不从 fact 里取。
  - 更早的调用经任何路线走过的项（目标里的项、名字单独就确定的项、更早的 fact 里取来的项，以及它们经 major parent 与沿声明的路径取到的 view）从 fact 里再取到时不算新，
    照下面"每个 `C t` 只试一次"。
    做法：先查目标里的项、更早的 fact 里取来的项及它们经 major parent 取到的 view；
    这一轮新接受的 fact 的项有不在其中的时，再假定相关的常量只有这一轮之前就相关的那些，重算一次第一轮的调用在目标与更早的 fact 里取来的项上会走的项，在其中的也不算新。
  - 【上面两处：Fable agent 2026-12-22 定（对 b4221e1、9f5b980、006d886 的代码评审引出）；作者 2026-12-22 15:13:21 UTC 在会话 concept B1「2. 可以」准许写入。】
  - 已接受的 fact 另外只通过让名字变得相关起作用。
  - 这一轮新接受的 fact 由 hook 的字段 `new_accepted` 给出（concept 的 Isabelle 树 8085d04 起）。
  - 日后用真实的库验证（作者 2026-12-21 13:32:26 UTC「先做」）：已接受的 fact 含目标里没有的闭复合 structure term 的调用少于 1%，
    或引用由此得到的候选的证明少于成功证明的 1/100，就撤掉这一条。
- view：每个项经 major view 的 projection 各层都取；其他 view 只在其 projection 相关时取，从声明它的 concept 出发沿声明的路径走，同类型的 refinement 也算。
- 每个 `C t` 只试一次：
  - `t` 的键下各条目的 concept、它们同类型的 major parent、谓词 `concept`：在 `t` 变得相关的那一轮试，不管谓词是否相关；
  - 其他 concept（类型合适的 introduction rule about an arbitrary structure 的 concept，以及这些 concept 与上一条键下各条目的 concept 经 `rows_in_search` 给出的祖先）：
    在谓词与 `t` 两者中较晚变得相关的那一轮试；
  - 头 MePo 叫不出名字的项（头不是常量、自由变量，也不是由目标的 `⋀` 参数换来的 schematic 变量），从第一轮起就算相关。
  - 键用 `structure_entry_seq` 查 `t` 与它的 selector-normalized form（两者不同时）的，只取类型合适的条目，证的是原来的写法。重复的目标合并。
- 搜索假设目标前提中闭的那些（化成 HHF 范式，其余照写），从不假设结论。目标的 `⋀` 参数作 schematic 变量，不实例化。
  假设之前，把前提与结论里的 schematic 项变量与类型变量一起固定，在每个候选里还原，所以从不印固定的名字。
- 名字是 `[[concept_fact "H ⟹ C t"]]`，不写条件。`H` 是推导用到的目标前提；某次 closing 关掉了条件时取全部前提。
  - 定理就是这个 attribute 对这段文字给出的定理，所以出自只在 `H` 下的那次搜索。那次搜索失败、或 `H` 里就有 `C t` 时，不交这个候选。
- 候选的命题与定理的命题只差 schematic 变量的名字。定理在 MePo 接受候选时才做，名字在 MePo 交回结果时才印。
  `H ⟹ C t` 印不成能读回的文字时，名字用 `[[]]`（第 9 节）。每个 trigger 自己对它文字的正确负责。
- 候选的命题与候选池（hook 的字段 `facts`）里一条 fact 的命题相同时照交：trigger 不拿候选去比候选池，也不去比已接受的 fact。
  - 例：`given: gr base` 登记为 `[concept_intro]`；`base` 变得相关时 trigger 交 `gr base`，名字是 `[[concept_fact "gr base"]]`，与候选池里的 `given` 是同一句话。
  - MePo 只在候选之间去重；两条都被接受时，这句话占 `max_facts` 的两个名额。
    这是 hook 的设计里作者已接受的后果，去重交给下游（`contrib/sledgehammer_fact_trigger` 的计划 4.3 与第 8 节第 3 条）。
  - 下游：Sledgehammer 合并结果的那一步（`mesh_facts`）按命题（`aconv`）去掉一份，留下 MePo 的次序里靠前的那一份。
    靠前的通常是候选：候选按当前 theory 的 fact 计，排在从别的 theory 导入的那一份之前，除非那一份的加分高于 0.25
    （局部 fact 0.55，假设 1.05；`[simp]`、`[intro]` 的 0.15 不够；从 `sledgehammer_mepo.ML` 106–119、578–579 读出）。
    所以库里的 instance 的证明文字通常引 `[[concept_fact "ring int_ring"]]` 而不是 `int_ring`；局部的假设留局部的名字。两种都能重放。
    只有 MePo 给出结果时（如 `fact_filter = mepo`），空出的名额不补；MaSh 也给出结果时，并起来再取 `max_facts` 条，空出的名额照常由排在后面的补上
    （后一种从代码读出，没有实跑）。只差 schematic 变量的名字的两句话不算同一句。
    不指定 `fact_filter`、MePo 与 MaSh 都给出结果时另给的两份 fact 表 `mepo`、`mash` 不去重（`mepo` 里两份都在）；
    MePo 自己的结果里两份都在；auto_sledgehammer 留下的那份表里每句话只留一份
    （`contrib/auto_sledgehammer/library/sledgehammer_solver.ML` 1659–1675，a38fd1d）。
  - 量到的大小与没有取的做法见文末第 43 项。
  【Fable agent 2026-12-23 定：照现在这样，不改 trigger、不改 MePo
  （本节"名字单独就确定的项"那条的修改引出，`CONCEPT_TRIGGER_NAMED_CONSTANTS_PLAN.md` 第 4 节的 C3）；
  作者 2026-12-23 09:42:08 UTC「这三件准许写进 B 区设计」。
  2026-12-26 审查后由一个专门的 Fable agent 复查：维持
  （`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/DB5/REPORT_fable_2026-12-26.md`）。】
- 搜索抛异常时丢掉这个候选；trigger 自己从不抛异常。
- Sledgehammer 的 `del:` 只是不让那些 fact 被选上，管不到 concept 的 intro table；
  trigger 的候选可能用到被 `del:` 掉的 `[concept_intro]` 规则，proof method `concept_fact` 本身也一样。要把一条规则排除出 concept 的推理，用 `[concept_intro del]`。
  【Fable agent 2026-12-22 定（auto_sledgehammer 的测试 Test_Concept_Preprocessing 引出）；作者 2026-12-22 15:13:21 UTC 在会话 concept B1「2. 可以」准许写入。】
- auto_sledgehammer 照 Sledgehammer 的办法用 `ATP_Util.strip_subgoal` 取目标的前提与结论（`contrib/auto_sledgehammer` a1c2afd）。
  目标的 `⋀` 参数换成自由变量，提到这些参数的前提不再因此含 loose `Bound`。

## 8. 实例化

### 8.1 规则留下的变量

- 规则留下的变量：规则的前提在匹配之后还有、目标里没有的项变量与类型变量。只出现在 concept 前提里的变量留着 schematic。
  搜索不给它取值：它在那条前提的目标里是固定的，只有对每个值都成立的规则关得掉那个目标，手上关于某一个值的 fact 关不掉
  （8.2 讲的只是交给 `concept_fact` 的那个目标自己的变量）。所以补全与 3.6 不造这种规则（33.1）；
  拆开得到的与用户登记的照存（33.1 末条），如嵌套实例的声明拆出的 `group (group.sub ?x ?x1) ⟹ monoid (group.monoid ?x)`。
- 它们照 Isabelle 自己的做法取值：提到这些变量的条件先在写出来的合取处拆开，按"同在一条前提里"连成组，
  每个合取支作为同一个证明状态的一个子目标，按规则里的次序交给这次调用的 condition solver，像 simp 解一条条件改写规则的条件；
  变量不固定，由合一取值，解不下去就回溯，取第一个解。
- 值只来自查找表与前提里的 fact，从不来自规则；取到哪个值随 fact 的先后而定。
- 这些条件全部解掉才用这组值，所以交给用户的条件里不出现它们挑的项。
  例外：值位置上的变量在关实参等式时从 fact 取值（下一条），留给用户的条件里就会提到这个项：
  目标 `cgrp (skh G S)`，手上有 `S = mon.carrier K`，规则 `Ph ?H ⟹ cgrp (skh ?G (mon.carrier ?H))` 取 `?H := K`，留下 `Ph K`
  （`CONCEPT_SKELETON_MATCHING_PLAN.md` 2.2；`contrib/concept` 95753fc；`Skeleton_Matching_Test.thy` 241–260）。
- 实参等式（5.10）同样：两边都含变量的那种由 closing 当场去证，规则在值位置上的变量由此取值，值仍只来自 fact；
  关不上时这一步不成，等式不会作为条件留给用户。
- 什么时候做：变量出现在某条 concept 前提里的那几组在匹配时做，因为它们的值决定提出哪些目标；别的组在惰性的"试条件"里做（5.6）。
- 再取下一个解，只要它给出 concept 前提的另一个实例（只差 η 的不算另一个，cd413f6）；只有上限让它停。到上限时，已经取到的解留着。
- 取了值的 concept 前提必须不留条件地解出；"必须不留条件"这一位是目标的键的一部分。
- 选项 `concept_fact_instantiate_rule_variables`（默认开）由最外层的搜索读一次。
- 每取一个解、每一步取值各算一个目标。
- attribute、`of_concept` 与 trigger 也从 P 的前提里取值，与别的入口一样。
- 例：规则 `comm_group ?K ⟹ iso ?K (f ?G) ⟹ comm_group (f ?G)`，目标 `comm_group (f G)`，上下文里有 `iso H (f G)` 与 `comm_group H`：
  `iso ?K (f G)` 交给 solver，与 `iso H (f G)` 合一，`?K := H`；`comm_group H` 作为目标不留条件地解出。

### 8.2 目标自己的 schematic variable

- `concept_fact` 像 `assumption` 那样，拿目标与证明里已有的 concept fact 合一，由合一实例化目标的 schematic variable；
  从不由 `[concept_intro]` 规则、theory 里的 fact 或查找表来实例化。
- 各调用方：proof method 默认实例化，写 `(no_inst)` 时不；用户 simpset 的 unsafe solver 总是实例化；safe solver 从不；`concept_condition` 不实例化；ML 调用方自己选。
- 在一个子目标上：不实例化、或结论里没有 schematic 变量时，照原样搜（变量固定）。
  否则先照原样搜，不留条件证出来了，这就是唯一的结果；然后是由 fact 得到的各组值，每组是子目标已关掉的一个证明状态；
  可以留条件、照原样得到的是带条件的结果时，它排在最后。
- 例外：用户 simpset 的 unsafe solver 上，改写规则的一个条件，若它至少有一个 schematic 变量不出现在 simp 改写的那个项里（规则自己的变量），就不照原样搜。
  - 一条 fact 给 simp 改写的那个项里的变量取了值的证明状态不要：simp 在那里丢掉这条规则（原先因此丢了后面的 fact）。
  - 原先只在变量全是规则自己的时候不照原样搜（c1e876b）；改成至少一个是 `contrib/concept` 2085431，作者批准（B1 转述）。
  - 先看表里没有前提的一行能否沿 parent 边照原样给出它，同匹配时消 concept 前提（5.1）；不能就由手头的 fact 给它的变量取值，出处与次序同下；再不能就证不出。
  - solver 从证明状态认出这种条件：simp 在实例 `条件 ⟹ lhs ≡ rhs` 上证规则的条件；登记过的 relation R 的规则是 `条件 ⟹ R lhs rhs`，R 自己的变量与项的变量同算。
  - 原因：这种条件问的是"有没有某个值"，照原样搜就是对每个值去证；误标 `[simp]` 的一条规则必须无害
    （例：`group (subgroup H) ⟹ x ∈ H ⟹ x ∈ carrier` 在每处匹配都问 `group (subgroup ?H)`）。
  - 照旧的：变量来自项的条件；simp 被调用来证的那个目标；proof method；safe solver；ML 调用方。
  - 【作者在 concept B1 会话（B1 转述）2026-12-31「但我决定支持在 simplifier 的 concept fact simproc/solver 中做你这个降级，我们这是混沌系统，TAT 很可能不小心错误标记了 `[simp]`」、
    「好吧，降级就按这个范围做」，提交「通过了就批准」；`contrib/concept` c1e876b】
  - 还没写进来（B1 那边待定）：一般的原则、表里带定不下的变量的行。
- 值的出处，各连同它沿 parent 边与 view 给出的：子目标的前提（含 `using` 交进来的）；simplifier 的前提；上下文里的 concept fact（有 mask 的在 mask 成立处）。
  目标处展开 item rule 也给出值（第二部分）。
  子目标的一条前提自己带 schematic 变量时也算：它与目标在证明状态的变量里做 resolution，像 `assumption` 那样；只有这条前提才有的变量也可以被取值。
  高阶的前提上可能印 Isabelle 的 "Unification bound exceeded"，与 `assumption` 一样。
  （代码照这一条做是 `contrib/concept` f7de140 起；包自己假设的前提同时改成在用到它们的上下文里声明为假设（`Thm.assume_hyps`），
  selector Simpset 里的 procedure 因此可以用 `Goal.prove` 从它们证，这一处没有代价。）
  给目标的变量找值时不读 user-registered entailment（31.7 第 4 项）。
- 带前提的 fact 也给值，排在所有不带前提的后面，彼此次序同下：
  - fact 的结论给值；结论没有定下目标的某个变量时，带这个变量的前提由手头的 fact 关掉；
  - 然后目标在这组值上由平常的搜索证；
  - 只在外面没有搜索时这样做：在一次搜索之内，fact 自己的实例可能正是那次搜索在做的目标，它的搜索放弃，整个 solver 随之结束。
  - 代价：每条对得上、前提却证不出的 fact 白做一次搜索；手头 1、5、20、50 条这样的 fact 时一问 0.8、3.2、20、110 毫秒。
  - 限制：目标的类型变量若不在任何 schematic 项变量里，带前提的 fact 不给它值；在某组值上的搜索停在上限时不告诉用户。
  - 【作者 2026-12-31 签收（B1 转述），限制在请批时告诉了他；`contrib/concept` 2085431】
- 值可以依赖子目标的参数，同 method `rule`（`Drule.lift_all`；2085431）。
- 次序：子目标的前提，simplifier 的前提，上下文里用户陈述的 concept fact，再是 assumption destruction 给出的；
  同一出处里经过的 parent 边与 view 少的在前；再按位置（子目标的前提从第一条起，simplifier 的前提照它的列表，上下文里的 concept fact 新的在前）。
  【作者 2026-12-06 在 concept B1 会话（B1 转述，`concept_B2_decision_ledger_2026-12-10/ledger.md` 702）「统一地，拆解出的一定比用户直接提及的次优先」；
  `contrib/concept` 1a28c07】
  目标的写法与 selector-normalized form 不同时，每个候选先照写法试、再经 selector-normalized form 试。
- 不带前提的候选与子目标做 resolution；只采用直接关掉目标的那组值；不为它起搜索（带前提的见上）。两个出处给出的相同证明状态只出现一次，只差 η 的也算相同（cd413f6）。
  为目标的变量取值不经过 `run`：仍先照写出来的样子试目标，再经它的 selector-normalized form 试。
  后续的结果供回溯（`back`、`,`、`by`、simp 规则条件里的 `DEPTH_SOLVE`、`auto` 的主循环）。
- 上下文里的 concept fact 按 concept 存，一行一个定理；写法与 selector-normalized form 不同时写法那一行在 selector-normalized form 那一行前面；
  用户陈述过的（进过 assumption destruction 的 fact、它的一部分或两者的 selector-normalized form）在拆出来的前面。
- 一条让 selector 化简的条件证得出来的规则或实例，会改变已有 fact 的 selector-normalized form，新的 selector-normalized form 可能多给出一个值，排在已有的值后面。
- 几组值都对得上时不发 warning。
- 后果（第 16 节）：`auto` 的第一段与 `simp_all` 不回溯，原来能过的证明可能失败；
  补救是写出实例、让 `auto` 自己打开存在量词，或 `using r [[concept_fact_solver_in_simp = false]]`。
  代码照"带 schematic 变量的前提也给值"做之后（f7de140），今天能过而会失败的证明是下面几种，都在手工打开目标（`exI`、`conjI`、`impI`）之后，
  一条带 schematic 变量的前提沿 parent 边、view 或作为合取的一支给出目标时：
  - `simp_all`、`auto`：值现在来自前提（`?z := G`），原先来自上下文（`H1`），另一个子目标 `gi_q ?z` 于是留成 `gi_q G`；
  - `apply simp` 或 `apply concept_fact` 之后接 `rule q`；
  - `concept_fact` 原先留下一个条件、现在把目标关掉了，下一步没有子目标可做；
  - 原先没有任何东西给值，用户下一步用 `erule` 自己选；
  - `(concept_fact | erule r)`，现在第一支成功了。
  不受影响的：连在一个 method 里的几步、`by`、`fastforce`、`clarsimp`、对整个目标的 `auto`、写出来的值。
  多常见：库上 4,236 次调用里 0 次，包原先的测试 583 次里 0 次。
  【作者在 concept B1 会话（B1 转述）2026-12-26 15:47:34 UTC「F1、F3 这一批 签收，可以提交并推送」，
  摆给他的是 B1 13:38 UTC 的代价与约 15:38 UTC 的说明（这是 8.2 本来就写着的后果）；上面各种情形是 B1 转来的内容。】

## 9. Sledgehammer 里的文字 `[[concept_fact "P"]]`

- Sledgehammer 里每条 concept fact 都写成 `[[concept_fact "P"]]`：印出命题，再读回来。没有 OF 链，没有名字表达式。
- 搜索里的步（`concept_entailment` 的一步、"或"的结果）也照样写成 `[[concept_fact "P"]]`。
- 打印分四级，一级不行试下一级：系统的打印；开 `show_types`；开 `show_sorts`；包自己的完全写明的打印器，由包自己的 reader 读；再不行就放弃。
  读回的项与原项比较时不计 α、β、η。
- 前三级就是系统的打印在这个上下文里印出来的样子：concept 的 notation 不关；上下文里已经开着 `show_types`、`show_sorts` 的那一级跳过。
  印出的文字读不回原项的那一级不取，试下一级；第四级本来就不用任何 notation。
  印出的文字随上下文里生效的 notation 变：存下的证明文字在那里的 notation 变了以后重放时可能读不回，那个证明就重新搜。
- 第四级仍是标准的 lambda 语法，完全写明：常量写全名（所以一定带点），多态的常量标类型；变量标类型，名字不带点；
  约束变量与自由变量改名分开；打印器与 reader 不做推断。
- 名字不带点的常量多态时印 `(CONST name :: type)`，不多态时印 `(CONST name)`。
- 它放弃的情形：没有固定的自由变量与某个固定变量的外部名字同名；带点的自由变量或 schematic 变量名；不是标识符的名字；
  没有固定、没有声明的自由变量与一个读得到的常量同名；certify 会改变的项。
- 重放时先用系统的 reader，读不了再用包的。
  性质：系统 reader 读得了时，读出的与包的 reader 读出的相同，也与打印前的项相同（不计 β、η、α）；
  打印时当场用两个 reader 各读一遍查这一点，系统 reader 读成了别的就算印不出。
- 读命题与读项的两个函数交回 option，不抛异常。
- 打印器与 reader 是通用的，在 Performant_Isabelle_ML 里；concept 依赖它。
- 印不出读得回的文字时，候选照常交，名字印成 `[[]]`（dummy theorem），用它的证明因此失败。
- 印名字时把 P 自己的 schematic 变量改名避开绑定的名字（例 `?thesis1`），在 schematic 模式下印。
- 以后的事：`[[concept_fact "P" key]]`，推导存在 proof store 里，文字仍自足，缓存没命中时重搜。【待定：key 的格式】

## 10. proof method 与 concept 前提

- 没有 proof method 自动消 concept 前提：它们留成子目标，排在前面，不带 case 名。
  concept 前提按内容认出；`erule`、`drule`、`frule`、`cases`、`induct`、`coinduct`、`case_tac`、`induct_tac` 用一条规则之前（`[elim]`、`[dest]` 在登记时）把它们挪到其余前提之后，
  好照常选 major premise，方法结束前把它们留成的子目标挪到最前；`rule` 与 `OF` 是 Isabelle 原样，照规则的次序；
  `consumes` 把它们算在内。
- attribute `[forward_format]`（concept 的 Isabelle 树 6d17210，`rule_cases.ML`）把一条规则的 concept 前提挪到它消耗的自己的前提之后，结果带标记 `forward_format`，
  包用 `Rule_Cases.is_forward_format` 认。消耗的前提：有 `consumes` 或 case 名的按条数；都没有时，elim 形状的规则取第一个 case 之前的，其余规则取全部。
  有 `consumes` 的，存的条数改成挪过之后到那里的条数；case 名、名字等其余标记不变；用在已挪过的规则上不变。写在 `consumes`、`case_names` 之后。
  【设计：B3 的 Fable（`concept_B3_activation_2026-12-24/forward_format_fable.md` §1）；作者 2026-12-31 准提交（B3 转述）】
- 规则上存的 `consumes` 是规则开头被消耗的前提的条数（Isabelle 的 major premises），开头的 concept 前提算在内，在用 attribute 时化成绝对的；块里的 attribute 在导出之后才用；
  只有重新登记一条已带 `consumes` 标记、导出时多了一条前提的定理，才加 1；case 名不变。
  - 块存下的规则有 case 名而没有 `consumes` 标记时，也存上条数，就是 `Rule_Cases.concept_get` 对它读出的那个数
    （没写的条数当作 0，再算上排在最前的 concept 前提）；读出 0 的不加标记。
    实现在 `contrib/concept` 5cb9cb2（concept A）：`Global_Facts.store` 里排在一条 fact 自己的 attributes 之后的一步 `concept_consumes`；
    测试在 `Block_Attribute_Test` 的 BA11 与 `Methods_Test`。
    例：`mon` 的块里的 `split0 [case_names is_e not_e]` 存成 `consumes 1`。
    这样 Isabelle 自己的读法（`Rule_Cases.get`）与 `concept_get` 对每条带 case 名的块里的规则读到的一样。
    两种标记都没有的规则仍然没有标记；已带 `consumes` 标记的照上面；case 名不变。
    【作者在 concept A 会话（concept A 转述）2026-12-25 约 10:05 UTC「同意，存成 consumes 1」；同一轮里他否决了给每条导出的规则都加标记】
    - 排在最前的 concept 前提是规则自己的、不是导出时添的，也一样：theory 层的引理 `mon T ⟹ (x = e ⟹ P) ⟹ (x ≠ e ⟹ P) ⟹ P` 带 case 名、没有条数，
      块里 `lemmas again = …` 把它存成 `consumes 1`；实例的 context 里这样的一条引理同样。
      【作者在 concept A 会话（concept A 转述）2026-12-25 10:54:07 UTC「1. 同意」】
    - 接受的后果：这样存下的规则，以后另写一条 `cases pred:`、`induct pred:` 或 `coinduct pred:` 的声明时，留着存的那个数，不取这条声明的默认值
      （`Rule_Cases.concept_default_consumes` 只在没有 `consumes` 标记时放默认值）。
      例：`mon` 的块里 `lemma memE [case_names same]: "x ∈ car ⟹ (x = x ⟹ P) ⟹ P"`，之后 `declare memE [cases pred: Set.member]`：
      改之前规则没有标记，声明放 2（concept 前提与 `x ∈ car`）；现在存的是 1、仍是 1，`x ∈ car` 落进 case 里。
      不受影响的：写在引理自己的 attributes 里的 `pred` 声明（它在存条数之前做）；写了 `consumes` 的规则；`inductive` 的规则；
      `fun` 的 `induct` 与 `cases`（没有 major premise）。用户的办法：在块里写 `consumes 1`，或把 `pred` 声明写进引理自己的 attributes 里。
      没有取的：从规则的形状算条数（结论与规则相同的前提算 case）；排在前面的带名字的 side condition
      （`[case_names fin base step]: finite A ⟹ P {} ⟹ … ⟹ P A` 的 `finite A`）会被当成 major premise，名字错位。
      【作者在 concept A 会话（concept A 转述）2026-12-25 11:49:24 UTC「好吧，那我接受」】
  - 【待定】theory 层在一条带 concept 前提、没有 `consumes` 标记的规则上写 `case_names`（如 `lemmas r = split0'[case_names a b]`）：
    仍然只有 case 名、没有条数，导出看不到它。作者定的只是导出。
    同一个根的另一处：块里 `declare r [case_names a b, 某个 named_theorems]`，排在 `case_names` 后面的 attribute 登记进去的那一条没有条数
    （存条数的那一步在一条 fact 的所有 attributes 之后）；`cases`、`induct` 登记时自己带着算上 concept 前提的条数，不受影响。
    一个没有定的办法（concept A 提）：让 concept 树的 `case_names` 自己在带 concept 前提的规则上存上条数，两处都盖住。
    另一个没有定的办法（concept A 提，对着上面"接受的后果"）：concept 树的 `concept_default_consumes` 在规则的标记只数了排在前面的 concept 前提
    （没有消耗规则自己的前提）时也放默认值，只对有这种前提的规则；上例的 `memE` 又得到 2，不从形状猜。
    与 stock 的一处不同：先写 `consumes 0` 再写 `pred` 声明的，得到默认值。两个办法改的是同一个函数，同一次 Pure 重建。
    - 有一个用到它的地方，所以这一项不是可做可不做的：template rule 由引理自己的 attributes 里的一个 attribute 声明（`lemma l [case_names …, template …]`），
      它排在 `case_names` 之后、存条数的那一步之前，登记的规则没有条数；块的各层上的声明根本没有那一步。
      规则 `⟦mon ?S; is_e ?S ?x ⟹ ?P; ¬ is_e ?S ?x ⟹ ?P⟧ ⟹ ?P` 带 `case_names is_e not_e` 时，它的 instance 丢了 `is_e` 这个名字
      （B3 在替身上跑的，`concept_B3_activation_2026-12-24/concept_integration_fable.md` 第 6 节第 1 项；concept A 对着代码核过这个读法）。
      作者对 template 的要求是 instance 留着它的 case 名（B3 转述，2026-12-25 09:41:02 UTC）。
    - 补它要两个办法一起：只让 `case_names` 存条数的话，引理自己的 attributes 里的 `[case_names c, cases pred: P]` 今天给出对的数，
      那时会停在存的那个数上（上面"接受的后果"的那一种）。
    - 做了之后 concept A 的那一步只为经 `Rule_Cases.save` 来的标记留着（块里重新登记的 fact），或者去掉。
    - 今天用户的办法（读代码得出，没有跑）：在 `template` 之前写 `consumes 0`。
  - 用户写的 `[consumes n]` 里，n 数的是不是 concept 前提的前提；attribute 把它换成存的条数：
    第 n+1 条这样的前提之前的前提条数，这样的前提不到 n+1 条时是全部前提的条数。所以排在前面的 concept 前提总在 `consumes` 之内。
    负数 n 从后往前只数不是 concept 前提的前提，最后 −n 条是 case：存的是它们之前的前提条数（concept 的 Isabelle 树 6d17210 起；
    之前照 Isabelle 原样从全部前提的末尾数，规则末尾有 concept 前提时会把一个 case 算进消耗）。
    没有 concept 前提的规则照 Isabelle 原样；`inductive` 与 `function` 标的是负数，块里在导出之后才化成绝对的，把前面的 concept 前提数在内，两种数法得数相同。
    【B3 的 Fable 定（`concept_B3_activation_2026-12-24/forward_format_negative_consumes_fable.md`），作者 2026-12-31 准提交（B3 转述）】
  - 没有标记的规则读成 n = 0：开头的 concept 前提在 `consumes` 之内。
    `[cases …]`、`[induct …]`、`[coinduct …]` 给没有标记的规则补默认个数（type 的 0、pred 的 1）时照同一种换算。
  - 所以从 locale 搬来的 `[consumes 1]` 不用改。
    A rule with a concept premise in front takes its chained facts as in a locale: `using assms by (induct rule: f.induct)` needs no change,
    and the concept premise is the first subgoal (concept tree 91137c7).
    theory 层照存的条数、把 concept 前提也数进去写的 `[consumes 2]` 会被读成两条不是 concept 前提的前提
    （E 区的测试 `Theory_Notes_Test.thy` 里有一处，这一节的实现进树时由 E 区改）。
  - 这是 light_locale 的树里的做法，作者 2026-11-10 定"不自动消"时保留下来的
    （`concept_unary_s7_no_discharge_report.md` 第 2、3 节，"`consumes` 的计数"在留下的清单里）；Minilang 的 `CASE_SPLIT`、`INDUCT` 照它数被消耗的前提（`contrib/Isa-Mini/library/proof.ML` 的 `prepare_rule`）。
  - In `cases`, `induct`, `induction`, `coinduct` and `nominal_induct`, chained facts fill the premises the rule consumes, from the left.
    - A concept premise takes `_` or a fact that concludes a concept fact (with premises or none); such a fact goes to the concept premise it meets,
      and if it does not fit, the method fails there as in Isabelle.
    - Any other chained fact passes over a concept premise, which is left as by `_`, and goes on to the next premise.
      Only concept premises are passed over: at any other premise a fact is filled as in Isabelle.
    - Concept premises left unfilled become subgoals (the first item of this section).
      - In a structured proof, `using h proof induct … qed`, that subgoal has no case, and `qed` alone does not prove it (it tries only the subgoals' own assumptions).
        Prove it first, `show "C 𝒮" by (rule C_axiom)`, or at the end, `qed simp`.
        This is the owner's decision of 2026-11-10 that no method discharges a concept premise (`concept_unary_s7_no_discharge_report.md`, D1, D2, D4);
        found by concept migration on the algebra library, written by concept A.
    - `_` is still written in front of a concept fact meant for a later concept premise (`_ h a`).
    - A fact whose conclusion has a schematic head (`?P`, `?P x`, `PROP ?A`) concludes no concept fact and passes over a concept premise like any other fact.
      To put it there, instantiate it so that it states the concept fact (`FalseE[OF f, of "C 𝒮"]`), or give it to the rule with xOF.
    - A chained `_` is never taken as a rule and is skipped when a rule is picked; a `_` beyond `consumes` is dropped, not inserted into the goal.
    - `rule`, `erule`, `drule`, `frule` with chained facts, `OF` and xOF fill by position.
    - Minilang reads the chained facts as the methods do, through `Rule_Cases.concept_consume_facts` (INDEX 5.5).
    - 【the owner 2027-01-01 03:46:58 UTC in concept A's session: 「好的，赞同」; decided by Fable agents,
      `concept_A_inductive_set_induct_2026-12-31/induct_fable_decision_report.md` and `schematic_head_fable_decision_report.md`;
      concept tree 91137c7, tests `contrib/concept` 466d9b5】
- When `cases` or `induct` picks a rule itself, a rule is keyed by its first premise that is not a concept premise;
  among the chained facts, `_` and the facts that conclude a concept fact (with premises or none) are skipped, and the first other fact picks, as in Isabelle.
  没有这样的前提，或它的 HHF 结论的头是 schematic 变量（这样的键对上每条 fact）时，键是 Isabelle 的 major premise（`Thm.major_prem_of`；
  `Concept.major_prem_key`）。
  - 键在登记规则时算定。concept 的谓词在定义时就进 concept 的表，先于 header 里各条假设的 attribute；更早登记的规则说不到它，所以不必在查找时重算。
    header 里的规则因此与块里的同一条规则一样，按第一条不是 concept 的前提作键（A 区 4.1、4.5）。
    【作者 2026-12-23 04:38:04 UTC「可以」；登记时机由 concept A 改（`contrib/concept` 7f0cb6f）】
  - `cases` 的实例化对齐不是 concept 前提的前提里的变量，跳过结构变量；`params` 的第 i 个表改第 i 条不是 concept 前提的前提的参数名；
    几条规则合并成一条时，`consumes` 之内的 concept 前提留作共用。
- major premise（`erule`、`drule`、`frule`、`[elim]`、`[dest]`、`inductive_cases` 用的那一条）取第一条可选的、不是 concept 前提的前提；
  elim 形状的规则里，结论正是规则的结论变量的前提（`(A ⟹ ?P)`）不可选；没有可选的，取最后一条 concept 前提（规则消去的就是这条 concept fact）。
- 认 concept 前提照第 0 节的定义：`⋀xs. H₁ ⟹ … ⟹ C' t'` 里有一个 `Hᵢ` 的结论是 concept fact 的不算。
  `Concept.concept_positions` 照此；xOF 用的 `Concept.is_concept_prop`（索引 5.5）不变。
- 这一节里链进来的 fact 与 `_`、键的两条子项、major premise 与认 concept 前提这几条，是移植进 concept 的 Isabelle 树之前照 light_locale 的树里的做法写明的
  （concept A1 2026-12-16 问；清点在 `concept_A_b10_methods_2026-12-16/inventory.md`）【concept B2 2026-12-16 定：向作者报告，作者可推翻】。
- `inductive_simps` 在块里可用，在定义谓词的块里、在 theory 层用全名也可用（concept 的 Isabelle 树 75e3a7f，concept A 改，A 区 7.9）：
  存等式的 net 收下前提全是 concept 前提的等式，以结论作键；在命令所在处 simp 证得了的 concept 前提去掉，其余照留（theory 层留一条）。
  在那之前它在这些地方都失败（`equations matching pattern … is not unique`，其实是一条也没找到，`concept_A_inductive_simps_2026-12-31/investigation_report.md`）。
  `inductive_set`、`coinductive_set` 在块里也给出集合形式的规则（同一提交）。
  `inductive_cases` 对着 major premise（concept 的 Isabelle 树 083d286 起，concept A1 实测）：块里得到的规则开头带着 `C ?\<S>`；
  theory 层用全名时 concept 前提排第二（`⟦pr ?S (…); mon ?S; …⟧ ⟹ ?P`，同一报告）。
  在那之前它照 Isabelle 原样对着规则的第一条前提，也就是 concept 前提，失败。
- 除了 `concept_fact`，没有 proof method 自动实例化结构变量，`cases`、`induct`、`coinduct`、`case_tac`、`induct_tac` 都不。
  没有固定的 `?S` 照 Isabelle 原样留着 schematic；用户写 `using group_axiom` 或 `rule: r[of \<S>]`。
  出 case 的方法在 schematic 变量上留下的是 Isabelle 自己的报错，包不另加检查。
- `rule`、`erule`、`drule`、`frule` 与 `OF` 不查表，也不关 `C \<S>`：每条 concept 前提都成为一个新子目标。

## 11. assumption destruction

### 11.1 两个阶段与钩子

- 第一阶段拆开：合取、`∀`、用 `[concept_extraction]` 登记的规则、实例的 structure term；拆到的每条 concept fact 进 intro table。第二阶段 activation（第 12 节）。
- assumption destruction 挂在上下文索引一条 fact 的那一处（`Proof_Context.Indexed_Facts`）；
  每条 header 假设都经过它，用那一刻看得见的规则。它不绑任何名字。
  挂上它的是 template rules 包：包在那一处调 concept 记录的字段 `indexed_facts`（第 40 节）。
- 去重用一个"已处理过的命题"的集合。系统自己记下的 fact 带一个标记。
  同一条 fact 再交一次时，若上下文在两次之间学到了它的化简要用的东西，第一阶段可能再跑一次。
- 只有一个接口函数。一个参数选额外的工作：`safe_intro`，第一阶段得到的不带前提的 concept fact 成为上下文的 safe introduction rule
  (with each entry without premises that strengthening gives it, new to the table or not; below)，只在上下文里交给包时设（第 24 节）；
  `masked_entries`，simp 收进来的条目带它的 mask。assumption destruction 不做 notation（INDEX 3.2），不起名字。
  - Which rules `safe_intro` adds: each concept fact of the first stage that has no premises, and each entry without premises that strengthening gives that fact (3.6):
    the companion `D u`, whether it takes the fact's place or stands beside it, and the base fact `concept u`.
    Whether the intro table had the entry before does not matter; `Classical.addSIs` passes over a rule that the context has.
    So the rules are read off the fact in the form it has when it is handed over, not off the table.
    - Example (`zq` an instance declared as `cgroup` under a condition, `rq: Rq ?G ⟹ group ?G [concept_extraction]`, `hg` a concept with the view `g :: group`):
      after `hg (mkhg zq)` and `Rq zq`, in either order or as one conjunction, `group zq` and `cgroup zq` are safe introduction rules;
      `fast` proves `cgroup zq`, and `blast` proves `Pc zq` with `cgroup ?G ⟹ Pc ?G [intro]`.
      Likewise where the two facts are the assumptions of two nested blocks, and where the table of the theory had `cgroup zq` before the proof.
      Until this change an entry of strengthening was added only where it was new to the table:
      after `hg (mkhg zq)`, whose activation stores `cgroup zq`, `Rq zq` gave `group zq` alone.
    - As before: an item that an activation stores is no `[intro!]` (section 25; after `hg (mkhg zq)` alone `cgroup zq` is none);
      a fact or an entry with premises is none; none is added at a place (31.2).
    - Still dependent on the order, for the classical reasoner alone:
      - the writing: the rule is the fact in the form it has when it is handed over, and the entries are those of that form.
        A fact that later closes a condition of the form changes neither: what section 25a gives then has the condition as a premise.
        `hm (mkhm (mpair (group.monoid zq) zn))`, then `Rq zq`: the rule is the fact as written; in the other order it is `hm (mkhm (mpair zm zn))`.
        `fast` proves the writing that is the rule; `concept_fact` proves both in both orders (25a).
        `hg (mkhg zq)`, then `comm_monoid (group.monoid zq)`: the fact is formed as `comm_monoid zm`, which has no entry at `zq`;
        in the other order `cgroup zq` stands beside it and is a rule.
      - the limit's edge (13.3).
    【A Fable agent decided it by the owner's delegation (2027-01-02 「交给 Fable agent 自决」, earlier 「可以修」);
    report and runs in `concept_reasoner_next/p3_intro/` (`DECISION_fable_2027-01-02.md`); the owner approved writing it in (2027-01-02 「可以」).
    Not implemented yet (38.1); the cost is in section 39】
  一个参数说是在哪一处调的，定上限与记什么（13.4）。
  （记录 `destruct_work` 另有一个 field `notation`，从没有地方读，各处都给 false；是 B 区要清掉的死代码。）
- simp 的本地假设与 proof method 子目标的前提，在登记时立刻拆，不惰性；只留 concept fact，不是 concept fact 的 `if` 条件丢掉，不成为 simp 规则。
- destruction lemma 只为 assumption destruction 服务，按 `concept_instance` 定义出的常量索引；不自动登记进推理。parent rule 不参与语法解析。

### 11.2 simp 收进来的前提

- simp 收作本地假设的前提，`concept_fact` 看得见：一个通用的、按模式的 mksimps handler 把它们临时登记进 intro table，只在那条前提所在的那次化简的上下文里。
- 把 simp 收进来的前提交给 assumption destruction 的 mksimps handler 只有一个：模式 `Trueprop ?P`，负优先级，清空 simpset 时留着（`kept_by_clear_simpset = true`，`contrib/concept` 36facbe），所以 `simp only:` 里也在；
  包加载时一次加进 theory 的 simpset 与 selector Simpset。
  把 simp 规则先化成下层的写法的那一步另装在 mksimps 上（`concept_normalize`），只在用户的 simpset 里（类型层文件 7.2）。
  前一个 handler 排在 `concept_normalize` 之前（`concept_normalize` 的优先级更低）：它对上下文做的事只有交出规则才留得住，
  所以它交出的是排在它后面的那些 handler 给的规则；带 hyps 的定理与前提因此也化成下层的写法。
- 头既不是 concept 谓词、也没有 `[concept_extraction]` 登记的规则对得上时，它什么都不做（规则在调用时查）；没有 hyps 的定理也不做；
  否则调 assumption destruction。带前提的定理同样拆。
- selector Simpset 化简时收进来的前提只告诉搜索：不拆、不做 activation、不用 `[concept_extraction]` 登记的规则。
- mksimps handler 收带 schematic 变量的 `C t`（由剥 `∀` 与 `⋀` 来）；这样的规则改名分开，只用匹配加一次性的实例化，从不用合一。

### 11.3 何时拆证明里的 fact

- `auto_concept_extraction` 默认关；TAT 的 base 在移植之后打开它【作者 2026-12-27 14:04:17 UTC 在 E2 会话「赞同 TAT base 里保留 auto_concept_extraction 打开」】，
  TAT 的 base theory 现在还没有设它；
  Minilang 在选项关着时对每批新 fact 做一次带 `extract_concepts` 的无名 note（`extract_concepts_for_minilang`；Isa-Mini 05c0050；第 22 节）。
  关着时证明里的 fact 只经 `[extract_concepts]`、`[concept_intro]` 与 `extract_concepts` 交给包（细则在第二部分）。
- 拆一条 concept fact `mon S` 不把祖先的、不带前提的 header 假设的结论变成查找表里的 fact。
  包为每条只带前提 `mon ?S`、不是 concept fact、陈述里出现 `?S` 的 header 假设加一条 simp 规则 `mon ?S ⟹ A ≡ True`（A 区文件）。
  要向前得到那个结论的，把它标成 `[concept_extraction]`。
- 结论是关系的定理，包不存；关系之间的蕴含归 simplifier；用户把它们标 `[simp]`。

### 11.4 simp 前提的缓存

- `auto_concept_extraction` 关着时，每条进入证明上下文的 fact 以它的命题为键登记成一个惰性的值，带着 theory 的阶段、上限与 trace 开关。
- 第一次假设它的 simp 在 fact 进来时的上下文里求它一次，做带 mask 的那份工作。
  阶段、上限与 trace 相同、simplifier 还没有假设下来的前提、没有计数器在跑时，后来的 simp 复用这个值。
- 上限或 trace 不同时，那次调用从头拆，什么都不存。
- 值并进一次调用的数据时，用一张小表记着"并在哪一份数据上得到哪一份"，常见的情形是一次查表；
  这张表就是 37.3 说的 assumption destruction 合并结果的缓存。
- 与不缓存相比唯一的差别：fact 进来之后才加的东西到不了它的拆解。
- 打开一个 concept 的块不另设缓存。
- 这份登记也是 template rules 包在索引 fact 处调的字段 `indexed_facts` 在选项关着时做的事（第 40 节）。

## 12. activation

### 12.1 activation list

- 每个 concept 在定义时算一张 activation list：从它的 header 假设拆到的 concept fact，沿 parent、`\<S>` 的假设、view 等闭合，按祖先关系去重。
  每条是一条定理 `C ?S ⟹ D (u ?S)`；有的条另带别的前提，`C ?S ⟹ Q ⟹ D v`（第 27 节）。
- 由 `C` 自己的规则给出的条（只带前提 `C ?S`、由 `C` 的 parent rule、view `q` 的规则、header 假设的规则或 item rule 标记的）在声明时带上那条规则的名字
  （`C.<parent>`、`C.q`、`C.a`、`C.item_rules(i)`）；别的条没有名字。
  带别的前提的条有自己的 item rule，照第 26 节的规矩同样起名（第 27 节）。
  这条规则在 intro table 里自己的那一条记的是同一个名字（3.2）：同一条规则向前列与倒着列，名字相同。
- 列表留下声明时的遍历找到的每一条，包括 view 上的 fact（major view 上的在内）与跨 major chain 的 view 的 header 假设；
  那次遍历里每一条都化成 selector-normalized form 并存下，不看标记。
- 算列表时，声明处看得见的普通的 extraction rule 照常作用。
  向前用的规则、introduction rule about an arbitrary structure 与 user-registered entailment 不参与：列表只收 concept 的定义给出的。
- 列表由 concept 声明处的上限定：在证明里调高上限不加长它；被上限拦下的部分不补。
- activation：一条 concept fact `C t` 进表时，把 `C` 的列表代进 `t`；带标记的条过闸（12.3），其余的条化成 selector-normalized form、去重（只认相同的）、放进 intro table；
  不加 `[intro!]`，不加 notation，不起名字；这样存下的 fact 不再往下拆（后续工作除外，13.2）。
- 处处一样：实例声明、规则登记、导入的副本、证明里的 fact、simp 的本地假设、ambient structure 的前提，都照同一种做法。
- 声明 concept 时先登记 view 上的规则，再算列表；正在声明的 concept 的、由 projection 的定义式读出的等式在算列表之前进 selector Simpset。
- 被补强顶替的那一条在声明时的遍历里照留【待定：这种条的候选筛选，若取，要作者批】。

### 12.2 标记

- activation list 里只带前提 `C ?S` 的一条带标记，当且仅当：有一条声明时登记的规则字面上以它为结论
  （parent rule 与 view `q` 的规则、跨 major chain 的 view 的 header 假设的规则，或任一个 concept 的 item rule），
  并且这条规则的前提 `E w` 由 `C ?S`、或由列表里另一条同样只带前提 `C ?S` 的条，经 `concept_entailment` 给出。
- 标记记跨过的 view 的层数；几条规则都合格时取层数最少的。
- 不带标记、能写成规则的条登记成 item rule；哪些条有 item rule 与它的细则在第二部分。
- 次序：先由别的声明时登记的规则定标记；剩下不带标记、能写成规则的条登记成 item rule；登记之后它由自己的 item rule 打上标记，与别的带标记的条一样过闸。
- 没有 item rule 的条（structure term 的头是 schematic 变量的、structure term 里没有 `?S` 的、谓词 `concept` 的；第 26 节）每次 activation 照常化成 selector-normalized form、补强，新的就存下；
  头是 schematic 变量的做出来也不存（表不收这种键）。带别的前提的条只在第 27 节的闸不放过它时这样存。

### 12.3 闸

- 闸的用处：带标记的条倒着由给它打标记的那条规则就够得着，存下它是多余的，除非 selector Simpset 会把它改写成规则够不着的样子。
- 带标记的条有三个去处：声明时的列表遍历里化成 selector-normalized form 并存下；快的那一步跳过；否则由预测判。
- 快的那一步对交来的 `C t` 判一次，三条都成立时，跳过列表里每一条带标记、本身不写着 `concept_instance` 定义出的常量、谓词不是 `concept` 的条，不实例化：
  - `t` 的 selector-normalized form 的骨架是变量；
  - `t` 的 selector-normalized form 不随上下文变；
  - selector Simpset 里除 selector simproc 外没有一条规则，它左边的常量都在列表与 `t` 的常量之中。
- 预测：设 `u` 是给出这条的前提的那一条在这次 activation 里记下的 selector-normalized form；在打标记的规则在 `u` 外面搭的那一层里，
  看 `u` 之外每个头是常量的子项会不会被 selector Simpset 改写；都不会就跳过，否则存。
- 存：闸不跳过的带标记的条被实例化、化成 selector-normalized form；只有它的 selector-normalized form 与规则在 `w'`（`w` 的 selector-normalized form）上的结论不同时才存，与这次 activation 里为 `w` 记下的每个 selector-normalized form 比。
- 补充的 activation 里，带标记的条在通常的去重之后过闸与比较。
- 闸接受的三种损失：同一项上的两条改写，带条件的那一条在 activation 途中才成立；步数上限让化简停下，补强过的规则上的条被跳过；
  被上限拦下的工作在上下文的 selector Simpset 多了一条等式之后才接着做。
  三种情形都是预测看不到的改写：闸跳过了本该存下的带标记的条，表里少一条 fact，照它的 selector-normalized form 写的目标可能因此证不出。
  少的那一条只在值位置上与规则够得着的不同时，搜索经值位置仍够得着它（5.10 的比法之一成立时）；改写落在结构位置上的照旧丢。
  闸的论证假设 `u` 是步数上限之内达到的 selector-normalized form。
  这三种情形里，为被跳过的条记下的 selector-normalized form 也不是它真正的 selector-normalized form；向前作用的规则在这一条上读的是记下的那个（31.4、31.7 第 7 项）。
- `rewrites` 等式的左边是一个项的 major view（`group.monoid (f int.x) = foo`）时，`concept (f int.x)` 由等式登记的规则给出（3.6 末条）；
  剩下的代价在文末（第 33 项）。
  一条 `rewrites` 等式的左边只在它可能对得上的项上让闸不再跳过（左边的头是这个常量、类型对得上，
  且把项截到左边的参数个数之后 `Term.could_unify` 说可能；`contrib/concept` 11067d3）：只是时间，结果不变。
  用 `[concept_import_simp]` 加进来的、左边是一个变量的 view 的等式（`group.monoid ?K = mbase ?K`）在这个 view 之下的每个项上都对得上，
  所以这个类型的结构上每条 fact 都不再被闸跳过（量到的时间见文末第 39 项；原因从这一条读出，没有单独量）。
- 向前用的规则不改变带标记的条的去向：它对得上的条，快的那一步、闸与 item rule 照旧跳过；
  规则在 activation 为这一条记下的 selector-normalized form 上作用（第 25 节）。

### 12.4 计数

- 一次 activation 数 1 条 concept fact，加上真正化成 selector-normalized form 或存下的条数；闸跳过的条不数。

## 13. assumption destruction 的终止

### 13.1 原则

- 每条用 `[concept_extraction]` 登记的规则在它对得上的地方都作用；包不判断规则停不停。
- 每次运行由 `concept_extraction_limit` 结束。在上限之上，循环探测让可以证明会无穷变大的循环转一圈，并把那条 fact 与那一圈的各步告诉用户；
  探测不到的循环在上限处结束。
- 尽力而为，不牺牲功能；维持停机的责任交给写规则的人；给工具让用户看出哪些规则在哪些项上不停。
- 声明规则时不做拆解、不找循环、不出停机的 warning；一条会循环的规则在第一条碰到它的 fact 上报出（形状检查在第二部分）。
  向前作用的规则晚声明时，那一遍（32.5）走到的存着的规则就是碰到它的 fact：循环与上限在这条声明上报，这一遍合起来报一次（13.4、15.3）。

### 13.2 计数

- **关系 fact**：结论是 HOL 命题、不是 concept fact 的 fact。**一批规则**：一步里对得上一条 fact 的全部规则。
  **后续工作**：一条 activation 结果进表之后还要对它做的事：化简使它的 structure term 成了实例的 structure term 时把它拆开；补强给它换了 concept 时做补充的 activation；
  and handing on the theorems that section 25a gives an item that was formed.
- `concept_extraction_limit` 默认 100；每次运行有自己的计数。
  "一条进来的 fact"是调用处交来的每一条定理（钩子处一个 name binding 的每条定理、每条 simp 本地假设、方法或 trigger 的每条前提、证明里登记的每条 fact）；
  它的合取各支算在它名下。
- 不按"意思"剪掉任何东西；每一步对得上的都做。只跳过已经做过的：每条进来的 fact 各有一张"拆过的命题"的表，表里同一类里已拆过的命题
  （类有三种：第一阶段的 fact；化简改变了 structure term 的头的 activation 结果；化简没有改变头的）；表里相同的规则；记为第一阶段已做完的命题。
  次序一轮一轮、广度优先、一遍。
- 数的地方：一步得到的每条 concept fact（1 加它的 activation 真正化成 selector-normalized form 或存下的条数）；一步得到的关系 fact 上的一批规则（+1）；
  每次开始后续工作（+1）；每份接着做的被拦下的工作（+1）；一条 concept fact 上含向前用的规则的那一批（+1；它与这一处取到的规则是同一批，31.5）。
- 不数的：打开 `∧`/`∀`；重复；没有规则对得上的关系 fact；进来的那条关系 fact 自己与它的各部分上的那批。
- 进来的那条 fact 是 concept fact 时它自己也数，它的每个 concept fact 的部分也数。
- 被第一阶段的集合跳过的 concept fact 不数；补强另加的 fact 的列表照数；落在一条登记的规则自己的变量上的 fact 只放、不做 activation，所以数 1；
  补充 activation 的 selector-normalized form 照数；
  表里已有的、或这次遍历里已数过的 concept fact 数 1。
- 一个要计数的步（或一次拆开实例的 structure term）只在计数低于上限、并且命题比它的 fact 大不超过上限那么多个符号时开始。
  对接着做的工作，"它的 fact"是记下那份工作的 fact。
  命题是站在那一处的定理，连同它的前提；按 13.3 的第一种办法接着做的被拦下的工作（`continue`），是那份工作的定理。
  一处自己的、接着做 theory 留下的一份工作的那一步（13.3 的第二种，`continuing`）也按那一处的定理量，
  虽然在带前提的地方它的向前用的规则作用在那份工作的 `P ⟹ P` 上。
  【OS12D：Fable agent 2026-12-29 受作者委托定，当天向作者报告（`owner_items_2026-12-26/OS12D/REPORT_fable_2026-12-29.md`）；
  方案 `CONCEPT_BATCH_SIZE_PLAN.md`；`contrib/concept` 18550e5；之前带前提的一批量的是替身 `P ⟹ P`】
- 进来的那条 fact 自己身上的步不问这两样，也不读下一条的估计：不论上限多小都开始（`contrib/concept` 8c91517）。
  "自己"指进来的那条 fact 与它打开成的各部分（第 28 节的根）；步是做在它自己的 fact 上的四种：
  - 它身上那一批 `[concept_extraction]` 规则；
  - 拆开它的实例的 structure term；taking it apart also gives the theorems of section 25a;
  - 它给自己放进表的每个条目上的那一批（31.5）。条目是补强给出的那几条：这条 fact，顶替它或与它并存的 `D u`，另存的 `concept u`（3.6）。
    表里已有它的条目时单独取的向前用的规则那一批（第 28 节）也算。
    按那一处的定理认，不按走到那一处的路认：那一处的定理是根的命题或根的一个条目时就算，不论哪个节点先走到
    （一次交来几支时，一支可以是另一支的列表里的一条：`Q ⟹ hold Hc ∧ bag Bc`，`bag Bc` 是 `hold` 的一条）。
    同一处上定理是别的时仍是下面的节点：被跳过的带标记的条在前提下站在它的标记的规则上
    （`ring R ⟹ comm_group (ring.add R)`），不是交来的 `Q ⟹ comm_group (ring.add R)`；
  - 之前在这条 fact 上被上限拦下的工作接着做（13.3）。
  - 别的步，即它下面每个节点上的步，照上一条。这四种步照旧计数，所以计数可以因此超过上限。
  - 上限是 0 时只做这条 fact 自己的步，后面什么都不做；后面本来没有东西要做时不 warning。
    例（上限 0 到 3）：`twin (pair G K)`，实例 `pair` 把两个 group 配成一个 `twin`，原先不拆（它自己数 1、估计还要 4），
    现在拆开，得到 `comm_group G` 与 `comm_group K`，不算到了上限。
  - HOL 的蕴含与有界量词由 `mp` 与 `bspec` 打开（第 23 节）：根自己的步是这条规则，里面的 fact 是它的产物、下面的一个节点。
    用 `⟹` 与 `⋀` 陈述的同一条 fact 是它自己（第 16 节第 26 项）。
  - 一次交来几支时，一支的条目要到这一支被走到之后才算自己的。关系那一路在第一阶段里的工作可以排在后一支被走到之前，
    所以各支的先后只在一种情形有影响：根的前提恰好是关系那一支的规则给出的 `D s`，或它的一条的 selector-normalized form。没有见到自然的例子。
  - 在固定的上限下仍然做不到的，与原先一样：交不了的产物（structure term 的头是 schematic 变量）；
    activation list 里与嵌套的运行里被拦下的工作照旧丢掉（13.3、13.4）。
  - 【作者 2026-12-26 06:21:31 UTC「可以」，答"concept 这边也照你的规矩改，交来的 fact 自己身上的规则不看预算、总是开始，可以吗？"；他的理由在 38.1。
    必须成立的：固定的上限下，交来这条 fact、需要时再交它下面的节点，每一支都做得到。
    合取与 `∀` 的各部分算它自己【作者 2026-12-26 12:52:06 UTC「可以，请讲下一个」】；各处都不例外，嵌套的运行（上限 50）在内
    【12:54:02「好，你可以继续叫 own-steps / 第 2 项 可以」】。
    第四种步、不读大小、按定理认、被拦下的工作记在谁名下（13.3）各由一个 Fable agent 替作者定
    （作者 2026-12-26 13:01:37 UTC「…需要把一些容易的交给 Fable agents 了，必须每个交给一个…」），已逐项告诉作者，作者可推翻。
    各项决定、跑过的情形与方案的全文：`CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md`】
- 开始之前，检查也读一个估计：还要化成 selector-normalized form 的列表里的条，减去快的那一步会跳过的。
  估计从不低于实际；只在闸后来跳过的条上偏高，所以只在那里可能提前停下（并印上限那一行）。
- 已经开始的一步做完，所以计数可以超过上限，超出的是最后一步的产物与它们的列表里的条。任何地方都不报错。
  向前用的规则的产物要到下一轮才走，所以它们在这一轮的各次 activation 之后才数、它们的列表也在那时才进估计：
  超出的可以是这一轮所有批的产物连同它们的列表里的条。每一批在开始时数 1，结束不受影响。
- 一步产物里重复的前提去掉（`A ⟹ A ⟹ B` 成 `A ⟹ B`）。`mp` 与 `bspec` 是包声明的普通的 extraction rule，照常计数（所以 `⟶` 比 `⟹` 多 1）。
- 每次运行都结束：上限有限，每个计数的步至少加 1，selector Simpset 的运行限 150 步。
  会停的运行，在上限足够高（fact 所在处，与列表的 concept 声明处）时一条不少；查到的循环转一圈，后面的轮次接着做；
  查不到的循环给出第一阶段的一个广度优先的前缀。

### 13.3 被上限拦下的工作

- 被拒的一步成为被拦下的工作：它的那一处没有做完，这条 fact 到了上限。同一条 fact 在更高的上限下再交来时重拆。
  - 不论那一步是经哪条路走到的（`contrib/concept` 1d97493 起；原先有两条路上被拦下的工作只记在里面的条目名下，
    交来的那条 fact 不算到了上限、上限那一行不印、提高上限后再交它拿不回这份工作）：
    activation list 里没有走到存下那一步的条（在实例项上被快的那一步或闸跳过的、item rule 够到的）碰到自己的条目之后接着做的工作，
    与存下了的条在同一种节点上碰到；交来的是关系 fact（或合取里的关系那一支）时，它在 extraction rule 上做出的带前提的产物的
    activation 的链以产物自己的条目开头，与不带前提的产物、与 concept fact 的 activation 一样。
  - theory 层关系 fact 那条路上，被拦下的工作记在那一条自己的条目名下（theory 只留记在它自己的条目名下的名字），
    `contrib/concept` 8c91517 起也记在放进表的产物的条目名下（下面"记在那一处的定理的条目名下"那一条）；上限那一行照印，再声明时照做。
  - 随之而来、接受的：之后别的 fact 在关系这条路上走到同一个产物时，碰到并接着做记在它名下的工作，每份计一步；
    其中向前作用的规则那一遍留下的工作，碰到它的那条 fact 自己刚做过，这一步只计数、不做事（不带前提的条上原先就是这样）；
    接不下去时（计数满了，或按大小被拒）是第 34 节的那处例外。
    这两种规则在关系那一路放的产物同此（31.2）。
  - 没有用构建做出来的两处：别的 fact 接着做那份工作、又被拦下的情形，在测试的材料里做不出来（那份工作一步就做完）；
    concept fact 之下的关系节点在它的 activation 之下有工作被拦下时成为没做完的，没有测试到得了。
  - 时间（concept B1 2026-12-17，安静的机器，不含 GC 的 CPU 毫秒，8 轮；都不修、只修前一条路、两条路都修轮流跑）：
    104 项的重放各种规则组合都在 ±3% 之内（如没有向前作用的规则时最小值 149.3、150.4、151.9）；交 fact 的 28 行没有一行超出自己的离散；
    各行的结果三种设置相同。摘要在 `concept_B1_forward_half_2026-12-10/gap_second_stop_2026-12-17/timing_4000_summary.md`。
  【concept B1 2026-12-17 用构建做出这两处、修了；concept B2 同日定：照本条修，关系 fact 那条路在三种修法里取第一种
  （比较在同一目录的 `relation_route_remedies.md`）；向作者报告，作者可推翻】
- 之前在一条 fact 上被拦下的工作，这条 fact 再交来时不论上限都接着做（13.2 的第四种步；`contrib/concept` 8c91517）。
  - 认法：那份工作的键是根的命题、根的一个条目，或这几样里带前提的那些站在那一处的 `P ⟹ P`（P 是它的结论）时，算这条 fact 自己的；
    不论这次遍历里是哪个节点碰到它的（合取里别的一支可以先碰到）。
    例（证明里，上限 0 到 3）：先交 `Q ⟹ bag (bprod Ba Bb)`，它下面的节点 `Q ⟹ bag Ba` 上的那一批被拦下；
    同样的上限下交 `Q ⟹ bag Ba`：接着做完，不剩，不算到了上限，不印上限那一行。
  - 每份接着做的数 1；先前有两条 fact 在同一条上被拦下时是两份。
    证明里接着做的那一份与这条 fact 自己的步并排重做，不合并：带前提的 fact 上 `[concept_extraction]` 的规则在 fact 上与那个 `P ⟹ P` 上各作用一次。
  - 被上限拦下的东西记在那一处的定理的条目名下；定理进表的地方都要这样，交来这条定理时才碰得到它、接得上它。两种情形：
    - 关系那一路的产物（31.2）：这一路自己被拦下的工作记在 `D t ⟹ D t` 的条目名下，也记在放进表的产物的条目名下；
    - 带前提的条，存下的或被跳过的：那一批站在它的 `P ⟹ P` 上，那一处也有这条定理自己的条目。交来存下的那一条就接着做它。
    theory 层上存下的那一份同样记在这一条的条目名下，后来碰到这个条目的声明或证明里的 fact 把它收进来。
    带前提的条上，后来的 fact 接着做时向前用的规则在那个 `P ⟹ P` 上再作用一次；
    上面"只计数、不做事"那一句因此只说关系那一路的产物与不带前提的条。
  - 第一阶段的一条 fact 碰到它的每个条目，新放进表的也碰（第 25 节）：被跳过的条、或 activation 走到的 fact，自己交来或由规则给出时，
    接得上先前记在它的条目名下的工作。
  - 补强顶替了的条：activation 存进表的条被补强顶替时，在表里代它的那一条上取规则、记被拦下的工作，与交来的 fact 一样（3.6）；
    规则或实例给出的 fact 被补强顶替、它的实例没拆开时，那一步也记在顶替它的那一条上。
    例（证明里，上限 0 到 3）：`comm_monoid zmk` 的一条 `kt zmk ⟹ ka ki` 存成 `kt zmk ⟹ kb ki`，被拦下的工作记在 `kb ki` 那一条的条目名下；
    交 `kt zmk ⟹ kb ki`：接着做完，加上 `kt zmk ⟹ csg zsk`，不印上限那一行，与交 `kt zmk ⟹ ka ki` 一样。
    【作者 2026-12-27 03:06:16 UTC 问「为何不统一先补强再前向作用？」，03:50:08「…run a Fable agent 去决策」；
    一个 Fable agent 替作者定（`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/OS12/REPORT_fable_2026-12-27.md`），
    它替作者接受的两处代价是文末第 45、46 项；方案 `CONCEPT_STRENGTHEN_FIRST_PLAN.md` 过了评审与代码评审，作者 2026-12-29 下令提交（`contrib/concept` 11c2f25）。
    原先这里那处接受的代价（OS10：交顶替它的那一条在小上限下接不上）随之消失】
- activation 从不被上限拒绝：找到的每条 concept fact 都把它的整张 activation list 做完（闸照常跳过带标记的条），计数满了也一样。
- theory 层被拦下的工作存在 theory 里，按它属于的那条规则记；theory 里已没有的规则的工作丢掉。
  上限的值不存：存下的工作在任何上限下都接着做，用碰到它的那次遍历剩下的计数。
- 存下的工作有两种接着做的办法：后来的遍历（证明里的 fact 或后面的声明）碰到它记在名下的那条规则时，把它收进上下文，照上下文自己被拦下的工作接着做；
  或者一处自己正要做的一步与它是同一步、做的不比它少，这一步就算接着做了它，算这一处自己的一步，不另计数（15.4"接着做的另一处"）。
  做完的工作由 theory 的遍历记进 theory；每个证明各自接着做。
- 内部调用、simp 的 mksimps handler、判 ambient structure 的前提与算列表不收存下的工作。
- 一次声明用一个开始时为空的私有上下文；后面的陈述接着做前面陈述被拦下的工作；剩下的在末尾存下。
- 存在 theory 里的工作不存链，所以接着做时探测从头开始，一个循环每被拦下一次可以多转一圈。
- activation list 里被拦下的工作不接到 theory 层，丢掉；把它接上的做法没有设计【待定】。

### 13.4 各处与选项

- 下面各处都一样：进来的那条 fact 自己身上的步不看这一处的上限（13.2），内部调用与判 ambient structure 的前提在内。
- 证明里的 fact：`concept_extraction_limit`，每条 fact 一个计数；被拦下的工作由后来碰到它的 fact 接着做；只在上下文看得见时 warning。
- 内部调用（simp 本地假设的 mksimps handler；`concept_fact` 目标的前提；`use_concept` 证出的 fact 连同它的前提，在它判哪些规则要副本时）：
  `concept_extraction_limit_in_nested`，默认 50；被拦下的工作丢掉；外面已到上限的 fact 跳过；只在 trace 下出声。它不管 concept 的块。
- 判 ambient structure 的前提：常数 50；到上限的唯一后果是多一条 ambient structure 的前提；被拦下的工作丢掉；只在 trace 下出声。
  这一处（`Host_Premise`）有三个调用方：`Concept_Fact.host_premise`、导入准备一个 import site 时（E 区）、`Concept_Fact.covering` 拆前提时（`take_premises_apart`）。
- theory 层（concept 的 header 陈述、实例、登记、导入、`[extract_concepts]` 的定理）：`concept_extraction_limit`，每个陈述一个计数；
  被拦下的工作存进 theory（activation list 的工作仍丢掉）；在声明处 warning。
- 拆实例的声明补出来的规则与向前用的规则经补全做出的产物（声明 concept、声明实例、登记规则、theory 开头时）：`concept_extraction_limit`，每个补出的命题一个计数；
  上限那一行每个这样的命题印一次（32.4）；在向前作用的规则的那一遍里做出的，随那一遍合起来印（下一条）。
- 向前作用的规则的那一遍（32.5；规则晚声明时、item rule 登记时、theory 开头时、块的一层上）：各条走到的 fact 的遍历说的合起来印一次，
  上限那一行至多一行，循环的提示至多一条（15.3）。
  计数是每条走到的 fact 一个（每条各做一次遍历，那次遍历里做出的产物共用它）；两条声明都补出的同一个命题是一条走到的 fact，一个计数。
- 算 activation list：另一处，用声明处的上限。
- warning 由拿着命令上下文的那一层印，不由遍历印。同一条到了上限的 fact 在同一上限下不重印；更高的上限下重拆，可以再印。
- 上限那一行每次把 fact 交给包印一次：钩子一次收到的一组、一次 `extract_concepts` 调用各一次；attribute 每条定理一次；登记时每条规则一次；
  每次 concept 声明一次。向前作用的规则的那一遍一遍一次；不另加防重复的机制。
- theory 层晚声明的向前作用的规则怎样补到已存下的规则上，与 theory 开头拆实例的声明补出来的规则，在第二部分讲补全的一节。
  theory 开头那两次也是 theory 层【concept B2 2026-12-14 定】：
  - 上限是开头时这个 theory 的 `concept_extraction_limit`：照 Isabelle 合并配置选项的规矩从 parent 来，没有 parent 设过时是默认值；
  - 被拦下的工作存进 theory（13.3）；
  - 上限那一行印在这个 theory 开头的那一处（`theory … begin`），与那里别的消息一起，只在看得见时印。

### 13.5 循环探测

- 一条向前作用的规则将要作用在一条 fact 上，而这条 fact 的链上已经用过这条规则时，把从那次使用以来的各步合成一条规则，
  判断重复这几步会不会无穷地造出越来越大的 fact；会，就算探测到循环并剪掉（宁可多剪）。
- 只问可能让 fact 变深的规则（每次运行由规则的形状判一次）；`mp` 与 `bspec` 除外。
- 一段的规则用合一合成 `A ⟹ S ⟹ B`，规则引入的变量固定。fact 保持是不动点的实例、并且某个代换在增长（项的深度、类型的深度、或额外前提里的新变量）时是循环。
  合一不唯一或看不出增长时用闭的值再查一次。查链上最后四次使用。
  上限只用来判一圈能不能再转：这一段的步从眼前的 fact 起、在大小的界（fact 的大小加上限，`looping_at` 交给 `Loop.find_loop` 的 `bound`）之内
  不能再用一次的，不算循环，跳过（`contrib/concept` 96e1a22）。
- 一段由规则的步组成；在拆开实例的 structure term、补充的 activation、顶替或添加一条 fact 的补强、selector Simpset 的改写处断开。
- 探测到时，将要再用的那条规则在这一圈最后那条 fact 上不再作用；这一批的其他规则照用。只转一圈，固定，不是选项。
- 不再作用的规则：把增长部分的一片放进项里的那一步的规则；一步把增长部分与别的项接起来时，接的那一步的规则；什么都没放进去的步不算；
  整圈没有一步往项里放东西时（只在类型、多出来的前提或命题里变大），取这一圈里最先转回来的、可能让 fact 变深的规则（可以是只做弱化的规则）。
- 探测在上限检查之前跑；规则都不再作用的那一处不算一批、不计数、不算到了上限；有规则不再作用的那一处算作已拆。被拦下的工作带着它的链与不再作用的规则。
- 同一个探测在内部调用、判 ambient structure 的前提与 theory 层都用。
  要下一圈，用户把这一圈最后那条 fact 用 `[extract_concepts]` 陈述出来（选项开着时普通的 `have` 也行），或把那个构造声明成 `[concept_intro]`。
- 性质：对只含规则的步的段可靠（会停的运行上从不触发）；对固定的一段完备：合成的规则是一阶的、由高阶 pattern 的合一得到时，
  重复这一段会不会不停地造出新命题判得出来，至多试 `2·‖c‖` 圈（`‖c‖` 是这条 fact 连同它的类型的符号数）。
  完备地探测所有不停机不可能，所以上限留着。
  查不到的：没有重复的段；经实例的 structure term、补强或改写的循环；经 activation list 或 `concept_entailment` 的循环（13.6）；五次以上的使用；
  经函数的增长由大小上限结束。
- 探测的核心是 template rules 包（`contrib/template_rules`）里一个单独的通用模块 `forward_loop_detection.ML`（structure `Forward_Loop_Detection`，
  包里叫 `Loop`；`contrib/concept` 32fc47a 起不在 concept 仓库里，第 40 节），接口只认定理与一串步，不认 concept：合成一段，判无界增长，算"in general"那一对，试下一圈。
  它的约定：规则以第一条前提对上一条已有的 fact；拆过一次的命题不再拆。哪些步进一段、哪条规则不再作用、文字、上限，留在包里。

### 13.6 经过 concept fact 的循环

- activation 经 user-registered entailment 传导；一条 entailment 与 concept 的定义可以绕成一圈
  （例：`hd: grp G ⟹ has_derived G`，而 `has_derived` 的定义给出 `grp (derived G)`）。这种循环要停在一圈。
- 停住它的设计在第二部分讲向前的那一半的一节：用上一条 introduction rule about an arbitrary structure 或 user-registered entailment 的一步、
  用上 activation list 里一条的一步都进一段；沿定义给出的 entailment 的一步不被问、不被剪；剪不掉的循环由上限结束。
- 已实现（`contrib/concept` ef62e7a）：用上 introduction rule about an arbitrary structure 的一步与用上 activation list 里一条的一步进探测、可以被剪，
  沿定义给出的 entailment 的一步不被问、不被剪。用上 user-registered entailment 的一步也进探测、可以被剪
  （6af53be：它与那两种规则的行走同一段代码）；`hd` 登记得进来，它那一圈停在一圈，在证明里与 theory 层相同：
  那一圈什么也不存，`has_derived (derived G)` 与再往下三圈的目标都由 `group G` 证出（测试 `Forward_Half_Items_Test`）。
- 循环报告里（15.3）：经 activation list 的一步与沿 `concept_entailment` 的一步印成 `by the definition of "‹C›": ‹fact›`；
  用上 user-registered entailment 的一步是规则的一步，印成 `by ‹rule›: ‹fact›`（上例是 `by hd_all: has_derived G`，下一步 `by the definition of "has_derived": …`）。

## 14. 配置选项

| 选项 | 默认 | 管什么 |
|---|---|---|
| `concept_fact_trace` | `false` | 搜索的 trace（tracing 通道） |
| `concept_fact_goal_limit` | 10000 | 一次调用告诉的目标数 |
| `concept_fact_condition_solver_goal_limit` | 1000 | 一次关条件里面告诉的目标数 |
| `concept_fact_condition_solver_step_limit` | 400 | 一次关条件的化简步数；钩子化简每条 fact；没有自己上限的关条件里的实参等式；值位置上实参的化简后的样子 |
| `concept_selector_simp_step_limit` | 150 | selector Simpset 一次运行的化简步数 |
| `concept_fact_max_search_distance` | 100 | 规则数加目标的距离 |
| `concept_fact_max_leaps` | 20 | 生效距离 |
| `concept_fact_max_nesting_depth` | 32 | 一次搜索外面套着的搜索的个数（5.7） |
| `concept_fact_max_solution_number` | 10 | 交回的解法个数 |
| `concept_fact_solver_in_simp` | `true` | 用户 simpset 里的 solver `concept_fact` |
| `concept_fact_instantiate_rule_variables` | `true` | 给规则留下的变量取值 |
| `concept_extraction_limit` | 100 | 一次 assumption destruction 的计数与大小 |
| `concept_extraction_limit_in_nested` | 50 | 内部调用里的同一个上限 |
| `concept_extraction_trace` | `false` | assumption destruction 的 trace（warning 通道） |
| `auto_concept_extraction` | `false` | 证明里的 fact 是否自动拆 |
| `concept_strict_mode` | `false` | strict mode 与 flex mode（公共文件） |

- 上限与 trace 的开关是搜索自己的，在它跑的每一处都读，包括 attribute；trace 的各行由谁印见 15.2。搜索告诉调用方它为什么停，各调用方各自处理。
- `concept_fact_goal_limit` 的默认值等第一个真正的库移植过来之后重量【待定】。
- 两个 `concept_extraction` 选项的说明写成声明它们的 ML 代码处的注释（15.6）。

## 15. 用户可见的文字

通用的规矩在公共文件：报错、warning 与 trace 的行末都不带句号；叫用户做什么的那句以 `Please` 开头（在括号里时小写）；句子里会断错的名字加双引号；
`⌂` 是附位置；单复数由个数算出；`‹…›` 是填进去的内容。

### 15.1 `concept_fact` 的 warning 与报错

- proof method 在任何方案之前被目标数上限停下（warning，方法失败）；`concept_instance` 的两个阶段里的搜索被目标数上限停下时也印这一句
  （stage one 那一次不留条件的搜索也印，`contrib/concept` 13105df；C 区文件 8.4）：
  `Tactic concept_fact gave up after searching 10000 goals`
- proof method 有了方案之后被停下（warning）：
  `Tactic concept_fact stopped collecting alternative solutions after searching 10000 goals, so the proof obligations it outputs may not be the weakest and may thus be unprovable`
- attribute 与 `of_concept`：
  - 完全证不出：`concept_fact could not prove "group (G.sub H)"⌂`
  - 被目标数上限停下：`concept_fact could not prove "‹P›"⌂: it gave up after searching 10000 goals`
  - 有了方案之后被停下（warning）：`concept_fact stopped collecting alternative solutions after searching 10000 goals, so the premises of the theorem it returns may not be the weakest and may thus be unprovable`
  - P 不带前提、不是 concept fact：`concept_fact could not prove "x ∈ carrier G"⌂: it is not a concept fact`
  - P 带前提、结论不是 concept fact：`concept_fact could not prove "group G ⟹ x ∈ carrier G"⌂: its conclusion is not a concept fact`
- 数是 1 时写 `1 goal`；最后一行（见下）里的数是上限的两倍。
- 一句 warning 只在它说的事成立时印。目标带 schematic 变量时，proof method 先照原样搜这个目标，再试由 fact 给变量取值的各种实例化：
  - 照原样的那次搜索被停下时，"放弃"那一句只在整次调用最后没有解时印（印在"证不出"的话之前）；
  - "停止收集"那一句印在交出带着那些 proof obligation 的结果之前；一个实例化直接证掉目标、那个结果没有被取用时不印。
  两句的文字不变（`contrib/concept` 96ced36；concept B2 定）。
- 上面"放弃"与"停止收集"的四句之后，有可能循环的规则时另起几行：
  `The following rules may loop:` 下面每条一行 `  "‹规则的命题›"⌂`；只有一条时 `The following rule may loop:`。不印次数。
- The four texts end with one more line, after the rules that may loop where there are any:
  `If you are sure that a larger search is needed, increase the limit by "declare [[concept_fact_goal_limit = 20000]]"`
  - Example:
    ```
    Tactic concept_fact gave up after searching 10000 goals
    The following rule may loop:
      "monoid (lw (lw ?S)) ⟹ monoid (lw ?S)"⌂
    If you are sure that a larger search is needed, increase the limit by "declare [[concept_fact_goal_limit = 20000]]"
    ```
  - 【The owner in B5's session, 2026-12-31 07:05:55 UTC 「不要说 “please increase it by” 你是不是忘了主次？这个上限的目的是啥？是叫你要求用户给你提升的吗？？」,
    07:07:43 「可以，文案就这样定，concept_instance 也打印这条警告」 (the text above, with the error form of the attribute ending the same way);
    A2 found the old sentence still here (2027-01-02). concept B5's later change renames the option and rewords the sentence; its texts come with that commit】
- 这些只在看得见的位置印；simp 里的 solver 与 trigger 不印（`concept_fact_trace` 之下它们印什么见 15.2）。

### 15.2 `concept_fact_trace` 之下（tracing 通道）

- 目标的那几行（"does not apply"、"is also tried in its simplified form"、"has no solution"、"needs … which was not proved automatically"、距离的提示）
  只由最外层的带条件的搜索印（proof method、attribute、`concept_instance` 的证明）；嵌套的搜索、simp、auto 里不印；开关每次搜索读一次。
  已定、还没有实现的一处例外："has no solution"那一行在下面"起它的地方自己不说上限的事"那一条的第二种情形里也印。
- 关条件的那几行由每一次最外层的搜索印，包括用户 simp 里 solver `concept_fact` 起的与包化简一条交来的 fact 时起的。
- 实例化的那一行由每一处实例化目标的 schematic variable 的地方印：proof method 与用户 simpset 里的 unsafe solver。
- 一条 concept 对得上、结构对不上的规则：`concept_fact: the rule ‹规则的命题›‹位置› does not apply to ‹目标›: ‹原因›`；
  原因是 `one of its premises is the goal` 或 `its structure does not match that of the goal`；目标印它自己的命题，顶层目标印它的 β-η 范式（cd413f6）；
  concept 不相干的规则不印。
- selector-normalized form 与写法不同的目标被告诉时，每个目标至多一次：`concept_fact: the goal "‹written›" is also tried in its simplified form "‹selector-normalized form›"`。只经 selector-normalized form 试的目标不印。
- 搜索失败时，从原目标往下：一行 `concept_fact: the goal "G" has no solution`，
  每条没证出的前提一行 `concept_fact: a rule⌂ for "G" needs "P", which was not proved automatically`。
- 最外层带条件的搜索没有解、有分支被 `concept_fact_max_leaps` 剪掉时：
  `concept_fact: the goal "…" has no solution up to distance 19. The nearest branch cut by this limit is at distance 21 (please try "concept_fact distance: 21")`
- 一次调用里有搜索因 `concept_fact_max_nesting_depth` 没做时（5.7），由这次调用的最外层搜索印一次：
  `concept_fact: in the search for the goal "concept (subgroup carrier)", a search was not made: it would have had more than 32 searches around it`
  上限是 1 时写 `1 search`。【作者在 B4 会话（B4 转述）2026-12-25 约 08:43 UTC 对这一行答「2. 好」】
  - 什么时候印：最外层搜索自己在做完之后印一次，不论它的结果，也不论调用方之后怎样用这个结果；不并进调用方印的那份报告。
    38.1 的第 7 步不改这一点。
  - 目标里的 schematic 变量照写出的名字印（`?B`），同下面那一条的新行与推导的那几行。还没有实现：`contrib/concept` 30de091 里印的是搜索把它固定之后的名字
    （`Ba`，打印器给约束变量名起的变体，`condition:` 与 "is also tried in its simplified form" 两种行今天也这样印）；到第 7 步改。
  - 【后两条照一个 Fable agent 的决定 `concept_B4_recursion_2026-12-25/impl_nesting/review/fable_decision_trace_goal_2026-12-25.md`；
    作者在 B4 会话（B4 转述）2026-12-25 约 12:34 UTC 对"可以让 B2 写进设计 B 吗"答「2. 可以」】
- 最外层的搜索，起它的地方自己不说上限的事时（用户 simp 里的 solver `concept_fact`、selector Simpset 里的 solver `concept_condition`、包自己的化简、trigger），
  在下面两种情形印（已定，还没有实现；38.1 的第 7 步）。不开 `concept_fact_trace` 时照旧什么都不印，15.1 不变。
  - 这次调用的目标数上限把它停下时，一行新的：
    `concept_fact: the search for the goal "concept (subgroup carrier)" stopped: it reached its bound of 10000 goals`
    上限是 1 时写 `1 goal`。不带提高上限的那一行（15.1 的 `If you are sure …`）：在 simp 里到这个上限多半是循环。
    有可能循环的规则时，15.1 的 `The following rules may loop:` 那几行跟在后面。目标里的 schematic 变量照写出的名字印，同下面推导的那几行。
  - 它没有解、而它自己的关条件里有到了上限的：不添新文字，印已有的两种行：
    `concept_fact: the goal "…" has no solution`，然后 `the simplification of a condition stopped: it reached its bound of 1000 goals` 连同它的 `  simplifying: C` 行，照下面的办法合组。
    嵌套的关条件到上限也在这里印出：它们共用这个上限、记在外层的计数器上，所以也是最外层搜索的一次关条件到了上限。
  - 代价没有量；`concept_fact_trace` 开着时缓存本来就不用。
  - 【作者在 concept B1 会话（B1 转述）2026-12-25 10:30:12 UTC 对"trace 里那行新文字，你批准吗？"答「1. 批准」，摆给他的是这一行与上面两种情形；
    来历：一个 Fable agent 的决定 `concept_B1_mepo_2026-12-20/simp_search/fable_decision_2026-12-24.md` 的 D3。】
- 实例化了目标的 schematic variable 时，每个目标一行：
  - `concept_fact: the goal "group ?G" is proved by instantiating its schematic variables; 1 instantiation is found: "?G := H1" from the fact "group H1"`
  - `concept_fact: the goal "group ?G" is proved by instantiating its schematic variables; 2 instantiations are found, in this order: "?G := H2" from the fact "group H2"; "?G := H1" from the fact "group H1"`
  - 两组值之间用 `; `，一组里的几个变量之间用 `, `。
  - 一组值里也印只有前提才有的变量（8.2；f7de140 起）。
- 关条件（只印结果里的条件）：
  - 每个关掉的条件一条：`a condition was closed by NAME:` 下一行 `  condition: C`；现成的 solver 的 NAME 是 `the simplifier`。
  - 到了上限的化简，同一种上限的条件合成一组印：`the simplification of a condition stopped: it reached its bound of N simplifier steps`，
    几个条件时开头是 `the simplification of ‹k› conditions stopped: …`；下面每个条件一行 `  simplifying: C`（N 是 1 时 `1 simplifier step`）。
  - 目标数的上限同样：`the simplification of a condition stopped: it reached its bound of N goals`（`1 goal`），下面每个条件一行 `  simplifying: C`。
- selector Simpset 的任何一次有步数上限的运行到了上限、而 `concept_fact_trace` 开着时（不只是最外层的搜索）：
  `the selector Simpset stopped: it reached its bound of N simplifier steps` 下一行 `  simplifying: t`。
- 最外层带条件的搜索交回的推导里，每用一次 concept intro rule 印一行，包括没有前提的 fact。按保留下来的方案的次序，每个方案从目标往下按前提次序印。
  经 selector-normalized form 或值位置的内部步骤不印，仍往下走。每行只列这一步自己没关掉的条件，不重列子推导的。规则的位置已知时才印。
  proof method 先由实例化证出目标时，不印没有取的方案；回溯取到它时才印。目标与条件里的 schematic 变量照原来的名字印。
  几条前提用推导里同一个编号的目标时（5.4），它的那几行只印一次，在第一处【作者在 concept B1 会话 2026-12-27：「trace 只印一次那个代价交给你自决」；concept B1 接受】。
  - `concept_fact: applied the rule "grp ?G ⟹ cgrp (center ?G)"⌂ to "cgrp (center G)"; this step leaves no conditions`
  - `concept_fact: applied the rule "cyclic ?H ⟹ cgrp (dir ?G ?H)"⌂ to "cgrp (dir G H)"; this step leaves one condition: "cyclic H"`
  - `concept_fact: applied the rule "cyclic ?H ⟹ lf 0 = 1 ⟹ grp (tb ?G ?H)"⌂ to "grp (tb G H)"; this step leaves 2 conditions: "cyclic H", "lf 0 = 1"`
- proof method 的目标不是 concept fact 时印 `concept_fact: the goal "x ∈ carrier G" is not a concept fact`。attribute 仍照它自己的报错。
  【作者在 concept B1 会话 2026-12-20 07:54:44 UTC「前三句批准」，第四句改后 07:56:18 UTC「可以，就这样改」】

### 15.3 assumption destruction 的 warning

- 撞上限（一行；声明处、计数与大小的上限都用这一行）：
  `concept extraction stopped at its limit (concept_extraction_limit = ‹N›): some concept facts may be missing. Please prove the ones you need with the attribute extract_concepts`
- 探测到一处循环：
```
concept extraction stopped a loop of rules after one round: repeated, the round below would make larger and larger facts without end
  fact: ‹F›
  the round:
    ‹M›
    by ‹r1›: ‹P1›
    …
    by ‹rk›: ‹N›
  in general: "‹D›" becomes "‹D'›"
```
- k ≥ 2 处：第一行是 `concept extraction stopped loops of rules after one round, at ‹k› places: repeated, each round below would make larger and larger facts without end`；
  前三处各印一块；共四处时末尾 `  and 1 more place`，五处以上 `  and ‹k − 3› more places`。
- 规则的一步印 `by ‹rule›: ‹fact›`。经 activation list 的一步与 `concept_entailment` 的一步印 `    by the definition of "‹C›": ‹fact›`：
  已实现（`contrib/concept` ef62e7a）。
  文字里不出现 activation list、item、view、marked。
- 声明 concept 时：`  fact: ‹F›` 换成 `  statement: ‹S›`，`‹S›` 是用户写的陈述（不带包加的 `C \<S>`，变量照包存的样子印，如 `?x`）；一圈的各行也不带那条前提。
- 只在类型里变大的一圈：`in general` 那一行下面，每个改了的类型变量一行，如 `    the type "?'a" becomes "?'a list"`。
- 同一次运行既探测到循环又撞了上限：两条各印各的。每条 fact 至多一条循环的提示。
  - 向前作用的规则的那一遍（32.5）至多一条循环的提示：各条走到的 fact 上的各处合起来数，照 k 处的写法印，前三处各印一块；
  - 每块前印它那条走到的 fact 的 `  fact: ‹F›` 一行，与上一块同一条 fact 时不重印；只有一条走到的 fact 有循环时文字不变。
  【这两行与 13.1、13.4、32.5 里说这一遍合起来报的各句：Fable agent 2026-12-15 16:28 UTC 受作者委托定：向作者报告，作者可推翻；
  已提交（`contrib/concept` da50cc3）】
- 何时印：fact 由命令进入证明时与声明处作为 warning；
  循环的提示在 simp、proof method 内部与判 ambient structure 的前提处只在开着 `concept_extraction_trace` 时印；上限那一行在这几处不印（本节末条）。
  TAT 与 AoA 不把这两条 warning 交给 agent（公共文件 7.3）；strict mode 下这两条仍是 warning（公共文件 3.4、7.3）。
  除了改规则没有开关。不印不再作用的规则，也不印怎样得到下一圈。
  warning 里不另印一段讲 assumption destruction 怎样工作的话（那些话在选项说明里，15.6）【待定】。
- 句子里的命题加双引号，单独成行的不加；规则照 Isabelle 印 fact 名的样子印名字，没有名字的印成加引号的命题；concept 的名字在句子里加双引号。
  循环的提示里的命题印成一行；超过 100 个字符的截成前 100 个字符加 `… (‹n› symbols)`，`‹n›` 是整条命题的字符数。
  字符照 Isabelle 的 symbol 数，`⟹` 算一个。15.4 的各行里的命题整条印出，不截。
- simp、proof method 内部与判 ambient structure 的前提那一处不印上限那一行，开不开 `concept_extraction_trace` 都一样。
  开着时这几处印循环的提示与 15.4 的各行；到了上限这件事由 15.4 第一条那一段说出，`‹N›` 是这一处的上限。

### 15.4 `concept_extraction_trace` 之下（warning 通道，末条除外；关着时一条都不出）

- 一条 fact 的工作被上限拦下：
```
concept extraction stopped the work on a fact at its limit (‹N›)
  fact: ‹F›
  not taken further: ‹p›
  without its further work: ‹R›
  instance not taken apart: ‹C›
```
  （后三种行各有几条印几行。）
  A refused step of section 25a at a fact whose structure term is not that of an instance prints `  not taken further: ‹p›` (an existing line, no new wording);
  where the structure term is that of an instance, the line stays `  instance not taken apart: ‹C›`.
  向前的那一半里被上限拦下的一批（31.5）也印成 `  not taken further: ‹p›`，`‹p›` 是这一批所在处的命题
  【沿用已有的一行、不加新词：Fable agent 2026-12-13 代作者定，向作者报告，作者可推翻】。
- 没有重拆：`concept extraction did not take a fact apart again: the limit stopped work below it at 300, and the limit is 300` 下一行 `  fact: ‹F›`
- 重拆：`concept extraction takes a fact apart again: the limit stopped work below it at 300, and the limit is now 600` 下一行 `  fact: ‹F›`
- 接着做：`concept extraction continued 2 pieces of work that the limit had stopped`（单数 `1 piece of work`）下接 `  entry: ‹E›` 与 `  counted for: ‹F›`。
- 接着做的另一处（一处自己的一步顶替了 theory 里存下的工作）：
  `concept extraction continued 2 pieces of work that the limit had stopped at declarations, while taking the fact apart`
  （单数 `concept extraction continued 1 piece of work that the limit had stopped at a declaration, while taking the fact apart`），
  下面每份工作一行 `  at: ‹p›`，再一行 `  counted for: ‹F›`。
- 没有接着做：`concept extraction did not continue 1 piece of work that the limit had stopped: the fact that reached it is at its limit (‹N›)`；
  复数 `concept extraction did not continue ‹n› pieces of work that the limit had stopped: the fact that reached them is at its limit (‹N›)`；
  下接 `  entry: ‹E›` 与 `  fact: ‹F›`。
- `‹N›` 是那一处的上限（判 ambient structure 的前提处是 50）。
- 一处走 tracing 通道：拆一条 fact 时出了异常，`concept: the fact ‹F› is not taken apart:`，下接异常的消息（`trace_not_taken_apart`）。

### 15.5 登记的文字

- 两个 attribute 的说明、登记与删除的报错、local context 里的 warning、拒绝形状的各句：在第二部分（只留那一份）。

### 15.6 选项的说明（ML 注释）

```
concept_fact_solver_in_simp (default true)
  Whether the simplifier calls concept_fact to prove a subgoal that is a concept fact.  Set it
  to false, for a theory by "declare" or for one proof step by "using", to switch that off.
```

```
concept_fact_max_nesting_depth (default 32)
  How deeply searches of concept_fact may nest.  concept_fact closes the conditions of the
  rules that it uses with the simplifier, and the simplifier calls concept_fact for a subgoal
  that is a concept fact: that search runs inside the first one.  A search that would have
  more than this many searches around it is not made, and its goal stays unproved there.
```

```
concept_extraction_limit (default 100)
  How much work concept extraction does on one fact handed to it or declared in a theory,
  before it stops.  Each concept fact counts 1, the fact itself included, and so does each
  fact worked out from the definition of a concept; a fact that a rule of the concept gives
  anyway is not worked out and counts nothing.  Each further fact that an extraction rule is
  applied to counts 1.  No extraction rule is applied to a proposition more than this many
  symbols larger than the fact.  The rules that fit the fact itself are applied to it
  whatever the limit; the limit stops only the work on the facts obtained from it, those
  worked out from the definition of a concept included.

  At the limit, concept extraction keeps what it has found and warns.  Prove a missing
  concept fact with the attribute extract_concepts, or raise the limit and state the fact
  again.

  That rules come to an end is up to whoever declares them; where they do not, the limit is
  reached however high it is.  But where concept extraction can show that repeating a round
  of steps, by rules or by definitions of concepts, would make larger and larger facts
  without end, it makes the round once and shows it in a warning.  To obtain the next round,
  prove the last fact of the round with the attribute extract_concepts.

  Inside simp and proof methods, concept extraction says none of this unless
  concept_extraction_trace is on.
```

```
concept_extraction_limit_in_nested (default 50)
  The same limit as concept_extraction_limit, for concept extraction inside the run of
  another tool: on a premise that the simplifier assumes while it works on a goal (a fact
  given by "using" becomes one), on the premises of the goal of concept_fact, and on a fact
  that use_concept proves, with its premises, when it decides which rules of the concept need
  a copy there.  What this limit stops is said only where concept_extraction_trace is on.
```

- `concept_extraction_limit` 的说明照上面（2026-12-23 改：讲循环的那一段说到一圈里的步也可以是 concept 的定义给出的步，另精简几处；
  作者「这里交给 Fable agent 去决定。此外 concept_extraction_limit 的 description 我觉得有点长，可以稍微精简一点点，别太多」，
  一个 Fable agent 定，`concept_simplicity_audit_2026-12-22/extraction_limit_text/`）。
  第一段末尾"The rules that fit the fact itself …"那一句是 13.2"进来的那条 fact 自己身上的步"带来的，逐字批准
  【作者 2026-12-27 05:27:20 UTC「可以」，全文摆在他面前；`contrib/concept` 8c91517 的注释里是同一句】。
  第二段不改【同一条消息「你自决」；concept B2 定：它说的"用 `extract_concepts` 证出缺的那条 fact"就是新的那一句说的做法，
  而上限的 warning 不点名被拦下的 fact（只有 trace 点名）】。
- `concept_fact_max_nesting_depth` 的说明照上面，逐字批准【作者在 B4 会话（B4 转述）2026-12-25 约 08:43 UTC「1. 批准」】；选项在 `contrib/concept` 30de091。
  Fable agent 提议在 trace 的那一行做出来之后再加的一句（`This is said only where concept_fact_trace is on.`）没有给作者看过，没有批，不在说明里。

## 16. 第一部分已接受的代价

搜索：
1. 深度上限与解法表合起来：一个目标先在深处被问、在那里被剪，解法表记下剪过的结果，浅处再问时证得出的目标失败或多出条件。
   一个目标的各步在它第一次被进入的深度上做，所以丢不丢一条别的分支（如第 12 条不记的并列解法）会改变结果：
   与不丢相比，靠近深度上限时两个方向都有，证得出的证不出，证不出的证得出。
   必须不留条件地解出的目标各距离共用一项之后（5.5，`contrib/concept` c3f3ea1），这个目标在先到的那条分支的距离与规则数上做，后到的分支不再另做
   （下面各处的数都是默认选项下改之前对之后）：
   - 先经一长串不安全的规则到达的目标，对更近的分支也失败。默认上限下要很长的一串才碰到：目标有一个 12 条规则的证明，
     先经 45 条 leap 1 的规则到达、50 条规则之后又到达，`simp` 证出（118 个目标）对证不出（107）；
     30 条 leap 2 的规则 93 对 82；22 条 leap 3 的规则 78 对 66；30 条 leap 1 的规则配 40 条规则的证明 151 对 112。
     在条件里，`concept_fact`：证出（118）对留下条件（213）；在值位置上，`concept_fact`：证出（219）对 method 失败（208）。
   - 反过来的一种：先到的是更近的分支，关条件时的一个循环在那里用完这次关条件的目标数，而在更远处深度上限本会更早剪掉这个循环：
     `simp` 证出（1,892 个目标）对证不出（1,020）。
   - 低于默认上限时证出的目标少一些（随机的规则集，每个上限 28,290 次运行）：上限 3 时 7,584 对 7,477；5 时 8,690 对 8,541；8 时 9,476 对 9,432；
     12 时 9,734 对 9,718；20 以上相同（9,782）。调大上限反而丢掉证明的运行：28,290 次里 6 次对 61 次。
2. 嵌套的搜索在外面正解 selector-normalized form 相同的另一种写法时丢掉写出来的目标（5.2）。
   下面两处使这一项变宽（5.2、38.1；作者 2026-12-25，在 concept B1 会话 09:14:53 UTC 与 B4 会话约 08:50 UTC）；
   第一处已实现（`contrib/concept` 4d34df6），第二处已定、还没有实现：
   - 顶层目标没解出时在每条分支上都算正在解：对顶层目标的 selector-normalized form 的一个嵌套的证明，只靠问它的那个条件多出来的假设才成立时，
     或者只靠写在它的另一种写法上的规则才证得出时（在那之前只在顶层目标自己的各步上剪），被剪掉。
     后一种是本项第一句的规矩从"各步正在做的目标"推到顶层目标，规矩不重开
     【作者在 concept B1 会话（B1 转述）2026-12-25 11:57:45 UTC「那这不是我们的问题！不要管！！」】：
     丢的只是规则对得上写出来的目标、对不上它的 selector-normalized form 的证明，把规则写在 selector-normalized form 上就证得出
     （探针：规则 `m (nb G) ⟹ m (wr G)` 配 selector 等式 `wr G = tp G`，改写成 `m (nb G) ⟹ m (tp G)` 就有；
     `concept_B1_mepo_2026-12-20/d1_review/REVIEW_2026-12-25.md` 第 1 条）；
   - 比较换成"至少一样一般"：套在里面问的目标比外面正在解的目标更一般、而它只靠嵌套添的一条假设才成立时，被放到一边
     （探针 L1：今天 simp 用 4 个目标证出，换了之后 simp 证不出，method 仍证出）。
   移植的库与包的测试里这两种都没有量到。
3. 一条从已经是 selector-normalized form 的目标引回它的另一种写法的规则不起作用（5.2）；
   在一个正在解的目标之下先被问到的目标，对别的分支也证不出它下面 selector-normalized form 相同的目标。
   各距离共用一项之后（5.5，`contrib/concept` c3f3ea1），后半句在两条分支在不同的距离上碰到这个目标时也成立，目标在条件里时也成立：
   写在 selector-normalized form 之外的写法上的一条规则，在另一条分支先进了这个目标的地方不再帮得上（改之前对之后）：
   `tc (ew_a T)` 用 `simp`，证出（10 个目标）对证不出（9）；在条件里，`concept_fact`，证出（11）对留下 `ew_q (ew_a T)`（19）；
   `concept_instance` 里，不留 axiom 对留下 `tone ∈ tcar`；在值位置上，`concept_fact`，证出（21）对 method 失败（23）；
   在 selector 等式的条件里，`simp` 与 method，证出（11）对证不出（9）。
   补救：把规则写在 selector-normalized form 上（那样 3 个目标证出）。
4. 两条规则的前提都比结论复杂时目标成倍增加，直到上限：证不出时单独调用约 0.3 秒并提示，在 `simp` 里约 0.5 秒、不提示
   （开着 `concept_fact_trace` 时有一行，15.2；已定，还没有实现）。补救是不把这种规则登记给 `concept_fact`。
   跨嵌套的搜索里 structure term 一层层变大的链同样不专门探测，跑到嵌套的上限或目标数上限才停（5.8；作者 2026-12-25）；没有量到这样的链。
5. 规则留下的变量只从上下文里的 fact 取值，从不从规则取（8.1）。
6. 规则绕成环时，证得出的目标可能不出声地失败。
7. 到深度上限时，单独一条链不给 warning；上限调得很小时结果随规则的先后而定。
   各距离共用一项之后低于默认上限时证出的目标少一些，数在第 1 项。
8. 开不开缓存结果可能不同的三种情形：工具里有"只用一次"这类带记忆的 simproc；工具在 simp 中途换规则再调 simp；调用有时间限制（第二部分）。
9. 每次搜索把每条规则的条件用 simp 化简一次；这个花费不随上下文里 fact 的多少变。
10. 一条假设不再被 solver 用两次。嵌套的搜索因碰上外层一个未解的目标而放弃时，外层的这条分支挂在那个目标上等；
    那个目标一直解不出时，这条分支不再被取起，证得出的目标不出声地失败（只在规则绕圈时碰得到，同第 6 条）。
    各距离共用一项之后（5.5，`contrib/concept` c3f3ea1），两条分支在不同的距离上碰到那个目标时也如此，这一圈也可以经过一条 selector 等式的条件
    （改之前对之后）：`concept (dg_a T)` 用 `simp`，证出（11 个目标）对证不出（8）；在条件里，`concept_fact`，证出（12）对留下条件（17）；
    在值位置上，`concept_fact`，证出（31）对 method 失败（29）；在 selector 等式的条件里，`simp` 与 method，证出（13）对证不出（9）。
    【待定】作者 2026-12-27 在 concept B1 会话否决了这种等待（B1 转述：这个条件算没证出，simplifier 接着走）；换成什么还在查
    （`concept_B1_mepo_2026-12-20/s1_skip_decision/`）。在那之前这里只写 c3f3ea1 的事实，不写补救、不写新规矩；找 concept B1。
11. 一个条件第一次被发现关不掉（只用一次的 simproc 已用完、solver 超时），在这次搜索剩下的部分里都算关不掉（6.1）。
12. 不记"要的条件包含某个已收下的解法要的条件"的并列解法（5.4）带来的：在 `concept_fact_max_solution_number` 之下装进结果的解法可能不同，两个方向都有；
    嵌套的搜索放弃与否可以随一个目标的两条规则的先后而不同。

关条件与查找表：
13. 条件改写规则触发后把条件改离了 fact 存下的样子时，查找表里的 fact 关不掉它（6.3）。
14. `asm_full_simp_tac` 在前提多时慢：160 条无关前提约 2.4 秒；160 条等式前提约 30 秒。
    这两个数是每次关条件各付一次时量的。改成重用前提（6.3 第 2 项）后，这个例子里每次搜索、每一批前提付一次，
    而且化简前提走的是 extended_cong 的入口，不再是 `asm_full_simp_tac` 自己那一遍。
    提交的代码上重量了（2026-12-17，量法与基准见文末第 32 项；两个关得掉的条件在 160 条前提之下，每次关条件的中位数）：
    - 160 条无关前提：没有这项改动时每次 2.07 秒；有了之后造那一份的那次 52.8 毫秒，用它的那次 0.92 毫秒。
    - 160 条等式前提（`nat ⇒ nat` 上的等式 `eqf i = eqg i`，simpset 里有算术）：没有这项改动时每次 804 与 875 秒，
      有了之后造那一份的那次 24.6 与 25.8 秒，用它的那次约 1.1 毫秒。这一行每种设置只量了两次（一次关条件要十三四分钟）。
      它比早先的"约 30 秒"慢得多；那个数是另一套材料上量的，没有复现，差在哪里没有查清。
15. 目标是含 concept fact 的 HOL 组合时单用 `simp` 证不出（7.2）。
16. 6.3 列的后果里其余几条；6.4 的三条（新的合取式各部分都在表里时整体不化简；每条到得了表的 fact 付一次化简，选项开着时是钩子处的每条；
    标 `[simp]` 的等式 fact 没有化简后的样子）。
17. 给目标的 schematic variable 取值带来的：`auto` 的第一段与 `simp_all` 不回溯（8.2）。
    带 schematic 变量的前提也给值之后会失败的几种证明列在 8.2 末条【作者 2026-12-26 15:47:34 UTC 签收，B1 转述】。

assumption destruction：
18. activation list 由声明处的上限定，被拦下的部分丢掉；theory 里永不结束的存下的工作被每个碰到它的证明接着做，每次都印上限那一行；
    只在闸跳过的条上可能提前停下；simp 前提的缓存管不到的前提每步重拆；打开一个 concept 的块里每个 lemma 约多 0.2 毫秒。
    进来的那条 fact 自己身上不读估计（13.2），所以"提前停下"只落在它下面的节点上；重拆的 simp 前提自己这一层每次都做，不论上限。
19. 闸接受的三种损失（12.3）。
20. 结构一层层成对地套、各层不共用时，activation list 的条数按层翻倍（2、6、14、30），时间跟着涨；补救是用 `where` 把共用的 view 写成同一个。
21. 每个探测到的循环只转一圈（13.5）：要第二圈才得到的 fact 没有，即使它说的是原来那条 fact 自己
    （`g2q x ⟹ g2q (ff x)` 与 `g2q (ff (ff x)) ⟹ grp (kk x)`，从 `g2q ta` 得不到 `grp (kk ta)`）；
    判 ambient structure 的前提时要第二圈才有的结论也没有；一个对称的关系两个参数上的构造也只转一圈。经过 concept fact 的循环（13.6）同样只转一圈。
22. 不再作用的规则是尽力选的，选得不好时少一些东西，都不影响会停的运行（一条规则同时做两个构造；共享的一步自己也把变大的部分和别的项拼在一起；变大不在项里的循环）。
23. 两条链到达同一条命题时，谁先到可以决定一圈。
24. 探测看不出来的循环仍跑到上限；规则不停时，上限调多高都会撞到。
25. 大小的上限：规则会停、但中间要造出很大命题的推导（展开一个长定义）要调高上限。
    进来的那条 fact 自己身上的步不读大小（13.2）。
26. `⟶` 比 `⟹` 计数多 1（13.2）。
    计数没有变，但在进来的那条 fact 上两种写法现在性质不同：用 `⟹` 陈述的，它自己的步不论上限立即开始；
    用 `⟶` 或 `∀x∈A` 陈述的，它自己的步是 `mp` 或 `bspec`，里面的 fact 是下面的一个节点，照常看上限（13.2）。
27. 不循环时探测本身的开销：一条链上没有规则重复的 fact 多 4% 到 7%；普通规则集的长链 0 到 13%；长环 2 到 17%；每一步都造新项 19 到 29%；
    经过头上是变量的规则或带着函数 11 到 53%；撞上限而没有被探测到的运行约 37%。带着函数并应用它的长环 2.1 到 5.9 倍。
28. 探测到循环与撞上限的 warning 关不掉（15.3）。

整理条件时去掉"或"里多余的分支（5.4）：
29. 四条，作者 2026-12-27 在 concept B1 会话签收（B1 转述）：
    - 少数证明的收尾要改：留下的条件更弱，但有时要自己给变量取值。事实是 `P 3 ∨ P 5` 时，以前直接证掉 `P ?x ∨ P ?y`，现在要取 `?x = if P 3 then 3 else 5`；
      靠 simp 规则 `P 5` 收尾的，`simp` 不给 `?x` 取值；写了 `rule disjI1` 的失败。
    - 留下的子目标的个数和变量名可以变。
    - 两个分支只差一个类型变量时都留着，看起来可以一模一样。
    - 变量的类型不属于 sort `type` 时写不了 `if`，剩下的条件可能真的比以前难证。在 AFP 与 HOL 里没有找到会遇到它的规则。

必须不留条件地解出的目标各距离共用一项（5.5，`contrib/concept` c3f3ea1）：
30. 一个失败的目标，只要还有一条分支在等它，就一直搜到底或搜到上限，即使那条分支已经给不出任何东西。
    各距离共用一项之后在每个距离上都如此；之前只在两条分支在同一个距离上碰到这个目标时如此。
    要一个下面有很多目标的失败目标才碰到，通常是一个循环。它可以用完上限、丢掉证明；
    涉及的上限是两个目标数上限，以及 method 关条件时的 `concept_fact_condition_solver_step_limit`。下面的数都是默认选项下改之前对之后。
    - 失败的搜索里告诉的目标：一个循环 10 对 104；一条 60 步、没有循环的链 10 对 67；每步带 12 个失败目标的循环 46 对 1,268。
    - 丢掉的证明：撞到关条件的 1,000 个目标，证出（126）对证不出（1,002），有循环与没有循环的都有；
      method 关条件时（大概是撞到 400 步的 simplifier 步数），证出（55）对留下条件（181）；
      撞到整次调用的 10,000 个目标，`simp` 证出（77）对证不出（10,001）；在值位置上，`concept_fact` 证出（81）对 method 失败（10,001）。
    - 随机的带循环的规则集 4,000 个里，135 个多告诉了目标，合计 8,002 对 12,982，结果没有一个不同；
      移植的库的 242 条计时命令里一条多告诉了目标，142 对 149。
    - 【待定】它的修补正在做（`concept_B1_mepo_2026-12-20/s1_idle_plan/`，作者 2026-12-27 同意），并在作者下令的一次审计里再看
      （`concept_B1_mepo_2026-12-20/same_kind_audit/`）。在那之前这里只写 c3f3ea1 的事实；找 concept B1。
    第 1、3、7、10 项里标着 c3f3ea1 的几处连同本项，是作者 2026-12-27 在 concept B1 会话签收的代价 A 到 F（B1 转述「那就签收吧」）；
    各情形的全表在 `concept_B1_mepo_2026-12-20/s1_v_review/p1/REVIEW_2026-12-26.md` 第 5 节。
    这些情形里，改之前证出目标都只是另一条分支在另一个距离上又进了一次的副产品；两条分支在同一个距离上碰到目标时，改之前自己也丢。

目标取 β-η 范式（5.2，`contrib/concept` cd413f6）：
31. 带来的五处（concept B1 的报告 `concept_B1_mepo_2026-12-20/eta_final/REPORT2_2026-12-27.md` 第 5 节第 4、6、11、12、14 点）：
    - `of_concept` 在一个写成 η 展开的项上做出的副本，与在 η 收起的项上做出的是两个命题，`simp del` 照此区分。
      用户不写任何 η 展开的东西也会碰到：Isabelle 把 `case_prod ff` 印成 `λ(x, y). ff x y`，把 `Collect (case_prod gR)` 印成 `{(x, y). gR x y}`，
      两者读回来都是 η 展开的。照项用 `r[of_concept "…"]` 声明、再用 Isabelle 印出的文字删：改之前规则没了，改之后还在（B1 跑过）。
      只在副本里还留着这个 structure term 本身时才有这个差别，导入的位置声明的副本也一样；改写已经把它换成各字段的值时，两种写法做出同一个命题。
      出路：用副本的名字，或用声明时的那种写法。这是 Isabelle 自己的 `simp del` 的比法（`Thm.eq_thm_prop`，按 `aconv`）。
      【concept B1 2026-12-29 在 `contrib/concept` 32fc47a 与 0be96bc 上跑过（`concept_B1_mepo_2026-12-20/copy_text/worlds/Probe/Copy_Site2.thy`、`Copy_Site3.thy`）；设计 E 10.4 同此】
    - `concept_instance` 在一个写成 η 展开的值上可以留下 3 个子目标，改之前 2 个。
    - trace 里关于顶层目标的那几行印它的范式（15.2）。
    - 只对 ML 调用方：唯一的规则要的就是目标本身时，`has_applicable_rule` 答 false，改之前对 η 展开的目标答 true。
    - 只对 ML 调用方：一个带 β redex、只有一阶匹配才解得开的目标不再找得到。
    【作者把这个改动的设计交给 concept B1（B1 转述「ok 这个交给你自决」），2026-12-27 批准提交（「批准把"目标里写 λx. f x 和写 f 算同一个目标"这一项提交并推送」）；
    前两点在请批时告诉了作者；后三点（trace 那一行与两处只对 ML 调用方的）没有告诉，B1 在下一份报告里向作者点名（B1 转述）】

simp 里至少有一个变量不出现在被改写的项里的规则条件不照原样搜（8.2 的例外，`contrib/concept` c1e876b、2085431）：
32. 一个对每个值都成立、但只经带前提的规则才成立的条件，在那里不再证出。
    例：规则 `group (T A) ⟹ group (V A) [concept_intro]`，`group (T A)` 对每个 `A` 都成立；条件 `group (V ?A)` 证不出。
    上下文里带前提的 fact 不在此列：有 `⋀i. P ⟹ subgroup (S i)` 与 `P` 时证得出 `subgroup (S ?i)`（8.2，2085431 起）；但在一次搜索之内仍证不出。
    （测试 `tests/Search/Goal_Origins_Test.thy` 的 "through a premise" 与 "from a fact with a premise, for every value"。）
    【作者在 concept B1 会话（B1 转述）2026-12-31 定这项降级与范围，「通过了就批准」】

## 17. 引擎假设用户的配置满足的条件

本节挪到公共文件 3.6（作者 2026-12-27「此外建议把 B 计划中的工况拿出来放在各区共用的顶层计划文件中」）；
原来的 17.1 是那里的 3.6.1，17.2 是 3.6.2，条目与编号不变，第 9 条是新加的。节号 17 留着，因为进行中的方案与任务书引它。

# 第二部分

## 20. 范围与用词

- 第二部分管：fact 怎样交给包；拆与 activation 怎样写进 intro table；item rule；用 `[concept_extraction]` 登记的规则；introduction rule about an arbitrary structure；
  user-registered entailment；这两种规则的向前的那一半；intro table 的补全；被上限拦下的工作；删除与局部上下文；simp 的本地假设；缓存。
- 第一部分的词照用。另有：
  - 拆：用 destruction lemma 与 `[concept_extraction]` 登记的规则把 fact 拆开，拆到的每条 concept fact 进 intro table。
  - 被改写的条：structure term 在化成 selector-normalized form 时被 selector Simpset 改写了的 activation list 里的一条。
  - 定义给出的 entailment：concept 声明写下的那些：refinement 到它的 major parent、同类型的 header 假设 `D \<S>`、每个 concept 到谓词 `concept`。
  - 这两种规则：指 introduction rule about an arbitrary structure 与 user-registered entailment；它们的形状写作 `… ⟹ D ?S`。
  - 写在取出的结构上的前提：structure term 是从一个结构经 projection 取出的 view（`ring.add ?R`）或经带别的参数的 field 取出的结构（`graded.comp ?S i`）的 concept 前提；写在结构本身上的不算。
  - 向前的那一半：这两种规则在 activation 时做的向前的工作（第 31 节）。
  - 向前作用的规则：这两种规则，加上向前用的规则。
  - 标准做法：把一条规则在每条对得上的 fact 上向前用一次，结论当作新的 fact 进表并照常补强、拆、activation。向前的那一半拿它当比功能的标准。
  - 补强：3.6；补充的 activation：第 25 节。
  - 补全：给已经存下的 concept intro rule 补做一遍，只往表里加，不重做 activation（第 32、33 节）。
  - concept 的等式：由 projection 的定义式读出的等式与 header 的 `where` 映射的 field 的等式。实例的等式：实例的 source 的等式（view 等于 source）、selector 在实例上的值、`rewrites` 等式。
  - 被上限拦下的工作：13.3；theory 层里存下、以后接着做的见第 34 节。
  - 缓存：concept fact 的纯缓存（第 37 节）。
- 例子（下文反复用）：
  - `fdu: domain ?R ⟹ finite (carrier (ring.monoid ?R)) ⟹ ufield ?R`，introduction rule about an arbitrary structure；
    实例 `Zr: domain where monoid = Zm add = Za`，`ring.monoid Zr` 化成 selector-normalized form 是 `Zm`；
    `ufield` 的 activation list 比 `domain` 的多 `comm_group (units (ring.monoid ?S))` 与 `comm_monoid (group.monoid (units (ring.monoid ?S)))`。
  - `cc: cyc ?G ⟹ comm_group ?G`，user-registered entailment；实例 `Z7: cyc` 建在 `Z7m: monoid` 上，`group.monoid Z7` 化成 selector-normalized form 是 `Z7m`。
  - `cgI: group ?G ⟹ comm_monoid (group.monoid ?G) ⟹ comm_group ?G`：别的前提都是 concept fact。
  - `Lp: comm_group (ring.add ?R) ⟹ monoid (ring.monoid ?R) ⟹ P ?R ⟹ ufield ?R`：concept 前提都写在取出的结构上（HOL-Algebra 的 `ringI`、`cringI` 是这种形状）。
  - `ringI_q: q ?R ⟹ comm_group (ring.add ?R) ⟹ monoid (ring.monoid ?R) ⟹ ring ?R`：第一条前提是关系。
  - `pg: group (prod ?G ?H) ⟹ group ?G`：向前用的规则。
  - `hd: grp ?G ⟹ has_derived ?G`，user-registered entailment；`has_derived` 的定义给出 `grp (derived \<S>)`，与定义绕成一圈。

## 21. 本质

- 一条 concept fact 进到上下文，包默认什么都不做；明确交给包之后，assumption destruction 先拆、再做 activation，结果存进 intro table；
  `concept_fact` 从 intro table 倒着证 concept fact。
- 一般地后向优于前向；前向要有充分的理由，最好是量过的，包括在不用它的证明上量。
- 后向是一种优化：规则的结论还要接着做 assumption destruction 的地方，那份工作照向前的做法做。
  与标准做法比，功能上只许少这几类：上限边上的情形（被上限停下的地方不同）；给 schematic variable 找的值与它们的先后；31.7 列出的、已接受的各项差别。
  不以"少见"为理由；别的地方不许少证出东西。
- 为了时间，尽量少做 assumption destruction，认真考虑基于缓存的做法；按典型证明（AoA 产出的那种）的整体耗时判断，搜索的时间也算；实现一个机制花的力气不算代价。
- 名字、activation、导入三者各管各的：
  - 块里的短名只经 name space 解析（default fact qualifiers，lookup chain 由声明定下）；activation 从不打开 name space。
  - 导入只读 lookup chain 上的表。
  - user-registered entailment 影响 activation、搜索、xOF 的填法，以及靠搜索做的各种判断（第 30 节）；不引起导入，不改短名。
- 进 intro table 的各条路照同一套规矩拆、做 activation（实例声明、规则登记、导入的副本、证明里的 fact、simp 的本地假设、判 ambient structure 的前提）；
  这几种登记时不拆结论：item rule、introduction rule about an arbitrary structure、concept 的声明补出来的规则、这两种规则存下的多出的条与关系那一路放的产物（31.2）；
  实例的声明补出来的规则与向前用的规则的产物照这套规矩拆（32.4）。
- intro table 在 theory 层由补全保持完整：存下的规则碰上一条会改变它的声明，合起来的结果存一次；补全只加、不重做（第 32 节）。
  证明里、导入的副本与列出的几种例外仍可以过时。

## 22. fact 怎样交给包

- 配置选项 `auto_concept_extraction`，默认关；theory 层可以写 `declare [[auto_concept_extraction = false]]`。
- 关着时，fact 进上下文包只登记 11.4 的惰性的值，不拆、不进 intro table 与查找表；证明里的 `have`、`obtain` 也一样。
- 开着时，上下文按命题给一条 fact 建索引的那一处的钩子把它交给 assumption destruction。
  - 收：`assume`；`have`、`show` 的结果与 `have … if` 的前提；`obtain`；`note`；`{ … }` 的结果；陈述里的 `assumes`、`if`、`notes` 与 `obtains` 的 `that`；
    `subgoal premises`；`case`；证明里 `interpret` 证出的 locale 谓词；无名 `context … assumes … begin` 的假设与它的 `notes`；声明 locale 时它的假设。
  - 不收：theory 层与 local theory 层证的定理（`lemma`、`lemmas`、`declare`、`definition`、`context … begin` 里证的 lemma）；`interpretation`；
    证明里 `interpret` 带来的 locale fact；重新打开的 locale（`context L begin`）里的假设；calculation；`include`、`includes` 带来的 bundle 的 fact。
  - 同一条 fact 可能来不止一次；处理过的不再处理；便宜的判断看出没东西可给的跳过。
  - `using`/`from`/`with`/`note` 里点名的全局定理只进这个上下文，不进 static part；每次多一次便宜的判断（命题里有没有 concept fact），真有 concept fact 的才拆。
- 不论选项开关，总交给包的：
  - 写了 `[concept_intro]` 或 `[extract_concepts]` 的 fact；
  - concept 的块的 `C_axiom`；
  - instance context 的 `x_axiom`。
- attribute `[extract_concepts]`：不论选项，把 fact 交给包；同一条不处理两次；说明文字 `extracting the concept facts that follow from a theorem or lemma`。
  - 在 theory 层：把拆到的 concept fact 存进 theory；不记不是 concept fact 的部分；照声明处的上限，被拦下的工作存下（第 34 节）；
    locale 里的限制与 `[concept_intro]` 相同。
    有前提写不成 HOL 公式的定理，结论的 structure term 是裸的 schematic 变量或头是 schematic 变量的定理，与证明里一样不报错、不登记（3.5）。
- ML 函数 `extract_concepts`：处理给它的 fact；重复调用无害。
- 陈述的假设上写了 `[concept_intro]` 时当场拆，不论选项。后果：TAT 每次求值都付这份工夫。
- 撞 `concept_extraction_limit` 的 warning 让用户用 attribute `extract_concepts` 证出要的那几条（15.3）。
- TAT 的 base 在移植之后开这个选项（11.3）；TAT 的 base theory 现在还没有设它。
- Minilang（`CONCEPT_A_MINILANG_PLAN.md` 第 2 节；Isa-Mini 05c0050）：选项关着时，每条得到新 fact 的命令（含 `Intro`）把留给后面用的全部新 fact 合成一批，
  再做一次不带名字、带 attribute `extract_concepts` 的 note（`extract_concepts_for_minilang`；选项开着时不做，由钩子交）。
  不只交 concept fact。attribute 逐条拆，等这次 note 建索引时再一起进查找表，不按 binding 分开交（6.4）。
  证明开头也交一批：陈述的假设和外层证明已有的局部 fact，取证明上下文与 target 的 `Facts.props` 之差。
  AoA 的 `Have` 的结果也只这样交一次，其后的导入（INDEX 7.4）不再对它做 `extract_concepts`。
- Define（TAT 的 node）自己跑的 `lexicographic_order` 与 `pat_completeness auto` 不另交 fact：它们照 `fun` 跑它们的样子跑，成品文件里写的也是裸的 `by …`。
  等式的条件是这两个 method 的子目标的前提；method 里每次 simp、auto 假设这些前提时由 mksimps handler 拆（11.2），不随 `auto_concept_extraction`。
  method 证不出时目标照 Define 的设计交给 AoA，走 Minilang 的那一路。
  - 代价：extraction rule 从前提做出的不是 concept fact 的 fact（关系 fact）不经这条路进查找表，只靠它才关得掉的条件留着（第一条前提是这种关系的规则的结论除外：关系那一路放了产物，31.2），method 失败、目标交给 AoA；
    method 里每次 simp 在嵌套的上限 50 之下重拆前提，即第 16 节第 18 项那种代价。

## 23. 拆

- 拆是 assumption destruction 的第一步：用实例的 destruction lemma 与 `[concept_extraction]` 登记的规则把 fact 拆开；
  拆到的每条 concept fact 进 intro table，然后做 activation（第 25 节）。
- 拆不绑名字；去重看已处理过的命题；系统自己记下的 fact 带一个标记（11.1）。
- 带前提的 fact（前提里有没有 concept fact 都一样）处处拆、做 activation、计数，与不带前提的一样。
- 前提带在定理上，不假设；每一步读结论、做匹配（不做合一）；登记与算 activation list 用同一个遍历，带着前提 `C S`。
- `⟶` 与有界量词由普通的 extraction rule `mp`、`bspec` 打开（包声明它们），不写在代码里；`∧`、`∀` 是内建的。
- 规则的第一条前提经 net 匹配；别的前提留在得到的定理上；规则的 schematic 变量的下标抬到 fact 的之上；每个得到的定理都留下。
- 计层：一步 `bspec` 或 `mp` 算一层；`∧`、`∀` 不算。
- 便宜的判断把规则的结论展开到深度 10，在 β-η 范式上看命题里有没有 concept fact。
- `⋀i. i < n ⟹ kc (F i)` 这种条件由 condition solver 在这些假设下证，不另做局部的绕法。
- notation 不经这些规则；notation 只来自用户写的 mark。
- 某一步得到的东西等于 fact 自己的某个 concept 前提（或它的补强）时，这一步什么都不存、不做 activation、不拆（进来的那条 fact 自己除外）；比较的是实际要存的东西。
- 什么都不筛：前提里的变量在化成 selector-normalized form 后的结论里不再出现的也留着（`?i ∈ I ⟹ group K`）。
- 交给包的每个入口都拆；只告诉搜索、不拆的只有包自己算 selector-normalized form 或化简一条 fact 时假设下来的前提（6.1），那不是给调用者的入口。
- A concept fact whose forming left a concept-fact condition open has further parts: the fact with each such condition in front (section 25a).
- concept 的 header 里不带前提的假设不自动进查找表（11.3）。

## 24. 写进 intro table

- static part 只经一个私有的函数写：先在不含这条 fact 的 theory 上算，再把 fact 与算出的一切一次写进去。
- 往里登记的入口：实例的命令写一次它的 intro rule 与 fact；系统的规则成批登记（导入的副本也走这个入口，安全标记由调用方给，每条带着 `through_body` 标记的值）。
- theory 层用户登记、删除 `[concept_intro]` 规则时，导入要知道，好把形状合适的记成 concept 的表里的 note（E 区文件）。
- 声明 concept 时，每条 parent rule、view `q` 的规则与 `concept (C.q ?S)` 经系统的入口进表，结论照常拆、做 activation。
- 挡住并全存：登记一条规则时，包从 theory 建一个临时的上下文，固定规则自己的变量（前提带在定理上，不假设），在里面拆规则的结论、做 activation；
  拆与 activation 放进这个临时上下文的 intro table 的规则（下面叫临时表），再带着原规则的前提一次写进 static part（下面说的"导出"）。
  - 表里已有一模一样的规则时，挡住它的再次 activation；
    表里那一条只因这两种规则才在表里时不挡（第 25 节）；
  - 一次登记把拆时放进临时表的每条规则，带着原规则的前提全导出；
  - 规则、导入的副本、实例（含带条件的）都照这一条；
  - 闸跳过的 activation list 里的条不导出。
- 两处收窄：
  - 登记时，structure term 的头是规则自己的（固定的）变量的那些进临时表，但不做 activation；
  - 规则自己的那一条不再导出，所以用户的 `[concept_intro]` 规则永远不被抬成系统给的安全。
- 实例上从 parent 推出的结论由实例自己的 activation（带标记的条）存，不另写代码。
- 两条规则只在整个命题相同时算一样：`P ⟹ C t`、`Q ⟹ C t`、`C t` 是三条。
- 进 intro table 前，规则的结论在自己的前提成立的假设下化成 selector-normalized form（6.4），每条前提在它前面的前提成立的假设下化（公共文件 3.6.1 第 1 条；`contrib/concept` fd5d00c）；
  前提里的 concept fact 只告诉搜索，不拆。
- 安全标记：不带前提的是系统给的安全；带前提的在证明里不安全；theory 里存下的取声明时的判断；带前提的不加 `[intro!]`。
  - 遍历自己给第一阶段不带前提的 concept fact 加 `[intro!]`（`Classical.addSIs`）时，在不可见的上下文里加、加完恢复，照 Isabelle 内部声明的做法，
    所以 claset 里已有它时不印 "Ignoring duplicate safe introduction (intro!)" 等 warning（打开实例的块、证明里第二次交同一条 fact、补全时都会碰到）；
    用户自己写的 `[intro!]` 照旧由 Isabelle 报。【concept A 发现、concept C 转来；方案评审裁定，作者 2026-12-29 下令提交（`contrib/concept` 11c2f25）】
- activation list 在 concept 声明时写一次，之后不变：后来声明的规则、合并、这两种规则都不改它；这些规则走到的条也不并进任何列表。
- 后来的声明不重做早先 fact 的 activation。表里因此缺的，由补全补上（第 32 节）。
- 导入的副本保留原规则的安全标记：不带 `!` 的不安全，带 `!` 的是用户给的安全；位置是做副本的那条命令（合并时没有位置）。

## 25. activation

- activation list：12.1。
- activation：把 activation list 在 `t` 上实例化、化成 selector-normalized form、去重（只认一模一样）、存进 intro table；不加 `[intro!]`、不给 notation、不起名字。
- 这样存下的 fact 不再走 assumption destruction（列表已是闭包；后续工作除外，13.2）；做过的不再做。
- 第一阶段的 fact（进来的那条 fact、它的各部分、规则与实例给出的）的条目表里已有时，不做它的 activation；补强另加的条目各自这样判。
  例外：表里那一条的来源没有一个在这两种规则删掉以后还留得住时（它只因这两种规则才在表里：是这些规则存下的多出的条或关系那一路放的产物，31.2，
  或这样的条目经等式补出来的，31.6），照新的条目做它的 activation：
  整张列表，照常过闸、计数（12.4、13.2），做出的条的来源是拆的结果（32.2）；记在它名下的被上限拦下的工作照旧接着做。
  - 留不住的来源有两种：这两种规则；从一条自己也留不住的条目经等式补出来的那一路（一路查到底）。别的来源都留得住。
    范围与删除时算的相同（32.8）；theory 与块的层用同一个判断（32.7）。
  - 理由：表里已有就不做，凭的是放它的那次登记把活做全、结果存全了（13.2：只跳过已经做过的）。
    这两种规则存下一条时不做它的列表的 activation：列表里的条是作为 `D` 的列表里多出的条存在规则名下的，规则一删就随它走（31.6）。
    补全不放自己的东西：补出来的一条随它所补的那一条去留，它的列表里的条在表里也只是那些条补出来的。
    所以这条 fact 交来时，它的列表还没有在留得住的来源之下做过。
  - 做了之后，先交这条 fact、后声明规则，与先声明规则、后交这条 fact，表里的条目与各条的来源相同，删掉规则之后也相同（32.8）；
    上限与循环的边上、31.7 第 14 项除外。
  - 这不是补全重做 activation（32.1）：做的是交来的这条 fact 自己的那一次，另一种先后在同一次交来时做的就是它。
    一条条目至多这样做一次：做过之后它有了留得住的来源。
  - 范围：theory 层的每一种登记；块的层，连同陈述的假设进来的那个上下文（32.7）。
    证明里不这样做：证明之下的 theory 删不了规则，那些条一直在。
  - 来源照记录读（32.2）；同一次遍历里先由这两种规则存下、后又作为第一阶段的 fact 走到的条目同样算。
  - 那一条有一个留得住的来源时不做：交来的、别的规则的登记、要拆的补出来的规则都做过它的 activation；
    从一条留得住的条目补出来、单独存下的没有做过，但有它在时也不做（32.4；删除之后仍可随先后变的一种，32.8）。
  - 多做的一种：从这两种规则存下的条补出来、补出来时又拆过的那一条（实例的 `rewrites`），交来时照这条例外再做一次，
    因为来源的记录里看不出拆过没有；这一次不改表里的条目。
  【Fable agent 2026-12-16 受作者委托定：向作者报告，作者可推翻。
  "碰到表里一模一样的条目就挡"（作者 2026-11-27 04:06 UTC：「A：挡，并且登记时全存。可以」）凭的是"登记时全存"；
  只因这两种规则才在表里的条不在"全存"之内，所以只在这里开例外。
  已实现：`contrib/concept` c619521（concept B1），在 theory 层与块的各层上做，证明里不做（`only_by_rules`、`activates`）；
  它花的时间 2026-12-16 量过、当天 16:00:38 UTC 报过作者，作者没有表示反对，数在文末"2026-12-15 由 Fable agent 受作者委托接受的代价"第 37 项。
  全文在 `concept_B2_deletion_order_fable_2026-12-16/fable_deletion_order.md`。
  例外原先定的是"来源全是这两种规则"；同一个 Fable agent 同日改成跟着补全走，theory 与层用一个判断：
  原先以为经补全才到的那一种只在手工喂等式的测试里有，这只对不带 schematic variable 的条成立；
  晚声明的那一遍存下的带 schematic variable 的条会被后来的实例补全（32.7、32.8 的例子）。
  第二份决定的全文在同一目录的 `fable_deletion_order_followup.md`】
- 带标记的条、闸、快的那一步：12.2、12.3。补充几点细则：
  - 条的标记记着：规则的结论套在这一条的 structure term 外面的那一层、给出前提的是哪一条、是不是经 item rule 打的；几条规则都合格时取外面那一层里常量层数最少的。
  - 别的 concept 的 item rule 从它们的 activation list 读。
  - 预测：在那一层里、`u` 之外每个头是常量的子项上问 selector Simpset 会不会在那里改写，全都不会才跳过。
  - "不写着 `concept_instance` 定义出的常量"这个条件只留给快的那一步，对预测放开。
- 向前用的规则对得上的条（直接或经 entailment）去向不变：快的那一步、闸、item rule 的标记照旧跳过它，不为规则把它化成 selector-normalized form。
  - 规则在每一条上查，与这两种规则同一处（31.4），都在它的 selector-normalized form 上：没有被跳过的条用化出来的那个，被跳过的条用 activation 为它记下的那个
    （闸跳过的：标记记着的那一层套在前提记下的 selector-normalized form 上；快的那一步与 item rule 跳过的：这一条在 `t` 上的实例）。
  - 被跳过的条上对上了才造它的定理（31.4），不为它跑 selector Simpset；产物是下一轮要走的 fact，这一批照 31.5 数；这一条本身不数、不存。
  - 闸不跳过的条化成 selector-normalized form 之后才交给规则；selector-normalized form 与写出来的样子不同、规则又对不上 selector-normalized form 时，什么都不做（第 28 节写明的限制）。
  - 闸预测不准的三种情形（12.3）里，规则读的是预测的 selector-normalized form（31.7 第 7 项）。
  【Fable agent 2026-12-15 受作者委托定：向作者报告，作者可推翻。
  原文是"都不跳过：实例化、化成 form、交给那条规则"（作者 2026-12-06 08:02:45 UTC 确认；原文的 form 即 selector-normalized form）。
  那时被跳过的条上没有定理，规则没法在那里用；向前的那一半做出来之后，被跳过的条上已经在记下的 selector-normalized form 上取规则、要用时才造定理（31.4）。
  向前用的规则走同一处；与原文相比只在闸预测不准的三种情形里不同，别处产物相同，selector-normalized form 少算一次、少数 1。
  concept B1 的方案评审 2026-12-15 第 F3 项；决定的全文在 `concept_B1_forward_half_2026-12-10/plan_d_review_2026-12-15/veto_decision_fable.md`】
- 没有 item rule 的条（第 26 节那三类）照常实例化、在前提下化成 selector-normalized form、补强，新的才存（structure term 的头是 schematic 变量的不存）。
- 补充的 activation：补强实质发生之后，对新 concept 与旧 concept 的 activation list 的差补做；其中带标记的条在去重之后照样过闸与比较。
  - 差在项上算（31.2 的同一个函数）：旧 concept 的一条给出新 concept 的一条，是两条的命题在两个 structure term 上相同；这条 fact 的前提不算在内。
    所以两条只差结果本身就带着的前提（任一边多一条前提，或前提的次序不同）时，新 concept 的那一条也做（文末第 44 项）。
    【审计的 R11，一个 Fable agent 替作者定（AR11，`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/AR11/REPORT_fable_2026-12-26.md`）；
    `contrib/concept` 6ac795c，作者 2026-12-28 下令提交】
- 碰到：activation 经过它跳过的条、或已到过的条时，算碰到这一条：记在它名下的被上限拦下的工作（上下文里的或 theory 里存的）接着做；
  只在有这种工作时才做；为此做的化成 selector-normalized form 不计数。
  碰的是这一条在 fact 的前提下的样子（activation 在 fact 的前提下得到的命题）；第 26 节存下的样子与它不同时，两样都碰。
  碰不随存法变【concept B2 2026-12-13 定】。
  关系那一路放的产物进表时同样碰到表里与它相同的条目（31.2）。
  第一阶段的一条 fact 碰到它的每个条目，表里原来有没有都碰（`contrib/concept` 8c91517；原先只碰表里已有的）：
  条目是新的时，记在它名下的工作可以是这条 fact 作为别的 fact 的列表里被跳过的一条、或作为 activation 走到的 fact 时留下的（13.3）。
- 计数：12.4、13.2。
- 上限的估计：一条的前提一路都是被跳过的条、追到 fact 时，闸的去向在估计时就定了；只有闸不跳过的条算作要化成 selector-normalized form 的；所以估计不低于实际化成 selector-normalized form 的条数。
- activation 也用这两种规则够得着的 concept 的列表，在每一处 activation 都这样（第 31 节）。

## 25a. A fact formed while a concept-fact condition stays open

- What is recorded. A fact is brought into its selector-normalized form by one run of the selector Simpset on its conclusion (section 4, section 24).
  A rewrite of that run whose condition is a concept fact that is not closed is left out, and the term stays as written there (公共文件 3.6.1 第 4 条).
  The run records each such condition: one that the subgoaler of the selector Simpset hands to the search (section 4) and that neither a premise of the simplifier nor the search closes. Each once.
  - Every concept fact counts as such a condition: `C t` for any concept predicate `C`, as well as `concept t`; the type layer hands each of them to the search.
    `C t` is not turned into `concept t`: `C t ⟹ concept t` holds, the converse only at the structure term of an instance (A 区文件 3.3).
  - Only the run on the conclusion records. Not the runs on the premises of the fact; not the form of a goal or of a value argument, which the search makes where it needs it (5.2, 5.10);
    not a run inside a search; not the run of a copy or of a template instance. A run that reaches the step bound records nothing.
  - A condition that mentions a variable bound in the term is recorded closed over it (`⋀x. concept (… x …)`), as 32.4 puts such a condition in front.
  - No other kind of condition is recorded: a condition that is no concept fact, or that has a schematic variable of the rule,
    is closed only by a premise of the simplifier or by the selector Simpset itself, and no fact handed over later closes it.
- What it gives. For a fact `F` and a recorded condition `c`: the theorem `c ⟹ F`, brought into its form with `c` held,
  as the conclusion of every theorem is formed under its premises (section 24). Where its conclusion is that of `F` it is nothing.
  - One condition at a time; what the forming of `c ⟹ F` records gives the same of it. So each set of conditions that can come to hold has its theorem: up to 2ⁿ − 1 for n conditions.
  - The conditions in front stand in the order of terms, before the premises of `F`: one set of conditions gives one proposition, whichever way it is reached.
  - `F` as written stays too: where `c` never comes to hold, a goal in the written form is proved by it.
- Wherever a fact is taken apart (section 23) these theorems are parts of it, as the conditions of the instance that makes its structure term are:
  in a proof, at a level of a block, in the context of a statement, for the premises that simp takes in (11.2),
  and on a theory, where the theorem of an instance, a theorem marked `[extract_concepts]` and a completion that is taken apart (32.4) are taken apart.
  - A fact of the first stage: the step that takes it apart gives them, whether or not its structure term is that of an instance.
    At the fact handed over the step begins whatever the limit; elsewhere the limit may refuse it (13.2, 13.3; the trace line in 15.4).
  - An item that an activation forms, stored or not: they belong to its further work (13.2).
    An item leaves out the conditions that the entry being activated recorded itself: the theorem of that entry for the condition is activated in its own right and gives the item with the condition held.
  - Each is then a fact with premises like any other part: counted, strengthened, put as an unsafe rule, activated, taken apart, met by the forward-acting rules; no name, no notation.
  - Not where nothing is taken apart: a premise that is only told to the search (section 23); the product that the relation's route puts (31.2).
- A rule that is stored without being taken apart has no parts.
  On a theory completion stores its theorem with the condition in front, as for every equation with conditions (32.4);
  for that the concept-fact premises of a rule added by `[concept_import_simp]` are conditions (33.6). That entry has the rule as its source and goes with it (32.8).
- On a theory a fact formed after the equation so has the same theorem twice, as a part and as a completion of its own entry: one entry with both sources (32.2).
  The part is taken apart; a completion stored alone is not (32.4).
- So the goals proved do not depend on whether the fact that makes `c` provable came before or after.
  Example (`zq` an instance of `cgroup` under `Qz 0`; `group.monoid zq = zm` under `concept zq`): after `hm (mkhm (mpair (group.monoid zq) zn))` the table has it as written,
  `concept zq ⟹ hm (mkhm (mpair zm zn))`, and the item `hm (mkhm (mpair zm zn)) ⟹ comm_monoid (mpair zm zn)`;
  once `Rq zq` or `Qz 0` is handed over, `comm_monoid (mpair zm zn)` is proved, and `by simp` proves the goal written with `group.monoid zq`.
  The method `concept_fact` proves a goal in the rewritten writing and leaves the condition of the instance where the condition is unknown (after the fact above alone it leaves `Qz 0`).
- Still dependent on the order:
  - a premise that is only told to the search;
  - the product that the relation's route puts without taking it apart (31.2);
  - the limit's edge: a refused step is stopped work, continued when the fact is handed over again under a higher limit;
  - a condition under a congruence rule that holds only on the set that the rule assumes: it is recorded as `⋀x. concept (f x)`, which is more than is needed (32.9 has the same item for completion);
  - on a theory, an entry registered before the equation: completion stores its theorem with the condition in front alone, within its own limits (32.9, 33.1);
  - the tables themselves: where one hand-over gives both the fact and what closes its condition, the rule with the condition in front is stored although nothing needs it; the goals proved are the same (32.1);
  - for the classical reasoner, the writing in which a fact is a safe introduction rule (11.1).
- Measured: `concept_reasoner_next/order_f1r/fa2/REPORT_fable_2027-01-01.md` sections 2 and 3 (the library: no such fact in a proof, a block, a statement or a simp premise; no part made),
  `decide2/DECISIONS_fable_2027-01-02.md` section 1; the costs are in section 39.
【The owner decided to fix the order dependence this way (2027-01-01 「要修，交给 Fable agent 定 F-A2 的细节」);
a Fable agent decided the details (`concept_reasoner_next/order_f1r/fa2/REPORT_fable_2027-01-01.md`), a second the theory level, 33.6 and 公共文件 3.6.1 第 11 条
by the owner's delegation (2027-01-02 「你全部交给 Fable agent 自决好了。」, `decide2/DECISIONS_fable_2027-01-02.md`);
the owner approved writing it in and signed the cost of 33.6 (2027-01-02 「可以」), and widened the conditions from `concept _` to every concept fact
(2027-01-02 「可以，三处都按任意 concept fact 条件放宽」). Not implemented yet (section 38)】

## 26. item rule

- 本质：不带标记的一条只取决于 concept，不取决于交来的 `C t` 的 `t`；所以 concept 声明时把它登记成一条后向的规则，activation 不再每次把它化成 selector-normalized form、存下。
- 哪些条有自己的 item rule：同时满足
  - 没有声明时登记的规则给它打标记；
  - 唯一的前提是 `C ?S`（带别的前提的见第 27 节）；
  - 谓词不是 `concept`；
  - structure term 的头不是 schematic 变量，并且 `?S` 出现在 structure term 里。
  - 提到 `concept_instance` 定义出的常量的条也一样登记。
  - 有自己 item rule 的：view、带别的参数的 field、view 上的普通函数、view 的 refinement 上的条；后代的与嵌套的 view 的条没有，祖先或 view 的 item rule 已给它打标记。
  - 没有 item rule、照第 25 节做的：structure term 的头是 schematic 变量的（做出来也不存：表不收这种键）；structure term 里没有 `?S` 的（每次 activation 都存）；
    谓词是 `concept` 的。
- 登记：
  - 登记规则本身：补强过的那一条，加上它在 view 下面那个 structure term 上的 `concept u`；结论不拆。
  - 存在 static part，键是 structure term 的头；与 activation list、标记在同一次写入里写。
  - 登记时断言：每条 item rule 化成 selector-normalized form 之后、补强之前，字面上就是它那一条。
    表里的是补强之后的：补强让实例上的 `D u` 顶替了它时（3.6），存下的那一条沿 parent 边给出它，不是字面给出，断言不说这一条。
  - 它不是用户登记的：`[concept_intro del]` 删不掉，对它的定理写 `del` 报 `Not a declared concept_intro rule:`；
    parent rule、view `q` 的规则、跨 major chain 的 view 的 header 假设的规则、`C.q.concept` 也是这样。
  - 位置：concept 的声明处。
  - 安全：照声明时的判断：`u S` 沿它的 view 所 presuppose 的 fact 沿 parent 边给出 `C S` 时是系统给的安全，否则不安全。
  - 名字：声明 concept 时系统生成的规则都有 name binding（`concept_entailment` 里通往谓词 `concept` 的那一行不起名，A 区文件 4.2）；item rule 的名字绑在 activation list 里的条本身（`C ?S ⟹ D v`）上。
    表里 item rule 自己的那一条记这个名字（3.2）。
    补强让实例上的 `D u` 顶替了它时（3.6），补强做出的那一条没有名字；它旁边的 `concept u` 也没有名字。
    补强做出的那一条本身又是列表里有自己 item rule 的一条时（带别的前提的，第 27 节；声明时的遍历两条都留），
    两条命题相同，并成一条，带那条 item rule 的名字（3.2）。
    - 陈述与 header 假设的 fact `C.a` 相同的 item rule 用那个名字；
    - 其余按列表次序合成一条 fact `C.item_rules`：空时不绑，不带 attribute，导入不复制，`context C` 里读作 `item_rules`；
    - `item_rules` 在每个 concept 里是保留名，三句报错：
      - `The name "item_rules" is reserved and cannot be used as the name of an assumption`
      - `You cannot name a component as "item_rules"⌂ as it is reserved for a fact of the concept "twin"`
        （只对 view 与带 qualifier 的 parent：它们的规则会绑成 `C.item_rules`；field 可以叫这个名字，测试 e50）
      - `The name "item_rules" is reserved and cannot be used as the name of a theorem`
        （concept 里的 `concept_instance` 用这个名字也报这一句）
  - 补强与补全得到的规则不起名字（3.2）。
    第 31 节只给 activation 读的那几条，它们的定理带着登记的规则的名字的 hint（Isabelle 自己带名字的办法）；比较、去重都不读它【concept B2 2026-12-13 定】。
    读它的是：循环报告；向前的那一半记进一条 fact 的来路（`way`，供 `Concept_Fact.covering` 列出路上的规则）；
    在表里找不到登记的那条规则时 `rule_of_row` 用它作名字（`concept_reasoner.ML` 2531–2541，一个 agent 2027-01-01 读代码时发现，原文说只有循环报告读它）。
  - item rule 与表里别的规则一样参加补全（第 32 节）；这不代替在实例上存被改写的条。
- 搜索那边：
  - 匹配时消前提：匹配一条规则时，恰好是 `Trueprop (E w)`（没有 `⋀`、`⟹`、schematic 变量）的 concept 前提，
    若一条不带前提、mask 成立的表里的 fact 沿 parent 边给出它，就当场关掉，不提成目标。
    - 盖住：字面的 fact、refinement、嵌套的 view、打开的带量词的 fact、theory 里的 fact；
      盖不住：带前提的 fact、只经假设或另一条 item rule 才到的前提、目标里局部假设的前提。
    - 它只是优化：完全关掉也不改变能证出什么。
    - 每个解的生效距离与条件不变；并列的解谁在前可以变，但选取要稳定；`concept_fact_goal_limit` 的定义不变，数到的目标变少。
  - 给目标的 schematic variable 找值是后向的：目标来时，展开上下文 fact 里经 item rule 带标记的条；不在 activation 时把它们放进上下文的 concept fact。
    - 取 fact `D t` 的条件：目标的 concept 在 `D` 给出的 concept 里，或在 `D` 的经 item rule 带标记的条够得着的 concept 集合里（声明时算好、随列表存下）。
    - 展开的条在 fact 的 selector-normalized form 上实例化，按列表逆序放在 fact 最新的那一行；化成 selector-normalized form 但没存下的条连同它的 selector-normalized form 记下。
    - 拆出的 fact 永远排在用户陈述的 fact 之后；展开的条读在拆出的那一部分里、fact 最新那一行的位置。
    - 只有不带别的前提的条参加给目标的变量找值。
    - 沿 parent 边走只进能给出目标 concept 的 concept；每个 concept 的这个集合在声明时算好存下，找值用它；这些集合只按定义给出的 entailment 算。
      匹配时消前提照搜索的走法沿 parent 边走，也读 user-registered entailment（3.7、第 30 节）。
    - 与 activation 时存下相比的差别：一轮之内的次序；实例上没改写的写法多给一个值；陈述的 theory fact 也给出它的条；
      一条照写出来的样子陈述、selector-normalized form 不同的 fact，同一个候选值可能给两次（是重复，不丢东西）；
      补强给出的 `concept u` 不作为 `concept ?x` 这种目标的候选值。
    - 【待定】把展开做成每行惰性算出的一部分：整体做出来量过再定。
    - 这种找值留着，不去掉【作者 2026-12-14 12:34:43 UTC「同意 跳过的条照旧给值，等真实材料来了再数」】。
      有了移植的库或 AoA 的运行之后，用已有的计数器数真实的证明读到展开的条的次数；
      20 个测试会话里量到的 0 次只说明包自己的测试，不说明真实的使用。
  - 生效距离：带前提的 fact 上的条：快的那一步或闸跳过的只经 item rule 到达；不跳过的化成 selector-normalized form，没被改写的不存，被改写的照下一条存。
    经 item rule 到达时，生效距离是 item rule 那一步与 fact 那一步各自的 leap 之和（`H ⟹ graded T`：1 变 2）；
    item rule 那一步自己也留下条件时（第 27 节的 `Q`）照 5.3 再加那一步的，两步的 leap 都是 1 时是 3。
  - 带前提的 fact 上被改写的条，凡带标记的，存成标记它的规则在它前提所说的项上的实例，不带 fact 的前提，不安全；与向前的那一半同一种存法。
    标记它的规则是 item rule 还是登记在 view 上的规则都一样：挪动过的条与没挪动的同样计数【concept B2 2026-12-13 定】。
    存下的那一条总是不安全，不再随 fact 带 `!`：`[concept_intro!] grp G ⟹ grp (pam.grp G H)` 上被挪动的 view 的条存成
    `grp (pam.grp ?G ?H) ⟹ mon (pam.mon (grp.mon ?G) ?H)`，不安全；它仍在生效距离 0 上证出，推导多一步。
    量过：300 个实例的世界与十份替身上没有一个目标的距离、条件或安全变了，重放 0.93–1.01 倍；
    特意搭的深的例子（`G5_Wasted`）上一次搜索做的步数与提的目标从 4 变 8。
    照旧带着 fact 的前提存的，只有既不带标记、又没有自己 item rule 的条（上文"没有 item rule、照第 25 节做的"那三种）。
    带标记的条，给它前提的那一条这次 activation 没有为它记下 selector-normalized form（12.3）时，存在站在 fact 的位置上的定理上：
    补充的 activation 里那一条在去重时去掉了；或者在向前的那一半里，那一条由走到的 fact 或 `L` 的前提给出（站在那里的是 `D t ⟹ D t`，31.2）
    【concept B2 2026-12-13 定】。
    例：`graded` 带别的参数的 field 是 `graded.comp`（第 20 节）；selector Simpset 里有等式 `graded.comp (mkm x) i = Fm x i`。
    交来 `H ⟹ graded (mkm c)` 时，条 `comm_group (graded.comp (mkm c) ?i)` 化成 selector-normalized form 是 `comm_group (Fm c ?i)`，被改写了；
    存下的是 `graded (mkm c) ⟹ comm_group (Fm c ?i)`，不是 `H ⟹ comm_group (Fm c ?i)`。
  - `concept_fact_max_leaps` 默认 20；照本节的数法（各自 leap 之和），在这个上限处丢的目标是已接受的。
- 向前用的规则在 item rule 的结论上的产物必须有：activation 时规则在这一条上作用，这一条被跳过时在为它记下的 selector-normalized form 上（第 25 节）；
  存着的 item rule 上的产物由补全做出（第 32 节），规则后于 concept 声明、先于 concept 声明都做，两种先后证得出的目标相同（32.1）。
  - 规则后于 concept 声明：规则登记时走存着的 item rule（32.5）。
  - 规则先于 concept 声明：登记 item rule 的那一次写入，就是 32.1 说的"一条 concept intro rule 在 theory 层登记时"；
    它对着已经记下的向前用的规则走 32.5 的同一遍，以每条 item rule 为走到的 fact。登记 item rule 不为此另写代码。
  - 产物带着 item rule 的前提 `C ?S`，照第 28 节接着拆，受 `concept_extraction_limit` 管（32.4）；它是拆的结果（32.8）。
  - parent rule、view `q` 的规则与跨 major chain 的 view 的 header 假设的规则不经这一步：它们登记时结论照常拆（第 24 节），
    先于 concept 声明的向前用的规则在那次遍历里就用上了。
  - 例：concept `gp` 的 header 有 `a: "'a group"`、`b: "'a group"` 与假设 `comm_group (gprod (gp.a \<S>) (gp.b \<S>))`，
    它的 item rule 是 `gp ?S ⟹ comm_group (gprod (gp.a ?S) (gp.b ?S))`。
    向前用的规则 `F: comm_group (gprod ?G ?H) ⟹ comm_group ?G`（31.4）在它上面的产物是 `gp ?S ⟹ comm_group (gp.a ?S)`。
    `gp t` 证得出而没有交给包时，目标 `comm_group (gp.a t)` 靠这一条证出；`F` 声明在 `gp` 之前或之后，表里都有它。
  【Fable agent 2026-12-14 受作者委托定】
- `concept_instance`：stage one 只要有 item rule 用得上一个 obligation，就把它原样留给 stage two
  （关于新实例自己的 view 的目标在此之前照构造拆开：view 的值取自一个没人知道性质的 structure term 时不改写成它，C 区文件 6.2）；
  stage two 在生效距离 0 上跑 `concept_fact`（不安全的规则只在不留条件时用得上，C 区文件 8.5）；失败时用户拿到原样的 obligation。
- 合并与声明：列表与规则出自同一次声明，所以合并时共同祖先的条跳过；每条自己的 item rule 在表里多一条规则；声明时那次遍历什么都不跳；item rule 不挡住后来的声明。
- 导入不复制 item rule：它不是 concept 的表里的 note。
- 删掉一条登记的规则，它让 activation 跳过的条也一起没了。
- 用户看得到的：数到的目标与 activation 变少；trace 里出现 item rule；实例上没改写的写法多一个目标；`C t` 证得出、但从没交给包时，`t` 的 view 上的目标（如 `comm_group (twin.a t)`）现在经 item rule 证得出；
  声明时表里的规则变多；前提只经另一条 item rule 才到时每步多一个目标。
- 被声明处上限拦下的一种很窄的形状（activation 的结果就在实例项本身上、它的 concept 与实例的 concept 互不给出、再往下的工作在声明处被拦下、
  实例的 concept 有带别的前提的条）：证明里的 activation 不补出那些条；属于上限边上的情形。

## 27. 带别的前提的 item rule

- 带别的前提的条 `C ?S ⟹ Q ⟹ D v` 也只取决于 concept：声明时登记成一条带 `Q` 的后向的规则；
  凡有声明时的规则给回它的结论、只留下恰好 `Q` 或什么都不留的地方，activation 跳过它。
- 已提交：`contrib/concept` d47fcfb（concept B1，2026-12-18，作者下令），过了代码评审（`concept_b27_code_review_2026-12-17/ruling.md`）。
- 量到的（concept B1 2026-12-17，`concept_B1_forward_half_2026-12-10/gate27_gap_2026-12-17/measure_b27_results.md`；单线程，8 轮，不含 GC 的 CPU 毫秒，最小值，
  开始量时 1 分钟负载 1.1；基准是同一份代码、开关拨回照今天存；concept 有 1、4、16 个带下标的 field，就有 2、8、32 条带 `Q` 的条）：
  - 少的：交 `C G` 0.238 → 0.044、0.926 → 0.062、3.457 → 0.078（带前提的 `P ⟹ C G` 相同）；手上有 `C G` 时要 field 0.527 → 0.372、1.459 → 0.472、4.047 → 0.479。
  - 多的：在实例上交带前提的 `P ⟹ C Lf`，闸一条也不放过、每条照样化成 selector-normalized form：0.318 → 0.402、1.355 → 1.735（各轮重叠）、5.800 → 7.006；
    手上没有关于 `G` 的 fact 时要 field 的 view 上的目标：0.090 → 0.124、0.102 → 0.144、0.106 → 0.150。
  - 分不出的：concept 与实例的声明、挤的键、从表里证的目标、实例上的目标、重放、第一次测量里的交 fact 各行。
  - 表：16 个 field 的 concept 声明时多 48 条，它的实例声明时 17 → 33 条；证明里交一次 `C G` 只加 1 条（今天 4、13、49 条）。每个目标的结果两边相同。
  - 量不到的：这次改动里两种设置都要跑的部分（登记时的安全判断与断言等）两边都有，各行里看不出它的价钱。
- 分类：同第 26 节，去掉"唯一的前提是 `C ?S`"；提到 `concept_instance` 定义出的常量的（别的前提里也算）照样登记；不登记的三类同第 26 节。
- 登记：键是 `v` 的头；位置是声明处；不是用户登记的；与不带别的前提的 item rule 同一次写入；登记补强过的条加它的 `concept u`；不拆；名字照第 26 节。
- 安全：声明时的判断读每条前提：结论所 presuppose 的 fact 给出 `C ?S`、也给出每条别的前提时是系统给的安全；所以别的前提不是 concept fact 的都不安全。
- 带标记推广为：条 `C ?S ⟹ Q ⟹ D v` 带标记，当且仅当某条声明时的规则 `E ?x ⟹ R ⟹ D (…)` 字面上给出 `D v`，并且
  - `Q` 为空、`R` 为空，前提由 `C ?S` 或列表里另一条不带别的前提的条给出（就是第 26 节的定义）；或
  - `R` 恰好是 `Q`，前提由 `C ?S` 本身给出。
  - `Q` 不空而 `R` 为空的不算标记：不带 `Q` 的规则够到一条带 `Q` 的条，不让它被跳过（那样跳过会丢目标，本节末条）。
    这种条与别的带 `Q` 的条一样登记自己的带 `Q` 的规则；它是不是被跳过，只由带着 `Q` 的路决定：上面第二种、它自己的规则。
    所以带 `Q` 的条一律有自己的规则（登记不了的照今天那样存下，见下一条），不必分出这一种。
    【concept B2 2026-12-17 定，取代同日"照第 25 节存下、不登记自己的规则"的那一个：两种先后下都建出来不丢（本节末条）；向作者报告，作者可推翻】
- 没有第三种标记：经列表里另一条恰好也带 `Q` 的条够得到的条，不经那一条打标记，各有自己的带 `Q` 的规则（登记在它的 view 的键上）。
  - 量过（concept B1 2026-12-17，`contrib/concept` 4a2c910 加开关的副本，30 条带 `Q` 的条、两个世界、各 30 个目标；
    结果在 `concept_B1_forward_half_2026-12-10/gate27_gap_2026-12-17/measurement_results.md`）：两种做法下没有一个目标的结果与今天不同，
    被跳过的条在 `Q` 之下化成的 selector-normalized form 与预测逐条相同。
  - 各有自己的规则时没有一行比今天慢出离散；打标记的那一种有两行慢出离散（`gfam` 的 view 在实例上的目标多 0.17 到 0.19 毫秒，另一行多 0.07 毫秒）。
    交 fact 时今天要存带 `Q` 的条的地方，两种做法都快得多（如 0.291 → 0.060 毫秒、0.491 → 0.065 毫秒）。
  - 代价是规则多：这批材料声明时进 theory 的条目今天 18、打标记 29、各有规则 40；`group.monoid` 的键上 1、1、6 条。
    那些键上的目标读到的候选都是 2 个，时间分不出；真正挤的键没有量到。
  - 取它还因为少一种标记：不必比"恰好同一个 `Q`"，也没有一条条既够第一种又够第三种时谁先的问题。
  - 登记不了自己的规则的条（structure term 里没有 `?S` 的）照今天那样存下。
  【concept B2 2026-12-17 定；向作者报告，作者可推翻】
- 带别的前提的规则只在 `C ?S` 处算作打标记的规则，不经列表里的条；这保住留下条件的那条路。
- 快的那一步不看别的前提里的常量；闸不改。
- 搜索不加新代码：匹配时消前提盖住 `C t` 与是 concept fact 的别的前提；条件按次序关；规则留下的变量交给找值那一步。
- selector Simpset 在 `t` 上改写了一条是 concept fact 的别的前提、而这一条仍被跳过或化成 selector-normalized form 而不存时，规则里的前提仍是声明时的写法，
  匹配时消前提对不上已是新 selector-normalized form 的 fact：这个前提作为目标提出、经它的 selector-normalized form 证出，比匹配时就消掉多 2 个目标
  （这个前提与它的 selector-normalized form 各数一个，5.2），生效距离不变。
  【原写"多 1 个"；concept B1 2026-12-17 的测试数出来是 2 个：fact 的写法对得上时 1 个目标，被改写时 3 个；照 5.2 改】
- `concept_instance` 的 stage one 原样留下它们用得上的 obligation；它们不参加给目标的 schematic variable 找值。
- 多余的自己的规则留着，无害。
- `Q` 不空而 `R` 为空的条为什么不靠不带 `Q` 的规则跳过：条自己的 `Q` 关掉同一个项上两条改写之一的条件时，那样跳过会丢目标。
  - 用构建做出来了（concept B1 2026-12-17，`contrib/concept` 4ee463b 对开了跳过的副本；
    材料与六种做法在 `concept_B1_forward_half_2026-12-10/gate27_gap_2026-12-17/gap_and_remedies.md`）：
    条 d 是 `lkf ?S ⟹ QF (f ?S 1) ⟹ comm_monoid (group.monoid (PF (RF (f ?S 0))))`，
    两条等式是 `QF (f (kf y) 1) ⟹ RF (f (kf y) 0) = f (kf y) 0` 与 `PF (RF (f (kf y) 0)) = QG y`。
    交来 `lkf (kf z)` 时，目标 `QF (f (kf z) 1) ⟹ comm_monoid (group.monoid (PF (f (kf z) 0)))` 今天由 d 存下的条目证出，开了跳过就证不出；
    照用户写的样子（`… PF (RF (f (kf z) 0))`）问，两边都证得出。
  - 丢的不只在闸上：fact 先声明、等式后声明的那种先后丢同一个目标。今天是补全拿着 d 自己的前提补出移过的写法；
    跳过之后通到这一条的路上没有东西带着 `Q`，等式的用户前提在补全里又不放在前面（32.4）。
    所以第一种标记（`R` 为空）都丢，前提由 `C ?S` 给出的也在内；第二种（规则恰好带 `Q`）与经带 `Q` 的条够到的（当时叫第三种）在两种先后下都不丢。
  - 第一种标记的条，结论不带 `Q` 也成立；它多给的只是 `v` 在 `Q` 之下的 selector-normalized form。要丢，还得那两条改写不再合到一处。
  - 这种改写落在结构位置上，不靠闸在值位置上照字面比。
  - 六种做法里取"给它登记自己的带 `Q` 的规则"：与经带 `Q` 的条够到的那一种同一条规矩，带 `Q` 的条不必再分种。
    建出来了（concept B1 2026-12-17，4a2c910 加开关的副本，开关多一个值；输出与 diff 在同一目录的 `k27_O1/`）：
    - 两个 fixture 上，条 d 在两种先后下都不丢。等式在前时闸不放过它，它照今天化成 selector-normalized form、带着 `QF` 存下；
      fact 在前时快的那一步跳过它，等式声明之后移过的目标经它自己的、补全出来的规则证出
      （`⟦lkg (kg ?y); QF (g (kg ?y) 1)⟧ ⟹ comm_monoid (PG (g (kg ?y) 0))`）。照用户写的样子问的与两个对照也都证出。
    - 材料上（30 条带 `Q` 的条，小的那个世界，只看结果、没有量时间）：30 个目标在今天、别的带 `Q` 的条各有规则、连这种条也有规则三种设置下
      都是 24 个证出、6 个证不出，没有一个不同。被跳过的条在 `Q` 之下化成的 selector-normalized form 与预测没有一处不同。
    - 带 `Q` 的 30 条里有自己的规则的 19 条，登记不了的 11 条；声明时进 theory 的条目 41（这种条不登记时 40，今天 18），挤的键上的条数不变。
    - 代价：材料里只属于这一种的那一条（`wk` 的第 1 条）交 fact 时不再存，问到它的目标改由 `wk` 不带 `Q` 的那一条的规则证出，提 3 个目标（今天 1 个）。
      它另有一条不带 `Q` 的，是多余的条；不多余的只有 fixture 里的 d。
  - 没有取的：照今天那样留着（也不丢，但带 `Q` 的条要分出一种，这种条交 fact 时照样化成 selector-normalized form、存下）；让闸也看 `Q`（只管住一种先后）；
    不把它算进列表（今天证得出的两个目标证不出）；让补全带上等式的用户前提（改动整个补全）。
  - "第三种在两种先后下都不丢"建出来了（concept B1 2026-12-17，4a2c910 加开关的副本，材料在同一目录的 `k27_phase1/`）：
    同一条经不带 `Q` 的条与带 `Q` 的条都够得到时，照第三种打标记，它被跳过（fact 在等式之后时由闸，在等式之前时由快的那一步），
    移过的目标在两种先后下都经带 `Q` 的那一条补全出来的自己的规则证出；改成各有自己的规则时也证得出。
    把每条被跳过的带 `Q` 的条在 `Q` 之下化成 selector-normalized form、与预测比的核对，在各种设置与先后下没有一处不同。
  - 第二种（`R` 恰好是 `Q`，前提由 `C ?S` 本身给出）也建出来了（concept B1 2026-12-17，b7281d2 加第 27 节实现的副本；
    测试 `Items_Further` 与 `Items_Further_Order`，提交时 84 项与 45 项）：
    后代从祖先继承来的带 `Q` 的条由祖先的带 `Q` 的规则打标记，自己不登记规则；祖先关系之外的、或在别的 `Q` 之下重述的，登记自己的规则；
    两个缺口 fixture 的后代上，移过的目标、照用户写的样子问的、各个对照在两种先后下都证得出。

## 28. 用 `[concept_extraction]` 登记的规则

- `[concept_extraction]` 只在 theory 里收；证明里写它报 `Cannot declare a concept_extraction rule inside a proof context`。
- 形状：至少一条前提；第一条前提经 net 匹配；结论里的变量都要出现在某一条前提里（不限于第一条），结论的头是变量时要出现在第一条前提里（拒绝的第 8、9 句）；
  结论不是 HOL 命题的、有前提写不成 HOL 公式的（3.5）拒绝。"结论只说第一条前提里已有的东西"是下面跟着模式走的检查，不是形状。
- 检查只读文本，在结论里找第一条前提没有的东西：
  1. 打开结论：`⟶`、`∧`、`∨`、`¬`、`∀`、`∃`、`∀x∈A`、`∃x∈A` 一层层打开，剩下一个个原子命题；量词绑定的变量此后算被绑定的变量；`⟷` 不打开。
  2. `t ∈ c a₁ … aₙ`（`c` 不是 selector 也不是 view 的 projection，`t` 是函数类型）读作头是 `c`、参数是 `t, a₁, …, aₙ` 的原子命题（`?h ∈ hom ?G ?H`）。
  3. 头是变量的原子命题不往里看（`mp` 的 `?Q`、`bspec` 的 `?P ?x`）。
  4. 头是常量的原子命题，每个参数从外往里走；走到子项 `t`，照第一条对得上的办：
     - 是第一条前提的子项（量词之下只比被绑定的变量站在哪里）、不含变量、或是被绑定的变量：不算；
     - 是 selector 或 view 的 projection 恰好作用在它的结构上（`carrier ?G`、`ring.add ?R`）：不算，接着走那个结构；
     - 是 `?F u₁ … uₖ`、`?F` 在第一条前提里：不算，接着走各 `uᵢ`；
       `t` 是结构项、`uᵢ` 不含第一条前提的变量时那个 `uᵢ` 不走（一族结构的下标，`fam ?F ?I ⟹ ?i ∈ ?I ⟹ group (?F ?i)` 的 `?i`）；
     - 是被绑定的变量作用在参数上：不算，接着走各参数；
     - 是第一条前提没有的变量，或这样的变量作用在参数上：查出；
     - 是 selector 作用在结构之外还有别的参数上（`mult ?G ?x ?y`），或是 λ 抽象：查出；
     - 头是别的常量（造出来的项：`sub ?G ?H`、``?h ` carrier ?G``）：查出。
     查出的子项不再往里走。
  5. 什么都没查出：通过。
  结果三种：通过；不收、提示改用 `[concept_intro]`（`[concept_intro]` 收它的形状时）；不收、提示用 Isabelle 自己的办法（别的）。
  第 4 步查出了东西、但 `[concept_intro]` 用不了这条规则（`check_rule` 不收，或它的形状留下没有值的变量，8.1），
  且没有实例会把 fact 变大（`Loop.can_grow` 为假）时，也通过。例：塔式规律 `group (subgroup (subgroup ?G ?H) ?K) ⟹ group (subgroup ?G ?K)`。
  【Fable agent 代作者定，2026-12-30（`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/EX/REPORT_fable_2026-12-30.md`）；
  作者 2026-12-10 13:39:38 UTC「一律后向」的例外；作者 2026-12-31 准提交，contrib/concept e92d1dc】
- 配置选项 `concept_strict_mode`（默认 `false`，即 flex mode）：检查不收的引理，flex mode 报 warning 并登记，strict mode 报错、什么都不登记。
  - TAT 与 AoA 用 strict mode（公共文件讲 TAT 的一节）。
  - strict mode 的报错不提这个选项。
    【作者 2026-12-26 11:35:45 UTC「不要」，答的是"strict mode 的报错里提不提 `concept_strict_mode` 这个选项"；
    他 2026-12-03 01:45:54 UTC 的那句「赞同strict mode 的报错里提不提选项 concept_strict」有歧义，这一次问清了。
    已知的代价：建在开了 strict mode 的库上的人，从报错的文案里看不出可以切回 flex mode】
  - 给工具用的、说一条引理该用哪个 attribute 的函数是 `Concept_Reasoner.rule_attribute`（连同 `check_extraction`），已导出；
    用它的有 TAT（`TAT_Theorem.concept_kind`）、`Concept_Fact.covering` 与登记时的 warning。
- 原则：能证明不是误杀的拒绝在两种模式下都是错误；否则包不替用户决定：flex 报 warning、strict 报错。误杀指照提示改了之后会丢掉的正当用法。
  - 两种模式都报错的：结论（或只隔着 `∀` 的那条 concept fact）的 structure term 头上的变量不在第一条前提里。
  - 证明不了安全、跟着模式走的：第一条前提不是 concept fact 的；第一条前提是 concept fact、结论是关系的；
    结论以常量开头的（`center_comm: grp ?G ⟹ cgrp (center ?G)` 一类：flex 报 warning 并向前用，strict 报错）；
    上面那条通过的例外（塔式规律）不在这一类里，两种模式都收。
- flex mode 下包不替用户另外登记东西；是关系、什么也不造的引理（`normal ?N ?G ⟹ subgroup ?N ?G`）`[concept_extraction]` 收下，它是普通的 extraction rule。
- 关系的条件归 simplifier：用户把这种引理标 `[simp]`（与 `[intro]`）；包不为关系之间的蕴含另开表，不存结论是关系的定理。
- 一条引理该用哪个 attribute：两种检查都收的走后向（`[concept_intro]`），但 `[concept_intro]` 用不了的（留下没有值的变量）
  走前向（`rule_attribute` 答 `concept_extraction`；同上 EX）；`[concept_intro]` 的检查收的后向用；
  其中第 29、30 节的两种形状，结论后面还要做 assumption destruction 的地方由向前的那一半照标准做法做；
  第一条前提是 concept fact、`[concept_intro]` 的检查不收的只向前用。
  `[concept_extraction]` 从不把一条应该是 introduction rule 的引理悄悄登记成 introduction rule，而是照模式报 warning 或错误并提示改用 `[concept_intro]`。
- 结论头是常量就够后向用。
- 向前用的规则（不能后向用的，如 `pg`）：一条对得上的 concept fact 出现时向前用一步，结论接着拆。
  - 每条 fact 上跑对得上它的那一批；有规则对得上才开始一批。
    这一批与这一处取到的这两种规则是同一批（31.5）；那两种规则不管这一条存没存都取（31.4）。
  - 表里已有一模一样的 fact、它又不带前提时，向前用的规则不进这一处的那一批：那条条目在自己那一处已经得到过它们。
    activation 存下的条被补强顶替时，问的是表里代它的那一条（3.6）。
    - 第一阶段的 fact 表里已有时不做 activation，带不带前提都一样（那一条只因这两种规则才在表里时除外，第 25 节）；这一条说的是照样走到的两种地方：
      列表里的条（化成 selector-normalized form 的与被跳过的），`L` 走到的、产物不带前提的 `D t`（31.4）。
    - 表是走到这一处时的表：上下文里的（这次遍历或此前的遍历放进去的）与 theory 的都算。
    - 遍历的根，即进来的那条 fact 与它打开成的各部分，除外：这个例外为的是再交一次同一条 fact 就得到下一轮，
      而交来的 fact 是经它的各部分读的（第 23 节、13.2）。
    - 站在这一处的定理带前提时不查表，照取：那条定理是走到这一处的各条路共用的（第 26 节的存法；31.2 的 `D t ⟹ D t`），
      不带哪一条路的前提，表里有它说明不了这条路上判过。用没用过由这次遍历自己的记录管（31.4 的第三样），
      被路挡住的在另一条路上重新判（下面层级检查那一条）。
    - 不带前提的一处上被路挡住的不必再判：挡住它的 fact 也不带前提，上下文里一直有，被挡住的结论由它经定义给出。
    - 表里的条目没有得到过的两样（标准做法相同）：在它那一处被循环探测剪掉的规则；theory 的条目上结论是关系的产物（theory 不存关系 fact，第 22 节）。
      补救：把那条 fact 交给包（根的例外）；关系的条件另可把引理标 `[simp]`。
    【Fable agent 2026-12-15 受作者委托定：向作者报告，作者可推翻。原文没有说"表里已有就不进"与"被路挡住的不记成用过"在一条存着的条上谁先；
    全文 `concept_B1_forward_half_2026-12-10/fable_identical_fact_skip.md`；已实现，`contrib/concept` c247171。】
  - selector Simpset 里、规则自己的变量上不作用。
  - 层级检查：结论 `E t` 的 `E` 是 `D′` 或 `D′` 的祖先时，不作用在 `D′ t` 上。
    这一条沿路查，与 31.4 的第二样一样：这条路上同一个项 `s` 上更早的 fact 已经有 `E` 或 `E` 的后代时，不做出 `E s`；
    被路挡住的不记成这条规则用过，另一条路上重新判（两类规则同一条规矩，31.4）。【遍历的根的范围与这一条：Fable agent 2026-12-15 受作者委托定，concept B1 报来】
  - 停机：它的步进循环探测；绕回自己的规则只转一圈；不做"每条链至多一步"。
  - activation 跳过的条上它照样作用：在为这一条记下的 selector-normalized form 上查，对上了才造这一条的定理，这一条本身不化成 selector-normalized form、不数、不存（第 25 节，31.4）；
    晚声明时由补全补上，这是硬要求（第 32 节）；
    先于 concept 声明时，它在这个 concept 的 item rule 上的产物在登记 item rule 时由补全做出（第 26 节）。
  - 角落 `grp (mk ?F) ⟹ grp (?F 0)` 允许向前用。
  - 写明的限制（标准做法也没有；代价已签，第 39 节第 25 项，32.9）：向前用的规则只对着走到的 fact 的 selector-normalized form 匹配；
    列表里的条也只在它的 selector-normalized form 上交给它：没有被跳过的条用化出来的那个，被跳过的条用为它记下的那个（第 25 节）。
    第一条前提里有 view 的规则（`Fg: monoid (group.monoid ?G) ⟹ Pg ?G`，`comm_group (ring.add ?R) ⟹ q ?R`），
    那个 view 在走到的 fact 里被等式改写了的地方对不上，不补。五种等式（33.1）都一样。
    - 例：`assume "group G"`（`G` 是变量）时，条 `monoid (group.monoid G)` 被快的那一步跳过，`Fg` 在为它记下的 selector-normalized form 上给出 `Pg G`。
      实例 `Z7`（第 20 节）上，`monoid (group.monoid Z7)` 化成 selector-normalized form 是 `monoid Z7m`，`Fg` 的第一条前提对不上它，`Pg Z7` 做不出来。
      `group_hom` 的、由 projection 的定义式读出的等式（5.1）之下同样：交 `group_hom h`，或交 `monoid (group.monoid (group_hom.GA h))`，都得不到 `Pg (group_hom.GA h)`。
    - 照旧有的：`Fg` 在 concept 声明时登记的、写在变量上的规则（parent rule、view `q` 的规则、item rule）上的产物照做（第 24、26 节，32.5）；
      从它拆出的、structure term 的头是常量的 concept fact 存成带前提的规则，与表里别的规则一样参加补全，在实例与 view 上倒着证得出。
    - 得不到的：关系 fact `Pg t` 不进查找表；从它拆出的、structure term 就是那个结构本身的 concept fact
      （存成规则时头是 schematic 变量，intro table 不收这种键）；只交了 view 上的 fact、结构本身上没有 concept fact 的地方，这条规则什么都不给。
    - 补救：把规则的第一条前提写在结构本身上（`group ?G ⟹ Pg ?G`）；关系的条件照本节把引理标 `[simp]`；
      或按名字用（`r[of_concept …]`、`r[xOF …]`）。
    - 不对着化成 selector-normalized form 之前的写法匹配。对陈述的 fact 那样做，结果随写法与陈述的先后变（31.3 末条）。
      只对列表里的条那样做，管不到由 projection 的定义式读出的等式改写的条（它在列表里已经是改写后的写法）；
      两种写法都对得上的规则，要么把同一批做两遍、多出写在没化成 selector-normalized form 的项上的关系 fact，要么只认 selector-normalized form、漏掉另一种写法上对的那个结构。
    - 不把规则的第一条前提与等式一起补（32.9）：那要在用 `[concept_extraction]` 登记的规则上另做一套补全（记录、三个时刻、合并、删除），
      补出来的规则随实例的个数增加，每条走到的 concept fact 都多查，换来的只有上面得不到的那几样。
    【Fable agent 2026-12-14 受作者委托定不补；作者 2026-12-14 09:12:41 UTC 签】
  - 结论以常量开头的引理（`center_comm`）的结论不会自动成为上下文里的 concept fact：它后向用，不是 `blast`、`auto` 的 safe introduction rule；
    用户要它在上下文里时，把结论陈述出来并标 `[extract_concepts]`。
  - 它的时间量过了（第 39 节第 34 项）。
  - 结果随声明的先后不同的三种情形：
    - 实例处的形状：先于实例声明的规则的产物带着实例的 `of_concept` 的前提，后于实例声明的带着实例的条件，两者都对；
    - 晚声明的普通的 extraction rule 不补（32.9）；
    - `concept_instance` 判 ambient structure 的前提用那一刻的规则，后来的向前用的规则本可让某条前提变得多余，那条前提仍留着。
  - 只有表不同的一种：存下的一个条目带着留得住的来源（向前用的规则的产物、陈述的 fact、早先一个实例的 activation）时，
    后来的 family 成员的同一条 fact 不再做 activation，它被改写的条不作为 fact 存下（`group int_units`）；
    成员的 `rewrites` 补全 item rule，存下 `comm_monoid int.monoid ⟹ group int_units`，两种先后证得出的目标相同（32.1）。
    【concept B2 的 agent 2026-12-29 在 `contrib/concept` b4a6709 上两种先后各三种来源实测（`concept_B5_docs_2026-12-29/probes_b2/`，第 4 项）；
    原写"可以挡住后来的 family 成员"，出自 `CONCEPT_FACT_ENTRY_LOG.md` 2.3，早于补全】
    此外，碰到上限或有循环被剪时结果也可以随先后不同，补全可能让一个循环多转一圈。
- 第一条前提是 concept fact、结论是关系的引理可以向前用。
- 普通的 extraction rule 晚声明时不补（后来的声明不重做早先 fact 的 activation）。
- 拒绝的文案（规则本身不印，写 `your rule`；两条以上前提时第 4 至 7 句的 `premise` 换成 `first premise`，第 8 句的 `in the premise` 换成 `in the premises`）：
  1. `A concept_extraction rule must have at least one premise`
  2. `A concept_extraction rule cannot have a conclusion that is not a proposition of HOL: "?x ≡ ?y"`
  3. `A concept_extraction rule cannot have a conjunction as its conclusion. Split your rule into one rule for each conjunct`
  4. `A concept_extraction rule cannot have a concept fact as its premise`（向前用的规则实现之后这一句不再印）
  5. `A concept_extraction rule cannot have a conjunction as its premise. The "A ∧ B" in your rule is split before any concept_extraction rule is tried`
     （全称量词的一句同此，写 `a universal quantification`）
  6. `A concept_extraction rule cannot have a premise that fits any proposition. The ?P in your rule must not be a variable`
  7. `A concept_extraction rule cannot have a premise that applies a variable to a term. The ?f in your rule must not be applied to "?g x"`
  8. `A concept_extraction rule cannot have a conclusion containing a variable unconstrained in the premise: ?K`；
     多个变量时 `… containing variables unconstrained in the premise: ?K and ?L`
  9. 只在两条以上前提时：`A concept_extraction rule cannot have a conclusion starting with a variable unconstrained in the first premise: ?D`
  10. `A concept_extraction rule cannot have a meta premise falling out of HOL: "PROP P"`（引号里是第一条写不成 HOL 公式的前提，整条，3.5）
- `[concept_intro]` 的三句：
  - `A concept_intro rule cannot have a conclusion that is not a concept fact. The conclusion of your rule must have the form "concept_predicate structure"`
  - `A concept_intro rule cannot have a conclusion about an arbitrary "grp" structure. The ?S in your "grp ?S" must not be a variable`
  - `A concept_intro rule cannot have a meta premise falling out of HOL: "PROP P"`
    （这一句与上面第 10 句：作者 2026-12-20 14:35:55 UTC 拟定，「就这么定了，请继续」）
- 检查的文案：每条两句，规则只有一条前提时 `its first premise` 换成 `its premise`；印成一行，两句之间一个句号，行末没有句号；warning 写 `should not`，报错写 `cannot`。
  - 第一句：`A concept_extraction rule should not have a conclusion containing a term that its first premise does not contain`；
    查出不止一个时 `… containing terms that its first premise does not contain`。
  - 第一句的另一种（第一条前提是 concept fact、结论是 structure term 的头为常量的 concept fact）：
    `A concept_extraction rule should not have a concept fact as its premise and a concept fact about the structure "C.q ?S" as its conclusion`
  - 第二句之一：`Please declare your rule [concept_intro] instead`
  - 第二句之二：`Please use your rule as an ordinary lemma instead: declare it [simp], or use it by its name with the attribute OF`
  - 两种模式都报错的：`A concept_extraction rule cannot have a conclusion about a structure unconstrained in the first premise: ?K. Please move a premise that contains ?K to the front`
  - 那个变量由结论自己的 `∀` 绑定时：`A concept_extraction rule cannot have a conclusion about a structure unconstrained in the first premise. Please use your rule as an ordinary lemma instead: declare it [simp], or use it by its name with the attribute OF`
- 两个 attribute 的说明文字：`concept_extraction`：`declaring a so-called extraction rule, used to extract concept facts from the applicable propositions`；
  `concept_intro`：`declaring an introduction rule, used to prove that a structure is a concept`。
- 把 `pg` 这种只能向前用的引理标成 `[concept_intro]` 时，`[concept_intro]` 的第二句换成指向另一个 attribute 的一句：
  `A concept_intro rule cannot have a conclusion about an arbitrary "group" structure. Please declare your rule [concept_extraction] instead`。
  只在 theory 里、而且 `[concept_extraction]` 的检查收下同一条定理（不报错、也不报 warning）时印；别处照上面的第二句。
  已启用（`contrib/concept` 5a12fab：`[concept_extraction]` 收这种形状）。
- 用户写的 `[extract_concepts]` 什么都没做时的 warning（3.5），印成一行，行末没有句号：
  - 前提写不成 HOL 公式：`extract_concepts does nothing with a theorem that has a meta premise falling out of HOL: "PROP P"`（引号里是第一条写不成 HOL 公式的前提，整条）。
  - 结论的 structure term 是裸的 schematic 变量或头是 schematic 变量：
    `extract_concepts does nothing with a theorem whose conclusion is about an arbitrary "comm_group" structure: "comm_group ?G"`
    （第一对引号里是结论的 concept，照 `[concept_intro]` 的拒绝那样印；第二对是被跳过的那条 concept fact，即定理照 assumption destruction 读法的结论，照原写法）。
  - 只在 theory 里，`Concept_Reasoner.rule_attribute` 给出能收下这条定理的 attribute 时，同一行接第二句，用上面已批的句子：
    `Please declare your rule [concept_intro] instead` 或 `Please declare your rule [concept_extraction] instead`；证明里、两个都不收的不接。
    上一条的"只在 theory 里"指施加在看得见的 theory 上；在 locale、class 的层上跟在第 35 节那句 warning 之后的那一行不接（哪些施加印这条 warning 见 3.5）。

## 29. introduction rule about an arbitrary structure

- 结论是裸结构变量上的 concept fact `D ?S` 的用户规则。分两种，用描述的话区分：
  - concept 前提写在结构本身上的：某条前提是同一个变量上的 concept fact `C ?S`；它排第几不论，有没有别的前提不论；
    类型受限的也算（`fin_domain (?S::int ring) ⟹ field ?S`）。
  - concept 前提都写在取出的结构上的：`?S` 本身上没有 concept 前提；至少一条谓词不是 `concept` 的 concept 前提在从 `?S` 取出的结构上
    （major view 与带别的参数的 field 取出的结构 `graded.comp ?S i` 都算）；别的项上没有 concept 前提。
  - 分类只在登记时做一次，只为决定收不收与印不印 warning；搜索不读它。
- 不属于它的：恰好 `C ?S ⟹ D ?S`、对所有类型成立的（user-registered entailment）；结论头是常量的（普通的 concept intro rule）；
  把构造拆开的（`pg`，向前用）；结论不是 concept fact 的。
- 包在 `⋀`/`⟹` 里的 concept 前提对所有规则都收，提成目标：搜索打开它，固定 `⋀` 绑定的变量，把假设当已知；条件 `c` 以 `H ⟹ c` 交给 solver（5.9）。
- `[concept_intro]` 与 `[concept_extraction]` 都收它，做同一件事：后向用作优化，加上向前的那一半（第 31 节）与晚声明时的补全（第 32 节）；两个 `del` 都删得掉。
- 别的前提全是 concept fact 的（`cgI`）也收，那些前提照常提成目标。
- 唯一的 concept 前提是 `concept ?G` 的也收；登记时印一次 `A concept_intro rule whose only concept premise is "concept ?G" performs poorly⌂`
  （`[concept_extraction]` 登记时把 `concept_intro` 换成 `concept_extraction`）；`concept ?S` 旁边还有别的 concept 前提时不印。
- 只在 theory 里收；证明里报错：`[concept_intro]` 报 `Cannot declare a concept_intro rule about an arbitrary structure inside a proof context`，
  `[concept_extraction]` 报 `Cannot declare a concept_extraction rule inside a proof context`。
- 在 locale、class 的 target 里，或经 bundle 的 `include`、`interpret` 带进来时：
  `[concept_intro]` 印 `A concept_intro rule about an arbitrary structure⌂ cannot be added to a local context; it takes effect only in the theory`；
  `[concept_extraction]` 印第 35 节它的那一句。
- 存法：intro table 里的规则，放在它们自己的键下；static part 与 contextual part 一起读；合并照常；安全标记跟用户写的 attribute 走（不带 `!` 的不安全）；登记本身不拆定理。
  - 同一个 selector-normalized form 的两个陈述并成一条；同一个定理在两个 theory 里 selector-normalized form 不同时成两条。
  - activation 要取的，另存一条只给 activation 读的表里的规则，在第 31 节说的键下。
- 与 entailment 的数据分开：concept 距离、lookup chain、祖先的计算、concept 声明时的 activation、导入都不读这些规则；
  导入不给块里写的这种规则做副本，只有 `[concept_export]` 在 intro table 里放一份带名字的副本。
- 搜索里两种都是普通的规则：
  - 目标 `G t`：先造目标的键下取到的规则的步；有能当场关掉目标的步时只返回第一条这样的步，不读这种规则（对所有目标都这样）；
    否则结论给出 `G` 的这种规则照常匹配、造步；没有别的检查（规则的前提就是目标时照常丢掉）。
  - concept 前提写在取出的结构上的那种与普通的 concept intro rule 用法完全一样：结论对得上就是候选，concept 前提照常证，条件晚试；目标 `concept t` 上也不排除。
    整体回到 view 的循环由搜索截住。
  - 匹配时消前提不为包着的前提加宽：只按写法匹配前提，只读不带前提的规则。
  - 安全标记与距离：不带 `!` 的不安全、leap `d′+1`；带 `!` 的由用户担保安全、leap `d′`；第一条前提沿用目标的距离；系统不检查 `!`。
- 内核里一项的三种状态、停下的判断、试不过时的收回与放弃的登记见 5.5，对每个必须不留条件地解出的目标都一样。
- `concept_instance`：stage one 只把登记时带 `!`、concept 距离是 0、对得上、concept 前提里没有正在构造的目标的这种规则算作"有规则可用"（7.4）；
  不带 `!` 的不算可用的规则；另一个结构上的 obligation 在拆成定义的公理之前先试一次不留条件的 `concept_fact`（7.4），
  那次搜索照常读这种规则，证不出才拆；
  `ringI!`、`cringI!` 时另一个结构上的 obligation 原样留给 stage two。
- trace：这些规则不另印一行；失败时印 15.2 的那几行，只在 `concept_fact` 里印，simp、auto 里不印。
- 标 `[concept_extraction]`、第一条前提不是 concept fact 的这种形状（`ringI_q`）也后向用；结论还要接着做 assumption destruction 的地方由向前的那一半做。
- 用户看得到的：这些规则可以登记、被 simp、auto、`concept_fact` 用；多出的工作可能让一次调用撞上限；trace 与推导里出现它们；
  解会变（并列的用"或"连起来，更近的解替换原来的，规则在它的前提的 concept 给出的目标上也是候选）；
  `!` 规则用得上时 obligation 在 `concept_instance` 里原样留下；判 ambient structure 的前提依赖声明的先后；structure term 是 schematic 的目标不经这些规则证。
- 用户带着 view 上的 fact 证公理时，每条以 `ring R` 为条件的 `[simp]` 规则都再试一遍公理，靠缓存减轻，不另加机制。
- 搜索里的代价：目标计数用完时丢原来证得出的证明；先进入共用目标的分支不同时远离上限处也丢；放弃变少的一个方向丢原来证得出的证明；
  失败调用的目标数增长；带着 view 上的 fact 证公理时 simp 的额外时间（文末第 19 项）。

## 30. user-registered entailment

- 形状：恰好 `C ?S ⟹ D ?S`、对所有类型成立的引理；`[concept_intro]` 与 `[concept_extraction]` 都把它登记成"`C` entails `D`"，行为一致；
  `[concept_intro!]` 与 `[concept_intro]` 相同。例：`fd: fin_domain ?S ⟹ field ?S`，`cc`。
- 类型受限的 `C ?S ⟹ D ?S` 不登记成 entailment，它是 concept 前提写在结构本身上的 introduction rule about an arbitrary structure。
- 它不是搜索用的表里的规则，也不是向前用的规则。可以成环。
- 存法：
  - 搜索读的是闭包：(X, Y) 对，带最短距离与路径，沿定义给出的祖先向上闭、传递闭，合并时再闭；"N entails C"也可以经一条存下的对成立，距离取最小。
  - activation 读的那一条放在 intro table 里只给 activation 读的键下（第 31 节）。
  - 搜索读的闭包与定义给出的 entailment 放在同一份 theory 数据里（concept 的声明写的那一份）【concept B2 2026-12-14 定；评审 `concept_B2_entailment_storage_2026-12-14/ruling.md`】：
    - 登记了的 entailment 在那里另有一份清单，按命题记，每条带前提的 concept、结论的 concept 与定理；是不是 entailment 只在登记时判一次。
    - 一次登记写三处：这份清单、只给 activation 读的那一条、待补的声明的记录（32.2）；一次删除删这三处。三处合并时都取并，所以 parent 还有它时被删的 entailment 三处一起回来（第 35 节）。
    - 闭包由这份清单与定义给出的 entailment 现算出来：只有从登记的 entailment 的前提的 concept 出发的对；每对存最短距离与路径（路上登记的各条与其间定义给出的各段），不存定理；
      不存从一个 concept 到它自己的对，也不存到谓词 `concept` 的对。
    - 不往下闭：`N` 经它定义给出的祖先 `X` 与存下的 `(X, C)` entail `C`，读时判，距离相加。定义给出的祖先在声明 concept 时定下，所以后来的声明不改闭包。
    - 只在三处整个重算：登记、两种删除、theory 合并（由两边清单的并与合并后的定义给出的 entailment 算；两边的清单是同一份或一边没有时取另一边的闭包）。
      不另做标记，theory 开头没有另一步，`Context.join_thys` 之后也对。
    - 登记时先写这一份，再做这次登记里会起搜索的事（登记时的 activation、32.5 的那一遍），所以声明的先后不改证得出的（32.1）。
    - 定理在用时沿路径造：定义给出的 `N ⟶ X`，再接路上各条。证一步定义给出的 entailment 的函数（`by_steps`）也读搜索读的这一份，所以走到的每一步都证得出。
    - 并列：距离短的先；距离相同时定义给出的先于经登记的；经登记的路径一样长时按路上 concept 名字的序列的固定次序。结果不随 parent 与登记的先后变。
    - 能成环：最短路径不重复 concept，算得完。
- 读它的：搜索的匹配、concept 距离、前提保持距离、匹配时消前提；activation；
  靠搜索做的判断（判 ambient structure 的前提、实例的 obligation、导入的判据问"证不证得出"的那一步、`[[concept_fact]]`、`of_concept`）。
- 只读定义给出的 entailment 的：concept 声明时写的 `concept_entailment`；lookup chain（连同 instance context 的；类型的短名也由它查，D 区文件第 10 节）；祖先的计算；补强；
  导入怎样分组；算 activation list 与声明时的标记；item rule 存下的那些 concept 集合（第 26 节）。
- xOF 与 `of_concept` 的填法随它走；判"填不上"的那一步跟着改，两句文案不变（A 区文件、E 区文件）。
  判"填不上"时沿 parent edge 与登记的 entailment 走，记着走过的 concept（可以成环）。
- 导入不随它走：导入只读 lookup chain 上的表；用户要在 `C` 的实例上用 `D` 的块里改写过的规则，自己写 `use_concept` 或 `of_concept`（E 区文件）。
- 短名不随它走：块里短名只经 name space；在 `cyc` 的块里要写全 `comm_group.r`。
- 只在 theory 里收；证明里登记（含 `note fd [concept_intro]`）报第 29 节证明里的那两句。locale、class、bundle 层上的 `[concept_intro]` 印第 29 节那句 warning。
  【作者 2026-12-14 09:12:41 UTC：沿用第 29 节那句】
- 两个 `del` 都删得掉它，不加新文案；删除时删它那一条只给 activation 读的规则，并收回它引起存下的条（第 31 节）。
- activation 随它传导（第 31 节）；晚声明时补全（第 32 节）。
- 登记一条定义已经给出的 entailment（`C = D`，或 `concept_entailment` 有 `C` 到 `D` 的一行，到谓词 `concept` 的也算）：印一条 warning 并忽略，不报错。
  - 忽略：什么都不存，闭包里不添任何一对，concept 距离照定义的；对它写 `del` 印 `Not a declared … rule:`。
  - 两个 attribute、flex mode 与 strict mode 都一样；warning 只在登记作用到看得见的 theory 时印。
  - 这个判断不随登记与合并的先后变：定义给出的 entailment 在声明 concept 时定下，以后不变。
    例外是 header 里标了这两个 attribute 的、说 `S` 本身的 parent 边：那时定义给出的还没写，它登记成一条被遮住的重复，不印 warning（A 区 4.5、第 14 节第 35 条，作者签收）。
  - 用户不能靠直接登记缩短定义给出的 concept 距离；这条 warning 在 theory 每次看得见地处理时都印，直到去掉 attribute。
  - warning 的文字：`The concept_intro rule "group ?S ⟹ monoid ?S"⌂ is redundant and thus ignored`；用 `[concept_extraction]` 登记时
    把 `concept_intro` 换成 `concept_extraction`。引号里是定理的命题，`⌂` 是 attribute 的位置。
- `concept_instance` 的 stage one 问"有没有规则可用"时照搜索的匹配读 entailment：结论只经 user-registered entailment 才对得上 obligation 的规则也算可用，
  与经定义给出的 entailment 对得上的一样；entailment 登记时写没写 `!` 不论。
  例：登记了 `fd` 之后，`mkfd: P ?x ⟹ fin_domain (mk ?x)` 在 obligation `field (mk a)` 上算可用；登记了 `cc` 之后，fact `cyc Z7` 让 obligation `comm_group Z7` 有可用的规则。
  "只算写了 `!`、concept 距离是 0 的"（7.4）说的是对上 obligation 的那条规则自己是 introduction rule about an arbitrary structure 的情形，不说 entailment；
  所以经一条 entailment（定义给出的或用户登记的）才对得上、而规则的 concept 又不是 obligation 的项 presuppose 的那一个的这种规则，距离大于 0，不算。
  后果：登记了 `fd` 之后，`P a` 关不掉时 `field (mk a)` 原样留给用户，不再拆成 `field` 的公理；哪些 obligation 原样留下随 entailment 是否先于实例登记而变。
- 给目标的 schematic variable 找值时不沿它走（8.2、31.7 第 4 项）。

## 31. 向前的那一半

### 31.1 本质与标准

- 本节的规则是那两种（introduction rule about an arbitrary structure，两个 attribute 登记的都算；user-registered entailment），一条这样的规则写作 `L: … ⟹ D ?S`。
- 本质：这件事与 item rule 是同一件事。`D` 的 activation list 与每一条的标记在声明 `D` 时就算好了，带标记的条各有一条倒着用的规则够得着；
  `L` 自己倒着够得着 `D t`。所以 `L` 对 activation 来说只是"`C t` 的 activation 多用几条列表里的条"：
  `D` 的列表里多出的条，标记照 `D` 的列表，走列表里的条走的同一段代码。`D t` 本身不存；每条都被跳过的地方什么都不造、不数、不存（关系那一路另放产物，31.2），那就是后向的优化。
- 规矩：后向用是一种优化；规则的结论后面没有 assumption destruction 要做的地方才只后向用；还要做的地方，那份工作照做。两种规则、两个 attribute 都一样。
- 目的：减少向前做的 activation 的数目，不为后向搜索未必用得到的实例化与化简付时间；
  达不到这个目的的地方宁可照标准做法做，或只在有意义的地方做小的优化。
- 功能的标准：与标准做法比，只许丢第 21 节说的那几类；不以"少见"为理由；用户照常理会期待证出的都要证出。
  设计里的两处优化（31.2 收整个列表、32.6 合并时跳过 parent 补过的）不改变证得出的目标。
- 例：后向用 `fdu` 证不出 `comm_group (units Zm)`：`ufield` 的 item rule 的结论 `comm_group (units (ring.monoid ?S))` 对不上 `units Zm`，等式不倒着读。
  向前的那一半在 `domain Zr` 的 activation 里取到 `fdu`，把 `ufield` 的列表里多出的 `comm_group (units (ring.monoid ?S))` 在 `Zr` 上化成 selector-normalized form，
  得到 `comm_group (units Zm)`，它被改写了，于是存下 `ufield Zr ⟹ comm_group (units Zm)`。`assume "domain R"`（`R` 是变量）时两条多出的条都被快的那一步跳过，什么都不做。
  这个例子假定 `ring.monoid Zr = Zm` 不是实例的声明：`Zr` 是用 `concept_instance` 声明的实例时，它的源等式已经把 item rule 补成
  `concept Zm ⟹ ufield Zr ⟹ comm_group (units Zm)`（31.7 第 12 项；concept B2 的 agent 2026-12-29 从表里读到，没有关掉向前的那一半另跑）。

### 31.2 多出的条、产物、存法

- 走到的 fact：assumption destruction 的遍历正走到的一条 concept fact `K t`。
- 多出的条：`D` 的 activation list 里，走到的 fact 的 concept 的列表与 `L` 自己的各条 concept 前提都没有给出的条。
  - 每次遍历对每个（规则，走到的 fact 的 concept）现算一次，不存、不在数据里另开一格；与补充的 activation 共用一个在项上算差的函数
    （命题在项上相同才算给出，这条 fact 的前提不算在内；两个 structure term 连同类型一起合一）。
    - 例外：32.5 的那一遍里，各次遍历共用算出的这一份（它只由 theory 定，与走的是哪一条无关）；仍不存、不在数据里另开一格。
      【Fable agent 2026-12-15 受作者委托定：向作者报告，作者可推翻】
  - 这些条保留 `D` 的列表里的标记，走与 activation list 里的条同一段代码：快的那一步或闸决定跳不跳，不跳的化成 selector-normalized form，被改写的才存；不带标记的每次都化成 selector-normalized form、存下。
  - 每处一次 activation，收多出的条；事先看得出可能多出的那几条都会被跳过时，不去算哪些是多出的，收整个列表（每条都被跳过，结果相同）。
    列表里某一条的 concept 或它的祖先名下记着向前用的规则时不这样收，照算多出的条：
    不是多出的条由走到的 fact 自己的 activation 交给规则，在 `D t` 之下再交一次只多出带前提的重复产物。
  - 例：`fdu` 在 `domain` 的 fact 上多出 `units` 上的两条；`cc` 在 `cyc` 的 fact 上多出 `comm_group` 的列表里 `cyc` 的列表没有给出的条；`cgI` 没有多出的条。
- 产物：走到的 fact（不带前提的）填进 `L` 的那条前提得到的定理，别的前提留着。
  - 填 concept 前提与 `of_concept`、xOF、导入用同一个函数：它自己沿定义给出的 entailment 与 major view 的 projection 把 fact 带到前提的 concept 与项上
    （这个函数也沿 user-registered entailment 走，6af53be）；前提是关系的照拆 fact 时的做法填。
  - 产物不进 intro table，只有关系那一路例外（本节下文）。`fdu` 在 `domain Zr` 上的产物是 `finite (carrier (ring.monoid Zr)) ⟹ ufield Zr`。
- 存法：
  - 产物带前提时（`L` 有别的前提，或那条 fact 带前提），站在 fact 的位置上的是 `D t ⟹ D t`，存下的是 `D` 的那一条在这个项上的实例，存法照第 26 节：
    `fdu` 在 `Zr` 上存 `ufield Zr ⟹ comm_group (units Zm)`。
    标记它的可以是祖先的 item rule：`cring` 的 item rule 标记的条存成 `cring Zr ⟹ comm_monoid Zm`（`Forward_Half_Items_Test.thy` 135–136）。
  - 产物不带前提时站在那里的是产物本身，存下的条不带前提：`cc` 在 `Z7` 上存 `comm_monoid Z7m`。
  - 几条规则给出同一个带前提的 `D t` 时只存一条；一条产物不带前提、一条带前提时存两条。
  - item rule 那边用同一种存法（第 26 节）。
  - 定理 fact 晚造：真碰到记在某一条名下的被上限拦下的工作、有一条要化成 selector-normalized form、或一批在这一处被上限拦下时（31.5，造它不计数）才造
    【第三个时机 concept B2 2026-12-13 定】。
  - 带前提的定理化成 selector-normalized form 的做法见 6.4。
- `D t` 不进 intro table：它由搜索经 `L` 倒着证。
- 产物不进 intro table 的例外只有一处（`D t` 照旧不进 intro table）：关系那一路（31.3），哪一层、从哪个入口交来都一样。
  - 原因：那一路上填 `L` 第一条前提的是一条关系 fact，`L` 倒着用时这条前提是条件，只有查找表与 simpset 关得掉。
    走到的 concept fact 总在 intro table 里；走到的关系 fact 常常到不了查找表：theory 没有查找表（第 22 节、6.4）；带前提的关系 fact 不进查找表（6.4）；
    内部调用（13.4：simp 本地假设的 mksimps handler、`concept_fact` 目标的前提、`use_concept`）拆前提时做出的关系不进查找表（6.4、11.1）。
    这些地方 `D t` 证不出，这一路存下的 `D t ⟹ E v′` 也用不上。标准做法在这里存产物，证得出。
  - 放什么：关系 fact 填进 `L` 第一条前提得到的定理，带着那条 fact 自己的前提与 `L` 别的前提。
    `ringI_q` 在 `q c` 上放 `comm_group (ring.add c) ⟹ monoid (ring.monoid c) ⟹ ring c`，在 `A ⟹ q c2` 上放的多一条前提 `A`。
  - 放在哪里：这次遍历放条目的地方：theory 里是 static part，证明里与块的层上是 contextual part；simp 的 mksimps handler 里带着那条前提的 mask（3.2、第 36 节）。
  - 怎样放：照一条带前提的规则进表那样化成 selector-normalized form、补强着放一次，来源记 `L`（31.6）；不数；不在它上面拆、不做 activation，
    这两样照旧在站在 fact 位置上的 `D t ⟹ D t` 上做，多出的条的存法不变。
  - 碰到：表里已有与产物相同的条目时，这次放碰到那一条：记在它名下的被上限拦下的工作接着做，每份数 1，用这次遍历的计数（13.3、第 25 节）；
    计数已满、接不下去时，交来的这条 fact 也算到了上限（第 34 节）。为此产物有自己的结点。
    - 那份工作是把同一条命题当 fact 走的那一次留下的（它交来过，或由向前用的规则做出过）；接着做它不是在产物上拆、做 activation。
    - 这一路自己被拦下的工作记在 `D t ⟹ D t` 的条目名下，也记在放进表的产物的条目名下（`contrib/concept` 8c91517；原先不记在产物名下）：
      在 `D t ⟹ D t` 上或它下面被拦下的，交来产物时都碰得到。
      拦在 `D t ⟹ D t` 上的那一批算产物自己的（它的键是产物的条目的那个 `D t ⟹ D t`），不论上限接着做（13.3）；
      拦在它下面的，产物碰到、在计数与大小允许时接着做，接不下去时印第 34 节的那一行。这在小上限下是通常的情形：
      一份工作按记下它的那条 fact 的大小读（13.2），这里是很小的关系 fact，所以按大小被拒的一份，同一个上限下只有交来它被拦下的那个节点才接得上。
      例（上限 0 到 3）：关系 `qr Rc` 上规则 `ringI_q: qr ?R ⟹ comm_group (ring.add ?R) ⟹ ring ?R` 放的产物是
      `comm_group (ring.add Rc) ⟹ ring Rc`，activation 站在 `ring Rc ⟹ ring Rc` 上，那里的一批被拦下。
      同样的上限下交来产物：那一批接着做完，不剩，产物不算到了上限，不印上限那一行。
      原先产物上只有向前用的规则被作用，记在 `ring` 名下的另一种规则不作用，也没有任何提示。
      theory 层上原先丢掉的这一批现在存在产物的条目名下，后来走到产物的声明或证明接着做。
      【改了本条原来的一句（"不记在产物名下"）；一个 Fable agent 替作者定，已告诉作者，作者可推翻：
      `concept_simplicity_audit_2026-12-22/root_in_full/relation_route/REPORT_fable_2026-12-26.md`，`CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md` 3.8】
    - 理由：标准做法里产物是走到的 fact，表里已有时不再做、但碰到；碰不随存法变（第 25 节）；
      这两种规则存下的多出的条进表时就这样碰到。不由遍历放的（concept 的声明补出来的规则，32.4）才碰不到。
    - 例：`r9: comm_group (ring.add c9) ⟹ monoid (ring.monoid c9) ⟹ ring c9` 在上限 2 之下交来；
      向前用的 `rw: ring ?R ⟹ w ?R` 做出 `… ⟹ w c9`，它上面的那批规则（`wv: w ?R ⟹ comm_monoid (ring.monoid ?R)`）被拦下，记在 `r9` 的条目名下。
      之后在上限 100 之下交来 `q c9`，`ringI_q` 的产物就是 `r9` 的那一条：那一批接着做，
      存下 `comm_group (ring.add c9) ⟹ monoid (ring.monoid c9) ⟹ comm_monoid (ring.monoid c9)`，这两个键下的条目与两条都在上限 100 之下交来时相同。
      中间删掉 `rw` 时，`D t ⟹ D t` 上不再有规则做出 `w c9`，这一条只由碰到得到。
    【Fable agent 2026-12-23 定（`concept_simplicity_audit_2026-12-22/probe_relation_route/product_meet/decision_fable.md`）；作者 2026-12-23 08:07:29 UTC「1(1) 准许」。】
  - 不放的地方：登记的规则自己的变量上；这条路上同一个项上更早的 fact 经定义已经给出 `D t` 时（31.4 的第二样）；
    产物读不成规则的一步给出的 concept fact 时（结论的 structure term 的头是 schematic 变量，有前提写不成 HOL 公式，它自己的 concept 前提已经给出它）。
  - 关系 fact 也在查找表里的地方两条路都有，证得出的相同。
  - 两条路都关不掉时留下两边条件的"或"：交来 `A ⟹ q c2` 之后，目标 `ring c2` 留下 `A ∨ q c2`（不放产物时留下 `q c2`）。
  - `Concept_Fact.covering`（TAT 给一条引理登记 concept rule 之前问的"盖不盖得住"）随之：结论要经引理的前提做出的关系才推得出的引理，判为盖住。
    例：有 `famr_qr: famr K i ⟹ qr (K i)` 与 `qr_rng: qr R ⟹ cgrp (rng.add R) ⟹ mon (rng.mon R) ⟹ rng R` 时，
    `famr K i ⟹ cgrp (rng.add (K i)) ⟹ mon (rng.mon (K i)) ⟹ rng (K i)` 由这两条合起来盖住（原先判盖不住）。
    TAT 据此：这条引理标了 `concept_rule` 时照旧登记，另给一条 notice 说它多余、列出这两条；没标时不再提示可以标 `concept_rule`。
    盖住它的只有一条规则或不用规则时，TAT 拒绝 `concept_rule`（`TAT_Theorem.covered`）。
    【concept B1 2026-12-23 测到；作者 2026-12-23 06:26:55 UTC「接受」，照本条更正后的说法 06:33:47 UTC「依旧接受」】
  【Fable agent 2026-12-22 定 theory 层，全文 `concept_simplicity_audit_2026-12-22/relation_route_fable.md`，探针在同一目录的 `probe_relation_route/`；
  作者 2026-12-23 03:53:38 UTC「> 激活问题 3 / 批准」，是作者 2026-12-10 16:07:45 UTC「好的，赞同先不存」的一处例外。
  证明里的两种缺口经探针证实（`probe_relation_route/proof_cases/`），Fable agent 2026-12-23 定去掉层的限制（`probe_relation_route/every_level/decision_fable.md`）；
  作者 2026-12-23 04:49:59 UTC「按 Fable 建议来」。】
- 不在产物上补强、不拆它的 structure term：同一个项上那条走到的 fact 做过。`t` 上没有走到过 concept fact 的那两路（31.3 第一条前提对上的那一路、关系那一路）例外，
  在那里在站在 fact 位置上的定理上做（这是 B2 对这一句的读法，不在产物上做；作者可推翻）【concept B2 2026-12-13 定】。
  关系那一路放的产物进表时照 3.6 补强（每一次往表里写都做），站在 fact 位置上的定理上的这两样照旧。
- 多出的条里不带标记的（structure term 里没有 `?S` 的；谓词是 `concept` 的）每次做出、存下；
  structure term 的头是 schematic 变量的做出来也不存。带别的前提的条在第 27 节之后带着 `D` 的列表里的标记，与别的条一样由快的那一步或闸跳过（本节上文）。

### 31.3 从哪里取到规则

登记时定下规则的哪一条前提对 fact、规则记在哪个 concept 名下。
- concept 前提写在结构本身上的规则，与每条 user-registered entailment：对 fact 的是第一条顶层的、写在 `?S` 本身上的、不是谓词 `concept` 的 concept 前提，记在它的 concept 名下；
  这样的前提全是 `concept ?S` 时才是它（`fdc_r: concept R ⟹ domain R ⟹ … ⟹ field R` 对的是 `domain R`）【concept B2 2026-12-13 定】。
  那个 concept 或它的后代的 concept fact 上取到，`?S := t`，不做别的匹配。只包在 `⋀`/`⟹` 里的前提不引起什么，与标准做法相同。
- 第一条前提是关系的规则（`ringI_q`）：记在关系的谓词名下，只由拆到的关系 fact 取到，拿第一条前提去匹配它，`?S` 由匹配定；取到时另放产物（31.2）。
  不记在类型的 owner concept 名下：关系前提不会被改写藏起来，记在那里只会在那个类型的每条 concept fact 上白做向前的工作。
- concept 前提都写在取出的结构上的规则（`Lp`、`ringI`）由两处开始：
  - 结构本身上的任何一条 concept fact（谓词 `concept` 的除外：它单独时列表是空的）：规则记在 `?S` 的类型的 owner concept 名下【除外一句 concept B2 2026-12-13 定】。
    view 在实例上被改写时，写在它上面的第一条前提对不上任何 fact，而结构本身上的 fact 总在。
    所以 `domain Zr` 一做 activation 就取到 `Lp`，存下的与 `fdu` 的是同一条 `ufield Zr ⟹ comm_group (units Zm)`。
  - 第一条前提对上一条走到的 fact（标准做法从这里开始）：规则也记在第一条前提的 concept 名下；
    那条 fact 的 concept 给出那条前提的 concept，structure term 的头与前提的 view 的头是同一个常量（先比头，对上了再匹配）。
    要它，是因为上下文里只有 view 上的 concept fact、结构本身上没有 concept fact 的地方（`assume "comm_group (ring.add R)" "monoid (ring.monoid R)" "P R"`），标准做法给出东西。
    在实例上这一路不起作用（view 上的 fact 在那里本来就是实例自己的规则，不再进表）；实例上靠记在 owner concept 名下的那一路。
  - 两处都引起时存下的是同一些规则，不重复。
  - 第一条前提既不是 concept 前提、也不是提到 `?S` 的关系时，没有第二处：规则只记在 `?S` 的类型的 owner concept 名下（`arbitrary_structure_shape`）。
- 一个 concept 前提都没有的规则（`qq ?R ⟹ pu ?R ⟹ ufu ?R`）不是这种形状。
- 搜索不受这些影响：它照规则写出来的样子读。
- 写明的限制（标准做法也没有；代价已签，第 39 节第 25 项，32.9）：结构本身上没有走到过 concept fact（走到的 `D t` 也算，31.4），
  而规则第一条前提里的 view 被由 projection 的定义式读出的等式改写了的地方，两处都取不到这条规则，向前的那一半在那个结构上不起作用
  【Fable agent 2026-12-14 受作者委托定不补；作者 2026-12-14 06:32:29 UTC 签】。
  - 例：`group_hom` 的 header 给出 `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`（5.1）；
    规则 `Lg: monoid (group.monoid ?G) ⟹ Pg ?G ⟹ comm_group ?G`；
    `assume "monoid (group.monoid (group_hom.GA h))" "Pg (group_hom.GA h)"`，上下文里没有 `group_hom h`。
    第一条 fact 走到时是它的 selector-normalized form `monoid (monoid_hom.MA (group_hom.monoid_hom h))`，头是 `monoid_hom.MA`，对不上 `Lg` 第一条前提的 view 的头 `group.monoid`；
    `group_hom.GA h` 上没有 concept fact，记在 `group` 名下的那一条也取不到。
  - 照旧证得出的：`comm_group (group_hom.GA h)`，搜索倒着用 `Lg`，第一条前提作为目标经 selector-normalized form 的那一步对上那条 fact（5.2）；
    `comm_group` 的列表里有规则够得着的条，被这种等式改写的也在内：
    `comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))` 由补全补出来的规则（第 32 节）与 `Lg` 证出。
  - 得不到的：要走到 `comm_group (group_hom.GA h)` 才做出来的东西：没有 item rule 的条（第 26 节那三类）、
    带别的前提的条里第 27 节的闸不放过的、向前用的规则在它与它的条上的产物。
  - 补救：把 `comm_group (group_hom.GA h)` 陈述出来交给包（第 22 节）；它证得出，交来之后照常拆、做 activation。
  - 不对着 fact 化成 selector-normalized form 之前的写法匹配：一条 fact 由它的 selector-normalized form 认，同一条 fact 先以另一种写法来过就不再走，结果会随写法与陈述的先后变。
  - 只给 activation 读的那几条不与等式一起补（32.9）：补出来的每一条在它所记的 concept 与后代的每条走到的 fact 上都要比一次，
    是证明里每次都付、随库变大的时间，换来的只有上面得不到的那几样。

### 31.4 在走到的 fact 上取，与接着取

- 在走到的 fact `K t` 上，按 `K` 与它的每个祖先的名字取，每个名字每次遍历取一次；同一个项上、这条路上更早走到的 fact 取过的名字不再取。一条规则都没有时只问一次"有没有"。
- 一次 activation 里的条按列表的次序走：排在前面、取过规则的条（带别的前提的除外）算在后面的条的路上；下面的第二样与第 28 节的层级检查都这样读。
  这次 activation 的 fact 成立时它们都成立，它们的列表也在这张列表里；
  被补强顶替的条在路上的是顶替它的那一条，它的列表不在这张列表里，由它那一条的 activation 给（补充的 activation，或记在它那里的工作）。
  一条 fact 因为表里已有它而没有查向前用的规则时（第 28 节），按名字跳过这些规则分两处算：
  在它之下（它的 `L` 走到的 `D t`、它自己的条）算取过，因为那条条目已经得到过它们，标准做法也不从它往下走；
  在排在它后面的条上不算取过，照查，那一条带不带前提都一样。它经定义给出的结论，两处都照样挡。
  【这一段 concept B1 2026-12-15 定（施工时文字没有说到的；评审过），c247171】
  （与"被路挡住的不记成用过"一起定的：没有它，持有一个 view 的 concept 的每次 activation 里，view 上的规则会在后面的条上再跑一遍。
  concept B1 施工时验证过：没有这一条规则确实重跑，有两条检查显示，所以留着。）
- 取到的 `L` 用在这里，三样都要成立：
  - `L` 的 `?S` 的类型对得上 `t` 的类型，sort 也查；
  - `D t` 没有被这条路上同一个项上的某条 fact 经定义给出（只看定义给出的祖先，否则 `cyc Z7` 会把 `cc` 自己挡掉）；
    这一样照项写的样子比。关系那一路上 `t` 从关系 fact 读出，selector Simpset 不改写它，路上的项却是化成 selector-normalized form 的：
    `qr Zr'`、selector Simpset 里 `Zr' = Zr`、路上更早有 `Zr` 上的 fact 时，这一样对不上，`L` 多用一次，
    `D` 多出的条再化一遍、再数一遍（上限可以早一点到）；不丢目标，一次遍历里每个（`L`，`D t` 的 selector-normalized form）至多一次（下一样按 selector-normalized form 记）。
    不补：补了只省这份工，却要在三处用两种写法查这条路【Fable agent 2026-12-14 受作者委托定：向作者报告，作者可推翻】；
  - 这次遍历里 `L` 还没有在 `D t` 上用过。按站在 `D t` 位置上的那条定理记（带前提时是 `D t ⟹ D t`，不带前提时是 `D t`，都照 selector-normalized form）：
    不带前提的那一次盖住带前提的，带前提的不盖住不带前提的。
    被上一条挡住的不记成用过：别处走到时照那一处自己的路重新判，与向前用的规则同一条规矩（第 28 节）。
    【Fable agent 2026-12-15 受作者委托定：向作者报告，作者可推翻。原文是"被上一条挡住的也记进去"，那是原型的 agent 加的，不是作者的决定；
    照原文，一条规则在一条路上被挡住之后，在没有那条 fact 的另一条路上也不用了，证得出的随一条 fact 各支的先后与规则在键下的先后而变。
    全文 `concept_B2_unsigned_costs_fable_2026-12-15/fable_path_refusal_and_once_per_traversal.md`；已实现，`contrib/concept` c247171，
    决定里的两个例子与那个四条规则的例子都记成了测试（`Forward_Half_Test`）。】
- 接着取规则的地方有五种：进表的新规则（activation 存下的条旁边另存的 `concept u` 也算，3.6）；补充的 activation 的规则；一次 activation 做出的条，存不存都算；一次 activation 跳过的条，在为它记下的 selector-normalized form 上；走到的 `D t`。
  存下的条被补强顶替时，在顶替它的那一条上取，它那一条的补充的 activation 不再取一次（3.6）。
  补强放在一条同样进表的 fact 旁边的条（另存的 `concept u`，或补强添的、与原条一起留下的 `D u`），在含那条 fact 的路上 activation：
  那条 fact 的名字在它之下算取过，交来的与 activation 存下的都一样
  （OS12B 与 OS12C，`CONCEPT_STORED_BASE_FACT_PLAN.md` 1.1，`contrib/concept` 391f6e0；顶替原条的不在此列，守着它的检查是 `Own_Steps_Companion.thy` 的 "V, at the limit 100"）。
  - 后两种没有现成的定理：下面真有条要做时才造；下面每条都被跳过时什么都不造。
  - 链（`D t` 上又取到 `L2: D ?S ⟹ … ⟹ E ?S`）照走；只走到、什么都没做的也记下，同一次遍历里再走到时不再往下走。
- 向前用的规则也在 `L` 走到的每个 `D t` 上查，照它们在任何 fact 上的查法，但只查 `D` 与 `D` 的定义给出的祖先里、这条路上同一个项上的 fact 还没有盖住的那些。
  对上了才造站在 `D t` 位置上的那条定理；产物是下一轮要走的 fact，这一批数 1。`D t` 仍不进表。
  产物不带前提、表里已有 `D t` 时不查（第 28 节）；站在那里的是 `D t ⟹ D t` 时照查。
  不带前提的 `D t` 走到时与列表里的条一样碰到表里它自己的那一条：记在那一条名下的被上限拦下的工作接着做（13.3）【concept B1 2026-12-15 定，c247171】。
  一次 activation 跳过的条上同样查，在为它记下的 selector-normalized form 上；对上了才造这一条的定理，这一条仍不化成 selector-normalized form、不数、不存（第 25 节）。
  例：`cc` 与 `F: comm_group (gprod ?G ?H) ⟹ comm_group ?G`，`assume "cyc (gprod A B)"`：`comm_group A` 证得出。
- 不作用的地方与向前用的规则相同：算 activation list 的那次遍历里、selector Simpset 里、登记的规则自己的变量上的 fact。

### 31.5 停机、计数、被上限拦下的一批

- 同一个结构上的链自己会停：concept 有限，同一个项上不回到路上已有的 concept，同一条规则在同一个 `D t` 上一次遍历只用一次。两个 concept 互相 entail 的环因此自己停。
- 会一圈圈变大的只有经过 activation list 里一条的环（`hd`）。它照 13.5 的探测停，一段里多两种步：
  - 用 `L` 的一步：规则是把对 fact 的前提挪到最前的 `L`，命题是 `D t`；走到的 fact 的 concept 是 `L` 所记的 concept 的真后代时，链上先有定义给出的 entailment 那一步。
    每次都问，可以被剪；被剪的 `L` 在那一处不用，同一处别的规则照用。
  - activation list 里的一条、上面取了规则的（化成 selector-normalized form 的或被跳过的都算）：也是链上的一步；不为它造定理。
  - 定义给出的 entailment 的一步从不问、从不剪。
    读的是谓词 `concept` 的一行时，这一步到 `L` 的第一条前提所对的项为止（`t`，`t` 在 major view 的 projection 之下的，或更下面的），
    规则是 `K (V ?x) ⟹ concept (W ?x)`，照 `fill_concept_premise` 填这种前提的办法造出。
    它照拥有 `b` 的类型的那个 concept 声明时的类型造、类型变量留着（`b` 是 `t` 去掉头上 major view 的 projection 之后的项），
    所以对那个类型的每个实例都成立，与存下的 entailment 一样；fact 的类型带 schematic 类型变量时（证明里的 fact）也用得上。
    它的键是 `K` 与拥有 `t`、`b`、所对的项的类型的三个 concept。
    这一行的前提照写出来的样子读，中间没有 selector Simpset 的改写，所以这一步重放得了，链不在这里重新开始
    【Fable agent 2026-12-14 受作者委托定：向作者报告，作者可推翻。原先在这里重新开始，循环探测就看不见这一圈：
    `rich_intro: concept (M :: int monoid) ⟹ qm M ⟹ rich M` 加上 `rich` 的条 `group (mark_group S)`，假设 `domain R` 时一直跑到上限 100；
    现在这一圈走一轮就被剪掉】。
- 探测放过的环由上限停。单位是一处上的一批规则：
  - 取到的、过了 31.4 三样检查的是一批；探测剪掉的离开这一批；一条都不剩就什么都不做。
  - 对得上这一处的向前用的规则（第 28 节）与取到的规则是同一批，一处只有一批。
  - 这一批里有向前用的规则、或有一条在这一处的链上已经用过（重复）时，这一批数 1，整批开始或整批被拦下；否则这一批不数、不进估计、从不被拦下。
    后果：到上限处，没有重复的规则会随同一批里向前用的规则一起被拦下（文末第 30 项）；被拦下的照常存下、以后接着做（13.3）。
    进来的那条 fact 自己身上的这一批例外：它数 1，但从不被拦下，不论计数还是大小（13.2）。
    【concept B2 2026-12-15 定，同日一个 Fable agent 受作者委托复核后维持。原先向前用的规则另成一批、另数 1（13.2）；
    合成一批之后，被拦下的工作只有一种存法与接着做的办法，同一处两样都有时数 1 而不是 2。
    这与"一批规则"的定义一致（13.2：一步里对得上一条 fact 的全部规则）。concept B1 的方案评审 2026-12-15 第 F2(d) 项】
  - activation 的递归里，链在探测重做不了的地方重新开始：
    - selector Simpset 改写了一步给出的命题的地方：activation list 里被改写的一条；`L` 走到的 `D t` 被改写时
      （在 view 上读的 `L`、由关系 fact 取到的 `L` 会这样），`L` 的那一步的命题仍是规则给出的写法，`L` 算在用过的规则里，链在这一步之后从 `D t` 的 selector-normalized form 重新开始
      【`D t` 这一处 Fable agent 2026-12-14 受作者委托定：作者下面那条决定的又一处，向作者报告，作者可推翻】。
      重新开始的只有这两处，都是 selector Simpset 改了一步给出的东西的地方。
    - 这两处探测的各步丢掉（13.5 在改写处断开），路上已经用过的规则留着：重复仍算重复，由这次遍历的同一个计数与上限停下，不另设计数与上限
      【作者 2026-12-14 05:48:56 UTC：「方案是在递归调用中沿用计数器等对吗？若是，我赞同」】。
  - 什么都不做的规则不进估计：估计到一轮的末尾才清，算进去会把真要做的一步提前拦下。
- 不取更粗的停法"一条规则不在它自己之下再用"。
- `hd` 在 `grp G` 上（`G` 是变量）：取到 `hd`，`has_derived` 多出的 `grp (derived G)` 被快的那一步跳过；在它上面又取到 `hd`，探测判这一圈会一直变大，剪掉。取两次，什么都不造。
  在实例 `Zg: grp` 上第一次转回来时不剪（structure term 的头是 `concept_instance` 定义出的常量），多走一圈。
- 计数：做出的每条数 1；造产物、造 `D t ⟹ D t` 不数；走到而什么都没做出的不数，也不进估计；有重复的、或有向前用的规则的一批数 1；没被跳过的多出的条进"还要化成 selector-normalized form"的估计。
  标准做法另数每个产物 1、每批规则 1；这里数得少，所以同一个上限下做出的只多不少（view 被改写的实例上、规则记在 owner concept 名下的那一路除外）。
- 被上限拦下的一批另记一种被拦下的工作，带着走到的 fact、在这一处被剪掉的规则、链；它不记成"activation 结果的后续工作"。
  接着做的那一段重新取规则、去掉被剪的，只数自己的 1，不再查上限，不存关于规则或条的任何东西，也不放上下文的 fact；
  这一批里向前用的规则的产物照任何一处那样交给下一轮（31.4）。
  它的"这条路"（31.4 的检查读的）是碰到它的那一处的路，与每一处的路一样只含它之前的 fact；不含被碰到的那一条：
  这一批记在它那一处自己的 fact 名下，那条放进路里，31.4 按名字跳过会把每条规则都去掉，这一批就永远不做【concept B1 的复审 2026-12-14 第 1.1 项】。
  那一处带前提时，它的 fact 是站在那里的 `P ⟹ P`；这一批同时记在那一处的定理的条目名下（13.3，`contrib/concept` 8c91517）。
  同一处的一批在一次遍历里被拦下两次时只有一份。

### 31.6 存在哪里、删除、找值

- 向前的那一半读的规则存在 intro table 里（static part 与 contextual part），不另开数据。
  - introduction rule about an arbitrary structure 除了搜索读的那一条，另有一条只给 activation 读的，记在它所记的 concept 的键下；各条的来源都是规则的命题。
    concept 前提都写在取出的结构上的规则记在两个名字下（owner concept 与第一条前提的 concept），所以有两条。
  - user-registered entailment 只有只给 activation 读的那一条；搜索读闭包（第 30 节）。
  - 第一条前提是关系的规则的那一条记在关系谓词的键下。
  - activation 时按 concept 与它的每个祖先各取一次。
  - 只给 activation 读的这几条不与等式一起补（32.9）。
- 删除：按（键，命题）收要删的规则。规则引起存下的条（activation 时与补全时存下的被改写的多出的条；关系那一路放的产物）存时各记下来源（存它的规则；theory 里写进每条条目本来就有的来源的位置，不多记什么）；
  删规则时这些条随它删掉，别的来源还在的照留，它们经等式补出来的也随之；规则也从待补的声明的记录里去掉，否则它经合并回来时不再补。两个 `del` 都这样。
  存下的多出的条下面的工作（它的补充的 activation、它的部分）保留自己的来源，删规则以后留着，与标准做法留下一切相同【concept B2 2026-12-13 定】。
  块的一层上存下的条同此（32.7）。
  这样存下的一条、或它经等式补出来的一条，之后作为 fact 交来时，照新的条目做它的 activation（第 25 节）：它与它的列表里的条从此另有拆的结果这个来源，
  删规则时留着，与先交 fact、后声明规则时相同【Fable agent 2026-12-16 受作者委托定】。
- 找值：给目标的 schematic variable 找值不读这两种规则；多出的条里，规则够得着、不存的不交给找值；存下的与别的条目一样，不带前提的是上下文里的 concept fact，照常给值
  【concept B2 2026-12-13 定】。少的值属于可以丢的那一类。
  item rule 在目标处展开、保住被跳过的条给的值；这里规则够得着的条不闭合进任何列表，没有列表可展开。

### 31.7 与标准做法的差别

1. `D t` 不在上下文里的 concept fact 里，也不进 intro table：匹配时不能拿它当场关前提，改成提目标（照样证出）；目标 `D t` 经规则到达多一步不留条件的步，生效距离不变。
   只在打平时露出：并列解的先后、超过 `concept_fact_max_solution_number` 时留下哪些；`blast` 这类只看上下文里 fact 的方法看不见 `D t`。
2. 被改写的条在产物带前提时存成标记它的规则在它前提所说的项上的实例（31.2，如 `ufield Zr ⟹ comm_group (units Zm)`），经它证要两步，生效距离是两步的 leap 之和：
   `fdu`、`Zr` 上 `finite …` 关不掉时，`comm_group (units Zm)` 的距离 1 变 2，`concept_fact distance: 1` 失败。向前用的规则在带前提的 `D t` 上的产物同样存。
3. 同一种存法的另一面：化成 selector-normalized form 时带着的前提是 `D t`，不是规则别的前提；这种存法与"带着产物的前提存"各有对方证不出的目标。
4. 给目标的 schematic variable 的值少：登记了类型受限的 `fd_int: domain (?S::int ring) ⟹ field ?S`（concept 前提写在结构本身上的
   introduction rule about an arbitrary structure）、上下文里有 `domain R` 时，目标 `field ?A` 得不到 `R`。找值的候选出现的先后也不同。
   找值不读 user-registered entailment：登记了 `cc: cyc ?G ⟹ comm_group ?G`、有 `cyc G` 时，目标 `comm_monoid ?M` 得不到 `?M := group.monoid G`。
5. 上限边上停下的地方不同；一批里有被拦下的重复时，第一次用的规则随这一批等到接着做；一批因为有向前用的规则而被拦下时同样。
   站在 `D t` 位置上的定理带前提时，为碰被拦下的工作而做出的条碰不到记在不带前提的那一条名下的工作（标准做法同样碰不到）。
   关系那一路以外的两路（走到的是 concept fact）上带前提的产物不造、不进表（31.2），表里与它相同的条目名下的被拦下的工作碰不到（标准做法碰得到）；
   与产物相同的那条 fact 再交来、或关系那一路放出同一条产物时接着做。
   没有取的做法：这两路也造出产物、放进表（放弃这两路上后向的优化，每次放的时间见第 39 节第 37 项）；
   只在有被拦下的工作时算出产物的命题去表里查（为少见情形另加一段代码）。
   【Fable agent 2026-12-23 建议；作者 2026-12-23 09:42:08 UTC「“另两路碰不到”签为代价」。】
6. 每个循环只转一圈（`hd` 在变量上那一圈不做）。
7. 闸没有盖住的情形与 activation list 里的条相同（12.3）。
   在那三种情形里，向前作用的规则在被跳过的条上读的是预测的 selector-normalized form，不是这一条真正化出来的 selector-normalized form：
   在预测的 selector-normalized form 上对得上的照那个写法做（向前用的规则的产物写在预测的 selector-normalized form 上，可以是标准做法不给的一条对的 fact）；
   只在真正的 selector-normalized form 上才对得上的不做；那一条本身照旧不存。
8. 闸预测不准时，记在被跳过的条名下的被拦下的工作碰不到（item rule 一侧同此）。
9. `concept_instance` 的 stage one：存下的规则对得上的 obligation 原样留给 stage two，不拆成公理。
10. 删掉一条规则，它引起存下的条随它删掉（还有别的规则也存它的照留）：`[concept_intro del] fdu` 之后、没有 `Lp` 时，目标 `comm_group (units Zm)` 证不出。
    关系那一路放的产物同样随规则删掉（31.2）。
    标准做法的产物是拆出来的，删规则不收回。存下的条下面的工作（补充的 activation、部分）照标准做法留着。
11. 第一条前提是关系的规则晚声明时，早先交来的关系 fact 不补（与标准做法相同）；作为补全的缺口见 32.9（文末第 14 项）。
    向前用的规则早先做出的关系同此（32.9）；晚声明的向前作用的规则经关系那一路的产物走到的 `D t` 已补。
12. 不再是差别：实例的源等式补全它碰到的每一条条目，不论条目的 concept；`Zr: domain where monoid = Zm` 上，
    规则 `ufield ?S ⟹ group (units2 (ring.monoid ?S))` 两种先后都得到 `concept Zm ⟹ ufield Zr ⟹ group (units2 Zm)`，`concept_fact` 经 `fdu` 证出 `group (units2 Zm)`
    （`fdu` 自己的条件留下）。
    【concept B2 的 agent 2026-12-29 在 `contrib/concept` b4a6709 上实测（`concept_B5_docs_2026-12-29/probes_b2/`，第 1 项）；原写"在 `Zr` 上没有副本、证不出"】
13. 合并时跳过 parent 补过的（32.6）：合并后的 theory 带着 parent 当时没有的改写等式时，表里可以少一条；证得出的目标相同。
14. 同一处只判一次：一次遍历里，同一条规则在同一个 `D t` 上的那一次使用、同一个 `D t` 的那一次走，都照先到的那条路做：
    多出的条照先到的那条 fact 的 concept 算，`D t` 上与它的条上取到的规则照先到的那条路判。
    后到的一条路（同一条 fact 的另一支、给出同一个 `D t` 的另一条规则、列表里的另一条）在这个项上已有的 fact 比先到的少时，
    先到的路因为自己路上的 fact 经定义已经给出而没有做的那一部分，后到的路也没有；
    证得出的因此可以随一条 fact 各支的先后、规则在键下的先后而变（规则晚声明时每条存着的规则各走一遍，32.5，所以也随规则与 fact 谁先声明而变）。
    两条 fact 的 concept 相同、来路相同时不丢：存下的条都写在 `D t` 或条的规则的前提之下，不带 fact 自己的前提。
    补救：把 `D t` 陈述出来交给包（第 22 节）。决定里那个四条规则的例子照这里说的那样少一条，已记成测试（c247171）；不这样共用，向前的那一半就不再是线性的。
    【Fable agent 2026-12-15 受作者委托定：接受；向作者报告，作者可推翻】

## 32. intro table 的补全

### 32.1 总则

- intro table 在 theory 层始终补全：表里已存的一条 concept intro rule，与一条会改变它的声明同在一个 theory 时，包把两者合起来的结果存一次。
- 会改变它的声明有三类：五种等式（第 33 节）；向前作用的规则（32.5）；用 `[concept_import_simp]` 加进 selector Simpset 的规则（33.6，只走不代值的那一步）。
- 补全在三个时刻发生：声明被记下时；一条 concept intro rule 在 theory 层登记时；一个 parent 不同的 theory 开头时。
- 声明的先后不同，默认上限下证得出的目标相同，除了：32.9 列的各项；32.2 说的、走过的声明取并带来的那种只在一种先后的路上才到得了的组合；第 28 节列的向前用的规则的几种情形。
  等式补出来的规则，至少有任一种先后会给出的（可能多一条旧写法的，标记与上限边上可以不同）；
  登记时 activation 存下的东西可以随先后不同，那些由补全过的 item rule 倒着够到；
  这两种规则晚于 fact 声明时，那一遍把 activation 的条在 fact 下面再存一份，先声明时不存（`CONCEPT_STORED_BASE_FACT_PLAN.md` 的余项 (ii)，`Forward_Use_Items_Test` 钉着）。
  先后的测试以"默认上限下证得出的目标相同"为准，表的其余不同只报告。
- 只加，不重做：不重做已做过的 activation（一条 fact 交来时做它自己还没有做过的那一次不在此列，第 25 节），
  activation list 不变，搜索在结构位置上仍照字面匹配、不倒着用等式（值位置上的实参照 5.10 比）。
- 证明里不补。块的层只为这两种规则补（32.7），不为等式补。
  A fact that is taken apart while a concept-fact condition of its form stays open gives the rule with the condition in front itself, as a part, at every level (section 25a);
  that is taking apart, not completion.
- 工具的规则（simp、intro、elim、dest、iff、extended cong）不补全，在 import site 得到改写过的副本：
  import site 打开时、规则加进 concept 的表时、theory 合并时，做一次、判一次，以后不重判（E 区文件）。另有两条路让它们碰上 concept 的等式：
  - 块里存下的 intro、elim、dest、iff 的 classical 一半、extended cong 的 `cong`，在 concept 自己的结构变量上还有一份用 concept 的等式改写过的副本；
    这一步不是 import site（E 区文件）。
  - 在包管得到入口的地方，规则进来时就化成那个工具化出来的样子：intro table 一向如此；simp 规则在进 simpset 之前先化成下层的写法（类型层文件）。
- item rule、这两种规则存下的条与表里别的规则一样参加补全；在实例上 activation 时存被改写的条照旧，补全不代替它。
- 新情形怎样判：是 intro table 里的规则碰上一条声明吗？是，就在三个时刻补，花的时间与对得上的条数成正比。
  是工具的规则吗？是，就在 import site 做副本（块里的另照上面那一步）。在证明里吗？是，就不补。
  要重做 activation、倒着用等式、或做 32.3 以外的组合吗？是，就列为例外并给补救。

### 32.2 记录

- 记录有三样：
  - 待补的声明的记录（theory 一份）：收每一种会改变表里已存规则的声明，每条记着种类、是哪一次声明与它的全部等式；三个时刻读同一份记录、走同一遍。
    其中待补的是一个明确存着的集合：theory 开头时，它是各个 parent 的待补集合的并，加上一个 parent 有、另一个 parent 没有的每条声明。
    一个 theory 补过一条声明，指它记着这条声明、这条声明又不在它的待补集合里。
  - 来源（每条存着的规则）：登记它的规则；补出它的那条存着的规则的命题；
    或"拆的结果"：拆（连同 activation）得到的条，不论拆的是登记的规则、实例的声明、导入的副本，还是实例的声明补出来的规则（32.4、第 35 节）。
    向前用的规则的产物与拆它得到的条也是拆的结果，在一次遍历里做出的与经补全做出的都是（32.8）。
    删除读它（32.8）。
  - 每条存着的规则走过哪些声明、它的深度记录（32.3）与 `through_body` 标记（33.4）。
    表里自己的规则，指不是补出来的、也不是拆补出来的规则得到的那些（登记的规则、实例与导入放进来的、拆它们得到的）：没有走过的声明，深度记录为空。
    一条声明的那一遍跳过走过它的规则。同一个命题的两条合并时，表里自己的那条胜，否则走过的声明取并：等式的那一遍因此一定结束。
    后果（因为走过的声明取并）：一条组合只在"先走声明二、再走声明一"的路上才到得了、而这条规则又经声明一来过时，可能补不出；这要两个声明的等式做出同一个命题，五种等式里没有见到这样的例子（文末第 13 项）。
  - 块的层没有待补的声明的记录（32.7）。
- 一张从常量查到规则的索引：一条等式只看含它左边的头的那些规则，不扫整张表。
- `Context.join_thys` 不做这一遍。

### 32.3 深度

- 一条规则一次只和一个声明的等式一起补（同一个声明的几条等式可以同时作用在几处）；补出来的可以接着经过任意多个 concept 的等式；
  一旦用上一个实例的等式就到此为止，之后既不接 concept 的等式，也不接别的实例的等式（照它现在的样子改写的除外）。
- concept 的等式这一头不另设上限。理由：一个 concept 的等式，左边最里面是它自己的 view `q` 的 projection 作用在结构变量上（`group.monoid (group_hom.GA ?S)`）；
  代值的一步因此把规则的一个变量换成带 `?S` 的项，被换掉的变量的类型是这个 view 的类型或它下面一个 view 的类型，带进来的 `?S` 的类型是这个 concept 的类型。
  拥有类型的 concept 的类型在它的 field 与 view 的类型之后才有，所以一串代值的步带进来的变量，类型一个比一个新：
  同一组拥有类型的 concept 至多以一种先后接着走，它们的等式不会自己喂自己，也不会互相喂成环。
  量到的：替身库上一条规则从一个声明至多得到 4 条补全。
- 例外是 refinement：它用 major parent 的类型，它的 view 的类型可以就是这个类型，或含有这个类型的 view
  （如 `order` 的一个 refinement 里类型是 `'a order` 的 view `q`，等式 `order.carrier (r.q ?S) = order.carrier ?S` 是自己喂自己的等式）。
  m 个这样的 refinement 落在同一个类型上时，它们以任何先后都接得上，一条规则得到 Σ m!/(m−k)! 条：
  量到的，m 为 1、2、3 时 1、4、15 条（三个这样的 refinement 加一条结构项里有 `order.carrier ?x` 的规则）；同形状的合成例子 m 为 4、5、6 时 64、325、1956 条。
  不为它设上限，也不加检查：要六个这样的 refinement 才超过约 1000 条；代价见文末第 29 项（不只是声明时的一次，这种结论的目标也要付）。
- 不自动把两个不同声明的等式组合在同一条规则的两个互不相干的变量上；也不自动把一个实例套在另一个实例的参数上。
  理由：组合出的条数是 (c+1)^k（c 是同一个 view 上一个声明的等式的条数，对实例而言是那个 view 上有 source 的实例数；
  k 是规则里互不相干、可以各自代值的出现数），都落在这条规则的键下，而目标在这个键下每多一条对不上的规则就多付一点时间，是证明里每次都付的。
- 更深的组合只在用户要时做：`use_concept`、`r[of_concept …]`、规则上的 `[concept_export]`
  （标了它的规则，导入在每个 import site 做副本；在是 import site 的 nested concept instance 处做的，补全再带到宿主的 view 与一个全局实例上，33.3、33.4）。
  说在 `group.monoid ?S` 上的规则，补全把它带到 `monoid.sub (group.monoid ?S) ?H` 上（一个 nested concept instance 的一步），
  不带到 `monoid.sub int.monoid H` 上（再一步，一个全局实例）。
  【补出来的规则不一视同仁、本节的深度规矩不变：三个 Fable agent 一致，一个 Fable agent 裁决，2026-12-18 受作者委托；
  全文 `concept_E_import/intro_depth_2026-12-18/ruling.md`；作者可推翻。理由是条数，不是终止："每个声明只走一遍"管的是一串的长度，不是串的个数。
  裁决先让导入在 nested import site 处照旧给每条 `[concept_intro]` 规则做副本，由测量把关；T2 两行超线（concept B1 2026-12-18，
  `concept_B1_forward_half_2026-12-10/depth_t2_2026-12-18/results.md`，cslh19：当场关不掉的目标，每条对得上的条目多 0.366 毫秒，线是 0.020；
  十份替身里四份 theory 的开头 1.11 到 1.13 倍，线是 1.1），照裁决事先定的不做，concept E 施行】
- 已经补出来的规则，后来的等式只要能照它现在的样子改写它（不给它的变量代值），仍照改。
- 写法：
  - 深度记录：每条补出来的规则带一份，记两样：是否已经用过实例的等式（"关上"）；最近一次代值的那一步带进来的项变量与类型变量在命题的标准次序里的位置。
    表里自己的规则，记录为空。
  - 代值：一步把规则的某个变量映成新变量以外的东西。改名不算；把规则的两个变量认成同一个算；把类型变量代成不是类型变量的类型算。与合一时朝哪边绑无关。
  - 允许的步：记录为空的规则，一次碰一个声明，作用在任意非空的一组出现上；
    记录不空的规则，只在没关上、且每个被代值的变量都在记录里时才走代值的一步；不代值的一步总是走，记录不变。
  - 一个声明是什么：一个 concept 定义的、由 projection 的定义式读出的等式与映射的 field 的等式是一个声明；一个实例声明的全部等式（`rewrites`、source 的等式、selector 的值）是一个声明。
    补全的入口一次收一个声明：声明的标识连同它的全部等式（一个实例的 `rewrites`、source 的等式、selector 的值；一个 concept 的、由 projection 的定义式读出的等式与映射的 field 的等式），
    由声明的命令一次造好交进来；同一个声明的等式不会分两批到。
  - 同一个命题的两条合并：表里自己的那条胜；否则取更开的：两条都关上才关上；位置取两条里还开着的那些的并（关上的记录不再代值，它的位置不算）。
- 后来的 concept 的等式左边跨两层 view、外面那层来自规则本身时也要组合得出。
  例中 `gh1`、`monoid_hom`、`semigroup_hom` 是同态的一串 concept，`GA`、`MA`、`SA` 是它们定义域一侧的 view；`X` 是一个实例：
  - 规则 `P ?S ⟹ Q (monoid.semigroup (group.monoid ?S))`；
  - 经 `gh1` 的、由 projection 的定义式读出的等式 `group.monoid (gh1.GA ?h) = monoid_hom.MA (gh1.monoid_hom ?h)` 得 `P (gh1.GA ?h) ⟹ Q (monoid.semigroup (monoid_hom.MA (gh1.monoid_hom ?h)))`；
  - 它的 selector-normalized form 经 `monoid_hom` 的这种等式 `monoid.semigroup (monoid_hom.MA ?g) = semigroup_hom.SA (monoid_hom.semigroup_hom ?g)`
    是 `P (gh1.GA ?h) ⟹ Q (semigroup_hom.SA (monoid_hom.semigroup_hom (gh1.monoid_hom ?h)))`；
  - 再经实例 `X` 的等式 `semigroup_hom.SA (monoid_hom.semigroup_hom (gh1.monoid_hom (X.H ?y))) = X.SG ?y`，得 `P (gh1.GA (X.H ?y)) ⟹ Q (X.SG ?y)`。
- 例（不组合）：规则 `P2 ?G ?H ⟹ cmon (pr (group.monoid ?G) (group.monoid ?H))`。
  - `gh1` 的两条由 projection 的定义式读出的等式（上面那条，与 `GB`、`MB` 的同样一条）是一个声明，两处照补，两处各用自己的变量：
    `P2 (gh1.GA ?h1) (gh1.GB ?h2) ⟹ cmon (pr (monoid_hom.MA (gh1.monoid_hom ?h1)) (monoid_hom.MB (gh1.monoid_hom ?h2)))`。
  - 两个声明 `K`（`gh1.monoid_hom (k1 ?x) = m1 ?x`）与 `L`（`gh1.monoid_hom (l1 ?y) = n1 ?y`）各在任一处补；`K` 在两处同时也补。
  - 第一处用 `K`、第二处用 `L` 的 `P2 (gh1.GA (k1 ?x)) (gh1.GB (l1 ?y)) ⟹ …` 不存。
  说在 `group.monoid ?S` 上的规则，不会自己到 `group.sub int.group H` 或 `group.sub (GA h) H` 上；只在 `sub` 是 import site 或用了 `use_concept` 时才到。

### 32.4 补出来的规则

- 补出来的规则按声明的种类存：
  - concept 的声明（由 projection 的定义式读出的等式与映射的 field 的等式）补出来的：只存它自己（照登记规则时那样补强），结论不拆、不做 activation。
  - 实例的 `rewrites` 等式补出来的：照登记一条系统的规则那样存，
    即存它自己，并把结论拆开、做 activation。拆得的每一条带这条补出来的规则走过的声明、深度记录（32.3）与 `through_body` 标记（33.4），
    算补出来的规则、不算表里自己的规则：合并、跳过与允许的步都照补出来的规则。
    记录里的位置换到拆得的那一条自己的命题上：照拆时给变量的改名（项变量与类型变量都算；从实际用的改名读出，不预测，`contrib/concept` 6ac795c），
    取同一些变量在那一条命题的标准次序里的位置；
    那一条里没有的变量不记。
  - 理由：实例的 `rewrites` 补出来的规则落在实例上，实例有只有拆才拿得到的东西（destruction lemma、source）；
    concept 的声明补出来的规则留在 concept 自己的 view 上，item rule 倒着够得到它的一切。
  - 实例的 view 与它的 source 的等式（第 4 步）补出来的：只存它自己，不拆（38.4 第 3 项量过：不拆时没有丢目标）。
    拆得的那些都是 concept 自己的规则给的；每个实例的 source 的等式都喂进补全以后，补全的补全已经给出它们。
  - 每条记下的等式带着它补出来的拆不拆：实例的 `rewrites` 拆，concept 的等式与 source 的等式不拆；
    补全的一步用到的等式里有一条要拆，这一步补出来的就拆。selector 的值补出来的不拆（33.1）。
  - 向前用的规则的产物不论规则早声明还是晚声明都照第 28 节接着拆，受 `concept_extraction_limit` 管（32.5）：
    晚声明时只存它自己会丢拆才够得着的东西（存着 `P ⟹ group (prod (group.nrm zG zN) zB)` 之后才声明 `pg` 时，
    产物 `P ⟹ group (group.nrm zG zN)` 只经拆才到 `P ⟹ group zG`），并让结果随声明的先后不同。
  - 单独存下的补出来的规则（它所补的那一条留得住的）在表里之后，交来同一个命题的 fact 不是新的：不拆、不做 activation，只多一个来源；
    交 fact 在先时它照新的拆过。
    两种先后表里存下的因此可以不同（32.1：登记时 activation 存下的东西可以随先后不同）。
    带标记的条由补全过的 item rule 倒着够到；只有拆才存下的条（不带标记的；上限边上的）在补全在先时可以没有。
    补救：把要的那一条陈述出来交给包。
    不为它另做：让这样的 fact 照新的拆，就是把本条定下不拆的又拆一遍（38.4 第 1、3 项量过，不拆没有丢目标），
    导入保留的副本（33.3）里与补全补出的同一个命题的每一条都要付。
    与第 25 节那条例外不同：那里的条目只因这两种规则才在表里，它的列表里的条随规则删掉；
    这里它所补的那一条留得住，够得着那些条的是补全过的 item rule，不随用户的哪条规则删。
    所补的那一条自己只因这两种规则才在表里时（补出来的这一条也随规则删，31.6），不归本条，归第 25 节的例外：交来时照新的条目做 activation。
    【Fable agent 2026-12-16 受作者委托定：不补，接受；向作者报告，作者可推翻】
    "不做 activation"这一半用构建做出来了（concept B1 2026-12-16，测试 `Late_Trigger` 的"a completion whose entry stays"：
    `comm_monoid zu` 从一条交来的条目补出来、之后交来，接着数的那一步与普通的交来在同一个上限开始）；
    "只有拆才存下的条可以没有"这一半仍是从代码读出的，没有用构建做出来。
- 等式自带的条件前提都放在规则的前面，也只放这些：`rewrites` 等式的一条（`concept t`）；类型层给的等式的每一条前提：
  source 的等式的两条（实例那一边与 source 那一边的 `concept _`），带条件的实例上 selector 的值的一条（`concept (c ?xs)`，33.1）。
  So are the concept-fact premises of a rule added by `[concept_import_simp]` (33.6).
  selector-normalized form 在全部前提下取；等式的用户前提不放，要被这些前提消掉，否则不存；只在与原规则不同时才存。不起名字。
- 安全标记：没有加前提时保留原规则的标记；加了前提时取声明时的判断，但不安全的规则补出来的仍不安全，用户标为不安全的规则补出来的也仍不安全；
  带 `!` 的规则带条件的补全取判断（可以成为系统给的安全）。同一个命题合并时取更强的标记。
- 登记一条碰上由 projection 的定义式读出的等式的规则多 0.4–0.6 毫秒（一次性）；存一条 concept 的声明补出来的规则 0.006 毫秒
  （两个数都是没有深度规则、没有键里的索引时的原型上量的，第 5 步重量）；
  实例的声明补出来的规则另有拆与 activation 的时间（下面第二条）。
- concept 的声明补出来的规则不受 `concept_extraction_limit` 管：它只存自己，不走任何遍历，也就碰不到被上限拦下的工作。
- 实例的声明补出来的规则，拆与 activation 是一次遍历，与登记一条规则时一样：照 13.2 计数，受 `concept_extraction_limit` 管，
  可以印上限的 warning、留下被拦下的工作（第 34 节）。声明实例时、登记规则时、theory 开头时都这样；theory 开头那一次的上限值与 warning 印在哪里照 13.4。
  一个实例的声明补出的每个要拆的不同的命题各遍历一次；source 的等式与 selector 的值补出来的不拆，不加遍历；selector 的值多花的时间由 38.3 "声明一个实例多花的时间"那一行量。
  向前用的规则经补全做出的产物照样拆，也是这样一次遍历：
  晚声明时在存着的规则上做出的，与它先于 concept 声明时在 item rule 上做出的（第 26 节）。
  向前作用的规则的那一遍（32.5）是在存着的规则上做第 31 节的工作，那是 activation 的工作：照 31.5 计数，受 `concept_extraction_limit` 管，
  碰到被上限拦下的工作时与任何 activation 一样接着做。

### 32.5 向前作用的规则晚声明时

- 补哪些：
  - 这两种规则，两个 attribute 登记的都补。不补的话，同样的规则与实例只因登记先后不同，一个证得出、一个证不出
    （例：300 个整环的实例之后才声明"整环且元素有限则是域"）。
  - 向前用的规则：补，这是它的硬要求。
  - 普通的 extraction rule：不补。第一条前提是关系的那种规则晚声明时，早先交来的关系 fact 也不补。
  - 只经一条早先的关系 fact 才到得了的都不补（32.9）：下面的"够得着"里没有经关系的一步。
    这一遍自己做出的关系照常往下走：晚声明的向前用的规则在条目上给出关系时，那里的 extraction rule 与第一条前提是关系的规则在同一次遍历里作用在它上面。
- 做法：规则登记时把 theory 里存着的、够得着它的规则走一遍，以每条为走到的 fact 做第 31 节的取与接着取，只做新规则之下的；theory 开头为不是每个 parent 都有的那些再走一遍。
  不与导入的"保持最新"合并（两边记法不同，只共用 theory 开头的钩子）。
  item rule 在已经记下这两种规则或向前用的规则的 theory 里登记时（规则先于 concept 声明），登记的那一次写入对着这些规则走同一遍（第 26 节）；
  等式补出来的规则同此（下面"同一遍里两类声明互相作用"）。
  这两种规则那一半与向前用的规则同理，照 32.1 的规矩（在三个时刻补）【concept B2 2026-12-14 定】。
- 这一遍里的各次遍历共用只由 theory 定的几样：按名字取到的规则与"有没有"（31.4；那里的"每个名字每次遍历取一次"在这一遍里是整遍取一次）、
  多出的条（31.2）、到谓词 `concept` 的那一步的规则（31.5）。它们随这一遍造一次、随它丢掉，不存进数据；结果与每次遍历各自现算相同。
  量到的（`contrib/concept` d1fcfb2，同一次构建里与各自现算比，交替十轮取中位数，300 个实例的世界）：
  晚声明 `fdu` 168 → 133 毫秒，晚声明 `Lp` 284 → 240 毫秒，合并 D 373 → 289 毫秒；十个测试 session 的结果不变。
  【Fable agent 2026-12-15 受作者委托定：向作者报告，作者可推翻】
- 只做新规则之下的：
  - 存着的规则先化成 selector-normalized form 一次；与存着的命题相同时照存着的样子当走到的 fact，不再放进表；
    不同时以化成的那条定理当走到的 fact，仍只是这一遍的起点：它下面的照下一条当路，只有新规则的是新的工作；
    不把它当一条新登记的规则放进表，也不为它做旧规则的工作
    【concept B2 2026-12-15 定：向作者报告，作者可推翻。原文"不同时整条照走"有两种读法；另一种是把化成的定理当一条新登记的规则、做它的全部工作，
    那样规则晚声明时会登记一整条规则先声明时从不做出的条，它的来源删除的规矩也没有说。
    selector-normalized form 不同多半是因为一条等式，那条等式补出来的规则已在表里，这一遍自己会走它。concept B1 的方案评审 2026-12-15】。
  - 它自己列表里的条、旧规则多出的条只当作通往下面的路：一条只在它的 concept 够得着新规则所记的 concept 时才看；不看的只记一份 selector-normalized form，不造定理；
    看的条做出的若是表里已有的一条（它够得着新规则，这一遍自己也要走它），或这一遍里已经走到过的，就不往下走。
    是路还是新的工作看位置，不看那一条是哪条规则的：新规则的一步之下的全是新的工作，旧规则在那里接着取的也算（31.4）。
  - 看的条的去向在记下的 selector-normalized form 上由闸重定；闸不跳过的条为取记录把 selector-normalized form 重新算一次，不计数、不重存。
  - 做出的照任何登记进 theory；表里已有的不再放。
- 够得着：对（concept，structure term 的头）这样的对取闭包。
  - 闭包只在这样的对之间走，没有经关系的一步：theory 不存关系 fact，没有东西可走。
  - 头是一个常量，或"不知道"；存着的规则自己的对是它的 concept 与它存着的 structure term 的头；祖先保留头。
  - 列表里的条：写在 `?S` 本身上的保留头，别的一律头不知道。
    selector Simpset 可以把这一条的项改写掉（`cg (gp zk)` 经 `gp zk = zk2` 成 `cg zk2`），改写之后的头不是标记记着的那个；
    照标记取头会漏掉这样的行，一种先后下就少补。宁宽勿窄，多走的只费时间
    【原文是"列表里的条从标记记着的外面那一层取头"；concept B1 的代码评审 2026-12-15 第 G 项】。
  - 读的是谓词 `concept` 的一行时，从它到这一行的结论有一步，头不知道（这一行是在 fact 的项去掉头上的 projection 之后的项上读的，31.5）。
  - 沿 `?S := t` 的那几路结论保留头；经"第一条前提对上"那一路之后头不知道；那一路记下的、只给 activation 读的规则只在头相同或有一边不知道时接。
  - 同一个定义用在登记时、合并时、块的层上，以及晚声明的向前用的规则上。
- 晚声明的向前用的规则也经这两种规则的链补：照同一个"够得着"走存着的规则，以规则前提的 concept 代替新规则所记的 concept；
  在这样的规则上只为新规则做第 31 节；`D` 多出的条里被跳过的，新规则在为它记下的 selector-normalized form 上作用（第 25 节）；产物照第 28 节接着拆，受 `concept_extraction_limit` 管（32.4）。
- 同一遍里两类声明互相作用：等式补出来的规则也是向前作用的规则要走的 fact；这两种规则存下的被改写的条也受后来的等式补全。两种先后的结果要相同。
  - 向前的一步不代值：产物继承所走的那条规则走过的声明、深度记录与 `through_body` 标记（三样，与 32.4 拆得的条相同）。
  - 这两种规则的产物的来源只写那条规则，由哪一种工作做出的都一样（登记时的遍历、晚声明时的这一遍、接着做被上限拦下的工作；31.6）：
    它随规则删，所走的那条规则被删时留着，两种先后相同
    【concept B2 2026-12-15 定：向作者报告，作者可推翻。原文是"来源同时写出规则与所走的那条规则，两者任一被删它就删"，与 31.6 不一致：
    规则先声明时产物只记规则，所走的那条规则被删它留着；照原文晚声明时它却随之删，删除之后表里有什么就随声明的先后变（32.8 定下不要这样）；
    所走的那条规则另有来源、删后放回时，它的产物也回不来，因为没有谁再走它。concept B1 的方案评审 2026-12-15 第 1.D 项】。
    向前用的规则的产物是拆的结果，两者被删它都留着（32.8 末条）。
  - 混着等式与向前作用的规则的那一遍会结束：等式那边每条规则只走允许的步、走过的声明不再走；向前那边照 31.5 停。
- theory 开头补的那一遍（向前作用的规则的那一遍，与在 theory 开头拆实例的声明补出来的规则的那一次，32.4）的上限值与 warning 印在哪里照 13.4。
- 这一遍的消息由登记那一层印，不由各次遍历印（13.4）：上限那一行至多一行，循环的提示至多一条（15.3）；
  theory 开头的那一遍、item rule 登记时的那一遍、块的一层上的那一遍（32.7）同此。
  - 这一遍存下的条经等式补出来的规则再走的是另一遍，各印各的；实例的声明补出来的规则拆时仍照 13.4。
  - 理由：各印各的话，一条声明印出的消息随 theory 里存着的规则的条数涨；上限那一行里没有 fact，重复印没有信息；
    合起来印只是把各次遍历的结果交回登记那一层，与一起交来的一组 fact 同一个做法。
  - 做出来的两点（concept B1 2026-12-16 报告）：循环的提示里每一块照它那次遍历自己的上下文印；
    这一遍里每条存着的规则只走一次（单独存下的补出来的规则、item rule，各自先按命题并起来），所以两条声明都补出的同一个命题只计一次。
  【Fable agent 2026-12-15 16:28 UTC 受作者委托定：向作者报告，作者可推翻；已提交（`contrib/concept` da50cc3）】

### 32.6 合并时跳过 parent 补过的

- 按（存着的规则，待补的声明）判，只算新的组合：一个 parent 的规则对另一个 parent 带来的声明；两个 parent 都补过的一条不补。
- 一个 parent 的那条规则让合并跳过一条声明，要同时成立：那个 parent 补过这条声明；它那里这条规则的深度记录不比合并后的更关；
  安全标记不比合并后的弱；它只在合并后的那条带 `through_body` 标记的地方带。两边完全相同是其中的一种。
- 例外：合并把两个 parent 里不同的两份并成的一条，可以比哪一份都更开（或标记更强）；这样的一条对碰得上它的每条声明都补，
  两个 parent 都补过的声明也补，除非某个 parent 的那一份盖得住它。
- 这两种规则的判法：有一个 parent 有这条存着的规则，并且合并后的 theory 里它够得着的每条这两种规则，那个 parent 都补过（32.2），就不走；否则照走。
  要"每条够得着的"：两个 parent 各自补过自己的规则时，经两条规则接成的链谁都没走过。
  上面"例外"的那一条（并成的一条对每条声明重新补）只对等式，不对向前作用的规则（这两种规则与向前用的规则）：它们在合并处只走待补的。
  理由：产物的记录与所走的那条规则的记录一样合并（走过的声明取并，深度记录与 `through_body` 照 32.3、33.4），
  产物的安全标记是系统对它的定理的判断、不跟所走的那条规则；两个 parent 都记着规则时都已走过每一条，
  合并后的表里已经是两边产物的并，再走并成的那一条做不出新的。差别只在上限的边上（合并处的上限高于 parent 的），那里任何一种先后也做不出。
  向前用的规则同此：向前的一步不代值（32.5），并成的一条比哪一份都更开也做不出新的产物
  【concept B2 2026-12-15 定，作者可推翻。concept B1 的代码评审与一次独立复核提出；省下每次合并时对每个并成的条走一遍。
  扩到向前用的规则：concept B1 的方案评审 2026-12-15 第 F4 项】。
- 合并后的 theory 记着 parent 当时没有的改写等式时也跳过，留下 parent 的结果。表里可以少一条整个再走才会存下的规则；证得出的目标相同（31.7 第 13 项）。

### 32.7 `context … begin … end` 块

- 这两种规则的登记作用到块的一层时，那一层照同一个补全补，走那一层的上下文里存着的 concept fact；每一层各补，正在写的那个上下文也补。
- 最底下的 target 是 locale 或 class 的层不补；判据出声的施加（如 bundle 带进来的）也不补，只印第 29 节那句 warning（D 区文件 11.4）。
- 块的层不设待补的声明的记录，没有谁读它：规则先于这一层登记的，这一层的条在放进来的那次遍历里就碰到它；规则在块里登记的，每一层当场各补一次；
  层没有合并、没有 theory 的开头，随块结束；再开的块带着已有的规则重新遍历它的 fact【concept B1 2026-12-15 查出；原文说放在 contextual part】。
- 块里删掉规则时，每一层上只因这条规则才存下的条随它删掉：这一层自己的 fact 进来时因它存下的，与它在这一层补出的，都算；
  别的来源也放了的照留；这样的条下面的工作保留自己的来源，照留（31.6）。
  - 规则在块之前声明还是在块里声明，删除之后这一层所含的相同；删除之后一层所含的不少于新开的同样的块所含的（上限与循环的边上除外，见下）。
  - target 是 theory 的块里的 `declare … del` 照 Isabelle 的 `declare` 也作用到 theory：theory 里的规则与它存下的条（关系那一路的产物也算）同样随之删掉，块结束后仍删着（concept B1 2026-12-23 测到）。
  - 不带前提的条在上下文里记成的 concept fact 也随之去掉，theory 的部分已有这一条时也一样。
  - 做法：层上每条存下时记来源，与 theory 同一种记法；删规则时各层只按来源收回，不补写、不重做 activation。
    为此层上照第 25 节的同一条，用同一个判断：theory 的部分有某一条、而它在那里的来源没有一个在这两种规则删掉以后还留得住时，这一层不当它已有：
    这一层自己的 fact 做出它时照样写进这一层，它是第一阶段的 fact 时照样做它的 activation；
    这一层自己只因这两种规则才存下的条目，之后作为第一阶段的 fact 走到时同样。
    所以这一层自己的 fact 给出的，规则删掉以后都还在，不靠删除时去补。
    多记的来源与交来时多做的这一步花的时间做出来时量（文末第 17 项）。
    【Fable agent 2026-12-16 受作者委托定：向作者报告，作者可推翻；
    `concept_B1_forward_half_2026-12-10/block_deletion_2026-12-16/block_deletion_plan.md` 4.3 里删除时的补写与重做 activation、4.4 因此不做】
    - 留不住的来源有两种：这两种规则；这样的条目经等式补出来的那一路（它随规则删，31.6）。范围与 theory 里删除时算的相同。
      只认前一种时有缺口：规则 `L` 存下一条带前提、带 schematic variable 的 `E`，一个实例把 `E` 补成 `G`，`G` 在 theory 里的来源只有从 `E` 补出来的那一路；
      这一层自己的 fact 做出的正是 `G`。theory 有 `G`，这一层不写；`L` 删掉时 `G` 随 `E` 走，这一层就没有 `G`。
      `L` 在块里、在这些 fact 之后才声明时，这一层早就写了 `G`，删除之后还在。两种先后不同，与上面那条规定不合。
    - theory 里交来 fact 时的那条例外（第 25 节）用同一个判断
      【Fable agent 2026-12-16 受作者委托定：向作者报告，作者可推翻；原先只认前一种】。
    - 安全标记照同一条算：theory 的那一条盖住这一层的一次放置，只凭留得住、而且自己放的安全标记不弱于这一层要放的来源。
      够强的安全标记只靠留不住的来源时，这一层照样把自己的条写下；它不是新的，不另做 activation。
      - 只看合起来的安全标记时有缺口：theory 里 `cmun [concept_intro]`（规则自己的条目，不安全）与 entailment `Ecg` 晚声明的那一遍存下的同一条
        `comm_monoid (un zm)`（系统给的安全），合起来是系统给的安全；块 `notes cmun`，这一层要放的也是系统给的安全，theory 盖得住，这一层不写。
        块里删掉 `Ecg`，theory 的那一条落回不安全，这一层没有自己的条；`Ecg` 在块里声明时、新开的同样的块里，这一层都有系统给的安全的那一条。
      - 够强的安全标记来自留得住的来源时照旧不写。交来 fact 时的那条例外不读安全标记，不变。
      - 补出来的那一路的安全标记照表里现在存着的算。它跟所补的条目的走（32.4），所补的条目在删除之后变弱时它随之变弱：
        这一种不管，是仍可随先后变的一种（32.8）。从代码读出，没有用构建做出来。
      【concept B1 的代码评审 2026-12-16 查出（`block_deletion_2026-12-16/code_review/code_review_ruling.md` 第 5 项）；
      concept B2 同日定：向作者报告，作者可推翻】
    - 层上删规则时不分是哪种规则都把这一层的来源记录扫一遍：层上的删除在 theory 的删除之后跑，那时记录里已经分不出种类。
      别的规则在层上没有记在规则名下的来源，扫了什么也不变。
    【concept B1 的计划的重新评审 2026-12-16 查出（`plan_rereview2_ruling.md` 第 3、4 项）；concept B2 同日定：向作者报告，作者可推翻】
  【作者 2026-12-11 11:47:24 UTC 对"块里删掉一条规则，它补出来的留着"：「这个我记得我也在哪里讨论过，当时的决策是要把补出来的一同删掉的，请你检查」；
  此前 2026-12-04 13:36:52 UTC 在会话 concept B2：「做精确的代价 / 好的，支持这个方向」。
  concept B2 2026-12-15 曾把这一条改成"删除只在 theory 里生效、层上的留到块结束"，没有查到作者的这两句，是错的；
  同日一个 Fable agent 查出并改回，把"这一层自己的 fact 进来时因它存下的"也算进去
  （全文在 `concept_B2_unsigned_costs_fable_2026-12-15/fable_block_deletion_and_batches.md`）。】
- 块里删掉一条不是这两种的规则（普通的 `[concept_intro]` 规则）时，有一种情形这一层比新开的同样的块少一条：
  这一层自己交来的带前提的 fact，命题与 theory 里那条规则自己的条目相同（schematic variable 的名字不计）。
  theory 已有的条目层上不写（好让 contextual part 小），所以这一层当初没有写它；规则删掉以后 theory 没有它了，这一层也从没有过，
  包在这个块里就不再用这条规则。
  - 不带前提的 fact 不受影响：层上放它时的标记比规则自己的条目的强，一直是写了的。拆这条规则得到的条删除之后照留（32.8），丢的只是规则本身。
  - 例：theory 里 `lemma cgu_zk_cm [concept_intro]: "cgu zk ⟹ comm_monoid (un zkm)"`（`zk`、`zkm` 是常量，结论的 structure term 的头是常量 `un`）；
    块 `context notes cgu_zk_cm [extract_concepts] begin`，块里 `declare cgu_zk_cm [concept_intro del]`。之后在这个块里包不再用这条规则；
    删除之后新开的带同样 `notes` 的块照用。`cgu_zk_cm` 照旧可以按名字用。
  - 结论是裸变量上的 concept fact 的引理（`cyc_cg: cyc ?G ⟹ comm_group ?G`）不在这一条里：它登记成的是这两种规则里的一种（第 30 节），
    交来时这一层什么都不放（3.5），块里删掉它照上面"块里删掉规则时"那一条办。
  - 补救：删除之后把块重新开一次，或把规则再用 `[concept_intro]` 声明回来。
    在块里把那条 fact 再交一次没有用：这一层记着它已经收过，第二次在放条目之前就跳过。
  - 不补：要补就得让每一层把 theory 里不是交来的条目都当作没有，把 theory 做过的活在每一层重做，层上不写 theory 已有的条目正是为了免去这件事；
    上面那条规定（删除之后与新开的块相同）只管这两种规则。
  - 用构建做出来了，与上面说的一致（concept B1 2026-12-16，测试 `Late_Block_Put`）：带前提的规则
    `cgu_zk_cm [concept_intro]: cgu zk ⟹ comm_monoid (un zkm)` 经块的 `notes` 交来、在块里删掉；删之前这一层查得到它的条目，删之后查不到，
    在这一层把它再交一次仍查不到，删除之后新开的带同样 `notes` 的块查得到。测试查的是条目，不是一个目标。
  【concept B1 2026-12-16 从代码读出（`contrib/concept` 02ee787），同日用构建确认；concept B2 同日接受：向作者报告，作者可推翻】
- 块的层不为等式补，不为向前用的规则补，不为普通的 extraction rule 与关系 fact 补。
- 上限与循环的边上，补过的块与新开的同样的块所含的可以不同。上限那一行与循环的 warning 印在块里那条声明上，每条这样的声明各印一次（在 theory 那一遍印的之外）。
- 在带 `assumes` 的无名块里声明或证出的这种规则，导出到 theory 时带上块的假设作前提：
  - 只在某条假设是 concept fact、又没有一条 concept 前提写在结构本身上时被拒；其余的收下，块的各层也为它补全。
  - 收下的用处很小：假设是 concept fact 时后向用不上；别的假设在每次用时（块里也一样）都是一个条件，补全存下的也只在它证得出处有用；
    concept 前提都写在取出的结构上的，假设成了第一条前提，只留 owner concept 名下的那一行。
  - 这种规则在块外声明。
  【concept B2 的 agent 2026-12-29 在 `contrib/concept` b4a6709 上实测（`concept_B5_docs_2026-12-29/probes_b2/`，第 3 项）；
  原写"concept 前提都写在取出的结构上的因此被拒……补全对它没用"】

### 32.8 删除

- 删一条规则，连它补出来的一起删；别的来源还在存的留着。不建反查的索引：删除把表扫两遍。
- 拆一条实例的声明补出来的规则得到的条不随它删：拆的结果是自己的来源（第 35 节），与登记的规则拆出来存下的一样（31.7 第 10 项末句）。
  例：规则补出 `Qg zq ⟹ comm_group (group.nrm zG zN)`，拆它得 `Qg zq ⟹ group zG`；删掉规则以后前一条随它删，后一条留着。
- 这两种规则在一条存着的规则上做出的产物随那条规则删；所走的那条存着的规则被删时它留着（32.5）。
- 删一条向前作用的规则时，也把它从待补的声明的记录里去掉。
- 向前用的规则经补全做出的产物不随它删（第 35 节）；所走的那条规则被删时它也留着【这后一半作者 2026-12-14 09:12:41 UTC 签】。
  它与拆它得到的条都是拆的结果，是自己的来源（32.2）。
  - 理由：向前用的规则先于它所对上的规则声明时，同样的产物是在登记那些规则的遍历里做出的，本来就是拆的结果，哪一种删除都不收回；
    经补全做出的若随删除收回，删除之后表里有什么，就随当初声明的先后变。
  - 标准做法同此：产物是拆出来的，删规则不收回（31.7 第 10 项）。
    这两种规则存下的多出的条不同：它的前提 `D t` 只有那条规则证得出，所以随规则删（31.6）。
    关系那一路放的产物也随规则删（31.2、31.6），与标准做法不同。
  - 经这两种规则的链做出的（32.5）同此，链上的 `L` 被删时也留着，与存下的多出的条下面的工作一样（31.6）。
  - 例：存着 `P ⟹ group (prod (group.nrm zG zN) zB)` 之后才声明 `pg`，补全做出 `P ⟹ group (group.nrm zG zN)`，拆它得 `P ⟹ group zG`（32.4）。
    `[concept_extraction del] pg` 之后两条都留着；`pg` 先声明时这两条是登记那条规则时拆出来的，删 `pg` 之后同样留着。
  【Fable agent 2026-12-14 受作者委托定】
- 这两种规则存下的条之后又作为 fact 交来的情形（concept B1 2026-12-16 在一次构建里做出来的）：
  - 规则 `L` 晚声明的那一遍存下一条 `E` 与 `E` 的列表里的一条 `F`，来源都只有 `L`；之后用户把 `E` 交给包。
    原先 `E` 不是新的，它的列表不做 activation，`F` 的来源仍只有 `L`；删掉 `L`，`E` 留着（交来的），`F` 没了。
    先交 `E`、再声明 `L` 时 `F` 另有交来的那一路来源，删掉 `L` 之后还在。
  - 定下的：`E` 交来时照新的条目做它的 activation（第 25 节的例外）。两种先后在删除之前、之后，表里的条目与来源都相同。
    删除本身不变：把表扫两遍，放回留下的来源，不在删除时做 activation。
  - 例：entailment `Ecg: cg G ⟹ cgu G` 与 fact `cmun: comm_monoid (un zm)`；`E` 是 `comm_monoid (un zm)`，`F` 是 `semigroup zs`。
  - 隔着一步补全的同一种情形（从代码读出；原样没有用构建做出来，相邻的两种形状做出来了，见本条末）：`L` 存下一条带 schematic variable 的 `E`，来源只有 `L`；
    后来的一个实例把 `E` 补成 `G`，单独存下，来源只有从 `E` 补出来的那一路；之后用户把 `G` 交给包。
    `G` 不是新的。它的列表里的条在表里只有规则名下存的与这些条补出来的，都随 `L` 走。
    照第 25 节的例外，`G` 交来时照新的条目做 activation，两种先后相同。
    例外若只认"来源全是这两种规则"，这里不做：删掉 `L`，`G` 留着（交来的），它的列表里的条没了；先交 `G`、再声明 `L` 时它们还在。
    用构建做出来的两种相邻的形状（concept B1 2026-12-16，测试 `Late_Trigger`），两种先后在删除之前、之后都相同：
    `Lt` 存下带 schematic variable 的 `E`、一个实例把它补成 `G`、再交 `G`，但那里 `G` 除了补出来的那一路还直接有 `Lt` 这个来源；
    `G`（`comm_monoid zu`）只有补出来的那一路来源，一步的与两步的链都有，但那里 `E` 不带 schematic variable，等式是 concept 的、不是实例的。
  - 没有取的两条路：
    删除时在失去来源 `L` 的各处补做 activation：平时不花时间，但补做用的是删除时的 theory、空的路与新的计数，
    交 fact 与删规则之间另有声明时与另一种先后不相同，还要在遍历里另开一个起点；
    列为例外：删除之后少的东西不印任何消息，把 `E` 再交一次没有用，用户要自己陈述缺的那一条。
  - 仍可随先后变的：上限与循环的边上；31.7 第 14 项；
    那一条另有一个留得住的来源、而这个来源是单独存下的补出来的规则的时候（那时不做，第 25 节、32.4）；
    块的层上，theory 的那一条够强的安全标记只在补出来的那一路上、而所补的条目的安全标记在删除之后变弱的时候（32.7）。
  - 单独存下的补出来的规则之后交来同一条 fact 的那一种，不必有删除，见 32.4。
  【Fable agent 2026-12-16 受作者委托定：向作者报告，作者可推翻】

### 32.9 仍不补的

各有补救：目标照原样交给 `concept_fact`；`use_concept`；`r[of_concept …]`；`r[xOF …]`；把那条 fact 证出来。
下面各条说的是补全不存什么。没存的那一条只在值位置上与表里有的不同时，搜索经值位置仍够得着它，只要 5.10 的比法之一成立
（照字面、selector-normalized form、目标一侧化简后的写法、数字的写法，或两边都含变量而 closing 证得出）；差在结构位置上的照旧够不着。补全为值位置存下的 selector-normalized form 现在还照旧存（5.10 末条）。
- 证明里：contextual part、simp 收进来的本地假设、证明里假设的规则。
  A concept-fact condition that stayed open when such a fact was formed is not among what is missing (section 25a).
- 上限与循环的边上。
- 带用户前提、而规则的前提给不出那些前提的等式。A concept-fact premise of an added rule is not a user premise (33.6).
- 不是 pattern 的出现；只在前提里出现的变量。
- binder 下的出现里的一种（别的 binder 下的出现都补）：等式的左边在一个带 congruence rule 的常量的体里、等式的条件又只在那个集合上成立（文末第 14 项）。
- 右边是变量的等式补出来的规则里，structure term 的头是 schematic 变量的：做出来也不存（表不收这种键；第 29 节的规则只由用户声明）。
  变量落在常量下面的照常存，在那个常量的键下。
- 自己喂自己的等式一步之外。
- 晚声明的普通的 extraction rule（第 28 节的三种情形之一）。
- 只经一条早先的关系 fact 才到得了的（theory 不存关系 fact；文末第 14 项）：
  - 第一条前提是关系的规则晚声明时：早先交来的关系 fact；向前用的规则早先在表里的条目上做出的关系。
  - 不再是缺口：向前作用的规则晚声明时，关系那一路把产物放进表（块的层放进它的 contextual part），晚声明的那一遍走得到它，
    存下的与先声明时相同（`Forward_Half_Test` 的 "wxI after q c6"）。
    【concept B2 的 agent 2026-12-29 在 `contrib/concept` b4a6709 上实测，theory 层与块的层都如此（`concept_B5_docs_2026-12-29/probes_b2/`，第 2 项）】
  - 补救：把 `D t` 陈述出来，在规则之后交给包。
- 这两种规则只给 activation 读的那几条（31.6）：不与等式一起补。
  实例上由记在 owner concept 名下的那一条管；第一条前提里的 view 被由 projection 的定义式读出的等式改写、结构本身上又没有走到过 concept fact 的地方，
  向前的那一半不起作用（31.3 末条），补救是把 `D t` 陈述出来交给包。
- 向前用的规则的第一条前提：不与等式一起补。
  第一条前提里的 view 在走到的 fact 里被等式改写了的地方，规则对不上（第 28 节写明的限制），补救在那里。
- `Context.join_thys` 之后、下一个 theory 开头之前。
- 导入的副本不重判。
- 32.3 不做的组合。
- 加进 selector Simpset 的规则不给条目的变量代值（33.6）：`sfm (sfp {x. x ∈ ?S})` 不从 `Pow_iff` 得到 `sfm (sfp {x. x ⊆ ?B})`，
  目标 `sfm (sfp {x. x ⊆ a})` 从它证不出（concept B1 的 fixture 上量到，各种先后都如此）。
  这个例子在平常的 theory 里现在证得出，靠的不是补全：系统的 simpset 把 `{x. x ∈ ?S}` 写成 `?S`，条目的化简后的样子 `sfm (sfp ?S)` 对得上（5.10）。
  `Selector_Rule_*` 各测试为了仍只看补全，把 `Pow_iff`、`Collect_mem_eq` 与 procedure `Collect_mem` 从 theory 的 simpset 里去掉了，那里照旧证不出。
  前提写成 `sfm (sfp {x. x ∈ Pow ?A})` 的规则：在 `Pow_iff` 加进来之前登记的对得上那条条目，之后登记的对不上，与那条条目何时登记无关
  （concept B1 2026-12-17 三者的六种先后都跑了，测试 `Selector_Rule_Orders`；下面的补救也跑了，证得出）。
  补救：把那个实例陈述出来（`r3[of "Pow A"]`）、声明 `[concept_intro]`；要代值的、关于一个实例的等式写进那个实例的 `rewrites`。
- 同上，在结构位置上：加进来的规则左边是一个结构的 view 时（`group.monoid (gc y) = mc y`），
  系统存在 `?S` 上的规则（major view 的规则、view `q` 的规则、item rule）与用户写在 `?S` 上的规则都不从它得到值。于是：
  - 从 `Q y ⟹ group (gc y)` 证 `Q a ⟹ monoid (mc a)`：规则先加才证得出（activation 那时把挪动过的条存下）；fact 在先就证不出。
    两个 parent 一边有 fact、一边有规则时，合并之后如同 fact 在先。
  - 规则加进来之后才登记的、前提是 `monoid (group.monoid (gc ?y))` 的规则存在 `mc ?y` 上，碰上同一个缺口。
  - 只经自己的 selector-normalized form 才到 major view 的规则的目标，加了规则就丢：`Q a ⟹ monoid (if True then group.monoid (gc a) else x)`。
  - 用户的 `P ?S ⟹ comm_monoid (group.monoid ?S)`：`mc a` 上的目标哪种先后都证不出。
  - 补救：等式写进一个实例的 `rewrites`；或把 `group (gc y) ⟹ monoid (mc y)` 声明成 `[concept_intro]`，要哪个 concept 写哪个；
    或在 fact 之前加规则（只补得上第一种）。
  【Fable agent 2026-12-17 受作者委托定：接受为代价，不加代码；全文 `concept_B2_selector_rule_changes_2026-12-17/fable_decision_3_views.md`；向作者报告，作者可推翻。
  concept B1 同日都跑了：四条（第一条 major view、view `q`、合并各一例）与前两种补救都如所写（测试 `Selector_Rule_Views`）】
- 同上，左边是一个变量的 view 时（`mbase_eq: group.monoid ?K = mbase ?K`，`mbase` 是用户给这个 view 的 projection 起的另一个名字）：
  那条关于 `concept` 的规则不登记（`concept (mbase ?K) ⟹ concept ?K` 的 structure term 是变量，表不按变量存，3.6）；
  attribute 不查这个形状，声明时什么都不印。于是（都跑过，包的快照 34f8984，
  `concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/DB9/run1.log`）：
  - 之后交来的、关于这个 view 的 fact 不再给出下面那个结构的 `concept`：
    `comm_monoid (group.monoid G) ⟹ concept G` 用 `concept_fact` 原来证得出，之后证不出。
    theory 的规则 `Q y ⟹ comm_monoid (group.monoid (gc y))`：在等式之前登记的仍给出 `Q ?x ⟹ concept (gc ?x)`，之后登记的不给。
    带条件的实例（`capg n` 在 `Qg n` 下）：条件 `Qg m` 不再被证出，留作子目标。
  - 这条等式顶掉这个 view 上每个实例的来源：`zg` 声明时 `monoid = zint`，之后 `group.monoid zg` 化成 `mbase zg` 而不是 `zint`
    （simp 先试规则、后试 selector 的 simproc）；`comm_monoid (group.monoid zg) ⟹ comm_monoid zint` 原来证得出，之后证不出。
    等式之前与之后登记的条写法不同。
  - 这个类型的结构上每条 fact 多花约 0.3 到 0.45 毫秒，多存一条（文末第 39 项）。
  - 补救，只对第一条，先声明后声明都行（跑过）：`lemma [concept_extraction]: "concept (mbase K) ⟹ concept K"`。
    对它写 `[concept_intro]` 被拒绝，拒绝的那句话本来就叫用户改写 `[concept_extraction]`。第二条没有试出补救。
  - 换来的：`group G ⟹ monoid (mbase G)` 与 `comm_monoid (group.monoid G) ⟹ comm_monoid (mbase G)` 有这条等式才证得出。
  【作者 2026-12-26 13:01:37 UTC 把较容易的问题各交一个专门的 Fable agent 代定。本项：接受为代价，不改行为、不加代码，声明时不印 warning，
  在 E 区文件 6.6 的建议里写一行；全文 `concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/DB9/REPORT_fable_2026-12-26.md`。
  15:01 UTC 已告诉作者，连同他可能想要的另一种做法（声明时印一条指出补救的 warning）；他可以推翻。】

## 33. 等式的补全

### 33.1 五种等式

- concept 的等式（定义 concept 时定下）：由 projection 的定义式读出的等式；header 的 `where` 映射的 field 的等式。两种由类型层一个函数统一给出（类型层文件）。
- 实例的等式（声明实例时定下）：实例的 source 的等式；selector 在实例上的值；`rewrites` 等式。
- source 的等式对全局的、带参数的、带条件的、nested concept instance 都喂进补全。
- selector 在实例上的值喂进补全：导入那边的对照检查丢的正是"实例上 selector 直接作用在变量上的 field"那种目标（`b0 (wrapc (insert 3 {0..5}))`、`svt (svs 1)`）
  【concept E 2026-12-13 的对照检查；concept B2 2026-12-13 定喂】。
  - 每个 field 在实例 `c ?xs` 上的值是一条等式 `f (c ?xs) = value`（`f` 是这个 field 的 projection），由类型层给出（类型层文件）；值以 pattern 开头的、实例没有定下的 field 不给。
  - 带条件的实例上，每条前面放 `concept (c ?xs)`，与它的 `rewrites` 等式一样作条件；不带条件的实例上不带前提。
    等式本身不要这个前提；放上它，补出来的规则照 32.4 取声明时的判断，实例的条件不会在距离 0 上被提出
    【concept B2 2026-12-13 定，理由同 item rule 计划第 14 节第 8 项被否的那一条】。
  - 补出来的不拆开，与 source 的等式相同；以导入那边重跑对照检查为准。
  - 补全不存的一种（不只是 selector 的值，补全的每一种产物都这样判）：有一条 concept 前提带着结论与条件里都没有的变量（项变量或类型变量）的条目。
    例：带参数的实例上，field 的值没有提到全部参数，`concept (hg.N ?G ?H) ⟹ b0 (wrapc ?H)`。
    - 判断与 3.6 给 `rewrites` 等式登记规则时用的是同一个，同一个函数。
    - 理由：搜索不给这种变量取值（8.1）。它在那条前提的目标里是固定的，手上关于某一个值的 fact 关不掉那个目标，所以这种条目多半只花时间。
      条件里提到的变量不在此列：那条条件从 fact 给它值（8.1），`concept (cz ?n) ⟹ Pc (group.monoid (cz ?n)) ⟹ comm_monoid zm` 照存。
    - 量到的（concept B1 2026-12-18，`concept_B1_forward_half_2026-12-10/depth_t3_2026-12-18/results.md`；
      cslh19，95753fc，每个目标不含 GC 的 CPU 毫秒，中位数）：键下每多一条，一个证不出的目标多 0.083 毫秒（手上没有 fact）到 0.105 毫秒（手上十条 fact）；
      10 条时多 0.83 与 1.05 毫秒，过了事先定的 0.5 毫秒的线；手上正有它的前提要的那条 fact（`concept (hg.N1 Ga X)`）时，目标仍证不出。
    - 丢的（文末第 42 项）：那条前提对每个值都成立时，这种条目原来证得出它的目标。
      不带条件、参数是变量的全局实例就是这样：`sq4 (zq4 ?n) ⟹ tq (wrapq UNIV)` 证 `tq (wrapq (UNIV::int set))`。
      补救：`use_concept`，或把规则在一个值上陈述出来（`use_concept "sq4 (zq4 0)"` 之后又证得出，`Import_Test` 里有这项检查）。
      今天的测试里没有一项问这种目标：concept B1 2026-12-18 在 cslh19 上跑了，十三个 session 改前改后都过，
      323 份输出里不同的只有加了检查的三个 theory（`S4_Selector_Values`、`S4_Rewrites_And_Source`、`Import_Test`）。
    - 不在这一条里的：拆一条留着的条目或登记的规则时得到的这种形状的（`cg ?X ⟹ comm_group (group.sub zG (f ?X))` 拆出 `cg ?X ⟹ group zG`）照旧存；
      那里一条规则只拆出几条，不随实例的个数增多。
      真实的一例：嵌套实例 `group.sub`（`monoid = "monoid.sub (group.monoid 𝒮) H"`）的声明拆出 `group (group.sub ?x ?x1) ⟹ monoid (group.monoid ?x)`，照存；
      它的补全（`group (group.sub (group.sub ?x ?x1) ?x2) ⟹ monoid (monoid.sub (group.monoid ?x) ?x1)`，与在全局实例上的 `group (group.sub zg ?x) ⟹ monoid zm`）不存
      （concept B1 2026-12-18 在 concept E 的 T1a 世界里查的，`concept_B1_forward_half_2026-12-10/t1a_probe_2026-12-18/`：theory 的条目 18 → 15）。
    - 化简后的样子（5.10）照它所出自的那一行判：补全存下的一行，它的化简后的样子也要过这个判断（同一个来源，同样随实例增多）；
      用户登记的规则与拆出来的行，它们的化简后的样子同那一行一样照存，各只一条。
      例：theory 的 simpset 里一条不在 selector Simpset 里的 `[simp]` 规则把值位置上的变量化掉（`svk x A = A`），
      补全存下的一行过了判断，它的化简后的样子却正是这一种，不存。
      【concept B1 的评审 2026-12-18 问（`concept_stays_schematic_review_2026-12-18/ruling.md`）；concept B2 同日定，理由同上一条；向作者报告，作者可推翻】
    【不存与 0.5 毫秒的线：E 起的 Fable 讨论的裁决（`concept_E_import/intro_depth_2026-12-18/ruling.md` 第 3 节 T3），作者可推翻。
    裁决写的是"concept 前提里有结论没有的变量"，并以为手上的 fact 会给这种变量值；concept B1 读代码指出两点之后，
    concept B2 2026-12-18 定：照 3.6 已有的判断（条件里提到的不算），丢的那一种记为代价；向作者报告，作者可推翻。
    已实现：`contrib/concept` d3e33c4（concept B1，作者下令），函数 `leaves_variable_without_value`】

### 33.2 一步

- 一条存着的规则第一次遇到一个声明的等式 `l = r` 时，包在 `l` 出现的地方实例化它、取它的 selector-normalized form（此时读作 `r`），存一次：
  concept 的声明补出来的只存它自己；实例的声明补出来的，用了 `rewrites` 等式的那一步还拆开、做 activation，
  用源等式与 selector 的值的只存（32.4）。搜索不变。
- `l` 的每次出现各用一份等式的拷贝合一；一次作用在同一个声明的任意非空的一组出现上（32.3）。
- 等式自带的条件前提放在前面，用户前提不放；其余照 32.4。
- 自己喂自己的等式（`units (mprod ?A ?B) = gprod (units ?A) (units ?B)`）每条规则只补一步。
- 一步按条目的每个不同的实例各算一次，不按每一组出现各算一次：
  - 出现挨个走，只留到此为止各不相同的步（给条目的变量代的值、放在前面的条件），每一步再用下一个出现去扩；合一不上的不添步；
    不事先丢掉单独合一不上的出现：`Pattern.unify` 查循环时不化简实参，一个出现单独合一不上、在别的出现代过值之后可以合得上
    （条目里有 `f ?A (h (?G ?A))`，左边是 `f ?z ?z`，别的出现先给出 `?A := h c` 与 `?G := λ_. c` 时）；
    扩之前先把这个出现照这一步已代的值化简，所以留下的是哪一组的合一结果不影响它能不能再扩；
    【第二个 Fable agent 的决定原写"自己与它的左边合一不上的出现不进任何一组"；concept B1 读代码指出它会丢今天有的一步，
    concept B2 2026-12-17 照"存下的相同"改】
  - 给条目的变量代同样的值、放在前面的条件也相同的各组是一步，只差 schematic 变量的名字的也算相同；其中有一组要拆开时就拆开；
  - 每一组都算一遍时存下的，这样都存下。与今天的差别只有这些，都接受：
    - 上面那种左边重复一个变量的形状上，可以多存几条（今天 `?G` 已代值而 `?A` 还没有时合不上，先化简就合得上）；多的都是从同样的等式推出来的。
      出现照它们在条目里的次序只走一遍，排在给它代值的那个之前的不回头再试，所以多不多随条目里的次序而定（今天也只走一遍；读出来的）；
    - 只差变量名字的几组里留先走到的那一组，今天留 `Thm.thm_ord` 小的：命题相同，留下的定理里变量的名字、同一个键下只差名字的规则的次序可以不同；
    - 不拆的一组与要拆的一组并成一步时，不拆的那一组不再单独走一遍：只在 `concept_extraction_limit` 边上可以少存几条，
      表里已有的产物"走过的声明"里可以少记这个声明（之后合并时多走一遍，得到的相同）；
    - 已关上的深度记录里，最近一次带进来的变量可以还记着：今天同一条补出来几次，几份记录并成一份时才去掉它们，现在只补出来一次。
      关上的记录不许代值的步，这些变量没有哪一步去读，存下的条目与以后的补全都相同（concept B1 用探针逐条比过：只差这一处）。
    【concept B2 2026-12-18 定，前三条答代码评审的三个问题（`concept_steps_code_review_2026-12-18/ruling.md`），末一条答计时时量到的不同；
    向作者报告，作者可推翻】
  已提交：`contrib/concept` d325747（concept B1，2026-12-18，作者下令）；代码评审的裁定在 `concept_steps_code_review_2026-12-18/ruling.md`。
  上面说的"今天"是它之前的代码：每一组都算一遍（一条有 10 处出现的条目 1023 组）。
  - 核过：全部测试 session 原有的 320 份输出里只有两份多出新检查的行，上面四种不同一种也没有出现在其中。
  - 时间（concept B1，CPU 毫秒不含 GC，8 轮的最小值，之前 → 之后；起量时负载 0.88、2.93、3.99）：
    - 一处出现（常见的）登记一条规则 0.385 → 0.388；两处 1.013 → 1.067、2.738 → 2.867；各轮重叠。
    - 十处给出同一个实例 483.908 → 1.412；十处都合一不上 1.510 → 0.109；值位置上是集合的世界 1110.945 → 739.681（补出来的 2108 → 1056 条）。
    - 多的：各处各自代值、没有可并的：五处 11.237 → 11.952（不重叠），十处 657.515 → 733.068（重叠，差一轮）。
  【第二个 Fable agent 2026-12-17 受作者委托定，全文见 33.6 末尾】

### 33.3 导入退下的部分

- 导入不再给 concept intro rule 做副本，view 处与实例处都由补全做（E 区文件讲导入那边）。
- 导入保留的：`use_concept`（按结论的 selector-normalized form 判，副本放在证明的上下文里），与标了 `[concept_export]` 的规则（每个 import site 都做），
  仍由导入做 concept intro rule 的副本（没有 `import_concept` 命令，instance context 里也不再有 import site，INDEX 2.3）。
  没标 `[concept_export]` 的规则在任何 import site 都不因 `[concept_intro]` 做副本（32.3，T2）。
- 自动导入时，`[concept_export]` 给出有名字的副本，它的 `[concept_intro]` 照写的用：副本的 concept 前提带着结论与条件里都没有的变量时也登记；
  `use_concept` 一样。33.1 的变量检查只是补全的。
  【E 区的决定 A3（Fable，`concept_E_import/own_part_20261226/decision_fable.md`），作者 2026-12-27「按 Fable 的决策来」；`contrib/concept` c6d370d。
  这种规则在搜索里怎样用（只在 concept 前提里的变量从哪里取值）交给了一个 Fable agent（`owner_items_2026-12-26/CP1/`），8.1】
  登记了的副本照登记的规矩拆；与补全补出的同一个命题时两条合并，副本是表里自己的规则，胜。
- 导入退下之后，补出来的规则的第一条前提是 view 上的 fact（`group (GA ?h)`），不是 view 所在的那个结构上的 fact（`group_hom ?h`）：搜索多一步。
- theory 层用户写的 `[concept_intro]` 规则照旧进 intro table（locale 的 interpretation 也照旧登记它）；
  其中只有一条 concept 前提、形状合适的，另成为 concept 的表里的 note，只在导入保留的地方做副本（E 区文件）。

### 33.4 `through_body` 标记

- 意思：这条规则经过了一个 nested concept instance。
  标了 `[concept_export]` 的规则，在是 import site 的 nested concept instance 处，导入做的副本是表里自己的规则，
  补全把它带到这个实例所在的 concept 的 view 与实例上；它不再多走一步进别的 nested concept instance。
  所以这种规则走到的深度与工具的规则在导入里走到的相同：concept 的等式，至多一个 nested concept instance，concept 的等式，至多一个全局实例。
  别的 concept intro rule 只由补全走：concept 的等式，至多一个实例（nested 的或全局的，32.3）。
- 标记就是导入的 note 上已有的那一个；导入给 nested concept instance 处的副本加上，随规则存下；补出来的规则与向前的产物继承它。
  它的值按做副本的那一处定：在 nested concept instance 处做的副本带标记，即使它所出自的那条 note 不带。
- 带 `through_body` 标记的规则不与 nested concept instance 的声明一起补，代值的一步与照现在的样子改写的一步都不走；concept 的等式、全局实例的等式、向前作用的规则照走。
- 用 nested concept instance 的声明补出来的规则也带上标记。同一个命题的两条合并时，不带 `through_body` 标记的胜。
- 一个实例是不是 nested concept instance，补全、导入与 `concept_instance` 用同一个判断（一个函数）。

### 33.5 文字

- 多余的 `rewrites` 等式（两边化简后相同）印 `The rewriting "…"⌂ is redundant and thus ignored`。
- `rewrites` 等式照整个左边来判（规则在 C 区文件 8.2，文字在 16.7），哪个实例声明的都一样：
  - 左边是变量上的 major chain 的 view（变量是参数、`\<S>`、等式自己的变量，或头上是变量的项）：报错，两种模式一样；读等式时查一次，证完之后在 attribute 留下的等式上再查一次。
  - 左边照存下的样子用有界的 selector Simpset 化成 selector-normalized form（不带这个实例自己的 `rewrites`，带它自己的 source）：
    与右边的 selector-normalized form 相同是多余的（上一条的 warning）；被类型层给的等式在头上改写成别的项是冲突，报错，两种模式一样；其余照收。
    类型层给的等式是 selector simproc 给的四种：实例的 source 的等式、由 projection 的定义式读出的等式、header 的 `where` 映射的 field 的等式、selector 在实例上的值。
    别的 `rewrites` 等式在头上把左边改写成另一个项的也照收，两条都留着；改写成同一个项的按多余算。
  - 左边是实例自己的 structure term 外面套着 major chain 上的 projection 的等式不再另有限制（原先在声明时报错，撤掉了）。
  - 照收的、左边的头上是 major chain 上的 projection 的等式登记一条关于 `concept` 的规则（3.6 末条）。
  - 【Fable agent 2026-12-15 受作者委托定（同一份 DECISIONS.md 第 2、3、4 问）；两段文字作者 06:02:22 与 06:10:47 UTC 批准。
    冲突管到类型层给的每一种等式（各分量的值在内）是后来一个 Fable agent 定的，作者准许写进文档。
    都已实现：`contrib/concept` 398871d（变量上的 view 报错）、4eb386e（照整个左边判，撤掉旧的报错）。】

### 33.6 用 `[concept_import_simp]` 增删的 selector 规则

- 起因：`[concept_import_simp]` 直接增删 selector Simpset 的规则（E 区文件 6.6，作者 2026-12-17 定）。表里的规则是登记时照当时的 selector Simpset 化成 selector-normalized form 存下的，
  之后增删，目标照新的化，两边可能对不上。concept B1 用构建做出来：加一条 `Pow_iff` 让一个原先只经 selector-normalized form 证出的目标证不出；
  规则 r1 在加之前登记、以它为前提的 r2 在加之后登记，丢一个目标（材料在 `concept_B1_forward_half_2026-12-10/selector_rule_changes_2026-12-17/`）。
- 加：补全跟，只走不代值的那一步。一条加进来的规则是它自己的一个声明，按规则的命题起名，两个 theory 声明同一条只记一个。
  喂的是 simplifier 把这条定理做成的改写规则（所以不是等式的也收，`?x ∈ UNIV` 喂成 `(?x ∈ UNIV) ≡ True`）。
  - 哪一步：某个左边在一条条目的结论的 structure term 里、照条目现在的样子就对得上时（32.3 里不代值的那一步），这条条目重新化成 selector-normalized form；
    结论变了、头又不是 schematic 变量的，在旧的旁边存一次。
  - 它不给条目的任何变量代值，项与类型都不代，所以一条条目从一条加进来的规则至多得一条补出来的。
  - 什么时候：规则声明的那一刻，与 parent 在这条规则上不同的 theory 的开头；规则之后登记的条目本来就照它化成 selector-normalized form。
  - 补出来的只存自己、不拆，与 concept 的声明补出来的同一种存法（32.4）：照登记规则时那样补强，碰得上的向前作用的规则照用，
    也与记录里别的声明的等式一起补全；这样它与在这条规则之后才登记的同一条条目得到的相同，不随先后变。
    The premises of the rule that are no concept facts count as user premises and are not put in front;
    its concept-fact premises are conditions and are put in front, as that of a `rewrites` equation is (32.4).
    块的层上只进那一层的 selector Simpset，上下文部分不补（32.7）。
  - A rule with concept-fact premises is recorded also as a declaration of equations of its own: its rewrite rules that have such premises, these first, as conditions.
    Completion takes this declaration at its three moments (32.1), so the rule and an entry may come in either order, and a merge completes as for every declaration.
    Only the step that gives the entry's variables no values; what it stores is stored alone.
    Deleting the rule takes the record away; what was stored stays, as below.
    【F-A2: a Fable agent 2027-01-02 by the owner's delegation (「你全部交给 Fable agent 自决好了。」), `concept_reasoner_next/order_f1r/fa2/decide2/DECISIONS_fable_2027-01-02.md`;
    widened from `concept _` to every concept fact by the owner 2027-01-02 「可以，三处都按任意 concept fact 条件放宽」; cost signed by the owner the same day (section 39)】
  - 左边的头上是 major chain 上的 projection 的（`V u = r`），同一次调用里还给 theory 的表登记那条关于 `concept` 的规则，照 3.6 末条，不登记的几种也同
    （`u` 是变量时就不登记；后果与补救见 32.9 的末条）；
    5.1 的不变式靠"放进 selector Simpset 与登记规则是同一次调用"，所以进 selector Simpset 的每一条等式都要。删这条规则时它留着，与存下的别的一样。
    它只保住 `concept u`；major view 的规则、view `q` 的规则与 item rule 不从加进来的规则得到值（32.9）。所以关于一个结构的 view 的等式应当写进一个实例的 `rewrites`。
    以后有库用这个 attribute 声明这样的等式时再补，做法是：左边的类型是 concept 类型的规则记成一条等式的声明，代值，像实例的等式那样关上，只存自己。
    【concept B2 2026-12-17 定：第一个决定的 3.2 本来就有，第二个没有改它，上面漏写了；向作者报告，作者可推翻】
  - 补出来的条目的"走过的声明"里不记加进来的规则（32.3 的记录只管代值的步，它不走那一步）。
  - 记录按命题认，从 selector Simpset 里删是按改写规则认的：用另一个写法、做成同一条改写规则的定理去删，规则删掉了、记录留着；
    之后合并把这条规则带回来时不再跟，把规则再加一次就跟上。少见，不为它做什么。
  - 为什么不走代值的那一步：加一条规则改的是条目怎样化成 selector-normalized form，补的就是这个。它在副本、obligation、`of_concept` 里起的也只是这个作用，固定规则也是这样；
    作者定的是「效果是直接添加/删除 the selector simpset」；要代值的、关于一个实例的等式另有地方，是实例的 `rewrites`。
    代值的那一步量过（下文值位置上是集合的世界）：`Pow_iff` 多出的 1056 条里 1054 条是它补的，其中 1023 条出自一条有 10 处的条目。
  - 这样丢的在 32.9。
  【量过之后由第二个 Fable agent 2026-12-17 受作者委托定，取代第一个决定里"是第六种等式…在补全的三个时刻补"的那一句；
  全文 `concept_B2_selector_rule_changes_2026-12-17/fable_decision_2_sets.md`；向作者报告，作者可推翻】
- 删：不跟。存下的都留着，只把这条规则从 selector Simpset 拿掉；用户规则的声明记录也拿掉。补全只加不减，要跟就得把条目重做，而条目不留化成 selector-normalized form 之前的定理。
  固定规则与实例的 `rewrites` 等式被删时同样不跟；实例的声明记录、它补出来的、它登记的关于 `concept` 的规则都留着。把规则再加回来就照"加"跟上。
- 两个 parent 合并：selector Simpset 取并集，一边删掉的规则在另一边还有时会回来。用户的规则回来时照"加"跟（没有记录的那一边是 pending）；
  固定规则与实例的等式回来时不跟，补救是在合并的那个 theory 里用 `[concept_import_simp]` 再声明它。
- 不管的：
  - 左边的头不是常量的规则从不补，还让 selector Simpset 的每个快速检查都放行；
  - A rule with a premise that is no concept fact completes only where the premises of the entry give that premise (32.9);
  - 只有一条前提被改写的条目不另存：那条前提深一层；手上有新 selector-normalized form 的 fact 时多 2 个目标（3 个对 1 个），这条前提本来就要当目标证时多 1 个（3 个对 2 个）
    （concept B1 2026-12-17 数的，测试 `Selector_Rule_Orders`）；
  - 导入的副本不重做（E 区文件 8.5）。
- 删了之后用户碰到的三种（例子逐行写在决定的全文第 4.2 节）：
  - 照左边写的目标够不着规则在时登记的条目（条目存的是右边的写法）；
  - 规则在时登记的规则，它的前提存的是那时的 selector-normalized form，够不着删之后登记的 fact；
  - 实例的 `rewrites` 等式被删而仍是用户的 simp 规则时，`simp` 把目标写成右边，之后登记的条目留着左边。
  补救：再加回来；用户自己的规则重新声明 `[concept_intro]`；照存下的写法写目标；最后一种把等式也从用户的 simpset 里删掉。删的时候不印 warning。
- 加进来的规则右边是一个裸的结构变量时，条目的 selector-normalized form 会成为关于任意结构的规则：补全不存这样的，之后 `[concept_intro]` 这样的规则照现有的句子拒绝。不加新机制。
  导入做的副本走的是另一条路，不经那个检查：selector-normalized form 的头成了变量的那一行键是 `?`，进表时被丢掉，不存、不补、不出消息
  （concept B1 2026-12-17 读代码，`C_two_readings.md`；没有追它被拆开时存下什么）。
- 删实例的 `rewrites` 等式写 `declare x.rewrites [concept_import_simp del]`：删是按命题找的，`x.rewrites` 存的正是加进去的那几条，所以找得到；
  照用户原来写的样子重述一遍的等式找不到。块开着时各层的 selector Simpset 里还留着它，删只作用在 theory 上，到块关上为止（同一份读法）。
- 量到的（concept B1 2026-12-17，十一个世界，不含 GC 的 CPU 毫秒，4 轮取最小，负载 1.2 到 3.6；基准是规则只加进 selector Simpset、不喂）：
  声明碰不到条目时 0.02–0.10 → 0.04–0.12，碰到 1 到 8 条时 0.02–0.09 → 0.2–2.0；之后被这条记录补一步的登记 0.32–0.49 → 0.55–0.84；合并的 theory 开头不变；表多 0 到 2 条。
  这是决定之前、还走代值的那一步时的数。照决定做出来之后重量了（`E_feed_results.md`，33 行，起跑时 1 分钟负载 0.86，最小值）：
  声明碰不到条目时 0.013–0.028 → 0.072–0.134 毫秒，有 1 到 3 条照现在的样子对得上时到 0.15–1.19 毫秒；
  之后的登记与合并的 theory 开头分不出（登记 33 行里 1 行各轮不重叠，至多多 0.052 毫秒；开头 22–29 毫秒，3 行不重叠，差 −0.8 到 1.9 毫秒）；
  表不变，只有 HOL-Analysis 那一行多 2 条。丢目标的那个 fixture（G4）：加之前证得出，只加不跟证不出，跟了证得出。
- 值位置上是集合的世界也量了（concept B1 2026-12-17，同一目录的 `D_sets_results.md`；单线程，4 轮，不含 GC 的 CPU 毫秒，最小 / 中位数，负载约 4 到 2.4；
  基准同上：规则只加进 selector Simpset、不喂）。世界有 306 条条目：300 条各有 1 处 `∈`；另 6 条各有 5 处或 10 处，
  分三种：`Pow_iff` 不代值就对得上的、要给变量代值（`?Sk := Pow ?B`）才对得上的、对不上的。
  - 声明 `Pow_iff`：0.021 / 0.028 → 1225.2 / 1343.8 毫秒，表从 306 条到 1362 条。走了 3462 组出现（300×1 + 3×31 + 3×1023），一条有 10 处的条目走 1023 组：
    要代值的那一条补出 1023 条（每一种取法各一条）；不代值的那一条 1023 次补出来的是同一个 selector-normalized form（多 1 条）；对不上的那一条 1023 组照样走一遍，什么也补不出。
  - 左边是 `x ∈ carrier G` 的一条造出来的规则（300 条都对得上）：0.022 / 0.023 → 705.8 / 708.7 毫秒，表多 1354 条（300 条各多 1 条，其余同上）。
  - 之后登记一条有 1 处的条目：0.898 → 0.953 毫秒，喂与不喂都多 1 条；有 5 处要代值的：0.875 → 17.790 毫秒，多 32 条（不喂时 1 条）。
  - 这 1.2 秒在 300 条只有 1 处的条目与那几条 10 处的之间怎样分，没有量。
  - 定了（上面"加"那一条）：这些数字是代值的那一步与按组走的走法的，加进来的规则不再走那一步。
    做出来之后重量了（同一目录的 `E_feed_results.md`，b7281d2 加这一步的副本；量法同上，数字都是最小值，起跑时 1 分钟负载 1.75）：
    声明 `Pow_iff` 0.019 → 1.840 毫秒，表多 2 条；造出来的那条 0.021 → 47.440 毫秒，表多 300 条（每条约 0.16 毫秒）；
    之后登记有 1 处的条目 0.580 → 0.581 与 0.634 → 0.657 毫秒，有 5 处的 0.572 → 0.538 与 0.518 → 0.531 毫秒，跟与不跟都各多 1 条。
- skeleton matching 采用之后（方向作者 2026-12-17 已定，`CONCEPT_SKELETON_MATCHING_PLAN.md` 11.4，第 2 种比法照留；还没有进 `contrib/concept`）：
  第一段的第 2 种比法在匹配时用当时的 selector Simpset 化条目的值，值位置上"加"之后对不上的那些由搜索自己够到，
  "加"仍照上面跟（结构位置上的改写与照字面读表的各处要它）；"删"的三种缩到结构位置上。各种变体的影响在决定的全文第 7 节。
  代值的那一步本来会存下的，skeleton matching 够不着（32.9）。
  skeleton matching 进来之后，补出来的、与原来的条目只在值位置上不同的 selector-normalized form 是经值位置那一步里多出的一个候选；这种 selector-normalized form 还存不存，是那份计划第 3 节的事。
  两个改动谁先进都不改上面的决定；这一步先进了（9caafed）。
- 固定规则不记成声明：selector Simpset 的规则，固定的与加进来的，都不代值，记了也没有可补的。合并时回来的固定规则照上面"两个 parent 合并"那一条。
【一个 Fable agent 2026-12-17 受作者委托定；全文 `concept_B2_selector_rule_changes_2026-12-17/fable_decision.md`；接受的代价向作者报告，作者可推翻。
量过值位置上是集合的世界之后，"加"那一条、固定规则那一条与 33.2 末条由第二个 Fable agent 同日定（同一目录的 `fable_decision_2_sets.md`）。
已提交：attribute 改成写 selector Simpset 在 `contrib/concept` bed3fe2，补全的这一步在 9caafed（concept B1，2026-12-17，作者下令），
连同六个新的测试 theory（`Selector_Rule_World`、`_Orders`、`_Shapes`、`_Views`、`_Delete`、`_Merge`，153 项检查）。
代码评审的裁定在 `concept_feed_code_review_2026-12-17/ruling.md`】

## 34. 被上限拦下的工作

- theory 层声明里被 `concept_extraction_limit` 拦下的工作存进 theory、记在它的规则名下（13.3）；
  后来的 fact 或声明碰到这条规则（第 25 节"碰到"）时，从记下的断点用自己的计数接着做，不加条件。
- 撞上限的 warning 只在遍历真的到了上限的新地方时印；同一步、同一条命题的两份存下的工作算一份；
  `[concept_intro del]` 把真的离开 theory 的规则的名字从存下的工作里拿掉；接着做的循环可以多转一圈。
  - 有一处不是新地方也印：一条 fact 碰到早先被拦下的工作、而接不下去时（它的计数已经满了，或那一步按大小被拒），这条 fact 也算到了上限，
    它交来的那一处再印一行，被拦下的仍是先前印过的那一步。不另区分这两种"到了上限"：这条 fact 的拆解确实没有做完，说一声不算错；
    要分就得在"到了上限"之外再记一样东西。concept B1 2026-12-17 在上限为 1 时用构建做出来。
    【concept B2 2026-12-17 定：接受；向作者报告，作者可推翻】
    - 原先写的"只在计数恰好用完时出现"不对：计数没到上限、按大小被拒时也出现（上限 1 到 3 下跑到过）。
    - 早先被拦下的工作是在这条 fact 自己身上被拦下的时，不再出现：那份工作不论上限都接着做（13.2、13.3；`contrib/concept` 8c91517）。
    - 仍然出现的：这条 fact 碰到的是它下面的工作（记在它的条目名下、键不是它自己的）；
      经任何一条路走到同一条带前提的条的后来的 fact；关系那一路的产物交来时（小上限下通常就是这种）。
    - 第一阶段的 fact 现在碰到它的每个条目（第 25 节），所以这一行也可以落在一个没有上一级的节点上
      （一条 activation 结果的后续工作之下，或一份接着做的工作之下的节点），与原先在表里已有的条目上一样。
- trace 的两组文字在 15.4。
- 【待定】activation list 那一阶段被拦下的工作怎样存、怎样接着做（13.3）。

## 35. 删除与局部上下文

- `del` 与 `simp del` 一样，只在 theory 层；`add` 是同义词。
- `[concept_extraction del]` 删命题相同的规则；与仍有它的 theory 合并时规则回来；规则已经存下的结果不收回，
  普通的 extraction rule 与向前用的规则都一样。
  向前用的规则的产物，在一次遍历里做出的与经补全做出的，都是拆的结果，都留着（32.8）。
- `[concept_intro del]` 精确删：一条规则留着当且仅当还有别的来源放它（来源：声明、补全、拆的结果）；按陈述的命题找规则；它补出来的一起删（32.8）。
- introduction rule about an arbitrary structure 与 user-registered entailment 的删除见 31.6。
- item rule、parent rule、view `q` 的规则、跨 major chain 的 view 的 header 假设的规则、`C.q.concept` 不是用户登记的，删不掉。
- 删一条没有声明的规则印 warning：`Not a declared concept_extraction rule:` 或 `Not a declared concept_intro rule:`（定理印在下一行）。
- 用户在证明里直接写删除报错：`Cannot delete a concept_extraction rule inside a proof context` 或 `Cannot delete a concept_intro rule inside a proof context`。
- 证明里经 `interpret` 或 bundle（`include b`、`including b`）带进来的：`[concept_intro]` 的添加与 `[extract_concepts]` 照常登记；
  只在 theory 里生效的不生效，每条存着的声明印一条 warning（D 区文件 11.5）。
- 局部上下文里不能生效的登记，哪里报错、哪里印 warning、哪里不出声，照 D 区文件的判据；印 warning 时用下面这几句：
  - `A concept_intro rule⌂ cannot be added to a local context; it takes effect only in the theory and in proofs`
  - `A concept_extraction rule⌂ cannot be added to a local context; it takes effect only in the theory`
  - `A concept_intro rule⌂ cannot be deleted in a local context; the deletion takes effect only in the theory`
  - `A concept_extraction rule⌂ cannot be deleted in a local context; the deletion takes effect only in the theory`
  - `An extract_concepts fact⌂ cannot be added to a local context; it takes effect only in the theory and in proofs`
  - `concept_import_simp` 用 `concept_extraction` 那两句的句式，名字换成 `concept_import_simp`。
- 哪些地方算"作用到了局部上下文"、由 Pure 的哪个通用的机制判，在 D 区文件。证明里的 `interpret` 印 warning。
- locale 或 class 的假设上写的、只在 theory 里生效的登记（D 区文件那一组）印 warning、不报错；lemma 的假设与 `context … assumes`、`context … notes` 上写的报错。

## 36. simp 的本地假设

- simp 在化简中收作本地假设的前提，经 11.2 的 mksimps handler 拆，拆出的规则带着那条前提的 mask 进 intro table 的 contextual part，
  只在 simplifier 还许用那条前提时可用；本节说这些规则怎样存、怎样用。
- 同一个命题在 contextual part 里只占一项：要么是一个不带 mask 的定理，要么是每条前提一个、带那条前提的 mask 的定理；
  任一个 mask 成立就可用，交出当前在的那条前提的定理；一个安全标记，取最强的；一条前提在处理它自己的部分时算在；mask 从不比较。
- 一次 simp 调用里，后一条前提不接着做前一条前提下被拦下的工作；带前提的本地假设也拆。
- mksimps handler 在三处：用户的 simp、auto、clarsimp 用前提的 mask 拆；关条件时把 solver 假设的前提固定、拆；包算 selector-normalized form 的地方只把前提告诉搜索（11.1、11.2）。
- simp 前提的缓存：11.4。
- simp 规则进 simpset 之前先化成下层的写法；证明里带假设的 fact 走不走这一支，等它的测试（类型层文件）。

## 37. 缓存

### 37.1 concept fact 的纯缓存

- 目的：并行时结果稳定。一次搜索的结果与代价不随别的并行任务谁先跑到而变，搜索与重放因此一致
  【作者 2026-12-28（concept B1 转述）：「真正的目的是为了并行稳定」】。
  办法是这条性质：有没有缓存，每次搜索的结果与代价都一样。所以所有并行的任务可以共用一份缓存。
  一次搜索之内一批前提化简之后的结果（37.2）不破坏这条性质：它只活在那一次搜索里，用它的关条件付的是造它时记下的步数与目标数。
- 原则：在并行稳定的前提下，缓存只要有益就可以尽可能地强【作者 2026-12-28（concept B1 转述）：「原则：在并行稳定的前提下，缓存只要是有益的就可以尽可能地强」】。
- 每次搜索（最外层的与嵌套的）连同结果与代价（simp 步数、目标数）记下；之后一次在它的位置上会做完全相同工作的搜索，拿到记下的结果、付记下的代价。
- 接口：`with_concept_cache: (Proof.context -> 'a -> 'b * Proof.context) -> Proof.context -> 'a -> 'b * Proof.context` 在上下文里放一份新的空缓存；
  退出时把槽恢复原样；嵌套时里面那次总是新的一份，退出后外面那份回来。
- `with_concept_cache`、`without_concept_cache`、`tactic_entry`、`simp_entry` 经钩子 `Concept.Cache_Slot` 操作缓存的槽，都在 concept 给 Pure 的补丁里；
  没有 theory Concept 时钩子是空的，它们不改上下文。包外的调用方经 dynamic dispatcher 用缓存：
  `Pure/concept_export.ML` 提供 `Concept.fresh_cache`，auto_sledgehammer 用 `optional_feature` 读它（`Auto_Sledgehammer.thy`）。
- 范围：一份缓存至多活一次 tactic 调用，出口处丢掉；两次包起来的调用不共用。auto_sledgehammer 的分支、检查与重放见下面的“调用方”。
- 前提条件：缓存活着时上下文一层的东西不变：上下文的假设、intro table 的 contextual part、条目与它的化简后的样子的对应（5.10）、查找表、theory 的数据（含 user-registered entailment、activation list、item rule）、
  消条件里 simp 与 solver 读的、concept 之外的选项，以及 simpset 之外的四样登记（登记的关系、`[sym]` 规则、`[trans]` 规则、`[cong entailment]` 规则；simp 在用到关系的对称、传递规则处才从上下文取）。它们不进键，违反的风险由用户承担。
- simplifier 运行中假设的前提留在键里。
- 单位是一整次搜索：最外层与嵌套的用同一份缓存、同一套规矩；搜索里的子目标不记也不查；内核自己那张已解出的目标的表照留。
  单个关条件的结果不记进缓存。（以后若在能开的最大范围下数出"搜索取不到、关条件却取得到"的次数值得，再做；那时只在真正关条件的地方查，不在匹配规则时查。）
- 开缓存的四处：
  - `with_concept_cache`：总是新的一份；
  - simp 的入口：已有就用，没有就每次 simp 调用一份；
  - 最外层搜索的入口：已有就用，没有就开；
  - 一次 tactic 调用的入口：没有才开，不记 simpset；clarsimp、auto、force、fastforce、slowsimp、bestsimp 六个入口与 `concept_fact` 的方法、attribute（子目标没有前提时）用它。
- 一份缓存由所有任务共用；给 selector Simpset 与 solver 的上下文带着它，嵌套的搜索用同一份。
- 谁在一次 tactic 调用里改了上下文的假设、fact 或选项，谁在改的地方开新的一份或把缓存拿掉。
  - 包在四处拿掉：假设一条前提的那一处（拆与只登记两支）；`concept_fact` 证一个带前提的子目标时，方法与 attribute 各一处；带前提的 fact 化成 selector-normalized form 时转换结论的那一处。
    没有前提时这几处不拿。
  - `Concept_Fact.covering`（给 TAT 问上下文的规则盖不盖得住一条引理）在给出引理的前提之前把缓存拿掉，有没有前提都拿；它的搜索在最外层的入口开新的一份。
  - Sledgehammer 的 trigger（7.5）每次调用先把缓存拿掉，再假设目标的前提，然后经 tactic 调用的入口开一份，这次调用的候选共用它。
    候选只用到一部分前提时，重放的搜索在只假设那部分前提的上下文里另开一份。
  - 证明上下文里 attribute `concept_intro` 与 `extract_concepts` 把缓存拿掉（不放回）。
  - 改 concept 选项的 attribute 无害：值在键里；改别的选项（Isabelle 自己的、别的工具的，如 `[[simp_depth_limit = n]]`）的 attribute 拿不掉缓存，
    归前提条件。只有先打开缓存、再求值用户文字的调用方才碰得到（Isar 的 method 在打开缓存之前就求值自己的 fact 清单）：
    现在是 auto_sledgehammer 对它自己的 fact 清单里的选项 attribute；改法在它那一侧（文末第 20 项）。
  - 只改规则的 attribute（`of`、`OF`、`THEN`）无害；`simp` 与 `cong` 由键的第 6 项盖住。
- 键（七项）：
  1. 这次搜索许的最大的生效距离（不是 `concept_fact_max_search_distance`）与"必须不留条件"，以及这次搜索与它的工作（关条件、selector Simpset 的运行、
     mksimps handler）读的 concept 选项的值；实现时照代码里搜索的各条路上读的选项定出这一组。今天是 `concept_fact_max_search_distance`、
     `concept_fact_max_solution_number`、`concept_fact_goal_limit`、`concept_fact_condition_solver_goal_limit`、`concept_fact_instantiate_rule_variables`、
     `concept_fact_condition_solver_step_limit`（`closing_rewrite` 直接读它）、`concept_selector_simp_step_limit`、
     `concept_extraction_limit_in_nested`、`concept_fact_solver_in_simp`；
     `concept_fact_max_leaps` 的值已在这一项里，关条件的步数上限另在第 4 项（closing 里的那个），
     `concept_making_form` 与 `concept_goal_from_simp` 是内部选项，每次搜索在入口处各自读它们的值，放在第 7 项。
     不在键里：
     - `concept_major_view_coercions`：只在声明 concept 时读。
     - `concept_strict_mode`：只在声明时的检查里读（extraction rule；concept 的假设与实例的 rewrites 里的合取；遮住已有 fact 的定理名）。
     - `auto_concept_extraction`：fact 进上下文时读，在两次调用之间。
     - `concept_extraction_limit`：只在 fact 进上下文处与 theory 层的声明处读；搜索里的拆解读 `concept_extraction_limit_in_nested`（host 前提用固定的 50）。
     - `show_concepts`、`concept_view_step`、`concept_notation_folding`：只在读、印 term 时读；搜索不读 term，只在 trace 下印，而 trace 关掉缓存。
     - trace 类选项。
     - 只给测试用、没有 attribute、只能由 ML 设的 `concept_fact_cache`。
     - `concept_pattern_values` 只在声明实例时比较字段的值（`define_instance`）里设为真，那里没有表跨过它的变化：那次比较里的每次 simp 调用、每次最外层搜索各开各的表。
  2. 目标的 β-η 范式（cd413f6），按 `aconv` 比；可以有 schematic 变量；不推广，不取 selector-normalized form；前提仍照写的样子比（第 3 项）；
  3. 入口处三个前提列表，按有序的列表比：包自己记的前提、simplifier 的前提（连同它的分批记录，见下面"四件事"的第四件）、simplifier 假设的前提；
  4. 这次调用的 closing：solver 按 `Simplifier.eq_solver` 比，步数上限按值比；
  5. 这次调用的 simpset 的前提，作为列表，连同它的分批记录；
  6. 用户的 simp 调用入口处的 simpset，按 `pointer_eq` 比：simp 的每个入口都记，最先记下的留着
     （Pure 里是 `generic_simp_tac`、`simp_thm`/`simp_cterm`、`asm_full_simp_premises`；包里是 `simp_end_tac`、selector Simpset 的 subgoaler）；
     最外层搜索在任何 simp 调用之外开始时也填；
     selector Simpset 的运行不在任何 simp 调用与搜索里时，换上 selector Simpset 之前填被换下的那一份；
     有这一项，simpset 里的 simp 规则不需要前提条件，一份缓存可以管很大的范围；
  7. 进来时是不是正在算 selector-normalized form、这次搜索的顶层目标是不是 simp 交来的（5.10：是则不再化简这个目标一侧值位置上的实参），以及上下文里处理过的前提的列表（按处理先后）。
     每项是带假设的命题、处理方式（拆、只登记、并入）与处理时 simplifier 的前提（连同它的分批记录）；
     handler 在一次搜索的工作中起了搜索时，这一项取一个新的序号，于是与别的项都不相等，这种搜索只是不命中。
  - 第 4、5 项由最外层搜索算一次。
- 前提要相等，不只是包含：少前提下证出的不在多前提处重用。
- 记录：返回的结果原样（成功、带条件、没有解、被停下的最外层结果）；一个 simp 步数；一个目标数（含被拒的目标）；起点与搜索到达的最大深度；
  碰没碰过带条件的步（碰过则记它开始处的距离）；碰过的 selector-normalized form 的集合；
  最后数目标时所在的那条路（这次搜索连同它嵌套的搜索最后一次数目标时，从顶层到那个目标一路上的规则；5.8 的 warning 从这条路列可能循环的规则）。
  后四项由搜索与它的嵌套搜索向外累积。
- 记不记：
  - 搜索碰过的 selector-normalized form 里有正被外层在解的，不记；
  - 深度放不下的仍记，带起点，只在同一起点取；
  - 防递归的比较（5.2；已定，还没有实现）："记不记"第一条与下面"取"里的"正被外层在解"改照 5.2 的"至少一样一般"判，同搜索里告诉目标时用同一个比较，
    缓存才仍是纯的；为此一次搜索的账里每个 selector-normalized form 连同它被告诉处成立的假设一起记。键多一项：它的项里哪些变量是用户的
    （否则在一个变量是调用里面固定的地方做的记录，会给到同名变量是用户的变量的地方）。
  - 嵌套的上限（5.7）照深度的这条规矩办：记录里记着这次搜索外面套着几次搜索、它里面最深的搜索又多套了几层；
    取用处套得下时给，当初套不下的只在外面套着同样多次搜索的地方给。`concept_fact_max_nesting_depth` 的值进键的第 1 项。
  - 不记：以异常结束的；有打开的步数计数超了上限的；`concept_fact_trace` 或 `concept_extraction_trace` 开着时（也不查）；
  - 被停下的最外层搜索记下，只给最外层搜索取。
- 取：取第一条键相等、过四项检查的记录：碰过的 selector-normalized form 都没有正被外层在解，并且深度放得下；距离对得上（碰过带条件的步时）；目标数付得起（只对嵌套的）；步数付得起。
  命中时收目标数（只对嵌套的）与步数、并入平移过的账、返回带新下标的结果；过不了检查就真搜。
  嵌套的搜索命中时，还把这次调用"最后数目标时所在的那条路"设成记下的那条路、后面接上取用处开始时的那条（最外层的取用处不设）；
  它定目标数上限的 warning 里点哪些规则可能在循环。
- 搜索进门先做两件不搜索的事（目标不是 concept fact 时照答；导入问"要不要起搜索"的计数开着时加一并退出），再定键、查缓存；正常返回时记下。
  带着那个计数的上下文从不查也不记。
- 步数由搜索在自己的上下文上开的计数量，只在真搜时开；有自己步数上限的关条件只算在自己新开的计数上，没有上限的算在它运行处每个打开的计数上；
  命中时先问够不够再收；计数的上下文上不 fork。
- 推导里惰性的规则值，搜索不强制；记录不存造好的定理，调用方每次从推导重造。
- "同样的结果"指同一个值、每个打开的计数上同样的代价。
  例外：只用一次的规则（auto_sledgehammer 的 fastforce 分支与 Minilang 的 agent 化简）；外面的工具从上下文的名字表里取的名字；时间。
  一般的带状态的 simproc、运行中换规则再调 simp 的工具也是例外（第 16 节第 8 项）。
  不是例外：参数名、留下的 schematic 变量的下标（命中时重编号）、规则的次序。
- 命中时，不属于目标的 schematic 变量与类型变量取新下标；目标自己的变量不动。
- 为了"同样的工作"，搜索守住四件事：
  - 参数名：每次搜索一张单调的名字表，从键里各项的自由名字开始；打开前提时取一个专用的内部名字的变体；规则的约束变量名留着，所以给用户看的条件与定理保留规则的名字。
  - 固定的 schematic 变量用 Pure 的约束计数命名，类型变量用包自己的计数；计数不是键的 field，但它们给固定变量起的名字在键的目标与前提里，
    所以只差这些名字的目标不共用记录（38.1 第 6 步）。用户看得到的：固定的变量排在所有常量与名字之前。
  - 关条件用的 simpset 的两个 solver 列表取自记下的入口 simpset，不取搜索运行处的；每次关条件重造 solver。
  - simplifier 的前提列表照原版的次序：最新的一批在前，一批之内照给的次序；所以 HOL 的 solver、lin_arith 与 simproc 看到的与没有补丁的 Isabelle 相同。
    simpset 在前提列表旁边记着分批：每批一条，最新的在前，记这批有几条、那次调用放没放进它们的改写规则；各批的条数加起来是列表的长度。
    键里每个前提列表都连同这份记录比；列表、记录与第 6 项的入口 simpset 一起定下前提给了哪些规则、放进的先后。
    这比原先把每批倒过来放的键细，只会把命中变成不命中；也分得开带着规则来的前提与同一命题不带规则放进来的。
    【原先倒过来放使 HOL-Analysis 的 `has_integral_combine` 证不出；作者 2026-12-27「同意」改回；concept 的树 34a462e，`contrib/concept` 45f662f；
    `concept_E_import/analysis_regression_20261227/PREMS_ORDER_PLAN.md`】
- 还靠前提条件的两种情形：工具在 simp 运行中换一套规则再调 simp、而包的 simproc 还在；simpset 里有带自身状态的 simproc。
- 一次调用之内不另设已证 fact 的表，不把表里的事实推广回 schematic 变量。后果：极少数情形 `concept_fact` 的结果与设表时不同；少前提下证出的不在多前提处重用。
- 调用方：
  - Minilang 自己不包（`FactInTime` 见下一条）：它的上下文里从不带表，`SIMP'`、`SIMPLIFY_GOAL_AND_PREMISES'` 的 clarsimp、high_auto_mode 的整体改写、`COMPUTE` 的化简、
    经 raw_apply 用的 Isar 方法、function 的 pattern completeness 与 termination、agent 的预处理，都靠 simp 的入口与 clasimp 的六个 tactic 入口各开一份。
    Minilang 的 `extract_concepts` 在 fact 进来时、tactic 调用之间跑。
  - auto_sledgehammer 在入口与 Minilang agent 的 `FactInTime` 处每次调用开一份，并行的搜索分支共用它。
  - 检查合成证明时另用 `with_concept_cache` 开一张新表（`contrib/auto_sledgehammer` 2dcd26a3）。
    这样，检查计时不会因命中搜索时留下的记录而偏短。检查和 proof store 在下次调用里的重放都从空表开始，不保证耗时相同。
    `hasty` 不检查、不记时间。AoA 经 `Minilang.APPLY` 重放时没有外面的共用表，各入口各开一份。
  - 时间在缓存开着时量。重放的线程 CPU 时限为所记时间的 1.5 倍，proof store 再加 1 秒，AoA 的内嵌证明再加 3 秒；墙钟时限为所记墙钟时间的 2 倍加 3 秒。
- 已知的限制：只共享写法相同的目标（只差 β 与 η 的算相同）；前提不同的不共享；内容相同而不是同一个值的 simpset 不共享（Poly/ML 并行的垃圾回收偶尔把同一个值复制成两份，这时也不共享，只多一次真搜）；不记的那几种搜索总是真做；
  两次包起来的调用不共享；没有人包的 Isar 方法每次 simp 调用（或每个 tactic 入口）一份。
  一份表还留在 Isar 为 `back` 存着的那一步的其余结果里，同任何回溯的 tactic 的搜索状态一样，与那一步的状态同存亡；别的调用用不到它。

### 37.2 一次搜索之内的重用

- 解在一次搜索之内只经两条路共享：内核自己的表（一个不带条件的解服务后来命题相同、成立的假设包含它所用假设的目标；
  命题是假设 ⟹ 照写出来的目标，5.2；写法不同的目标只经它的 selector-normalized form 的那个目标到得了它）；关条件结果的 memo。
- 关条件的 memo：每次搜索一份，键是（起作用的假设个数，子目标）；带定理的结果处处用；不带定理的（含放弃）若它的运行没起搜索就处处用，否则只在同样的处境用；
  匹配时完全由 memo 答出的尝试成为现成的值；必须不留条件的目标上丢掉已知条件关不掉的步；memo 从不从缓存读。
  - 关实参等式（5.10）总有自己的步数上限。没有规则变量要取值时，若普通条件也有自己的上限，两者用同一上限、同一份 memo；否则实参等式另用一份，步数上限取 `concept_fact_condition_solver_step_limit`。
    给规则变量取值的运行不记进 memo。
- 一个条件第一次被发现关不掉（只用一次的 simproc 已用完、solver 超时）就在这次搜索剩下的部分里都算关不掉。
- 现成的 solver `simplifier` 还在一次搜索里重用一批前提化简之后的结果（6.3 第 2 项）。键是起作用的假设个数与子目标的前提，不含结论；要用留下的上下文时，还要看它容不容得下这次关条件的变量。
  普通条件没有自己的步数上限时，实参等式另用一张前提表，给规则变量取值时也一样。否则重用普通条件留下的上下文会把实参等式的步数又记到外层。
  普通条件也有自己的步数上限时，两者仍共用一张表（`contrib/concept` 1350fbc）。
  同一张表里，造出可用的结果时没有起搜索的，整次搜索里都可用；起了搜索的，只在同样的处境用，用它的关条件记一次搜索，像缓存命中那样。
  它花的步数与目标数，每次用它的关条件各付一次；被上限拦下的也有记录（6.6）。它不进 37.1 的缓存。
  两张表都遇到同一批前提时，可能各化简一次。若化简后没有可用的结果，表里只记下不用它、照常跑 `asm_full_simp_tac`；查到这条记录不再付那次尝试的步数与目标数。
  因此分表后多做的一次尝试可能多计步数与目标数，在上限附近可能影响结果。只用一次的规则也可能在两次化简中给出不同的结果（37.1）。
- 值位置上的实参（5.10）：一次搜索里，条目一侧的实参的 selector-normalized form 与目标一侧的实参化简后的写法分开记，以实参为键，先统一 schematic 变量的编号，取用时换回去。
  算它时起了搜索的，只在同样的处境用。这两样也不进 37.1 的缓存。

### 37.3 通用的缓存模块

- `Generation_Cache` 是 feature extended_cong 里通用的 Pure 模块，不是 concept 的缓存；它的设计在 `GENERAL_CACHE_MODULE_PLAN.md`；
  关系 entailment 的文件（第 2 节、第 10 节）讲它在 engine 里的那个实例。
- concept 里用它的：assumption destruction 合并结果的缓存（11.4 的那张小表）是它的一个实例 `Merges`：所依赖的表按 `pointer_eq` 比，以此保证生效与失效。
  - 每条前提的惰性的值各带一份（`Merges.make 16`）；那个值定了命题与它的假设。
  - 合并只读那个值与依赖，不读 theory、上限与 trace；`registered_work` 只把值交给 stage、上限与 trace 都与登记时相同的运行。
  - 键仍是这次运行所在 theory 的 stage（一份缓存里总是同一个）：照 `Generation_Cache` 对结果里带着定理的要求把 theory 放进键，
    使命中对不对既不靠合并不读 theory，也不靠 `registered_work` 那一步检查。
  - 依赖是合并开始时的数据：contextual part、notes、concept facts 三样，各按指针比（垃圾回收把一个值复制成两份时只是不命中，重做一次合并）。
  - 不另限每个键下的列表长度，也不需要：一份至多留两代、各 16 次插入，即至多 32 对，查一次至多比 32 个依赖。
- 另一个实例是 `Fitting_Rules`：template rules 记录的 field `fitting` 给出的规则（40.3），上限 256。D 区的 notation 也有它自己的实例（`concept_notation.ML` 的 `Cache`）。
- 搜索的缓存不是这个模块的用户；类型层自己的缓存也不做成它的实例。

## 38. 还没有实现的部分与施工次序

### 38.1 已定而没有实现的

第一部分：
- proof method 与 concept 前提（第 10 节）：已进 concept 的 Isabelle 树（083d286，concept A1 2026-12-17），
  INDEX 5.5 列的 `concept_positions`、`concept_get`、`cases_candidates`、`induct_candidates` 都在那里；
  `contrib/concept` 里随之改的测试 `Command_Test` 在 f2637bb，新的测试 `tests/Methods/Methods_Test.thy`（session `Concept_Methods_Test`，44 条检查）在 a5c8348。
  在那之前，块里定义的归纳谓词上不写规则的 `induct` 与 `cases` 失败，块里与实例上都如此（concept migration 2026-12-16 的探针）。
  现在：`using _ h` 可用，规则按第一条不是 concept 前提的前提选，`C S` 成为最前面不带名字的子目标；`using C_axiom h` 照旧可用；
  `using h` alone works as well (91137c7): `C S` is the first subgoal (section 10).
  concept A1 做的，写了计划、过了评审【作者 2026-12-16 09:34:53 UTC 在会话 concept migration：
  「> B 区第 10 节（cases/induct 遇到 concept 前提时的处理）的补丁不在 concept 树里 / 交给原本的 A 区 agent」】。
- 经过 concept fact 的循环怎样停（13.6）：已实现（`contrib/concept` ef62e7a、6af53be；见 13.6）。
  - 已实现：循环检测的模块 `forward_loop_detection.ML` 只留一份，在 template rules 的包里，template 的 application 原样用它，
    concept 依赖这个包、从那里取（`structure Loop = Forward_Loop_Detection` 照旧；第 40 节）。
    【作者在 B3 会话（B3 转述）2026-12-25 13:20:43 UTC「赞同，建议重用代码，让 concept 依赖 template」「接受代价」】
    仍开着：选哪条规则不用的那一段与报循环的那一段文字，concept 这边要不要也只留一份；交 B 区的遍历那一步，经 Fable 定
    （一个 Fable agent 列的事实与提议：`concept_B3_activation_2026-12-24/loop_detection_fable.md` 第 4 节）。
  - 已定，还没有实现；设计在 B3 那边（`TEMPLATE_RULE_PLAN.md` 第 6 节）。合成一次遍历的改动要等它过评审、template 包建成，在那之前不在 concept 里做
    （这句是 B2 的安排，不是作者的话）；下面"交来的 fact 自己身上的步骤总是开始"那一项不在此列，现在就做、单独提交
    （方案 `CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md`；作者交 Fable agent 代定，2026-12-26）：
    concept 向前的那一半（assumption destruction 与 activation，第 11 至 13 节）与 template 的 application 合成 template 包里的一次遍历，
    各包交出自己的一步，共用一个计数、一个上限、一份循环检测
    【作者在 B3 会话（B3 转述）2026-12-25 14:37:28 UTC「我不反对；交给你自决」】。
    - template rules 是一个独立的 feature，concept 这个 feature 依赖它（仓库 `isabelle-template-rules`，包在 `contrib/template_rules`）【2026-12-26 03:35:45 UTC】。
    - concept 交给 template 的：它对交来的一条 fact 做 concept extraction 时放进上下文的 intro table 的每一条，带前提的也交，
      一律按自动的形式（`apply_templates?`）【2026-12-25 06:35:10 UTC「建议始终交但用 `[apply_templates?]`」】。
      交的是向前的 extraction 放进表里的 concept fact；concept 按需向后证出的不交
      【B3 照作者 2026-12-26 09:44:52 UTC 的准许自定：「这个我认为你依据我的设计与指示足以自决了」】。
    - 嵌套的运行（simp 的 mksimps handler、`concept_fact` 目标的前提、判 ambient structure 的前提）什么都不交【2026-12-26 03:34:34 UTC 接受】。
      写 theory 的表的地方也交：concept 往一个 theory 的表里加的每一条也交给 template；template 的包在声明一条规则时与合并 theory 的开头补全，
      B 区不另做一遍【2026-12-26 06:19:06 UTC「采纳 theory 补全」；方案 `concept_B3_activation_2026-12-24/completion_fable.md`】。
      这样交出的条上，template 的作用走多深（template 那一边已定，B3 转述）：照 `template_instantiation` 的默认写法，
      只做这条 fact 的第一层，加上 `template_chain!` 在距离 0 带进来的；补全在这样的 fact 上也一样；
      concept 向前的工作加进表的每一条各自交出、各得自己的第一层；之后写 `template_instantiation (saturated) K` 才把一条 fact 做到底。
      concept 自己向前的 activation 不随它变
      【作者 2026-12-26 12:44:06 UTC 对 B3：「你是特指 template 是吗？若是，我赞同你的建议。但 concept facts 本身的前向激活我觉得还是按我们之前讨论下来的来，最好别动？」】。
      补全给出的与"规则先声明、命令后写"给出的相同【12:00:17 UTC，B3 转述】。
      "各得自己的第一层"是对交给 concept 自己的 fact 说的；经一条规则的列表交来的实例见下一项。
      - 补全碰得到 concept 在 theory 上交出的每一条：交给 concept 的 fact 开始的遍历里，concept 的步往下交的每个 template 节点是一个条目，
        记成交给 template 的 fact；所以后声明的规则与合并给出的，与先声明的规则给出的相同。
        concept 不为此改，照旧在它的步里用 `hand_on` 往下交。经列表交给 concept 的实例，在只走一层的遍历里的条目照旧不打开（下一项）。
        【B3 的 Fable agent 定，作者可推翻，照作者 2026-12-26 12:44:06 UTC 那一条做；`concept_B3_activation_2026-12-24/impl_decide_sat4_fable.md`；
        B3 2026-12-27 交来：原先这样的条 B3 的包补全不到，是包的毛病，不是方案的】
      - theory 层的 `declare` 或 `lemma`，Isabelle 除了用在 theory 上，还用在 local theory 的几个证明上下文上。
        concept 的交出在这样一个上下文里开始的遍历只走一层、什么都不说，由用在 theory 上的那一次说，所以 concept 那部分的一次停下或一个循环只说一次。
        concept 的步在那里照旧被调用。块、命名的 locale、header 与证明里不变（同一份报告）。
        `context … begin` 的体里交给 concept 的 fact，在留下来的那个上下文里按上限遍历，与证明里一样（B3 后来改窄的，`impl_decide_sat5_fable.md`）。
        到时在 concept 的代码上要查：concept 的块里，B3 用的判别（`Named_Target.is_theory`，且不在证明体与陈述里）不成立。
      - concept 的块里（B3 的 Fable agent 定，作者可推翻；`concept_B3_activation_2026-12-24/impl_decide_sat5_fable.md`；B3 2026-12-27 交来）：
        - concept 为正在走的遍历的一个实例放的条目在 `C.kk.R` 名下，即块将来读这个实例用的名字（原先那一段重复，成了 `C.C.kk.R`）。
          前缀取自命令上下文的 `Local_Theory.full_name`，所以由 concept 自己给块起名的办法定。
          到时在 concept 的代码上要查：这样起出的名字与块里的 fact 的那一段相同。
        - 块里的补全（后声明的 template 规则）不在块的记录里已有的节点上调 concept 的步：在那里加的随上下文丢掉。
          它在补全做出的实例上调这一步，在遍历里一次，由 note 再一次。theory 上不变：在已记录的节点上照调，加的留下。
        - 代价：块里 concept 的步停下之后，调高上限、后声明的规则都不能让 concept 在这个块里走得更远；在块里把那个实例交给 concept 自己可以。
      - 一个命令的两个实例是同一条 fact、两者的列表都把它交给 concept 时：第一次之后的调用算同一次作用再来一次；
        第二个实例照任何交出的 fact 办，从那里已有的宽度开始。于是计数已满时照作者 2026-12-26 06:21:31 UTC 那一条（交来的 fact 自己的规则总是开始）。
      - `hand_on` 带一个 `qualifier`，往下交的条目做出的实例的名字里带上它；`Binding.empty` 是原来的样子（B3 2026-12-27 改的接口）。
        concept 交条目经过的 view 或嵌套实例的那一段，实例的名字就是 E 区 9.10 作者批过的那种：`K.add.closed` 与 `K.closed`；不带时是 `K.closed` 与 `K.closed'`。
        - 怎样知道那一段（E2 读代码，没有跑）：经 view 来的条目，取 activation list 那一项的 `over` 里 view 的 projection 常量的短名，外层的在前，
          major parent 的 view 跳过；concept 自己那一段（E）不放进去；经嵌套实例来的，取那个位置的路径；用户登记的规则给出的条目给空的。
        - 【待定】经实例的条件来的条目（`subring S` 的条件 `subgroup⇘add⇙ S`），`over` 说不出 `add`；经 view `ring.add` 也到同一个命题，名字要照 view 的才对得上。
          concept 的步是否也碰到 view 那一条、哪一条先到，实现时在 `subring S` 上列出条目与它们的 `over` 跑一次再定。
          取不到那一段时给空的：代价只是 `K.closed'` 这样的名字，实例不丢。
        【B3 的问题与 E2 的回答，2026-12-27；`concept_B3_activation_2026-12-24/equal_propositions_fable.md` 第 5、7 节】
    - 只做一层的地方，一个实例被它的规则的列表交给 concept（`extract_concepts`、`concept_intro`）时
      【作者 2026-12-26 13:01:37 UTC 把较容易的问题各交一个专门的 Fable agent 代定；本项的决定在
      `concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/B3X/REPORT_fable_2026-12-26.md`，14:08 UTC 已告诉作者，他可以推翻】：
      - 列表照常执行，不为 concept 的 attribute 设例外。
      - concept 照它在一次遍历进行中接到任何一条 concept fact 那样办：登记，做它的 activation list，计数允许时它自己的规则才开始
        【作者 2026-12-26 06:21:31、06:26:49 UTC】。作者 12:44:06 的「最好别动」因此不受影响。
      - "一层"只数 template 的步：concept 为这样一个实例放进表里的条在第一层之后，记为已交出、template 不打开，
        和不带 `!` 的 chain 规则的实例一样。
        照字面"concept 加的每一条各得第一层"在 theory 上不会结束（`grp x ⟹ grp (kk x)` 带 `[template [concept_intro]]`）。
      - 要 template 在这些条上也做：对陈述这一条的定理写 `template_instantiation`；写 `(saturated)`；
        规则上写 `template_chain!`（只管实例自己）；或在证明里做（按上限）。
      - 例：规则 `dom_grp [template [concept_intro]]: hom R S f ⟹ grp R`，fact `zh: hom Za Zb red`，concept 的规则 `quo_cg: grp G ⟹ cg (quo G)`。
        在 theory 上写 `template_instantiation zh` 得到 `zh.dom_grp: grp Za`；之后 `concept_fact` 证得出 `grp Za` 与 `cg (quo Za)`，
        不管 `quo_cg` 与这条命令谁先谁后（B3 的评审里辩方的运行 c1，在替身上；真的遍历还不存在）。
      - 代价：每个这样的实例一次 concept extraction（测试里中位数 0.25 ms）；没有这种规则时没有代价。
      - 接受的代价，一：计数已满时这个实例自己的规则留作被拦下的工作，即 06:26:49 那一条。
      - 接受的代价，二：三种少见的情形里 template 的实例取决于声明的先后，都要有一条把实例交给 concept 的规则。
        同一条另写的 `[concept_intro]` lemma：写在命令之后不得第一层，写在之前得。
        后来一条 fact 的 extraction 走到这一条时：同上。
        concept 的一条规则在命令之后声明时，补全加的那一条是自己交出的、得第一层；在之前声明则不得。
        各自的办法：对陈述这一条的定理写 `template_instantiation`。
        修法已知、没有采用：concept 的步在 theory 上把 extraction 走到的每一条都交出，遍历的记录跳过已打开的；
        代价是每条声明给 concept 的 fact 每一条多查一次记录（3.0–6.6 µs），没有这种规则时也付。
      - concept 的代码不为这一项改。
    - 接口的其余部分（遍历的 ML 签名、concept 的节点、交出的条在谁的名下、哪些声明之后要重做、"对得上"的规则怎样给）是 B3 的 Fable agent 的决定，等作者：
      `concept_B3_activation_2026-12-24/` 下的 `callers_fable.md`、`walk_record_fable.md`、`registries_fable.md`、`reconcile_fable.md`。
    - 遍历的那一个选项叫 `forward_app_limit`，默认 100，在 template 包里声明
      【14:47:53「赞同默认 100，名字请你草拟」；15:06:23「1. 批准 forward_app_limit」；15:52:22「要这个缩写 forward_app_limit」】。
      一次遍历只在开始时读一次上限，concept 的步在这次遍历里用同一个数；`(saturated)` 里不是这样，见下面 saturated 那一项。
    - 打开一个块时用更高的上限（template 那一边已定，B3 转述）：开关 `auto_apply_templates_at_context`（默认关）开着时，
      打开一个 context、一个 concept 的块或一个 instance context 就对它的假设做 `apply_templates?`；
      在 context 的头部开始的遍历读选项 `forward_app_limit_at_context`（默认 500）而不读 `forward_app_limit`；另有参数 `apply_templates (limit N)`
      【2026-12-26 10:34:19、10:42:17 UTC「两条是都定下」「高上限的默认值建议 700」「赞同这三个名字」；
      默认值后来改了：作者 2026-12-26 16:08:46 UTC 对 concept B2「高上限的默认值改为 500」】。
      这个开关之下，头部的 `notes` 的 fact 不自动交【11:59:57 UTC，B3 转述】。
    - concept 自己打开时（经 `Concept_Package.target`，不经原版的 `context … begin`）在这个开关与上限之下怎样做
      【一个专门的 Fable agent 定，`concept_simplicity_audit_2026-12-22/shared_walk_check/block_opening/REPORT_fable_2026-12-26.md`
      与同目录的 `ADDENDUM_fable_2026-12-26.md`；其中哪些打开读高上限由作者定，见下】：
      - 交出的地方不动：`target` 的 `setup` 照旧以陈述的方式 note 块的 fact，concept 登记在钩子上的函数从那里开始遍历。
        一条 fact、一条定理、一次遍历。开关关着时什么都不变，遍历读 `forward_app_limit`。
      - 开关在打开处的 theory 里开着时，`as_statement` 在那次 note 的前后设上、再恢复 template 包的"头部"的记号（两行）；
        从那里开始的遍历读 `forward_app_limit_at_context`。
      - 哪些打开读高上限：开关开着时，concept 的每一次打开都读，命令上写的 `(in C)`、`(in x)` 也读
        【作者 2026-12-26 16:08:46 UTC「我改变主意了，接受 lemma (in group) 享受高上限」；
        他 13:12:45 UTC 曾问「lemma (in group) 这个不应该算在 `context begin end` 中打开吧？不应该享受高额度吧？」，
        为此重定的那一版要在 Pure 里改约 12 行来分清"块"与"一条命令"，摆给他之后他改了主意，那一版不取，Pure 不为此改】。
        于是 `context C begin`、`context x begin`、`concept C = …`（带不带 `begin`）、任何命令上的 `(in C)`，以及块里一条 `(in D)` 命令之后
        C 的块的重新打开，都是一次读高上限的打开。写在块里的 lemma 与写成 `lemma (in C)` 的同一条 lemma 看到的 fact 相同。
      - concept 不为实例的 context 另做 `apply_templates?`：它自己的遍历本来就把每一条往下交，是遍历的上限之下的一次 BFS
        （B3 的方案；补充报告撤回了第一份报告的那一行）。
      - 计数到高上限时 concept 的步不需要自己的东西：计数、按大小拒绝、循环检测的界都用遍历的那一个数，与今天用一个数一样；
        遍历里不读 `concept_extraction_limit`。
      - 选项在 theory 里读：`context C opening b begin` 里由 `b` 打开开关或改上限，对这次打开不起作用（第一份报告的运行 P4b）。
      - 块里声明的规则在平常的上限下够到块的 fact；块重新打开时用高上限。
      - 原版的头部（`context … begin` 里的 `assumes`）里由 concept 开始的遍历读高上限，不管开关；concept 自己的打开只在开关开着时读
        （从作者 10:42:17 与 11:08:55 UTC 的决定得出）。
      - 代价（开关开着时每一次打开都付）：今天测试里一次打开的中位数 0.29 毫秒，上限高低都一样（1058 次打开没有一次的计数超过 20）。
        有 template 之后，照 B3 的每个实例 100–280 微秒估，遍历走满时一次打开至多 70–196 毫秒（按 700 估的，没有量过；500 时没有重估），
        平常上限下 10–28 毫秒；50 条 `lemma (in group)` 是 50 次。
        规则停不下来时（例子 `rwev`）：一次打开在 100 时 0.06–0.09 秒，在 700 时 4.2–4.5 秒（量过；500 时没有量），每次都印 warning。
      - 到时要改的：`concept_package.ML` 的 `as_statement` 两行（A 区的文件）；A 区设计 7.2、C 区设计 11.4 各一句（各区自己写）。
        要告诉 B3 的：停下时的 warning 要说出遍历读的是哪个选项；一步要拿到遍历开始时读到的上限；
        `C_axiom` 被第二次交出时不该有第二条 warning（请它确认）。
    - 在 theory 与 local theory 上留下结果的是命令 `template_instantiation`；attribute `apply_templates` 只用于证明与块的头部，写在看得见的 theory 上报错、在看不见的 theory 上什么都不做（11:58:28 UTC，B3 转述）
      【2026-12-26 09:07:08、09:28:29、09:33:24 UTC】。`template_instantiation (saturated N) K`（默认 100,000：作者 11:17:42 UTC「此外建议默认上限为 100,000」，B3 的方案第 6 节）不看 `forward_app_limit`，
      整个做完，做不完就在命令处报错【10:32:26「1. 赞同报错」】。
      concept 的步在这样一次遍历里照平常做，没有为 saturated 设的特殊处理（作者 2026-12-27 定）：
      - 上限：遍历每碰到一条 concept fact，concept 在它上面最多再花 min(N 还剩的，平常的上限) 个计数；
        平常的上限是不写 `(saturated)` 的遍历在那里会读到的上限。所以遍历的计数远高于 `forward_app_limit` 时，这条 fact 身上的规则照样开始。
      - 循环：concept 的循环探测照平常工作，一圈后切断并给 warning（13.5）。
      - concept 在这个上限处停下：照平常，印平常停在上限的那条 warning，被上限拦下的工作留着（13.3、第 34 节），命令照常结束，不算命令的报错。
        N 用完时照上面那一句，是命令的报错。
      - 所以 `(saturated)` 把 template 的规则做到底；concept 这部分不承诺做到底。要一条 concept fact 做得更远，照平常调遍历的上限
        （与这条 fact 一起写的 `(limit N)`，否则 `forward_app_limit`；遍历里不读 `concept_extraction_limit`，见上），
        或把这条 fact 交给 concept 自己（如用 `extract_concepts` 陈述它）。
      - 遍历怎样照上面三条把计数与上限交给 concept 的步（B3 的 Fable agent 定，等作者，作者可推翻；下面"默认写法"那一条作者已定，见那里；
        `concept_B3_activation_2026-12-24/` 下 `impl_decide_sat_fable.md` 的 B、C 两部分，`impl_decide_sat2_fable.md` 与 `impl_decide_sat3_fable.md`，
        各有"For concept B2"；B3 2026-12-27 交来）：
        - 接口不加新的项。concept 的步在每个节点开始时读 `limit` 与 `count`，所以 `(saturated)` 里各节点的数不同。
        - `count` 从这个节点自己那条 fact 的宽度开始（与交来的 fact 的计数一样）；`limit` 是不写 `(saturated)` 时这次遍历会读的上限，
          N 剩的更少时是这一步开始时的计数加上 N 剩的。
        - 默认写法也这样：在证明外面、template 的作用只走一层的地方（不写 `(saturated)` 的命令，在这样的 fact 上的补全，concept 在 theory 上交出的条），
          实例上的这一步同样读自己的 `count` 与 `limit`，只是没有 N 的那一半。证明里不变；交给 concept 自己的 fact 照旧计数。
          【作者 2026-12-27 11:40:32 UTC「第 15 条 可以」（对命令），12:33:21 UTC「计数这边交给你自决了」（对 B3）；B3 转述】
        - 计数已满时照作者 2026-12-26 06:26:49 UTC 那一条（上面"遍历途中交给 concept 的 concept fact"）：登记、做完它的列表、它身上的规则记成被拦下的工作。
          在上一条说的地方，满不满看这一步自己的计数。
        - concept 的步照常说 `left`；只在这一步开始时 N 是两者中较小的那个时，遍历把它读成 N 用完（命令的报错），否则读成停在上限，由遍历替交来的 fact 说。
          concept 在遍历里自己不印东西。
        - `loop_at` 回答 concept 的步与在上限之下的遍历里一样，在命令的每种写法里都如此；循环的 warning 由遍历给。
          在看不见的 theory 上的补全里，concept 的步剪掉的一圈不说（与每次遍历一样），template 的步剪掉的说。
        - concept 按大小拒绝与循环探测的界读这一步的上限，不读 N。
        - 命令的遍历不在记录里已有的实例上调 concept 的步：那里做的留不下来（遍历的上下文丢掉，后面也没有 note）。
          所以同一个命令再写一次，已有的实例上什么都不加，上限调高也一样；要接着做，在补全或证明里，或把那条 fact 交给 concept 自己。
        - 要 concept 的步做到的，照旧：没做出新东西时重复调用什么都不加；之前被拒、还留着的工作也要说 `left`。
          后一句用在补全、证明与交给 concept 自己的 fact 上，再写一次的命令用不到（上一条）。还没有设计：没有遍历时 `hand_on` 记下什么。
        - 循环探测让 concept 在一个条目上不再用的规则，在 concept 自己的记录里留着不用，只在那个条目本身是交来的 fact 时再用。
          这是 13.5 已有的做法（有规则不再作用的那一处算作已拆；要下一圈，把这一圈最后那条 fact 交给 concept），不加东西。
          没有它，同一个命令每写一次多转一圈（B3 在替身上看到的）。
        - theory 上命令把一个实例的列表用两次：在遍历里一次，由它的 note 再一次，留下结果的是 note 那一次，从计数 0 开始。
          note 那一次遍历经 `chain` 给 concept 的步记录里这个实例的链，不是新的链；concept 也从遍历取链，不把这个实例当作重新交来的 fact。
          这次遍历什么都不说、不写宽度，所以一次停下或一个循环只替交来的 fact 说一次。
        - 到时在 concept 的代码上要查的：concept 的步在 note 那一次给出的与在遍历里给出的相同；
          concept 认得出 note 那一次的根不是交来的 fact（交来的 fact 自己的步总是开始，这里不该开始）；
          13.5 的"算作已拆"在 theory 上经得起再写一次命令。
      - 量到的（concept 自己的代码，12 个测试目录，19,971 次 concept extraction，其中 16,078 次把上限换成 30,000 重做；template 包还不存在，没有在遍历上跑过）：
        做得完的 14,073 次计数最多 27、中位数 1，14,072 次结果相同（另一次是测试自己的计数器）；撞到默认上限 100 的 56 次在 30,000 下也没有一次做完；
        循环探测停住的 352 次去掉探测后没有一次自己结束。所以把 concept 的上限放大到 N，测试里一条 fact 也不多得到。
        不结束的规则在今天的计数方式下 3,200 个计数用 38 秒。
        （`concept_simplicity_audit_2026-12-22/shared_walk_check/saturated/REPORT_fable_2026-12-26.md`，
        `concept_simplicity_audit_2026-12-22/held_runs_2026-12-26/ADDENDUM_saturated_opus_2026-12-26.md`）
      - 【作者 2026-12-27 06:24:47 UTC「为何不一圈后切断呢？」；06:25:45「concept 这部分用 min(剩余 N, concept 前向激活时原本的上限) 会好吗？」；
        06:26:44「建议改成 一圈后切断并给 warning」；06:28:06「用 min 这个做法」；06:28:21「子：照平常」
        （"子"是摆给他的两种里的一种：concept 在这个上限处停下时照平常；另一种是算命令的报错）。
        它取代一个 Fable agent 替他定的做法（concept 的步用遍历的 N，在 concept 里超过 N 是命令的报错，不问循环探测；上面那份报告的第 1 节），
        那个做法没有写进本文件。循环那一条说的是 concept 的规则；template 的规则在 `(saturated)` 里碰到循环后来也改成一圈后切断，后声明的规则也是
        （作者 2026-12-27 11:42:02 UTC「16. 可以」，B3 转述），归 B3。
        遍历交给 concept 的步的上限怎样给，是 B3 的接口，已告诉 B3。】
    - 大小：template 那条随大小加价的曲线（`concept_B3_activation_2026-12-24/size_curve_fable.md`）也用于 concept 的步，取代 concept 按大小拒绝的那一条（13.2）；
      遍历的接口要让用户能定自己的计费【14:47:53「赞同。但 BFS 这边的接口要灵活，也许允许用户自己定义自己的计费」】。
      - 它的一个后果：拿掉 concept 按大小拒绝的那一条之后，concept 的步上用什么停住越做越大的规则，交 concept B2 定
        【作者 2026-12-26 06:50:18 UTC「第 4 点你自决好了。我觉得都可以」；摆给他的两种：concept 留着自己按大小拒绝的那一条，
        或者 concept 的步也用 template 那边给一步做出来的东西设的界】。
        concept B2 定：现在不动，concept 按大小拒绝的那一条留着；template 那边的界定下来之后（在哪些规则上读、在 fill 之前还是之后读，作者与 B3 还在定），
        做"大小"这一阶段的方案时先在 concept 的代码上量，由一个 Fable agent 在两种里取一种，随方案过评审，结果连同量到的数报给作者。
        事实：13.5 的"经函数的增长由大小上限结束"靠的是 concept 的这一条
        （一条规则不作用在比 fact 大出上限个符号以上的命题上，默认 100）；曲线在默认上限下放行到大出 6336 个符号的命题。
        B3 的替身上（不是 concept 的代码）：构造的规则 `M f ⟹ M (λx. f (f (f x)))` 在 fact `M (λx. g2 x x)` 上，照 concept 的读法约 1 毫秒停下；
        照曲线，一步造出 268,435,458 个符号的一条（24 到 80 秒）；`M f ⟹ M (λx. f (g2 (f x) (f (f x))))` 不结束。循环检测看不出这两条。
        （`concept_B3_activation_2026-12-24/step_bound_fable.md` 第 0、1 节与第 4 节第 3 点；concept 的步是否同样，那里是推断。）
    - 遍历的次序：逐层走；交来的 fact 的前向作用全部做完，即使超了上限；还有剩余时取预计花费最小的第一层的产物接着做；第一层都做完再看下一层
      【作者 2026-12-25 14:37:28 UTC 提议，16:02:49 对 `concept_B3_activation_2026-12-24/level_walk_fable.md` 的四点作答；设计在 B3 的方案第 6 节】。
      concept 这一边照下面三条。
    - concept 这一边的次序已定：在这次遍历里，concept 对交来的一条 fact 的 concept extraction 是一整步，不切成每层交出一部分；`traverse` 不改
      【作者 2026-12-25 16:03:41 UTC「接受，请讲下一个」；一个 Fable agent 的决定 `concept_simplicity_audit_2026-12-22/part_per_level/REPORT_fable_2026-12-25.md`】。
      - 逐层的次序在交来的各条 fact 之间成立；一次 extraction 之内照 concept 自己的次序（第一阶段本来就一代一代走，activation 全部做完）。
      - 接受的代价：一条 fact 的 extraction 把计数用光时，同一层别的节点做不成。例：concept 里 `ev (Suc x) y ⟹ ev x (Suc (Suc y))` 与 `ev 0 y ⟹ ev y 0`
        做不完、循环检测也看不出；它们把计数用光，旁边 `grp g1` 的 10 条 template 定律在上限 64、100、200 下都没有做出来。
        遍历报一次 warning；把 `grp g1` 单独交一次就有。
      - 没有取的：在 `traverse` 已有的两处接缝切开、状态留在闭包里（约 100 行，其中 25 行在 `traverse` 里；只在证明里做得到；另有五件事要定）。以后可以加。
        "不留状态、被拒的步当下一层的节点"做不到：认"这个命题处理过"的表只活在一次遍历里。
      - 先量再议：第 1 到 3 阶段做完后，在移植的库上数有多少次遍历停在上限、其中多少次是 concept 的一个节点用光的。
    - 已实现（`contrib/concept` 8c91517，不等这次遍历；条文在 13.2、13.3、第 34 节，本条只留来历）：
      交给 concept 的那条 fact 自己身上的规则不看上限、总是开始，与 template 那边"交来的 fact 不论上限与计数都打开"一致
      【作者 2026-12-26 06:21:31 UTC「可以」，答"concept 这边也照你的规矩改，交来的 fact 自己身上的规则不看预算、总是开始，可以吗？"；
      他的理由，03:22:51：「如果一个节点（无论是 concept fact 还是 template）的前向作用分支很多时，如果预算太少，那似乎就永远没有办法把这些分支激活了。
      对于非 root 的 node，我们可以 note node[apply_template] 或者 note node[concept_intro] 来令其作为 root 来去扩散。
      但如果这样还不足以作用其所有前向分支，那这些前向分支在此预算下就永远没有办法被作用了」】。
      - 改之前做不到的地方（上限 n ≥ 1）：交来的是 concept fact、1 加上它的 activation list 将要做出的条数的估计到了 n 时，它的实例项不拆；
        它自己的 activation 里要计数的那一批排在第一阶段之后，第一阶段把计数用完时不开始；上限是 0 时交来的 fact 上的 extraction rule 那一批也不开始。
        之后这条 fact 记成在 n 到了上限，同一个 n 下再交来什么都不做（13.3），所以这些分支在这个上限下做不出来。
      - 交来的 fact 之下的节点不受影响：下面有工作被拦下的节点不记成做完，单独交来时是一次新的遍历，有自己的计数，并接着做拦在它名下的工作。
      - 改的是三处开始前的检查（extraction rule 的一批、拆实例项、activation 里要计数的一批），只对交来的那条 fact 自己，
        另加第四处：之前在这条 fact 上被拦下的工作接着做。
        每条对得上的规则在它上面各作用一次，超出的量有界。交来的 fact 的 activation list 做出的条算它下面的节点，条上的那一批照旧看上限。
        照作者定的次序做的：方案、三轮方案评审、改代码、代码评审与一轮窄评审、构建
        【作者 2026-12-26 06:26:26 UTC「建议要先写方案，走方案评审后再动代码，动完代码要代码评审」；提交的命令 2026-12-27 06:19:09「可以；批准」】。
        九个测试 theory 的预期重做，新增七个（`tests/Item_Rules/Own_Steps_*.thy`）。
        移植的库上（concept B1 在 cslh19 上量，8c91517 对 c3f3ea1）：默认上限下什么都不变，没有一次遍历接近上限（最大计数 34）；
        `concept_extraction_limit` 设成 10 时，失败的 2 步变成 0 步，被上限拦下的遍历 49 次变成 29 次
        （`concept_B1_mepo_2026-12-20/eta_final/OWN_STEPS_LIBRARY_2026-12-27.md`）。
    - 已定，还没有实现：遍历途中交给 concept 的 concept fact（不是交来的那条 fact；如 template 做出的、attributes 里带 `extract_concepts` 的 instance），
      计数已满时也照样登记进 intro table、做完它的 activation list；它身上的规则不开始，记成被拦下的工作，它单独交来时照上一条全部做
      【作者 2026-12-26 06:26:49 UTC「接受，请讲下一个」】。
      - 这是 13.3"activation 从不被上限拒绝"用到 template 做出的 concept fact 上：与 concept 自己的规则做出的 concept fact 同样对待。
      - 代价：每条这样的 fact 让计数超出 1 加上它的 list 做出的条数。计数满了之后 template 的步不再开始，所以不会由此再有新的 fact 交来。
      - 不这样的话：遍历停在上限时，留下已经做出、有名字、而 intro table 里没有的 concept fact，`concept_fact` 用不上。
    - concept 这边要动的地方比原方案估的多，各阶段的大小由 B 区来估：碰到的代码与本文件要随之改的节在
      `concept_simplicity_audit_2026-12-22/shared_walk_check/REPORT_2026-12-25.md`。
- Sledgehammer 的 `concept_fact` trigger（7.5）已提交（`contrib/concept` f81cf15、ba5741a、9f5b980、006d886、ef83925），auto_sledgehammer 取目标的改动也已提交（a1c2afd）。
  7.5"名字单独就确定的项"那条的修改（不论怎样定义的常量都取；2026-12-22 定、12-23 准许写入）也已提交（`contrib/concept` 6e3c0f9）。
- 搜索交回的推导每用一条规则印一行的 trace（15.2）：已提交（`contrib/concept` 25c56b1）。
- 嵌套的上限 `concept_fact_max_nesting_depth`（5.7、5.8、第 14 节、15.2、15.6、37.1）：已实现（`contrib/concept` 30de091，B4；过了评审，全部测试的构建通过）。
  还没有做的只有 15.2 那一行里目标的 schematic 变量照写出的名字印，随下面的第 7 步。
  - `Goal_Bound_Test` 随这次提交改了。
  - 丢的：要套得比上限更深才证得出的证明。移植的库与包的测试里没有：库里最深 7（把关条件的目标数上限调到 10000 时有一处 21）；
    测试里超过 32 的两处是 `Goal_Bound_Test` 的 100（一直套到深度上限）与原型 V40 上 `Search_Cache_Aside_Test` 的 41
    （两个目标轮流出现、外面多数搜索没有正在解的目标，只有这个上限停得住它；上限 32 下这个测试仍通过）。
- 防递归的比较（5.2、5.8、37.1）：第 1、2 步已进包，其余没有实现；B4 做。次序照那份决定第 7 节，各步的门槛也在那里：
  1. 重述后的 D1：顶层目标没解出时在每条分支上都算正在解（5.2、5.7、第 16 节第 2 项）。作者已批（2026-12-25 09:14:53 UTC）；
     已进包（`contrib/concept` 4d34df6，concept B1；过了评审；作者 2026-12-26 约 03:07 UTC 在 concept B1 会话对提交并推送答「1. 可以」）。
     在 30de091 上从源码测过：包的 13 个测试目录里每个 theory 加不加它结论都相同。
     与嵌套的上限一起时，`Search_Cache_Aside_Test` 那个循环的例子（`wm2`）自己结束：告诉内核的目标 3061 → 843，它的条件关掉了
     （只有上限或只有 D1 时都是 3061）。
     进包之后在移植的库上量过（concept B1，2026-12-26，cslh19，`contrib/concept` a7e698a，带 D1 与嵌套的上限；
     `concept_B1_mepo_2026-12-20/local_rulings/REPORT_2026-12-26.md`）：库加载下来没有失败的证明步；1274 行结果与原型的逐行相同，
     每次搜索告诉内核的目标数也相同（计时的目标上合计 437,113）；252 个计时目标之和 70.56 秒、最大的一个 7.39 秒、证出 82 个（负载的中位数 6.2）；
     原型同一天在负载 5.5 下重量是 70.11 秒。不带 D1 的基准是 188.0 秒（负载 1 到 4）。嵌套的上限在库上不改任何计数。
     本条与 38.1 别处库上的绝对数字量的都是同态还写成 concept 的那份库（计时的那条链加载 hom、ring_hom、module_hom 等文件，24 处的 150 份副本也含同态的）；
     作者 2026-12-26 07:05:27 UTC 在 concept migration 会话定了同态改写成普通谓词（「可以，同态按普通谓词 monoid_hom G K f 来写」，B1 转述），
     这些文件要重写。同一份库上各种搜索之间的比较仍然成立；库重写之后 concept B1 重量。
     下面是原型当时的数（负载 2.2）。
     量过（concept B1；cslh19，concept migration 的环与模那条链上 252 个目标，各一次 `asm_full_simp_tac`，至多 10 次里最小的；
     基准是 `contrib/concept` 9b14435 配今天的库，负载 1 到 3 时重跑）：
     - 只加 D1：时间之和 188.0 → 68.6 秒；最大的一个目标 9.60 → 7.23 秒；超过 1 秒的 50 → 12 个；两边都证出的 82 个，结果没有一个变；链自己的证明两边都没有失败的步。
     - 再配上导入的方向检查（E 区，作者 2026-12-24 13:21:27 UTC 采纳）：11.3 → 3.3 秒；最大的一个 1.66 → 0.17 秒；没有超过 0.5 秒的。
     - 库的 255 个证明告诉内核的目标数（从源码在 Main 上跑，Fable agent 数的）：44825 → 17908。
     - 丢的：库与包的测试里没有量到（`Search_Nested_Test` 不变）。
  2. 嵌套的上限（上一条）：已进包。
  3. 跨嵌套的搜索的比较（5.2 表的第三行），告诉目标处与缓存同时换；缓存的键加"哪些变量是用户的"（37.1）。
  4. 关条件途中的放弃放宽（下一条）。
  5. 一次搜索之内：解法表的键与 selector-normalized form 的编号照"同一个目标"，再加被告诉的目标同这条分支上没解出的目标的比较。这一步没有原型。
     原定同这一步一起做的"留下的条件按整体做 pattern matching 来比"已经另外做完，不再属于这一步：
     做在整理条件处（5.4；`contrib/concept` ca3ff1b，concept B1）。
     【待定】这一步若做成"丢掉"（被告诉的目标比这条分支上没解出的目标至少一样一般、又不是同一个时，永远丢掉），会丢掉证得出的目标：
     内核模型的 491,291 个证得出的搜索里，照今天的键丢 4 个，各距离共用一项（c3f3ea1）之后丢 26 个；改成等那个没解出的目标则都是 0。
     随第 5 步交给设计它的人（concept B1 的方案评审第 7 点；`concept_B4_recursion_2026-12-25/notes_for_later_steps.md` 里 B4 记着）。
  6. 缓存与 premise state 的键照"同一个目标"：量到需要才做。先在两条链上数只因名字不同而重做的搜索。
     数过了，现在两个键都不做（concept B1，`concept_B1_mepo_2026-12-20/sameness_weight/REPORT_2026-12-25.md`；在只加了计数、行为不变的副本上，
     cslh19，concept migration 的环与模那条链；基准 `contrib/concept` 9b14435，k1 是加了 D1 的；"同一个目标"照 5.2，带着假设、用户的变量照留）：
     - 缓存的键：做过的搜索里，照"同一个目标"本可以取用的，链的 255 个证明里是 7261 次中的 275 次（3.8%），13 个计时集合里是 46437 次中的 6011 次（12.9%）；
       k1 下是 5991 中的 52（0.9%）与 17762 中的 2101（11.8%）。它们告诉内核的目标不到全部的 1.3%，占搜索时间至多 1.6%
       （基准 4.51 秒里的 0.07 与 278.9 秒里的 0.82；k1 下 2.48 秒里的 0.03 与 115.7 秒里的 0.62）。
       包起的名字几乎从不在目标里，而在关条件的 simplifier 假设的前提里。今天键是调用方固定变量之后的目标（37.1 说计数器不进键，与代码不同），上面就是它的代价。
     - premise state 的键：链的证明里做出的 1539 个、计时集合里的 55788 个 premise state，没有一个本可以共用；测试里有 8 个，都是 `Premise_States_Test` 自己的例子。
       6.1 说的"不同条件也能共用"对不带规则留下的变量的条件成立；带着这种变量的第二个条件另做一个 premise state（外层带参数时键因计数器的名字不同；
       不带参数时键相同而 `fits_closing` 拒绝，这是有意的，`Premise_States_Test` 钉着）。
     - 第 3、4 步进了包之后再数一次：接着走的关条件正是问这些搜索的地方。
  7. `concept_fact_trace` 之下的行（15.2）：simp 里的 solver 这类调用方的搜索到目标数上限或关条件到上限时印的；
     文字作者都已批（2026-12-25 约 08:43 与 10:30:12 UTC）；B4 做。测试：5.8 那个两条规则成倍增加的世界在 simp 下开 trace 有行、不开没有；
     proof method 在同一个目标上出它自己的 warning、不出新的那一行；上限是 1 时的单数。
     这一步也让嵌套上限的那一行照写出的名字印目标的 schematic 变量（15.2），印的时机不变。
     办法：搜索在入口就得到调用方怎样显示一个项，最外层搜索印项的每一行都可用它；这个办法放在哪里是这一步自己的设计，没有定。
  - 丢的（第 16 节第 2 项，与 D1 的那一句写在一起）：套在里面问的目标比外面正在解的目标更一般、而它只靠嵌套添的一条假设才成立时，被放到一边。
    探针 L1（那份决定 2.5）：今天 simp 用 4 个目标证出，换了之后 simp 证不出（2 个目标），method 仍证出（5 个目标）。
    库的证明、252 个计时目标、早先那条链上的单个目标里没有这一种。今天的比较剪掉的，换了之后一样剪。
  - 得到的：靠新固定的变量一层层套下去的递归在第一步就停（造出来的小世界里 101 次嵌套的搜索变成 1 或 2 次；
    `module.thy` 64 上套 2 层而不是 7 层）；早先那条链上 14294 个目标变成 3405 个；假设之下绕的圈也剪得掉（今天要套到深度上限，101 到 301 个目标）。
  - 代价：两条链上没有一条命令比原来多告诉目标；时间只量了较宽的比较 `general`（252 个目标之和 67.84 对 68.60 秒、3.39 对 3.32 秒，在波动之内），
    定下的比较多读成立的假设、每条被改动的假设多一次成员检查，它的时间没有量。
  - 提交给包之前还要量的（那份决定第 7 节末）：定下的比较在带方向检查的导入上、在其余六个测试目录上、在 cslh19 上的时间；第 5 步的原型；
    被告诉的目标里调用里面固定的类型变量与规则留下的变量，还没有造出例子。
  - 审计（`concept_B4_recursion_2026-12-25/audit/report_audit_2026-12-25.md` 第 3 节）查出本文件四处说的"比的是什么"与代码不同
    （37.1 的键、5.9 对 5.2 的外层、6.1 premise state 的键、5.4 规则留下的变量）；它们随第 5、6 步一起对齐，在那之前本文件这四处照旧。
    其中 5.4 的那一处已做完（`contrib/concept` ca3ff1b）：整理条件时去掉"或"里多余的分支；`says_no_more` 与 `contains` 仍按命题比，5.4 现在照此写。
- 关条件途中的放弃放宽（6.1，原待定第 12 项）：没有实现。
  - 次序：在防递归的新比较之后，并且在带方向检查的导入进了包之后。
    前一个不先做，靠新固定的变量一层层套下去的那部分代价照付；后一个不先做，同一个集合上几个子结构 concept 互相问的那部分代价照付。
  - 代价（一个 Fable agent 的决定 `concept_B4_recursion_2026-12-25/fable_decision_2026-12-25.md` 3.2，原型，cslh19；
    基准是同一个搜索原型用今天的规矩，两边都带新比较与重述后的 D1；告诉内核的目标数，与 252 个计时目标各取最小时间之和）：
    - 带方向检查的导入上：库自己的 255 个证明 5463 → 5528 个目标（多 1.2%）；252 个目标 3.4 → 3.9 秒，其中最大的一个 0.18 → 0.24 秒；
    - 今天的导入上：17332 → 23802 个目标（多 37%）；67.8 → 104.7 秒，最大的一个 7.41 → 8.45 秒，超过 1 秒的 11 → 30 个；
    - 两种导入上，库的证明与这 252 个目标的结果都没有一个变。
    - 目标数是单线程从源码跑的，准确；时间是各跑一次的数（104.7 秒的那次有两组被别的任务打扰，重跑是 103.7 秒）。
      这些运行都不带嵌套的上限；上限 32 时两条链的计数都不变。
  - 得到的：与 simplifier 自己的规矩一致（条件没证出的 rewrite rule 不适用，运行接着走）；
    今天的导入上 `concept (subgroup carrier)` 与 `concept (normal carrier)` 由 simp 证得出（原来证不出）；带方向检查的导入上没有量到新证出的目标。
  - 门槛：那份决定 3.2 末尾的六条（早先那条链上那两个目标由 simp 与 method 都证得出；两条链上没有命令新到关条件的上限；库的证明、252 个目标与 E 区的九个目标没有变坏的；
    包的测试里变了结果的只有 `Search_Toys_Test` 的 `mc`、`f6`、`jr5c`，变了的计数都讲得清；代价不超过上面量到的；开不开缓存结果、目标数、步数都相同）。
  - 关条件的备忘不随这次放宽改。

第二部分：
- user-registered entailment（第 30 节）已提交（`contrib/concept` 6af53be）：恰好是 `C ?S ⟹ D ?S`、对所有类型成立的引理，两个 attribute 都收成 entailment；
  定义已经给出的印那条 warning 并忽略。
  搜索、concept 距离、前提保持距离、匹配时消前提、xOF 与 `of_concept` 的填法与"填不上"的判断、stage one 都读它；
  存法照第 30 节（清单、闭包、只给 activation 读的那一条、待补的声明的记录）。
  第 31、32 节对它都已起作用：activation 经它传导，走到的 `D t` 上照样取那里的规则（31.4）；晚声明时的那一遍（32.5）、合并（32.6）、块的层（32.7）、两个 `del`（31.6、35）。
  - 还没有的：第 21 节那几项计时。块里删规则时各层收回（32.7，与那两种规则同一件）已提交（`contrib/concept` c619521）。
    `hd: grp ?G ⟹ has_derived ?G` 这样恰好是 entailment、又与定义绕成一圈的那一例已测：
    `hd_all` 加 `derived (FG ?k) = FG (Suc ?k)`，四种先后（`contrib/concept` 24d302a）。
  - 仍被拒绝的：证明里的登记（报错）；locale、class、bundle 里的登记印 warning、不起作用。
- 向前用的规则（第 28 节）：登记、文字与遍历里的那一部分已提交（`contrib/concept` 5a12fab）：
  `[concept_extraction]` 收第一条前提是 concept fact 的引理，遍历里它与这两种规则的行同一批，在 fact、列表里的条（化成 selector-normalized form 的与被跳过的）与走到的 `D t` 上作用。
  31.4 的三处改动（被路挡住的行不记成用过、一次 activation 里前面的条算在后面的条的路上、"表里已有就不进"只在不带前提时）已提交（c247171）。
  第 32 节的那几处也已提交（24d302a）：晚声明的规则走够得着它的条目（32.5，与第 31 节的规则同一遍）、后来声明的 concept 的 item rule、
  theory 开头与合并（32.6）、删除（32.8：记录去掉，它做出的留着；`[concept_intro del]` 不动向前用的规则）；块的层不为它补（32.7）。
  第 28 节与 32.2–32.8 说到向前用的规则的各句现在都成立。只经一条早先的关系 fact 才到得了的不补（32.9）。
  这一遍的消息合起来报一次（13.4、15.3、32.5；da50cc3）。时间量过了（第 39 节第 34 项）。
- 关条件时重用前提的化简结果（改 6.1、6.3、6.6、37.2；Fable agent 2026-12-15 受作者委托定：收，带六处改动）：
  - 每个 solver 拿到的子目标不变。只改现成的 solver `simplifier` 的里面：一次搜索里，同一批前提能用同一个上下文时，每个条件在里面单独改写，改写的结果放回前提之下。
    收尾在这次关条件自己的上下文里做。什么时候重做、什么时候直接跑 `asm_full_simp_tac`，见 6.3 第 2 项。
  - 留下的这一份按起作用的假设的条数与子目标的前提查，不看结论（37.2）。造它时没有起搜索的整次搜索里都可用，否则只在同样的处境里；不进 37.1 的缓存。
    造它花的步数与目标数记下来，每次用它的关条件各付一次。造它超出这次关条件的余量时，这次关条件算到了相应的上限（6.6）。
  - simplifier 那边的入口在 extended_cong 里（作者 2026-12-15 05:09:45 与 06:12:51 UTC 准许）。
    入口已提交在 `Isabelle2026/extended_cong` 上（9878478，测试在 `contrib/extended_cong` 69c0c1f），
    经 B3 的合并进了 concept 的树（`Isabelle2026/concept` 6d8f515）；包这一侧已提交（`contrib/concept` 7cc0422，2026-12-17，作者下令）。
    6.1、6.3、6.6、37.1、37.2 与第 16 节第 14 项已照此改。经过与材料在 `CONCEPT_SKELETON_MATCHING_PLAN.md` 第 10 节。
  - 提交的代码上量到的在文末第 32 项与第 16 节第 14 项（2026-12-17；基准 `contrib/concept` 36facbe）：
    目标自己的 100 条前提之下，每次关条件 616 毫秒 → 造那一份的那次 23.9 毫秒、用它的那次 0.62 毫秒；
    没有假设的各行多 2% 到 5%，在两次构建之间的离散之内；只用一次的那一份多 5% 到 12%。
    原型上的数（基准 6af53be）：687 毫秒 → 26.8 毫秒与 3.0 毫秒；没有假设的各行 ±2% 之内；只用一次的多 8–10%。
  - 全文：`concept_B2_skeleton_matching_2026-12-14/discussion/round7_fable_adopt_premise_states.md`；补丁与评审在同一目录。代价见文末第 31、32 项。
- 第一阶段的 fact 的条目只因这两种规则才在表里时照新的做 activation（第 25 节；32.7、32.8），连同块里删规则时各层收回：
  已提交（`contrib/concept` c619521）。theory 与块的层用同一个判断，跟着补全走；层上记来源，层上的删除按来源收回。
  过了代码评审与两次重新评审，十个测试 session 在提交的那棵树上通过，时间量过（第 39 节第 36 项、文末第 17、37 项）；
  两种先后的各对测试都是检查（`Late_Compare`、`Late_Trigger`），删除之前、之后都相同。
  没有用构建做出来的三处各在原处注明（32.4、32.7、32.8）。
- 向前的那一半（第 31 节）：introduction rule about an arbitrary structure 的那一半已提交（`contrib/concept` ef62e7a），
  连同 13.6 的探测与删规则时随它删掉它引起存下的条（31.6）；31.1 的例子证得出。晚声明时的那一遍、合并、块的层也已提交（b70abbc，32.5–32.7）。
  块里删规则时各层收回它存下的条（32.7）也已提交（c619521；测试 `Late_Blocks.thy` 随之改了）。
  施工前的探针已做（contrib/concept 811bda3 上量过）：`context assumes "Pz"` 里写的 `cring S ⟹ field S` 导出成 `Pz ⟹ cring ?S ⟹ field ?S`，
  登记成 concept 前提写在结构本身上的 introduction rule about an arbitrary structure，不是 entailment（32.7）；两个 attribute、块后再 `declare` 都一样，与 theory 层写的同一条相同。
  `context fixes S assumes "cring S"` 里写的 `field S` 导出后恰好是 `cring ?S ⟹ field ?S`，是 entailment（6af53be，有测试）。
- 带别的前提的 item rule（第 27 节）已提交（`contrib/concept` d47fcfb）。
- 关系那一路放产物（31.2，每一层，连同碰到）：已提交（`contrib/concept` 74b2714，concept B1）；量到的数在第 39 节第 37 项。施工前的做法、测试与计时见 `concept_simplicity_audit_2026-12-22/relation_route_fable.md` 第 4 节
  与 `concept_simplicity_audit_2026-12-22/probe_relation_route/every_level/decision_fable.md`（产物照 `step_leaf` 读；`L` 照 `apply_rule` 记进 `way`；`relation_route_fable.md` 第 4 节的测试 4 期望 `A ∨ q c2`，测试 6 反过来）。
- 补全（第 32、33 节）：已提交的是 `rewrites` 等式的补全与 38.2 的第 0、1、3、4 步；其余照 38.2。
- A fact formed while a concept-fact condition stays open (section 25a; 33.6 for `[concept_import_simp]` rules): decided, not implemented. Order of work:
  a plan, its review, the code on `contrib/concept` main (the base is fd5d00c, concept B1's change that forms each premise with those before it held; F-A2 mends the two goals that change lost), a code review.
  - The type layer hands every concept-fact condition to the search (today only `concept t`); that change is in the type layer's zone (concept A1).
  - Beyond the prototype (`concept_reasoner_next/order_f1r/fa2/proto/fa2.diff`, `decide2/d4.diff`): an item that is formed and not stored gets its parts (section 25a; tests r10 (i) in a proof and on a theory);
    the recorded conditions stay with the fact in stopped work, in a context and on a theory; a condition closed later in the same run does not count; the trace line of 15.4.
  - Until concept B1's change of 2027-01-01 (no product of two rules in advance) lands, a registered rule's conclusion is still taken apart; if F-A2 lands first, no part is made at the root of a registered rule.
  - Tests to carry over: the rows of both reports (`fa2/proto/probes/`, `decide2/probes/`), two and three conditions in every order, the limits, the binder, concept B1's two cases and `owner_example/Q_Order3.thy`
    (`concept_B1_mepo_2026-12-20/fact_order_decision/`), a chain `concept (f x) ⟹ g x = g (f x)` (a new condition at every run, ended by the limit), conditions of predicates other than `concept`.
  - Measure again on the real change, on a quiet machine: the toy tables, the costs of 33.6 (`decide2/run_T2.sh`), the library pair.
- The entries of strengthening as safe introduction rules whether new or not (11.1): decided, not implemented.
  `visit_entries` (`concept_reasoner.ML`, line 6557 at 0442a5d): `results` in place of `filter #2 results`; the comments of `visit_entries` and `take_in` follow.
  Tests beside `tests/Item_Rules/Own_Steps_Companion.thy`; the probes to port are `concept_reasoner_next/p3_intro/probes/m1_*.thy`.

### 38.2 补全的施工次序

0. 准备（concept B1，与 concept A1）：
   - 待补的声明的记录；等式自带的条件前提都放在前面；"用户标为不安全的规则补出来的仍不安全"那一行的修正；从常量查到规则的索引；
   - 深度规则（32.3，连同那里的两个例子与"同一个命题一条开着、一条关上的合并，两种声明次序"的测试）；补出来的规则按声明的种类存（32.4）；合并时的跳过（32.6）；
   - `through_body` 标记：导入那边在第 1 步之前交出，补全读它；
   - 向前作用的规则经同一遍补全作用在补出来的规则上（32.5），必测 `hd` 加 `derived (FG ?k) = FG (Suc ?k)`。
   - 这一步已提交；向前作用的规则那一项里，introduction rule about an arbitrary structure 的已提交（`contrib/concept` b70abbc），
     user-registered entailment 的已提交（6af53be），向前用的规则的已提交（遍历里的那一部分 5a12fab，补全、合并与删除 24d302a）。
     "必测 `hd` 加 `derived (FG ?k) = FG (Suc ?k)`"有两个测试：带一条别的前提的规则（`Late_FG_World.thy`）；`hd` 本身作 entailment 的那一个（四种先后，24d302a）。
1. 由 projection 的定义式读出的等式与映射的 field 的等式喂进补全（concept A1 与 concept B1），由类型层给出等式。
   - 测试：原型的 60 项；登记与合并时刻的测试；每对声明种类的先后测试（以证得出的目标为准）；每种等式的删除测试；"拆"对"不拆"的对照里属于这一步的几项（38.4）。
   - 打开之前在替身库与同态层级上量：最大的 concept 定义 1 秒报警、绝不超过 10 秒；
     宽 `where` 的合成世界里每个 concept 花在对不上的 field 候选上的时间，超过约 100 毫秒先经 net 匹配；
     最挤的键下目标的时间，超过 1.5 倍先建键里的索引；一条规则从一个声明得到的最多补全条数，超过约 1000 报给作者。
   - 量到的（基准是同一棵树上不喂 concept 的等式时，同一次构建里轮流量）：最大的 concept 定义 0.97 秒（基准 0.87 秒）；
     宽 `where`：一个 concept 8 个映射的 field，对不上的候选共 100、1000、10000 条时多 6、61、389 毫秒，约 2000 条以内不到 100 毫秒，所以打开时不建 net，
     第 4 步打开之前与第 5 步各再量这一行，超过了再建；最挤的键下 1000 条补全时目标的时间 1.0 倍；一条规则从一个声明至多得到 4 条补全（合成的形状见 32.3）；
     theory 开头的合并补出的新组合花的时间是在声明时补它们的 0.97 倍。
   - 真实的库里各 view 上的条数在第 5 步量（那时才有移植过来的库）；打开之前以替身库上的数代替（表 1.42–1.48 倍）。索引的维护随第 4 步的量一起给一行。
   - 这一步已默认打开并提交，没有开关。导入那边的对照检查与"导入在 view 处不再做 concept intro rule 的副本"由导入那边做（E 区文件"还没有实现的部分"）。
2. simp 规则进 simpset 之前先化（concept A1），与第 1 步并行（类型层文件）。
3. theory 层的工具规则记成 concept 的表里的 note 的钩子；块在自己的结构变量上导入一次（concept E；E 区文件）。两者都要改 concept 的 Isabelle 树。
   - 这一步已提交；剩下的只有 E 区文件第 14 节里在第一个移植过来的库上量的那几项，随第 5 步。
4. 实例的 source 的等式喂进补全（concept A1、concept B1、concept C）；concept A1 建键里的索引（这一步打开之前必须有，交回能匹配目标的全部规则、次序照旧；匹配照 5.1：只实例化规则的变量，目标自己的 schematic variable 固定）。
   - 索引与每个键里的表并存：键里的条按结论的 structure term 分组，一个 Pure `Net` 里每个 structure term 存一次；
     每组的条按定理的次序排（同次序时按命题降序），组变了以后第一次读时排，排好的存着给以后的读用。
   - 读的时候先把目标的 structure term 化成 β、η 范式，在网里取能匹配的组；theory 的部分按次序一条一条交出，上下文的部分的几条排好后合进去（两条定理同次序时 theory 的在前），
     读的一方停下就不再往下读这个键（5.1）。交出的条与次序与整键读出、再按定理排序时相同
     （量到：十个测试 session 里每次读都与整键读比较，300 个实例的世界与十份替身上每条 entry 的结论各比较一次，都没有不同）。
     `concept_fact_trace` 打开时整键照今天读，15.2 那几行照旧印。（代价见文末第 27、28 项；只在类型上或 λ 里面不同的规则那一点还开着，未签清单第 5 条）
   - 键里的索引已建好、已提交（在第 1 步打开之前）。
   - 在 38.3 的材料上量 38.3 的门槛，也量实例的 source 的等式与 selector 的值；过 38.4 第三项里 300 个实例的那一半。
   - 导入那边的对照检查之后，selector 在实例上的值也喂进补全（33.1），已做、已提交（contrib/concept 35330a6）；导入在实例处不再做 concept intro rule 的副本，是 E 区的下一步。
   - 报告：整张 import 图上 theory 开头的总时间；一条规则从一个声明得到的最多补全条数。
5. 第一个移植过来、带 AoA 写的证明的库上，全部重量一遍；数一数晚声明的普通的 extraction rule 会碰到多少。

### 38.3 第 4 步的门槛（指引，不是死线）

材料：用一个生成器造十份替身，每份的 concept、view、实例、规则的个数取自 E 区量过的十个库中的一个，其中照 HOL-Algebra 的那一份就是合成的替身；
实例带 source、带条件、在 concept 里，规则按 concept 前提的条数分，这些形状十份都一样。
E 区原有的十份库的替身是在 AFP 的 heap 上用 locale 代替 concept 做的测量，不是 concept 的 theory，跑不了这一步，库里也没有 source，所以改用生成的。
第一个真正移植过来的库到了以后在第 5 步重量。
补全全开、导入退下的副本扣掉；基准是同一棵树上全部关掉时；另列一栏"只开 concept 的等式"。

| 量什么 | 门槛 | 超了怎么办 |
|---|---|---|
| intro table 的 static part | 基准的 3 倍以内；超过 2 倍就把数告诉作者 | 退路 |
| 声明一个实例多花的时间 | 中位数 100 毫秒以内；超过 1 秒报给作者；绝不超过 10 秒 | 退路 |
| 登记一条规则多花的时间 | 中位数 100 毫秒以内；超过 1 秒报给作者 | 退路 |
| 最大的 concept 定义 | 1 秒报警；绝不超过 10 秒 | 退路 |
| 最挤的键下目标的时间 | 基准的 1.5 倍以内；典型证明的重放 1.05 倍以内 | 键里的索引不够时再看 |
| 键里的索引的验收 | 合成世界里，一个 view 上有 source 的实例从 10 个到 1000 个，一个键下目标的时间在约 1.1 倍以内 | 改索引 |
| theory 开头的合并 | parent 都已补过时一条不补；真正的合并只算新的组合，不超过在声明时算它们的 1.2 倍 | 不打开 |
| 功能 | 对照检查；每对声明种类的先后测试；38.4 第三项 | 不打开 |

退路依次：只给导入自己打开的与用户打开的实例喂 source 的等式；仍不行，导入继续在实例处做副本，作为两条路报给作者。

第 4 步量到的（2026-12-13；倍数是同一次构建里开对关）：
- 静态部分 1.36–1.63 倍（38.4 第三项）；声明一个实例中位数多 1–2 毫秒；登记规则中位数不变；典型证明的重放 1.007–1.022 倍。
- 最挤的键：300 个实例的世界键 `Zm` 下 602 条，有了 5.1 的扫描与 38.2 第 4 步的分组之后，目标 0.62–1.01 倍（之前 2.7–4.7 倍，几乎全花在读键上）；
  十份替身上开关都证得出的目标 0.58–1.22 倍；只有开了才证得出的不可比。超出的只有 Jordan_Hoelder 替身两个开关都证不出的目标（7.6、8.4 倍），作者接受（第 39 节）。
- selector 在实例上的值（33.1；十份替身，同一次构建里第 4 步对第 4 步加 selector 的值，机器负载 14–16）：声明一个实例中位数多 0.9–2.0 毫秒、最多 10 毫秒；
  整段重放 0.99–1.02 倍；证得出的目标与表里的条目都不变（替身的规则很少写到字段的值）。

整张表在 `contrib/concept` d325747 上重量了（concept B1 2026-12-18，`concept_B1_forward_half_2026-12-10/table_38_3_2026-12-18/results_4078.md`；
同一次构建里补全开对关，轮流，单线程，不含 GC 的 CPU，8 轮，量时 1 分钟负载 1.1–1.6；量的程序留着，`port/forward_c/measure_38_3`，树是参数）：
- 都在门槛之内的：静态部分 1.33–1.62 倍；声明一个实例中位数多 0.19–0.42 毫秒（300 个实例的世界 0.55，单次最多 5.6）；
  登记一条规则中位数多 −0.01–0.04 毫秒；最大的 concept 定义 0.08–0.20 秒；最挤的键 0.99–1.03 倍；重放 0.99–1.02 倍；
  键里的索引 1000 个实例对 10 个 1.02 倍；parent 都补过的 theory 开头补 0 条。两种设置下结果处处相同。
- theory 开头的合并对在声明时算（门槛 1.2 倍）：补出的条目处处与一次登记同样的规则时相同。真有活的那个世界（300 个实例，3000 条，多 239 对多 232 毫秒）1.03 倍；
  两份替身超出（1.61、1.48 倍，多 21.4 对 13.3 毫秒、9.6 对 6.5 毫秒）：分母是几百毫秒的总数相减再相减，concept B1 读成量法的噪声。
- 很宽的 `where`（38.2 第 1 步那一行）：每个 concept 多 1.5、20.0、206.7 毫秒（100、1000、10000 个候选；第 1 步时 6、61、389）。
- 第 4 步欠的两个数：十一个世界的 import 图上 theory 开头合起来，关 2786.0、开 3157.2 毫秒（1.13 倍；图是材料的，不是库的）；
  一条规则从一个声明补出最多的条数：声明时 1，登记时 2–4，合并时 2–6，300 个实例的世界合并时 300。

### 38.4 补出来的规则拆与不拆的对照

每一项都是"拆"对"不拆"的对照，按声明的种类判：哪一种声明补出来的规则不拆时丢了目标，那一种声明补出来的照旧拆（32.4）。
唯一的例外：第 4 步对 source 的等式与 selector 的值补出来的单独判（32.4）。
1. `rewrites` 补出更强的 concept、落在 view 有 source 的实例上的情形，加上原有的 108 项检查（照 32.3 改过的）。第 1 步、打开之前。
   结果（测量）：实例的声明不拆时丢目标：view 有 source 时更强的 concept（`comm_monoid zm`）证不出；
   108 项检查的表里少一条只有拆才存下的 `pa imon ⟹ mon imon`，它也证不出。所以实例的声明补出来的照旧拆。
   concept 的声明补出来的不拆时没有丢目标，表里也没有少一条，所以只存它自己。
2. 这两种规则与向前用的规则经同一遍补全作用在补出来的规则上，两种先后都测。这两类规则做进去时。
   另查晚声明的向前用的规则的产物照拆：存着 `P ⟹ group (prod (group.nrm zG zN) zB)` 之后才声明 `pg`，要有 `P ⟹ group zG`。
   另查向前用的规则先于 concept 声明与后于它声明两种先后：它在 item rule 上的产物相同（第 26 节）。
3. 带 destruction lemma 的实例（第 1 步、打开之前），与 300 个实例的世界（第 4 步用去掉 `fdu`、`Lp` 的那一套；带 `fdu`、`Lp` 的随第 2 项）。
   前一半的结果（测量）：实例在 concept 里、有 ambient 时，实例的声明不拆就丢了 ambient 给的 fact（`group zG`），同第 1 项的结论。
   后一半的结果（测量，第 4 步）：300 个实例的世界与十份替身上，只有拆才得到的条（每处 0 至 290 条）在只存它自己时全都证得出，0 条丢了；
   所以 source 的等式补出来的只存它自己（32.4）。替身上 intro table 的静态部分因此是基准的 1.36–1.63 倍（拆时 1.76–2.70 倍）。

## 39. 第二部分已接受的代价

fact 怎样进来、item rule：
1. 陈述的假设上写了 `[concept_intro]` 时当场拆，TAT 每次求值都付这份工夫。
   每次 `using`、`from`、`with` 多一次便宜的判断（命题里有没有 concept fact），真有 concept fact 的才拆（第 22 节）。
2. item rule 带来的：数到的目标与 activation 变少；trace 里出现 item rule；实例上没改写的写法多一个目标；前提只经另一条 item rule 才到时每步多一个目标；
   照第 26 节的数法，默认距离上限处丢的目标；删掉一条登记的规则，它让 activation 跳过的条也一起没了。
3. item rule 一侧的五项：闸预测错时记在被跳过的条名下的被上限拦下的工作碰不到（向前的那一半同此）；
   被声明处上限拦下的一种很窄的形状在证明里不再补出（第 26 节）；并列解的先后变；被跳过的条不存；
   带别的前提的 item rule 上，被改写的 concept fact 前提作为目标提出时多两个目标（它与它的 selector-normalized form 各数一个；第 27 节；
   原写"多一个"，2026-12-17 照测试数到的改，向作者报告）。
4. 给目标的 schematic variable 找值与在 activation 时存下相比的差别（第 26 节）。

规则：
5. 向前用的规则：每次 activation 多查一次；晚声明时要走存着的规则补全，theory 开头 parent 的规则不同时再走；第 28 节列的三种情形下结果随声明的先后不同（另一种只有表不同）；
   补全可能让一个循环多转一圈。
   站在带前提的定理上的条，表里已有时也照取，后来的遍历走到同一条时这一批再做一次（时间见本节第 34 项）。
6. 结论以常量开头的引理（`center_comm` 一类）的结论不会自动成为上下文里的 concept fact（第 28 节）。
7. introduction rule about an arbitrary structure 带来的、用户看得到的变化（第 29 节）：多出的工作可能让一次调用撞上限；trace 与推导里出现它们；解会变；
   `!` 规则用得上时 obligation 在 `concept_instance` 里原样留下；判 ambient structure 的前提依赖声明的先后；structure term 是 schematic 的目标不经这些规则证。
   theory 里存下的、被上限拦下的工作接着做时，循环可以多转一圈（第 34 节）。
8. 导入不随 user-registered entailment、也不随 introduction rule about an arbitrary structure 走：`ufield` 的工具规则（如 `[simp]`）
   在只经 `fdu` 才是 `ufield` 的 `Zr: domain` 上没有副本；`[concept_intro]` 规则由补全带到（31.7 第 12 项）。

向前的那一半（基准：没有这一半的代码，同一次构建里比，本机一个线程；括号里是现行写法重量的数，都比签的小）：
9. 31.7 的各项差别。
10. 有规则但这次交的 fact 一条都取不到：在离散之内（`ufield Zr` 233 → 236 微秒，`domain R` 26 → 27 微秒）。
11. 变量上取到而没事做（交 `domain R`）：挂 `fdu`、`Lp` 26 → 50 微秒（44）；`ring` 名下挂 1、4、16 条 27 → 62、108、374 微秒（54、87、233）。
12. concept 前提都写在取出的结构上的规则（交 `domain R`）：挂 1、4、16 条 27 → 77、205、1660 微秒（57、101、321）；取到的规则数仍随条数平方涨，多半被比头便宜地挡掉。
13. 多出的条里不带标记的：265 → 318 微秒。
14. 真有条被改写的地方：声明 `Zr` 1252 → 1428 微秒；交 `domain (Zp c)` 703 → 915 微秒；目标 `comm_group (units Zm)` 原来 125 微秒证不出，之后 591 微秒证出。
15. `hd` 的环在循环探测做出来之前只由上限停：变量上的 `group G` 23 → 1941 微秒（上限 100）、593 微秒（上限 50）。
16. 补全（300 个实例，先声明 `fdu` 再声明 `Lp`，再到两个合并的 theory 的开头，四步合计）：56.5 → 577 毫秒（419.4）。
17. 第一条前提对上的那一路：变量上只交 view 上的 fact 97 → 126 微秒；挂 16 条写在取出的结构上的规则时 116 → 1960 微秒。
18. 整段重放 104 项：63.17 → 66.72 毫秒。
19. 比标准做法慢的三处：用到存下的条的目标多一步（618 对 762 微秒）；view 被改写的实例上挂 16 条写在取出的结构上的规则（交一条 fact 949 对 3784 微秒）；
    补全的两步（晚声明 `Lp` 93.7 对约 180 毫秒；一个合并的 theory 的开头 156.8 对约 225 毫秒）。别处都比标准做法快，四步合计也快。

补全，功能上的：
20. 不同声明的等式不在同一条规则的两个互不相干的变量上自动组合（32.3）。原来两个实例的 `rewrites` 等式落在一条规则的两处时会组合
    （`pa imon ⟹ grp (gprod int_units int_center)`），现在不存。
21. 用上一个实例的等式以后就到此为止；一个实例套在另一个实例的参数上不自动做（32.3）。
22. concept 的声明补出来的规则不拆（实例的声明补出来的、用了 `rewrites` 等式的照旧拆，32.4），搜索要多走一步。默认上限下在跑过的材料上没有丢目标；
    在很紧的上限下（距离 3、leap 2）有深层目标证不出：一份替身库 522 条中 27 条、另一份 2000 条中 200 条；同态层级上有 2 到 5 个带条件的回答没了。
    并列解的先后可能变。
23. 导入退下之后，补出来的规则的第一条前提是 view 上的 fact，搜索又多一步（33.3）。
24. 原来证不出的目标，现在可能给出带条件的回答。
25. 32.9 列的仍不补的各项（其中"binder 下的出现"与"只经一条早先的关系 fact 才到得了的"两项见文末第 14 项）。
    其中这两种规则只给 activation 读的那几条不与等式一起补：concept 前提都写在取出的结构上的规则，在结构本身上没有走到过 concept fact、
    第一条前提里的 view 又被由 projection 的定义式读出的等式改写的地方，向前的那一半不起作用（标准做法也没有）。
    `D t` 与 `D` 的列表里有规则够得着的条照旧证得出；没有 item rule 的条、带别的前提的条、向前用的规则在 `D t` 上的产物得不到，
    要用户把 `D t` 陈述出来交给包（31.3 末条）【作者 2026-12-14 06:32:29 UTC 签】。
    第 27 节做出来之后这一项变小：带别的前提的条里有自己的规则的，从 `D t` 向后用那条带 `Q` 的规则够得着；得不到的只剩登记不了规则的那些
    【concept B2 2026-12-17 记，照第 27 节；concept B1 的实施计划的评审指出】。
    其中向前用的规则的第一条前提不与等式一起补：第一条前提里有 view 的规则（`Fg: monoid (group.monoid ?G) ⟹ Pg ?G`），
    那个 view 在走到的 fact 里被等式改写了的地方不起作用（标准做法也没有）：实例 `Z7` 上、`group_hom.GA h` 上都得不到 `Pg …`，变量上照常。
    它在写在变量上的规则上的产物里拆出的、头是常量的 concept fact 照旧证得出；关系 fact 本身、写在结构本身上的 concept fact 得不到。
    补救：第一条前提写在结构本身上，或标 `[simp]`，或按名字用（第 28 节）【作者 2026-12-14 09:12:41 UTC 签】。
26. theory 层用户写的 `[concept_intro]` 规则里形状不合的（两条以上 concept 前提等）不成为 concept 的表里的 note，
    对它们只剩照原样交给 `concept_fact`、`r[of_concept …]`、写进块或 `(in C)`。
27. 在带 `assumes` 的无名块里声明的这两种规则，块的各层为它补全，但存下的只在导出的假设证得出处有用（32.7）。上限与循环的边上，补过的块与新开的同样的块所含的可以不同。
28. 合并时跳过 parent 补过的，表里可以少一条（32.6）。
29. 按名字用原规则（`rule`、`OF`、`subst`）对 simp 化过的项对不上，要写 `r[xOF …]` 或 `r[of_concept …]`；没挂任何声明的 lemma 不得到副本。
30. 几处小的：`rewrites` 补全的标记不跟着原规则后来的加强走；带用户前提的等式丢掉共用实例的补全；证明遇到没完没了的存下的工作时每个证明都重做到自己的上限；
    与 `simp del` 不同的三处 warning；删掉较强的规则后留下的那条带着较强的标记；
    simp 的本地假设里同一条 fact 被两条前提各拆一次，还要另一条前提的那一项停在收进来时的样子。

补全，时间上的（基准：同一次构建里把这一项关掉时；"一次性"指付在定义 concept、声明实例、登记规则、theory 开头时，不在证明里；
前五行与合并那一行是第 1 步的树上量的（有深度规则与键里的索引），机器较忙，绝对时间是上限，同一段文字在同一次构建的几次重放里可差到 8 倍；其余几行来自没有深度规则的原型）：

| 项 | 量到的 | 性质 |
|---|---|---|
| 由 projection 的定义式读出的等式喂进补全（不拆） | 定义 `group_hom` 67.6 → 69.1 毫秒（7.8 万条对不上的规则时）；三个替身库的重放 ×1.05、×1.09、×1.11；表 ×1.42–1.48 | 一次性 |
| 同上，压力测试：780 条规则提到 `group.monoid` | 定义 `group_hom` 64 → 269 毫秒；表 ×3.8 | 一次性 |
| 每补一条 | 计算 0.13 毫秒（原型上 0.12–0.25 毫秒） | 一次性 |
| 定义带由 projection 的定义式读出的等式的 concept 时与有待补声明的 theory 开头时扫整张表 | 有了从常量查到规则的索引，不随表长：7.8 万条对不上的规则时 tower 的五个定义共多 7 毫秒 | 一次性 |
| 证明里，目标在自己的键下 | 有了键里的索引，一个键下 0 到 1000 条补全时目标都是 104–125 微秒（1.0 倍）；别的键不变 | 每次都付 |
| concept 的声明补出来的不拆使路径变长 | 原来直接对得上拆开存下的那些目标，搜索时间 +2%（同态层级）、+16%、+21%（两份替身库）；补出来的规则本身作为目标快 2–4% | 每次都付 |
| theory 开头的合并 | 一个 parent 时一条不补；780 条规则与 tower 在两个 parent 时补出 2340 条、多 291–294 毫秒，在声明时补同样的组合多 303 毫秒（0.97 倍）；7800 条对不上的规则时没有差别；每个 parent 不同、有待补声明的 theory 各付一次 | 一次性 |
| 块里的这两种规则 | concept 自己的块 0.78 → 0.94 毫秒；一层 20 条实例假设 1.49 → 14.13 毫秒；三层每层 20 条 3.61 → 63.80 毫秒 | 一次性 |
| 删除一条规则 | 把表扫两遍，每 1 万条 0.72–0.95 毫秒 | 一次性 |
| 第 4 步：最挤的键下开关都证不出的目标 | Jordan_Hoelder 替身两个目标 19 → 160、18 → 137 微秒（8.4、7.6 倍；键下的规则 1 → 26 条，其中 concept 对得上目标的 8、7 条各把证不出的前提提成目标，每条约一次小的失败搜索；替身随机生成的前提证不出，与 Jordan_Hoelder 本身无关）；证得出的目标都在 0.58–1.22 倍之内（38.3）；作者 2026-12-13 接受 | 每次都付 |

缓存：
31. 37.1 的已知的限制；不另设已证 fact 的表带来的极少数不同结果；键里前提列表连同分批记录比，比原先倒放各批时细，只会少命中（37.1"四件事"的第四件）。
32. 开不开缓存结果可能不同的情形：37.1 列的例外（第 16 节第 8 项那三种，加外面的工具从上下文的名字表里取的名字）。

搜索：
33. 目标的键下的规则按定理的次序取，遇到第一条能当场关掉目标的规则就停（5.1）：它后面的规则不造步、不记进目标数。
    记的数只会比整键造步时少，所以原来没撞目标上限的调用结果不变，原来撞了的现在可能走得更远（推断；测试里没有不同）。作者 2026-12-13 认可。

向前用的规则与 user-registered entailment，时间上的：
34. 量到的（`contrib/concept` da50cc3，本机，机器负载 2.4–3.5；一个进程里各种设置轮流跑 8 轮，CPU 时间不含垃圾回收，每个动作的毫秒数，
    中位数，括号里是最小值；基准各行自己写明；原始输出 `concept_B1_forward_half_2026-12-10/measure_d_2026-12-16/run_measure_d_3918.out`）：
    - 没有向前作用的规则的 theory 里，向前的那一半不跑。三种都记在 theory 的同一处，有一条就跑：
      user-registered entailment 登记时与 introduction rule about an arbitrary structure 一样记进去
      （`contrib/concept` 3eb5120 的 `complete_rule`、`has_forward_acting_rules`；`Late_World` 里 entailment `Ecg` 的那一遍存下了条目）。
    - 声明一个 concept（`gm`，6 个 item；基准：没有记下向前用的规则）：153.8（147.6）；记着 4 条、5 条哪条都对不上的 155.4、155.2；
      再加一条对得上的 152.6。分不出。
    - 交一条 fact、记着的向前用的规则一条都对不上（基准：没有向前作用的规则，向前的那一半不跑；后面依次是 1、4、16 条）：
      变量上的 `ufield R` 0.065（0.057）→ 0.077、0.093、0.124；`comm_group (ring.add Zr5)` 0.220（0.200）→ 0.293、0.232、0.323（最小值 0.214–0.219）；
      `domain (f Zr5)` 0.209（0.196）→ 0.226、0.230、0.234；`comm_group G` 0.079（0.057）→ 0.092、0.090、0.100。
      每次交 fact 多 0.01–0.03 毫秒，量得出。
    - 一条对得上的规则（`ufield R` 与 `ukm`，它在一条被跳过的条上给出 `kmon (ring.monoid R)`；基准：没有 `ukm`）：0.112（0.062）→ 0.302（0.235）。
    - 最挤的键（`Zm`，602 条）下的目标，另有 0、1、4、16 条不相干的 entailment（基准：0 条）：`monoid Zm` 0.128、0.140、0.153、0.155；
      `comm_monoid Zm` 0.131、0.168、0.132、0.148；`comm_monoid (ring.monoid Zr5)` 0.270、0.290、0.297、0.281；
      证不出的 `kmon Zm` 0.848、0.958、0.916、0.902。都在波动之内。
    - 合并两个 entailment 不同的 parent 的 theory 的开头（基准：parent 没有 entailment）：最小值 67.3 → 68.9（各 1 条）→ 69.9（各 8 条）；中位数波动太大，不用。
    - 整段重放 104 项（基准：`fdu`、`Lp`、`cg`，没有这两种）：176.4（166.1）；加向前用的规则 `ukm`、`ucm` 176.0（169.7）；加 entailment `cga` 171.2（159.7）；
      两种都加 185.1（166.5）；没有任何向前作用的规则 169.0（162.5）。每一项在每种设置下结果相同；差别在 ±5% 的波动之内。
    - 300 个实例的世界（基准：这两种都没有；后面依次是加 `ukm`、加 `cga`、两种都加）：晚声明 `fdu` 91.5 → 132.5、91.3、143.1；
      再晚声明 `Lp` 157.0 → 201.4、163.0、210.8；theory C 的开头 74.7 → 76.7、72.6、76.4；theory D 的开头 251.9 → 303.2、264.8、313.1。
      `ukm` 在 300 个实例上都对得上（条目 1510 → 1811），多出的 40–50 毫秒是 300 个产物的工作，不是一条对不上的规则的开销。
      `ukm` 自己晚声明（走 300 个实例，每个都用得上）：118.5 毫秒，在 `fdu` 之后 148.8 毫秒。
    - 对照事先定的标准（没有这种规则的 theory 不变；38.3 的各行守住）：没有这种规则的 theory 里那一半不跑，声明与重放分不出；
      38.3 的各行里用得上的两行守住（典型证明的重放 1.05 倍以内；登记一条规则多花的时间在 1 秒的报告线之下：
      最贵的是在 300 个实例上都对得上的 `ukm`，118.5 毫秒，每个产物约 0.4 毫秒）。
    【concept B2 2026-12-16 定：接受；向作者报告，作者可推翻（数字 concept B1 已向作者报告）】
35. 块里删掉一条普通的 `[concept_intro]` 规则，而这一层自己交来过同一个命题的带前提的 fact 时，这个块里包不再用这条规则，
    新开的同样的块用（32.7）。补救：删除之后把块重新开一次。用构建做出来了（测试 `Late_Block_Put`，32.7）。
    【concept B2 2026-12-16 定：接受；向作者报告，作者可推翻】
36. theory 里交来 fact 时的例外与块的层上判"theory 有没有这一条"用同一个判断，跟着补全走（第 25 节、32.7）：
    层上只在 theory 本来盖得住、来源里又没有交来的与别的规则的那一次放置上，每个补全的来源多查一次 theory
    （theory 里的那一份在文末第 37 项）；块里每删一条规则把这一层的来源记录扫一遍。
    量过了（concept B1 2026-12-16，量法与文末第 37 项相同；不含 GC 的 CPU 毫秒，8 轮里最小的；
    三种设置依次是：层上不记来源也不用这个判断、只记来源、两样都做）：
    开块与陈述（1 条或 20 条假设，在变量上或在 theory 只因 `Ecg` 才有它们的条目的实例上）分不出，如 20 条在实例上 56.1、55.4、58.0；
    块里的一个证明 0.29、0.15、0.20；在带 20 条 fact 的块里删 `Ecg` 2.17、1.46、2.18，删 `Lc` 2.63、2.65、2.87。
    量得出的只有一处：块的 20 条 fact 经 `notes` 进来、theory 只因 `Ecg` 才有它们的条目时，这个判断让层写下自己的 40 条；
    之后在块里声明一条这两种规则（`Lc`），层要把这 40 条也补一遍：46.6、45.7、56.4（多 9.8 毫秒，21%，每条约 0.25 毫秒）。
    只付在这样的块里声明规则的那一刻，证明里不付。
    层上判盖不盖得住时只数安全标记够强的来源（32.7）：不多查，只在够强的安全标记全靠这两种规则时多写一条。
    隔着一步补全才变弱的安全标记不管：删除之后这一层的那一条可以比新开的同样的块里的弱，条目还在。
    【concept B2 2026-12-16 定：接受；向作者报告，作者可推翻】
37. 关系那一路放产物（31.2、31.3，每一层，连同碰到；`contrib/concept` 74b2714）。
    量到的（concept B1 2026-12-23，cslh19，不提交的 session `C_Rel_Cost`，concept 的 Isabelle 树 67a3194；
    不含 GC 的 CPU 微秒，8 轮各 200 次调用，每次的中位数，括号里是最小的一轮；左边是同一份代码、不放产物）：
    - 交来或声明一条填得进 `L` 第一条前提的关系 fact：证明里交 `q c` 36.5（34.9）→ 187.6（144.6），交 `A ⟹ q c2` 24.3 → 124.1，
      交 `p c3`（`qI` 由它做出 `q c3`）85.4 → 177.3；
      theory 里 `declare qc [extract_concepts]` 41.2 → 199.0，`declare qud [extract_concepts]` 218.7 → 286.1。即每次多约 0.07 到 0.16 毫秒。
      交来一条用不上这条路的 concept fact（对照）38.0 → 38.0。
    - 用得上产物的目标变快：交 `q c` 之后 `concept_fact` 证 `ring c` 465.2 → 167.1，simp 570.6 → 321.7；
      `concept_fact` 证 `p c3 ⟹ ring c3` 原来证不出（823.9），现在证出（491.2）。证不出的 `uring c` 359.2 → 362.3。
    - 变慢的一处：simp 化 `p c3 ⟹ comm_group (ring.add c3)` 645.4 → 898.1：simp 的 handler 每次调用都把前提交来一次，每次都放一次产物。
    - 整段重放 104 项（`MD_4_Replay`，`Inst_Proofs`，8 轮；第 34 项的五种设置）：放与不放各在 ±2% 内；
      两边都没有一项失败，各自五种设置之间没有一项结果不同。
    - 碰到量不出代价（concept 的 Isabelle 树 3d573a9，有碰到与没有各 4 次构建交替；四次构建的中位数取平均，各行相差不到 2%；
      重放同一版本的各次构建之间就差到 20%）。
    - 原始输出：`concept_B1_mepo_2026-12-20/product_timing/`、`meet_timing/`，与第一对构建的 `meet_cost_{cprod,cmeet}.out`、`meet_replay_{cprod,cmeet}.out`（不提交）。
    【每一层放产物：作者 2026-12-23 04:49:59 UTC「按 Fable 建议来」；碰到：08:07:29 UTC「1(1) 准许」；提交：09:36:56 UTC「1. 准许」；
    这些数由 concept B2 写入，向作者报告，作者可推翻。】

simp 里的规则条件：
38. 第 16 节第 32 项也落在第二部分上：变量不都出现在被改写的项里的条件，表里带前提的规则都不再给它；带前提的 fact 只在搜索之外给（8.2 的例外）。

A fact formed while a concept-fact condition stays open (section 25a); numbers from the prototype, to be measured again on the real change (38.1):
39. A fact formed while n such conditions stay open gives up to 2ⁿ − 1 further facts, each activated: the hand-over of a toy fact costs 4.5 → 8.3 ms with two, 6.0 → 35.1 ms with three;
    with one the difference is within the spread between rounds (2.49 → 2.19 ms, medians 2.62 → 2.74); none open: 0.60 → 0.58 ms
    (CPU without GC, minimum of 8 rounds of 20, load 9–11; baseline the same hand-over without section 25a). `concept_extraction_limit` bounds it.
40. While the condition is unknown, a goal under the key of such a rule pays one failed search of the condition: 0.45 → 1.08 ms on the toy.
41. On a theory a theorem that is taken apart while a condition of its form stays open has its conditional form as a part beside the completion: one entry with two sources, the count of its traversal 2 → 4 or 5.
42. Where one hand-over gives both the fact and what closes its condition, the rule with the condition in front is stored although nothing needs it.
    【39–42: accepted by the Fable agents by the owner's delegation (2027-01-01, 2027-01-02), shown to the owner 2027-01-02】
43. A rule with a concept-fact premise added by `[concept_import_simp]` is completed against (33.6): 0.23 to 0.27 ms and one entry for each stored entry that it meets
    (12.2 → 38.1 ms at 100 entries), 0.14 → 0.18 ms where it meets none; a rule registered later that it meets 1.54 → 1.93 ms, a theorem 0.71 → 0.88 ms;
    while its condition is unknown, a goal under the key of such a completion 0.33 → 0.38 ms
    (CPU without GC, minimum of 8 rounds of 20, load 5.3; baseline the same call without this completion).
    【signed by the owner 2027-01-02 「可以」】
44. The library (`tasks/FLT/Algebra` chain): no cost; no fact with a condition left open in a proof, a block, a statement or a simp premise, the same results and entries in every mode.

The entries of strengthening as safe introduction rules whether new or not (11.1); numbers from the prototype switch on the stand-in tree, to be measured again on the real change:
45. A visited fact passes one more rule to `Classical.addSIs` for each entry of strengthening without premises that the table had.
    Where the context has the rule already, nothing is measured (the hand-over 15.2–15.3 → 15.3 µs); where the rule is added, 47.8–49.1 → 52.6–53.0 µs (634 classical declarations before).
    One fact that is a conjunction of n facts, each adding one rule: 6.38–6.61 → 6.68–7.10 ms at n = 50, 19.28–20.09 → 19.30–20.80 ms at n = 100.
    With those 100 rules more (833 → 933 declarations) `fast` and `blast` take the same time on a goal they prove (21–23 µs, 56–60 µs) and on one they do not (21–23 µs, 32–35 µs).
    (CPU without GC, minimum of 8 rounds of 20 calls, four passes, load 2.5–3.2; baseline the same call with the entries added only where new.)
    The library (`tasks/FLT/Algebra` chain and the `use` goals): of 1247 visited facts the rules differ at 2, both in the context already; the same 57 failing commands;
    109.1 and 99.8 s before, 109.1 and 95.3 s after (elapsed, 4 threads, load 3.5–4.4; two runs of one setting differ by 9 to 14 s;
    another session's jobs ran beside them without the lock, 05:07–05:19 UTC, so these times are disturbed and do not count; the counts do not depend on them).
    【accepted by the Fable agent by the owner's delegation (2027-01-02); shown to the owner, writing approved 2027-01-02 「可以」】

## 40. 给 template rules 包的三个字段

- template rules 包（`contrib/template_rules`）经 `optional_feature` 取 concept 的记录 `Concept.template_rules`
  （`Concept.thy` 末尾的 `provide_feature`）；记录有五个字段，B 区的是下面三个，`block_of` 与 `open_block` 是 A 区、C 区的。
- concept 依赖这个包：session `Concept` 的 `sessions` 里有 `Template_Rules`；循环检测的模块只留包里那一份（38.1）。
  方案 `CONCEPT_TEMPLATE_RULES_RECORD_PLAN.md`，评审过；其中的几处选择由专门的 Fable agent 代作者定，都已报告作者（TR1 至 TR5）；
  `contrib/concept` 32fc47a。
- theory 开头：登记 `Concept.template_rules` 的同一个 `Theory.setup` 也把包的补全（`Template_Completion.complete_at_begin`）登记在 concept 自己的
  六个 `Theory.at_begin` 函数之后；包自己的登记在有这份记录的地方什么都不做。所以合并时实例照 concept 在 theory 第一条命令处已有的做出，
  与线性导入相同。补全只做一次，所以 concept 的这些函数跑一遍就得把 concept 在那里的活做完；以后加的函数也要守这一条。
  记录不加字段。
  【作者 2026-12-29 在 B3 会话（B3 转述，它的第 29 问）「好，按你建议来」，`concept_B3_activation_2026-12-24/begin_loop_fable.md`；
  跑一遍就够的核对 `concept_template_rules_record/begin_once/REPORT_opus_2026-12-29.md`；方案 `CONCEPT_TEMPLATE_RULES_AT_BEGIN_PLAN.md`；
  `contrib/concept` f6a0532，与 template rules 包那边的改动一起落地】

### 40.1 `indexed_facts`

- 就是 `take_indexed`：包在上下文索引每一条 fact 的那一处调它，11.1 的钩子由包挂，concept 自己不再挂。
  `auto_concept_extraction` 开着时做 assumption destruction，关着时做 11.4 的登记。
- 选项关着（默认）时，只由证明里的普通 fact 陈述的 concept 前提留在实例上作条件，除非那条 fact 交给了包
  （`[extract_concepts]`、`using`；6.4、第 22 节）。

### 40.2 `post_processing`

- 包为每个实例调一个 morphism，作用在实例与它的 attribute 列表的值上；出错时给一条 warning，不做这个实例。
- 实例本身，在收到它的上下文里依次：
  1. 证掉不带 schematic 变量、concept 的搜索证得出的 concept 前提（`concept_fact_tac`，不实例化、不留条件）；
  2. 用 selector Simpset 改写，只在 `selector_has_extended_rule` 或 `may_rewrite` 成立时改写，否则原样；
  3. 剪掉变成 `True` 的前提；
  4. `keep_cases` 照 1、3 的填法留下 case 名与 consumes。
  【删去证得出的前提：作者 2026-12-25 02:19:40、08:41:51、09:18:33 UTC 在 B3 会话；case 名与 consumes：09:41:02 UTC「但这两件事是一定要修的」；
  改写：作者 2026-12-25 10:27:54、10:28:15 UTC 在 E2 会话「要」；先删后写是两种次序里省的那种（有下面的请求时两种次序给出同一条定理）；
  开关对 selector Simpset 的每一项都准，不改写的实例里的 beta redex 照留，与原版 Isabelle 相同（TR4）】
- 改写照做副本的那一遍提出请求：selector 等式的条件是 concept 谓词的 fact 时交给搜索证（第 6 节；concept E 的代价 4，作者签收）。
  例：`ring R`、`field F`、`rhom R F h`、等式 `field K ⟹ Units K = nonzero K`，"环同态把单位映成单位"的实例成为
  `?x ∈ Units R ⟹ h ?x ∈ nonzero F`，`simp` 用它证得出 `a ∈ Units R ⟹ h a ∈ Units F`（TR1）。
  代价：每个实例上、实例的前提没有陈述的每个这样的条件一次搜索；一条有 200 个实例的 fact 多约 40%（34.5–36.3 毫秒对 48.0–51.2 毫秒）。
- 只改实例本身：attribute 列表里点名的 fact 照存着的样子留下（TR2；B3 的 Fable agent 定的 list facts 同此）。
  丢的：`[OF field.one_Units]`、`[OF sub_mem]`、`[THEN conseq]` 碰到的部分被改写过时，那个实例给 warning、不做；办法见 40.4。
- 列表里的 term 照实例的结论改写：在第 1 步留下的前提之下（TR3）；设计 E 4.6「参数在规则的前提下改写，与副本的结论一样」对实例也成立。
  selector Simpset 没有 selector simproc 以外的过程、也没有 extended rule 时，先不带前提试一次，没调证明器就用这次的结果；
  这一判断与 reasoner 形成结论时共用 `Concept_Type.held_if_needed`。
  已知的限制：要与某条前提相同的 term，只在那条前提排在它改写所用的前提之后时才相同（设计 E 6.4 第 3 步）；副本同此。
- 与 `make_copy` 共用 `concept_type.ML` 的三块：带固定变量的静默改写（请求在这里提出）、剪 `True` 前提、在前提之下改写 term。
- 量到的（实际代码，CPU）：开关 0.6–1.9 微秒；跳过的实例整个调用 4–8 微秒；带 projection 的实例 38–65 微秒；
  库的规则各一次，448 条不跳过，中位数 201、平均 254 微秒，40 条改了。

### 40.3 `fitting`

- 对一条结论是 concept fact `C t` 的部分，给出第一条前提对得上它的全部规则，一次给全，每次调用规则与次序相同，不报错：
  - 到 major chain 上的 concept fact 的 `C ?x ⟹ A (V ?x)`，由沿 parent 边与登记的 entailment 的一次走法给出；
  - 到谓词 `concept` 的：`C` 不是 base 时只在 `t` 以下的层，是 base 时除 `t` 那一层外的每层；
  - 不给部分本身；第二种在前、自下而上，再第一种照走法的次序；不在 major chain 上的不给【作者 2026-12-25 03:35:44 UTC 在 E2 会话】；
  - 不是 concept fact 的部分：一次查找，什么都不给。
- 规则存在一份 `Generation_Cache` 里：键是 `C` 与 `t`、`b` 的类型的 owner，依赖登记的 entailment 的闭包与 theory，上限 256（TR5）。
  做一次 127–400 微秒（3 层 8 条到 6 层 17 条），命中约 1 微秒；移植过来的库上调用 2349 次、做了 15 次、没有重做，共不到 9 毫秒。
- 触发 `concept ?S`、`?S` 不是 concept 的类型时，每个 view 层一个实例：`cpt ?X ⟹ QA ?X` 在 `grp G0` 上给 `QA G0`、`QA (gm G0)`、`QA (ms (gm G0))`
  【作者 2026-12-29 03:12:51 UTC 在 B3 会话「可以，接受每层一个实例」】。

### 40.4 给用户的说明

- template rule 的 attribute 列表里的 fact 是它的名字给出的那条定理，每个实例上都一样；块里的 lemma 在那里是它的 global form：
  `OF foo` 把 `C G` 留作实例的前提；实例前面还带着块的前提、或改写改了 `foo` 碰到的那条前提时，给 attribute 列表的 warning。
- `foo[of_concept _]` 写在列表里，在块外的实例上是错误。
- 要让这样的 fact 跟着实例走，在 `template` 之前用到规则上：块里写 `lemmas r' [template on "…" […]] = r[of_concept _, OF _ foo[of_concept _]]`
  （在块外写 `ring.r[OF _ _ ring.foo]`，不知道结构时块的前提出现两次）。
  【B3 2026-12-29：这段属于 concept 的文档；措辞取自 `concept_B3_activation_2026-12-24/list_facts_fable.md` 第 3 节】

## 待定

第一部分：
2. concept 距离怎样数得更根本（5.3）。
3. `concept_fact_goal_limit` 的默认值在第一个真正的库上重量后再定（第 14 节）。
5. （已定，不再开着：trigger 的规则，7.5；作者 2026-12-21 13:32:26 UTC 批准。其中从已接受的 fact 取项一条日后用真实的库验证。）
6. `[[concept_fact "P" key]]` 的 key 的格式（第 9 节）。
7. activation list 那一阶段被上限拦下的工作怎样接到 theory 层（13.3、第 34 节）：没有设计。
9. 文字：选项说明里讲循环的那一段（15.6）；warning 里不另印讲 assumption destruction 怎样工作的那一段（15.3）。
10. （第一句已定，不再开着：嵌套的搜索怎样把一个目标当作正在解，照 5.2 防递归的比较，带着成立的假设；作者 2026-12-25。）
    一个目标的 selector-normalized form 不带当时成立的假设算；带条件的目标在每一组假设下重解（5.2）；
    外层假设里有 concept fact 的前提第一版算作条件（5.9）：去掉它的办法（每个目标带自己的上下文）设计了，没有评审。
11. 成立的假设是等式时 intro table 一侧的规范化（假设 `a = b`、intro table 里有 `grp a`、条件 `mon a`；6.3）：没有设计。
    selector Simpset 这一侧现在照写出的样子关条件：运行里假设的前提不再改写条件 `concept t`（第 4 节；
    `concept_A_audit_2026-12-25/subgoaler/cost3_fable_report.md`）。
12. （已定，不再开着：放宽，取受限的那一种，6.1；作者在 B4 会话 2026-12-25 约 08:07 与 08:43 UTC。还没有实现，次序与门槛在 38.1。）
13. activation list 里被补强顶替的条的候选筛选：若取，要作者批。

第二部分：
14. item rule 给目标找值时的展开做不做成每行惰性算出的（第 26 节）：量过再定。
16. （定了，不再开着：带别的前提的 item rule 没有第三种标记，带 `Q` 的条一律有自己的规则，那个缺口由它在两种先后下补上；
    concept B2 2026-12-17 定，第 27 节，向作者报告，作者可推翻。已提交，`contrib/concept` d47fcfb。）
17. （量过了，不再开着：向前用的规则的时间，第 39 节第 34 项，2026-12-16 接受。事先定的标准是"没有这种规则的 theory 不变、38.3 的各行守住，就接受"。）
18. （量过了，不再开着：带别的前提的 item rule 的代价，数字在第 27 节开头，concept B1 2026-12-17。多出来的两样随提交令报作者：
    实例上闸不放过时交带前提的 fact 多两到三成；手上没有 fact 时要 field 的 view 上的目标多 0.03 到 0.04 毫秒。）
19. （已定，不再开着：第 25 节的例外与 32.8；单独存下的补出来的规则那一种列为代价，文末第 38 项。Fable agent 2026-12-16。）
20. （已定，不再开着：证明里带前提的关系 fact 与内部调用拆前提时做出的关系有同一个缺口，探针证实；层的限制去掉，31.2。Fable agent 2026-12-23，作者 2026-12-23 04:49:59 UTC 准许（「按 Fable 建议来」）。）

## 已知、暂未签收的代价

作者 2026-12-15 03:49:29 UTC 把原先这张清单交给 Fable agent 定：「可以，全都交给 Fable agents 去定，with unbiased prompts」；
它们定了就是定了，不再拿给他签（公用说明第 3 节）。五份决定的全文在 `concept_B2_unsigned_costs_fable_2026-12-15/`。
接受的列在下一节（编号不变）。没有一条被判为必须作者亲自定。还开着的只有这些：

1. （已改，不再是代价：嵌套搜索入口的检查原先比内核早一格，`contrib/concept` b90ea06 起与内核同一条规则，5.7。）
2. （已定，不再开着：`rewrites` 等式的左边是 major chain 的 view 时，等式登记一条关于 `concept` 的规则，3.6 末条；剩下的代价都已签，下一节第 33 项。）
3. （已改，不再是代价：auto_sledgehammer 的 fast_mepo 照 Sledgehammer 那样取目标，提到 `⋀` 参数的前提也能用，a1c2afd，7.5。）
4. （已定、已做，不再开着：`simp only:` 之下 handler `concept` 留着，`contrib/concept` 36facbe，7.2。下面是定之前的探针与量到的数。）
   原先 `simp only:` 之下 handler `concept` 不在（7.2 那一句的前一半，原清单漏列），欠一个探针
   （`using h: grp G` 之后 `simp only: r` 证不证得出；把 handler 留在清掉的 simpset 里之后测试与时间变不变）。
   探针做了一半（concept B1 2026-12-15、12-16）：今天证不出，把 handler 留下（`kept_by_clear_simpset`）就证得出；
   留下之后十个测试 session 照旧过，一处检查变了（`tests/Instance/Core_Test_Reasoner.thy` 1044–1046：
   `monoid (group.monoid (vqf vqx)) ⟹ concept (vqf vqx)` 上的 `simp only: vqf_monoid` 自己就把目标关掉了，后面的 `by concept_fact` 没有子目标可证）。
   时间量了九轮（concept B1 2026-12-16；HOL-Library 的 `RBT_Impl` 导入到 `Concept` 上单独构建，多是 `datatype` 与 `fun`；
   基准是不留 handler 的 `contrib/concept` 2aea9cb，另一边只把这个开关打开；每次改一处注释强制重跑，起跑时一分钟负载低于 3；构建日志里的秒数）：
   墙钟，不留 128、141、140、375、151、190、140、151、182（中位数 151），留下 143、144、175、186、415、167、171、175、206（中位数 175）；
   CPU，不留 166、184、181、433、198、248、183、193、239（中位数 193），留下 190、189、228、243、505、217、221、225、268（中位数 225）。
   九轮里七轮留下的慢。这个差不能算在开关头上：每一轮都是先跑不留的、再跑留下的，"留下"与"一轮里后跑"分不开；
   后六轮机器上有别的会话在跑，第 4 轮的不留与第 5 轮的留下慢到两三倍。
   数调用次数才分得开（同一个 session，两边各构建一次）：handler 被调 146,520 次（不留）与 146,532 次（留下），
   其中做了事的（拆了或并了前提）两边都是 0 次。
   这个开关在代码里只读一处（`Raw_Simplifier.clear_simpset` 据它决定这个 handler 留不留在清掉的 simpset 里），handler 只在 `mksimps_context` 里被调：
   所以它在这个 session 里的全部影响是多出 12 次立刻返回 `NONE` 的调用。
   定：留下（Fable 的裁定：今天证不出、留下之后干净就留下；量得出的时间报作者）【concept B2 2026-12-16 定，向作者报告，作者可推翻】。
   顺序倒过来（先跑留下的）又量了四轮（concept B1 2026-12-16、12-17；别的都与上面相同；留下、不留）：
   墙钟 176、172（起跑时负载 2 到 3），138、321（不留的那一次被别的会话打扰），125、126 与 124、128（后两轮机器安静，一分钟与五分钟负载都低于 3 才起跑）；
   CPU 231、217，178、395，163、167，161、168。安静的两轮里留下的不慢（墙钟少 1 秒与 4 秒）。
   先跑不留的九轮里留下的七轮慢，先跑留下的四轮里只有负载 2 到 3 的那一轮留下的慢 4 秒：差的是一轮里的先后，不是开关。
   所以打开了（`contrib/concept` 36facbe，2026-12-17）。上面变了的那一处检查算功能起了作用，不算失败；C 区在同一个提交里把它改成一步。
   十个测试 session 在打开之前与之后都过，输出逐项相同（311 项），没有别的检查变（concept B1 的构建）。
5. 只在类型上不同、或只在 λ 里面不同的规则在键里分不开（原第 27 项的一点）：这种键上目标的时间等第一个移植过来的库数出来再定。
   读一个键时各组原先是一组接一组归并的，组多时是平方的；已改成对半归并（`contrib/concept` 4d16bc3，数字在下一节第 27 项），这一半不再开着。
   每条挤在一起的规则让一个目标多花多少，量过了（concept B1 2026-12-16，`contrib/concept` c619521，机器负载 1.3；
   一个键下 N 条 `[concept_intro]` 规则，挤的是它们都落在目标在键里的那一处，对照是同样 N 条落在别处、目标只读到 2 条；
   一个目标是新上下文里的一次 `concept_fact`，整次搜索的缓存关着；不含 GC 的 CPU 毫秒，8 轮里最小的，括号里是对照；
   全部输出在 `concept_B_prototype/port/forward_c/crowded_key/crowded_key_bench_3984.out`）：
   - 只在类型上不同，目标的规则排在最后：N = 10 时 0.111（0.094），100 时 0.294（0.094），1000 时 2.554（0.096）；
     排在最前：0.096（0.092）、0.154（0.093）、0.975（0.093）；没有规则、证不出：0.060（0.047）、0.239（0.047）、2.521（0.047）。
   - 只在 λ 里面不同，排在最后：0.135（0.115）、0.414（0.106）、5.319（0.114）；排在最前：0.108（0.105）、0.191（0.105）、1.662（0.107）；
     没有规则：0.072（0.054）、0.377（0.053）、5.235（0.055）。
   - 所以读到全部时每条挤着的规则约 2.5 微秒（类型）或 5 微秒（λ），对照从 10 到 1000 不变；
     规则排在最前时也不是白拿：1000 条时每条约 1 至 1.6 微秒（各条是各自的 structure term，排好的归并在读第一条之前就做了）。
   还开着的只剩一个数：真的库里一处会挤多少条。十条以内看不出，一百条时一个目标是原来的两到七倍，一千条时十到九十五倍。
   目前看到的：concept migration 的两种 class 原型里，同一个常量不按类型各登记一条，一处至多是 class 层级的深度，
   个位数到十来条（它的推断，没有量；2026-12-17）。把 class 建在 concept 上的方案作者已封存（`HOLC_DISCUSSION_2026-12-16.md`），
   这个数要等别的移植过来的库。

## 2026-12-15 由 Fable agent 受作者委托接受的代价

下面是原先的未签清单，编号不变。除上一节列出的与各项里注明的以外，都已接受。
各项里量出来的数的出处、哪些是在旧的树上量的、哪些还欠一次测量，见决定的全文。

第一部分：
1. 没有自己步数上限的关条件（只有用户 simpset 里的 solver `concept_fact` 的）把步数记在它所在的化简上：
   钩子里一个长条件结束整条 fact 的化简（那条 fact 只以原样与 selector Simpset 化过的样子进表，什么都不印）；
   用户的 simp 里，那个 solver 的搜索为算一个目标的 selector-normalized form 而起的 selector Simpset 运行之内，嵌套的关条件只得到那 150 步剩下的。
2. 嵌套搜索入口的检查：已改（上一节第 1 条）。
3. 两个 solver 不产出带条件的改写带来的三种损失里的后两种（7.2）：交来的 fact 是前件为 concept fact 的蕴含式时，查找表里只有它自己、没有它的后件
   （与每条蕴含式的 fact 一样，第 16 节第 16 项）；规则的前提写成以 concept fact 结尾的 HOL 蕴含式或量词时是关条件证不掉的条件，写成 `⟹` 与 `⋀` 就由搜索证
   （作者 2026-12-03 07:03:52 UTC 说过不考虑这类形状）。"solver 也假设带 schematic 变量的前提"不是代价：证出的只多不少。
4. `rewrites` 等式的左边是一个项的 major view：见第 33 项。
5. auto_sledgehammer 原先取目标的限制已消除，见上一节第 3 条。
6. concept 给 Pure 的补丁多碰一个文件（`subgoal.ML`），每次升级 Isabelle 都要重查（7.1）。
7. 同一条 fact 再交一次时，若上下文在两次之间学到了它的化简要用的东西，第一阶段可能再跑一次（11.1）。
8. 靠近目标数上限时证得出的可以丢：条件注定开着的一步不在匹配时丢掉，它下面的目标一直被提出，直到一次关条件或最外层的搜索的目标数计数器到了上限（5.6）。
9. 关条件：第一个合取支失败时后面的不试，它们的闭合原本会顺手证进这次调用的缓存（37.1）里的 concept fact 也没有（6.3）；
   化简改动了条件、而收尾处查 fact 有结果时 looper 不出手；拆条件的预算在取到的值带进的连接词多于剩下的预算时让拆不完（6.3）。
10. 给规则留下的变量取值（8.1）：开着时，关掉时证得出的目标可能报 gave up after searching N goals；
    回溯时失败的尝试不计数（一组 k 个条件、各 n 个候选时至多 n 的 k−1 次方次）；结果随 simpset 与 fact 的先后变；启用或添加 fact 时带条件的结果可能变一次。
11. 去掉被外面的"或"蕴含的"或"：在 `concept_fact_max_solution_number` 之下装进结果的解法可以与不做这一步时不同（都是用户少证）；
    这一点与"结果不随前提的次序变"都是量出来的，没有证明（5.4）。
12. Sledgehammer 的文字随上下文里生效的 notation 变：存下的证明文字在那里的 notation 变了以后重放时可能读不回，那个证明就重新搜；
    读不回的那一级白付一次打印与一次读（第 9 节）。

第二部分：
13. 块里的补全撞上限或剪掉循环时，提示印在块里那条声明上，每条这样的声明各印一次（32.7）；
    "走过哪些声明"在合并时取并，可能漏掉只在一种先后的路上才到得了的组合（32.2）。
14. 仍不补的各项里的两项（32.9）：
    - binder 下的出现：补全自 2026-12-05 起够得着 binder 下面的出现。剩下的只有一种：等式的左边在一个带 congruence rule 的常量
      （`Ball`、`Bex`、`image`、`sum`、`prod`、`⟶` 等）的体里、等式的条件又只在那个集合上成立时，目标在那里被改写了，补出的规则却对每个值都要这个条件。
      这一种作者 2026-12-04 14:28:48 UTC 对 `rewrites` 签过（「3. 接受」）；对类型层给的带条件的等式同样，Fable agent 2026-12-15 接受。
    - 第一条前提是关系的规则晚声明时，早先交来的关系 fact 不回头补：theory 不存关系 fact，与晚声明的普通的 extraction rule 一样；
      规则照旧后向用；补救是在规则之后再交一次那条 fact，或陈述结论再交。
      同一个原因管到的还有两样，原文只说了上面那一样（concept B1 的代码评审 2026-12-15 指出）：
      - 第一条前提是关系的规则晚声明时，向前用的规则早先在表里的条目上做出的关系也不补；
        补救：把 `D t` 陈述出来，在规则之后交给包。不为这种情形另做一套经关系走的补全。
        【concept B2 2026-12-15 定：接受，原因与补救都与上面已接受的那一样相同；向作者报告，作者可推翻。】
      - 原来的第二样（向前作用的规则晚声明时，经这样的关系走到的 `D t`）已不是缺口：关系那一路放产物之后，晚声明的那一遍走得到它（32.9）。
15. selector 在实例上的值喂进补全多花的时间：声明一个实例中位数多 0.9–2.0 毫秒、最多 10 毫秒，在 38.3 的门槛之内（33.1、38.3）。
16. 登记一条碰上由 projection 的定义式读出的等式的规则多 0.4–0.6 毫秒（一次性）；存一条 concept 的声明补出来的规则 0.006 毫秒（32.4）。
17. 删除时收回规则引起存下的条（31.6）：theory 里不多记什么，来源写进每条 theory 条目本来就有的位置，两个来源存同一条时才多一行；
    块的各层上存下的条要记来源（32.7）：做了，量过，与不记分不出（concept B1 2026-12-16，量法同第 37 项；不含 GC 的 CPU 毫秒，8 轮里最小的；
    不记、记）：开一个带 20 条假设的块 56.0、56.0（假设在变量上），56.1、55.4（在实例上）；块里声明 `fdu` 的三种形状 2.32、2.29，22.2、22.4，115、110；
    块里的一个证明 0.29、0.15；在带 20 条 fact 的块里删 `Ecg` 2.17、1.46，删 `Lc` 2.63、2.65。
18. （不是代价，移到"待定"第 17、18 条。）
19. introduction rule about an arbitrary structure 在搜索里：目标计数用完时丢原来证得出的证明；先进入共用目标的分支不同时远离上限处也丢；
    放弃变少的一个方向丢原来证得出的证明；失败调用的目标数增长；带着 view 上的 fact 证公理时 simp 的额外时间（第 29 节）。
    前三样是"条件晚试"（5.6）的后果，对每条带条件的规则都一样，不是这种规则独有的；这种规则自己添的是后两样
    （量过：登记 7 至 27 条这种规则时，失败的调用每次告诉的目标从 3.4 个到 13.9 至 75.4 个；带着 view 上的 fact 证公理的那一组 41.8 → 68.3 毫秒）。
20. 缓存的前提条件也包括消条件里 simp 与 solver 读的、concept 之外的选项：缓存开着时用 attribute 改了它们
    （如 auto_sledgehammer 的事实清单里写 `[[simp_depth_limit = 5]]`），之后取到的记录是在原来的选项下做的（37.1）。
21. （不是 B 区的代价：导入一侧的四样在 E 区文件第 15 节第 18 至 21 项，作者 2026-12-14 已签；simp 规则先化的那一样在类型层文件的未签清单里。）
22. 实例的声明补出来的规则与向前用的规则经补全做出的产物拆时受 `concept_extraction_limit` 管：
    声明 concept、声明实例、theory 里的每一次登记（规则、导入的副本、`[extract_concepts]`、删除之后放回的）、theory 开头时各可能印上限的 warning、
    留下被拦下的工作；每个补出的不同的命题各遍历一次（32.4）。第 4 步之后多了多少没有量：那一步的替身库里没有 `rewrites`。
    向前用的规则那一半已提交（`contrib/concept` 24d302a），它多了多少见第 39 节第 34 项。
    （其中"声明 concept 时"一处作者 2026-12-14 09:12:41 UTC 签，第 26 节）
23. 拆一条实例的声明补出来的规则得到的条不随规则删；向前用的规则经补全做出的产物，在所走的那条规则被删时也留着（32.8）。
    （其中向前用的规则那一半作者 2026-12-14 09:12:41 UTC 签）
24. 登记一条定义已经给出的 entailment 只印 warning、忽略：用户不能靠它缩短定义给出的 concept 距离；对它写 `del` 印 `Not a declared … rule:`；
    warning 在 theory 每次看得见地处理时都印，直到去掉 attribute（第 30 节）。
25. `concept_instance` 的 stage one 把结论只经 user-registered entailment 才对得上 obligation 的规则算作可用：登记了 `fd` 之后，
    `P a` 关不掉时 `field (mk a)` 原样留给用户，不再拆成 `field` 的公理；哪些 obligation 原样留下随 entailment 是否先于实例登记而变（第 30 节）。
26. Define 自己跑的两个 method 不另交 fact：只有关系 fact 才关得掉的条件留着（第一条前提是这种关系的规则的结论除外：关系那一路放了产物，31.2），method 失败、目标交给 AoA；
    method 里每次 simp 在嵌套的上限 50 之下重拆前提（第 22 节；第 16 节第 18 项）。
27. 键里的索引（38.2 第 4 步）；写明"量到的"是合成世界里的数（实例的 source 共用一个头，10、100、1000 个实例，有索引与没有索引的两棵树），其余是估计：
   - 证明里每读一次键，theory 的部分与上下文的部分的网各多走一遍（先把目标的 structure term 化成 β、η 范式）。
   - 分组与存着的次序（第 4 步的最挤的键上加的）：一组的条变了以后第一次读时排一次序（n 条约 n log n 次比较），排好的存着；搜索只取到第一条当场关掉目标的为止。
     量到的（300 个实例的世界，键 `Zm` 下 602 条，结构项全是 `Zm`，网分不开）：取第一条 1–2 微秒，整键读出再排序约 470 微秒（机器负载约 20）；
     这个键下的目标，第 4 步开对关从 2.7–4.7 倍变成 0.62–1.01 倍。存着的次序每组多一张表，内存没有量。
   - 以下是分组之前（网里存每条命题）量的。
     量到的：1000 个实例时读一次键约 0.6–1.2 微秒（没有索引时 470–820 微秒），每个目标拿到的条数不随实例数变（2 至 3 条；没有索引时 1000 个实例约 2000 条）；
     10 到 1000 个实例，各种目标的时间在 0.98–1.01 倍之内（没有索引时 3.5 至 66 倍）。
     整键都是候选的小键（16 条）上，读一次键多约 0.3 微秒，一个目标多约 4%（188.6 对 181.2 微秒）。
     一个目标读键的次数：1，加上每条对上的规则的每个不带变量的 concept 前提各 1、再加这个前提头上叠的 projection 数。
   - 只筛掉很少几条的键（30 条 `view ?G` 上的规则加几条在那个位置写了常量的补全）仍要拼一张几乎是整键的表。
   - 每条新进键的规则多一次插入；删除一条规则时，删除波及的每条多一次删除、留下的再多一次插入；
     theory 合并时，变了的键走较小的一边，每条新的插入一次；
     证明里每条新的上下文 entry 多一次插入；step 0 用完即扔的表（`pass_entries`、`register_theory`）也建网。
     量到的：多声明一个实例，10 个实例时 1.47 对 1.42 毫秒，1000 个时 2.68 对 2.57 毫秒（约 4%）；
     1000 个实例的 theory 合并，挤的键在后一边新的 66.6 对 68.0 毫秒、两边各一半 43.1 对 40.9 毫秒（多 2.2 毫秒）。
   - 内存：量到的每条约 70 至 100 字节（1000 个实例、4022 条时 theory 数据多 0.39 MB），算进 38.3 静态部分那一行。
   - 只在类型上不同、或只在 λ 里面不同的规则（如载体 `{x. x < c_i}`）分不开：它们在网的同一处，这个键下每个目标都拿到全部这样的组。
     各组的次序对半归并（`contrib/concept` 4d16bc3；原先一组接一组归并，组多时是平方的），读的时间与取到的条数乘组数的对数成正比；
     一组的次序一条一条地交出，读的一方早停就只付取到的那几条；交出的次序每个键都与原先相同（键里的次序是全序）。
     量到的（只量归并本身，10000 条，全部读完，改之前 → 之后，毫秒）：1 组 0.54 → 0.52；2 组 0.91 → 0.88；10 组 2.3 → 1.6；
     100 组 21.9 → 2.9；1000 组 156.7 → 4.2；1000 组时只取第一条 0.05 → 0.14。
     这种键上目标的时间没有量（没有拿只在类型上、或只在 binder 里不同的 source 跑键里的索引的基准）。
     删除要扫一遍，删 n 条要 n² 的时间。
   - 只能合一、不能匹配的规则不交回：以后若让规则给目标的变量取值，要改回合一，`comm_group (units ?X)` 这样的目标在挤的键上又是每次 1.5–3 毫秒。
28. 第 4 步打开之后，`concept_fact_trace` 下整个键都读，被 trace 的搜索的每个目标，为它的键下 concept 对得上、structure term 对不上的每条规则印一行"对不上"
    （为别的实例补出的也在内）：source 共用一个头的 1000 个实例时一个目标一到两千行，也到了 jEdit 每条命令 1000 条 tracing 的上限（15.2）。
29. concept 的等式一步接一步不设上限（32.3）：几个 refinement 共用一个类型、各有一个类型就是（或含有）这个类型的 view、等式又是自己喂自己的那种时，
    一条规则的补全条数是 Σ m!/(m−k)!（m 是这样的 refinement 的个数）。
    量到的（基准是不喂时）：三个这样的 refinement 时一条规则 15 条；把这种形状的等式直接喂进补全的合成例子，6 个声明时 1956 条、2.1 秒（机器较忙的另一次 9.0 秒），一次性。
    拥有类型的 concept 没有这种增长。
    不只是一次性的：这些补全的结论与原规则相同，都在同一个键的同一组里，此后每个这种结论、又没有当场关掉的目标要把它们各试一遍
    （推算，没有量：三个这样的 refinement 时每个目标多约 0.26 毫秒，六个时约 33 毫秒）。38.2 的"一条规则从一个声明补出约一千条以上就告诉作者"留作警戒。
30. 向前的那一半里一处只有一批（31.5）：这一批里有向前用的规则时，到上限处（计数的或大小的）没有重复的规则随它一起被拦下
    （原先没有重复的规则从不被拦下）；被拦下的照常存下、以后接着做，包内部的调用里与别的被拦下的工作一样丢掉。
    进来的那条 fact 自己身上的那一批不在此列：它从不被拦下（13.2、31.5）。
    （一个 Fable agent 2026-12-15 受作者委托定：接受；属于作者 2026-12-10 16:59:38 UTC 说的「可以牺牲的：step limit 的边缘情况」。）
31. 关条件时前提只处理一次之后（6.3 第 2 项，`contrib/concept` 7cc0422 起），用户声明的、左边是 meta 蕴含式的改写规则与 simproc 不再作用在"假设 ⟹ 条件"上：
    它们只在处理假设时见到"假设 ⟹ PROP ?X"。Isabelle 自己的照旧起作用：化成 `True` 的条件关掉，化成 `True` 的假设去掉，
    化成 `False` 的假设关掉它之下的每个 `Trueprop` 条件（不是 `Trueprop` 的条件原先就不因此关掉，照旧交给收尾的 solver）。
    这两处关掉不看这次关条件的 simpset 里有没有 HOL 的那几条规则（`implies_True_equals`、`False_implies_equals`）。
    在没有它们的 simpset 里（`simp only:` 之下 solver `concept_fact` 起的搜索）原先子目标不塌成 `True`，由收尾的 solver 关掉：
    一般的关条件结果相同；给变量取值的运行里原先可能先交出一个值（查 fact 的那一步拿一条带 schematic 变量的假设去合一 `True`），之后只交不带值的那个解。
    【这一处：定稿的评审 2026-12-15 指出，concept B2 定：接受；属于作者 2026-12-10 16:59:38 UTC 说的可以牺牲的「schematic variables 的实例化顺序/结果」。】
    例：规则 `(Pc 7 ⟹ PROP P) ≡ PROP P` 与 `Pc 7 ⟹ X0 = vk 3`，假设 `Pc 7`：条件 `X0 = vk 3` 原先关得掉，之后留给用户，而 `by simp` 证得出。
    HOL 与 AFP 的 `[simp]` 引理里没有查到这种规则（只查了写在一行里的）。
    作用在参数的 `⋀` 上的规则与 simproc 同样不再试（关条件是进到子目标的参数里面去改写假设与条件的）：
    - HOL 的 `subst_all` 与 `defined_all` 不再在"第一条假设是 `x = t` 或 `t = x`、`x` 是最后一个参数"或"一条假设是含这种等式的合取式"时把参数 `x` 换成 `t`；
      等式只作为 simplifier 由它做出的改写规则起作用。不再出现的参数留着（`triv_forall_equality`），不改变结果。
    - `by simp` 证得出而留给用户的情形：等式是 `t = x`、`t` 不是常量、条件又要用一条关于 `t` 的 fact 或 simp 规则；等式是合取式里的一支、条件要用同一条假设的另一支，
      而且条件照原样与那一支对不上（对得上的由查 fact 那一步先关掉，如 `⋀x. A x ∧ x = n ⟹ _` 之下的条件 `A x`；`A (x + 0)` 就留下）；
      要用用户写的作用在 `⋀` 上的规则（如 `split_paired_all` 之于一个 pair 的参数）。
    - 例：`(⋀x. n = x ⟹ qa (qa_f x)) ⟹ qa (qa_w1m n)`、`PA x ⟹ qa (qa_f x)` 与 fact `PA m`：目标 `qa (qa_w1m m)` 原先证得出，
      之后留下 `⋀x. m = x ⟹ PA x`；写成 `x = n` 或 `x ∈ {n}` 时照旧证得出。
    - 原先的效果只在那个位置上有：等式前面有一条起作用的假设、或 `x` 后面还有参数时，`asm_full_simp_tac` 也不动这个子目标。
    - 给变量取值的运行里，wrapper 的参数前后都是自由变量；条件自己约束的参数上，换过之后的样子给出的值可能取不到
      （属于作者 2026-12-10 16:59:38 UTC 说的可以牺牲的「schematic variables 的实例化顺序/结果」）。
    - 量到的：测试 session 里走这条路的 449 次关条件有 120 次带参数，改写完假设之后没有一次有这种等式（合取式里面的没有数）。
    - 没有取：在每个位置、两个方向上都把被等式固定的变量换掉。simp 自己不做这件事，那是 classical reasoner 的 `hyp_subst_tac` 的事。
    - 想要回来的话：改写完子目标的里面之后再试作用在 `⋀` 上的规则；这要 `src/Pure/raw_simplifier.ML` 多导出一个函数（重建 Pure），
      或每次调用扫一遍 simpset 的规则；时间没有量过。
    【这一段：另一个 Fable agent 2026-12-15 受作者委托定：接受，不设回退；全文
    `concept_B2_skeleton_matching_2026-12-14/discussion/round8_fable_rules_at_the_binder.md`。
    2026-12-26 审查后由一个专门的 Fable agent 复查：维持
    （`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/DB6/REPORT_fable_2026-12-26.md`）；
    当面讲给作者（上面的例子、同类的三种、换来的时间、多常见、Isabelle 自己只在一个位置上换），
    作者 2026-12-26 15:48:18 UTC：「接受」。】
32. 同上：只用一次的一批前提多一次 simplifier 调用。提交的代码上量到（2026-12-17，cslh19，负载 0.5 到 2；CPU 时间不含 GC；
    基准是没有这项改动的 `contrib/concept` 36facbe，对照 7cc0422，同一棵树 9208487；两种设置的构建交替，各 8 轮，取中位数；
    量的是一次关条件里 solver 自己的那一段，不含搜索为它做的准备；搜索入口处、假设是无关的 `Pc …`；基准 → 之后）：
    - 1 条假设：关不掉的 257 → 289 微秒（1.12 倍），关得掉的 176 → 184 微秒（1.05 倍）；10 条假设、关不掉的 1004 → 1107 微秒（1.10 倍）。
    - 没有假设：关不掉的 272 → 281 微秒，关得掉的 89 → 91 微秒（1.03、1.02 倍；同一种设置两次构建之间差 3% 到 6%，分不出）。
    - 调用的 simpset 已经有的 50 条假设（simp 证条件时起的搜索），只有一次关条件：关不掉的 18.8 → 16.7 毫秒（0.89 倍），关得掉的 15.7 → 16.1 毫秒（1.02 倍）。
      那里仍是每次搜索处理一次。
    - 原型上的数（cslh19 负载 4–8，量法含搜索的准备）：1 条假设 235 → 275 与 215 → 243 微秒，10 条 1145 → 1258 微秒，50 条 18.3 → 18.5 毫秒。
    全部输出与表在 `concept_B2_skeleton_matching_2026-12-14/iter14/`（`tables14.txt`、`implementer_report_14.md`）。
    另一头是得益，不是代价：一次关条件不再为每条假设花一步去收掉化成 `True` 的条件，到步数上限处只会多证
    （400 条无关的假设之下 simplifier 证得出的条件，原先停在 400 步，之后关得掉）。
    同一次量到的：10 条假设、关得掉的条件，一次关条件 3841 → 966 微秒（0.25 倍）；
    目标自己的 100 条前提之下两个关得掉的条件，每次关条件 616 毫秒 → 造那一份的那次 23.9 毫秒、用它的那次 0.62 毫秒，整次搜索 1233 → 28.9 毫秒。
    （第 31、32 项：一个 Fable agent 2026-12-15 受作者委托定：接受。）
33. `rewrites` 等式登记的关于 `concept` 的规则（3.6 末条、12.3、33.5）留下的代价。
    量法：`contrib/concept` b21f2f9（改之前）对 398871d（改之后），交替三轮，负载低于 3；括号里是最小到最大。
    - 等式里带变量的一种补不回：`rewrites "group.monoid (f L) = group.monoid L"`（实例不带条件，`f` 不是实例）登记的是 `concept ?L ⟹ concept (f ?L)`；
      用户的规则 `Q y ⟹ monoid (group.monoid (f y))` 存成 `Q ?y ⟹ monoid (group.monoid ?y)`，从 `Q a` 证不出 `concept (f a)`（改之前也证不出；
      不带变量的那条 fact 改之后证得出）。随先后变：先于等式登记的规则保住它的 `concept u`。【Fable agent 受作者委托签，DECISIONS.md 第 4 问 (a′)】
    - `rewrites` 之外的 `[simp]` 等式不登记规则：`lemma [simp]: "group.monoid (f int.x) = foo"` 之后，simp 改写过的前提证不出 `concept (f int.x)`（改之前也一样）；
      出路是写成 `rewrites`，或登记 `concept foo ⟹ concept (f int.x)`。【作者 2026-12-15 08:07:34 UTC「3(b). 签」】
    - 带条件的实例上只补回一部分：`c2` 的条件是 `group (vk n)` 与 `0 ≤ n`，`rewrites "group.monoid (c2 K n) = vfoo2 K n"`，证明里的 fact
      `monoid (group.monoid (c2 A m))`：改之后证得出 `group (c2 A m)` 与 `concept (c2 A m)`（改之前证不出），`group A` 与 `group (vk m)` 改前改后都证不出
      （没有这条等式时证得出；`group (vk m)` 原以为证得出，原因没有查）。【作者 08:09:32 UTC「签」】
    - 有一条 concept 前提带着别处没有的变量的等式不登记规则（3.6 不登记的几种之一），等式生效处照旧得不到 `concept u`。【Fable agent，第 1 问】
    - 时间。闸的每次查询（微秒）：改之前 0.21（0.16–0.24）；改之后有 1 个左边时答"不"1.13（0.98–3.04）、对得上 0.72；
      有 300 个左边时答"不"29.4（28.9–41.5）、对得上 38.3（37.0–51.9）；activation 0.23–0.61 毫秒，没有差别。【作者 08:07:34 UTC「2. 签」】
      每条等式多一条不安全的 entry；实例的声明 18.62（18.46–19.29）→ 18.48（13.09–18.95）毫秒
      （把 view 的 projection 换成普通常量的对照：13.45 → 15.17 毫秒）；失败的目标 0.27–0.38 毫秒，前后相同。【作者 08:05:54 UTC「1. 签」】
34. `concept_instance` 的 stage one 先搜一次再拆（7.4）：代价与签收在 C 区文件第 17 节第 15 项
    （时间与两条代价作者 2026-12-15 08:27:48、08:30:14、08:38:50 UTC 签，一条由 Fable agent 定）；量到每个实例 3.1–15.0 → 2.8–17.3 毫秒。
35. 向前的那一半里同一处只判一次（31.7 第 14 项）：证得出的可以随一条 fact 各支的先后、规则在键下的先后、规则与 fact 谁先声明而变。
    （一个 Fable agent 2026-12-15 受作者委托定：接受。）
36. theory 的条目上结论是关系的向前用的规则的产物，证明里交来的 fact 的列表走到那一条时得不到（第 28 节）：
    登记了 `cg2 (holder.h Yc)`、规则 `gr`，交 `holder Yc` 得不到 `relg (holder.h Yc)`；所以 theory 里有那条条目时，证明里得到的关系 fact 比没有它时少。
    补救：把那条 fact 交给包，或把引理标 `[simp]`；标准做法相同。（一个 Fable agent 2026-12-15 受作者委托定：接受。）
37. 第一阶段的 fact 的条目只因这两种规则才在表里时照新的做 activation（第 25 节）：记着向前作用的规则的 theory 里，
    每放进一条表里已有的条目多读一次它的来源；来源里没有交来的、没有别的规则、只有补出来的那几路时，
    每一路多查一次 theory（它所补的那一条的来源），查到一个留得住的为止。
    每条这样的条目多一次 activation，至多一次；从这两种规则存下的条补出来、补出来时拆过的那一条交来时多做一次，不改条目。
    块的层与陈述的上下文同此，证明里不付。删除之后仍可随先后变的三种见 32.8。
    （Fable agent 2026-12-16 受作者委托定；跟着补全走是同日的第二份决定。）
    - 量过了（concept B1 2026-12-16；同一个进程里各种设置轮流跑 8 轮，不含 GC 的 CPU 毫秒，取 8 轮里最小的；
      机器负载 4–6，中位数因此不稳；全部输出在 `concept_B_prototype/port/forward_c/measure_bd/run_measure_bd.out`）。
      三种设置依次是：不做这条例外、只认"来源全是这两种规则"、跟着补全走（定下的）。
    - 不触发的地方三种分不出：记着 16 条 entailment 时交 `comm_group (ring.add Zr5)` 0.322、0.328、0.324；
      300 个实例的世界里 `fdu` 晚声明 170.5、175.1、171.3，theory `D` 的开头 385.3、389.0、391.2；104 项的重放各设置最小 189–252，触发 0 次。
    - 触发的那一次与同一条 fact 作为新条目交来一样贵：`G` 在 `Lt` 之后交来 0.428，对照 0.401–0.413；
      `comm_monoid zu` 0.318，对照 0.294–0.313；`Ecg` 存下的 42 条挨个交来（触发 22 次）共 10.35，对照 9.92–10.90；
      不做这条例外时同样的交来各 0.18–0.23（那时它们不做 activation）。
    - 导入的一处：`import_concept (in pk) ksub` 2.45，不做时 2.42；theory 里删规则：300 个实例的世界里 `du` 0.59，不做时 0.62。
    - 事先定的两条推翻的条件（不触发的行超出离散；触发一次明显贵过交一条新的 fact）都没有碰到。
38. 单独存下的补出来的规则（它所补的那一条留得住的）在表里之后交来同一个命题的 fact 不拆（32.4）：表里存下的随先后不同；
    只有拆才存下的条在补全在先时可以没有，补救是把那一条陈述出来交给包。
    "不拆"用构建做出来了，"可以没有"仍是从代码读出的（32.4）。
    （Fable agent 2026-12-16 受作者委托定：接受。）
39. 用 `[concept_import_simp]` 加进 selector Simpset 的规则，补全只照条目现在的样子补，不给条目的变量代值（33.6、32.9）：
    - 靠那种代值才证得出的目标证不出。fixture 上量到一个（条目 `sfm (sfp {x. x ∈ ?S})`、加 `Pow_iff`、目标 `sfm (sfp {x. x ⊆ a})`）；
      这一个在平常的 theory 里现在经条目的化简后的样子证得出（32.9、5.10），fixture 里是把用到的规则从 theory 的 simpset 里去掉之后才证不出；
      另有一种随先后而定的情形，六种先后都跑了（32.9）。真实的库里有多少这样的条目现在数不出：十一个世界里没有一个 structure term 里有 `∈`，也还没有移植过来的库。
    - 一条改写 N 条条目的规则给表加 N 条：量到造出来的那条规则改写 306 条里的 300 条，表从 306 到 606 条（38.3 里"超过 2 倍告诉作者"的线下面一点），
      声明 47.4 毫秒，每条约 0.16 毫秒。
    - 换来的：代值的那一步在同一个世界里量到的三样都不再发生（做出来之后重量过，33.6）：
      一次声明 1225.2 毫秒与 705.8 毫秒（线是 1 秒）；一条条目从一个声明补出 1023 条；表从 306 条到 1362 条与 1660 条（4.5 倍、5.4 倍，线是 3 倍）；
      之后登记一条有 5 处的条目 0.875 → 17.790 毫秒、多 32 条。
    - 左边是一个结构的 view 的规则（32.9 的下一条）：先有 fact、后加规则时，那条 fact 够不着新的写法。
      十一个世界里，最多条目的头上那个 view 上的一条等式照现在的样子一条也对不上，代值才对得上 3 到 8 条；那里没有丢目标，因为实例自己的声明已经补过它。
      `rewrites` 是写这种等式的地方，与第 33 项里 `rewrites` 之外的 `[simp]` 等式同样处理。
      在那里代值的价钱量过：声明 0.34 到 1.95 毫秒（不代值、只进 selector Simpset 时 0.02 到 0.09）；不取不是因为时间，是因为一个 attribute 会有两种行为。
    （第二个 Fable agent 2026-12-17 受作者委托定：接受；向作者报告，作者可推翻。）
    - 左边是一个变量的 view 的规则（32.9 的末条；`group.monoid ?K = mbase ?K`）：不登记关于 `concept` 的规则，顶掉这个 view 上实例的来源，
      并让这个类型的结构上每条 fact 变慢。
      量到（2026-12-26，一次运行，机器负载约 10，数字粗；CPU 毫秒，不含 GC，单线程，5 轮各 100 次取最小，跑两遍；
      对照是没有这条等式的同一个 theory）：
      用 `[concept_intro]` 登记 `Q y ⟹ group (gc y)`：0.44、0.47 → 0.75、0.89，存 2 条而不是 1 条；
      `concept_fact` 证 `group G ⟹ monoid (group.monoid G)`：0.90、1.11 → 1.25、1.54；
      证不出的 `group G ⟹ concept H`：0.69、0.82 → 1.05、1.26。
      （专门的 Fable agent 2026-12-26 代作者定：接受；已告诉作者，他可以推翻。）
40. 一条条目从一个声明补出来的条数不设上限（33.2）：v 处各自代值的出现给 2^v − 1 条。
    量到（把一条规则当作 concept 的声明喂进去）：5 处 31 条，10 处 1023 条，每条约 0.55 毫秒。不设上限、不加检查，与 32.3 那一种同样处理；38.3 的线照旧。
    这一条说的是存下的条数。走的组数不再是 2^n − 1："一步按不同的实例各算一次"已提交（33.2 末条，d325747），
    n 处给出同一个实例时只算一步；各处各自代值时仍是 2^v − 1 步，那是存下的条数本身。
    （同上：接受。）
41. 值位置上的实参按相等比（5.10），`contrib/concept` 95753fc：
    - 按设计证不出的：值靠一条不在系统的 simpset 里的事实才相等的（子目标的假设 `n = 5`；规则登记之后才声明的 `[simp]`；要 `simp add:` 一个定义的）；
      只有一边含变量的实参等式（`6` 对 `?n + 1`）。为各种丢法造的 42 个目标里，它之前的代码证出 0 个，每条等式都求解的那一种 37 个，定方向时的这一种 28 个
      （目标是造出来的，不是真实用法的抽样；最终的代码上没有重数）。
      【作者 2026-12-17 定方向时接受：「可以继续测，但我想就定下来我原本想的丙方案了」，原话与当时的数字在计划第 9 节与 11.4】
    - 表里有什么随声明与 fact 在源文本里的先后而定（化简后的样子是独立的条目）【作者 2026-12-17「K6 K7 接受」】。
    - 一条条目在另一个 simpset 下被再写一次时，先前的化简后的样子留在表里（5.10），目标没有当场关掉的地方它是多出来的一个候选。
      量到（2026-12-26，包的快照 34f8984，对照是没有先前那一条的同一个 theory）：证不出的 `cgrp (sxo G (Pow A))`（不知道 `grp G`）
      数 5 个目标，对照 3 个；套 1 到 4 层时 5、9、13、17 对 3、5、7、9，是加法地长；trace 里多一行；
      证明里一条没有变量的 fact：留下的关条件跑 2 次，对照 1 次。证得出的目标数相同，写成 pset 的目标 1 个对 2 个。
      每个多出来的候选的时间照下一行的数字，没有另量。
      测试（Reasoner、Search、Instance、Item_Rules）里：写到表里已有的条目上的，theory 里 20,223 行中 353 行、上下文里 22,183 行中 105 行；
      做出第二个样子的 0 次，两边记得不同的合并 0 次。
      删掉 simp 规则之后再登记不修复的那种损失也在 5.10；想修的话：一次没有做出样子的写入把记的那一条清掉，
      约 10 行、每写一行多查一次表，没有实现也没有跑。
      （专门的 Fable agent 2026-12-26 代作者定：接受；已告诉作者，他可以推翻。）
    - 时间：候选很多而都对不上的键上，每个候选多约 7 到 22 微秒（50 个候选 0.36 到 1.09 毫秒，1000 个 9.95 毫秒，原来当场失败）；
      两边都含变量、要求解的每个候选约 0.34 毫秒；留着一个目标的搜索多约 0.12 毫秒；搜索之外，300 个实例的世界里声明实例与 theory 的开头多 2% 到 4%。
      证得出的目标与移植的 HOL-Algebra 的重放不变或更快（5.10 末尾的各行）。【向作者报过，2026-12-18 他下令提交】
    - 一条 fact 说的是一个固定的集合（`subgroup carrier`，`[concept_intro]`）、搜索问的是 `subgroup A` 时，等式 `A = carrier`（两边都含变量）交给关条件去证，
      `A` 是别的集合时这一次 simp 白做；每次搜索每条这样的 fact 一次。问过，5.10 不改
      【作者在 concept B1 会话（B1 转述）2026-12-25 10:49:38 UTC「第一件不改。第二件不改」的第一件；
      来历：`concept_B1_mepo_2026-12-20/simp_search/fable_decision_2026-12-24.md` 的 D4】。
      - 量过（concept B1；证不出的目标 `A ⊆ carrier ⟹ x ∈ A ⟹ y ∈ A ⟹ x * y ∈ A`，经 quotient.thy 的那条链；基准是同一个目标、不登记这条 fact）：
        改动之前的代码上，不登记 0.10 秒、告诉内核 134 个目标，登记 0.17 秒、186 个；
        D1 的原型配着后来放弃的那一版 D2：15 对 18 个目标（每次证不出的搜索每条这样的 fact 约 3 个目标、至多一次没关上的关条件）。
        D1 进包之后（2026-12-26，cslh19，`contrib/concept` a7e698a；同一个目标，四种登记都证不出，与原来一样）：
        什么都不登记 0.011 秒、27 个目标；登记 `subgroup carrier` 0.012 秒、28 个；再加 `whole_normal` 0.012 秒、31 个；再加 `trivial_normal` 0.012 秒、31 个。
        所以在这个目标上每条这样的 fact 多 1 个目标、不到 1 毫秒。两个日期是两台机器，只比目标数，不比时间。
      - 没有取的另一种：入口这一边不数结构匹配已经定下的变量。它会丢 method 下的 `A = carrier ⟹ subgroup A`，收窄作者 2026-12-17 定的方向。
    - trace 里 "its structure does not match that of the goal" 一句对只是值不同的规则不再准确，这次照原样【待作者定文案】。
42. 补全不存"有一条 concept 前提带着结论与条件里都没有的变量"的条目（33.1；`contrib/concept` d3e33c4）：
    那条前提对每个值都成立时原来证得出的目标证不出，如经 `sq4 (zq4 ?n) ⟹ tq (wrapq UNIV)` 证 `tq (wrapq (UNIV::int set))`（`zq4 n` 是不带条件的全局实例）。
    补救：`use_concept`，或把规则在一个值上陈述出来。换来的：这种条目的键下每个证不出的目标每条省约 0.08 到 0.1 毫秒。
    没有取的做法：存的时候把这样的前提用表里对每个值都成立的 fact 关掉、存下不带它的条目；少见的情形，不为它加机制，真实的库里要用时再议。
    （不存是 E 起的 Fable 讨论的裁决；判断的写法与这一项 concept B2 2026-12-18 定，向作者报告，作者可推翻。）
43. trigger 的候选与候选池里的 fact 是同一句话时不合并（7.5）：两条都被接受时占两个名额，prover 少拿到排在最后的一条 fact。
    hook 一侧的这条后果作者已接受（`contrib/sledgehammer_fact_trigger` 的计划第 8 节第 3 条）；这里记的是它在 concept 的 trigger 上的大小。
    "少拿到一条"更确切地说（从 `sledgehammer.ML` 617–628、`sledgehammer_prover.ML` 284–291 读出，没有实跑）：
    - 合并过的表：Sledgehammer 只选一次，按最大的一片的 51/50 取，每一片取前缀。
      `max_facts = 256` 时向 MePo 要 261 条，所以 5 对以内每一片仍是满的（被滤掉的 induction 规则没有先用掉这点余量时）。
    - 不去重的 `mepo`、`mash` 两份表：前缀里两份都在的那一片少一句话，如最小的一片 16 条成了 15 条。
    量到的（2026-12-23；一次 MePo 选择里，被选上的候选中与一条也被选上的候选池 fact 同一句话的条数；
    全部输出在 `concept_simplicity_audit_2026-12-22/trigger_impl/measure/`，表在 `RESULTS.md`）：
    - `Trigger_Cost.thy`（候选池 16464 条）：one structure 64 与 256 各 1 条（`gr base` 对 `given`），其余四行 0 条；7.5"名字单独就确定的项"那条修改之前六行都是 0 条。
    - 另加 40 个各有一条登记规则的常量，各由一条 fact 连到目标上（scale2，候选池 16544 条）：
      256 个名额时 40 条（chained terms）与 39 条（one structure），64 个名额时 0 条与 3 条。
    - 各行里，与被选上的候选同一句话而自己没被选上的候选池 fact 都是 0 条。
    - 真实的库里一次选择有多少条，现在数不出：还没有移植过来的库。
      预计是常见的情形，不是少见的：concept fact 本身就是候选池里一条存着的 fact 的每个结构各一对，
      即没有参数的 `concept_instance` 常量（它的 fact 存在 instance 的名字下），与有一条有名字的 `[concept_intro]` fact 的常量或固定变量
      （Fable agent 2026-12-26 推断，量到的只有 `gr base` 对 `given`）。
    没有取的做法：
    - trigger 不交与已接受的 fact 同一句话的候选：只去得掉"那条 fact 比候选早一轮被接受"的那些，
      上面各行依次各是 1 条里的 1 条、40 条里的 0 条、39 条里的 3 条、3 条里的 3 条（Fable agent 2026-12-23 的探针，改的是量数用的副本）；
      去掉哪些随 MePo 各轮接受的先后而定。
    - trigger 拿整个候选池去比：候选按当前 theory 的 fact 计分，别的 theory 里的同一句话分数更低
      （分数的差只到那个 theory 的一条 fact 被接受为止），
      那条 fact 最后没被选上时这句话就丢了（从 MePo 的代码读出，没有量到实例）；
      每次有候选的调用还要扫一遍候选池，一遍约 2 到 3 毫秒（Fable agent 同日另外的探针，`Main` 的候选池去重后 15078 条，机器负载 8）。
    - 在 MePo 里拿候选去比整个候选池：给这 15078 条做一张按命题查的表 98 毫秒（最小，中位数 106），
      那里不带 trigger 的一次选择是 198 到 378 毫秒（同上的另外的探针）。
    - 在 MePo 接受 fact 的那一步去重（只比已接受的，256 条约 0.6 毫秒）：不丢、也便宜，但改的是 hook 已定的那一条，归 `sledgehammer_fact_trigger`。
    【Fable agent 2026-12-23 定：不改，记为代价（`concept_simplicity_audit_2026-12-22/trigger_impl/c3_duplicates_fable.md`）；
    作者 2026-12-23 09:42:08 UTC「这三件准许写进 B 区设计」。】
44. 补充的 activation 里，旧 concept 的一条与新 concept 的一条只差结果本身就带着的前提时（任一边多一条前提，或前提的次序不同），
    新 concept 的那一条也做，表里多一条（第 25 节）。
    例（旧 concept 的那一条带前提 `Q`，结果也在 `Q` 之下）：计数 5 → 6，表里 `flag ⟹ comm_monoid m` 旁多出 `comm_group (cu m) ⟹ comm_monoid m`；
    试过的六个目标上 `concept_fact` 改前改后都留下同一个子目标 `flag`。另一个方向（多出的前提在新 concept 的那一条上）同样多一条，
    测试 `Items_Further` 两个方向都有。测试里的 25 次调用没有一次是这种情形。
    时间：一次比较 54 → 11 微秒，13 个测试目录的 25 次调用 1.46 → 0.27 毫秒（经过时间，20 次里最小的，负载 9 到 11）。
    【审计的 R11，一个 Fable agent 替作者接受（AR11，`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/AR11/REPORT_fable_2026-12-26.md`）；
    作者先被告知一个方向，2026-12-28 告知两个方向后下令提交（`contrib/concept` 6ac795c）。】
45. activation 存下的条被补强顶替、顶替它的那一条在一个 view 下面且带前提时，表里少一条（13.3、3.6）。
    例（上限 100）：`comm_monoid zmk2` 给出 `kt2 zmk2 ⟹ group gi` 与 `group gi ⟹ csg (wg gi)`，不再另有 `kt2 zmk2 ⟹ csg (wg gi)`；
    把同一条陈述直接交来，改前也只给前两条。测试 `Own_Steps_Companion` 两条路都钉住。
    【OS12 的 Fable agent 替作者接受（`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/OS12/REPORT_fable_2026-12-27.md` 第 3 节第 3 点），已告诉作者；
    作者 2026-12-29 下令提交（`contrib/concept` 11c2f25）。】
46. 表里已有顶替它的那一条时，向前用的规则不再作用在被补强顶替的、activation 存下的条上（第 28 节的跳过问的是表里代它的那一条）。
    例：`ki` 是 `kb` 的实例，`fk: ka X ⟹ rk X` 声明在 `rk_c: rk X ⟹ csg (wk X)` 之前，证明里交 `kt zmk`：没有 `csg (wk ki)`；
    交 `ka ki` 就有；`rk_c` 先声明时没有差别。测试 `Own_Steps_Companion` 钉住。
    【同上，第 3 节第 4 点；已告诉作者；作者 2026-12-29 下令提交（`contrib/concept` 11c2f25）。】
