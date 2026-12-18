# concept：导入（E 区）设计

本文件只写导入现在的设计：它做什么、接口、规则、用户可见的文案、已接受的代价。
词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准；本文件自己用的几个词在第 0 节。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
已定而还没有实现的部分，与它们的施工次序、打开之前要过的门槛，在第 14 节。
维护：concept E。

## 0. 用词

- 导入（import）：把一个 concept 的规则做成某个具体 structure term 上的副本，改写成用户在那里写的形式。对已有的 import site 补上新规则也叫导入。
- import site：被导入的那个实例或 view；它的副本都做在它的 structure term 上。证明里没有 import site。
- 副本：一条规则在一个 structure term 上做出的定理，每条副本只有这一条定理，声明与名字都在它上面。哪些副本有名字见 3.2；不起名的副本只登记进工具。
- concept 的 notes：每个 concept 一组，记着导入这个 concept 时要搬的规则，相当于 stock locale 的 `notes`；其中一项叫一条 note。它与 intro table 不相干。
- 组：一个 concept 加一个 structure term。出自同一个 concept、落在同一个 structure term 上的 note 属于一组。
- 一般形式：notes 里存的那条 note 本身，它第一条 concept 前提里的 structure term 是变量。concept 自己的规则的一般形式是它记成 note 时的样子：
  块里的就是它的 global form，theory 层写的是把 concept 前提挪到最前的那一条（3.7），块里照 theory 层办的 fact（3.3）也是；
  theory 层给已经是 note 的规则再记的 note，就是那条规则本身（3.7）；view 处或块里 `import_concept` 做出的 note，一般形式是那条 note，不是最初的那条规则（那条叫原规则）。
- 一次调用：导入的一次工作，即一次 `import_concept`、一次自动导入、一次处理块里存下的 fact（含 theory 层记 note 的一条命令）、合并 theory 开头的一次补齐、
  一次 `use_concept`、一次 `of_concept` 或 xOF。
- header note：包替 header 假设加的 simp 规则 `C ?S ⟹ A ≡ True` 在 C 的 notes 里的那条 note。
- handler：一个 attribute 在导入时怎样处理的一组 ML 函数（第 4 节）。
- 判据：判一条声明在一处要不要副本的规则（第 5 节）。
- 所在的 concept：view `C.q` 与 nested concept instance `C.x` 所在的 concept 都是 `C`。
- 副本带不带前提 q：一个 import site 的副本开头要么都没有加上的前提，要么都加上同一条前提 q（6.2）；规则自己的前提照留。
- view 是内部的词；用户可见的文字说 component。

## 1. 导入是什么

- 导入把一个 concept 的规则复制到一个具体的实例或 view 上，改写成用户在那里写的形式，让规则的声明在那个形式上生效：原来是 simp 的，副本还是 simp。
- 例：group 的 `inv_inv [simp]` 左边是 `inv ?G (inv ?G x)`，匹配不到用户在整数上写的 `- (- x)`；`int.group` 上的副本 `- (- x) = x` 能。
- 名字、activation、导入是三件各管各的事：
  - 名字：块里的短名只由名字空间解析，即 concept 声明时定下的 lookup chain 给出的 default fact qualifiers。导入不给短名；activation 不打开名字空间。
  - activation：管哪些 concept fact 成立。在名字、activation、导入三件事里，user-registered entailment `C ?S ⟹ D ?S` 只影响 activation
    （它另外影响搜索与 xOF、`of_concept` 的填法，见 B 区文件第 30 节；导入判一条规则要不要做副本时靠搜索，所以判据随它走，第 5 节）。
  - 导入：只读 lookup chain 上各 concept 的 notes。user-registered entailment 不添 note、不引起导入。
- 导入一个 concept，就是把它与它 lookup chain 上各 concept 的 notes 读一遍，每条 note 在 import site 的 structure term 上做一份副本。
  导入不递归，不沿 view 往下走；view 的 view 靠 notes 一层层带到。
- 导入与 intro table 的补全分工：
  - simp、intro、elim、dest、iff、extended cong 的规则不补全，在 import site 得到改写过的副本；每条 note 在每处做一次、判一次，以后不重判（8.5）。
    concept 自己的 notes（块里存下的、header 假设、theory 层写的）里的 intro、elim、dest、iff 的 classical 一半、extended cong 的 `cong`，
    在 concept 自己的结构变量上还有一份用 concept 的等式改写过的副本；
    这一步不是 import site（3.9）。
  - intro table 里的 concept intro rule 由 B 区的补全在 theory 层保持完整（B 区文件）；导入只在三种地方还为 `[concept_intro]` 规则做副本（4.3）。
- 导入不随 user-registered entailment 走，也不随 introduction rule about an arbitrary structure 走。
  - 例一：登记了 `cc: cyc ?G ⟹ comm_group ?G`，`Z7` 是 cyc 的实例。comm_group 的 `inv_mult [simp]` 在 `Z7` 上没有副本。
  - 例二：`fdu: domain ?R ⟹ finite (carrier (ring.monoid ?R)) ⟹ ufield ?R`，`Zr` 是 domain 的实例。ufield 的规则在 `Zr` 上没有副本。
  - 要这些规则时，theory 层写 `declare comm_group.inv_mult[of_concept "comm_group Z7"] [simp]`，证明里写 `use_concept "comm_group Z7"`。
  - 这是已接受的代价（第 15 节第 1 项）。
- 不在 assumption destruction 里导入：一条 concept fact 进入上下文时不做任何副本。

## 2. import site 与触发

### 2.1 view
- 类型是 concept 的 field `q` 的 view `C.q`：`concept C` 声明时自动导入，structure term 是 `C.q ?S`，副本的前提是 `C ?S`。
- 这样做出的副本是 C 的一部分（记进 C 的 notes，3.4），C 被导入到别处时一并带上。
- major parent 的 view 不是 import site：它没有被映射的 leaf，改写什么也不改。

### 2.2 global concept instance
- 不带参数的 global concept instance（如 `int.group`）：`concept_instance` 的证明结束时自动导入，用户不写命令。
  导入排在存下这个实例的 `rewrites` 等式、登记它自己的 fact 之后。
- 只带 `if` 子句、没有参数的 global concept instance（如 `concept_instance f: field … if p: "prime (37::nat)"`）算不带参数，声明时自动导入，它的副本带前提 `concept f`。
- 这种实例的常量是多态的时（类型里有类型变量，如 `concept_instance fin: "'a set monoid" … if f: "finite (UNIV :: 'a set)"`）照带参数的实例办，不自动导入；用户要写 `import_concept`。
  intro table 在这种实例上照样由补全保持完整（B 区文件），少的只是导入的副本。
- 不带 `if` 子句的多态 global concept instance 照旧自动导入：它的副本没有前提。

### 2.3 parameterized concept instance
- parameterized concept instance 不自动导入。用户写一次 `import_concept`，它才成为 import site；此后它与自动的 import site 一样保持最新（第 8 节）。
- global concept instance 的参数表里，`for` 的变量与 `if x: "类型"` 引入的参数都算参数。
- nested concept instance 一律照带参数的实例办（如 `group.sub`、`group.opp`），因为它的 structure term 带着 ambient structure 的变量。
- 理由：改写之后，规则用来匹配的那一部分会失去把它与这个实例连在一起的常量。
  例：`sub` 的 carrier 是参数 `H`，"乘积在 carrier 里"改写成 `x ⊗⇘G⇙ y ∈ H`，左边匹配任何"乘积属于某集合"的目标。
- 证明里要这种 structure term 上的规则时用 `use_concept`（第 9 节）。

### 2.4 不定义常量的 family 成员
- 不定义常量的 family 成员也是一个 import site：`int.comm_monoid` 的 structure term 是 `int.monoid`，导入的是 comm_monoid 的整条 lookup chain，有名字的副本叫 `int.comm_monoid.E.fact`（`E` 那一节见 7.4）。
- 它自动与否随它所接的成员（它借用常量的那个 family 成员，C 区文件）。

### 2.5 命令 `import_concept`
- 它只做一件事：打开一个 import site。对已经是 import site 的实例再写一次，什么都不做，不报错。view 写不出来。
- theory 层：参数是 parameterized 的 global concept instance 的名字，如 `import_concept x.D`。
- concept C 的块里：参数是从 `\<S>` 出发的一条路径，最后一段必须是 nested concept instance。
  每一段 `z` 在前一段所到的那个 concept（第一段是 C）的 lookup chain 上找：在链上的 concept `A` 里找到时，这一段是 view 或 nested concept instance `A.z`
  （`A` 就是第 0 节说的它所在的 concept），作用在 `A` 在这条 lookup chain 上所在的项上，即前一段所到的 structure term 外面套着零个或几个 major chain 的 view（6.8）。
  例：ring 的块里 `import_concept add.sub`：`add` 在 ring 里找到，到 `ring.add \<S>`，它是 comm_group；`sub` 沿 comm_group 的 lookup chain 在 group 里找到，
  打开 `group.sub (ring.add ?S) ?H`。
  在 `A` 里找 `A.z` 时，依次试为 `A` 记下的各个前缀，与 fact 的短名相同（A 区文件 7.4）：声明在 `Sign.mandatory_path` 的路径下的也找得到；实例的别名不算。
  这样打开的 import site 按路径指到的实例认：后来的 theory 再声明同名的实例、或 lookup chain 上更近的、有自己类型的 concept 声明了同名的实例时，
  再写一次打开新的那个，旧的照旧保持最新；两个互不导入的 theory 各打开一个时，合并之后两个都保持最新。
- 都接受 `(in C)`；可以连写 `import_concept a b c`，依次做。
- 能写的地方与 `concept_instance` 相同（theory 层与 concept 的块），另加 instance context。不能写在证明里，证明里用 `use_concept`。
- 块里紧跟在同一块声明的 nested concept instance 之后写也行；做出的副本与在块外声明、再导入的相同。

### 2.6 instance context 里的 `import_concept`
- 在一个实例的 instance context 里写 `import_concept x`，`x` 是这个实例所声明的 concept 的 nested concept instance，作用在实例的 structure term 上。
- 例：`context group.sub` 里写 `import_concept opp`，打开 `group.opp (group.sub ?G ?H)`；`context int.group` 里写 `import_concept sub`，打开 `group.sub int.group ?H`。
- 这一处与这个实例自己的 import site 共用"取了哪些组"的记录（8.6）：同一组只取一次，先到的为准。
  group 的块里写过 `import_concept sub` 时，`context int.group` 里的 `import_concept sub` 什么都不取；先后反过来时同样只有一份副本、一个名字。
- 它与别的 parameterized 的 import site 一样被打开，此后保持最新。
- 它的副本声明在 theory 层，不进任何 concept 的 notes，所以不随所在的 concept 带到别处。
- 它与 nested concept instance 处一样，不取经过一次 nested concept instance 的导入做出来的 note（3.5）。
- 有名字的副本绑在"实例的名字加路径"下：`int.group.sub.group.foo`、`group.sub.opp.group.foo`。

## 3. 导入带来什么

### 3.1 导入哪些规则
- 导带着有 handler 的声明的规则（第 4 节）。concept 自己登记的有：`simp`、`iff`、`intro`、`elim`、`dest`、`rule`（只管 `[rule del]`）、`[concept_intro]`、extended cong 的 `cong`；`!`、`?` 等变体在内。
- 声明只在不导入这条规则就无法生效时才挂（判据，第 5 节）；挂上的声明登记进 simplifier、classical reasoner、intro table，或由别的包的 handler 登记。
- 为判这些声明做出来的副本，变了样的还得到名字（3.2）。
- cases、induct 规则不在默认的几种里，只随 `[concept_export]` 走（theory 层与标记并排写的不带，写进标记的参数才带，3.2）；一般形式按谓词照常被 `cases` 找到。
- 没标 `[concept_export]`、也不带这几种声明的 lemma 什么都不导。

### 3.2 有名字的副本与 `[concept_export]`
- 只给本来就做出来的副本起名，不为起名多做一条。在 import site 上与 `use_concept K:`（第 9 节）用同一条规则；名字照 7.4。
  没有声明、也没标记的 lemma 不做副本，也就没有名字：写 `foo[xOF K]`、`foo[of_concept "P"]`，或由动态导入给 Sledgehammer。
- 名字按 fact 给，不按单条定理。一个没标记的 fact 有名字，并且它在那里的副本里至少有一条下面三件都满足时，它在那里做出来的副本按 note 的先后一起绑：
  1. 有 handler 在那里判它的一条声明，所以副本本来就要做；
  2. 变了样；
  3. 这些声明里至少有一条过得了第 5 节"看得出结构"的两条。判据要不要这条声明不论。
  - 例：`unitsI [intro]` 在 `int.group` 上结论没变、只少了前提 `x ∈ UNIV`，不挂，但有名字 `int.group.unitsI`。
  - 例：整数的子群上的 `0 ∈ ?H` 不挂，也不起名；抽象的群上 `group.sub.one_in: concept (group.sub ?G ?H) ⟹ 𝟭⇘?G⇙ ∈ ?H` 挂，也有名字。
  - 一个 fact 有几条定理时，没变样的那几条也一起绑，`foo(1)` 才不会指错。
- "变了样"指副本的陈述不是一般形式的实例，两边都去掉全部 concept 前提。比法与第 5 节相同（单向匹配，连类型），但比整条陈述，不只比判据里被匹配的那一部分。
  只换了 structure term 写法的不算：取在 `group.monoid int.group` 上、化成 `int.monoid` 的副本仍是一般形式的实例。
- fact 的名字：它的 binding；header 假设取 header 里写的名字。binding 为空时（事后的 `declare foo [simp]`）取定理名字的最后一节，只在这个名字指的正是这个 fact 时：
  它就在 theory 或这个 concept 之下，并且它的全部定理都在这条命令里声明。所以下面几种不起名：包替 header 假设加的规则、`of_concept` 与 xOF 做出来的规则；
  只声明一部分的 `declare foo(2) [simp]`；对 view 处副本的 `declare (in ring) add.foo [simp]`（它在 view 处已有名字 `add.foo`，取最后一节会指到别的 fact）。
  这里的 `[simp]` 是普通的 attribute，与实例 `where` 组上的 transparent 开关无关。
- 起名为的是让按名字引用的证明与 MaSh 用得上副本。名字绑在副本那一条定理上，绑名字时不再挂一遍 attribute。
- 只有名字、没有声明的副本不存在 import site 里：`of_concept` 照所问的结构现做（10.1）。import site 记着它绑过哪些名字、各是哪些副本的。
- 平凡的与空的副本不绑名字：结论成了 `True`、`t = t` 或 `t ≡ t`，或有一条前提成了 `False`（第 5 节）。命题不拿来比：两条 lemma 的副本命题相同时各有各的名字。
- 标了 `[concept_export]` 的 lemma 在每个 import site 都绑一个名字，不看判据，副本没有变样也绑（平凡的与空的照样不绑）；与标记一起写的声明照旧挂到副本上，也不看判据。
  别的命令里另写的声明（标记之前或之后）照常看判据：判据跳过的地方，有名字的副本上没有这条声明，那里原规则本来就管用。
- 声明照书写的先后挂：有 handler 的经它的 `declare`、不问它的 `needed`；没有 handler 的把 attribute 本身挂上，参数里的项换成 import site 的写法。
- 所以这种 lemma 上的 `[concept_intro]` 在每个 import site 都照挂，作为系统登记的 concept intro rule 进 intro table；extended cong 的 `cong` 被拒收时静默；别的照字面挂，报错照旧。
- 声明照字面全挂，不因副本会让工具报错或不停机而少挂，由标这个标记的用户负责。
  - 例：带 `[dest]` 的 lemma `monoid \<S>` 在 `int.group` 上的副本没有前提，classical reasoner 报错，声明实例的命令失败。
  - 两种例外（第 5 节）：平凡的与空的副本什么都不挂；被匹配的前提全被删掉的 `elim`、`dest`（与结论是裸 schematic 变量的 `intro`）不挂这种声明，副本照样存下、照样起名。
- 这类错误下面接一行，说明当时在把哪条规则导入到哪一处（文案在第 13 节）。
- 没有反面的标记。系统从不自动打这个标记。
- 标记记在 concept 的 notes 里，可以事后在块里补（如 `declare (in group) foo [concept_export]`）。
- theory 层写的、形状合适或已经是 note 的规则（3.7）上的 `[concept_export]` 也算：标记记在它的 note 上，与在块里补的一样；
  note 上带着与标记一起写的、有 handler 的添加，它们既不问形状的第三条，也不按"重复"跳过，与块里一样。
  名字取 fact 的 binding，binding 为空时（如 `declare group.foo [concept_export]`）取定理名字的最后一节（7.4）。再标一次也记一条 note；同名的在各处只绑一条。
- 标记可以带 attribute 参数：`[concept_export [simp]]`。参数里的 attribute 只作用在各 import site 的副本上，不作用在 lemma 本身；每个 import site 都挂，不看判据，不绑名字的副本上也挂。
  - 按书写的次序作用；会改定理的（`simplified`、`THEN`、`symmetric`）只在副本上作用一次。
  - 参数是标记自己读进来的原文，各处照原文重挂，theory 层写的标记也一样，没有 handler 的（`cases`、`induct`）在内。
- 没有 handler 的声明（`cases`、`induct` 等）与 theory 层写的标记并排写时不带到副本上：钩子看到的 attribute 还没有求值，
  `symmetric`、`OF` 这类已经作用在存下的定理上，在各处再挂一次就作用两次。要带它们，写进标记的参数，或在块里写 `declare (in C) foo [concept_export, induct …]`（第 15 节第 28 项）。
- instance context 里的 lemma 标 `[concept_export]` 没有效果。nested concept instance 自己的 fact 不随所在的 concept 带。

### 3.3 concept 的 notes
- 每个 concept 一组 notes，记着导入它时要搬的规则，相当于 stock locale 的 `notes`。它只为导入而设，别处不读它。
- note 只有三条来路：
  - concept 自己的规则，有四种：
    - 经 concept 的 target 存下（块里、`context C`、`lemma (in C)`、那里的 `lemmas` 与 `declare`）、定理 global form 第一条前提是这个 concept 的谓词的 fact，
      它带有 handler 的声明、标了 `[concept_export]` 或有名字；
    - 带 attribute 或有名字的 header `assumes`；
    - header note（3.6）；
    - theory 层写的、形状合适或已经是 note 的规则（3.7）；块里照原样存下、第一条前提给不出 note 的 fact 照它办（见下）。
  - view 处做出的副本（3.4）。
  - concept 的块里 `import_concept` 做出的副本（3.5）。
- note 按一般形式第一条前提的 concept 归档。例：group 的块里写 `declare monoid.r_one [simp del]`，记在 monoid 名下。
- 块里照原样存下的 fact（`declare (in C) foo […]`、`lemmas (in C)`、块里的 `unbundle` 交来的不带假设的 fact），第一条前提给不出 note 时（不是 concept 前提、是 `concept ?x`、或不在变量上），照 theory 层写的规则办（3.7）：
  添加、删除、`[concept_export]` 记的 note 都与同一条声明写在 theory 层时相同。
  - 例：theory 层的 `T: x ∈ g9.carrier G ⟹ g9 G ⟹ …`。`declare (in g9) T [simp]` 记成 g9 的一条 note，concept 前提挪到最前；`declare (in g9) T [simp del, simp]` 先记删除 note、再记一条 note，各处的副本最后仍是 simp 规则。
  - 理由：块把这种 fact 的声明直接作用在 theory 上，与 theory 层写同一条声明效果相同。notes 里记的不同，各处的副本就与一般形式对不上，也不出声：块里删了再加，theory 里规则回来了，副本一直删着。
  - 所以同一条声明写在块里，到的副本不比写在 theory 层少。第一条前提是 `D ?x`（`D` 不是 base concept）的照旧原样记成 D 的 note，不问形状。
  - 与 theory 层只差一处：与 `[concept_export]` 一起写的、没有 handler 的声明也带到有名字的副本上，与块里别的 note 一样（3.2）；块这次存下的 fact 带的 attribute 已经求过值。
- base concept `concept` 没有 note：global form 第一条前提是 `concept ?x` 的 fact 不记成 note，后面有没有别的 concept 前提都一样（理由在 3.7 的"不记成 note 的"）。
  - 这只出现在块里照原样存下的 fact 上：`declare (in C) foo [simp]`、`lemmas (in C)`、块里的 `unbundle` 交来的不带假设的 fact 照原样存，`foo` 是 theory 层的 `concept ?M ⟹ P ?M` 时，第一条前提就是 `concept ?M`。
    块里证出的 lemma 的 global form 以 `C ?S` 开头，仍是 C 的 note。
  - 声明照旧在 theory 里生效，只是各 import site 没有它的副本，与这条规则写在 theory 层时一样。
  - 后面跟着别的 concept 前提的（`concept ?x ⟹ group ?y ⟹ …`）不改记到后面那个 concept 名下：它有两条 concept 前提，照 theory 层写的规则办也不是 note（3.7）。要它在 group 的实例上有副本，把它写在 group 的块里。
- 每条 note 的第一条 concept 前提都是它所属的 concept 的谓词。
- 不进任何 concept 的 notes：`concept_instance` 绑的 fact、instance context 里的 lemma、global concept instance 处做出的副本、instance context 里的 `import_concept` 做出的副本、块在自己的结构变量上做出的副本（3.9）。
- item rule 是声明 concept 时系统登记的 concept intro rule，不是 note，导入不复制它。

### 3.4 view 处的副本进 notes
- view `C.q` 处做出的副本，不论在 view 处通没通过判据，都记进 C 的 notes；判据只管这条 note 在 view 处声明不声明。
  平凡的与空的副本（第 5 节）不记：它的陈述到了哪个实例上都还是平凡的。块里 `import_concept` 处（3.5）同样。
  被匹配的前提全被删掉、因而在这一处不挂的 `elim`、`dest`、`intro` 声明（第 5 节），也不随这条 note 带走：前提已经删掉，到了哪个实例上都一样不该挂。
- 例：order 的 `le_refl [simp]`（结论 `le ?O x x`）在 ordered_group 的 view `ord` 上是 `le (ordered_group.ord ?S) x x`，原规则对得上，view 处不声明，但记进 ordered_group 的 notes。
  实例 `N`（`ord.le = myle`）导入 ordered_group 时读到这条 note，做出 `myle x x`，在 `N` 处通过判据并声明。
- 例：ring 的加法 view `add` 是交换群，monoid 的 `r_one [simp]` 在 view 上的副本是 `ring ?S ⟹ x ∈ carrier ?S ⟹ plus ?S x (zero ?S) = x`；
  自己类型上的 ring 实例 `M`（`plus = myadd`、`zero = myzero`）导入 ring 时由它得到 `myadd x myzero = x`。

### 3.5 块里 `import_concept` 的副本进 notes
- concept C 的块里写的 `import_concept x` 做出的副本随 C 带走：它们是 C 的 notes，与别的 note 一视同仁。
- 进 notes 的是 nested concept instance 处声明了的副本（note 上只带它在那里通过判据的那几种声明），与有名字的副本（3.2）；
  判据一种都没通过的规则在 nested concept instance 处没有副本，也就没有 note（第 15 节第 18 项）。
  - 这与 view 处不同。实例可以给 view 的 field 新的值（`ord.le = myle`），view 处没变的规则到了实例上会变，不记就丢。
  - nested concept instance 的 field 是照 ambient structure 的 field 与参数定的：在它那里没变的规则到了所在 concept 的实例上，
    被匹配的部分要么落在 ambient structure 的 field 上（`inv ?G x`），这个实例上直接做的那一条就管它；要么仍写着 nested concept instance 的项，原规则照样对得上。
  - 都记的话，每个实例上会多出带着 `concept (…)` 前提的重复规则，`blast` 会去试它。
- 进 notes 的形式在开头加上 C 的谓词前提。规则上非负的 `consumes` 加一。
  例：group 的块里写 `import_concept sub`，nested concept instance 处声明的是 `concept (group.sub ?G ?H) ⟹ x ∈ ?H ⟹ y ∈ ?H ⟹ x ⊗⇘?G⇙ y ∈ ?H`，
  进 group 的 notes 的是 `group ?G ⟹ concept (group.sub ?G ?H) ⟹ x ∈ ?H ⟹ y ∈ ?H ⟹ x ⊗⇘?G⇙ y ∈ ?H`。
- 这种 note 带一个标记 `through_body`，意思是"这条规则经过了一个 nested concept instance"；由它经 view 再做出的 note 继承这个标记。
- 带这个标记的 note 不再导入到任何 nested concept instance 上。这保证保持最新停得下来。"子群的子群"上的规则要用时写 `use_concept`。
- 例：`int.group` 导入 group 时读到上面那条 note，用 `group int.group` 填掉开头的前提，得到 `concept (group.sub int.group ?H) ⟹ x ∈ ?H ⟹ y ∈ ?H ⟹ x + y ∈ ?H`。
  这不使 `group.sub int.group ?H` 成为 import site。
- 代价由在块里写这条命令的人决定付不付：
  - 每个 import site 上的 note 数至多乘以（1 + 打开了的 nested concept instance 个数）；
  - 结论里没有常量把它与实例连在一起的规则（如上面的 `x + y ∈ ?H`）对得上别的目标，每对上一次要搜一次前提。
  - 不想让每个实例都带，就不在块里写，用的人在证明里写 `use_concept`。

### 3.6 header note
- 包替 header 假设加的 simp 规则 `C ?S ⟹ A ≡ True` 是 C 的一条 note，note 上的声明是 `simp`。包已在一般形式上声明过它，导入不再声明一般形式。
- 判据与起名对 header note 不另设规矩。它没有名字（3.2）：名字归假设本身的 note。
- 关掉它：对一条 simplifier 会由它做出包加的那条规则的 fact 写 `[simp del]`。写在块里与写在 theory 层都删到它在各处的副本。
  - 假设写成 HOL 的公式时，哪种形状都行的写法，是把假设写成等于 `True` 的等式再删：块里 `declare (in C) a[THEN eqTrueI, simp del]`，theory 层 `declare C.a[THEN eqTrueI, simp del]`（`eqTrueI` 是 HOL 的 `P ⟹ P = True`）。
    simplifier 由 `C ?S ⟹ A = True` 做出的 rewrite rule 就是包加的 `C ?S ⟹ A ≡ True`，变量的编号也相同。
  - 假设写成 meta 层的等式或合取（`≡`、`&&&`）时，存下的 fact 照写的样子，`eqTrueI` 用不上：先化成包由它做规则的那个 HOL 的公式，
    写 `declare C.a[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]`，块里同样。
  - 假设是一条关系时，simplifier 由假设本身做出的也是这一条，也可以直接写 `declare (in C) a [simp del]` 或 `declare C.a [simp del]`。
- header note 在删除上不另设规矩：它是 concept 自己的 note，删除照 3.7 的"删除"找到它。
  simplifier 由被删的规则做出的 rewrite rule 里有包加的那一条时（这条假设本身，或变量名相同的重述），这次删除给 header note 记一条删除 note，到它在各处的副本；`iff del` 也是。
  `rule del` 认不出 header note，不给它记删除 note。变量名不同的重述，simplifier 当成另一条规则：一般形式删不掉，副本也不动。
- 假设是等式、否定、合取这类 `mksimps` 另作处理的形状时，simplifier 由假设本身做出的不是包加的那一条：对假设本身写 `[simp del]`，一般形式删不掉，副本也不动；要用上面等于 `True` 的写法（第 15 节第 27 项）。
  写 meta 层的 `[THEN Eq_TrueI, simp del]` 也对不上：存下的定理结论已经是 `≡`，simplifier 原样拿它去比；它的变量存下时重新编号，与包加的那条（照 `RS` 留下的编号）不同。
  证明里反过来：`simp del: C.a[THEN Eq_TrueI]` 的定理不存，编号与包加的那条相同，在这个证明里删掉一般形式（副本不动）；`simp del: C.a[THEN eqTrueI]` 删不掉。

### 3.7 theory 层写的规则
- 要解决的：写在 theory 层的库（TAT、AoA 写的就是这样），simp 与 classical 规则到不了实例与 view。
  例：theory 层写 `lemma inv_inv [simp]: "group G ⟹ x ∈ carrier G ⟹ inv G (inv G x) = x"`，它不是任何 concept 的 note，`int.group` 上就没有 `- (- x) = x`；写在 group 的块里才有。
- theory 层写的规则，形状合适时也记成它那条 concept 前提的 concept 的一条 note（像 `lemma (in C)` 那样），此后保持最新照常。
- 看哪些声明：与块里的 fact 一样，规则带的每个有 handler 的声明都算：`simp`、`iff`、`intro`、`elim`、`dest`、extended cong 的 `cong`、`[concept_intro]`。
  `[concept_export]` 也算：它只要形状的前两条；与标记一起写的、有 handler 的添加也不问第三条，也不按"重复"跳过（3.2）。
- 形状，三条都满足才记成 note：
  - 规则恰有一条 concept 前提，它是 `C ?x`，`?x` 是 schematic 变量，`C` 不是 base concept `concept`。
  - 这条前提在哪个位置都行：记 note 时把它挪到最前，规则上非负的 `consumes` 加一。
    理由：classical reasoner 拿第一条前提当主前提，theory 层的 elim、dest 规则合理的写法是 `x ∈ Units G ⟹ group G ⟹ …`。
  - `?x` 出现在这种声明的工具拿去匹配的那一部分里，就是它的 handler 比的那一部分（第 5 节）：
    `simp`、`iff` 是 simplifier 由它做出的规则的左边，`intro` 是结论，`elim`、`dest` 是主前提，extended cong 的 `cong` 是左边，`[concept_intro]` 是结论。
- 已经是 note 的规则不问形状的前两条：规则的第一条前提是 `C ?x`（`C` 不是 base concept）、命题与 C 自己的一条 note 相同时，theory 层给它的添加与 `[concept_export]` 照原样记成 C 的一条 note，前提不挪。
  第三条与"重复"照常。
  - 这种规则是块里带声明或标了 `[concept_export]` 存下的、多带一条 concept 前提的 lemma，与块里照原样存下、记成 note 的 fact（3.3）；恰有一条 concept 前提的本来就合形状。
  - 例：g 的块里 `two [simp]`，global form 是 `g ?S ⟹ d ?D ⟹ …`。theory 层 `declare g.two [simp del]` 记删除 note，各处的副本删掉；之后 `declare g.two [simp]` 记成 g 的一条 note，副本回来。
  - 理由：删除找 note 不问形状；添加问的话，theory 层删了再加，theory 里规则回来了，副本一直删着，也不出声（与 3.3 同一个理由）。
    theory 层写的两条以上 concept 前提的规则不记成 note，是因为导入只代换 note 归档的那一条前提，归哪个 concept 只能看哪一条碰巧写在前面；已经是 note 的规则，这一点块已经定了。
  - 还不是 note 的照旧不记：块里不带声明、也没标 `[concept_export]` 的这种 lemma，theory 层给它加声明到不了各处；要它到，写 `declare (in C) foo […]`。
  - 这里比的是整个命题，删除照工具自己的比法（simp、iff 比 rewrite rule，`[concept_intro]` 不计变量名），所以还剩两处对不上：
    第 15 节第 29、30 项。
- 不记成 note 的（第 15 节第 5、19 项）：
  - 两条以上 concept 前提、还不是 note 的规则；没有 concept 前提的规则；
  - 唯一的 concept 前提是 base concept 的（`concept ?x`）规则：它讲的是这个类型的每个结构。
    base concept 在一条 lookup chain 上每个类型层各出现一次（如 `ring.add S` 与 `group.monoid (ring.add S)` 上），记成 note 时同一个 import site 会得到同一条 note 的两份副本。
    块里照原样存下的 fact 也一样：第一条前提是 `concept ?x` 的都不是 note，不论后面有没有别的 concept 前提（3.3）。
  - locale 的 fact；interpretation 的 fact；
  - ML 里 `addsimps`、`addIs` 加的；
  - 证明里的声明（`simp add:`、`have [simp]`）；
  - `open_bundle b begin … end` 块里声明的规则：它们在 `end` 时由 bundle 的 target 直接存进 theory，不经过下面的钩子；要它们成为 note，在块后写 `unbundle b`。
  - 块里的 lemma 多带一条 concept 前提时是 note，所以块里与 theory 层在这一点上不同。它已是 note 之后，theory 层给它的声明照上面"已经是 note 的规则"记。
- 删除：有 handler 的声明的删除（`[simp del]`、`[rule del]`、`[iff del]`、extended cong 的删除、`[concept_intro del]`）记成删除 note，照第 4 节的"删除"跟到各处的副本。
  写在 theory 层的与写在块里的（包括 `declare (in C) …`）用同一个办法找 note。
  - 找哪些 note：concept 自己的 notes（块的、header 的、theory 层的）里工具认得出是这条规则的，每个命题各取最近记下的那条，各记一条删除 note；不先判形状。
  - 块里的删除，被删的 fact 是块这次记下的 note 时，它自己的命题不另找：这次记下的那条 note 带着这条删除，它就是这个命题的删除 note。
    别的命题的删除 note 排在它前面，所以同一条命令里写在删除后面的添加（`[simp del, simp]`）在各处最后生效，与 theory 里一致。
  - 被删的 fact 不是块这次记下的 note 时（块里照原样存下、第一条前提给不出 note 的，3.3），整条照 theory 层办：删除照上面找 note，同一条命令里写在它后面的添加照形状与"重复"另记一条 note，排在删除 note 之后。
  - 比法照工具自己的：simp 比 simplifier 由它做出的 rewrite rule，`rule del` 比规则本身，`iff del` 两样都比；变量名不同就是另一条规则。
    被删的规则按它记成 note 时的样子比：concept 前提挪到最前（形状的第二条）；下面的"重复"也这样比。
    所以 theory 层删 `A ⟹ C ?x ⟹ B` 时，变量名相同的 note `C ?x ⟹ A ⟹ B` 也被取回，stock 的工具不会删它（第 15 节第 19 项）；
    两条规则在各 import site 上的副本相同，theory 层对前一条写 `[simp]` 也已被当成后一条的重复。
  - 例：header 假设 `a` 标了 `[simp]` 时，`declare C.a [simp del]` 找到两条 note：`a` 自己的与它的 header note（两者做出的 rewrite rule 相同），各记一次删除。
  - 例：块里有 `p [simp]: "A"` 与 `q [simp]: "A = True"`，simplifier 由两者做出的是同一条 rewrite rule。
    `declare (in C) p [simp del]` 在 theory 里删掉这条 rewrite rule，`q` 也不再是 simp 规则；这次删除除了 `p` 自己那条 note，还给 `q` 记一条删除 note，`q` 在各处的副本同样删掉。
    之后 theory 层写 `declare C.q [simp]` 不算重复，记成 note。
  - 一条 note 做出几条 rewrite rule（如合取）、只有一部分与被删的规则相同时，这条 note 也被取回，它在各处的副本整条删掉；theory 里它其余的 rewrite rule 还在（第 15 节第 22 项）。
  - 每条删除让它的工具把 concept 自己的每条 note 认一遍（simp 是每条做一遍 rewrite rule），一条删除的时间随 concept 自己的 note 数增长（第 15 节第 22 项）。
  - 块里的 `[concept_intro del]` 也照这个办法找 note，比的是 intro table 认规则的命题（变量名不计）。
  - `iff` 照 `iff` 整个处理，它的 classical 与 simp 两半不分开记。intro、elim、dest 的删除都是 `[rule del]`。
- 重复：最近一条有这个命题与这个声明的自己的 note 是一次添加、之后没被删过时，这次添加跳过。
  例：同一条规则声明两遍；块里的规则在 theory 层再声明一次。
  "删过"不论用哪个 attribute：`[intro]` 之后的 `[rule del]`、`[simp]` 之后的 `[iff del]` 都算，之后再写 `[intro]`、`[simp]` 就记成 note。
  与 `[concept_export]` 一起写的添加不跳过（3.2）。
- 先声明后删除的留成一对 note，以后的每个 import site 都重放这一对（第 15 节第 19 项）。
- 入口：一个钩子，调在 Isabelle 把 theory 层的 notes 存进 theory 的那一处的末尾（`Generic_Target.theory_target_notes`；改 concept 的 Isabelle 树）。
  - 经过它的：theory 层的 `lemma`、`declare`、`lemmas`、无名的 `context … begin … end` 连同它开着的各层、`unbundle`。
  - 不经过它的：interpretation、locale 里的 fact、包自己往 theory 存 target 的 fact、导入自己声明的副本。
  - 钩子交来的是 global form 的 fact 连同各自的 attribute，以及 Isabelle 为它们存下的结果；钩子上什么都没登记时不调用它。
  - 块里照原样存下、第一条前提给不出 note 的 fact 不经过这个钩子：块把它交给同一段处理（3.3），一条 fact 只在一处记 note。
  - 每条记 note 的命令把打开的 import site 与它们 lookup chain 上的 notes 扫一遍，时间随打开的 import site 增长（第 15 节第 21 项）。
- theory 层的 `[concept_intro]` 规则：
  - 它照旧登记进 intro table，intro table 的补全照管它（B 区文件）；
  - 形状合适或已经是 note 的另记成 note，这些 note 只在导入仍为 `[concept_intro]` 做副本的三种地方（4.3）做副本；
    所以 `use_concept` 与块里的 `import_concept` 对这种规则也有用，不论它写在哪里；
  - 导入不再做 `[concept_intro]` 副本的 import site 在准备之前先把这种 note 筛掉；标了 `[concept_export]` 的 note 不筛（3.2）。
- theory 层写的 `[concept_export]` 照 3.2 记在 note 上。

### 3.8 notation
- notation 只来自用户写的 mark（D 区文件）。导入只在一处碰它：
  concept 的块里对不带参数的 nested concept instance 写 `import_concept`（如 `opp`）时，把它的符号并进这个 concept 的 notation table；
  带参数的 nested concept instance 与 global concept instance 不加。【以 D 区文件为准】

### 3.9 块在 concept 自己的结构变量上导入
- 是什么：concept 自己的 notes（块里存下的、header 假设、theory 层写的形状合适的规则，3.7）里的规则，在 concept 自己的结构变量上再声明一份用 concept 的等式
  （node 的等式、`where` 映射的 leaf 的等式）改写过的副本，
  给没有入口先化规则的工具用。
- 例：`ghom` 这样的 concept 的块里写的 `[intro]` 规则提到 `group.monoid (GA h)`，用户的目标经 simp 成了 `MA (monoid_hom h)`；
  classical reasoner 不化简规则，没有这份副本时 `auto` 用原规则不声不响地失败。
- 种类：`intro`、`elim`、`dest`、`iff` 的 classical 一半、extended cong 的 `cong`。
  `simp` 与 `[concept_intro]` 在这里什么都不做：simp 规则进 simpset 之前已先化成下层的写法（类型层文件），intro table 由补全管（B 区文件）。
- 只在规则里有 concept 的等式改得动的地方时做，先用一道不改写的检查挑出这种 note；实例的等式、selector 在实例上的值不引起这一步。
- 做法：
  - 它不是一种 import site，而是记完 note 之后的一步，只看这条命令刚记下的 concept 自己的 notes；所以只在记下 note 的那条命令里花时间。
    块里存下的 fact、concept 声明时的 header 假设、theory 层写的规则（3.7）记完 note 之后都做这一步；theory 层的删除因此也删到这些副本。
  - 每个 concept 准备一次 `C ?S ⟹ C ?S`，用做副本的那一个函数（6.1）做副本，各 handler 的 `needed` 照常判。
  - 副本照 `use_concept` 的做法现做：`C ?S ⟹ C ?S` 照 view 处那样准备，假设出来的 `C S` 先不拆，做副本时一旦有一条规则的改写要启动搜索才拆
    （第 9 节末的做法；那里"没有前提、没有 schematic 变量"的条件对这一步不适用）。
  - 副本按 concept 存在 theory 数据里（合并 theory 时取并），不起名，不进 import site 的记录；删除经存着的副本做。
  - 每个 handler 登记时注明它在这里做什么（第 4 节）；`iff` 的 classical 一半由 Isabelle 树导出的一个函数给出，`[iff?]` 的副本不进 claset。
- 已接受的后果在第 15 节第 6 项与第 20 项。后一条：别的 import site 的判据只拿一般形式比，不拿这份副本比，
  一处的 classical 副本只是这份副本的实例时仍声明，classical reasoner 里可能多一条重复的规则。某一步失败时报错下面接的那一行在 13.1。

## 4. handler

### 4.1 是什么
- concept 在 theory 数据里存一张表，从 attribute 的全名到一个 handler。导入在一处处理一条 note 时，对这条 note 的每条声明查表；查得到就照它的 handler 做，查不到就不管。
- 一条 note 的声明都没有 handler、又没标 `[concept_export]` 时，这条 note 在这一处不做副本。
- handler 只从 ML 登记，不加 Isar 语法，没有用户可见的文案。它有两个函数：
  - `needed`：这条声明在这个 import site 要不要。它在 theory 自己的上下文里跑，收到：
    - 一般形式（第 5 节）、做好的副本、这条声明的 source；
    - 判据"对到的是不是这一处的结构"那一步要的三样：这一处的变量还固定着的副本、填进去的那个 fact 的 structure term、问一条 concept fact 在这一处证不证得出的函数。
  - `declare`：怎样把这条声明挂到副本上。theory、开着的块的每一层、证明上下文各做一次，不显示位置。
    默认是把 attribute 本身挂在副本上，与 stock 的 locale 重放一样；删除也走它，挂的是带 `del` 的 attribute。
- 登记时还注明：
  - 工具拿规则的哪一部分去匹配：theory 层的钩子（3.7）只为那一部分含结构变量的声明记 note。
  - 工具由一条定理做出哪些规则，每条规则的前提、匹配时定下来的项：第 5 节"看得出结构"的两条照它判。写成没有规则时，这两条对它的声明总算满足；
    内置的只有 `[concept_intro]`（匹配定不下来的变量由 reasoner 自己处理，B 区文件 8.1）与只管删除的 `rule`。
  - 工具凭哪些命题认一条规则：删除凭它找 note（3.7 的"删除"），规则按记成 note 时的样子（concept 前提在最前）。`simp` 是 simplifier 由它做出的 rewrite rule；`iff` 是这些加规则本身；`[concept_intro]` 是规则本身、变量名不计；别的是规则本身。
  - 在 concept 自己的结构变量上（3.9）做什么：什么都不做、做自己、或交给另一个 handler。每个 handler 登记时都写明这一项；别的包的 handler 写"做自己"，与它在别的 import site 上一样。
  - 可以注明"攒一批"：它的添加不逐条做，在下一条删除之前与调用结束时一次交给 `declare`。
  - 可以注明它在 view 处与全局实例处不声明：那里只有标了 `[concept_export]` 的 note 带着它的声明，全局实例处也不为它做副本（4.3）；内置的只有 `[concept_intro]` 注明。
  - 可以注明它的删除只交给这一处挂过它的添加的键（4.6）；内置的只有 `[concept_intro]` 注明。
- 只关心"工具拿规则的哪一部分去匹配"的包，用现成的 `needed` 与默认的 `declare` 即可。
- 每对"note 与 import site"至多做一次副本，几个 handler 共用；只有某个 `needed` 要它时才做。

### 4.2 声明的先后
- 一次调用里：
  - note 照记下的先后处理：lookup chain 上从根到叶，同一个 concept 的 notes 里先记下的在前。各条声明（添加与删除）照这个先后逐条生效，与 stock 的 locale 重放 notes 一样。
  - 副本全部从调用开始时的 theory 做出，做完之后才声明。
  - 例：group 里先有 `foo [intro]`，后来写了 `declare foo [rule del]`；之后新建的 `int.group` 上先声明 foo 的副本、再把它删掉，结果与 group 里一致。
  - 不做"添加碰上后面的删除就两条都不做"的抵消：删除之后工具里留下的与从没加过不一定相同。
  - 攒一批的 handler 排在同一段里别的声明之后。
- 几次调用之间是到达的先后：旧 import site 照规则到来的先后声明，以后才建的 import site 在一次调用里从根到叶声明。
  所以同一组规则在两处被试的先后可以不同；一处最后有哪些声明不受影响。副本被试的先后不作保证。

### 4.3 `[concept_intro]` 的 handler：只在三种地方做副本
- intro table 里的 concept intro rule 由 B 区的补全在 theory 层保持完整，补全做的正是这个 handler 在 view 处与全局实例处做的事。所以它登记时注明在这两种地方不声明（4.1）。
- 仍做 `[concept_intro]` 副本的三种地方：
  - concept 的块里 `import_concept` 打开的 nested concept instance 处；
  - instance context 里打开的 import site；
  - `use_concept`。
- 这三种地方的组合比补全自动做的更深（实例套在实例的参数上、nested concept instance 的 nested concept instance），是用户要了才做的。
- 只是在这两种地方不声明，handler 还在：
  - 标了 `[concept_export]` 的 lemma 上的 `[concept_intro]` 在每个 import site 照旧经它的 `declare` 挂上；
  - 有名字的副本、`of_concept`、xOF 不受影响。
- 比的是结论。它攒一批。
- 它的 `declare`：
  - 在 theory 上把这一批合成一次登记，作为系统登记的 concept intro rule 进 intro table，每条带着 `through_body` 标记的值：
    与这一处由这条副本做出的 note 相同，即在 nested concept instance 处做的为真，由带标记的 note 做的也为真；
  - 在开着的块的各层什么都不做（各层读 theory 那一部分）；
  - 在证明上下文里把 attribute `[concept_intro]` 挂在副本上（note 带 `!` 时带 `!`）。
  - 删除不攒：对挂过 `[concept_intro]` 的键下存着的副本挂 `[concept_intro del]`（4.6）。
- 这样登记的副本是登记的规则，照 B 区对系统登记的规则的规矩拆开、activation（7.2）；
  与补全补出的规则是同一个命题时两条合并：留下的是登记的这一条，标记取两条里不带的那一个（两条都带才带）。
- nested concept instance 处的副本照旧是所在 concept 的 note，带 `through_body`；补全把它登记的规则带到所在 concept 的 view 与实例上，
  并读这个标记，不再把它带进别的 nested concept instance。这保住 3.5 的规矩：带 `through_body` 的 note 不到 nested concept instance 上。补全怎样对待这个标记（规则在 B 区文件）：
  - 带标记的规则不与 nested concept instance 的声明一起补，代值的一步与照现在的样子改写的一步都不走；
  - concept 的等式、global concept instance 的等式、向前作用的规则照样作用在它上面，得出的仍带标记；
  - 补出来的规则与向前的产物继承标记；用 nested concept instance 的声明补出来的规则也带上标记。
- view 处与全局实例处都已经不做副本，每一步之前做过对照检查（第 14 节第 4、5 项）。

### 4.4 其余七个
- `simp`、`iff`、`intro`、`elim`、`dest`：判法照第 5 节；`declare` 是默认的。
- `rule`：只管 `[rule del]`；`intro`、`elim`、`dest` 的删除经它。
- 在 concept 自己的结构变量上：`simp` 什么都不做；`intro`、`elim`、`dest`、`rule` 做自己；`iff` 交给它的 classical 一半。
- extended cong 的 `cong`（`[cong "关系"]`）：
  - `needed` 要两条都成立：
    - 副本本身读得成 extended cong 规则：关系照副本自己的形状读，与 `[cong "R"]` 读规则一样，关系还没登记也读得成（副本存下，关系登记之后才起作用）；
    - 一般形式不在副本的左边做副本做的事，或者只在别的结构上做、而那个结构在这里不满足它的 concept（与第 5 节"对到的是不是这一处的结构"同一个判法；比的部分是左边）。
  - "一般形式在副本的左边做副本做的事"由 extended cong 判：副本的左边与结论的关系是一般形式的实例（单向匹配，连类型），
    并且在这个匹配下副本改动的每个参数，一般形式都以支配它的前提改动（同一关系、至少同样的假设）；条件不比。
  - 读不成 extended cong 规则的副本不声明，也不留在 import site：普通的 cong 规则、自反定理、关系被实例化成等号而退化的副本、形状被拒的副本。
  - `declare` 把副本登记成 extended cong 规则；删除照 extended cong 的删除。两者都用副本形状里的关系；
    上面的比较把一般形式与副本都用一般形式形状里的关系读（副本里实例化了的关系读不成一般形式）。import site 上不印关系没登记的 warning，它只在写规则的地方印。
    在 concept 自己的结构变量上做自己。
  - extended cong 化简一个子项时只用一条规则（最具体的；一样具体的取最后声明的），规则之间没有冲突的 warning。
    所以同一个 head 上一样具体的两个副本，后声明的那个被选中。
  - 跳过不丢东西，要条件求解知道"nested concept instance 的元素也是 ambient structure 的 carrier 的元素"（由 `concept (G.sub H)` 与 `if` 子句得出）；这归 B 区。
- 带下标前提的 cong 规则：下标前提是规则里让结构或它的一个 field 这个参数也能变的那条前提，如 `?S = ?G'`、`xc.carrier ?S = ?A'`。
  这种规则的副本取下面三种样子里第一种读得成 extended cong 规则的；三种都读不成时取第一种，它不导入。
  - （一）照每条规则一样填完、改写，前提照一般形式留着。
  - （二）把下标前提换成等式：前提 `a = ?X` 让参数 `a` 变、`a` 由 import site 填成时，`?X` 取成 `a` 把其中 import site 的变量换了名字的样子，
    这条前提换成每个被换的变量一条等式（`k = k'`，新名字是原名加一撇）。改写之后，新变量在别处都不再出现的等式消掉。
    - 例：parameterized 的 global concept instance `xw k j`（`carrier = "{j}"`、`op = "opw k"`）上，
      `?S = ?G' ⟹ ueqx x x' ⟹ ueqx y y' ⟹ ueqx (op ?S x y) (op ?G' x' y')` 的副本是 `k = k' ⟹ ueqx x x' ⟹ ueqx y y' ⟹ ueqx (opw k x y) (opw k' x' y')`。
  - （三）把（二）的等式全用自反消掉：改写把参数放进了复合的参数里时（如 `op = "opw (Suc k)"`），下标在这条副本里不再化简。
  - 先后的理由：（一）带着一般形式的全部前提；（二）在（三）前，因为只代入会让参数在这条规则里不再化简，是一处功能上的损失。
  - 【待定】库里怎样写这条前提。extended cong 只把"左边的一个参数与右边同一位置上的变量"之间的前提读成那个参数的改写；
    读得成的两种写法是前提写在整个参数上（`group.monoid S = M'`），或在声明这个 field 的 concept 的块里写（`G = G'`）。

### 4.5 不导入的 cong 规则
- 普通的 `[cong]`（不带关系）：simplifier 里一个运算只有一条普通 cong 规则，后登记的顶掉先前的。group 里关于 `mult` 的一条导入到 `int.group` 上就会顶掉 `+` 原有的。
- `[cong entailment]` 规则与自反定理：不导入。

### 4.6 参数里的项、删除
- 参数里的项：导入整体不是一个 morphism，参数里的项另用一个只改写项的 morphism（照做副本的实例化，再用做副本那一遍的 simpset 改写）作用在 attribute 的 source 上，用到时才算。
  内置的八个都用不到它。
- 删除：一条声明是删除（第一个参数是 `del`）时不做副本、不跑判断，在每个 import site 把这条规则存着的副本交给它的 `declare`；这一处没有存着的副本时不挂。
  存着的副本按删除那条 note 自己的键找（import site、structure term、原规则的命题），这次调用里前面刚声明的也在内。
  `[concept_intro del]` 只在这一处、这个键下给这条规则挂过 `[concept_intro]` 时才交给 `declare`；存着的副本只是为别的声明（如 `simp`）留的时不挂。
  所以在 view 处与全局实例处它只到标了 `[concept_export]`、与标记一起写了 `[concept_intro]` 的 lemma 的副本；那里补全给出的规则由 B 区随原规则的删除收回，用户自己写的同一命题的规则留着。
- 删除要跟到所在 concept 的 notes：在副本会进 notes 的 import site（view 处，块里打开的 nested concept instance 处），这一处在删除那条 note 自己的键下做出过 note 时，
  删除也记一条 note（定理就是那条 note 的定理，不做副本；原规则、落在的项、标记与那条 note 相同），照保持最新一层层传下去。
  - 例：group 里写 `declare foo [rule del]` 之后，ring 经 `ring.add` 做出的那条 note 也带上这条删除，`int.ring` 上已有的副本被删掉，以后的 import site 也不再挂它。

### 4.7 后登记的 handler
- 后登记的 handler 不补已经处理过的"note 与 import site"，所以 handler 要登记在定义那个 attribute 的 theory 里，赶在任何 concept 用它之前。
- 同名再登记时后来的取代先前的；合并 theory 时留排在前面的 parent 的。

## 5. 判据：什么叫"不导入就无法生效"

- 逐个声明判：一条 lemma 带 `[simp, intro]` 时两种声明各判各的，副本只拿到通过的那几种；一种都不通过就不做副本。
  每种声明的判法就是它的 handler 的 `needed`；下面是 concept 自己登记的那几种的判法（extended cong 的在 4.4）。
- 拿这条 note 的一般形式（structure term 是变量的那一条；view 处做出的 note 就是存着的那条 note）去对做完的副本，只对下面说的那一部分：
  副本的那一部分不是一般形式那一部分的实例（单向匹配，连类型）时，原规则在这一处用不了，需要副本。
- 不用"不相等"来判：只代入了 import site 的 structure term 的左边（如 `Units int.group`）与一般形式不相等，却仍是它的实例，不该导入。
- 比哪一部分，看这种声明的工具自己不会去改写哪一部分：
  - `simp`：simplifier 从这条定理做出的每条 rewrite rule 的左边。这些规则有两种：等式，与登记过的关系的陈述 `l R r`（左边是 `l`，照 simplifier 自己的读法读出）。
  - `[concept_intro]`：结论。
  - `intro`、`elim`、`dest`、`iff`：只看匹配位置。`intro` 看结论；结论是裸的 schematic 变量时看被消耗的前提（`consumes n` 的前 n 条，没有标时第一条），
    所以 `elim` 看主前提；`dest` 看第一条前提；`iff` 看左边。
  - 数前提时 concept 前提不占位置，note 与副本都这样数。
- 对上了还要看对到的是不是这一处的结构：
  - 一般形式第一条 concept 前提 `C ?S` 里的 structure term 是变量时，副本的那一部分对上一般形式的那一部分，要再看匹配给 `?S` 的是什么。
  - 是这一处填进去的那个 fact 的 structure term，或那一部分不提 `?S`，算对上；是别的项 `w` 时，`C w` 在这一处证得出（不留条件）才算对上。
  - 副本的每一部分都要有一个算对上的一般形式的部分，否则需要副本。
  - 例：`concept 'a cl = "'a monoid" + assumes …`，`concept 'a rl = "'a monoid" + v: "'a cl" where carrier = carrier`，cl 的块里 `cs [simp]: "fz carrier = one"`。
    view `rl.v` 上的副本 `rl ?S ⟹ fz (carrier (rl.monoid ?S)) = one (rl.v ?S)` 的左边对上原规则的左边时，结构变量对到 `rl.monoid ?S`，
    `cl (rl.monoid ?S)` 证不出，所以声明副本。
  - 相近而不声明的：nested concept instance 沿用 ambient structure 的运算（`monoid.sub ?S ?H` 只把 carrier 换成 `?H`），
    规则被匹配的部分只提这些运算时对到的是 `?S`，`monoid ?S` 证得出，原规则用得上。
  - 那个结构恰好也满足 `C` 时，原规则在它上面用得上，这一处自己那一条不声明。
  - 在哪里问：
    - import site 在做副本的那个上下文里问（theory，加这一处的前提；nested concept instance 处再加它的 concept 前提，这条前提照判断 ambient structure 的前提的场合拆）。
    - `use_concept` 在证明的上下文里问：fact 与它的前提先照证明里内部调用的场合拆开
      （上限是 `concept_extraction_limit_in_nested`，不接着做证明里早先被上限拦下的工作）。
  - theory 层的判断在声明那一刻做，以后不重做：当时证不出、后来证得出，多留一条重复的副本，无害；
    当时证得出、后来依据被删，那一处的规则回到对得上却用不了（第 15 节第 23 项）。
  - 这一处的前提，与它们和这一处的 fact 沿 lookup chain 给出的 concept fact，直接算证得出、不搜；一处之内同一个目标只搜一次。
- 下面几种副本即使通过也不挂这种声明：
  - 会把目标原样交还的：rewrite rule 两边相同（如改写成了 `() = ()`）；`intro`、`dest` 规则有一条前提与结论相同。
  - 平凡的副本：结论成了 `True`、`t = t` 或 `t ≡ t`（如 carrier 是 `UNIV` 时的闭包规则；header note 的副本 `True ≡ True`）。空的副本：有一条前提成了 `False`。这两种什么声明都不挂，也不起名（3.2）。
  - `elim`、`dest` 的副本没有前提。
  - `elim`、`dest` 的被匹配的前提（标了 `consumes n` 时前 n 条，没标时第一条）全部成了 `True`、被删掉的（6.4 第 3 步）：
    删掉之前它对不上任何假设，删掉之后它对每个目标都去试。结论是裸 schematic 变量的 `intro` 同样。
    只删了其中几条时照常挂，`consumes` 减去删掉的条数。不挂的副本照样存下、照样起名，删完之后一条前提都不剩的也一样（上一条只管声明）。
    标了 `[concept_export]` 的照字面挂的声明也这样跳过（3.2）。
  - `simp`、`iff` 的副本带着不是 concept 前提的前提，而那些前提里有左边没有的 schematic 变量（项的或类型的；对关系的陈述，关系那一项里的变量也算左边的）。
    concept 前提里的变量归下一条管。
  - 看不出结构的。副本的 concept 前提里有 schematic 变量（项的或类型的）时，工具由它做出的每条规则都要满足两条，才挂这种声明：
    1. 各条 concept 前提里的每个 schematic 变量，匹配之后都定得下来。匹配定下来的是：`simp`、`iff`、`cong` 的左边，连同关系那一项；`intro`、`elim`、`dest` 的匹配位置；
    2. 匹配定下来的部分里至少有一个类型属于某个 concept 的子项，看得出规则在讲一个结构。
    - 挂：`concept (group.sub ?G ?H) ⟹ 𝟭⇘?G⇙ ∈ ?H`。不挂：整数上的 `concept (group.sub int.group ?H) ⟹ 0 ∈ ?H`（第 2 条：`0 ∈ 任何集合` 都会去试）；
      `concept (group.sub ?G ?H) ⟹ ?H ≠ {}`（第 1 条：`?G` 定不下来）；`concept (mn ?n) ⟹ P {0..?n}`（第 2 条）。
    - concept 前提里没有 schematic 变量的不受影响：没有前提 q 的副本；不带参数、带 `if` 的实例（`concept cnd ⟹ ?x + 0 = ?x`），它的前提每次问的是同一件事。
    - 在这里不挂的，在证明里用 `use_concept` 挂上。
    - view 处与 nested concept instance 处因这两条没挂的声明，照样随 note 到所在的 concept：到了全局实例上，concept 前提里可能已经没有变量。
      例：carrier 是 `UNIV` 的 nested concept instance `nall` 上 `concept (ngm.nall ?S) ⟹ ngv UNIV` 不挂，到 `nzi` 上 `concept (ngm.nall nzi) ⟹ ngv UNIV` 挂。
      那里判"需不需要"与"变没变样"时，拿来比的一般形式是 concept 的原规则，因为 note 的规则哪里都没有声明过。
- 例（`int.group`：`carrier = UNIV`、`mult = (+)`、`one = 0`、`inv = uminus`）：
  - `inv_inv [simp]`：左边 `inv int.group (inv int.group ?x)` 变成 `- (- ?x)`，导入。
  - `Units_carrier [simp]: Units ?G = carrier ?G`，实例没有关于 `Units` 的 `rewrites` 等式：左边 `Units int.group` 没变，不导入；一般形式在 `Units int.group` 上照常触发。
  - `unitsI [intro]: x ∈ carrier ?G ⟹ x ∈ Units ?G`：结论没变，只有前提变了（`x ∈ UNIV` 成了 `True`、被删掉），不挂 `intro`；
    副本与一般形式不同，有名字 `int.group.unitsI: x ∈ Units int.group`（3.2）。
- 判据读做完的副本，不另外维护"哪些 field、常量会被改写"的清单，判之前也不做预检。
- 已知不导入的两种：左边不含结构变量的 simp 规则（块里的 lemma `x ∈ carrier \<S> ⟹ f x = g x`，`f`、`g` 与结构无关；极少见，不另设规则）；
  结论没有变的 `[concept_intro]` 规则。
- 同一组不重复做：一组 note 经几条路径（读这一组的那一处与它从哪个 concept 的 notes 读，8.6）到达同一处时，在这次导入里处理过的、在副本要进的那个 concept 的 notes 里已有的、在 lookup chain 各 concept 的 notes 里已有的跳过；
  不比 theory 里别的 import site（后声明的 family 成员要照自己的 `rewrites` 等式重做祖先的 note）。
  - 比较之前把 structure term 用 selector Simpset 改写一次，写法不同而 structure term 相同的路径也认得出；这只用来判跳不跳，存着的副本的键不变。
  - 被跳过的路径不给 `[concept_export]` 的副本起它自己的名字，只有先到的那条路径的名字。
  - lookup chain 各 concept 的 notes 里已有的组排在这次新走的 view 路径之前，所以哪条路径先到不随写法的顺序变。
  - 例：group 的块里写过 `import_concept sub`，ring 的 view `add` 就把这些 note 带到 `group.sub (ring.add ?S) ?H` 上、记成 ring 的 note；
    ring 的块里再写 `import_concept add.sub`，要取的正是这一组，这条命令什么都不做；先后反过来时同样只取一次。

## 6. 做副本

### 6.1 一个函数
- 所有副本都由一个函数做：不起名的、`[concept_export]` 的、`[concept_intro]` 的、`use_concept` 的、`of_concept` 与 xOF 现做的、保持最新时做的、块在自己的结构变量上做的。
- 它收三样：一条 note；一个 import site，或代替它的一条 concept fact（`use_concept`、`of_concept`、xOF 交来的，6.2 末；3.9 的 `C ?S ⟹ C ?S`）；调用开始时的 theory。
  两者都给出三项：它的 concept `D`；structure term `t`（import site 的参数是 schematic 变量）；
  给出 concept fact 的那条定理：import site 的是 `[q ⟹] D t`，至多一条前提 `q`；交来的 concept fact 可以带几条前提（6.2 末）。
- 它交回副本，一条定理；声明与名字都挂在它上面。
- 结果只由规则、import site、调用开始时的 theory 决定：它读 theory 里的 selector Simpset（连同 6.6 的固定规则、到那时为止声明的 `rewrites` 等式与 `[concept_import_simp]` 的增删）、
  intro table 的 static part、Config 值与步数上限；不依赖调用处的上下文，也不依赖一次调用里各条规则的先后。
- 副本做出之后不再变；同一条规则在同一处晚些时候再做可能不同，所以每个 import site 存下它声明过的副本（第 7 节）。

### 6.2 import site 的种类与前提 q

| import site | structure term `t` | 给出 concept fact 的定理 | `q`，也是这一处每条副本的前提 |
|---|---|---|---|
| 不带参数、不带 `if` 子句的 global concept instance `int.group` | `int.group` | 它的 fact `group int.group` | 没有 |
| 带参数、不带 `if` 子句的 global concept instance `int_mod` | `int_mod ?n` | 它的 fact `ring (int_mod ?n)` | 没有 |
| 只带 `if` 子句、没有参数的 global concept instance `f` | `f` | `f.of_concept : concept f ⟹ field f` | `concept f` |
| 带参数、带 `if` 子句的 global concept instance `id_hom`（C 区文件的例子） | `id_hom ?K` | `id_hom.of_concept : concept (id_hom ?K) ⟹ group_hom (id_hom ?K)` | `concept (id_hom ?K)` |
| nested concept instance `group.sub` | `group.sub ?G ?H` | `group.sub.of_concept` | `concept (group.sub ?G ?H)` |
| 不定义常量的成员 `int.comm_monoid` | `int.monoid` | 它的 fact `comm_monoid int.monoid` | 没有 |
| 同上、所接的成员带 `if` 子句 `frac.field` | `frac.ring ?D` | 它的 fact | `concept (frac.ring ?D)` |
| view `ring.add` | `ring.add ?S` | `ring.add : ring ?S ⟹ comm_group (ring.add ?S)` | `ring ?S` |

- q 怎样定：
  - 实例的 structure term `t` 的 hidden field 是字面的 `True` 时，实例自己的 fact 消掉 concept 前提，副本没有前提；
  - 不是时（带 `if` 子句的 global concept instance、nested concept instance），副本的前提是 `concept t`；
  - view 处是所在 concept 的前提 `C ?S`。
  - 唯一的 `if` 子句就是字面 `True` 的实例（`if c: "True"`）算没有。
- 这与 instance context 假设不假设 `concept t` 是同一个判断，两处共用一个函数。
- import site 只有上表这几种（`concept_instance` 不能写在 instance context 之内）。
  nested concept instance 那一行里，ambient structure 的位置上不一定是变量：块里写路径打开的是最后一段在 lookup chain 上所在的项上的那个实例（2.5），如 `group.sub (ring.add ?S) ?H`，
  instance context 里打开的是 `group.opp (group.sub ?G ?H)`、`group.sub int.group ?H`；它们的 q 是这个 structure term 的 `concept (…)`。
- `of_concept` 与 xOF 交给函数的不是 import site，而是一条 concept fact（`of_concept` 的是证出来的，xOF 的是用户给的）：
  - `D` 与 `t` 从这条 fact 读出，"给出 concept fact 的定理"就是它自己。
  - 它可以带 hyps，hyps 留在副本上。
  - "import site 的参数"对它只指它自己的 schematic 变量；调用处已经固定的变量与类型变量照原样声明进函数的上下文，最后也不放回 schematic。
  - 它可以带几条前提（`of_concept` 证出的 `条件 ⟹ P`，或用户交给 xOF 的带前提的 fact）：都被假设，其中是 concept fact 的也交给 6.3 第 4 步的拆，
    其余作为改写时的前提；最后依次成为副本开头的前提，与 q 一样。
  - 它正是上表某一行第三列的那条定理时（`r[xOF ring.add]`），structure term 与那一处的相同。
- 交来的规则可以带调用处的自由变量：函数把整条规则连 hyps 声明进它的上下文，规则与那条 concept fact 的 schematic 变量才不会被固定成同一个名字。

### 6.3 每次调用、每个 import site 先做
1. 只从 theory 建一个上下文：开着的块、证明、本地声明都够不到副本；调用处的假设只经交来的那条 concept fact 的 hyps 进副本。
   一次调用取一次 theory，这次调用的副本都做完之后才声明。
2. 固定 import site 的参数，连类型变量。
3. 定理有前提 q 时假设 q，得到 `D t`；没有前提时定理本身就是 `D t`。
4. 把 import site 的 concept fact 交给 assumption destruction（实例与成员处交 `D t`，view 处交所在 concept 的 `C S`）：
   `D t` 与它拆出的东西（如 `group (group.sub G H)` 拆出的 `group G` 与 concept 形状的 `if` 子句）进这个上下文的 intro table，关于 import site 的 `concept t` 证得出。
   这一次拆在从 theory 建的上下文里做，照 theory 层的场合，受 `concept_extraction_limit` 管，每处每次调用算一次；`use_concept`、`of_concept` 与 xOF 的调用也是这样。
   - 副本不带前提 q 的 import site（如 `int.group`）不做这一步：它的 fact 在声明实例时已拆过、存下。一条命令里的几条 note 在一处只拆一次。

### 6.4 每条规则
1. 用 `D t` 去填规则的第一条 concept 前提，把它消掉。这一步是匹配：concept 的规则的前提是 `group ?S` 时得出 `?S` 是 `t`；
   祖先的规则的前提是 `monoid ?S` 时得出 `?S` 是 `group.monoid t`；destruction lemma 的前提是 `concept (group.sub ?G ?H)` 时得出 `?G`、`?H`。
   - 同一个 structure term 上的沿 concept 的定义走；祖先的经 major parent 的 view 的规则（`group ?S ⟹ monoid (group.monoid ?S)`）；`concept (…)` 前提经 `concept (V t) == concept t`。
   - view 处做出的 note，第一条 concept 前提是所在 concept 的（`ring ?S`），同样由 `D t` 填。
2. 固定规则自己的变量，连类型变量。
3. 用 selector Simpset（初值里有 6.6 的固定规则）改写一遍：依次假设每条前提、再改写后面的部分。
   - 每条前提先被改写、再被假设；它不变成改写规则，只作为这一遍化简的前提；前提是合取时各合取支分别作为前提。
     其中的 concept fact 由 concept 的 mksimps handler 补强后放进这一遍化简的上下文的 intro table，不拆、不 activation。
   - `A ⟶ B` 里的 `A` 同样只用来消条件，不改写 `B`。
   - 等式的条件 `concept _` 由 selector Simpset 的 solver `concept_condition` 从 intro table 证掉；别的条件由 solver 从这些前提里关；消不掉的，那个项保持原样。
   - 改写在同一个位置上绕成环时，simplifier 的循环探测停在环上最小的项（照 simplifier 的项序），这一遍照常交回结果、不出消息（6.5）；
     这一遍在不可见的上下文里做，循环的 warning 只在 `simp_trace` 下有文字。
   - 到达步数上限、或一个项在它自己改写的结果里又出现时，这一遍交回规则原样、不出消息；这时副本没有被改写，原规则对得上它，判据不通过。
   - 改写之后，每条前提的内部再用 `Concept_Type.meta_true_conv`（`True_implies_equals`、`implies_True_equals`、`False_implies_equals`、`triv_forall_equality`）改写一次，
     如 `⋀x. True ⟹ P x` 成 `⋀x. P x`；它只作用在每条前提里面，不碰顶层的前提链。然后按位置删掉成了 `True` 的前提。
     这几条 meta 层的规则不放进 selector Simpset：simplifier 改写完 `A ⟹ B` 的两边之后还在 `⟹` 这一层试规则，会删掉顶层的前提、打乱位置。
4. 把规则的变量放回 schematic（import site 的参数仍固定）。
5. 导出：q 成为副本的第一条前提，import site 的参数放回 schematic；变量编号归零；规则标签照抄；
   `consumes` 是正数时照位置改（消掉的 concept 前提与第 3 步删掉的前提，在它数到的几条之内的每条减一，放到开头的前提每条加一，计数是 0 时不动）；
   case 名对着的前提在第 3 步被删掉时删掉那个名字，其余不动；挂上原规则的 name hint。
- 副本的样子：原规则的 concept 前提换成 q，其余改写成 import site 的写法。
- 副本的前提是 `concept t` 时：`blast`、`fast` 关不掉它，`auto` 与 simp 可以。

### 6.5 用哪些 `rewrites` 等式
- 各实例的 `rewrites` 等式在存下的那一刻加进 selector Simpset。做副本时用 selector Simpset 里的全部，凡是左边对得上的都用，不按 concept 挑。
- 副本做出来的那一刻有哪些等式就用哪些；已有的副本不重做。
- 例：`int.monoid` 声明时自动导入，那时还没有 `int.comm_monoid`；后者带一条关于 `Units int.monoid` 的 `rewrites` 等式时，`int.monoid` 处已有的副本不变；
  `int.comm_monoid` 自己声明时导入整条 lookup chain，monoid 的规则在它那里用上了这条等式。
- 左边相同、右边不同的两条等式都在，用哪条随 simplifier；不设规则，不报错。
- 用户等式之间（几个实例的等式合起来也算）绕成的环，由 simplifier 的循环探测处理（extended cong）：
  - 在同一个位置上绕成环时，改写停在环上最小的项，副本照它做。例：实例 `x` 的等式 `da x = db x` 与另一个实例写在 `x` 上的等式 `db x = da x`（8.5）绕成环，规则 `tagl (db \<S>) = True` 的副本是 `tagl (da x) = True`。
  - 一个项在它自己改写的结果里又出现（`dh x = dk (dh x)`）算错，这一遍交回规则原样。
  - 不成环、越改越大的改写（`dg x n = dg x (Suc n)`）不在探测之内，走满步数上限后交回规则原样（第 15 节第 24 项）。
- view 由已有实例填时（`where add = int_add.group`）不需要另设规则：那个实例的等式已在 selector Simpset 里。
- view 的值经 `others = t` 给出、`others` 补上了它的 leaf 时，view 从值上认 source，与写了 `q = "C.q t"` 一样（类型层文件、C 区文件）；
  family 里所接的成员是它那个 node 的 source，被这个 source 盖住的 view 不从值上认，它的等式由那个 node 的等式经同余得出（类型层文件）。

### 6.6 selector Simpset 里的固定规则
- 要解决的：实例把 field 给成 `UNIV` 时，改写后的陈述里留下平凡的片段（`x ∈ UNIV`、`A ⊆ UNIV`、`∀x∈UNIV. P x`），化掉它们又在公式里留下 `True`、`False`。
  这样的前提在 Sledgehammer 的 premise selection 里压低副本的名次（目标里没有 `UNIV` 这个常量）。
- 包加载时把一组固定的 HOL lemma 放进 selector Simpset 的初值（类型层文件）。
  selector Simpset 用到的地方都用它们：做副本（6.4 第 3 步）、intro table 与搜索里的形式（B 区文件）、实例的证明义务（C 区文件）、`of_concept`。
- attribute `[concept_import_simp]` 直接往 selector Simpset 里加规则，`[concept_import_simp del]` 直接删。TAT 不提供这个接口。
  - 固定的这一组与实例的 `rewrites` 等式也删得掉（作者认可：「固定规则和实例的 rewrites 等式也能删，认可」）。
  - 类型层自己的规则 `concept (C.P ?S) = concept ?S` 没有用户写得出的名字。用户自己再证一条陈述相同的 lemma 去删它是允许的，之后做出的形式里 `concept (C.P S)` 不再化成 `concept S`。
  - 例：carrier 写成 `Pow A` 的实例前，`declare Pow_iff [concept_import_simp]`，之后的副本里 `x ∈ Pow A` 成 `x ⊆ A`，与用户的 simp 化出的目标对得上。
  - 加进去的规则与固定的一组一样处处生效：做副本、intro table 与搜索、实例的证明义务、`of_concept`。
  - 写在块里时，同时进（删时出）那一层的 selector Simpset，那一层的上下文部分不补（B 区文件 33.6、32.7）。
  - 写在 theory、theory 上的块、concept 的块、instance context 里都在 theory 上生效；写在 locale、class 里印 warning，直接写在证明里报错
    （各处的完整列表与文案在 D 区文件讲 local context 的 warning 的一节）。
  - 增删之前做好的副本不重做（8.5）。intro table 里的规则在登记时就照当时的 selector Simpset 化好存下：
    - 加进来的规则由 intro table 的补全跟上，什么时候声明都行，实例之后也行：这条规则照条目现在的样子改写得了的每个条目，在旧形式旁边多一个新形式。
      它不给条目的变量取值：关于任意集合 `?S` 的条目，不会在 `?S := Pow ?B` 上多出第二个形式（B 区文件 33.6、32.9）。
    - 删除不跟：条目留着登记那一刻的形式，把规则再加回来就跟上。用户的规则、固定的规则、实例的 `rewrites` 等式都一样（B 区文件 33.6）。删的时候不出消息。
    - 删除只管到与留着这条规则的 theory 合并为止：合并时 selector Simpset 取并集，被删的规则回来。要它在合并的 theory 里仍然不在，在那里再删一次；
      要那里的条目跟上它，就在那里再用 `[concept_import_simp]` 声明它（第 15 节第 35 项）。
  - 选规则的劝告：
    - 不要加改变前提条数的规则（左边是 `⟹`、`⋀` 的 meta 层规则，如 `True_implies_equals`）：它们在做副本的那一遍里删掉顶层的前提，`consumes` 与 case 名就对错了位置。
    - 照下面固定的一组的标准，左边的常量要不常见，否则快速检查对几乎每个项放行，只花时间。左边的头不是常量的规则，补全从不补它，它还让 selector Simpset 的每个快速检查都放行。
    - 不要加右边是一个裸的结构变量的规则：intro table 里条目的形式会成为关于任意结构的规则，之后这样的 `[concept_intro]` 规则被拒收（B 区文件）。
    - 不要拿它加关于一个结构的某个部分的等式（如 `group.monoid (gc y) = mc y`），这种等式写进实例的 `rewrites`。
      用 attribute 加时，先前已有的关于 `gc y` 的 fact 得不到 `mc y` 上的形式（B 区文件 32.9）。
    - 一条规则改写得了 intro table 里的 N 个条目，就给它添 N 个条目（量过：306 个里改写了 300 个，B 区文件 33.6）。
- 名单，三组：
  - `UNIV`：`UNIV_I`、`subset_UNIV`、`not_top_less`、`ball_UNIV`、`bex_UNIV`、`UNIV_not_empty`、`empty_not_UNIV`、`UNIV = UNIV`（`simp_thms(6)` 的实例）、
    `Int_UNIV_left`、`Int_UNIV_right`、`Un_UNIV_left`、`Un_UNIV_right`、`insert_UNIV`、`UNIV_Times_UNIV`、`Pow_UNIV`、`vimage_UNIV`；
  - 少见的 `UNIV`：`UNIV_Plus_UNIV`、`lists_UNIV`、`converse_UNIV`、`Union_UNIV`、`atMost_UNIV_triv`、`refl_on_top`、`sym_on_top`、`trans_on_top`、`total_on_top`；
  - 真值常量：`simp_thms` 里去掉 `¬`、`=`、`⟶`、`∧`、`∨` 中的 `True`、`False` 的各条（第 7、8、11–17、19、21–24、29–32 条），`if_True`、`if_False`，
    `∀x. True`、`∀x. False`、`∃x. True`、`∃x. False`（`simp_thms(35)`、`(36)` 的实例），`∀x∈A. True`、`∃x∈A. False`（`ball_triv`、`bex_triv` 的实例）。
    `False` 也收拾，因为名单自己会产生它（`x ∉ UNIV`、`UNIV = {}`）。
- 取舍的标准：无条件；在 Main 的默认 simpset 里，或是那里一条一般规则的实例；左边除运算外还有 `UNIV`（即 `top`）、`True` 或 `False`；只化简、不展开；不改变前提的条数。
  - 左边的常量要不常见，因为 selector Simpset 判"一个项可不可能被改写"时，selector simproc 以外的规则要左边的常量都在项里（类型层文件）。
    `top` 也藏在 `inj`、`range`、`mono` 这类缩写里，那些项会白跑一遍，只花时间。
- 不在名单里的：
  - 产生 `{}` 的（`Diff_UNIV`、`Compl_UNIV_eq`、`Inter_UNIV`）与化掉 `{}` 的一组：`{}` 本身是实例会给的值（并集 monoid 的单位元），化掉它会改那种实例上代数公理的副本。
  - 把 `{x. True}` 化成 `UNIV` 的（`Collect_const`）：C 区拿 `{x. True}` 作"HOL 证得出等于 `UNIV`、selector Simpset 不化"的例子。
  - 一般的 `x = x`、`(∀x. P) = P`、`Collect_mem_eq`：左边只有常见的常量。
  - meta 层的 `True_implies_equals` 这类：它们只经 `meta_true_conv` 用在副本每条前提的内部（6.4 第 3 步）。
- 化不尽的照留：`t = t`（结论是它的副本不声明，第 5 节）、`{x. x ∈ A}`、`∃x∈A. True`。
- 副本只有改写后的一种形式，与 stock 的 `interpretation … rewrites` 相同。
- 固定的一组只管 `UNIV` 与真值常量。field 值写成 `Pow A`、`{a..b}`、`{x. P x}` 时，用户不加规则，副本里就照留这种写法（第 15 节第 32 项）。

### 6.7 用模式写的 field 值：不做 case 分解
- `where` 右边用模式写的 field 值（直积的 `mult (prod G H) = (λ(a, b) (c, d). (mult G a c, mult H b d))`）在副本里原样留着，与用户的 simp 留下的一样：
  副本是 `x ∈ carrier G × carrier H ⟹ y ∈ … ⟹ mult (prod G H) x y ∈ carrier G × carrier H`。
- 参数写成显式的 pair 时，selector simproc 在副本里与在用户的 simp 里一样把它化开：`mult (prod G H) (a, b) (c, d)` 成 `(mult G a c, mult H b d)`。
- 用户写在 `rewrites` 等式右边的 case 算子，在副本里与在用户的 simp 里一样不拆。
- 导入不自动给出按分量写的副本；要时把规则的变量实例化成 tuple：`mult_closed[where x = "(a, b)" and y = "(c, d)", of_concept "group (prod G H)"]`。
- 哪些 field 值算"以模式开头"由类型层判（类型层文件）。

### 6.8 祖先的 note 取在 major parent 的 view 上
- major parent 是一个 view 常量（`group.monoid`），但不是 import site。
- 导入 `D` 于 structure term `t` 时，lookup chain 上 concept `A` 的 note 取在 `A` 在这条 lookup chain 上所在的项 `V t` 上：`V` 是套在 `t` 外面的零个或几个 major chain 的 view，
  经 major parent 到 `A` 时是从 `D` 到 `A` 的那一串 major parent 的 view，经形如 `A u` 的 header 假设到 `A` 时照 `u` 里套在 `\<S>` 外面的那一串（公共文件）；
  selector Simpset 把它化成 source 或各 field 的值。例：`int.group` 上 monoid 的 note 取在 `group.monoid int.group` 上，化成 `int.monoid`。
- 存着的副本的键与 `of_concept` 查的 structure term 随之是 `V t`。
- 已知的损失（第 15 节第 25 项）：parameterized concept instance 上，副本里带着作用在参数上的 view（如 `group.monoid ?a`）；参数换成一个有 source 的实例之后：
  - `[concept_intro]` 的副本，目标照 view 或实例的项写、交给 `concept_fact` 时碰得到，写在 source 上或已经化简过就碰不到；
  - simp 的副本碰不到，因为 simp 先把目标里的 view 化成 source。

### 6.9 两处排除
两种情形下一部分 note 不导入：同样的副本已在别处声明着，并且一直保持最新。
- `where P = t` 被命令留下（不是下面第三小条那种被丢掉的子句；`P` 是新实例 major chain 上一个 concept 的名字，如 `int.ring` 写的 `monoid = int_mult.monoid`），
  并且 `t` 化去 major parent 的 view 之后是不带参数、hidden field 是字面 `True` 的 global concept instance 时：
  从 `P` 在 `t` 上的 lookup chain 上各 concept 的 notes 读来的 note 不导入，连同这些 concept 从它们自己的 view 处与 nested concept instance 处得到的 note；
  与 `P` 类型相同的 refinement（如 comm_monoid 对 monoid）照导入。
  - 理由：排除的 note 在 `t` 处已声明着，现在与以后都是（那一处声明时就打开、一直保持最新、副本不带前提 q），node 的等式在有新实例的 concept fact 的地方就用得上。
  - 别的 `t`（带参数、带 `if` 子句、任意 structure term）照常导入，`t` 那一处也不因此被打开。
  - `t` 就是这个 node 自己的 family 常量、作用在这个成员自己的参数上时，命令丢掉这条子句，等于没写；这时它是 family 的一个成员，照常导入整条 lookup chain。
- header 的 `where` 整个给出一个 node、因此有 node 的等式的 view 处
  （如 `group_hom.GA`，等式 `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`）：
  只在那个 node 及其以下各层上（连同这些层经 view 得到的 note）不导入，右边那个 view 处的副本已管得到；
  view 自己的 concept、它与 node 之间的各层、它在 node 上的 refinement、node 之外的各处照旧导入；没有 node 的等式的子句照旧全导入。
  view 的 node 的等式在声明时对派生封闭（类型层文件）：补出的 node 上同样不导入，右边那个 view 处的副本管得到；
  补出的 node 的路径与写出来的 node 的一样记。
- 不导入的 note 按它从哪个 concept 的 notes 来判，不按它的项的样子：路径上只有 major parent 的 view 时，是从 node 的 concept 在 node 的项上的 lookup chain 上各 concept 的 notes 读来的 note
  （连同这些 concept 从 view 处与 nested concept instance 处得到的）；路径经过类型是 concept 的 field 的 view 时，是依次在这些 view 处做出、最初读自那样一个 concept 的 notes 的 note。
- 例：`cring = "'a ring" + cm: "'a comm_monoid" where monoid = \<S>`，实例 `r: "int cring" where ring = int.ring`：
  ring 及其祖先的 note 不导入；cring 自己的 note 与 view `cm` 上的 note 照旧导入。
- 用户看得到的（第 15 节第 26 项）：被排除的那几层上，新实例自己的 `rewrites` 等式用不上，那几层的 `[concept_export]` 的有名字的副本没有，用 `t` 处或右边 view 处的。
- 证明里的 `use_concept` 用同一个判断；`of_concept` 不是导入，不排除。

## 7. 副本的登记与名字

### 7.1 不起名的副本
- 声明在 theory 层，import 它的 theory 自然继承；不显示"重复声明"的 warning；挂原 lemma 的名字作 name hint（经 view 到达的挂最初那条规则的名字），
  simp trace 里看得出是哪条规则来的；不绑名字。
- 不另做去重：simplifier、classical reasoner、intro table 各自丢掉已有的同一命题。
- 写在块里的命令做出的副本，除了在 theory 层声明，在块的上下文里也声明一次，块里接下来的 `simp` 才看得到。

### 7.2 进 intro table 的副本
- 进 intro table 的副本只来自两处：4.3 的三种地方做的 `[concept_intro]` 副本；标了 `[concept_export]` 的 lemma 上照字面挂的 `[concept_intro]`。
- `[concept_intro]` 的副本不起名，也不记名字表达式；在 theory 上经系统登记规则的入口进 intro table，不经用户的 attribute；
  在证明上下文里（`use_concept`）挂 attribute `[concept_intro]`（4.3）。
  两处都先去掉副本上原规则的 name hint：intro table 记下规则登记时的名字，而副本与原规则说的不是同一件事（B 区文件：导入的副本没有名字）。
  用到这种规则的推导写成证明文本时用 `[[concept_fact "P"]]`。
- 安全标记照原规则：原规则写了 `!` 的是用户给的安全，否则是不安全的；`[concept_export]` 的副本照字面全挂。
- 位置记做出这条副本的那条命令的；合并 theory 时做出的没有位置。
- 一次导入调用通常登记一次；要处理的 notes 里有删除 note 时，在每条删除之前各登记一次。
- 每条副本登记时带着 `through_body` 标记的值，与这一处由它做出的 note 相同（4.3）。
- 登记时的拆与 activation 照 B 区对系统登记的规则的规矩：带不带 concept 前提都拆、都 activation；带前提的副本拆出的每条带着副本的前提；
  只进 intro table，不起名；表里已有一模一样的规则时不再拆；受 `concept_extraction_limit` 管。【以 B 区文件为准】
  【待定：合并时补齐里的登记受哪个上限值管、被拦下时提示出在哪里；`of_concept`、xOF 在证明里现做的副本登记被拦下时印不印提示（与 B 区一起定）】

### 7.3 存着的副本
- 每个 import site 存下它声明过的每条副本，键是：
  - import site；
  - 用来填规则第一条 concept 前提的那条 fact 的 structure term。祖先的 note 与 view 处做出的 note 是 `V t`；
    块里 `import_concept` 做出的 note 是这条 note 落在的那个项代入这一处之后的样子，如 `group.sub int.group ?H`；
  - 原规则的命题。
- 有名字的副本另按 fact 记全名。

### 7.4 有名字的副本的名字
- 这一节对 3.2 的全部有名字的副本一样适用，标没标 `[concept_export]` 都一样。
  header 假设的副本取假设的名字（`zr.monoid.r_one`，短名 `zr.r_one`）；没名字的假设没有名字可绑。
- 名字形如 `int.group.E.fact`。`E` 那一节取这条规则的 note 所属的 concept，即规则照它第一条前提归到的那个 concept；平常的 lemma 上就是声明该 fact 的 concept。
  这一节可省，下面几条定它何时必写。
- 两种少见写法：group 的块里写 `lemmas bar [concept_export] = monoid.assoc`，副本叫 `int.monoid.monoid.bar`、`int.group.monoid.bar`；
  theory 层的 lemma `gl` 在 group 的块里 `declare gl [concept_export]`，或在 theory 层写成 `lemma gl [concept_export]: "group G ⟹ …"`，副本都叫 `int.group.group.gl`。
- 实例自己有同名的 fact 时副本让开：`E` 那一节必写。
  例：nested concept instance `sub` 有 `if` 子句 `inv_closed`，group 也有一条标了 `[concept_export]` 的 lemma `inv_closed`：
  副本叫 `group.sub.group.inv_closed`，`group.sub.inv_closed` 仍是 `sub` 自己的 destruction lemma。
  - 判断时按读这些名字的块记下的每个前缀去查（A 区文件 7.4），所以实例声明在 `Sign.mandatory_path` 的路径下时也一样。
- 一个 theory 在一处 import site 上绑了有名字的副本，就把它在这个 theory 里的前缀记进读这些名字的块的 lookup chain（A 区文件 7.4），后来的 theory 里短名才找得到。读它们的是：
  - view 处，所在的 concept；nested concept instance 处，所在的 concept 与路径开头的那个实例；
  - global concept instance 处，实例自己；在一个实例的 instance context 里打开的，那个实例。
- 两条有名字的副本重名时，短名归 `E` 在 `context D` 查名字的顺序里排得最前（最具体）的那一条，祖先的那条要写全名。`D` 是 import site 的 concept。
  例：group 与 monoid 各有一条有名字的 `foo`，两条的副本都变了样，`int.group.foo` 指 group 的那条，monoid 的写 `int.group.monoid.foo`。与副本到达的先后无关。
- 更具体的 concept 后来才有同名的有名字的 lemma 时，短名改指它的副本，原先占着短名的那条从此要写全名（印出来是长名）；
  旧的证明文本里写的短名意思随之改变。
- 同一个 concept 有两条同名的有名字的 lemma 时（在不同的 theory 里，后一条盖住前一条），只给当前那一条绑有名字的副本；
  被盖住的那条的副本不起名，声明照旧重挂，要用时照不起名的副本的写法指到它（10.4）。
- 一处没有名字的副本不占名字：group 的 `foo` 在 `int.group` 上没变样、monoid 的 `foo` 变了样时，`int.group.foo` 指 monoid 的副本，而 `context group` 里的 `foo` 是 group 的。
- 两个互不导入的 theory 各绑一条、被第三个 theory 合并后，短名归谁随导入的先后；两条都还叫得出全名。
- 一条命令里几处 import site 要绑同一个名字时（写下的名字相同的两个实例都导入这条 lemma，或两处 import site 的前缀相同），最新的那一处绑，别处的副本不起名，声明照旧挂。
  - 例：一个 theory 里有 `int: group`，后来的 theory 里有不在 family 里的 `int: ring`；monoid 的一条有名字的 lemma 两处都导入，名字归 ring 的那个；group 的只有前一个导入，名字照旧归它。
  - 后一处打开之前已经绑好的名字仍归前一处。
- 经 view 到达的副本：`E` 那一节取有这个 view 的 concept，以下照它在 view 处的名字，连同哪几节必写
  （`M` 上经 `ring.add` 来的 monoid 的 `assoc` 叫 `M.ring.add.monoid.assoc`）。
  块里 `import_concept` 做出的 note 在所在 concept 的 import site 上的副本同理：`int.group` 上经 `sub` 来的 group 的 `foo` 叫 `int.group.group.sub.group.foo`，
  短名是 `int.group.sub.group.foo` 与 `int.group.sub.foo`（`sub` 那一节必写，两个 `group` 可省）。
- `E` 以下各节照原 fact 的 binding 保留，连同哪几节必写，不从全名重新拼。
  事后的 `declare foo [concept_export]`（note 的 binding 是空的）取定理 name hint 的名字那一部分（不带序号）的最后一节：
  `gl` 得 `int.group.group.gl`，块里的 lemma `foo` 得 `int.group.group.foo`。
- lookup chain 不是一条线时，每个 concept 排在它所有祖先之前（先后归 A 区）。一次调用里从最具体的 concept 往下定必写与否，登记仍从根到叶。
- 在 `context X` 里写 `E.fact`：X 有这条 fact 的有名字的副本时指副本，没有时指 E 自己的那条；要 E 自己的那条就写带 theory 名的名字（C 区文件 11.5）。

## 8. 保持最新

### 8.1 规矩
- 一个 import site 一旦打开，它所属 concept 的规则在它上面始终是全的：view、不带参数的 global concept instance、用 `import_concept` 打开的实例都一样。
- 唯一的例外：带 `through_body` 标记的 note 不到 nested concept instance 上（3.5）。
- 这一条切断所有的环：规则只经 view 传时总是从先声明的 concept 到后声明的，走不回来；能往回带的只有块里的 `import_concept`，而一条规则至多经过它一次。
  这依赖"note 只有三条来路"（3.3）；以后若加第四条要重新核。
  - theory 层写的规则进的是它那条 concept 前提的 concept 自己的 notes，与 `lemma (in C)` 一样，不是新的一条来路。
  - 块在 concept 自己的结构变量上导入不记 note；instance context 里的 `import_concept` 做出的副本不进任何 concept 的 notes。两者都不是来路。
- `import_concept` 只管打开：对已经是 import site 的实例再写一次，什么都不做。

### 8.2 当场
- concept 多了一条 note 时，在同一条命令里处理到读这个 concept 的 notes 的每个 import site。多一条 note 的情形：
  新 lemma；块里或 `(in C)` 的 `declare`；事后的 `[concept_export]`；theory 层写的、形状合适或已经是 note 的规则（3.7）。
- view 处、块里打开的 nested concept instance 处做出的副本又是所在 concept 的新 note，接着处理到它的每个 import site，一层层传下去。
- 删除同样跟到：有 handler 的声明的删除（3.7 列的那几种，extended cong 的删除在内），写在块里的与写在 theory 层的都算（3.7）。
  它在 view 处与块里打开的 nested concept instance 处也记成所在 concept 的一条 note（4.6），一层层传下去，以后的 import site 与合并时补齐也读得到它。

### 8.3 哪些声明算
- 块里做的声明都算（`concept … begin … end`、`context C`、`(in C)`）。
- theory 层写的规则，形状合适或已经是 note 的算（3.7）；其余的不算，改的只是这条规则本身。
- theory 层写的删除不判形状，照 3.7 的"找哪些 note"找 note；被删的规则没有 concept 前提时什么都找不到。
- theory 层写的、形状合适或已经是 note 的规则上的 `[concept_export]` 也算（3.2、3.7）。

### 8.4 合并时补齐
- 一个 theory 导入了几个互不导入的 theory 时（一个加了规则，一个声明了实例），在它开头把各 import site 没处理过的 note 处理掉。
  这样做出的 note 又是所在 concept 的新 note，像当场一样一层层传下去，直到不再有新 note。
  【待定：合并时补齐里的登记受哪个上限值管、被拦下时提示出在哪里（与 B 区一起定）】
- 例：T1 给 monoid 加了 `foo [simp]`，T2 声明了 ring（加法 view `add`）与它的实例 `M`，T3 导入两者：
  T3 开头 `foo` 在 view 处 `ring.add ?S` 上做出 ring 的一条 note，这条 note 再处理到 `M`，`M` 才有 `myadd` 上的那条副本。
- 合并时一个分支上的删除不另设规矩：一个 import site 照 note 到达它的先后把每条 note 处理一次；合并时补齐与别的调用是同一种调用，删除也在内。
  Isabelle 合并工具数据时取并集还回来的声明，导入不读也不修。所以一个分支删了声明（`declare (in m) foo [simp del]`）、另一个分支没删时，合并之后：
  - 原规则，与两个分支分开之前就有的 import site 上的副本：又有这条声明。
  - 只在删了的分支里建的、只在没删的分支里建的、合并之后才建的 import site：都没有。
  - 两个分支对同一原规则一增一删时同此：合并之后才建的 import site 的结果随合并的先后；另一分支里建的 import site 在两种先后下都没有这条声明。
  - 在合并的 theory 里把删除或声明再写一遍，就对原规则与各处副本都成立。
- 合并时不另加提示。
- 一处有两条原规则的副本是同一个命题时，为其中一条写的删除删掉这个命题的声明，导入不为另一条再声明。

### 8.5 不重判
- 每条 note 在每个 import site 只判一次，判为不需要的以后不再判；selector Simpset 以后多了等式、`[concept_import_simp]` 以后增删了规则，已有的副本都不重做。
- 后果：等式出现之后才变得需要的副本没有（写 `r[of_concept "P"]` 拿得到它现在的形式）；已经存着的副本停在早先的形式。
- 它发生在两种写法上：
  - 一个实例的等式，左边写的是另一个不相干的实例；
  - 同一个 family 里后声明的成员的等式，左边写的是它与先声明的成员共用的那个 node
    （如 `rewrites "Units int.monoid = …"` 写在后声明的 `int.comm_monoid` 上，先声明的 `int.group` 处的副本不跟着变）。
    补救是把带等式的那个成员声明在用到这个 node 的成员之前。

### 8.6 记什么
- 块里存下的 fact 每一次记成 note，按一般形式第一条前提的 concept 归档；记下时得到一个序号作身份。
  header note、header `assumes`、theory 层写的规则与它们的删除 note 也在记下时各得一个序号。
- view 处或块里 `import_concept` 做出的 note，身份是"做出它的那个 import site，加上它来自的那条 note 的身份"；
  import site 按名字认，所以同一条 note 在互不导入的两个 theory 里各做一遍时身份相同。
  合并 theory 时各 concept 的 notes 按身份取并集；同一身份下两边的定理不同时，留合并时排在前面的那个 theory 的。
- 不是 concept 自己的规则的 note 另记：它的原规则；它落在的那个项，照所在 concept 的变量写（`ring.add ?S`，或 `group.sub ?G ?H`）；`through_body` 标记。
- 每个 import site 取了哪些组、各经哪条路径（读这一组的那一处与它从哪个 concept 的 notes 读）。
  每个打开的 import site 一打开就记下它 lookup chain 上的各组，连同链上各 concept 已经记下的组（nested concept instance 处不记带 `through_body` 的组）；
  所以两条命令到达同一组时，不论当时有没有规则，都是先到的那条取着。
- 副本去向相同的几处共用一份"取了哪些组"的记录：
  - 一个 concept 的各 view 处与它的块里打开的各 nested concept instance 处共用一份；
  - 在一个实例的 instance context 里打开的各处与这个实例自己的 import site 共用一份
    （nested concept instance 的 instance context 用记在这个实例名下的一份，不用所在 concept 的那份）。
- 一条 note 有效，要它的身份里每一步都合记录：它进它所属的 concept 的 notes 走的路径就是这个 concept 为它的组记下的那一条，
  并且它由之做出的那条 note 也有效，一直追到 concept 自己的规则。每一处只读有效的 note。
- 每个 import site 处理过的 note 的集合，与因记录而放过的 note 的集合；合并时处理过的取并集，放过的取交集（只一边放过的在合并后的记录下重判一次）。
  一边没有这个 import site 或没有打开，算它在那一边什么都没放过。
- 合并时同一组在两边经不同的路径取到：留排在前面的 theory 的路径，以后的 note 走它；另一边已经声明、已经起名的副本照旧留着。
  "只有一份副本、一个名字"说的是一条 theory 链上的先后。
- 当场与合并时补齐只沿记下的路径处理新 note；以后才第一次到达一个 import site 的路径照"同一组不重复做"（第 5 节）与这一处已有的组比，再记下。

## 9. 证明里的导入：`use_concept`

- `use_concept K: "P" 证明` 等于 `have K [extract_concepts]: "P" 证明`，再在 `P` 说的 structure term 上导入，效果到当前证明块结束。
  `P` 是一条 concept fact，如 `"group (G.sub H)"`。像 `interpret` 一样，`P` 是交给用户证的目标，证完才导入。
- 例：`use_concept "group (G.sub H)" by concept_fact` 之后，`a ∈ H ⟹ b ∈ H ⟹ a ⊗ b ∈ H` 这类目标 `simp` 证得出。
- 带 `[extract_concepts]` 是因为判据把没有变样的规则留给原规则：原规则的 concept 前提要在这个证明块里证得出。
- 可以写几条命题，就是几个目标。一个前缀只管一条命题：几条都要起名时写 `use_concept K1: "P1" and K2: "P2"`；
  一个前缀后面跟几条命题时报错（文案在第 13 节）。不写前缀时可以连写几条，那时什么都不起名。
- 导入的是：对 lookup chain 各 concept 的 notes 里每条带声明的 note `r`（写了前缀时连同有名字的 note），用做副本的那一个函数从这条 note 与证出的那条 fact 现做的副本
  （即没有存着的副本时 `r[xOF 证出的那条 fact]` 交回的那一条）；
  通过判据的照原声明放进证明上下文（由 handler 的 `declare` 在证明上下文上做），不出"重复声明"的 warning。
  `[concept_intro]` 的副本挂 attribute `[concept_intro]`，进这个证明上下文的 intro table。
- 一次 `use_concept` 是一次调用：添加与删除照 note 的先后生效；删除作用在这次调用里已经声明的副本上，按 structure term 与原规则的命题找。证明上下文里不另存副本。
- 例：monoid 里先有 `r_one [simp]`、后来写了 `declare r_one [simp del]`；`int_mod` 没有在 theory 层打开过时，
  `use_concept "ring (int_mod 5)"` 先声明 `r_one` 的副本、再把它删掉，与 `interpret` 重放这两条 note 的结果一样。
- `[concept_intro del]` 在证明里不起作用：concept 里已经删掉的 `[concept_intro]` 规则，它的副本在这个证明块里留到块结束。
- 名字：证出的 fact 像 `have` 的结果一样留在上下文里；写了前缀 `K` 时它叫 `K`，有名字的副本照 3.2 绑在 `K` 下，与 theory 层的 import site 相同：
  哪些 fact 起名照 3.2（标了 `[concept_export]` 的不看判据，与标记一起写的声明全挂），叫 `K.foo`。在同一个证明里再写一次 `K` 时，后一次的盖住前一次的，与 `have` 一样。
  按处理到的组绑：被跳过的组里的 lemma 不绑，一组都没有处理时只绑 `K`。
  不写前缀时什么都不起名，`[concept_export]` 的 lemma 与别的规则一样看判据；要按名字引用一条副本写 `r[of_concept "P"]`。
  - 例外：这次调用照常搬了某条 note、而 theory 层的那个 import site 也存着同一条规则的副本时，`r[of_concept …]` 交回的是那一处存着的副本，不是这次调用声明的那条。
    这出在四种情形：这条 note 有几条声明而那一处只声明了其中几条；那一处声明的是这条规则的另一条 note；这条 note 带删除；带前缀的调用里有名字的 note。
- 例：`use_concept K1: "group (G.sub H)"` 之后写 `use_concept K2: "comm_group (G.sub H)"`，group 的 lemma `foo` 的副本叫 `K1.foo`，没有 `K2.foo`。
- 哪些组不搬（都不报错，目标仍要证）：
  - structure term 是变量（`use_concept "group G"`）：原规则在变量上本来就对得上。
  - 这一组在 theory 层的某个 import site 处理过，structure term 与写出的相同（如 `int.group`；副本带前提 q 的 import site 如 `f` 同样）。
  - 写出的 structure term 只是那一处 structure term 的实例、那一处的副本又不带前提 q 时（打开过 `int_mod` 后写 `use_concept "ring (int_mod 5)"`），按 note 判：
    那一处存着副本、并且这条 note 里 handler 管的声明它都声明了的 note 不搬，其余照常搬；带删除的 note 与带前缀的调用里有名字的 note 照常搬。
    不能整组跳过：那一处是照带 `?n` 的形式判的，有的副本在那里不声明、在 `int_mod 5` 上却该声明。
  - 这一组在这个证明块或包着它的证明块里被更早的 `use_concept` 处理过；处理过的组记在证明上下文里，lookup chain 上各 concept 的组一并记下：
    `"group (G.sub H)"` 之后再写 `"comm_group (G.sub H)"`，group 与 monoid 的规则不重搬。
- 除此之外 lookup chain 各 concept 的 notes 全部搬，带 `through_body` 的 note 也搬，structure term 是 nested concept instance 的项时同样。
  例：group 的块里写过 `import_concept sub` 时，`use_concept "group (G.sub H)"` 除了 group 的规则在 `G.sub H` 上的形式，
  还搬来讲 `G.sub H` 的子群的那些规则（前提是 `concept (group.sub (G.sub H) ?K)`），与一个 global 的 group 实例得到的一样。
- 声明都挂完之后做一次 assumption destruction，让证明里 `[concept_intro]` 拆出的东西进查找表；不为此把副本记成 fact。
- 一次 `use_concept` 里拆 fact 的几处：做副本的上下文里（6.3 第 4 步；只在需要时才拆，本节末）；
  判据在证明的上下文里问时（第 5 节，上限是 `concept_extraction_limit_in_nested`）；`[extract_concepts]` 与挂完声明之后的那一次（上限归 B 区文件）。
- 它与 `import_concept` 是两条命令：那一条的参数是实例的名字，效果是全局的、以后保持最新；这一条的参数是 concept fact，效果只到证明块结束。
- notation：`use_concept` 自己不为 notation 做任何事；带下标的写法（`x *⇘G.sub H⇙ y`）照旧可用；
  要在证明块余下的部分用不带下标的符号，用户在命题里写 mark `⟦structure⟧`（D 区文件）。
- 副本在调用时现做；不预先存带变量的副本再代入，也不重用早先调用做过的副本。时间上的代价在第 15 节第 9 项。
- 只在需要时才拆 fact：`use_concept`、`of_concept` 与 xOF 交来的 fact 没有前提、也没有 schematic 的项变量与类型变量时，先不拆它；
  做副本时一旦有一条规则的改写要启动搜索，才拆，从那条规则起照常做。没有规则要搜索的调用，拆 fact 整步省掉。theory 层的 import site 照旧在 6.3 第 4 步先拆。
  - 保证：用户得到的定理、声明、名字，以及 trace 选项之外的所有消息，与先拆时相同；
    trace 选项之下打印的是实际做了的工作（被跳过的步骤不打印，被多做一遍的打印两遍）。
  - 唯一的例外：拆 fact 以 interrupt 以外的异常结束（ML 代码的 bug）时，不需要搜索的调用照常成功。

## 10. `of_concept` 与 xOF

### 10.1 是什么
- `r[of_concept "P"]`：`P` 是一个 concept fact 的项，如 `"group int.group"`。先用 `concept_fact` 在调用处的上下文里证出 `P`
  （那里的假设用得上，证出的定理可以带 hyps），再照 xOF 的做法用这条 fact 去填 `r` 的第一条 concept 前提。
  结果是 `r` 在 `P` 说的那个 structure term 上的副本，由做副本的函数做出。
- 它是一个 rule attribute：一条定理进、一条定理出，不改任何上下文。
- 证到只剩条件时不报错，交回 `条件 ⟹ P`：条件的解唯一时一条条件一条前提，几个方案时各方案共有的各作一条前提，其余用 `∧`、`∨` 连；
  这些前提照 xOF 的做法成为副本开头的前提。证 `P` 的报错与 warning 由 `concept_fact` 的证明入口出（与 `[[concept_fact "P"]]` 相同）。
- `P` 可以带自己的 schematic 变量；搜索不实例化它们，只用对任意值都成立的规则证，关不掉的条件留作前提。
- xOF 与 `of_concept` 给出同一条定理：`r[of_concept "P"]` 就是 `r[xOF th]`，`th` 是一条证出 `P` 的 fact。
  填完之后的改写两者相同，用同一个函数，也都查存着的副本。
- fact 名的写法归 xOF（`r[xOF int.group]`）；`of_concept` 只收 concept fact 的项，不收 fact 名，也不收裸的 structure term。
- 填前提时，xOF 与 `of_concept` 沿 concept 的定义走，也沿 user-registered entailment 走，与搜索用同一步。
  例：登记了 `cc: cyc ?G ⟹ comm_group ?G`，有 `h: cyc Z7` 与 `T: comm_group ?G ⟹ P ?G` 时，`T[xOF h]` 得到 `P Z7`。
- `of_concept` 同时是一个保留的 fact 名（`group.sub.of_concept`）；fact 与 attribute 不在一个名字空间。

### 10.2 xOF 怎样填
- 位置 `k`：用户给的 concept fact 碰上规则的 concept 前提的位置里，最左边的那一个；没有这样的位置时 xOF 不改写。
- 其余位置先填：concept 前提只填不改写，别的照 `OF`；用户的 fact 碰到的都是规则写出来的样子。
- 位置 `k` 最后填，经做副本的函数：交回存着的或现做的副本，填与改写一次做完，整条定理只在最后改写一次；交不出东西时照 `OF` 原样填。
- 其余位置照 `OF` 填过之后，规则上已没有 case 名、`consumes` 与 name hint，副本照抄的是交来的规则上的；
  所以只有单给一条 concept fact 的 `r[xOF th]` 带着它们，与 `of_concept` 相同。
- 【xOF 的其余部分以 A 区文件为准】

### 10.3 取回存着的副本
- 只在填的是 `r` 的第一条 concept 前提时查：从证出的定理的结论读出 structure term `t`，按 `t`（`r` 是祖先 concept 的规则时按 `V t`）与 `r` 的命题查。
  xOF 先填了别的位置时，规则的命题与存着的对不上，于是现做。
- 存着 `r` 在 `t` 上的副本时，交回的就是声明过的那一条。交不交回，分两种 import site：
  - 副本不带前提 q 的（hidden field 是字面 `True` 的 global concept instance，如 `int.group`、`int_mod ?n`）：
    写出的 structure term 是存着的 structure term 的实例时也算对得上（`int_mod 5` 对存着的 `int_mod ?n`），交回存着的那条副本本身，带着它的 schematic 变量，不代入。
    所以 `simp del: r[of_concept "ring (int_mod 5)"]` 删得掉声明过的那一条。按位置的 `[of …]` 会多出 `?n` 一个位置，要给值时写 `[where n = 5]`。
    同一行字得到存着的副本还是现做的一条，随这个实例有没有被 `import_concept` 打开过而变。
  - 副本带前提 q 的（nested concept instance、带 `if` 子句的实例、view 处）：只在交来的 fact 就是那一处自己的定理时交回
    （6.2 的表第三列，至多差 schematic 变量的名字：`group.sub.of_concept`、`ring.add`、`f.of_concept`）；其余照交来的 fact 现做。
    所以在副本带前提 q 的 import site 上得到哪一条只由交来的 fact 定，不随上游有没有写 `import_concept` 而变。
  - 块里 `import_concept` 做出的 note 在所在 concept 的 import site 上的副本同样带前提；那一处自己的定理是 nested concept instance 的 `of_concept` 代入那个 structure term 的那一条。
    那个 import site 自己也带前提 q 时，这种副本带两条前提，算作那一处自己的定理的是两条前提都带着的 `q ⟹ concept (C.x t ?a) ⟹ E (C.x t ?a)`，要用户自己搭。
- 几条都对得上时：
  - 同一个 structure term、同一条规则，两个 import site 各存一条（`int.comm_monoid` 与 `int.monoid` 各存一条 `monoid.r_one`）：
    按交来的 fact 的谓词挑 import site，`"comm_monoid int.monoid"` 与 `xOF int.comm_monoid` 取后一处的，`"monoid int.monoid"` 取前一处的。
  - 写出的 structure term 对得上几个存着的 structure term（只发生在副本不带前提 q 的 import site 上）：取最具体的那一个，即它的 structure term 是其余各个的实例；没有这样的一个时现做。
  - 合并 theory 之后同一个 import site、同一条规则有两条不同的副本：两条都保持声明，取回的是合并时排在前面的那个 theory 的。
- 没有存着的（判据没通过、规则不是那几种、这一处没导入过）：用做副本的函数现做，取当前 theory，不经判据，不报错。
  对它写 `simp del:` 得到 stock 的 warning `Rewrite rule not in simpset`，`[rule del]` 得到 `Undeclared classical rule`：这一处生效的是一般形式。
- 存着的副本是早先做的，取回的也是早先的形式；`of_concept` 给出"现在的形式"只在这一处没有存着的副本时。
- 从不把存着的那一条代入之后交回：那样的一条既不是声明过的，也不如现做的准确。
- 块在 concept 自己的结构变量上做的副本（3.9）不在 import site 的记录里，这里查不到它。

### 10.4 用处
- 删掉声明过的副本：`simp del: group.inv_inv[of_concept "group int.group"]`、`declare monoid.m_closed[of_concept "monoid int.monoid"] [rule del]`。
  simplifier 与 classical reasoner 按命题删，取回的正是声明的那一条。
- 副本带前提 q 的 import site 上，`simp del: r[of_concept "…"]` 一般删不掉声明过的那条（得到 stock 的 warning）；要删它写 `r[xOF 那一处自己的定理]`：
  `monoid.r_one[xOF ring.add]`、`group.one_closed[xOF group.sub.of_concept]`、`field.foo[xOF f.of_concept]`；
  块里 `import_concept` 做出的 note 在 `int.group` 上的副本写 `group.one_closed[xOF group.sub.of_concept[where G = int.group]]`。
- 经 view 到达的副本，直接写出那个 structure term：ring 实例 `M` 上 group 的 `inv_inv` 写 `group.inv_inv[of_concept "group (ring.add M)"]`；
  monoid 的 `r_one` 在 `M` 上的两条是 `monoid.r_one[of_concept "ring M"]`（乘法那条）与 `monoid.r_one[of_concept "comm_group (ring.add M)"]`（经加法 view 来的）。
- 查看与引用：`thm`、`using`、`simp only:`、`rule`。
- 在一处多声明一条：`declare group.foo[of_concept "group int.group"] [simp]`；给它起名：`lemmas foo_int = group.foo[of_concept "group int.group"]`。
  这不动存着的副本；以后的导入若声明同一个命题，工具自己丢掉重复的。
- 证明里对假设出来的 structure term：`assume s: "group (group.sub G K)"` 之后写 `group.one_closed[of_concept "group (group.sub G K)"]`，与 `group.one_closed[xOF s]` 相同。
- 拆出实例的条件：同一条假设 `s` 之后写 `group.sub.closed[of_concept "group (group.sub G K)"]` 或 `group.sub.closed[xOF s]`。

### 10.5 `r[of_concept _]` 与 `r[of_concept]`
- 两者等价，只在 concept 的块里与 instance context 里能写，意思是 `r[of_concept "D t"]`，`D t` 是所在的块或 instance context 自己的那条 concept fact，连同查存着的副本。
  在别处写报错（文案在第 13 节）。
- `r` 已经是这里的形式时原样交回：没有 concept 前提的规则，与这个实例（副本不带前提 q 时）有名字的副本。
  在 instance context 里短名 `foo` 可能指有名字的副本（7.4 末条），所以 `foo[of_concept _]` 不论 `foo` 指规则还是指副本，得到的相同。写了命题的 `r[of_concept "P"]` 在没有 concept 前提的 `r` 上照旧报错；有名字的副本还带着另一个结构的 concept 前提时，对得上的 `P` 照常填它。
- 块里按短名取到的是 global form，不自动变换；要本地的形式就写它。
- 块里：`_` 指块的 structure term `\<S>`，concept fact 是块的假设；结果用块的假设消掉规则开头的 concept 前提，只带这一个 hyp。
  它与写出项时一样从 theory 建上下文，所以同一条规则在块里各处写 `[of_concept _]` 得到同一条定理，块里嵌套的证明中临时假设出来的东西够不到它。
- instance context 里：`_` 指这个实例的 structure term `t`。上下文假设的是 `concept t`：
  规则要的是 `concept t`（destruction lemma）时用这条假设本身；要的是 `D t` 时用由它推出、在上下文里绑着的那条。
  实例没有 `if` 子句时上下文不假设东西：`D t` 是实例自己的 fact，`concept t` 由类型层给出。
  例：`closed[of_concept _]` 是 destruction lemma `group.sub.closed` 的本地形式。
- 四种 instance context：
  - `context int.group`（本身是 import site、副本不带前提 q）：取回声明过的那一条，`simp del: foo[of_concept _]` 删得掉它。
  - `context int_mod`（带参数、副本不带前提 q）：structure term `int_mod n` 对得上存着的 `int_mod ?n`，这个实例被打开过时交回带 `?n` 的那条存着的副本。
  - `context group.sub`（副本带前提 q）：现做，得到固定的项上、不带前提的形式；要指到打开时声明的那一条写 `r[xOF group.sub.of_concept]`。
  - `context f`（只带 `if` 子句、没有参数的 global concept instance）：同样现做，得到不带前提的形式；要指到声明过的那一条写 `r[xOF f.of_concept]`。

### 10.6 填不上
- 规则根本没有 concept 前提：报第 13 节的那一句（印规则在 `of_concept` 作用时的陈述）。
- 证出的 fact 的 concept 填不进规则的第一条 concept 前提：与 xOF 同一个填前提的步骤判断，`of_concept` 报第 13 节的那一句，`⌂` 指用户写的项。
  其余填不上的情形（structure term 对不上、证出来的 fact 带条件等）与 xOF 一样照 `OF`。
- 这几种都是 attribute 交不出定理的情形，不是为提醒用户另加的检查。

## 11. 同一个 family 里两个成员的副本
- family 的每个成员，定义不定义自己的常量，都导入它的整条 lookup chain。
- 两个成员上祖先的 note 取在化成同一个 source 的项上（`int.group` 上 monoid 的 note 取在 `group.monoid int.group` 上，化成 `int.monoid`），
  所以两条副本是同一个命题，后声明的那条被工具自己丢掉。
- 两条只在两种情形不同：
  - 后声明的成员带着自己的 `rewrites` 等式，它那一处的副本用上了这些等式；先声明的成员处的副本不变（8.5）。
  - 后声明的成员的类型变量的 sort 比先声明的窄（family 的成员写在一串 class 上，如先声明的在 `'a::sgm` 上、后声明的在 `'a::monm` 上）：
    后声明那一处的副本是先声明那一处的副本在更窄的 sort 上的特例，命题不同，工具不丢，两条都在；一条规则在它那一层之上的每个成员处各多一份【未签】。
    不在 family 里、用 `where P = t` 接上一层的实例不重做这些副本（6.9），sort 不同时也是这样。

## 12. `rewrites` 子句
- `concept_instance int: group where … rewrites inv_eq [simp]: "m_inv int.group = uminus"`：像 `assumes name [attr]: "…"` 一样可带 binding 名与 attribute，两者都可省。
  绑定名：global 的 `int.group.inv_eq`，nested 的 `C.x.inv_eq`。
- 左边是 parent 的导出常量作用在本实例上（`m_inv`、`Units`、`order`），右边是用户要的具体形式。
  等式可带前提（如 `x ∈ Units ⟹ inv⇘units⇙ x = inv x`）。带参数的实例同样可写，义务在 `if` 之下证。
- C 区文件判为多余的等式只给 warning、被忽略：不作子目标、不登记 simp、不进 `x.rewrites`，用户给它起的名字也不绑。下面说的"每条"都指留下的等式。
- 每条 `rewrites` 等式一律登记为 simp，不管用户写没写 attribute；用户写的 `[simp]` 多余但照收；别的 attribute 照常可写。
- 一个实例的全部 `rewrites` 等式另绑成一个 fact，名字是 `rewrites`：global 的 `int.group.rewrites`，nested 的 `group.sub.rewrites`。
  留下的等式按书写顺序排成一个列表（多余的不占位置），没起名的单条用 `int.group.rewrites(2)` 引用；单条的名字照旧，两个名字并存。
  用途：`simp del: int.group.rewrites`；Sledgehammer 交证明文本时每条 fact 都有写得出的名字。
- `rewrites` 是外层语法的关键字，但能作 fact 名：写全名不用引号（`thm int.group.rewrites`）；在 `context int.group` 里只写短名时要加引号（`thm "rewrites"`）。
- `rewrites` 是实例名字空间里的保留名：用户给等式或 `if` 子句起这个名字时在声明处报错（文案在第 13 节）；没写 `rewrites` 子句的实例不绑这个名字。
- 每条等式作成一个子目标"实例的 concept fact ⟹ 等式"，如 `group int.group ⟹ m_inv int.group = uminus`；
  带参数的实例在已固定 `for` 变量、已假设 ambient structure 的 fact 与各条 `if` 子句的上下文里，如 `group (group.sub \<S> H) ⟹ 等式`。
- 这些子目标排在公理与祖先实例的 `if` 子句之后交给用户；用户证它时实例的 fact 就是子目标的前提
  （`concept_fact` 与 simp 都用得上，结构化证明里用 `assume` 引入）。全部证完后命令用证得的实例 fact 消去这个前提。
- 存下的等式：hidden field 是字面 `True` 的实例不带前提；别的实例前面另有一条 `concept t`（参数成 schematic），用户自己写的前提跟在后面。
  例：`concept (group.sub ?G ?H) ⟹ monoid.Units (group.sub ?G ?H) = ?H`。
- 存下之前，等式左边 head 常量的各个参数用 selector Simpset 化一遍：
  `monoid.pow (ring.monoid int.ring) x n = x ^ n` 存成、印成 `monoid.pow int.monoid x n = x ^ n`。
  这样同一个结构的两个实例不会给同一个常量两种不同的写法。
- 存下的等式加进 selector Simpset（6.5），并喂给 intro table 的补全（B 区文件）。
- 每一项必须是"前提 ⟹ 左 = 右"的形状（HOL 的 `=`，前提可以没有），别的形状在声明时报错：规矩在 C 区文件 8.2，文案在 C 区文件 16.7。
- 每条等式按整个左边判，规矩在 C 区文件 8.2，文案在 C 区文件 16.7，flex mode 与 strict mode 相同：
  - 多余的给 warning、被忽略（本节开头）；
  - 实例的 source 的等式或 node 的等式在左边的头上把它改写成别的项时，冲突，在声明时报错；
  - 左边是一个变量的 major chain 的 view 时，在声明时报错；
  - 其余照收：左边是实例的 structure term 外面套着 major chain 的 view 的等式不另设限制。
- view 没有 `rewrites`。没有事后追加：已有的副本不变，同名 fact 不能再声明；事后证出的等式只是普通 lemma，不回溯。

## 13. 用户可见文案

对所有文案都适用的规则在 `CONCEPT_DESIGN_INDEX.md` 讲文案的一节。

### 13.1 定稿的

`if` 子句起名 `rewrites`：

```
The name "rewrites" is reserved and cannot be used as the name of an assumption
```

`rewrites` 子句里的等式起名 `rewrites`：

```
The name "rewrites" is reserved and cannot be used as the name of a rewrite equation
```

`import_concept` 的参数不是一个实例的名字（theory 层写的不是 global concept instance；块里的路径走不通，或最后一段不是 nested concept instance，view 也在内）。
引号里是用户写的整条路径，`⌂` 指向它的最后一段：

```
Unknown instance "foo"⌂
```

`import_concept` 写在不该写的地方（locale、class、不带名字的上下文）。句子是 `concept_instance` 的那几句换了命令名，判断共用；instance context 里不报：

```
import_concept⌂ cannot be used inside the locale "foo"
```

`use_concept` 的语法错误；一个前缀后面跟了几条命题时也报这一句，`⌂` 指向前缀后面的第二条命题；别的语法错指向解析失败的那个词：

```
Bad syntax⌂. The correct syntax of use_concept is:
  use_concept "group (G.sub H)"
  use_concept K: "group (G.sub H)"
  use_concept K1: "group (G.sub H)" and K2: "group (G.sub J)"
Every name is followed by exactly one proposition
```

concept 的块与 instance context 之外写 `r[of_concept _]` 或 `r[of_concept]`；两种写法报同一句，`⌂` 指向这个 attribute 的名字：

```
of_concept⌂ can be used without a proposition only inside a concept or inside the context of an instance
```

`r[of_concept "P"]` 的规则根本没有 concept 前提；印规则的陈述，不印规则名，没有 `⌂`：

```
The rule "?t = ?t" has no concept premise at all
```

`r[of_concept "P"]` 证出的 fact 填不进规则的第一条 concept 前提；印用户写的项，`⌂` 指它：

```
"group G"⌂ cannot fill the rule's first concept premise, which needs a fact of "ring" or of a descendant of it
```

导入往副本上挂声明时出了错，在 Isabelle 原有的错误下面接一行（仿 stock 的 locale 重放 fact 出错时接的那一行）。
凡是导入往副本上挂声明时出的错都接：声明实例、`concept`（view）、块里的 note、theory 层写的规则（3.7）、`import_concept`、带名字的 `use_concept`、合并 theory 开头的补齐
（合并时也是这一句，不另说在哪个 theory）。
规则印原规则的全名，view 上做出的 note 也印原规则的名字；没有名字的规则印它的陈述。
`⌂`：规则名后面的指那条 lemma 的名字，实例后面的指它的 `concept_instance`，component 后面的指 `concept` 命令里的这个 component，fact 后面的指 `use_concept` 里写的命题。
`error` 用单数，每次只接住一个错误。

import site 是实例：

```
The above error occurred while importing the rule "group.m_closed"⌂ into the instance "int.group"⌂
```

import site 是 view（用户看到的文字只说 component）：

```
The above error occurred while importing the rule "group.m_closed"⌂ into the component add: "'a group"⌂ of concept "ring"
```

证明里 `use_concept K: "group (G.sub H)"` 的那条 fact：

```
The above error occurred while importing the rule "group.m_closed"⌂ into the fact "group (G.sub H)"⌂
```

一次交给 handler 的声明里有几条规则时用复数，名字之间用逗号：

```
The above error occurred while importing the rules "group.m_closed"⌂, "group.inv_closed"⌂ into the instance "int.group"⌂
```

块在 concept 自己的结构变量上导入（3.9）时某一步失败；第一个 `⌂` 指那条 lemma，第二个指 concept 的声明；几条规则时照上面的复数写法：

```
The above error occurred while importing the rule "ghom.b1"⌂ into concept "ghom"⌂ itself
```

`concept_extraction_limit_in_nested` 的说明（全文归 B 区）里列它管的地方，加上这一处：

```
…, on the premises of the goal of concept_fact, and on a fact that use_concept proves, with its premises, when it decides which rules of the concept need a copy there.
```

`import_concept` 的语法错误：

```
Bad syntax⌂. The correct syntax of import_concept is:
  import_concept sub
```

写进用户文档的两句（合并 theory 时一个分支上的删除；副本被试的先后）。第一句讲写在块里的与写在 theory 层的删除：

- "When one of two theories that do not import each other deletes a declaration of a rule of a concept, for example by `declare (in m) foo [simp del]` in the context of the concept or by `declare m.foo [simp del]` at the top level of the theory, the deletion is not reliable in a theory that imports both: as with any deletion in Isabelle, the declaration comes back from the other theory, here on the rule and on some of its copies and not on others. Write the deletion or the declaration again in the importing theory, whichever is wanted; it then holds for the rule and all its copies."
- "The order in which a tool tries the copies of the rules of a concept is not specified."

（`m`、`foo` 换成文档里例子的名字。）

## 14. 还没有实现的部分与施工次序

下面几件是 concept E 做的。第 1 至 4 项、第 8 项的第一版与第 10 项已经实现（第 2、3 项改了 concept 的 Isabelle 树），第 2、3 项只剩在第一个移植的库上量的结果；
第 5 项的对照检查做过了，两步都通过；第 11 项与第 12 项的第 1、2、3 小项已经实现；第 6、7、9 项与第 12 项的其余还没有做。

1. `through_body` 标记随副本交给 intro table（4.3、7.2）：已经实现，在 node 的等式喂进补全之前交出。
2. theory 层写的规则记成 note（3.7）：已经实现，钩子在 Isabelle 树里（约 8 行）。每条记 note 的命令的时间分成扫 notes 与做副本两部分看：
   - 扫 notes 超过约 10 ms 时先给每个 import site 加一个游标，或加"concept 到读它的 notes 的 import site"的索引：在合成的材料上（100 个 import site）量过，没有超过，暂不加。
   - 做副本的时间：有三个打开的 parameterized 的 import site 时每条合适的声明多 1.6 至 3.7 ms（第 15 节第 21 项）。
   - 写在 theory 层的库上导入时间多 5% 以上也报给作者：这样的库还没有，在第一个这样的库上量。【待定：结果】
   - theory 层写的、形状合适或已经是 note 的规则上的 `[concept_export]` 也记在 note 上（3.2）。
   - 块里写的删除也照 3.7 的"找哪些 note"找 note，header note 不另设规矩（3.6）：用的是这一项的找法。
3. 块在 concept 自己的结构变量上导入（3.9）：已经实现。`iff` 的 classical 一半由 Isabelle 树导出一个函数；
   挑出要改写的 note 用类型层随"simp 规则先化成下层的写法"一起给出的那道不改写的检查；改写经做副本的那一个函数（6.1），不另开一条路。
   每条要改写的 fact 超过约 5 ms，或导入时间多 5% 以上，回到统筹补全的会话 concept B2。
   量过的没有超过门槛；导入时间在第一个移植的库上再核。【待定：结果】
4. `[concept_intro]` 的 handler 在 view 处与全局实例处不再做副本（4.3）：已经实现，分两步，每一步之前做了第 5 项的对照检查。
   - 第一步，view 处；第二步，全局实例处，在 B 区把实例的 source 等式与 leaf 的值喂进补全之后。
     handler 登记时注明在这两种地方不声明（4.1）：不问 `needed`，全局实例处也不为它做副本（view 处照做，副本是所在 concept 的 note）。
     导入里没有 site 的调用（证明里的 `use_concept`、concept 自己的结构变量）另成一种，不算全局实例。
   - theory 层的 `[concept_intro]` 规则与它们的删除照 3.7 由 theory target 的钩子记成 note，与别的声明一样；标了 `[concept_export]` 的规则上的 `[concept_intro]` 在标记的 note 上。
5. 对照检查（concept E 做）。它比的是证得出的目标，不比 notes 里有哪些规则。
   - 第一步的结果：通过。handler 在 view 处关掉的那一遍，测试材料里 intro table 少的只有 handler 在 view 处做的副本，`concept_fact` 都证得出；
     同时关掉补全的那一遍少得多、有证不出的，所以检查看得见丢失。测试的输出只有钉住 view 处副本的那条检查变了；净时间在测试材料上量不出差别。
   - 第二步的结果：通过。丢的目标先查出来都是"selector 在实例上的值"那一种（目标照 field 在实例上的值写，如 `{0..7}`、`UNIV`），照第 6 项 B 区把这种值喂进了补全。
     再查时，handler 在全局实例处关掉的那一遍，intro table 少的只有导入在实例处做的副本，`concept_fact` 都证得出，只有一条当时 `concept_import_simp` 改写的写法证不出（已接受；这个设施后来去掉了，6.6）；
     同时关掉实例的等式与值的那一遍少得多、有证不出的。测试的输出只有钉住实例处副本的检查变了；净时间在测试材料上量不出差别。
   1. handler 开着的那一遍里，intro table 的 static part 里每一条 concept intro rule（连同拆开导入的副本存下的），把变量固定、前提作假设，
      在 handler 关掉的那一遍里由 `concept_fact` 在默认界限下证出；只试关掉的那一遍里没有这个命题的就够。
   2. 九个测试 session 的输出不变（B 区的深度规则带来的测试改动除外）。
   3. 已接受的损失不算：当时 `concept_import_simp` 改写的写法。
   4. 材料里要有"selector 在实例上的值"的情形，如 `int.monoid` 上的 `{monoid.one ?M}`。
   5. 条数与重复只报告，不定什么。另报出与今天相比的净时间（handler 省下的做副本与登记的时间，补全加上的时间）。
   6. 丢了目标时：
      - 丢的是"selector 在实例上的值"的情形：B 区把这种值也喂进补全，然后再做第二步；没丢就不喂，那种 leaf 列为例外（B 区文件）。
      - 丢了别的目标：那一种 import site 照旧由导入做副本（view 处丢的，导入继续在所在 concept 的各处、view 在内做这些副本）。
      - 都不行时的退路：node 的等式不喂进补全，导入在 view 处照旧做副本，作为两条路报给作者。
6. 与 D 区相接的两处先空着，D 区的 notation 模块被加载之后接上：`use_concept` 命题上的 mark；3.8 的并符号。
7. 判"同一组不重复做"之前把 structure term 用 selector Simpset 改写一次（第 5 节）：第一版照写的样子比。
8. 取回存着的副本（10.3）：第一版已经实现，只认 structure term 是这一处自己的项、或它 lookup chain 上的 view 的项的副本，别的一律现做。
   块里 `import_concept` 做出的 note 在所在 concept 的 import site 上的副本也在"别的"之内：
   这时 10.4 的 `group.one_closed[xOF group.sub.of_concept[where G = int.group]]` 得到的是现做的一条，`simp del:` 删不掉那一处声明的。
9. 移植库时查第 15 节第 25 项那种情形多不多：parameterized concept instance 用在有 source 的实例上（如两个群的直积用在 `int.group` 上），副本碰不到目标。
   多就报作者。【待定：结果】
10. extended cong 的规则先于它的关系存下（`[cong "R"]` 在 R 登记之前）：已经实现。cong 的副本照 4.4 用副本形状里的关系读、登记、删除，带下标前提的那一步也是；比较时两条都用一般形式形状里的关系读。
    extended cong 给 `add_extended_cong`、`del_extended_cong`、`covers_extended_cong` 加了与 `read_cong` 一样的关系参数（`SOME R` 照 `[cong "R"]` 读，`NONE` 照已登记的关系读）；关系取 `rule_kind` 给的那一个。
    结论是等式、前提里先有已登记的关系、后有没登记的关系的规则（如 `ueqx x x' ⟹ ueqy y y' ⟹ op x y = op x' y'`，ueqy 没登记）：
    `rule_kind` 给第一条前提的关系 ueqx；照它读时，没登记的那条前提按形状读，副本的存下、登记、删除与别的一样。
11. concept 里的 import site 按路径指到的实例认（2.5）：已经实现。site 的名字是写下的路径（块里是 C 加路径，instance context 里是 x|路径），后接路径各段指到的常量；
    import_notes 里同一条规则的两条 note 给的副本，后一条的取代前一条的。
12. 有名字的副本与固定规则，次序如下；第 1、2、3 小项已经实现：
    1. 类型层把 6.6 的固定规则放进 selector Simpset 的初值、改快速检查、给出 `meta_true_conv`；各区随之改的测试进同一个提交。【以类型层文件为准】
    2. E：`[concept_import_simp]` 改为直接增删 selector Simpset 的规则，它自己那张 simpset 与做副本时的合并去掉；6.4 第 3 步删 `True` 前提，`consumes`、case 名照位置改；第 5 节的两条不挂。
       补全跟上加进来的规则（6.6，B 区文件 33.6）由 B 区另一个提交做，已经实现。
    3. E：有名字的副本照 3.2、7.4 起名，`use_concept K:` 同样；挂声明加上第 5 节"看得出结构"的两条。
    4. E：`[concept_export]` 的 attribute 参数（3.2）。

## 15. 已接受的代价

1. 导入不随 user-registered entailment 走，也不随 introduction rule about an arbitrary structure 走（第 1 节）。
   结构只经这两种规则才是 D 时，得不到 D 的规则的副本：D 的被匹配部分被改写的 simp 规则在那里不出声地用不上。
   补救是 `declare D.r[of_concept "D t"] [simp]` 与 `use_concept "D t"`。stock 的 `sublocale` 会带上这些规则，在这一点上 concept 比 locale 少。
2. `intro`、`elim`、`dest`、`iff` 只看匹配位置（第 5 节）：只有其余前提被改写的规则不做副本；
   `blast`、`fast` 用原规则时得到的子目标是没改写的形式（如 `a ∈ carrier int.group`），`auto`、`simp` 不受影响。补救是 `use_concept`。
3. 只带 `if` 子句、常量是多态的 global concept instance 不自动导入，用户要写 `import_concept`（2.2）。
4. `[concept_intro]` 的副本在 view 处与全局实例处由补全给出（4.3）：
   - 补出的规则第一条前提是 view 上的 fact（`group (GA ?h)`），不是所在 concept 的 fact（`group_hom ?h`），搜索多走一步。
5. theory 层写的规则记成 note 的范围（3.7）：两条以上 concept 前提、还不是 note 的、唯一的 concept 前提是 base concept 的、locale 的 fact、ML 里加的都不进。
   块里照原样存下、第一条前提是 `concept ?x` 的 fact 也不进（3.3）。
   theory 层的 `[simp del]` 也删到各处的副本（stock 的 interpretation 不这样：theory 层的删除只删原规则）。
6. 块在 concept 自己的结构变量上导入（3.9）：证明里的 `auto del:` 删不到这些副本；副本没有名字。
7. 不做 case 分解（6.7）：用模式写的 field 值在副本里原样留着，按分量写的副本要用户自己实例化。
8. 按名字用原规则（`rule`、`OF`、`subst`）时，原规则对不上 simp 化过的项，要写 `r[xOF …]` 或 `r[of_concept …]`；不带任何声明、也没标 `[concept_export]` 的 lemma 没有副本（3.1）。
9. `use_concept` 在调用时现做副本（第 9 节）：在子群上比 stock 的 `interpret` 慢 1.6 至 2.2 倍；时间随要做副本的 note 数线性增长，每条 0.15 至 0.23 ms，theory 层写的规则的 note 也算。
10. theory 层写的规则记成 note 的时间：六个人写的库上，导入的时间多 0.03% 至 0.13%（这些库每个只有 2 至 4 条这种规则）。
11. 块在 concept 自己的结构变量上导入的时间：块里每条要改写的 fact 约多 0.4 ms，不要改写的每条多约 3 至 20 µs。
12. 普通的 `[cong]` 规则、`[cong entailment]` 规则与自反定理不导入（4.5）。
13. `[concept_export]` 的声明照字面全挂（3.2）：副本会让工具报错或让 `simp` 不停机时照挂，由标这个标记的人负责。
14. 块里写 `import_concept`（3.5）：每个 import site 上的 note 数至多乘以（1 + 打开了的 nested concept instance 个数）；
    结论里没有常量与实例相连的规则对得上别的目标，每对上一次搜一次前提。
15. `intro`、`elim`、`dest` 的副本只有改写后的一种形式（6.6）：`blast`、`rule` 这类不化简目标的工具，对手写成原样的目标用不上这条副本。
16. 有名字的副本重名时短名归更具体的 concept（7.4）：后来有了更具体的同名 lemma 时短名改指它的副本，原先那条要写全名，旧证明文本里的短名意思随之改变；
    同一个 concept 里被盖住的那条 lemma 的副本不起名。
17. 不重判（8.5）：等式或 `[concept_import_simp]` 的规则出现之后才变得需要的副本没有（补救：`r[of_concept "P"]` 在没有存着的副本的地方现做一条）；
    已经存着的副本停在早先的形式，`of_concept` 取回的也是它（10.3）。
18. 块里的 `import_concept` 只让在 nested concept instance 处通过判据的副本进 notes（3.5）：
    某个实例的 `rewrites` 等式左边写着 nested concept instance 的项时，在那里没变样的规则到了这个实例上本该变样，却没有副本。补救是 `use_concept`、`of_concept`。
19. theory 层写的规则记成 note（3.7）：没有 concept 前提的规则、interpretation 的 fact、证明里的声明、`open_bundle` 块里声明的规则不进；先声明后删除的留成一对 note，每个 import site 都重放这一对；
    theory 层删 `A ⟹ C ?x ⟹ B` 时，变量名相同的 note `C ?x ⟹ A ⟹ B` 也被取回。
20. 块在 concept 自己的结构变量上导入（3.9）：别的 import site 可能多做出重复的 classical 副本，
    因为那里的判据只拿一般形式比、不拿这份副本比，一处的副本只是这份副本的实例时仍声明。
21. theory 层写的规则记成 note 的时间：有三个打开的 parameterized 的 import site 时，每条合适的声明多 1.6 至 3.7 ms；
    每条记 note 的命令把打开的 import site 与它们 lookup chain 上的 notes 扫一遍。
22. 删除找 note（3.7）：一条 note 做出的 rewrite rule 只有一部分与被删的规则相同时，这条 note 也被取回，它在各处的副本整条删掉，theory 里它其余的 rewrite rule 还在；
    每条删除让它的工具把 concept 自己的每条 note 认一遍，一条删除的时间随 concept 自己的 note 数增长：
    simp 的删除每条 note 约多 4 µs，自己的 note 有 600 条时块里的一条删除约 3.8 ms（不认别的 note 时约 1.4 ms），与 theory 层的一条删除相当。
23. 判据在声明那一刻判，以后不重判（第 5 节）：当时证得出、后来依据被删，那一处的规则回到对得上却用不了。
24. 用户等式绕成的环由 simplifier 的循环探测停在环上最小的项（6.5）；剩下的代价：
    - 不成环、越改越大的改写，每次碰到那个项都走满一遍步数上限，副本是规则原样；
    - 一个项在自己改写的结果里又出现时，副本是规则原样。
    - 做一条副本的时间（合成的规则，cslh19，负载 2 至 3，21 次的中位数）：不改写 0.03 至 0.06 ms；成环 0.21 至 0.40 ms；走满步数上限（150 步）0.74 ms；项在结果里又出现 0.04 ms。
25. 祖先的 note 取在 major parent 的 view 上（6.8）：parameterized concept instance 的副本里带着作用在参数上的 view，参数换成有 source 的实例之后，
    `[concept_intro]` 的副本对写在 source 上或已化简过的目标碰不到，simp 的副本碰不到。移植库时查这种情形多不多（第 14 节第 9 项）。
26. 两处排除（6.9）：被排除的那几层上，新实例自己的 `rewrites` 等式用不上，那几层的 `[concept_export]` 的有名字的副本没有。
27. header 假设是等式、否定、合取时，对假设本身写 `[simp del]` 关不掉它的 header note（删的是另一条规则），要写 `[THEN eqTrueI, simp del]`（3.6）；写 `[THEN Eq_TrueI, simp del]` 也对不上。
28. theory 层与 `[concept_export]` 并排写的、没有 handler 的声明（`cases`、`induct` 等）不带到有名字的副本上，也不出声（3.2）；要带它们，写进标记的参数，或把标记写在块里。
29. theory 层的规则 p 有两条以上 concept 前提、本身不是 note，simplifier 由它做出的 rewrite rule 与某一条 note q 的相同时（3.7"已经是 note 的规则"）：
    - 例：q 是 g 的块里的 `q [simp]: "d D ⟹ A … = True"`，p 是 theory 层的 `g 𝒮 ⟹ d D ⟹ A …`，变量名与 q 的 global form 相同。
    - `declare p [simp del]` 删到 q 在各处的副本；之后 `declare p [simp]` 不记成 note。theory 里这条 rewrite rule 回来了，副本一直删着，也不出声。
    - 补救：对 q 再声明一次（`declare g.q [simp]`），或把 p 的声明写在块里。
    - 要补上，添加就得像删除那样按工具认规则（simp 做一遍 rewrite rule）去找 note，theory 层每条不合形状的 `[simp]` 都要多扫一遍 concept 自己的 notes。
30. 块里的 `[concept_intro]` 规则 q 多带一条 concept 前提、是 g 的 note，theory 层用别的变量名写出同一条规则 p 时（3.7"已经是 note 的规则"）：
    - 例：q 是 g 的块里的 `qi [concept_intro]: "d D ⟹ d (hh 𝒮 D)"`，p 是 theory 层的 `g G ⟹ d E ⟹ d (hh G E)`。
    - `declare p [concept_intro del]` 不计变量名，删到 q 的 note，q 在导入做 `[concept_intro]` 副本的三种地方（4.3）的副本删掉；
      之后 `declare p [concept_intro]` 与 q 的命题差着变量名，不记成 note。intro table 里这条规则回来了，那三种地方的副本一直删着，也不出声。
    - 补救：对 q 再声明一次（`declare g.qi [concept_intro]`），或把 p 的声明写在块里。
    - 要补上，"已经是 note 的规则"与"重复"都得照工具认规则的办法去比（`[concept_intro]` 不计变量名）。
31. 写下的名字相同的两个实例都导入一条有名字的 lemma 时，名字归最新的那一处，别处的副本不起名（7.4）：
    - 两个实例的有名字的副本可以并存在同一个写下的名字之下（与以前相同）：`int: group` 之后又有不在 family 里的 `int: ring` 时，
      `int.monoid.foo` 是 ring 的，`int.group.bar` 是 group 的；在后一个实例的 instance context 里，`group.bar` 可能读到前一个实例的副本。
    - 后一个实例打开之前已经绑好的名字仍归前一个。
    - 两个互不导入的 theory 合并之后，名字归哪一个随导入的先后。
      两个 theory 各自再声明了这个实例时，合并之后才读副本的地方（如之后声明的实例），每条规则的名字归没有陈述这条规则的那个 theory 的实例；两处再声明之前就有的规则随导入的先后。
    - 补救：用 `concept_family`（成员的名字不同），或写带 theory 名的名字；不起名的副本用 `r[of_concept "…"]` 取。
32. selector Simpset 的固定规则只管 `UNIV` 与真值常量（6.6）：field 值写成 `Pow A`、`{a..b}`、`{x. P x}`、用户又没用 `[concept_import_simp]` 加规则时，副本里照留这种写法，
    用户的 simp 先把目标化开时（`f a b ∈ Pow A` 成 `f a b ⊆ A`），simp 规则的副本对不上。premise selection 不受影响，它看的是目标原来的写法。
33. 只给本来就做出来、又变了样的副本起名（3.2）：一处有没有某个名字，不能只照 7.4 推出来。
34. 带声明的 lemma 的副本也有名字之后（3.2）：第 16、31 项比只有 `[concept_export]` 时常见；在 `context X` 里写 `E.fact` 改指 X 上的副本（7.4 末条）的情形也更多。
    在一份量过的材料上，一个 ring 实例至多约 61 条有名字的副本；Sledgehammer 的 pool 每多 1000 条，每次调用约多 32 至 40 ms。
35. `[concept_import_simp del]` 的删除，intro table 不跟（6.6；B 区文件 33.6）。用户会碰到这几种情形：
    - 删除之前登记的条目照当时的形式存着，照被删规则的左边写的目标对不上它。
      例：`declare Pow_iff [concept_import_simp]` 之后登记 `sfm (sfp {x. x ∈ Pow A})`，删掉 `Pow_iff` 之后，同样写的目标 `by concept_fact` 证不出，写成 `{x. x ⊆ a}` 的证得出。
    - 删除之前存下的前提照当时的形式写，对不上删除之后登记的 fact。
    - 删掉实例的 `rewrites` 等式之后它仍是用户的 simp 规则：simp 把目标化成右边，之后登记的条目却照左边存下。
    - 与留着这条规则的 theory 合并时规则回来，这一边删除之后照当时的形式存下的条目，对不上合并之后照规则化的目标。
    - 补救：把规则再加回来；用户自己的规则再用 `[concept_intro]` 声明一次，照现在的形式登记；实例或导入放进去的，照存下的写法写目标，或者把 fact 写出来交过去；
      删 `rewrites` 等式时同时写 `[simp del]`。

## 待定

2. 库里怎样写 cong 规则的下标前提（4.4）。
3. 合并时补齐里的登记受哪个上限值管、被拦下时提示出在哪里；`of_concept` 或 xOF 在证明里现做副本、登记被上限拦下时印不印提示（与 B 区一起定）。
4. 写在 theory 层的库上、第一个移植的库上两次量导入时间的结果（第 14 节）。
5. 移植库时，第 15 节第 25 项那种情形多不多（第 14 节第 9 项）。

## 已知、暂未签收的代价

1. 同一个 family 的成员写在一串越来越窄的 sort 上时，下层的规则在每个更窄的 sort 上各重做一份副本，工具不丢（第 11 节）；
   用 `where P = t` 接上一层的实例不重做（6.9）。
2. `[concept_import_simp]` 加进来的规则不给 intro table 条目的变量取值（6.6）：条目 `sfm (sfp {x. x ∈ ?S})` 不会由 `Pow_iff` 多出 `sfm (sfp {x. x ⊆ ?B})`（B 区文件 32.9）。
   补救：把实例上的那条陈述写出来、声明成 `[concept_intro]`；关于一个实例、要给出值的等式写进那个实例的 `rewrites`。
   关于一个结构的某个部分的等式（如 `group.monoid (gc y) = mc y`）也是这样，补救见 B 区文件 32.9。