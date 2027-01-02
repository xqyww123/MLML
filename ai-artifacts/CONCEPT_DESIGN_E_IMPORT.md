# concept：导入（E 区）设计

本文件只写导入现在的设计：它做什么、接口、规则、用户可见的文案、已接受的代价。
词义以 `CONCEPT_DESIGN_INDEX.md` 的术语表为准；本文件自己用的几个词在第 0 节。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
已定而还没有实现的部分，与它们的施工次序、打开之前要过的门槛，在第 14 节。
维护：concept E。

## 0. 用词

- 导入（import）：把一个 concept 的规则做成某个具体 structure term 上的副本，改写成用户在那里写的形式。对已有的 import site 补上新规则也叫导入。
- import site：被导入的那个实例或 view；它的副本都做在它的 structure term 上。证明里没有 import site。
- 副本：一条规则在一个 structure term 上做出的定理，每条副本只有这一条定理，声明与名字都在它上面
  (except for the attributes written inside `concept_export`: the name and the declarations inside are on what they leave, 3.2)。哪些副本有名字见 3.2；不起名的副本只登记进工具。
- concept 的 notes：每个 concept 一组，记着导入这个 concept 时要搬的规则，相当于 stock locale 的 `notes`；其中一项叫一条 note。它与 intro table 不相干。
- 组：一个 concept 加一个 structure term。出自同一个 concept、落在同一个 structure term 上的 note 属于一组。
- 一般形式：notes 里存的那条 note 本身，它第一条 concept 前提里的 structure term 是变量。concept 自己的规则的一般形式是它记成 note 时的样子：
  块里的就是它的 global form，theory 层写的是把 concept 前提挪到最前的那一条（3.7），块里照 theory 层办的 fact（3.3）也是；
  of a theorem with the tag `forward_format` that a block stores, it is that form with a concept premise in front again, the tag
  kept (3.3);
  theory 层给已经是 note 的规则再记的 note，就是那条规则本身（3.7）；view 或 nested concept instance 处做出的 note，一般形式是那条 note，不是最初的那条规则（那条叫原规则）。
  Which rule stands as the general form where the copy of such a note is judged: section 5, "Which rule stands as the general form".
- 一次调用：导入的一次工作，即一次自动导入、一次处理块里存下的 fact（含 theory 层记 note 的一条命令）、合并 theory 开头的一次补齐、
  一次 `use_concept`、一次 `of_concept` 或 xOF。
- header note：包替 header 假设加的 simp 规则 `C ?S ⟹ A ≡ True` 在 C 的 notes 里的那条 note。
- handler：一个 attribute 在导入时怎样处理的一组 ML 函数（第 4 节）。
- 判据：判一条声明在一处要不要副本的规则（第 5 节）。
- The direction check（方向检查）: one of the two tests of section 5 for a copy that is too general.
  A declaration is not declared where a rule that the tool makes of the copy is more general than a rule that the tool has.
- The pattern test: the other of the two. A declaration is not declared where a pattern that was declared as too general
  (attribute `concept_import_too_general`) matches a subterm of what a match of a rule made of the copy binds,
  or where the built-in clause (b) of section 5 applies.
- Withheld: not declared on account of one of these two tests. Which of these declarations the import site registers as a template rule: 7.5.
- 所在的 concept：view `q`（projection `C.q`）与 nested concept instance `C.x` 所在的 concept 都是 `C`。
  The English passages call it *the host* of the view or of the nested concept instance.
- 副本带不带前提 q：一个 import site 的副本开头要么都没有加上的前提，要么都加上同一条前提 q（6.2）；规则自己的前提照留。
  For a rule with the tag `forward_format`, q stands behind the major premises, where the filled concept premise stands (6.4).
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
  - theory 层的 concept intro rule 由 B 区补全（B 32.3、33.3）。导入只在 `use_concept` 里为 `[concept_intro]` 本身做副本；在 import site 上，只有标了 `[concept_export]` 的 note 才带这条声明（4.3）。
- 导入不随 user-registered entailment 走，也不随 introduction rule about an arbitrary structure 走。
  - Where a concept C is a D by its declaration (an abelian group is a commutative monoid), D is written as a parent edge,
    a header assumption `D 𝒮` (design A 2.3); D is then on C's lookup chain and its rules are imported with C. The cost of
    section 15 item 1 is for a structure that is a D only by a theorem; there `use_concept`, or the rule restated once in the
    block of C by `[of_concept "D 𝒮"]`.
    (`concept_E_import/derived_constants_parent_20261230/decision_fable.md`, run on the finite products of a library port.)
- Nor does the premise of a selector equation make a place. An equation `p ⟹ l = r` acts in the copies of the places that give `p`
  (6.4 step 3); elsewhere the copies, and the rule itself, keep `l` (section 15 item 60).
  - 例一：登记了 `cc: cyc ?G ⟹ comm_group ?G`，`Z7` 是 cyc 的实例。comm_group 的 `inv_mult [simp]` 在 `Z7` 上没有副本。
  - 例二：`fdu: domain ?R ⟹ finite (carrier (ring.monoid ?R)) ⟹ ufield ?R`，`Zr` 是 domain 的实例。ufield 的规则在 `Zr` 上没有副本。
  - 要这些规则时，theory 层写 `declare comm_group.inv_mult[of_concept "comm_group Z7", simp]`，证明里写 `use_concept "comm_group Z7"`。
  - 这是已接受的代价（第 15 节第 1 项）。
- 不在 assumption destruction 里导入：一条 concept fact 进入上下文，不会因此建立 import site 或重放 notes。

## 2. import site 与触发

### 2.1 view
- view `q`（projection `C.q`）：`concept C` 声明时自动导入，structure term 是 `C.q ?S`，副本的前提是 `C ?S`。
- 这样做出的副本是 C 的一部分（记进 C 的 notes，3.4），C 被导入到别处时一并带上。
- major view 不是 import site：它没有被映射的 field，改写什么也不改。

### 2.2 实例声明时自动导入
- `concept_instance` 的证明结束时，存下 `rewrites` 等式、登记实例的 fact 之后，凡是这条声明让用户的 simp 能改写实例上的项的，就在这里导入并保持最新（第 8 节）。
  带不带参数、带不带 `if`、是不是多态、是不是 nested，判法一样。副本带不带前提另看 6.2。
- 定义常量的实例有下面任意一项就是 import site：
  - 有 field 按给出它的子句的 `(transparent)` 标记展开；
  - simp 把实例的某个 view 改写为它取自的结构。例如 `ring.monoid zr` 改写为 `zm`，即使没有子句标 `(transparent)` 也一样。
    同类型的别名不因有 source 就算在内：整个实例等于该 source 的等式不是 simp 规则；
  - 有至少一条保留下来的 `rewrites` 等式，匿名也算（第 12 节）。
- 前两项由 `Concept_Type.rewritten_by_simp` 判；最后一项由 `Concept_Instance.Declared` 交来的 `has_rewrites` 给出，不查 fact 名字。
- `[concept_export]` 不使实例成为 import site。不是 import site 的实例没有自动导入的副本；要一条规则用 xOF 或 `of_concept`，证明里也可用 `use_concept`。

### 2.3 带参数的实例与 nested concept instance
- 参数在 import site 的 structure term 里是 schematic 变量。nested concept instance 的第一项参数是 ambient structure 的变量，如 `group.sub ?G ?H`。
- 它在所在 concept 的 notes 里留下哪些副本见 3.5。`group.sub int.group ?H` 与子群的子群本身没有另一个 import site；instance context 也不另设 import site。
- 规则改写后，工具用来匹配的那一部分可能不再提到结构。这样的声明受第 5 节的限制，证明里要时用 `use_concept`（第 9 节）。
- At an instance that gives a field as a bare parameter (`carrier = "H"`), what a match of a copy binds often has that parameter on its own (`… ∈ ?H`).
  Such a copy is too general, and its declaration is withheld (section 5): by the direction check where the tool has a rule in the copy's constants,
  and by the pattern test also where it has none (an instance written in the host's own constants).
  The closure rules on a subgroup are of this kind.
  The same holds in the instance context of the nested concept instance: opening it sets no import site, and closure on `H` is no default simp rule in it.
  Import makes no declaration of its own for that place: what is declared in an instance context takes effect in the whole theory (C 区文件 11.2),
  so a declaration there would put the copy that is too general into the theory. (The costs: section 15 item 57.)
  With zone B's step ("待定" item 7) the templates give these rules there, on the fixed `H` alone (7.5).

### 2.4 不定义常量的 family 成员
- 它所接的成员是 import site，或它自己有保留下来的 `rewrites` 等式，它就是 import site。
- 例：`int.comm_monoid` 的 structure term 是 `int.monoid`，导入的是 comm_monoid 的整条 lookup chain，有名字的副本叫 `int.comm_monoid.E.fact`（`E` 那一节见 7.4）。

## 3. 导入带来什么

### 3.1 导入哪些规则
- 导带着有 handler 的声明的规则（第 4 节）。concept 自己登记的有：`simp`、`iff`、`intro`、`elim`、`dest`、`rule`（只管 `[rule del]`）、`[concept_intro]`、extended cong 的 `cong`、
  Calculation 的 `trans` 与 `sym`；`!`、`?` 等变体在内。
- 声明只在不导入这条规则就无法生效时才挂（判据，第 5 节）；挂上的声明登记进 simplifier、classical reasoner、intro table，或由别的包的 handler 登记。
- 为判这些声明做出来的副本，变了样的还得到名字（3.2）。
- cases、induct 规则不在默认的几种里，只随 `[concept_export]` 走（theory 层与标记并排写的不带，写进标记的参数才带，3.2）；一般形式按谓词照常被 `cases` 找到。
- 没标 `[concept_export]`、也不带这几种声明的 lemma 什么都不导。

### 3.2 有名字的副本与 `[concept_export]`
- 只给本来就做出来的副本起名，不为起名多做一条。在 import site 上与 `use_concept K:`（第 9 节）用同一条规则；名字照 7.4。
  没有声明、也没标记的 lemma 不做副本，也就没有名字：写 `foo[xOF K]`、`foo[of_concept "P"]`，或由动态导入给 Sledgehammer。
- 名字按 fact 给，不按单条定理。一个没标记的 fact 有名字，并且它在那里的副本里至少有一条下面三件都满足时，它在那里做出来的副本按 note 的先后一起绑：
  1. 有 handler 在那里判它的一条声明，所以副本本来就要做；
  2. 变了样；经 view 或 nested concept instance 来的，还要不是原规则的重述（第 5 节）；
  3. 这些声明里至少有一条过得了第 5 节"看得出结构"的两条。判据要不要这条声明不论。
     Neither of the two tests of section 5 is looked at either.
  - 例：`unitsI [intro]` 在 `int.group` 上结论没变、只少了前提 `x ∈ UNIV`，不挂，但有名字 `int.group.unitsI`。
  - Example: on an abstract group, `group.sub.one_in: concept (group.sub ?G ?H) ⟹ 𝟭⇘?G⇙ ∈ ?H` has its name and is not declared:
    its declaration is withheld (section 5), and the name does not look at that.
    At `group.cut` of 3.5, `𝟭⇘?G⇙ ∈ ?K ∩ carrier ?G` is declared and named; on the integers it has become `0 ∈ ?K`, neither declared nor named.
  - 一个 fact 有几条定理时，没变样的那几条也一起绑，`foo(1)` 才不会指错。
    The numbers count the copies bound at that site: a theorem of the fact that has no copy there
    (its copy is trivial or empty, or at an import site of a host it made no note of the host, 3.4 and 3.5)
    is left out and the later ones move up, so `foo(1)` there may be `foo(2)` of the view or of the lemma.
- "变了样"指副本的陈述不是一般形式的实例，两边都去掉全部 concept 前提。比法与第 5 节相同（单向匹配，连类型；对上了还要看对到的是不是这一处的结构，as in section 5），但比整条陈述，不只比判据里被匹配的那一部分。
  - It is changed too where the statement is an instance of the general form only with `?S` on a term `w` other than the filled structure
    term, and `C w` cannot be proved here: the general form does not give this statement at this place.
  - 只换了 structure term 写法的不算：取在 `group.monoid int.group` 上、化成 `int.monoid` 的副本仍是一般形式的实例，`monoid int.monoid`
    在那里也证得出。
  - Example: `concept bcm = "bm" + assumes …`,
    `concept_instance (in bm) cen: bcm where carrier = carrier (transparent) mult = mult (transparent) one = one (transparent)`.
    The copy of bcm's `r_cancel [simp]` at `bm.cen`, without its concept premises, is the general form word for word, but `?S` lands on
    the ambient structure, and `bcm ?S` cannot be proved there. It is declared (section 5) and named `bm.cen.r_cancel`.
  - One function decides it, for every caller: the names here and at `use_concept K:`, and the dynamic import (record_use, the
    trigger's choice, `copy_at` that hands a copy to the semantic search, the estimate of Concept_Match).
    The caller gives the context in which `C w` is asked. With the option `concept_instance_rules` the search may use the rules of
    instances that have an ordinary condition: off where the import decides (names, `use_concept K:`, the sites), on for the
    dynamic import (record_use, the trigger, `copy_at`, Concept_Match). 【The option comes with zone B's switch of instance rules, not committed yet.】
- fact 的名字：它的 binding；header 假设取 header 里写的名字。binding 为空时（事后的 `declare foo [simp]`）取定理名字的最后一节，只在这个名字指的正是这个 fact 时：
  它就在 theory 或这个 concept 之下，并且它的全部定理都在这条命令里声明。所以下面几种不起名：包替 header 假设加的规则、`of_concept` 与 xOF 做出来的规则；
  只声明一部分的 `declare foo(2) [simp]`；对 view 处副本的 `declare (in ring) add.foo [simp]`（它在 view 处已有名字 `add.foo`，取最后一节会指到别的 fact）。
  这里的 `[simp]` 是普通的 attribute，与实例 `where` 子句后的 `(transparent)` 无关。
- 起名为的是让按名字引用的证明与 MaSh 用得上副本。名字绑在副本那一条定理上 (for a lemma with inner attributes, on what they leave)，绑名字时不再挂一遍 attribute。
- 只有名字、没有声明的副本不存在 import site 里（a site holds what it declares and the copy of a note with inner attributes,
  7.3）。import site 记着它绑过哪些名字、各是哪些副本的。
- 平凡的与空的副本不绑名字：结论成了 `True`、`t = t` 或 `t ≡ t`，或有一条前提成了 `False`（第 5 节）。命题不拿来比：两条 lemma 的副本命题相同时各有各的名字。
- 标了 `[concept_export]` 的 lemma 在每个 import site 都绑一个名字，不看判据，副本没有变样也绑（平凡的与空的照样不绑）；与标记一起写的声明照旧挂到副本上，也不看判据。
  别的命令里另写的声明（标记之前或之后）照常看判据：判据跳过的地方，有名字的副本上没有这条声明。
- 声明照书写的先后挂：有 handler 的经它的 `declare`、不问它的 `needed`；没有 handler 的把 attribute 本身挂上。
  参数里的项、类型与定理都换成 import site 的写法，经不经 handler 都一样（4.6）；删除的参数照原文（4.6）。
- 挂到副本上的每一次施加（经 handler 的 `declare` 或 attribute 本身；theory 上、开着的块的每一层上、证明里）都在设成不可见的上下文上做
  （`Context_Position.is_visible_generic` 为假），与 locale 把存着的声明再施加、bundle 被带入时一样（D 区文件 11.5）。块里的 lemma 自己的声明在 theory 上的那一次是可见的。
  - 只该对写下它的那一条陈述起作用的 attribute（如给一条定理写说明文字的），在 theory 上不可见的施加里什么都不做即可：
    它读的是 Pure 的标志，不需要 handler，定义它的包也不必知道 concept。标记不为这种 attribute 另设规矩。
  - 块的各层上不能这样判：Isabelle 对存着的层的每次施加都不可见，块自己的声明也在内。
- 标记带来的名字和登记是两件事。extended cong 的 `cong` 被拒收时静默。
- 其余声明照字面挂，不因副本会让工具报错或不停机而少挂，由标这个标记的用户负责。
  - 例：带 `[dest]` 的 lemma `monoid \<S>` 在 `int.group` 上的副本没有前提，classical reasoner 报错，声明实例的命令失败。
  - 三种例外：平凡的与空的副本什么都不挂（第 5 节）；
    被匹配的前提全被删掉的 `elim`、`dest`（与结论是裸 schematic 变量的 `intro`）不挂这种声明（第 5 节）；
    Calculation 里已有能推出它的规则的 `trans`、`sym` 副本不挂这条声明（4.4）。后两种的副本照样起名。
    The `trans` and `sym` copies are still held (their action is an addition, 7.3); the `elim`, `dest` and `intro` copies of the
    second exception only where the note declares another addition at the site or has inner attributes.
- 这类错误下面接一行，说明当时在把哪条规则导入到哪一处（文案在第 13 节）。
- 没有反面的标记。系统从不自动打这个标记。
- 标记记在 concept 的 notes 里，可以事后在块里补（如 `declare (in group) foo [concept_export]`）。
- theory 层写的、形状合适或已经是 note 的规则（3.7）上的 `[concept_export]` 也算：标记记在它的 note 上，与在块里补的一样；
  note 上带着与标记一起写的、有 handler 的添加，它们既不问形状的第三条，也不按"重复"跳过，与块里一样。
  名字取 fact 的 binding，binding 为空时（如 `declare group.foo [concept_export]`）取定理名字的最后一节（7.4）。再标一次也记一条 note；同名的在各处只绑一条。
- The mark takes a list of attributes, the inner attributes: `[concept_export [A…]]`. At each place a command `… foo [B…, concept_export [A…]]`
  of `pm` does with `A…` what Isabelle does with them on the copy: the lemma's own command as `lemmas zq.foo [A…] = pm.foo[of_concept "pm zq"]`,
  any other command as `declare pm.foo[of_concept "pm zq", A…]`. Any attribute may stand inside; none acts on the lemma itself.
  (Plan and record: `CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md`, implemented in `contrib/concept` ee26232.)
  - Words in this item: *the theorem at hand* is, inside the list, what the attributes before left of the copy; *beside* is written
    in the same list as `concept_export`, outside its bracket; *the lemma's own command* is the command that states the fact;
    *a later command* is `declare`, unnamed `lemmas`, or `unbundle` on a fact that exists.
    Example setting: `concept 'a pm = carrier + mult + one`; `zq` an instance (the integers, `+`, `0`); `zn` one declared later.
  - What a site keeps, per lemma and structure term, is the copy as made, never what an inner attribute returned. The site holds
    the copy of a note that declares or has inner attributes (7.3).
  - The lemma's own command: the declarations beside act on the copy by the rules above; then the inner attributes, in the order of
    writing, the first on the copy, each on the theorem and context the one before left. In the theory what the last one leaves is
    bound as `zq.foo` (7.4); at a level of an open block it is entered nowhere; in `use_concept K:` it is `K.foo`.
    Every judgement of the import is on the copy: whether there is one, trivial or empty, whether an unmarked fact is named.
  - A later command (`declare (in pm) foo [concept_export [A…]]`, unnamed `lemmas`, `unbundle`): the same, except that what its
    inner attributes leave is not bound and not kept, and they start from the copy, not from the theorem under the name.
    At each instance a lemma has one copy; a later command stays a note of its own.
  - An inner attribute with a handler is judged as the same attribute written beside: once per note and place, on the copy, before
    the list is applied, wherever it stands in the list. Where it is to be declared, the handler declares it on the theorem at hand;
    what the handler tests while declaring (Calculation, a `cong`) it tests on that theorem. One without a handler is applied itself.
    One that is not declared at a view or a nested concept instance because the matched premises are all deleted is left out of
    the host's note, as one beside is (3.4, 3.5).
  - Deletions inside: with a handler, the theorem at hand; where it still states the copy, the deletion is handed on as one beside
    is (4.6); after a statement change, the theorem at hand alone. Without a handler (`cases del`), the attribute itself on the theorem at hand.
    What each writing of a deletion removes: the plan's rule 5, the table.
  - Reading: the mark's parser checks the names and applies each inner attribute once to a dummy theorem; what it reads stays in the
    mark's tokens. Arguments read into tokens (facts, typed terms) go with the copy (4.6); text that an attribute keeps and reads
    itself (`where x = "t"`, `of "t"`, `of_concept "P"`) is read where it is applied. At theory level the mark's list is taken from
    the sources that Isabelle's own application closed (3.7). The lemma at the concept's own variable gets no inner attribute (3.9).
  - After a rule attribute the tags and the name hint are what Isabelle's inference leaves (none); the named theorem gets its hint
    and the tag `concept_imported` where it is bound. A result `True` is bound as it is.
  - Views and nested concept instances: the note for the host carries the copy as made, the inner list in that form without the
    attributes left out there (above), and whether its command states the fact. At every place, however many steps the lemma came by, first
    the copy, then the inner attributes. One note per theorem per command.
  - A failure of an inner attribute at a copy is followed by the line of 13.1, as every step at a copy is.
  - What the user bears: section 15 item 58; the costs: item 59.
- 没有 handler 的声明（`cases`、`induct` 等）与 theory 层写的标记并排写时不带到副本上：钩子看到的 attribute 还没有求值，
  `symmetric`、`OF` 这类已经作用在存下的定理上，在各处再挂一次就作用两次。要带它们，写进标记的参数，或在块里写 `declare (in C) foo [concept_export, induct …]`（第 15 节第 28 项）。
- instance context 里的 lemma 标 `[concept_export]` 没有效果。nested concept instance 自己的 fact 不随所在的 concept 带。

### 3.3 concept 的 notes
- 每个 concept 一组 notes，记着导入它时要搬的规则，相当于 stock locale 的 `notes`。它只为导入而设，别处不读它。
- note 只有三条来路：
  - concept 自己的规则，有四种：
    - 经 concept 的 target 存下（块里、`context C`、`lemma (in C)`、那里的 `lemmas` 与 `declare`）、定理 global form 第一条前提是这个 concept 的谓词的 fact，
      它带有 handler 的声明、标了 `[concept_export]` 或有名字（a theorem with the tag `forward_format`: the item on the tag below）；
    - 带 attribute 或有名字的 header `assumes`；
    - header note（3.6）；
    - theory 层写的、形状合适或已经是 note 的规则（3.7）；块里照原样存下、第一条前提给不出 note 的 fact 照它办（见下）。
  - view 处做出的副本（3.4）。
  - 是 import site 的 nested concept instance 处做出的副本（3.5）。
- note 按一般形式第一条前提的 concept 归档。例：group 的块里写 `declare monoid.r_one [simp del]`，记在 monoid 名下。
- A lemma that carries zone A's attribute `no_concept_axiom` (the owner 2027-01-02, relayed by A2; not built) is stored without the block's
  premise, proved from its own premises. For the import it is a fact without `C ?S` in front, read by the rest of this section
  and 3.7 as it stands: with an instance fact (`concept (…)`) or no concept premise first it is no note, and no site gets a copy
  of it, nor the concept's own structure variable (3.9), nor `use_concept`; a `[concept_export]` beside the attribute then does
  nothing. With `D ?x` first (`D` not the base concept) it is a note of D, as 3.3 files any fact (`comm_group 𝒮 ⟹ …` stored
  from the block of group; zone A's review, `concept_A2_export_premise_2027-01-02/plan_review_2/REVIEW_2.md`, R5). Example, measured on a theory-level twin stored in the block (`concept_E_import/export_premise_20270102/out/e1.res`, S4):
  `lemmas (in mon7) sm1 [simp] = sm0` with `sm0: ⟦concept (mon7.sub ?S ?H); ?x ∈ ?H⟧ ⟹ …` adds no note of mon7.
  【待定：told to the owner with the library's figures; he accepts it or asks for a remedy】
- A theorem with the tag `forward_format` (design B, section 10) has its concept premises behind its major premises, so its first
  premise is no concept premise. Its note has a concept premise in front again, the tag kept, and the rest of this section and of
  3.7 applies to that form.
  - What leaves a block with the block's premise (a result, an assumption of the header, a fact whose hypothesis is the block's
    assumption): the note has the block's premise `C ?S` in front, and is a note of C, as the lemma without the attribute is.
    - Example, in the block of mon: `lemma fH2 [consumes 1, case_names sq, forward_format]: "hm T ⟹ x ∈ car ⟹ (op x x ∈
      mon.car (hm.M T) ⟹ P) ⟹ P"` is stored as `⟦?x ∈ mon.car ?S; mon ?S; hm ?T; … ⟹ ?P⟧ ⟹ ?P`, and its note is
      `⟦mon ?S; ?x ∈ mon.car ?S; hm ?T; … ⟹ ?P⟧ ⟹ ?P`. Without the attribute it is stored and noted as
      `⟦mon ?S; hm ?T; ?x ∈ mon.car ?S; … ⟹ ?P⟧ ⟹ ?P`.
  - A fact stored as it is: "第一条前提" reads "first concept premise", and the note has that premise in front.
    - A theorem of the theory `⟦?x ∈ mon.car ?S; mon ?S; hm ?T; … ⟹ ?P⟧ ⟹ ?P` with the tag, declared in a block, is a note of
      mon in the form above, whether it was written with `mon S` or with `x ∈ mon.car S` in front: the attribute makes one
      theorem of the two. Without the tag the first writing is a note and the second is none.
  - So the tag takes no note away: a theorem with it has the notes of the same theorem with its first concept premise written
    in front.
  - Decided by a Fable agent, 2027-01-02, at the owner's word that this is for an agent to decide
    (`concept_E_import/forward_format_copies_20261231/decision_note/decision_fable.md`; its alternatives there).
  - The block's premise, where it is stored, is the first concept premise of what the package exports, so both items are one
    reading.
- 块里照原样存下的 fact（`declare (in C) foo […]`、`lemmas (in C)`、块里的 `unbundle` 交来的不带假设的 fact），第一条前提给不出 note 时（不是 concept 前提、是 `concept ?x`、或不在变量上），照 theory 层写的规则办（3.7）：
  添加、删除、`[concept_export]` 记的 note 都与同一条声明写在 theory 层时相同。
  - 例：theory 层的 `T: x ∈ g9.carrier G ⟹ g9 G ⟹ …`。`declare (in g9) T [simp]` 记成 g9 的一条 note，concept 前提挪到最前；`declare (in g9) T [simp del, simp]` 先记删除 note、再记一条 note，各处的副本最后仍是 simp 规则。
  - 理由：块把这种 fact 的声明直接作用在 theory 上，与 theory 层写同一条声明效果相同。notes 里记的不同，各处的副本就与一般形式对不上，也不出声：块里删了再加，theory 里规则回来了，副本一直删着。
  - 所以同一条声明写在块里，到的副本不比写在 theory 层少。第一条前提是 `D ?x`（`D` 不是 base concept）的照旧原样记成 D 的 note，不问形状。
  - 与 theory 层只差一处：与 `[concept_export]` 一起写的、没有 handler 的声明也带到有名字的副本上，与块里别的 note 一样（3.2）；块这次存下的 fact 带的 attribute 已经求过值。
- base concept `concept` 没有 note：global form 第一条前提是 `concept ?x` 的 fact 不记成 note，后面有没有别的 concept 前提都一样（理由在 3.7 的"不记成 note 的"）。
  - 这只出现在块里照原样存下的 fact 上：`declare (in C) foo [simp]`、`lemmas (in C)`、块里的 `unbundle` 交来的不带假设的 fact 照原样存，`foo` 是 theory 层的 `concept ?M ⟹ P ?M` 时，第一条前提就是 `concept ?M`。
    块里证出的 lemma 的 global form 以 `C ?S` 开头，仍是 C 的 note（with the tag `forward_format`, `C ?S` stands behind the
    major premises and the lemma is a note of C all the same: the item on the tag above）。
  - 声明照旧在 theory 里生效，只是各 import site 没有它的副本，与这条规则写在 theory 层时一样。
  - 后面跟着别的 concept 前提的（`concept ?x ⟹ group ?y ⟹ …`）不改记到后面那个 concept 名下：它有两条 concept 前提，照 theory 层写的规则办也不是 note（3.7）。要它在 group 的实例上有副本，把它写在 group 的块里。
- 每条 note 的第一条 concept 前提都是它所属的 concept 的谓词。
- 不进任何 concept 的 notes：`concept_instance` 绑的 fact、instance context 里的 lemma、global concept instance 处做出的副本、块在自己的结构变量上做出的副本（3.9）。
- item rule 是声明 concept 时系统登记的 concept intro rule，不是 note，导入不复制它。

### 3.4 view 处的副本进 notes
- view `q`（projection `C.q`）处做出的副本，不论在 view 处通没通过判据，都记进 C 的 notes；判据只管这条 note 在 view 处声明不声明。
  平凡的与空的副本（第 5 节）不记：它的陈述到了哪个实例上都还是平凡的。nested concept instance 处（3.5）同样。
  被匹配的前提全被删掉、因而在这一处不挂的 `elim`、`dest`、`intro` 声明（第 5 节），也不随这条 note 带走：前提已经删掉，到了哪个实例上都一样不该挂。
- Two exceptions to "recorded whether or not the criterion passed":
  - a declaration that the two tests of section 5 withhold at the view goes along with the note only where the tests,
    asked with the structure variable of C left out, do not withhold it; otherwise it stays at the view (the rule and its reasons: 3.5).
    A declaration that stayed is not in the note; where the copy has no other declaration that goes along, there is no note of it,
    and the import sites of C have neither the copy nor its name;
  - a declaration that is not declared because the place has its own copy
    (section 5, step 2 of the order of the judgement) is not passed on either.
- 这条 note 存的声明的 source，参数里的值是随它的规则换过写法的那一份（4.6），定理参数取进 notes 的形式（3.5）；nested concept instance 处（3.5）同样。
  实例读这条 note 时再换一次，两步自然接上。
- 例：order 的 `le_refl [simp]`（结论 `le ?O x x`）在 ordered_group 的 view `ord` 上是 `le (ordered_group.ord ?S) x x`，原规则对得上，view 处不声明，但记进 ordered_group 的 notes。
  实例 `N`（`ord.le = myle`）导入 ordered_group 时读到这条 note，做出 `myle x x`，在 `N` 处通过判据并声明。
- 例：ring 的加法 view `add` 是交换群，monoid 的 `r_one [simp]` 在 view 上的副本是 `ring ?S ⟹ x ∈ carrier ?S ⟹ plus ?S x (zero ?S) = x`；
  自己类型上的 ring 实例 `M`（`plus = myadd`、`zero = myzero`）导入 ring 时由它得到 `myadd x myzero = x`。

### 3.5 nested concept instance 处的副本进 notes
- `C.x` 是 import site 时，它的副本可以随 C 带走，成为 C 的 notes。不是 import site 就没有这一步。
- 进 notes 的是挂了声明的副本、只因看不出结构而没挂的副本（第 5 节）和标了 `[concept_export]` 的副本。
  只因 3.2 的判法得了名字不够。没有通过判据的声明不带走；未标记的 `[concept_intro]` 在这里也不带走（4.3）。
  - 这与 view 处不同。实例可以给 view 的 field 新的值（`ord.le = myle`），view 处没变的规则到了实例上会变，不记就丢。
  - nested concept instance 的 field 是照 ambient structure 的 field 与参数定的：在它那里没变的规则到了所在 concept 的实例上，
    被匹配的部分要么落在 ambient structure 的 field 上（`inv ?G x`），这个实例上直接做的那一条就管它；要么仍写着 nested concept instance 的项，原规则照样对得上。
  - 都记的话，每个实例上会多出带着 `concept (…)` 前提的重复规则，`blast` 会去试它。
  - A fourth kind goes into the notes beside these three: a copy with a withheld declaration that goes on.
    A declaration that the two tests of section 5 withhold goes to the host with the note, as the declaration it is,
    exactly where the two tests, asked with the structure variable of the host left out (section 5), do not withhold it;
    otherwise it stays at its site. This holds at a nested concept instance and at a view (3.4) alike.
    Each import site of the host puts its own structure term for that variable and judges its copy anew.
    - It goes on: the unit group of a monoid (`concept_instance (in monoid) units: group where carrier = "Units 𝒮" …`), an instance without parameters
      whose concept has the host among its ancestors. Its cancellation rule `concept (monoid.units ?S) ⟹ … ⟹ (x ⊗⇘?S⇙ y = x ⊗⇘?S⇙ z) = (y = z)`
      is withheld there (the direction check, `?S := group.monoid ?G`); at a global monoid the copy is written in that monoid's constants,
      and it is declared and named.
    - It stays: closure at `group.sub`, where `?H` is as open once the host's variable has a structure.
      No import site of a host puts anything for another variable (6.4 resolves the first premise of the note only),
      so a later judgement could only repeat the verdict of the first site, or miss it where the check has no rule and no pattern names the place:
      a rule `P ?H 𝟭⇘?G⇙` about the bare parameter would be declared at ring's view `add`, which writes the unit as ring's own `zero`.
    - A pattern with several variables named `?var_…` or `?bare_var_…`: the declaration goes on where one of them got the host's variable
      and nothing else withholds. At a site of the host that puts a structure there the pattern no longer fits, so the copy is declared,
      also where another of these variables had got a parameter; an author who means the parameter alone writes `_` for the structure.
    - What a pattern without such a variable withholds always stays: it is never lifted (section 5).
    - A declaration that is not declared because the place has its own copy (section 5, step 2 of the order) is not passed on.
    - Nothing is carried on a note: no verdict and no kind of withholding.
    - This keeps back what a later site would declare wrongly; it does not promise that some site declares what goes on.
      Where a match leaves a parameter open none does, and the note is then as for a declaration that only shows no structure.
    - For what stayed, the import sites of the host have neither the copy nor its name
      (where the copy has no other declaration that goes along and no `[concept_export]`): a name alone makes no note.
      To use it: `r[of_concept "…"]` or `use_concept`.
- 进 notes 的形式在开头加上 C 的谓词前提。规则上存着的 `consumes` 加一。
  Example: the nested concept instance `group.cut` has the carrier `K ∩ carrier` and takes the product and the rest from the ambient structure,
  all unfolded as declared.
  Declared there: `concept (group.cut ?G ?K) ⟹ x ∈ ?K ∩ carrier ?G ⟹ y ∈ ?K ∩ carrier ?G ⟹ x ⊗⇘?G⇙ y ∈ ?K ∩ carrier ?G`.
  Among group's notes: `group ?G ⟹ concept (group.cut ?G ?K) ⟹ x ∈ ?K ∩ carrier ?G ⟹ y ∈ ?K ∩ carrier ?G ⟹ x ⊗⇘?G⇙ y ∈ ?K ∩ carrier ?G`.
  At `group.sub`, whose carrier is the bare parameter `H`, the copy `… ⟹ x ⊗⇘?G⇙ y ∈ ?H` of this rule is withheld (section 5) and stays there:
  it is not among group's notes.
- 这种 note 带一个标记 `through_body`，意思是"这条规则经过了一个 nested concept instance"；由它经 view 再做出的 note 继承这个标记。
- 带这个标记的 note 不再导入到任何 nested concept instance 上。这保证保持最新停得下来。"子群的子群"上的规则要用时写 `use_concept`。
- Example: `int.group`, importing group, reads the note above and fills its first premise with `group int.group`:
  `concept (group.cut int.group ?K) ⟹ x ∈ ?K ⟹ y ∈ ?K ⟹ x + y ∈ ?K` (`?K ∩ UNIV` becomes `?K` by the fixed rules of 6.6).
  This does not make `group.cut int.group ?K` an import site. The copy is made, but its declaration is withheld:
  on `x + y ∈ ?K` the pattern test fires (section 5).
  In a proof, for a particular `K`: `use_concept`.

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
- 看哪些声明：与块里的 fact 一样，规则带的每个有 handler 的声明都算：`simp`、`iff`、`intro`、`elim`、`dest`、extended cong 的 `cong`、`[concept_intro]`、`trans`、`sym`。
  `[concept_export]` 也算：它只要形状的前两条；与标记一起写的、有 handler 的添加也不问第三条，也不按"重复"跳过（3.2）。
- 形状，三条都满足才记成 note：
  - 规则恰有一条 concept 前提，它是 `C ?x`，`?x` 是 schematic 变量，`C` 不是 base concept `concept`。
  - 这条前提在哪个位置都行：记 note 时把它挪到最前。A stored `consumes` that does not reach this premise gains one, from 0 too;
    one that reaches it stays. A stored `consumes 0` and no stored count are the same: no premise of the rule's own is consumed.
    理由：classical reasoner 拿第一条前提当主前提，theory 层的 elim、dest 规则合理的写法是 `x ∈ Units G ⟹ group G ⟹ …`。
    The rule as written finds the names of its copies: the lookup by a rule (Sledgehammer's trigger, the semantic search) reads
    it as its note has it, the premise moved to the front (7.3; `contrib/concept` 0be96bc).
  - `?x` 出现在这种声明的工具拿去匹配的那一部分里，就是它的 handler 比的那一部分（第 5 节）：
    `simp`、`iff` 是 simplifier 由它做出的规则的左边，`intro` 是结论，`elim`、`dest` 是主前提，extended cong 的 `cong` 是左边，`[concept_intro]` 是结论的 selector-normalized form（4.3），
    `trans` 是它自己的头两条前提，`sym` 是它自己的第一条前提。
- 已经是 note 的规则不问形状的前两条：规则的第一条前提是 `C ?x`（`C` 不是 base concept）、命题与 C 自己的一条 note 相同时，theory 层给它的添加与 `[concept_export]` 照原样记成 C 的一条 note，前提不挪。
  第三条与"重复"照常。
  A rule with the tag `forward_format` is compared, and recorded, as its note has it: its first concept premise in front (3.3).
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
- 删除：有 handler 的声明的删除（`[simp del]`、`[rule del]`、`[iff del]`、extended cong 的删除、`[concept_intro del]`、`[trans del]`、`[sym del]`）记成删除 note，照第 4 节的"删除"跟到各处的副本。
  写在 theory 层的与写在块里的（包括 `declare (in C) …`）用同一个办法找 note。
  - 找哪些 note：concept 自己的 notes（块的、header 的、theory 层的）里工具认得出是这条规则的，每个命题各取最近记下的那条，各记一条删除 note；不先判形状。
  - 块里的删除，被删的 fact 是块这次记下的 note 时，它自己的命题不另找：这次记下的那条 note 带着这条删除，它就是这个命题的删除 note。
    别的命题的删除 note 排在它前面，所以同一条命令里写在删除后面的添加（`[simp del, simp]`）在各处最后生效，与 theory 里一致（`trans`、`sym` 另见 4.4）。
  - 被删的 fact 不是块这次记下的 note 时（块里照原样存下、第一条前提给不出 note 的，3.3），整条照 theory 层办：删除照上面找 note，同一条命令里写在它后面的添加照形状与"重复"另记一条 note，排在删除 note 之后。
  - 比法照工具自己的：simp 比 simplifier 由它做出的 rewrite rule，`rule del`、`trans del`、`sym del` 比规则本身，`iff del` 两样都比；变量名不同就是另一条规则。
    被删的规则按它记成 note 时的样子比：concept 前提挪到最前（形状的第二条）；下面的"重复"也这样比。
    A rule with the tag `forward_format`: its first concept premise in front (3.3).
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
    Beside them it hands the sources as Isabelle's own application at the store closed them (the patch makes the global facts'
    sources assignable around `Attrib.global_notes` and closes them afterwards, as `Element.activate_i` does).
    The list of `concept_export` (3.2) is taken from these; every other source from the facts as written, unread (4.6).
  - 块里照原样存下、第一条前提给不出 note 的 fact 不经过这个钩子：块把它交给同一段处理（3.3），一条 fact 只在一处记 note。
  - 每条记 note 的命令把各 import site 与它们 lookup chain 上的 notes 扫一遍，时间随 import site 的数目增长（第 15 节第 21 项）。
- theory 层的 `[concept_intro]` 规则：
  - 它照旧登记进 intro table，intro table 的补全照管它（B 区文件）；
  - 形状合适或已经是 note 的另记成 note，因此 `use_concept` 对这种规则也有用，不论它写在哪里；
  - 在 import site 上，只有标了 `[concept_export]` 的 note 才带着 `[concept_intro]` 登记（3.2、4.3）。view 仍把规则传给所在的 concept（3.4）。
- theory 层写的 `[concept_export]` 照 3.2 记在 note 上。

### 3.8 notation
- A nested concept instance, with or without parameters, writes only its name into its host's notation table and brings no symbol
  of its concept; import touches no notation table. 【以 D 区文件为准】（design D, MLML f28acefb; the owner 2026-12-29）

### 3.9 块在 concept 自己的结构变量上导入
- 是什么：concept 自己的 notes（块里存下的、header 假设、theory 层写的形状合适的规则，3.7）里的规则，在 concept 自己的结构变量上再声明一份用 concept 的等式
  （由 projection 的定义式读出的等式、`where` 映射的 field 的等式）改写过的副本，
  给没有入口先化规则的工具用。
- 例：`ghom` 这样的 concept 的块里写的 `[intro]` 规则提到 `group.monoid (GA h)`，用户的目标经 simp 成了 `MA (monoid_hom h)`；
  classical reasoner 不化简规则，没有这份副本时 `auto` 用原规则不声不响地失败。
- 种类：`intro`、`elim`、`dest`、`iff` 的 classical 一半、extended cong 的 `cong`、`trans`、`sym`。
  `simp` 与 `[concept_intro]` 在这里什么都不做：simp 规则进 simpset 之前已先化成下层的写法（类型层文件），intro table 由补全管（B 区文件）。
- 只在规则里有 concept 的等式改得动的地方时做，先用一道不改写的检查挑出这种 note；实例的等式、selector 在实例上的值不引起这一步。
- 做法：
  - 它不是一种 import site，而是记完 note 之后的一步，只看这条命令刚记下的 concept 自己的 notes；所以只在记下 note 的那条命令里花时间。
    块里存下的 fact、concept 声明时的 header 假设、theory 层写的规则（3.7）记完 note 之后都做这一步；theory 层的删除因此也删到这些副本。
  - 每个 concept 准备一次 `C ?S ⟹ C ?S`，用做副本的那一个函数（6.1）做副本，各 handler 的 `needed` 照常判。
    Neither of the two tests of section 5 is asked there: such a copy is the author's own declaration in the other writing of the same structure.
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
    - 一般形式（第 5 节）、做好的副本、这条声明在 note 里的 source；
    - 判据"对到的是不是这一处的结构"那一步要的三样：这一处的变量还固定着的副本、填进去的那个 fact 的 structure term、问一条 concept fact 在这一处证不证得出的函数。
  - `declare`：怎样把这条声明挂到副本上。theory、开着的块的每一层、证明上下文各做一次，不显示位置（上下文设成不可见，3.2）。
    添加的 source，参数里的值已随副本换过写法；删除的照原文（4.6）。
    默认是把 attribute 本身挂在副本上，与 stock 的 locale 重放一样；删除也走它，挂的是带 `del` 的 attribute。
    For an inner declaration (3.2) `declare` gets the theorem at hand, what the attributes before it in the list left.
- 登记时还注明：
  - 工具拿规则的哪一部分去匹配：theory 层的钩子（3.7）只为那一部分含结构变量的声明记 note。
  - 工具由一条定理做出哪些规则，每条规则的前提、匹配时定下来的项：第 5 节的两项检查（the direction check and the pattern test）与"看得出结构"的两条照它判。写成没有规则时，这几条对它的声明总算满足；
    内置的只有 `[concept_intro]`（匹配定不下来的变量由 reasoner 自己处理，B 区文件 8.1）与只管删除的 `rule`。
  - 工具凭哪些命题认一条规则：删除凭它找 note（3.7 的"删除"），规则按记成 note 时的样子（concept 前提在最前）。`simp` 是 simplifier 由它做出的 rewrite rule；`iff` 是这些加规则本身；`[concept_intro]` 是规则本身、变量名不计；别的是规则本身。
  - The tools to which the attribute declares, and from which its deletion takes a rule (`tools`): `simp` has simp; `intro`, `elim`, `dest` and `rule` have the
    classical rules; `iff` has both; `trans`, `sym`, `cong` and `concept_intro` have one each; a handler of another package names its own.
    Only a deletion that meets a withheld declaration reads it (7.5).
  - 在 concept 自己的结构变量上（3.9）做什么：什么都不做、做自己、或交给另一个 handler。每个 handler 登记时都写明这一项；别的包的 handler 写"做自己"，与它在别的 import site 上一样。
  - 可以注明"攒一批"：它的添加不逐条做，在下一条删除之前与调用结束时一次交给 `declare`。
  - 可以注明它在 import site 上不声明（`at_sites = false`）：那里只有标了 `[concept_export]` 的 note 带着它的声明（4.3）；内置的只有 `[concept_intro]` 注明。
  - 可以注明它的删除只交给这一处挂过它的添加的键（4.6）；内置的只有 `[concept_intro]` 注明。
- 只关心"工具拿规则的哪一部分去匹配"的包，用现成的 `needed` 与默认的 `declare` 即可。
- 每对"note 与 import site"至多做一次副本，几个 handler 共用。先做副本，才对它判 `needed`；标记、起名和记 note 的规则见第 3 节。

### 4.2 声明的先后
- 一次调用里：
  - note 照记下的先后处理：lookup chain 上从根到叶，同一个 concept 的 notes 里先记下的在前。各条声明（添加与删除）照这个先后逐条生效，与 stock 的 locale 重放 notes 一样。
  - 副本全部从调用开始时的 theory 做出，做完之后才声明。
  - 例：group 里先有 `foo [intro]`，后来写了 `declare foo [rule del]`；之后新建的 `int.group` 上先声明 foo 的副本、再把它删掉，结果与 group 里一致。
  - 不做"添加碰上后面的删除就两条都不做"的抵消：删除之后工具里留下的与从没加过不一定相同。
  - 攒一批的 handler 排在同一段里别的声明之后。
- 几次调用之间是到达的先后：旧 import site 照规则到来的先后声明，以后才建的 import site 在一次调用里从根到叶声明。
  所以同一组规则在两处被试的先后可以不同；一处最后有哪些声明不受影响。副本被试的先后不作保证。
  例外：`trans`、`sym` 的添加挂上时对着当时 Calculation 里的规则判一次（4.4），同一个关系最后挂着哪几条随到达的先后变（第 15 节第 41 项）。
  A second exception: an inner attribute that reads the context (`simplified` without rules reads the simpset; text in `where`, `of`,
  `of_concept "P"` reads the syntax and the concept facts) is applied in the theory as it is when the place takes the note, after the
  steps of the same call before it; it can give another theorem at an old instance than at one declared later (section 15 item 58).
  Within a call the inner list of a note runs after the declarations before it, so "副本全部从调用开始时的 theory 做出" holds for the
  copy, not for the theorem at hand.
- At a copy the declarations beside come before the inner ones, each group in its order of writing.

### 4.3 `[concept_intro]` 的 handler
- 在 import site 上不因 `[concept_intro]` 本身登记副本。theory 层的补全由 B 区做：concept 的等式可接任意多步，至多经过一个实例（B 32.3）。
  更深的组合只在用户要时做：证明里用 `use_concept`，单条规则用 `declare r[of_concept "…", concept_intro]`，或在规则上标 `[concept_export]`。
- A marked note's `[concept_intro]` copy is registered through `declare` at the site as written, also where a concept premise has a
  variable that neither the conclusion nor a condition has (section 15 item 13 and the cost of such an entry).
- `use_concept` 在证明上下文里登记。未标记的规则按第 5 节判，比较的是结论的 selector-normalized form；结论不是 concept fact 时比原结论。
  例如一般形式的结论 `tq (wrap ?S)` 化为 `tq (norm ?S)`，就已能匹配 `tq (norm (tpp 5))`，无须再登记一条。
- 这个 handler 攒一批。An inner `concept_intro` (3.2) is registered one at a time, once per copy, not gathered with the call's batch;
  additions waiting in the batch are handed over before an inner list with a deletion.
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

### 4.4 其余九个
- `simp`、`iff`、`intro`、`elim`、`dest`：判法照第 5 节；`declare` 是默认的。
- `rule`：只管 `[rule del]`；`intro`、`elim`、`dest` 的删除经它。
- 在 concept 自己的结构变量上：`simp` 什么都不做；`intro`、`elim`、`dest`、`rule`、`trans`、`sym` 做自己；`iff` 交给它的 classical 一半。
- Calculation 的 `trans`、`sym`：
  - `needed` 照第 5 节，比的部分是 `trans` 规则自己的头两条前提（`also` 拿计算与新的 fact 去填的那两条；关系的陈述写在最前时，也是 extended cong 读的两条）、
    `sym` 规则自己的第一条前提（`symmetric` 拿 fact 去填的那一条）；结论不比，它由 `also`、`symmetric` 给出（第 15 节第 40 项）。
    工具凭规则本身认规则（两个 net 都按 `Thm.eq_thm_prop` 比）。
  - `declare` 是 attribute 本身，但 Calculation 已有能推出这条副本的规则时，这次添加什么都不加，不出声。
    - 能推出：在声明挂上的那个上下文里，Calculation 有一条规则，由副本的那一部分给出副本的结论，此外没有别的前提；拿那条规则对副本单向匹配，连类型。
    - 与副本命题相同的规则不算：工具对它是替换（`Item_Net.update`），所以再声明一次的 note 的副本照 stock 那样重新排到最前（Orderings.thy 913–914）。
    - HOL 的 `back_subst`、`forw_subst` 经 `Pattern.match` 的一阶退路能推出在最后一个参数上代换的写法（`R … y ⟹ y = z ⟹ R … z` 与 `x = y ⟹ R … y ⟹ R … x`）；
      在第一个参数上代换的（`x = y ⟹ R y z ⟹ R x z`）推不出，照挂。两种都无害：`also` 由 stock 的规则得到同样的结果，extended cong 不读混着两个关系的规则。
    - 这一步在挂上的地方判，不在 `needed` 里判：theory、开着的块的每一层、证明各判一次，对着那个上下文当时的规则。
      所以一次调用里先挂的副本会让后面的被它推出；不带条件的与带条件的两条，不论先后，最后不带条件的在前。
    - 标了 `[concept_export]` 的 note 的副本也这样判（3.2）。副本照样做、照样存下、照样起名、照样传给所在的 concept，只是这条声明不挂。
    - 依据：判法照 locale 的 `redundant_ident`（单向匹配、加的时候判、不出声、不收回，locale.ML 666–678）；不出声地不挂照 extended cong 的 `cong` 被拒收（3.2）。
      要这一步，是因为挂上的重复规则会坏 stock 的工具：`(x::nat) = y ⟹ y = z ⟹ x ∈ A ⟹ x = z` 在前时 `also` 多出条件 `a ∈ A`；
      `(x::nat) = y ⟹ y = x` 挂成 `[sym]` 时，`symmetric` 在这个类型的每条等式上报 `symmetric: multiple unifiers`。
  - 删除照 4.6，比法是规则本身（3.7）；不注明"删除只交给这一处挂过它的添加的键"（4.1，第 15 节第 39 项）。`[sym del]` 同时经 `rule del` 删掉这条副本的 Pure 规则声明。
  - 同一条命令里先删后加（`[trans del, trans]`）时，各处轮流先删、再加：一处带条件的副本再加时，另一处不带条件、还挂着的副本已能推出它，它不再回来（第 15 节第 41 项）。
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
- 带下标前提的 cong 规则：下标前提是规则里让结构或它的一个 field 或 view 这个参数也能变的那条前提，如 `?S = ?G'`、`xc.carrier ?S = ?A'`。
  这种规则的副本取下面三种样子里第一种读得成 extended cong 规则的；三种都读不成时取第一种，它不导入。
  - （一）照每条规则一样填完、改写，前提照一般形式留着。
  - （二）把下标前提换成等式：前提 `a = ?X` 让参数 `a` 变、`a` 由 import site 填成时，`?X` 取成 `a` 把其中 import site 的变量换了名字的样子，
    这条前提换成每个被换的变量一条等式（`k = k'`，新名字是原名加一撇）。改写之后，新变量在别处都不再出现的等式消掉。
    - 例：parameterized 的 global concept instance `xw k j`（`carrier = "{j}"`、`op = "opw k"`）上，
      `?S = ?G' ⟹ ueqx x x' ⟹ ueqx y y' ⟹ ueqx (op ?S x y) (op ?G' x' y')` 的副本是 `k = k' ⟹ ueqx x x' ⟹ ueqx y y' ⟹ ueqx (opw k x y) (opw k' x' y')`。
  - （三）把（二）的等式全用自反消掉：改写把参数放进了复合的参数里时（如 `op = "opw (Suc k)"`），下标在这条副本里不再化简。
  - 先后的理由：（一）带着一般形式的全部前提；（二）在（三）前，因为只代入会让参数在这条规则里不再化简，是一处功能上的损失。
  - 【待定】库里怎样写这条前提。extended cong 只把"左边的一个参数与右边同一位置上的变量"之间的前提读成那个参数的改写；
    读得成的两种写法是前提写在整个参数上（`group.monoid S = M'`），或在声明这个 field 或 view 的 concept 的块里写（`G = G'`）。

### 4.5 不导入的 cong 规则
- 普通的 `[cong]`（不带关系）：simplifier 里一个运算只有一条普通 cong 规则，后登记的顶掉先前的。group 里关于 `mult` 的一条导入到 `int.group` 上就会顶掉 `+` 原有的。
- `[cong entailment]` 规则与自反定理：不导入。

### 4.6 参数里的值、删除
- 参数里的值：挂到副本上的每条声明（经不经 handler），source 参数里的项、类型与定理都随副本换成这一处的写法；删除除外（见下）。
  - 项与类型（类型写成 `Logic.mk_type`）在填之前作为 `TERM` 前提放在规则前面，与 note 落在的那个项一样（8.6），所以与规则一起被实例化，规则的变量与它们共用。
    之后单独改写一遍：以填好的规则的前提为前提、以这些项为结论的定理，经做副本的同一个 `rewrite`；所以参数在规则的前提下改写，与副本的结论一样。
    副本自己那一遍看不到它们。它们与副本一起改名（一次 `Drule.zero_var_indexes_list`），没有要带的项时每一步与以前相同。
  - 定理参数换成它在这一处的副本：由做副本的那一个函数（6.1）现做，用这条 note 那一组的 fact 填它的第一条 concept 前提，不去取存着的；
    取与规则相同的形式（这一处声明的取副本本身，给所在 concept 的 note 取进 notes 的形式，3.5；view 处与全局实例处两者相同，
    except for a theorem with the tag `forward_format`, whose copy has q behind its major premises and whose host's note has it in
    front, 6.4）。
    那个 fact 填不上它的 concept 前提、或它没有 concept 前提时，照原样。填法就是 xOF 的（10.1）。
  - 块里的 note 与 header 假设的值与规则分开 export，编号不同；concept 的包在存下之前把它们的值统一成 index 0 的变量（照 `Expression.prep_goal`，A 区文件），这里才带得上。
  - 带不上的：没读过就交到钩子的 source（theory 层的陈述、`definition`、包的 notes；它们每次挂时重读参数，与以前一样；the list inside `concept_export` excepted, 3.7）；ML 做的 attribute 自己造的项；
    这一遍单独失败时（步数上限，或项落在自己的结果里）参数照实例化后的样子留着；带下标前提的 cong 规则取第二、三种样子时，参数仍照第一种样子填、改写（4.4）。
    代价在第 15 节第 48 至 56 项。
  - 证明里（`use_concept`、`import_facts`）与 3.9 的那一步在证明的上下文里挂，参数同样换；`of_concept`、xOF 没有 source。
- 删除：一条声明是删除（第一个参数是 `del`）时参数不换，source 照原文交出、照原文存（按声明的种类判，不按 attribute 的名字；没有一个内置的删除读参数）；
  不做副本、不跑判断，在每个 import site 把这条规则存着的副本交给它的 `declare`；这一处没有存着的副本时不挂。
  存着的副本按删除那条 note 自己的键找（import site、structure term、原规则的命题），这次调用里前面刚声明的也在内。
  `[concept_intro del]` 只在这一处、这个键下给这条规则挂过 `[concept_intro]` 时才交给 `declare`；存着的副本只是为别的声明（如 `simp`）留的时不挂。
  所以在 import site 上它只到标了 `[concept_export]` 且实际登记过 `[concept_intro]` 的副本；补全给出的规则由 B 区随原规则的删除收回，用户自己写的同一命题的规则留着。
- Where the site has withheld a declaration of the rule, the deletion changes the list of its template rule (7.5).
- 删除要跟到所在 concept 的 notes：在副本会进 notes 的 import site（view 处、nested concept instance 处），这一处在删除那条 note 自己的键下做出过 note 时，
  删除也记一条 note（定理就是那条 note 的定理，不做副本；原规则、落在的项、标记与那条 note 相同），照保持最新一层层传下去。
  - 例：group 里写 `declare foo [rule del]` 之后，ring 经 `ring.add` 做出的那条 note 也带上这条删除，`int.ring` 上已有的副本被删掉，以后的 import site 也不再挂它。

### 4.7 后登记的 handler
- 后登记的 handler 不补已经处理过的"note 与 import site"，所以 handler 要登记在定义那个 attribute 的 theory 里，赶在任何 concept 用它之前。
- 同名再登记时后来的取代先前的；合并 theory 时留排在前面的 parent 的。

## 5. 判据：什么叫"不导入就无法生效"

- 逐个声明判：一条 lemma 带 `[simp, intro]` 时两种声明各判各的，副本只拿到通过的那几种。一种都不通过也可能起名（3.2）或记成 note（3.4、3.5）。
  每种声明的判法是它的 handler 的 `needed`；下面是 concept 自己登记的那几种的判法（extended cong 的在 4.4）。
- 经 view 或 nested concept instance 做出的 note，未标记时还要排除原规则的重述。这个检查既管挂声明，也管这条副本能否让整个 fact 得到名字（3.2）。
  把副本所在处的变量固定，拿原规则去掉第一条 concept 前提后留下的整条陈述作单向匹配，前提与结论用同一个代换。
  若匹配给原规则的结构变量定了值，还要它的 concept 在这个值上成立。只有这些都满足，才算重述。
  - 原规则没有别的 concept 前提时，副本去掉所有 concept 前提再比。有别的时，只去掉导入处加在开头的 concept fact 和经 nested concept instance 带来的那条实例前提（若有）。
    位置按做副本时加的前提与 note 的来路认，不从化简后剩余的条数倒推。普通条件不能这样去掉。
  - 例：环的加法与乘法取自两个结构，共用的 carrier 在用户的 simp 里仍有两种写法。即使结论一样，额外的 concept 前提只要在两边分别要求这两种写法，就不是重述。
    这条检查不改 3.2 里与一般形式比的那一步。
- 拿这条 note 的一般形式（structure term 是变量的那一条；view 处做出的 note 就是存着的那条 note）去对做完的副本，只对下面说的那一部分：
  副本的那一部分不是一般形式那一部分的实例（单向匹配，连类型）时，原规则在这一处用不了，需要副本。
  (For a note made at a view or a nested concept instance the rule taken is that of "Which rule stands as the general form" below.)
- 不用"不相等"来判：只代入了 import site 的 structure term 的左边（如 `Units int.group`）与一般形式不相等，却仍是它的实例，不该导入。
- 比哪一部分，看这种声明的工具自己不会去改写哪一部分：
  - `simp`：simplifier 从这条定理做出的每条 rewrite rule 的左边。这些规则有两种：等式，与登记过的关系的陈述 `l R r`（左边是 `l`，照 simplifier 自己的读法读出）。
  - `[concept_intro]`：结论的 selector-normalized form（4.3）。
  - `intro`、`elim`、`dest`、`iff`：只看匹配位置。`intro` 看结论；结论是裸的 schematic 变量时看被消耗的前提（`consumes n` 的前 n 条，没有标时第一条），
    所以 `elim` 看主前提；`dest` 看第一条前提；`iff` 看左边。
  - `trans`：规则自己的头两条前提；`sym`：规则自己的第一条前提（4.4）。
  - 数前提时 concept 前提不占位置，note 与副本都这样数。
- 对上了还要看对到的是不是这一处的结构：
  - 一般形式第一条 concept 前提 `C ?S` 里的 structure term 是变量 `?S`。副本的那一部分对上一般形式的那一部分时，要再看匹配给 `?S` 的是什么。
  - 是这一处填进去的那个 fact 的 structure term，或那一部分不提 `?S`，算对上；是别的项 `w` 时，`C w` 在这一处证得出（不留条件）才算对上。
  - 副本的每一部分都要有一个算对上的一般形式的部分，否则需要副本。
  - 例：`concept 'a cl = "'a monoid" + assumes …`，`concept 'a rl = "'a monoid" + v: "'a cl" where carrier = carrier`，cl 的块里 `cs [simp]: "fz carrier = one"`。
    view `v`（projection `rl.v`）上的副本 `rl ?S ⟹ fz (carrier (rl.monoid ?S)) = one (rl.v ?S)` 的左边对上原规则的左边时，结构变量对到 `rl.monoid ?S`，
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
  - 会把目标原样交还的：rewrite rule 两边相同（如改写成了 `() = ()`）；`intro`、`dest`、`trans`、`sym` 规则有一条前提与结论相同（Calculation 自己也把这种结果当作空的）。
  - 平凡的副本：结论成了 `True`、`t = t` 或 `t ≡ t`（如 carrier 是 `UNIV` 时的封闭性规则；header note 的副本 `True ≡ True`）。空的副本：有一条前提成了 `False`。这两种什么声明都不挂，也不起名（3.2）。
  - `elim`、`dest` 的副本没有前提。
  - `elim`、`dest` 的被匹配的前提（标了 `consumes n` 时前 n 条，没标时第一条）全部成了 `True`、被删掉的（6.4 第 3 步）：
    删掉之前它对不上任何假设，删掉之后它对每个目标都去试。结论是裸 schematic 变量的 `intro` 同样。
    `trans`, `sym` are not among these: once the conditions written before the statement of the relation are all deleted, the copy
    begins with the statements of the relation, which are exactly what `also` and `symmetric` fill in; it is judged and declared as usual
    (section 15 item 44).
    只删了其中几条时照常挂，`consumes` 减去删掉的条数。不挂的副本照样起名，删完之后一条前提都不剩的也一样（上一条只管声明）；
    it is held only where the note declares another addition at the site or has inner attributes (7.3).
    标了 `[concept_export]` 的照字面挂的声明也这样跳过（3.2）。
  - `simp`, `iff`: a rewrite rule that the simplifier makes of the copy has in its right side a schematic variable (of a term or of a
    type) that its left side lacks, every such variable is in a premise of the rule's own, and no rewrite rule of the rule on which the
    declaration was written is of that kind.
    The rewriting at the site has taken the variable out of the left side: a field given as a function that drops an argument.
    - Example: at an instance with `carrier = {0}`, `mult = λx y. 0`, `one = 0`, the left unit `x ∈ carrier ⟹ mult one x = x`
      becomes `?x ∈ {0} ⟹ 0 = ?x`.
    - The declared rule puts, for a term that it matches, a term that the match gives. Here the writing of the place no longer tells
      which `x` was meant, so no rule in that writing does the same. Declared, the copy would put a value that the simplifier finds for
      the premise: with `a ∈ pc n` at hand `P 0` becomes `P a`; where the premise has the left side itself, as `{0}` has `0`, simp
      does not end. A stock interpretation declares such a rule.
    - The simplifier keeps such an equation as a rewrite rule only where the premises have the variable. Of `() = ?x` it makes
      `(() = ?x) ≡ True`, and that copy is declared.
    - A variable that only a concept premise has is not counted: it is under 「看不出结构的」 below, and the declaration is passed on
      (3.5).
    - A rule that is written with such a variable (`… ⟹ mult x y = one ⟹ inv x = y`) keeps its declaration at every site: the
      comparison is with the rule as it was written, also for a note that came through a view or a nested concept instance.
    - A variable that neither side has is not looked at, whether it is the rule's own (`x ∈ A ⟹ A ⊆ carrier ⟹ mult x one = x`),
      a parameter of the site (`x ∈ Pow ?A ⟹ {} ∪ x = x`), or taken out of the left side by the site (`?x ∈ kc ⟹ kz 0 = 0`):
      the solver gives it a value from a fact at hand, and the rule rewrites to what its two sides say.
    - The copy keeps its name (3.2). At a view the declaration goes along with the note (3.4), and no site of the host declares it.
      This is no test for a copy that loops. 【未签】（文末"已知、暂未签收的代价"第 4 项）
  - `simp`, `iff`, `intro`: a rule that the tool makes of the copy matches a premise of the copy's own, and no rule that the tool
    makes of the rule on which the declaration was written does so.
    - `simp`, `iff`: the left side of a rewrite rule matches a subterm of a premise of the rule's own. `intro`: the conclusion,
      where it is no variable alone, matches the conclusion of a premise of the rule's own. Matching is one-way, with types; in
      the premise the rule's variables, bound variables and parameters stand fixed; concept premises are not read.
    - Example: `Units_closed [simp]: x ∈ Units ⟹ x ∈ carrier` in monoid. At the instance `units` (carrier `Units`) the copy is
      `⟦concept units⇘?S⇙; ?x ∈ Units⇘units⇘?S⇙⇙⟧ ⟹ ?x ∈ Units⇘?S⇙`: its premise is its own left side one unit group higher.
      Declared, simp would climb `units⇘units⇘…⇙⇙` to `simp_depth_limit`, a new condition at each level: a false membership cost
      160 conditions and 0.8–0.9 s, against 6 conditions and 5 ms without the copy; declared `[intro]`, `force` did not end.
      The rule as written goes one step; stock Isabelle refuses the `sublocale` that would give the copy.
    - The comparison with the rule as written keeps a rule that the user writes so (`P (f x) ⟹ P x [simp]`) declared at every site,
      also for a note that came through a view or a nested concept instance.
    - Asked after the two tests (step 4a of the order below): a copy that is too general stays withheld and a template rule.
      Not asked of a declaration written with `[concept_export]`, of a copy at the concept's own structure variable (3.9), of an
      instance of a template rule, or of a deletion.
    - The copy keeps its name. At a nested concept instance the declaration is not passed to the host (3.5); at a view it goes along
      with the note and each site of the host judges anew (3.4). `use_concept` at a fact on one particular structure declares it,
      as there it does not match its premise.
    - It is no test for loops through the right side or through several rules (文末"已知、暂未签收的代价"第 4 项).
    - The owner 2026-12-31: 「准许按 Fable 的改法实施，代价签收」 (`concept_E_import/units_copy_loop_20261230/decision_fable.md`,
      found by concept migration); the cost is section 15 item 65.
  - Too general: the direction check and the pattern test. Such a declaration is *withheld* (section 0).
    Import puts a declaration into the writing of a place; it does not widen where the rule is tried.
    A copy that is too general is a rule about the parameters of an instance (the set of a substructure, the map of a homomorphism);
    it takes effect where a fact about one particular substructure is handed over: by `use_concept`, or to the templates (7.5).
    - Both tests are asked of every declaration that gets this far, of each rule that the tool makes of the copy (4.1).
      One rule that is too general by either test is enough; a declaration is not split.
    - `B` is what a match of such a rule binds: the parts that condition 1 of 「看不出结构的」 below lists,
      the several terms of one rule together, under one substitution.
      `V` is the set of the schematic term variables of the rule's concept premises. "Instance" is by one-way matching, with types.
    - **The direction check**（方向检查）: the rule is more general than a rule that the tool has.
      - The tool has the general form and, for a note made at a view or a nested concept instance, also the original rule,
        on which the declaration was written. The copy is compared with each of the two by itself.
      - A rule `t` that the tool makes of the copy is more general than one of these two when both hold:
        1. `B` of `t` is an instance of `B` of no rule that the tool makes of that one (the general form, or the original rule);
        2. `B` of some rule that the tool makes of that one is an instance of `B` of `t`,
           by a match that gives a term that is no variable to a variable of `V` (`?H := carrier ?S`).
           That rule is taken once as it is, and once on each structure that `t` writes: the structure variable `?S` of its first concept premise
           replaced by a subterm of `B` of `t` that has no loose bound variable and whose type is an instance of the type of `?S`.
      - The tool would try such a copy on every goal of that rule and search for a concept fact about a value that nobody wrote:
        on the goal `x ⊗⇘G⇙ y ∈ carrier G` for `concept (group.sub G (carrier G))`.
        The search fails, or it succeeds and gives what that rule gives already.
      - The structures that the copy writes are tried for the rules of an ancestor: `?S` of `monoid.m_closed` is a monoid,
        and the copy at `group.sub` writes `group.monoid ?G` at that position, which no match takes to a variable.
        The original rule is compared for a note that came through a view: a concept has a view `source_monoid`, and group has a nested concept instance of it;
        there the note writes `mult (source_monoid ?𝒮) x y` and the copy `mult (group.monoid ?G) x y ∈ ?H`,
        and only `monoid.m_closed` itself, on the structure that the copy writes, is an instance of the copy.
      - Withheld by it: `concept (group.sub ?G ?H) ⟹ x ∈ ?H ⟹ y ∈ ?H ⟹ x ⊗⇘?G⇙ y ∈ ?H`
        (the left side `x ⊗⇘?G⇙ y ∈ carrier ?G` of the original rule is an instance of its left side, `?H := carrier ?G`);
        `concept (group.sub ?G ?H) ⟹ 𝟭⇘?G⇙ ∈ ?H`; `concept (group.sub ?G ?H) ⟹ ?H ≠ {}`;
        at a global concept instance `mhom` with a map as a parameter, `concept (mhom ?M ?K ?f) ⟹ ?f 𝟭⇘?M⇙ = 𝟭⇘?K⇙`
        (the original rule is `η ?S 𝟭⇘msource ?S⇙ = 𝟭⇘mtarget ?S⇙`, `η` the field of the map; `?f := η ?S`).
      - Not withheld by it:
        - a copy that writes the term of the nested concept instance, `concept (group.sub ?G ?H) ⟹ … ⟹ 𝔯⇘group.sub ?G ?H⇙ N x ∈ ?H`
          (`𝔯⇘G⇙ N x` a representative of the coset of `x`; the original rule is `… ⟹ 𝔯⇘?S⇙ N x ∈ carrier ?S`):
          on `group.sub ?G ?H` the rule's part ends in `carrier (group.sub ?G ?H)`, which is no instance of `… ∈ ?H` with the same `?H`;
        - another constant for the operation (the product of a quotient), or another relation
          (a rule under `nrel ?S ?N` whose original rule is under `rel ?S`);
        - more general on the place's own structure only: a field given as `λx. x` disappears from the copy, and the match gives the parameter itself
          (`concept (x ?n) ⟹ 0 ≤ mult (x ?n) a b` at an instance `x ?n` with `norm = λx. x`, the original rule `0 ≤ mult ?S (norm ?S a) (norm ?S b)`:
          on `x ?n` it is an instance of the copy, and the match gives `?n` itself to `?n`). That is the writing of the place.
      - It reads terms only: whether the concept of that rule holds on the structure put for `?S` is not asked, and import does not search for it.
      - It needs a rule of the tool that is written in the copy's constants. It does not see a copy that is too general
        where that rule's part cannot be put on any structure that the copy writes. Three kinds, which the pattern test sees:
        - the instance is written in the host's own constants (in ring, `where carrier = I mult = plus`, with ring's selector `plus`);
        - the instance's concept has an operation that the host lacks, given by a constant of the host
          (`concept_instance (in monoid) subgroup: group where … inv = m_inv`; its copies about `mult` and `one` are withheld all the same);
        - a rule of an ancestor, where the copy writes no structure of the ancestor's type.
    - **The pattern test**: a pattern that was declared as too general matches a subterm of `B`, or clause (b) below applies.
      It reads the copy alone.
      - Patterns are declared with the attribute `concept_import_too_general` (below). The package declares one: `_ ∈ ?bare_var_X`.
      - Only variables of `V` count, and only `B` is read. A variable in no concept premise never counts: no fact could give it a value.
      - A declared pattern *fits* a subterm of `B` by one-way matching (`Pattern.match`, with types, up to eta), the bound variables of `B` taken as fixed,
        where every variable of the pattern named `?var_…` or `?bare_var_…`, if it has any, gets a variable of `V`.
      - An occurrence of a schematic variable in `B` is *at a place that a pattern names* where
        - (a) a declared pattern fits a subterm of `B` and the occurrence is what one of these variables of the pattern got.
          What `_` and the other variables of the pattern got is read on like the rest of `B`.
          Every declared pattern that fits counts, whether or not it also matches;
        - (b) built in: it is the head of an application of a variable of `V` whose arguments are not distinct bound variables
          (outside Isabelle's higher-order patterns), or an argument of such an application that is itself a schematic variable.
          The other arguments are read on.
      - A variable is *bare* in `B` when it occurs in `B` and every occurrence of it is at such a place:
        `?H` is bare in `x ∈ ?H ∧ y ∈ ?H`; it is not bare in `𝔯⇘group.sub ?G ?H⇙ N x ∈ ?H`, where it also stands inside the structure term.
      - A declared pattern *matches* a subterm of `B` where it fits and every variable of it named `?bare_var_…` got a variable that is bare in `B`.
        So `?var_X` asks for a schematic variable of the concept premises, and `?bare_var_X` for one that is bare.
      - The rule is too general where a declared pattern matches a subterm of `B`,
        or where a variable of `V` that has an occurrence at a place of (b) is bare in `B`.
      - A pattern may have several variables named so, or none. With several it matches only where every one meets its condition:
        `sp3 ?var_A ?bare_var_B _` does not match `sp3 ?K ?J t` where `?J` is not bare.
        With none it matches wherever it fits, also on a copy whose concept premises have no schematic variable.
      - Clause (b) is Isabelle's own line: a term whose head is a variable is indexed as a variable, and a left side that is no pattern
        is matched first-order, so `?f ?x` fits any application.
      - Under the shipped pattern alone:
        - too general: `x ⊗⇘?G⇙ y ∈ ?H`; at an instance in ring `where carrier = I mult = plus`, `plus ?S x y ∈ ?I`, `plus ?S x x ∉ ?I`
          and `{x ∈ ?I. plus ?S x x = x}`, which the direction check does not see; `?f 𝟭⇘?M⇙ = 𝟭⇘?K⇙` and `?f ?x`, by clause (b) at `?f`;
        - not too general: `𝔯⇘group.sub ?G ?H⇙ N x ∈ ?H` (it is, once a user declares `_ ∈ ?var_X`);
          `λx. P (?f x)` (the direction check still withholds such a copy where it has a rule, `?f := η ?S`);
          `?P ?a` where `?P` is in no concept premise.
    - **Asking the two tests with variables left out.** Both tests read `V`. To ask them with some variables left out is to ask them with `V` less those variables.
      It says whether the declaration would still be withheld once terms that are no variables have been put for those variables,
      the copy otherwise as it is written. Neither what stands inside such a term nor what a site's rewriting then makes of the copy is asked.
      - The check is lifted when every variable that got a term that is no variable is left out;
        a pattern with several variables named `?var_…` or `?bare_var_…` as soon as one of them is left out, as it then no longer fits;
        a pattern with none is never lifted, as it does not read `V`.
      - It decides what goes to the host (3.4, 3.5).
    - The order of the judgement, and where the two tests stand in it, for a declaration whose handler names its rules,
      on a copy at an import site or at a fact in a proof:
      1. as before: a deletion; a handler that does not declare at import sites (`at_sites = false`, 4.1), on a note without the mark;
         the matched premises all pruned.
         A declaration written together with `[concept_export]` is applied as written and asked no test, where the mark is read (3.2, section 9);
      2. the place has its own copy of a rule that the note's own site compared the note's rule with.
         The note was made at a view or a nested concept instance; that rule is the general form that its site took (below) or the original rule;
         the lookup chain of the place (an import site, or the fact of `use_concept`) has the concept that the rule belongs to
         (for a note, the concept whose note it is); and the note's rule is more general than that rule (the direction check).
         Not declared and not passed on; the copy keeps its name.
         This is asked of the note's rule, not of the copy, so it also takes copies whose concept premises have no variable:
         a global group does not get the cancellation rules of a monoid's unit group beside its own rule with the same left side,
         and neither does a global instance of a concept that has its cancellation through a view of its own;
      3. as before: a restatement of the original rule; `needed`;
      4. withheld, where either test fires;
      4a. not declared, where a rule that the tool makes of the copy matches a premise of the copy's own and the original rule's do
          not (the item on `simp`, `iff`, `intro` above); the copy keeps its name;
      5. as before: 「看得出结构」, so declared; otherwise not declared and passed on as before (3.4, 3.5).
    - What the two tests leave alone:
      - a declaration that an author writes by hand, which is no copy: it takes effect as written, also where its rule is as general as
        what the tests withhold (the owner, 2026-12-31, 「同意，手写的声明照作者写的生效，不拦」);
      - a copy whose concept premises have no schematic term variable is withheld only by a pattern without a variable named `?var_…` or `?bare_var_…`
        (「看不出结构的」 below also counts type variables; the two tests count term variables only).
        So under the shipped pattern `use_concept` at a fixed substructure declares the closure rules on it;
      - the copies of a concept's own rules at its own structure variable (3.9): neither test is asked;
      - a handler that names no rules (4.1) is not asked.
    - Which rule stands as the general form, for "需不需要", "变没变样" and the direction check:
      the last rule on the note's way that a site could declare.
      - A note made at a view or a nested concept instance was made from a rule of the concept or from a note of an earlier import site.
        For a rule of the concept, the general form is the rule itself.
        For such a note it is the note's rule, if that rule shows its structure and neither test withholds it against the two rules
        that its own site compared it with: the general form of what it was made from, found in the same way, and the original rule.
        Otherwise it is the general form of what the note was made from.
      - The direction check compares with the original rule as well in either case.
      - Nothing is recorded on a note for this: the tests are asked again along the way, with the patterns now in force.
      - The reason is that of the last item of 「看不出结构的」: a rule that its own site does not declare says nothing
        about which rule of the tool reaches this place.
      - The item on `simp`, `iff` above is asked against the original rule at every site and not here, so a copy that it leaves out
        may stand as the general form; no later site declares a copy of it.
    - A withheld declaration gives no warning, as one that the criterion does not need. The name of the copy looks at neither test (3.2).
      What goes to the host: 3.4, 3.5. The template rule that the site registers: 7.5. In a proof: section 9. The costs: section 15 items 57 and 63.
    - The attribute `concept_import_too_general` takes one term pattern: `declare [[concept_import_too_general "_ ∈ ?var_X"]]`;
      `del` before the pattern removes it, and `add` may be written before it, as with the package's other attributes; neither takes a colon.
      - A pattern is an Isabelle term pattern (`Args.term_pattern`): `?x` schematic, a plain name fixed, type variables schematic, `_` anonymous —
        also under a binder, where it stands for any term, with the bound variable or without: `∑x∈?bare_var_A. _`.
      - Neither a pattern without a variable named `?var_…` or `?bare_var_…` nor one with several is an error.
      - Theory data, merged by union: the two tests are asked in the theory's own context (4.1), `use_concept` in a proof included.
        The attribute takes effect in the theory only (D 区文件 11.2, 12.9): at theory level, in a concept's block and in an instance context it acts on the theory;
        in a locale or class it gives the warning; in a proof it is an error.
        A pattern written in a concept's block reaches the theory with what the block fixes generalised: the block's structure becomes
        a schematic variable without a prefix, so `P carrier _` written in the block of monoid is the pattern `P (carrier ?S) _`, on every structure of monoid.
      - Patterns are compared up to the names of their variables, the prefix kept.
        `del` of a pattern that is not declared gives a warning (13.1), as `simp del` does.
      - A pattern acts on judgements made after it; an import site is not judged again (8.5).
        A library declares and deletes its patterns before its instances.
        `del` gives nothing back: what was withheld while the pattern was declared stays undeclared,
        and an import site judged after the `del` is judged as if the pattern had never been declared (section 15 item 57).
  - 看不出结构的。副本的 concept 前提里有 schematic 变量（项的或类型的）时，工具由它做出的每条规则都要满足两条，才挂这种声明：
    1. Every schematic variable of each concept premise is determined by the time the tool reaches that premise: by the match, or by a
       premise of the rule's own written before it. The tool solves the premises in the order written, and such a premise gets the
       variable a value from a fact at hand (as a condition of an intro table entry does, design B 33.1). The premise q stands first
       (6.4), so a parameter of the site that only a later premise has is still not determined.
       匹配定下来的是：`simp`、`iff`、`cong` 的左边，连同关系那一项；`intro`、`elim`、`dest` 的匹配位置；
       `trans`、`sym` 被比的那几条前提（`also`、`symmetric` 填完之后）；
    2. 匹配定下来的部分里至少有一个类型属于某个 concept 的子项，看得出规则在讲一个结构。
    - Declared: at `group.cut` of 3.5, `concept (group.cut ?G ?K) ⟹ 𝟭⇘?G⇙ ∈ ?K ∩ carrier ?G`.
      Declared: at the view `ring.add`, the copy of `subgroup_mem [simp]: x ∈ H ⟹ subgroup H ⟹ x ∈ carrier`,
      `ring ?S ⟹ x ∈ ?H ⟹ concept (group.subgroup (ring.add ?S) ?H) ⟹ x ∈ carrier ?S`: no match binds `?H`, but `x ∈ ?H`, written
      before the concept premise, gets it from a fact at hand. The same rule written with the concept premise first is not declared.
      Not declared: at a nested concept instance whose carrier is an image, ``concept (group.im ?G ?f ?H) ⟹ ?f ` ?H ≠ {}`` (condition 1: no match binds `?G`);
      `concept (mn ?n) ⟹ P {0..?n}` (condition 2).
      These do not get as far as the two conditions, as they are withheld (the item above):
      on the integers `concept (group.cut int.group ?K) ⟹ 0 ∈ ?K`;
      at `group.sub`, whose carrier is a bare parameter, `𝟭⇘?G⇙ ∈ ?H` and `?H ≠ {}`.
    - concept 前提里没有 schematic 变量的不受影响：没有前提 q 的副本；不带参数、带 `if` 的实例（`concept cnd ⟹ ?x + 0 = ?x`），它的前提每次问的是同一件事。
    - 在这里不挂的，在证明里用 `use_concept` 挂上。
    - view 处与 nested concept instance 处因这两条没挂的声明，照样随 note 到所在的 concept：到了全局实例上，concept 前提里可能已经没有变量。
      例：carrier 是 `UNIV` 的 nested concept instance `nall` 上 `concept (ngm.nall ?S) ⟹ ngv UNIV` 不挂，到 `nzi` 上 `concept (ngm.nall nzi) ⟹ ngv UNIV` 挂。
      那里判"需不需要"、"变没变样"与方向检查时，拿来比的一般形式是 concept 的原规则，因为 note 的规则哪里都没有声明过。
      (For a note that came through an earlier import site: the last rule before it on its way that a site could declare;
      "Which rule stands as the general form" above.)
- 例（`int.group`：`carrier = UNIV`、`mult = (+)`、`one = 0`、`inv = uminus`）：
  - `inv_inv [simp]`：左边 `inv int.group (inv int.group ?x)` 变成 `- (- ?x)`，导入。
  - `Units_carrier [simp]: Units ?G = carrier ?G`，实例没有关于 `Units` 的 `rewrites` 等式：左边 `Units int.group` 没变，不导入；一般形式在 `Units int.group` 上照常触发。
  - `unitsI [intro]: x ∈ carrier ?G ⟹ x ∈ Units ?G`：结论没变，只有前提变了（`x ∈ UNIV` 成了 `True`、被删掉），不挂 `intro`；
    副本与一般形式不同，有名字 `int.group.unitsI: x ∈ Units int.group`（3.2）。
- 判据读做完的副本，不另外维护"哪些 field 与 view、常量会被改写"的清单，判之前也不做预检。
- 已知不导入的两种：左边不含结构变量的 simp 规则（块里的 lemma `x ∈ carrier \<S> ⟹ f x = g x`，`f`、`g` 与结构无关；极少见，不另设规则）；
  结论的 selector-normalized form 没有变的 `[concept_intro]` 规则。
- 同一组不重复做：一组 note 经几条路径（读这一组的那一处与它从哪个 concept 的 notes 读，8.6）到达同一处时，在这次导入里处理过的、在副本要进的那个 concept 的 notes 里已有的、在 lookup chain 各 concept 的 notes 里已有的跳过；
  不比 theory 里别的 import site（后声明的 family 成员要照自己的 `rewrites` 等式重做祖先的 note）。
  - 比较之前把 structure term 用 selector Simpset 改写一次，写法不同而 structure term 相同的路径也认得出；这只用来判跳不跳，存着的副本的键不变。
  - 被跳过的路径不给 `[concept_export]` 的副本起它自己的名字，只有先到的那条路径的名字。
  - lookup chain 各 concept 的 notes 里已有的组排在这次新走的 view 路径之前，所以哪条路径先到不随写法的顺序变。
  - 例：`group.sub` 是 import site 时，ring 的 view `add` 把经它来的 note 带到 `group.sub (ring.add ?S) ?H` 上，记成 ring 的 note。这个项本身不另设 import site。

## 6. 做副本

### 6.1 一个函数
- 所有副本都由一个函数做：不起名的、`[concept_export]` 的、`[concept_intro]` 的、`use_concept` 的、`of_concept` 与 xOF 现做的、保持最新时做的、块在自己的结构变量上做的。
- 它收三样：一条 note；一个 import site，或代替它的一条 concept fact（`use_concept`、`of_concept`、xOF 交来的，6.2 末；3.9 的 `C ?S ⟹ C ?S`）；调用开始时的 theory。
  两者都给出三项：它的 concept `D`；structure term `t`（import site 的参数是 schematic 变量）；
  给出 concept fact 的那条定理：import site 的是 `[q ⟹] D t`，至多一条前提 `q`；交来的 concept fact 可以带几条前提（6.2 末）。
- 它交回副本，一条定理；声明与名字都挂在它上面（`concept_export` 里写的 attribute 除外：名字与里面的声明在它们留下的定理上，3.2）。
- 它也收随规则走的项与类型（声明 source 参数里的值，4.6），在副本旁边交回换过写法的那一份；没有这些项时与只做副本相同。
- `selector_simplify` 不请求额外展开字段。实例的字段按声明时的 `(transparent)` 读；不展开的字段在副本里仍保留 selector，view 与 source 的关系见 2.2。
  事后 `declare x.f [simp]` 改的是用户的 simpset，不是导入用的 selector Simpset。
- 结果只由规则、import site、调用开始时的 theory 决定：它读 theory 里的 selector Simpset（连同 6.6 的固定规则、到那时为止声明的 `rewrites` 等式与 `[concept_import_simp]` 的增删）、
  intro table 的 static part、Config 值与步数上限；不依赖调用处的上下文，也不依赖一次调用里各条规则的先后。
  - `simp_loop_detection` is not among these values: every run of the selector Simpset, and every closing, sets it (6.4 step 3).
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
| view `add`（projection `ring.add`） | `ring.add ?S` | `ring.add : ring ?S ⟹ comm_group (ring.add ?S)` | `ring ?S` |

- q 怎样定：
  - 实例的 structure term `t` 的 hidden field 是字面的 `True` 时，实例自己的 fact 消掉 concept 前提，副本没有前提；
  - 不是时（带 `if` 子句的 global concept instance、nested concept instance），副本的前提是 `concept t`；
  - view 处是所在 concept 的前提 `C ?S`。
  - 唯一的 `if` 子句就是字面 `True` 的实例（`if c: "True"`）算没有。
- 这与 instance context 假设不假设 `concept t` 是同一个判断，两处共用一个函数。
- 上表只说明第 2 节判为 import site 的各处怎样做副本。nested concept instance 那一行的 ambient structure 是变量；`group.sub (ring.add ?S) ?H` 这样的项经 notes 带到，不是独立的 import site。
- `of_concept` 与 xOF 交给函数的不是 import site，而是一条 concept fact（`of_concept` 的是证出来的，xOF 的是用户给的）：
  - `D` 与 `t` 从这条 fact 读出，"给出 concept fact 的定理"就是它自己。
  - 它可以带 hyps，hyps 留在副本上。
  - "import site 的参数"对它只指它自己的 schematic 变量；调用处已经固定的变量与类型变量照原样声明进函数的上下文，最后也不放回 schematic。
  - 它可以带几条前提（`of_concept` 证出的 `条件 ⟹ P`，或用户交给 xOF 的带前提的 fact）：都被假设，其中是 concept fact 的也交给 6.3 第 4 步的拆，
    其余作为改写时的前提；最后依次成为副本的前提，与 q 一样、站在 q 的位置（6.4）。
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
   - When it is taken apart: a theory-level import site takes its fact apart before the first copy that the call makes there, and every
     copy at that site is made in the context so taken apart. A call that makes no copy there does not take it apart (the unmarked notes
     that reach the site carry only `[concept_intro]`, only deletions, only attributes without a handler, or are all passed over by
     "同一组不重复做" and 6.9). The guarantee and its exceptions: the end of section 9.
   - An import site whose copies have no premise q (as `int.group`) does this step too. Its fact was taken apart when the instance was
     declared and is stored in the theory; what is there already is not done again. At an instance with parameters, the fact taken
     apart is the one with the parameters fixed. The several notes of one command take the fact of a site apart once.

### 6.4 每条规则
1. 用 `D t` 去填规则的第一条 concept 前提，把它消掉。这一步是匹配：concept 的规则的前提是 `group ?S` 时得出 `?S` 是 `t`；
   祖先的规则的前提是 `monoid ?S` 时得出 `?S` 是 `group.monoid t`；destruction lemma 的前提是 `concept (group.sub ?G ?H)` 时得出 `?G`、`?H`。
   - 同一个 structure term 上的沿 concept 的定义走；祖先的经 major view 的规则（`group ?S ⟹ monoid (group.monoid ?S)`）；`concept (…)` 前提经 `concept (V t) == concept t`。
   - view 处做出的 note，第一条 concept 前提是所在 concept 的（`ring ?S`），同样由 `D t` 填。
2. 固定规则自己的变量，连类型变量。
3. 用 selector Simpset（初值里有 6.6 的固定规则）改写一遍：依次假设每条前提、再改写后面的部分。
   - 每条前提先被改写、再被假设；它不变成改写规则，只作为这一遍化简的前提；前提是合取时各合取支分别作为前提。
     其中的 concept fact 由 concept 的 mksimps handler 补强后放进这一遍化简的上下文的 intro table，不拆、不 activation。
   - `A ⟶ B` 里的 `A` 同样只用来消条件，不改写 `B`。
   - A condition of an equation that is a concept fact without schematic variables, `concept t` or a fact of a concept predicate
     (`fld S`), is closed by a premise of this pass that states it; else it goes as written to the search: the solver
     `concept_condition` of the selector Simpset proves it from the intro table of this context, without conditions. It is not
     simplified first, and nothing simplifies it after a failed search.
     The intro table has the fact of the place taken apart (6.3 step 4), the concept premises of a fact handed over (6.2) and the
     concept facts among the rule's own premises assumed so far. So such a condition is closed where the place gives it:
     at a view the fact of the host, at an instance its condition and what that gives, at a fact handed over its concept premises.
   - The pass asks the selector Simpset for this (`Concept_Type.request_all_concept_facts`), as does the writing of a template
     instance (zone B2, TR1). Every other run, and every run started inside the pass (the forms that a search makes), takes
     `concept t` alone (the type layer's file 8.1).
   - A condition that is no concept fact is simplified and closed from the premises of this pass: the rule's own, and those of a
     fact handed over that are no concept facts. Where a condition is not closed, the term stays as it is.
   - An equation of the selector Simpset whose left side is such a fact no longer helps to close it; the way is a
     `[concept_intro]` rule, and the equation may stay (6.6; section 15 item 60, the cost signed by the owner on 2026-12-29).
   - (Plan and record: `concept_E_import/named_premise_20261228/NAMED_PREMISE_PLAN.md`; `contrib/concept` 17c4afe.)
     No copy is made with the premise in front: a copy's premises come from the rule, the place (q and what it gives) and a fact
     handed over, never from a selector equation (section 15 item 60).
   - Where the rewriting goes round in a cycle at one position, the simplifier leaves the least term of the cycle (in its term
     order) and goes on; the pass gives its result as usual and prints nothing (6.5).
     This is the simplifier's loop detection at `"skip"`. Its option `simp_loop_detection` is `"none"` by default; every run of
     the selector Simpset sets it to `"skip"` on its own context, whatever the caller's context says
     (`Concept_Type.put_selector_simpset`; the type layer's file 8.1), and so does every closing (`put_closing_simpset`), so a
     copy does not depend on the option and the cache of searches holds one value. The pass runs in a context that is not
     visible: the warning of the loop is only traced, under `simp_trace`.
     (Plan: `concept_E_import/loop_detection_20261229/plan_fable.md`, the owner's leave 2026-12-29; `contrib/concept` e36eca3.)
   - 到达步数上限、或一个项在它自己改写的结果里又出现时，这一遍交回规则原样、不出消息；这时副本没有被改写，原规则对得上它，判据不通过。
   - 改写之后，每条前提的内部再用 `Concept_Type.meta_true_conv`（`True_implies_equals`、`implies_True_equals`、`False_implies_equals`、`triv_forall_equality`）改写一次，
     如 `⋀x. True ⟹ P x` 成 `⋀x. P x`；它只作用在每条前提里面，不碰顶层的前提链。然后按位置删掉成了 `True` 的前提。
     这几条 meta 层的规则不放进 selector Simpset：simplifier 改写完 `A ⟹ B` 的两边之后还在 `⟹` 这一层试规则，会删掉顶层的前提、打乱位置。
4. 把规则的变量放回 schematic（import site 的参数仍固定）。
5. 导出：q 成为副本的前提，站在"副本的样子"说的位置；import site 的参数放回 schematic；变量编号归零；规则标签照抄；
   where a parameter of the site and a variable of the rule have one name, the rule's variable keeps it and the parameter gets the new one,
   as at a stock interpretation: `monoid.submonoid_mem` with its own `?H` has `?H` also in its copy at `group.subgroup`, whose parameter `H` is `?Ha` there.
   So the rule's variables have the author's names in the copy at every site and in every instance, and `where` addresses them alike
   (the owner, 2026-12-30, 「可以，改吧」; `contrib/concept` c70cf20);
   `consumes` follows the positions: the concept premise that the copy fills always counts as consumed, so a stored `consumes` that
   does not reach it first gains one (from 0 too, as in 3.7); then the premise removed and each premise deleted in step 3 within those
   counted takes one away, and each premise the place brings adds one;
   case 名对着的前提在第 3 步被删掉时删掉那个名字，其余不动；挂上原规则的 name hint。
   The name hint is for the copies that the import declares (7.1) and for the candidates of the trigger; `of_concept` and xOF take
   it off what they hand to the text (10.3).
- 副本的样子：原规则的 concept 前提换成 q，其余改写成 import site 的写法。
  - q 在规则自己的前提之前（`of_concept`、xOF 处是交来的那条 fact 的各条前提，照原次序），每种声明、每种 import site 都一样。
  - For a rule with the tag `forward_format` (design B, section 10), q stands where the filled concept premise stands in the rule,
    behind its major premises, as OF puts a fact's premises. This includes the premises of a fact handed to xOF or `of_concept`.
    `consumes` counts q as consumed and the case names stay; the concept premises among the premises the place brings go behind
    the others (`in_forward_format`). The note a host gets at a view keeps them in front (3.4).
    - Example: `mon.fC[xOF _ hG]`, with `hG: 0 < n ⟹ mon (G n)` and `fC` tagged with major premise `x ∈ car`, is
      `⟦?x ∈ car (G ?n); 0 < ?n; …⟧`, as `mon.fC[OF _ hG]` is; `cases`, `erule` and `drule` with the major fact alone apply.
    - Stated for every rule: the premises the place brings stand where the filled concept premise stands (in forward format,
      for a tagged rule); for an untagged rule that is the front. The owner 2027-01-02 「可以，普通前提也用 B 的摆法」
      (`concept_E_import/forward_format_copies_20261231/report_revised_opus.md` §5 Q1, option B).
  - 这是 Isabelle 导出上下文假设的次序：实例处的副本与在它的 instance context 里写的 lemma、实例自己的 fact 同形（C 区文件 9.4、11.2、11.4），
    view 处的副本与所在 concept 的规则同形（3.4）。一条副本是它全部声明共用的一条定理，位置不能随声明变。认 concept 前提的工具不看位置（B 区文件 10）。
  - simp 按写出的次序解条件，所以先试 q；q 证不出时，每次先为它做一次失败的搜索。【未签】（文末"已知、暂未签收的代价"第 3 项）
    At a copy of a rule with the tag `forward_format`, q stands where the user's `[forward_format]` put the concept premise, and
    simp tries it there, as with the rule itself.
- 副本的前提是 `concept t` 时：`blast`、`fast` 关不掉它，`auto` 与 simp 可以。

### 6.5 用哪些 `rewrites` 等式
- 各实例的 `rewrites` 等式在存下的那一刻加进 selector Simpset。做副本时用 selector Simpset 里的全部，凡是左边对得上的都用，不按 concept 挑。
- 副本做出来的那一刻有哪些等式就用哪些；已有的副本不重做。
- 例：`int.monoid` 声明时自动导入，那时还没有 `int.comm_monoid`；后者带一条关于 `Units int.monoid` 的 `rewrites` 等式时，`int.monoid` 处已有的副本不变；
  `int.comm_monoid` 自己声明时导入整条 lookup chain，monoid 的规则在它那里用上了这条等式。
- 左边相同、右边不同的两条等式都在，用哪条随 simplifier；不设规则，不报错。
- Equations of the user can rewrite in a cycle: those of several instances and the rules of `[concept_import_simp]` together.
  The simplifier's loop detection deals with it (README of generic_mksimps, "Loop detection"; of extended_cong, "Loops");
  every run of the selector Simpset has it at `"skip"` (6.4 step 3).
  - How a cycle comes about. An equation of `rewrites` that would close a cycle where it is declared is redundant and left
    out with its warning (zone C's file 8.2). A cycle is there where
    - a rule of `[concept_import_simp]` leads back to the left side of an equation declared before it (`x` with
      `rewrites "da x = db x"`, then `db ?y = da ?y`), or two such rules lead to each other: such a rule is put in without
      being judged;
    - two theories declare one equation each (`da x = db x`, `db x = da x`) and a third imports both;
    - an equation has a condition that is not proved where the other is judged: `x` has an `if` clause, so its equation is
      stored as `concept x ⟹ da x = db x`, and `db x = da x` of another instance is kept; at `x`, where `concept x` is
      assumed, the two rewrite in a cycle.
  - A cycle at one position: the rewriting leaves the least term of the cycle and the copy is made with it; the rest of the
    rule is rewritten as without the cycle. Example: `x` with the carrier `UNIV` and `rewrites "da x = db x"`, then
    `db ?y = da ?y [concept_import_simp]`; the copy of `a ∈ carrier ⟹ tagl (db \<S>) = True` at `x` is `tagl (da x)`.
    Without the detection the pass would reach its bound, and the copy would be the rule as it is, the premise included.
  - 一个项在它自己改写的结果里又出现（`dh x = dk (dh x)`）算错，这一遍交回规则原样。
  - 不成环、越改越大的改写（`dg x n = dg x (Suc n)`）不在探测之内，走满步数上限后交回规则原样（第 15 节第 24 项）。
- view 由已有实例填时（`where add = int_add.group`）不需要另设规则：那个实例的等式已在 selector Simpset 里。
- view 的值经 `others = t` 给出、`others` 补上了它的 field 时，view 从值上认 source，与写了 `q = "C.q t"` 一样（类型层文件、C 区文件）；
  family 里所接的成员是它的一个 view 的 source，被这个 source 盖住的 view 不从值上认，它的等式由这条 source 的等式经同余得出（类型层文件）。

### 6.6 selector Simpset 里的固定规则
- 要解决的：实例把 field 给成 `UNIV` 时，改写后的陈述里留下平凡的片段（`x ∈ UNIV`、`A ⊆ UNIV`、`∀x∈UNIV. P x`），化掉它们又在公式里留下 `True`、`False`。
  这样的前提在 Sledgehammer 的 premise selection 里压低副本的名次（目标里没有 `UNIV` 这个常量）。
- 包加载时把一组固定的 HOL lemma 放进 selector Simpset 的初值（类型层文件）。
  selector Simpset 用到的地方都用它们：做副本（6.4 第 3 步）、intro table 与搜索里的 selector-normalized form（B 区文件）、实例的证明义务（C 区文件）、`of_concept`。
- attribute `[concept_import_simp]` 直接往 selector Simpset 里加规则，`[concept_import_simp del]` 直接删。TAT 不提供这个接口。
  - 固定的这一组与实例的 `rewrites` 等式也删得掉（作者认可：「固定规则和实例的 rewrites 等式也能删，认可」）。
  - 类型层自己的规则 `concept (C.P ?S) = concept ?S` 没有用户写得出的名字。用户自己再证一条陈述相同的 lemma 去删它是允许的，之后 selector Simpset 不再把 `concept (C.P S)` 化成 `concept S`。
  - 例：carrier 写成 `Pow A` 的实例前，`declare Pow_iff [concept_import_simp]`，之后的副本里 `x ∈ Pow A` 成 `x ⊆ A`，与用户的 simp 化出的目标对得上。
  - 加进去的规则与固定的一组一样处处生效：做副本、intro table 与搜索、实例的证明义务、`of_concept`。
    Except a rule whose left side is a concept fact (`concept _`, or a fact of a concept predicate such as `fld _`): it rewrites
    a concept fact only where the fact stands in a statement, and the search does not read it (the advice below).
  - 写在块里时，同时进（删时出）那一层的 selector Simpset，那一层的上下文部分不补（B 区文件 33.6、32.7）。
  - 写在 theory、theory 上的块、concept 的块、instance context 里都在 theory 上生效；写在 locale、class 里印 warning，直接写在证明里报错
    （各处的完整列表与文案在 D 区文件讲 local context 的 warning 的一节）。
  - 增删之前做好的副本不重做（8.5）。intro table 里的规则在登记时就照当时的 selector Simpset 化好存下：
    - 加进来的规则由 intro table 的补全跟上，什么时候声明都行，实例之后也行：这条规则照条目现在的样子改写得了的每个条目，在旧的 selector-normalized form 旁边多一个新的。
      它不给条目的变量取值：关于任意集合 `?S` 的条目，不会在 `?S := Pow ?B` 上多出第二个 selector-normalized form（B 区文件 33.6、32.9）。【未签】（文末"已知、暂未签收的代价"第 2 项）
    - 删除不跟：条目留着登记那一刻的 selector-normalized form，把规则再加回来就跟上。用户的规则、固定的规则、实例的 `rewrites` 等式都一样（B 区文件 33.6）。删的时候不出消息。
    - 删除只管到与留着这条规则的 theory 合并为止：合并时 selector Simpset 取并集，被删的规则回来。要它在合并的 theory 里仍然不在，在那里再删一次；
      要那里的条目跟上它，就在那里再用 `[concept_import_simp]` 声明它（第 15 节第 35 项）。
  - 选规则的劝告：
    - 不要加改变前提条数的规则（左边是 `⟹`、`⋀` 的 meta 层规则，如 `True_implies_equals`）：它们在做副本的那一遍里删掉顶层的前提，`consumes` 与 case 名就对错了位置。
    - 照下面固定的一组的标准，左边的常量要不常见，否则快速检查对几乎每个项放行，只花时间。左边的头不是常量的规则，补全从不补它，它还让 selector Simpset 的每个快速检查都放行。
    - 不要加右边是一个裸的结构变量的规则：intro table 里条目的 selector-normalized form 会成为关于任意结构的规则，之后这样的 `[concept_intro]` 规则被拒收（B 区文件）。
    - Do not add a rule whose left side is a concept fact (other than the package's `concept (C.P t) = concept t`). It rewrites a
      concept fact only where it stands in a statement; the search does not read it, and a condition `concept t` of a rule (in the
      pass that makes a copy, a fact of any concept predicate, 6.4 step 3) is proved by the search as written. So where such a
      rule rewrites a premise that the run then assumes, a rule whose condition is that premise as written does not fire there,
      inside a copy too.
      - Example: the selector Simpset has `concept (w x) = concept (u x)` and `concept (w x) ⟹ l x = r x`. The copy of
        `concept (w T) ⟹ P (l T)` is `concept (u T) ⟹ P (l T)`; without the first rule it is `concept (w T) ⟹ P (r T)`.
      - The way to say that one concept fact gives another is a `[concept_intro]` rule: with `concept (u x) ⟹ concept (w x)`
        declared `[concept_intro]`, `l T` is rewritten again (measured for a handed-over fact; for a copy predicted, not run).
        Keep the equation out of the selector Simpset.
      - For a fact of a concept predicate (`fld (vc S) = fld (vd S)`, or a fact `fld (ve S)` declared `[concept_import_simp]`, which
        the simplifier makes `fld (ve S) ≡ True`): declare the implication (`fld (vd S) ⟹ fld (vc S)`) or the fact
        `[concept_intro]`; the equation may stay. Removing it would lose what it does in every run that is not asked (6.4 step 3).
        Run: `NAMED_PREMISE_PLAN.md` 6.4 and the owner's example (`tests/Import/Concept_Fact_Conditions_Rat_Test.thy`).
      - Accepted by concept A's Fable agent on the owner's delegation (`concept_A_audit_2026-12-25/subgoaler/cost1_fable_v2_report.md`;
        package 09ca180).
    - 不要拿它加关于一个结构的某个 view 的等式（如 `group.monoid (gc y) = mc y`），这种等式写进实例的 `rewrites`。
      用 attribute 加时，先前已有的关于 `gc y` 的 fact 不会补出关于 `mc y` 的那一条（B 区文件 32.9）。
    - An equation on a view of a bare structure variable (`mbase_eq: group.monoid K = mbase K`) cannot go into `rewrites`, which
      refuses it. Declared with `[concept_import_simp]` it costs three things, and nothing is printed at the declaration:
      - a fact on the rewritten view no longer gives `concept` of the structure below: `comm_monoid (group.monoid G) ⟹ concept G`
        by `concept_fact` fails, and at an instance with a condition the condition is not obtained either.
        Remedy, one line: `lemma [concept_extraction]: "concept (mbase K) ⟹ concept K"`;
      - the equation replaces the source of every instance at that view: with `zg` declared with `monoid = zint`,
        `comm_monoid (group.monoid zg) ⟹ comm_monoid zint` is no longer proved, and entries registered before and after the
        declaration have different forms;
      - each fact on a structure of that type costs about 0.3 to 0.45 ms more, with one more entry stored (one rough run, load 10).
      - Decided in the owner's place by a dedicated Fable agent (`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/DB9/`),
        the owner's leave to write it 2026-12-28; no check of the shape and no message (design C 8.2: the attribute is the user's
        direct entry to the selector Simpset and checks no shape).
    - An equation with a premise of its own (`rewrites "fld 𝒮 ⟹ mon.units (rng.mm 𝒮) = dom.nonzero 𝒮"`, or one declared with the
      attribute) rewrites a copy only at a place that gives the premise. Once it is a simp rule, as every `rewrites` equation is, a
      rule whose matched part has its left side has no effect in a goal where the premise holds and no place gives it; nothing is printed.
      - Where the operation can be a field of the concept, make it one and give it in `where`; then the equation needs no premise.
      - Where the premise is the condition under which the right side is what the left side is, make it the condition of the
        instance: declare the right side as an instance with `if`, or in the concept that is the premise, and write the equation
        into its `rewrites`; its copies then have the condition in front (6.2). The other ways and the costs: section 15 item 60.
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

### 6.8 祖先的 note 取在 major view 上
- major view 不是 import site，有 projection（`group.monoid`）时也不是。
- 导入 `D` 于 structure term `t` 时，lookup chain 上 concept `A` 的 note 取在 `A` 在这条 lookup chain 上所在的项 `V t` 上：`V` 是套在 `t` 外面的零个或几个 major chain 上的 projection，
  经 major parent 到 `A` 时是从 `D` 到 `A` 的那一串 major view 的 projection，经形如 `A u` 的 header 假设到 `A` 时照 `u` 里套在 `\<S>` 外面的那一串（公共文件）；
  selector Simpset 把它化成 source 或各 field 的值。例：`int.group` 上 monoid 的 note 取在 `group.monoid int.group` 上，化成 `int.monoid`。
- 存着的副本的键与 the Index entries of the named copies (7.3) 随之是 `V t`。
- 已知的损失（第 15 节第 25 项）：parameterized concept instance 上，副本里带着作用在参数上的 projection（如 `group.monoid ?a`）；参数换成一个有 source 的实例之后：
  - `[concept_intro]` 的副本，目标照 view 或实例的项写、交给 `concept_fact` 时碰得到，写在 source 上或已经化简过就碰不到；
  - simp 的副本碰不到，因为 simp 先把目标里的 view 化成 source。

### 6.9 两处排除
两种情形下一部分 note 不导入：原规则或别处保持最新的副本已经管得到。
- `where P = t` 被命令留下（不是下面第三小条那种被丢掉的子句；`P` 是新实例 major chain 上一个 concept 的名字，如 `int.ring` 写的 `monoid = int_mult.monoid`），
  用户的 simp 把 `P` 那个 view 改写到 `t`，且 `t` 化去 major view 的 projection 之后是不带参数、hidden field 是字面 `True` 的 global concept instance 时：
  从 `P` 在 `t` 上的 lookup chain 上各 concept 的 notes 读来的 note 不导入，连同这些 concept 从它们自己的 view 处与 nested concept instance 处得到的 note；
  与 `P` 类型相同的 refinement（如 comm_monoid 对 monoid）照导入。
  - 理由：`t` 是 import site 时，它自己的副本不带前提 q，且保持最新；不是时，用户的 simp 在 `t` 上什么也不改，一般形式就管用。这个 view 等于 `t` 的等式在有新实例的 concept fact 的地方就用得上。
  - 别的 `t`（带参数、带 `if` 子句、任意 structure term）照常导入，不因此给 `t` 另设 import site。
  - `t` 就是这个 view 自己的 family 常量、作用在这个成员自己的参数上时，命令丢掉这条子句，等于没写。这个成员若是 import site，照常导入整条 lookup chain。
- header 的 `where` 整个给出这个 view 的一个 view（它自己也算）、因此有由 projection 的定义式读出的等式的 view 处
  （如 `group_hom.GA`，等式 `group.monoid (group_hom.GA ?h) = monoid_hom.MA (group_hom.monoid_hom ?h)`）：
  只在被给出的那个 view 及其以下各层上（连同这些层经 view 得到的 note）不导入，右边那个 view 处的副本已管得到；
  view 自己的 concept、它与被给出的 view 之间的各层、它在被给出的 view 上的 refinement、被给出的 view 之外的各处照旧导入；没有这种等式的子句照旧全导入。
  view 的这种等式在声明时对派生封闭（类型层文件）：补出的等式左边的那个 view 上同样不导入，右边那个 view 处的副本管得到；
  补出的那个 view 的路径与写出来的那个 view 的一样记。
- 不导入的 note 按它从哪个 concept 的 notes 来判，不按它的项的样子：路径上只有 major view 的 projection 时，是从被排除的那个 view 的 concept 在那个 view 的项上的 lookup chain 上各 concept 的 notes 读来的 note
  （连同这些 concept 从 view 处与 nested concept instance 处得到的）；路径经过带名字的 view 的 projection 时，是依次在这些 view 处做出、最初读自那样一个 concept 的 notes 的 note。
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
- 进 intro table 的副本只来自两处：`use_concept`；自动导入时带 `[concept_export]` 的 `[concept_intro]` 副本（4.3）。
- 副本作为 fact 可以有名字（3.2），但 intro table 的条目不记这个名字。在 theory 上经系统登记规则的入口进 intro table，不经用户的 attribute；
  在证明上下文里（`use_concept`）挂 attribute `[concept_intro]`（4.3）。
  两处都先去掉副本上原规则的 name hint：intro table 记下规则登记时的名字，而副本与原规则说的不是同一件事（B 区文件：导入的副本没有名字）。
  用到这种规则的推导写成证明文本时用 `[[concept_fact "P"]]`。
- 安全标记照原规则：原规则写了 `!` 的是用户给的安全，否则是不安全的。标了 `[concept_export]` 的副本是否登记见 4.3。
- 位置记做出这条副本的那条命令的；合并 theory 时做出的没有位置。
- 一次导入调用通常登记一次；要处理的 notes 里有删除 note 时，在每条删除之前各登记一次。
- 每条副本登记时带着 `through_body` 标记的值，与这一处由它做出的 note 相同（4.3）。
- 登记时的拆与 activation 照 B 区对系统登记的规则的规矩：带不带 concept 前提都拆、都 activation；带前提的副本拆出的每条带着副本的前提；
  只进 intro table，不起名；表里已有一模一样的规则时不再拆；受 `concept_extraction_limit` 管。【以 B 区文件为准】
  【待定：合并时补齐里的登记受哪个上限值管、被拦下时提示出在哪里；`of_concept`、xOF 在证明里现做的副本登记被拦下时印不印提示（与 B 区一起定）】

### 7.3 存着的副本
- 每个 import site 存下它声明过的每条副本 (the copy as made; what inner attributes declared after a change of the statement is
  on the theorem at hand, which is not stored, 3.2)，键是：
  - import site；
  - 用来填规则第一条 concept 前提的那条 fact 的 structure term。祖先的 note 与 view 处做出的 note 是 `V t`；
    nested concept instance 处做出的 note 是这条 note 落在的那个项代入这一处之后的样子，如 `group.sub int.group ?H`；
  - 原规则的命题, as its note has it (a rule written in a theory with its concept premise moved to the front, 3.7; a rule with
    the tag `forward_format` with its first concept premise in front, 3.3).
  - The structure term stands in the key with its variables by the order in which they occur, not by their names: two notes of one rule
    can name a parameter of the site differently (section 15 item 53), and a deletion has to reach the copy of either.
- What a site holds, and why:
  - the copy of a note that declares an addition at the site, so that a later deletion reaches it (4.6), and that
    `use_concept` sees what the site declared (9);
  - the copy of a note with inner attributes, on which an inner deletion acts (3.2);
  - no copy held only because the lemma is marked or its addition is on hold: no reader needs it.
  - Plan `of_concept_make_now_20261229` 1.4 (`stored_copies_necessity_20261229/decision_fable.md` 2.3); the owner 2026-12-29:
    「可以，照 Fable 的结论写，第 4 条也保留」. The corner this has: section 15 item 62.
- 有名字的副本另按 fact 记全名。
  - The Index of the named copies: by the proposition of the rule as its note has it, the site, the structure term of the key
    and the name. A name gets its entry for a key where it is bound, and only where the theorem bound states the copy of that
    key, up to the names of schematic variables (what inner attributes left may not).
  - One function looks a rule up in it, `Concept_Import.name_of_copy`: the rule as its note has it, its first concept premise
    filled by the fact given; the nearest site along the parent edges, the most specific structure term. Its callers:
    Sledgehammer's trigger, the semantic search, the record of uses (plan 1.5).
- 存着的副本里可以有 `trans`、`sym` 的添加什么都没加的（Calculation 已有能推出它的规则，4.4）：它照样存、照样起名（第 15 节第 39 项）。

### 7.4 有名字的副本的名字
- 这一节对 3.2 的全部有名字的副本一样适用，标没标 `[concept_export]` 都一样。
  "A named copy" here and in section 9 and 10.5 is the theorem under the name: for a lemma with inner attributes, what the list
  left (3.2), not the copy that the site keeps.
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
  - view 处，所在的 concept；nested concept instance 处，所在的 concept 与实例自己；
  - global concept instance 处，实例自己。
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
  - 后一处声明之前已经绑好的名字仍归前一处。
- 经 view 到达的副本：`E` 那一节取有这个 view 的 concept，以下照它在 view 处的名字，连同哪几节必写
  （`M` 上经 `ring.add` 来的 monoid 的 `assoc` 叫 `M.ring.add.monoid.assoc`）。
  nested concept instance 处做出的 note 在所在 concept 的 import site 上的副本同理：`int.group` 上经 `sub` 来的 group 的 `foo` 叫 `int.group.group.sub.group.foo`，
  短名是 `int.group.sub.group.foo` 与 `int.group.sub.foo`（`sub` 那一节必写，两个 `group` 可省）。
- `E` 以下各节照原 fact 的 binding 保留，连同哪几节必写，不从全名重新拼。
  事后的 `declare foo [concept_export]`（note 的 binding 是空的）取定理 name hint 的名字那一部分（不带序号）的最后一节：
  `gl` 得 `int.group.group.gl`，块里的 lemma `foo` 得 `int.group.group.foo`。
- lookup chain 不是一条线时，每个 concept 排在它所有祖先之前（先后归 A 区）。一次调用里从最具体的 concept 往下定必写与否，登记仍从根到叶。
- 在 `context X` 里写 `E.fact`：X 有这条 fact 的有名字的副本时指副本 (the theorem under the name, 7.4)，没有时指 E 自己的那条；要 E 自己的那条就写带 theory 名的名字（C 区文件 11.5）。

### 7.5 Withheld declarations as template rules
- An import site registers a copy with a withheld declaration (section 5) as a template rule of the package `contrib/template_rules`
  (`TEMPLATE_RULE_PLAN.md`); the rule's attribute list is the withheld declarations as they go with the copy (4.6).
  At a fact on the substructure to which the templates are applied, the package makes the instance and applies the list to it.
  - Example: `closed [simp, intro]` of semigroup is withheld at `group.sub`, whose carrier is the parameter `H`. The fact `K: group (G.sub N)`, given to
    `apply_templates` or noted where `auto_apply_templates` is on, gives `K.closed: x ∈ N ⟹ y ∈ N ⟹ x ⊗⇘G⇙ y ∈ N`, a simp and an intro rule.
  - The attributes are applied as written; no test is asked of an instance.
- **Which are registered.** What a pattern withholds, and what the direction check withholds where the copy shows its structure (「看不出结构的」 in section 5)
  or where no rule from before does what the copy does.
  - The last is asked by 「需不需要」 (section 5), with the rule as written as the general form, and with each rule that the note's own site compared its rule with.
    So `carrier ≠ {}` of a monoid, declared `[simp]`, gives `H ≠ {}` at the fact `subgroup H`: `carrier ?S = {}` does not meet a goal that has the bare `H`.
  - Any other copy that only the check withholds would repeat at each fact what a rule from before gives: it is only withheld.
- **Which site registers.** The first on the way of the note that withholds the declaration. A later site registers nothing for a note
  whose own site withheld it, by the question that finds the general form ("Which rule stands as the general form", section 5).
  Nothing is registered in a proof (`use_concept`, `of_concept`), nor at a concept's own structure variable (3.9).
- **The trigger premise**, at whose facts the rule is instantiated: the first concept premise of the copy such that
  - with its variables left out the two tests do not withhold the declaration, and
  - a match gives a value to every other variable, of terms and of types, of the concept premises.

  Where a pattern without a variable named `?var_…` or `?bare_var_…` withholds the declaration, which nothing lifts, it is the first concept premise
  with every term variable of the concept premises. Without such a premise nothing is registered.
  - It is the premise q at the usual site. At a view it can be a later one: `⟦wv ?S; concept (wm.cut (wv.av ?S) ?K); …⟧ ⟹ … ∈ ?K` is triggered by its second.
  - Only a match gives a value here. A premise of the rule's own before the concept premise, which determines a variable for a declared copy
    (condition 1 of 「看不出结构的」, section 5), does not: an instance gets its declarations without a test,
    and the tool would take the variable from every fact at hand, at every goal.
    So the copy of `subgroup_mem [simp]: x ∈ H ⟹ subgroup H ⟹ x ∈ carrier` at `group.subgroup`,
    `⟦concept (subgroup⇘?S⇙ ?Ha); ?x ∈ ?H; group (subgroup⇘subgroup⇘?S⇙ ?Ha⇙ ?H)⟧ ⟹ ?x ∈ ?Ha`, is triggered by its third premise:
    the fact `group (subgroup⇘subgroup N⇙ A)` gives `?x ∈ A ⟹ ?x ∈ N`; the fact `subgroup N` gives no instance of it.
- **One rule for one copy and trigger premise.** Its list has all declarations that the site holds as withheld for them, whichever note gave them.
  - After the notes of a call the lists that no longer stand are taken back and the one that stands is registered, also where it was registered before:
    a declaration made again brings a rule back that the user has deleted with `[template del]`.
  - A `[template […]]` that the user writes on the copy with another list is a rule of its own and is left alone.
  - The registrations of a call come after all its other steps. On a theory they are made together, so a fact that the theory has recorded
    is handed over once for all of them; it gets the instances of a rule that is declared after it.
- **A deletion** of the rule of the concept (`declare (in semigroup) closed [simp del]`) reaches the withheld declarations with its key, by the tools of the handlers (4.1):
  - it ends a declaration all of whose tools it has, together with the deletions already kept with that declaration;
  - where it has some of them it is kept with the declaration and follows it in the list;
  - where it has none, nothing changes.

  So `[simp, intro]` becomes `[intro]`; `[iff]` becomes `[iff, simp del]`, and with `rule del` after that there is no rule.
  A declaration made again stands afresh. Instances already made stay.
- **Names.** The rule carries the name by which 7.4 binds the copy below the prefix of a place, so an instance at `K` has the name that `use_concept K:` gives the copy.
  It also has the variables of that copy by the same names (6.4 step 5), so the instances that two sites give of one rule at one fact are one proposition.
  The i-th copy of a fact of several theorems gets `_i`. Of several names that notes give one copy the first stays; a copy without a name takes the first that comes.
- **Merges.** The merged theory has the template rules of all parents. Where their lists differ a copy has two rules,
  until the site next registers it: that takes both back and registers one list with the declarations of both.
- **Not there yet:** concept hands to the templates neither the concept facts that its own extraction derives nor those of a theory's table
  (zone B's step, decided; "待定" item 7). Until then an instance comes only at a fact that `auto_apply_templates`, `apply_templates` or
  `template_instantiation` hands over, and the instance context of the substructure has none by itself.
- Implemented: section 14 item 16. Decisions, reasons and measurements: plan `CONCEPT_E_DIRECTION_PLAN.md` section 9.

## 8. 保持最新

### 8.1 规矩
- 每个 import site 从声明时起就读到它该取的全部 notes；后来添的也一样。带 `through_body` 标记的 note 不到 nested concept instance 上（3.5）。
- 这一条切断所有的环：规则只经 view 传时总是从先声明的 concept 到后声明的，走不回来；能往回带的只有 nested concept instance，而一条规则至多经过一个。
  这依赖"note 只有三条来路"（3.3）；以后若加第四条要重新核。
  - theory 层写的规则进的是它那条 concept 前提的 concept 自己的 notes，与 `lemma (in C)` 一样，不是新的一条来路。
  - 块在 concept 自己的结构变量上导入不记 note。

### 8.2 当场
- concept 多了一条 note 时，在同一条命令里处理到读这个 concept 的 notes 的每个 import site。多一条 note 的情形：
  新 lemma；块里或 `(in C)` 的 `declare`；事后的 `[concept_export]`；theory 层写的、形状合适或已经是 note 的规则（3.7）。
- view 与 nested concept instance 处的副本按 3.4、3.5 成为所在 concept 的新 note，接着处理到它的每个 import site，一层层传下去。
- 删除同样跟到：有 handler 的声明的删除（3.7 列的那几种，extended cong 的删除在内），写在块里的与写在 theory 层的都算（3.7）。
  它在 view 与 nested concept instance 处也按 4.6 记成所在 concept 的一条 note，一层层传下去，以后的 import site 与合并时补齐也读得到它。

### 8.3 哪些声明算
- 块里做的声明都算（`concept … begin … end`、`context C`、`(in C)`）。
- theory 层写的规则，形状合适或已经是 note 的算（3.7）；其余的不算，改的只是这条规则本身。
- theory 层写的删除不判形状，照 3.7 的"找哪些 note"找 note；被删的规则没有 concept 前提时什么都找不到。
- theory 层写的、形状合适或已经是 note 的规则上的 `[concept_export]` 也算（3.2、3.7）。

### 8.4 合并时补齐
- 一个 theory 导入了几个互不导入的 theory 时（一个加了规则，一个声明了实例），在它开头把各 import site 没处理过的 note 处理掉。
  这样做出的 note 又是所在 concept 的新 note，像当场一样一层层传下去，直到不再有新 note。
  【待定：合并时补齐里的登记受哪个上限值管、被拦下时提示出在哪里（与 B 区一起定）】
- The catch-up at the beginning is made once for a theory. After it no note waits at any site until the first command, since
  whatever adds a note or a site completes the sites in the same step (8.1, 8.2). `Theory.at_begin` asks its functions again
  whenever one of them has changed the theory; the theory is marked, so that a later ask is one look-up.
  - The template rules' completion, registered in `Concept.thy` behind this function, relies on that sentence (concept B3,
    B2); a way of adding a note or a site without completing the sites is to be told to them first.
  - Plan `concept_E_import/sites_test_at_begin_20261229/SITES_TEST_AT_BEGIN_PLAN.md` (its decision `decision_fable.md`; the
    owner's 「可以」, 2026-12-29); `contrib/concept` 83dd824.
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
  A pattern declared or removed later with `concept_import_too_general` (section 5) causes no new judgement either.
- 后果：等式出现之后才变得需要的副本没有（写 `r[of_concept "P"]` 拿得到它现在的形式）；已经存着的副本停在早先的形式。
- 它发生在两种写法上：
  - 一个实例的等式，左边写的是另一个不相干的实例；
  - 同一个 family 里后声明的成员的等式，左边写的是它与先声明的成员共用的那个 view
    （如 `rewrites "Units int.monoid = …"` 写在后声明的 `int.comm_monoid` 上，先声明的 `int.group` 处的副本不跟着变）。
    补救是把带等式的那个成员声明在用到这个 view 的成员之前。

### 8.6 记什么
- 块里存下的 fact 每一次记成 note，按一般形式第一条前提的 concept 归档；记下时得到一个序号作身份。
  header note、header `assumes`、theory 层写的规则与它们的删除 note 也在记下时各得一个序号。
- view 或 nested concept instance 处做出的 note，身份是"做出它的那个 import site，加上它来自的那条 note 的身份"；
  import site 按名字认，所以同一条 note 在互不导入的两个 theory 里各做一遍时身份相同。
  合并 theory 时各 concept 的 notes 按身份取并集；同一身份下两边的定理不同时，留合并时排在前面的那个 theory 的。
- 不是 concept 自己的规则的 note 另记：它的原规则；它落在的那个项，照所在 concept 的变量写（`ring.add ?S`，或 `group.sub ?G ?H`）；`through_body` 标记。
- 每个 import site 取了哪些组、各经哪条路径（读这一组的那一处与它从哪个 concept 的 notes 读）。
  每个 import site 在声明时记下它 lookup chain 上的各组，连同链上各 concept 已经记下的组（nested concept instance 处不记带 `through_body` 的组）；
  所以两条路径到达同一组时，不论当时有没有规则，都是先到的那条取着。
  - A group that reaches the lookup chain of an import site through a merge of theories, with no note of it (one parent
    declares a nested concept instance, the other the site), is not recorded at the beginning of the merged theory, where only
    notes are caught up (8.4). The next call that completes the sites records it, before a note of the group is read there;
    nothing reads the record before. The way recorded is the same whenever it is recorded: as structure terms are compared
    today (section 14 item 7), the term of such a group names the site that reads it and the site whose notes it reads.
    (`concept_E_import/group_record_at_merge_20261229/decision_fable.md`: run in six worlds, nothing differs; no change.)
- 一个 concept 的各 view 与其中是 import site 的各 nested concept instance 共用一份"取了哪些组"的记录。global concept instance 各自记。
- 一条 note 有效，要它的身份里每一步都合记录：它进它所属的 concept 的 notes 走的路径就是这个 concept 为它的组记下的那一条，
  并且它由之做出的那条 note 也有效，一直追到 concept 自己的规则。每一处只读有效的 note。
- 每个 import site 处理过的 note 的集合，与因记录而放过的 note 的集合；合并时处理过的取并集，放过的取交集（只一边放过的在合并后的记录下重判一次）。
  一边没有这个 import site，算它在那一边什么都没放过。
- Each import site keeps a cursor (section 14 item 2): how far it has read the notes of each concept of its lookup chain, and the
  groups recorded at the other concepts of its host's chain and at the concepts of its own chain. The groups recorded at its
  destination it reads in full at every visit. A visit reads only what has come since; where no note and no group of its own
  lookup chain has come, the site is passed over after a comparison of counts.
  - A merge of theories keeps the cursor of a site that both theories hold unchanged and forgets it at any other site, which is
    then read in full once.
- 合并时同一组在两边经不同的路径取到：留排在前面的 theory 的路径，以后的 note 走它；另一边已经声明、已经起名的副本照旧留着。
  "只有一份副本、一个名字"说的是一条 theory 链上的先后。
- 当场与合并时补齐只沿记下的路径处理新 note；以后才第一次到达一个 import site 的路径照"同一组不重复做"（第 5 节）与这一处已有的组比，再记下。

## 9. 证明里的导入：`use_concept`

- `use_concept K: "P" 证明` 等于 `have K [extract_concepts]: "P" 证明`，再在 `P` 说的 structure term 上导入，效果到当前证明块结束。
  `P` 是一条 concept fact，如 `"group (G.sub H)"`。像 `interpret` 一样，`P` 是交给用户证的目标，证完才导入。
- 例：`sub` 的 carrier 与乘法按声明展开时，`use_concept "group (G.sub H)" by concept_fact` 之后，`a ∈ H ⟹ b ∈ H ⟹ a ⊗ b ∈ H` 这类目标 `simp` 证得出。
  `use_concept` 不改变字段的开关。不展开的字段在副本里仍写成 selector；证明里手动展开了目标，单条规则也要展开时写 `foo[of_concept "…", unfolded x.f]`。
- 带 `[extract_concepts]` 是因为判据把没有变样的规则留给原规则：原规则的 concept 前提要在这个证明块里证得出。
- 可以写几条命题，就是几个目标。一个前缀只管一条命题：几条都要起名时写 `use_concept K1: "P1" and K2: "P2"`；
  一个前缀后面跟几条命题时报错（文案在第 13 节）。不写前缀时可以连写几条，那时什么都不起名。
- 导入的是：对 lookup chain 各 concept 的 notes 里每条带声明的 note `r`（写了前缀时连同有名字的 note），用做副本的那一个函数从这条 note 与证出的那条 fact 现做的副本
  （即 `r[xOF 证出的那条 fact]` 交回的那一条）；
  通过判据的照原声明放进证明上下文（由 handler 的 `declare` 在证明上下文上做），不出"重复声明"的 warning。
  `[concept_intro]` 的副本挂 attribute `[concept_intro]`，进这个证明上下文的 intro table。
- 一次 `use_concept` 是一次调用：添加与删除照 note 的先后生效；删除作用在这次调用里已经声明的副本上，按 structure term 与原规则的命题找。证明上下文里不另存副本。
- 例：monoid 里先有 `r_one [simp]`、后来写了 `declare r_one [simp del]`。若 `use_concept` 在这里需要并声明了 `r_one` 的副本，随后就把它删掉，与 `interpret` 重放这两条 note 的结果一样。
- `[concept_intro del]` 在证明里不起作用：concept 里已经删掉的 `[concept_intro]` 规则，它的副本在这个证明块里留到块结束。
- 名字：证出的 fact 像 `have` 的结果一样留在上下文里；写了前缀 `K` 时它叫 `K`，有名字的副本照 3.2 绑在 `K` 下，与 theory 层的 import site 相同：
  哪些 fact 起名照 3.2（标了 `[concept_export]` 的不看判据，与标记一起写的声明全挂），叫 `K.foo`。在同一个证明里再写一次 `K` 时，后一次的盖住前一次的，与 `have` 一样。
  按处理到的组绑：被跳过的组里的 lemma 不绑，一组都没有处理时只绑 `K`。
  不写前缀时什么都不起名，`[concept_export]` 的 lemma 与别的规则一样看判据，写在标记参数里的 attribute 仍照写的挂（3.2）；要按名字引用一条副本写 `r[of_concept "P"]`。
  It gives the copy made at `P` (10.3), which is what this call declared where `P` is the fact it proved.
- 例：`use_concept K1: "group (G.sub H)"` 之后写 `use_concept K2: "comm_group (G.sub H)"`，group 的 lemma `foo` 的副本叫 `K1.foo`，没有 `K2.foo`。
- 哪些组不搬（都不报错，目标仍要证）：
  - structure term 是变量（`use_concept "group G"`）：原规则在变量上本来就对得上。
  - 这一组在 theory 层的某个 import site 处理过，structure term 与写出的相同 (up to the names of schematic variables)（如 `int.group`；副本带前提 q 的 import site 如 `f` 同样）。
  - 写出的 structure term 只是那一处 structure term 的实例、那一处的副本又不带前提 q 时（如 `int_mod` 是 import site，写 `use_concept "ring (int_mod 5)"`），按 note 判：
    那一处存着副本、并且这条 note 里 handler 管的声明它都声明了的 note 不搬，其余照常搬；带删除的 note 与带前缀的调用里有名字的 note 照常搬。
    不能整组跳过：那一处是照带 `?n` 的形式判的，有的副本在那里不声明、在 `int_mod 5` 上却该声明。
  - 这一组在这个证明块或包着它的证明块里被更早的 `use_concept` 处理过 (the same concept, the structure term the same up to the names
    of schematic variables)；处理过的组记在证明上下文里，lookup chain 上各 concept 的组一并记下：
    `"group (G.sub H)"` 之后再写 `"comm_group (G.sub H)"`，group 与 monoid 的规则不重搬。
    An earlier call on a more general term does not count as having processed the group: where a later call writes an instance of
    it, the group is carried as usual and the criterion judges it again on the term written.
- 除此之外 lookup chain 各 concept 的 notes 全部搬，带 `through_body` 的 note 也搬，structure term 是 nested concept instance 的项时同样。
  例：`group.sub` 是 import site 时，`use_concept "group (G.sub H)"` 除了 group 的规则在 `G.sub H` 上的形式，
  还搬来讲 `G.sub H` 的子群的那些规则（前提是 `concept (group.sub (G.sub H) ?K)`），与一个 global 的 group 实例得到的一样；
  What is withheld at `group.sub` and stays there (3.5) is no note of group and is not among them:
  for closure on `K`, `use_concept "group (group.sub (G.sub H) K)"`.
- 声明都挂完之后做一次 assumption destruction，让证明里 `[concept_intro]` 拆出的东西进查找表；不为此把副本记成 fact。
- 一次 `use_concept` 里拆 fact 的几处：做副本的上下文里（6.3 第 4 步；只在需要时才拆，本节末）；
  判据在证明的上下文里问时（第 5 节，上限是 `concept_extraction_limit_in_nested`）；`[extract_concepts]` 与挂完声明之后的那一次（上限归 B 区文件）。
- `use_concept` 不建立 import site，不随以后新加的 note 补齐。
- notation：`use_concept` 自己不为 notation 做任何事；带下标的写法（`x *⇘G.sub H⇙ y`）照旧可用；
  要在证明块余下的部分用不带下标的符号，用户在命题里写 mark `⟦structure⟧`（D 区文件）。
- 副本在调用时现做；不预先存带变量的副本再代入，也不重用早先调用做过的副本。时间上的代价在第 15 节第 9 项。
- 只在需要时才拆 fact：`use_concept`、`of_concept` 与 xOF 交来的 fact 没有前提、也没有 schematic 的项变量与类型变量时，先不拆它；
  做副本时一旦有一条规则的改写要启动搜索，才拆，从那条规则起照常做。没有规则要搜索的调用，拆 fact 整步省掉。
  A theory-level import site does not take this route: all its copies are made in the context taken apart; only a call that makes no
  copy at the site does not take its fact apart (6.3 step 4).
  - 保证：用户得到的定理、声明、名字，以及 trace 选项之外的所有消息，与先拆时相同；
    trace 选项之下打印的是实际做了的工作（被跳过的步骤不打印，被多做一遍的打印两遍）。
  - 唯一的例外：拆 fact 以 interrupt 以外的异常结束（ML 代码的 bug）时，不需要搜索的调用照常成功。
    So does a theory-level call that makes no copy at the site.
- ML 函数 `Concept_Import.import_facts`（`contrib/concept` 93e7ae4）只做导入，不管证明：fact 已在上下文里，也已经过 `extract_concepts`。
  它照次序在各条 fact 上做本节的导入，全部做完之后做一次 assumption destruction。`use_concept` 证完之后也调它；AoA 的 `Have` 要用它（INDEX 7.4）。
  - 类型：`(binding option * Position.T * thm) list -> Proof.context -> (string * thm list) list * Proof.context`。
    每条给前缀（`NONE` 是不写前缀）、报错时指出的位置与 fact。
  - 它不再对这些 fact 做 `extract_concepts`；做副本时只在需要时才拆，同上一条。
  - 交回这次绑定的副本，照绑定的次序：全名（如 `local.K.group.foo`）与定理，就是 `Proof_Context.note_thms` 给的。
    不写前缀的 fact、没有组可搬的 fact 都没有绑定。
  - 不写前缀的一次也算处理过那些组：之后再带前缀在同一组上导入，什么都不绑。
  - 两条 fact 用同一个前缀时，两次的绑定都交回，名字指后一次的定理。

## 10. `of_concept` 与 xOF

### 10.1 是什么
- `r[of_concept "P"]`：`P` 是一个 concept fact 的项，如 `"group int.group"`。先用 `concept_fact` 在调用处的上下文里证出 `P`
  （那里的假设用得上，证出的定理可以带 hyps），再照 xOF 的做法用这条 fact 去填 `r` 的第一条 concept 前提。
  结果是 `r` 在 `P` 说的那个 structure term 上的副本，由做副本的函数做出。
- 它是一个 rule attribute：一条定理进、一条定理出，不改任何上下文。
- A lemma stored without the block's premise by `no_concept_axiom` (3.3) is taken as it is stored, as by xOF: with another
  concept premise first, that one is filled; `r[of_concept "C t"]` does not give its copy at `t`. The owner 2027-01-02 (relayed by
  A2): 「建议做法2，当我们决定在导出时自动消前提时就已经接受了"写证明的人得先知道一条引理有没有被去掉前提"」,
  「这也就包括了甚至是否应该写 of_concept 这个 attribute」.
  - So the sentences that name `of_concept "P"` as the way to a copy (3.2, 3.5, 4.3, 8.5, 10.4, section 15 items 1, 8, 17, 18)
    do not hold for such a rule. The dynamic import, which names a copy by this text, offers none of such a rule on a
    structure in another writing; a copy that a site has by a name is still found (7.3).【待定：told to the owner 2027-01-02;
    he accepts it or asks for a remedy】
- 证到只剩条件时不报错，交回 `条件 ⟹ P`：条件的解唯一时一条条件一条前提，几个方案时各方案共有的各作一条前提，其余用 `∧`、`∨` 连；
  这些前提照 xOF 的做法成为副本的前提（开头；规则带 `forward_format` 标签时在主前提之后，6.4）。证 `P` 的报错与 warning 由 `concept_fact` 的证明入口出（与 `[[concept_fact "P"]]` 相同）。
- `P` 可以带自己的 schematic 变量；搜索不实例化它们，只用对任意值都成立的规则证，关不掉的条件留作前提。
- xOF 与 `of_concept` 给出同一条定理：`r[of_concept "P"]` 就是 `r[xOF th]`，`th` 是一条证出 `P` 的 fact。
  填完之后的改写两者相同，用同一个函数。
  Both make the copy now, in the current theory; neither hands back a copy that a site holds (10.3).
- fact 名的写法归 xOF（`r[xOF int.group]`）；`of_concept` 只收 concept fact 的项，不收 fact 名，也不收裸的 structure term。
- 填前提时，xOF 与 `of_concept` 沿 concept 的定义走，也沿 user-registered entailment 走，与搜索用同一步。
  例：登记了 `cc: cyc ?G ⟹ comm_group ?G`，有 `h: cyc Z7` 与 `T: comm_group ?G ⟹ P ?G` 时，`T[xOF h]` 得到 `P Z7`。
- `of_concept` 同时是一个保留的 fact 名（`group.sub.of_concept`）；fact 与 attribute 不在一个名字空间。

### 10.2 xOF 怎样填
- 位置 `k`：用户给的 concept fact 碰上规则的 concept 前提的位置里，最左边的那一个；没有这样的位置时 xOF 不改写。
- 其余位置先填：concept 前提只填不改写，别的照 `OF`；用户的 fact 碰到的都是规则写出来的样子。
- 位置 `k` 最后填，经做副本的函数：
  - It makes the copy now; filling and rewriting are done in one step, and the whole theorem is rewritten once, at the end.
  - Where it gives nothing, the position is filled as by `OF`, as it stands.
- xOF keeps the case names and `consumes` at every position (design A 8, `contrib/concept` 34f8984), and the copy copies those
  of the rule handed in, so `r[xOF a th]` carries them as `r[xOF th]` and `of_concept` do (run: `two[xOF f]`, `t_un[xOF pa0 f]`);
  `consumes` follows the positions as in 6.4 step 5. No result of xOF has a name hint, whichever positions were filled (10.3).
- 【xOF 的其余部分以 A 区文件为准】

### 10.3 The copy made now
- `r[of_concept "P"]`, `r[xOF th]` and `r[of_concept _]` give the copy made now: by the function that makes copies, from the fact
  given, in the current theory, without the criterion and without an error. They never hand back a copy that a site holds.
  - Plan `concept_E_import/of_concept_make_now_20261229/OF_CONCEPT_MAKE_NOW_PLAN.md` 1.1; the owner 2026-12-29:
    「我认为 of_concept, xOF 就是应该给新的样子」, 「我现在有点反对 of_concept 复用它这种一般的设计」; `contrib/concept` 0be96bc.
- So the copy has today's form:
  - after a later `[concept_import_simp]` rule or `rewrites` equation, the form that it gives;
  - at `int_mod 5`, the copy at `int_mod 5`, not one with `?n`;
  - at a site with a premise q, the copy made at the fact given. In a proof after `use_concept "ring (int_mod 5)"` too,
    `r[of_concept "P"]` gives the copy made at `P`.
- A copy that a site declared is reached by its name (10.4; the names: 3.2, 7.4).
- The theorem given has no name hint. A name hint says which fact a theorem is, and the copy is not the fact `r`. (Decided; not
  built yet.)
  - This holds for `r[of_concept "P"]`, `r[of_concept _]` and `r[xOF …]`, whichever way the premise was filled. Isabelle's `of`,
    `where` and `OF` leave none either.
  - Where `of_concept _` gives the rule back (10.5 step 0), the rule keeps its own.
  - The function that makes copies still puts the rule's name hint on every copy (6.4 step 5); the two attributes take it off what
    they hand to the text. So a copy that the import declares keeps its name in the simp trace (7.1), and a candidate of the
    trigger keeps the name from which auto_sledgehammer reads its kind.
  - So a copy chained in place (`using r[of_concept "P"]`, `from r[xOF th]`) is a chained fact of Sledgehammer's pool, as `r[of t]`
    is. Sledgehammer takes a chained fact that no name gives only where it has no name hint (`is_useful_unnamed_local_fact`,
    `sledgehammer_fact.ML`).
  - The record of a use reads the rule as it is given to the attribute (10.5 step 3) and does not change.
  - The owner 2027-01-03: 「赞同」; decision `concept_E_import/copy_name_hint_20270102/decision_fable.md`. It changes one point of what he
    adopted with the copy function on 2026-11-22, when `of_concept` still handed back the copy that a site held.
- Kept, as it is no lookup: `r[of_concept _]` on the instance's own named copy, at a site without a premise q, drops the mark of
  the import and gives the rule back (10.5).
- The time: section 15 item 62.

### 10.4 用处
- Deleting a declared copy: by its name, `declare int.group.inv_inv [simp del]`, `declare int.group.foo [rule del]`, at every
  kind of site: with parameters, with a premise q, at a view, after a later `[concept_import_simp]` rule. The name is the
  theorem that was declared (not for a declaration made inside `concept_export` after a change of the statement, 3.2).
  - Plan 1.2; the owner 2026-12-29: 「这是 simp del 的问题，我觉得不是我们的问题」,
    「正确做法是导入应该给 name binding，然后用那个 name binding 去 simp del」.
  - A declared copy without a name (four kinds, section 15 item 62) is deleted by
    `simp del: group.inv_inv[of_concept "group int.group"]` only where the copy made now states what the site declared; else
    Isabelle's warning (`Rewrite rule not in simpset`, `Undeclared classical rule`).
  - "States what was declared" means the same proposition, eta included: Isabelle's `simp del` compares so.
    - It matters only where the copy keeps the structure term itself. `of_concept` keeps that term as written, so the copy at
      `fam {x. P x}` is another proposition than the one at `fam (Collect P)`, also where an import site has declared it.
      Where the rewriting has put values in place of the term, both writings give the same copy.
    - Isabelle's printed text of a function on pairs (`λ(x, y). …`) or of a set of pairs (`{(x, y). …}`) reads back eta-long, so
      it can miss a copy declared from the term. The way out: the copy's name, or the writing it was declared with.
    - Run by concept B1 on 0be96bc and 32fc47a, alike on both (`concept_B1_mepo_2026-12-20/copy_text`); from
      `contrib/concept` cd413f6; design B cost 31.
- 经 view 到达的副本，直接写出那个 structure term：ring 实例 `M` 上 group 的 `inv_inv` 写 `group.inv_inv[of_concept "group (ring.add M)"]`；
  monoid 的 `r_one` 在 `M` 上的两条是 `monoid.r_one[of_concept "ring M"]`（乘法那条）与 `monoid.r_one[of_concept "comm_group (ring.add M)"]`（经加法 view 来的）。
- 查看与引用：`thm`、`using`、`simp only:`、`rule`。
- 在一处多声明一条：`declare group.foo[of_concept "group int.group", simp]`；给它起名：`lemmas foo_int = group.foo[of_concept "group int.group"]`。
  这不动存着的副本；以后的导入若声明同一个命题，工具自己丢掉重复的。
  Without a name given so, the rule has none in the simp trace (section 15 item 70).
- 证明里对假设出来的 structure term：`assume s: "group (group.sub G K)"` 之后写 `group.one_closed[of_concept "group (group.sub G K)"]`，与 `group.one_closed[xOF s]` 相同。
- 拆出实例的条件：同一条假设 `s` 之后写 `group.sub.closed[of_concept "group (group.sub G K)"]` 或 `group.sub.closed[xOF s]`。

### 10.5 `r[of_concept _]` 与 `r[of_concept]`
- The two are equivalent and can be written anywhere: `_` is automatic reasoning on the rule's first concept premise.
  - The owner 2026-12-31: 「我建议改进：`_` 表示自动推理，在 the leading concept premise 的 variables 都确定时就直接调用
    concept_fact，在有 schematic 变量时，优先用 𝒮 其次用手头的 facts 去合一」; the design approved 2027-01-01
    「好的准 of_concept _ 的设计本身」.
  - Decision `concept_E_import/of_concept_bare_20261231/decision_fable.md`, with the review's fix (`review/ruling.md`, concern 1).
- The steps, in order:
  0. `r` has no concept premise, or `r` is the instance's own named copy and the copy there has no premise q: the mark of the
     import is dropped and the rule is given back. This holds at every place.
     - So a definition of a block keeps its structure variable `?𝒮`, first of its variables: for a value of another variable write
       `lead_coeff_def[of _ "p * q"]` or `lead_coeff_def[where p = "p * q"]`, not `[of_concept, of "p * q"]`. The owner
       2027-01-02: 「可以，维持现状」 (asked by concept migration; a prototype that fills `?𝒮` is in
       `concept_E_import/of_concept_block_quotient_20270101/`, section 2, not taken).
  1. 𝒮 first, in a block or an instance context:
     - xOF's filling step (10.2) with the block's or the instance's own concept fact;
     - else what that one fact gives along parent edges and views, fewer rules first (design B 8.2's order within one source);
     - else plain `OF`.

     Where this gives a theorem, that is the result.
  2. Else the premise P is proved by `concept_fact` in the context of the place, as the proof method proves a goal.
     - P without a schematic term variable (type variables do not count, design B 7.2): as `r[of_concept "P"]` (10.1), texts and
       conditions included.
     - P with one, in design B 8.2's order:
       - P as it stands, where the search proves it without conditions;
       - else the first values that a fact at hand gives, by resolution, without a search;
       - else P as it stands with its conditions left, or the error.
  3. The copy made now at what was proved (10.3). The use is recorded as for `of_concept "P"`.
- Facts at hand are design B 8.2's sources:
  - the concept facts of the attribute's context, stated ones newest first, then those that assumption destruction gave;
  - each with what it gives along parent edges and views, fewer rules first.

  Not at hand:
  - a fact only assumed;
  - chained facts and goal premises, since an attribute has no goal;
  - theory facts and `[concept_intro]` rules, which serve only the search.
- Step 2 ends in the same function as `r[of_concept "P"]`, so both writings give one theorem for one premise, also where the copy
  function makes nothing (10.6).
- Three choices made by reuse:
  - conditions left by the search become premises, as with `of_concept "P"`: in front, or in the place of premise i where the
    copy function makes nothing (10.6)【待定：the owner 2027-01-02 leans to full discharge for both `of_concept _` and
    `of_concept "P"`, with a spelling `of_concept?` that keeps conditions, because a user cannot foresee the premise count; the
    library's uses are being counted (`of_concept_bare_20261231/conditions/`)】;
  - where several facts fit, the first in design B 8.2's order wins, without a warning (the owner 2027-01-02 「b 现在的做法可以」);
  - a premise with variables that the search proves for every value without conditions gives the general copy, even where a
    fact at hand fits (the owner 2027-01-02 「c 都可以，你自决」; kept, as the Fable decision and the review chose: it is the
    proof method's order, B 8.2, and the general copy implies the specific one).
- 在 instance context 里，短名 `foo` 可能指原规则，也可能指有名字的副本（7.4）。
  - The two readings of `foo[of_concept _]` give one theorem only where the copy made now states the theorem under the name
    (for a lemma with inner attributes, what the list left, 7.4).
  - They differ after a later rule or equation that changes the copy, for a lemma with an inner list that changes the statement
    (below), and at an instance with a parameter, where the copy made now has `n` fixed and the named copy has `?n`.
  - With an inner list that changes the statement the two readings differ. In the context of an instance the names of a lemma are
    read under the instance first (design C section 17 item 17), so in `context zq` the names `foo`, `pm.foo` and `zq.foo` are one
    theorem, what the list left, and `[of_concept _]` returns it unchanged (with the instance's premise filled where the instance
    has one). The copy without the inner attributes is there the rule's name with the theory, `Thy.pm.foo[of_concept _]`; outside
    the context it is `pm.foo[of_concept "pm zq"]`.
  - In `context zq`, `pm.foo[of_concept "pm zq"]` is an error (`The rule "…" has no concept premise at all`), as for every lemma
    that has a name at the instance, with an inner list or without.
  - Decided in the owner's place by a dedicated Fable agent (`concept_simplicity_audit_2026-12-22/owner_items_2026-12-26/CE5/`),
    the owner's leave to write it 2026-12-28: no code; not taken were `of_concept _` going back to the concept's rule and
    no `pm.`-qualified name at sites.
- 写了命题的 `r[of_concept "P"]` 在没有 concept 前提的 `r` 上照旧报错；有名字的副本还带着另一个结构的 concept 前提时，对得上的 `P` 照常填它。
- 块里按短名取到的是 global form，不自动变换；要本地的形式就写它。
  - What it gives in a block is a copy as everywhere (10.3): instances that the lemma names are written as simp writes them
    (`carrier⇘quotient I⇙` comes back as `carrier⇘quotient⇘add⇙ I⇙`), so `rule` and `OF` may not fit a goal in the lemma's words.
    Then simplify first, or take the long name, `ring.foo[OF R]`.
  - The owner 2027-01-02: 「同意」 to keeping this and changing the user guide only. Not taken: `[of_concept]` in a block that keeps
    the lemma's words, which would make `_` differ from `of_concept "C 𝒮"` and would no longer fit what simp has rewritten.
  - Measured on the ported library (`concept_E_import/of_concept_block_quotient_20270101/simp_first/`, `contrib/concept` bfdb90d): of 525
    block lemmas, 13 do not fit a goal in their own words by `rule foo[of_concept]`; all 13 are proved after simp of the goal or the fact.
- 块里：`_` 指块的 structure term `\<S>`，concept fact 是块的假设；结果用块的假设消掉规则开头的 concept 前提，只带这一个 hyp。
  它与写出项时一样从 theory 建上下文，所以同一条规则在块里各处写 `[of_concept _]` 得到同一条定理，块里嵌套的证明中临时假设出来的东西够不到它。
  This holds wherever step 1 fills the premise, views of `\<S>` included; elsewhere the context of the place counts, as for
  `of_concept "P"`.
- instance context 里：`_` 指这个实例的 structure term `t`。上下文假设的是 `concept t`：
  规则要的是 `concept t`（destruction lemma）时用这条假设本身；要的是 `D t` 时用由它推出、在上下文里绑着的那条。
  实例没有 `if` 子句时上下文不假设东西：`D t` 是实例自己的 fact，`concept t` 由类型层给出。
  例：`closed[of_concept _]` 是 destruction lemma `group.sub.closed` 的本地形式。
- 四种 instance context：
  - `context int.group`（本身是 import site、副本不带前提 q）：`foo` is the named copy, which `[of_concept _]` gives back
    without its mark, so `simp del: foo[of_concept _]` removes the declared copy; the original rule, by its name with the theory
    (`Thy.group.foo[of_concept _]`), gives the copy made now.
    For a lemma with an inner list, `simp del: pm.foo[of_concept _]` in `context zq` removes a simp rule declared after the list's
    last change of the statement (`[symmetric, simp]`); one declared before it (`[simp, symmetric]`) gives Isabelle's warning, and
    the rule's name with the theory, `Thy.pm.foo[of_concept _]`, removes it where the copy made now states it.
  - `context int_mod`（带参数、副本不带前提 q）：the copy made now, at `int_mod n` with `n` fixed; the named copy has `?n`.
  - `context group.sub`（副本带前提 q）：现做，得到固定的项上、不带前提的形式；the declared copy is reached by its name (10.4).
  - `context f`（只带 `if` 子句、没有参数的 global concept instance）：同样现做，得到不带前提的形式；the declared copy is reached
    by its name (10.4).

### 10.6 填不上
- 规则根本没有 concept 前提：报第 13 节的那一句（印规则在 `of_concept` 作用时的陈述）。
- 证出的 fact 的 concept 填不进规则的第一条 concept 前提：与 xOF 同一个填前提的步骤判断，`of_concept` 报第 13 节的那一句，`⌂` 指用户写的项。
  其余填不上的情形（structure term 对不上、证出来的 fact 带条件等）与 xOF 一样照 `OF`；for `of_concept`, how the theorem is put in
  there is the last bullet of this section.
- 这几种都是 attribute 交不出定理的情形，不是为提醒用户另加的检查。
- `r[of_concept _]` that fails: design B 15.1's attribute sentences, with `⌂` at the attribute's name, also in a block and an
  instance context; the refusal of section 13 stays for `of_concept "P"` and xOF. No sentence of its own (the owner 2027-01-02,
  「可以」, to: retire the 13.1 sentence, reuse B 15.1, replace the refusal for `_`, no new sentence).
- Where the copy function makes nothing, `of_concept` puts the proved theorem in by composition without lifting
  (`Drule.comp_no_flatten`, the theorem's conditions kept as premises), as Isabelle does for a fact that states a premise whole;
  where that does not fit, by resolution on the theorem's rule form (`Raw_Simplifier.norm_hhf`, then `RSN`).
  - Plain `OF` leaves a trivial premise there: `hm: (⋀x. good x ⟹ monoid (md x)) ⟹ good 0` with `good ?x ⟹ monoid (md ?x)` gives
    `(⋀x. good x ⟹ good x) ⟹ good 0`; composition gives `good 0`.
  - The owner 2027-01-02 「可以，按这个修法改」; check `concept_E_import/of_concept_bare_20261231/rsn/report_opus.md`.
  - xOF takes the same step first (zone A, the owner 2027-01-02 「赞同，xOF 加上这一步」, as zone A reports;
    `contrib/concept` bfdb90d), so 10.1's "`r[of_concept "P"]` is `r[xOF th]`" holds for such premises too, where the search
    leaves no conditions.
    - Where the search leaves conditions, `th` is `cond ⟹ P`, more than the premise itself, and xOF fills it as OF does (zone A
      2027-01-02: nothing in a fact says which of its premises are conditions); for a premise under `⋀` or with premises the two
      then differ (E1x, E2x, X5x of `Of_Concept_Test`, `contrib/concept` cb5e62c).

## 11. 同一个 family 里两个成员的副本
- family 里成为 import site 的成员，不论是否定义自己的常量，都导入它的整条 lookup chain。哪些成员是 import site，见 2.2、2.4。
- 两个成员都是 import site 时，祖先的 note 取在化成同一个 source 的项上（`int.group` 上 monoid 的 note 取在 `group.monoid int.group` 上，化成 `int.monoid`），
  所以两条副本是同一个命题，后声明的那条被工具自己丢掉。
- 两条只在两种情形不同：
  - 后声明的成员带着自己的 `rewrites` 等式，它那一处的副本用上了这些等式；先声明的成员处的副本不变（8.5）。
  - 后声明的成员的类型变量的 sort 比先声明的窄（family 的成员写在一串 class 上，如先声明的在 `'a::sgm` 上、后声明的在 `'a::monm` 上）：
    后声明那一处的副本是先声明那一处的副本在更窄的 sort 上的特例，命题不同，工具不丢，两条都在；一条规则在它那一层之上每个成为 import site 的成员处各多一份【未签】。
    不在 family 里、用 `where P = t` 接上一层的实例不重做这些副本（6.9），sort 不同时也是这样。

## 12. `rewrites` 子句
- `concept_instance int: group where … rewrites inv_eq [simp]: "m_inv int.group = uminus"`：像 `assumes name [attr]: "…"` 一样可带 binding 名与 attribute，两者都可省。
  绑定名：global 的 `int.group.inv_eq`，nested 的 `C.x.inv_eq`。
- 左边是 parent 的导出常量作用在本实例上（`m_inv`、`Units`、`order`），右边是用户要的具体形式。
  等式可带前提（如 `x ∈ Units ⟹ inv⇘units⇙ x = inv x`）。带参数的实例同样可写，义务在 `if` 之下证。
  What such a premise does in the copies: 6.4 step 3 and section 15 item 60.
- C 区文件判为多余的等式只给 warning、被忽略：不作子目标、不登记 simp、不进 `x.rewrites`，用户给它起的名字也不绑。下面说的"每条"都指留下的等式。
- 每条 `rewrites` 等式一律登记为 simp，不管用户写没写 attribute；用户写的 `[simp]` 多余但照收；别的 attribute 照常可写。
- 一个实例的全部 `rewrites` 等式另绑成一个 fact，名字是 `rewrites`：global 的 `int.group.rewrites`，nested 的 `group.sub.rewrites`。
  留下的等式按书写顺序排成一个列表（多余的不占位置），没起名的单条用 `int.group.rewrites(2)` 引用；单条的名字照旧，两个名字并存。
  用途：`simp del: int.group.rewrites`；Sledgehammer 交证明文本时每条 fact 都有写得出的名字。
- `rewrites` 是外层语法的关键字，但能作 fact 名：写全名不用引号（`thm int.group.rewrites`）；在 `context int.group` 里只写短名时要加引号（`thm "rewrites"`）。
- 用户给 `rewrites` 等式或 `if` 子句起名为 `rewrites` 时，在声明处报错（文案在第 13 节）。
  没写 `rewrites` 子句或等式全被忽略时，不绑这组等式的 fact。不能反过来凭 `x.rewrites` 这个名字判断有没有留下的等式：同名的 fact 可能另有来源。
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
  - 实例的 source 的等式或由 projection 的定义式读出的等式在左边的头上把它改写成别的项时，冲突，在声明时报错；
  - 左边是一个变量经 major chain 上的 projection 取出的 view 时，在声明时报错；
  - 其余照收：左边是实例的 structure term 外面套着 major chain 上的 projection 的等式不另设限制。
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

`use_concept` 的语法错误；一个前缀后面跟了几条命题时也报这一句，`⌂` 指向前缀后面的第二条命题；别的语法错指向解析失败的那个词：

```
Bad syntax⌂. The correct syntax of use_concept is:
  use_concept "group (G.sub H)"
  use_concept K: "group (G.sub H)"
  use_concept K1: "group (G.sub H)" and K2: "group (G.sub J)"
Every name is followed by exactly one proposition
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
凡是导入往副本上挂声明时出的错都接：声明实例、`concept`（view）、块里的 note、theory 层写的规则（3.7）、带名字的 `use_concept`、合并 theory 开头的补齐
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

The description of the attribute `concept_export` (the third argument of its `Attrib.setup`, one string; the owner wrote it and
approved it on 2026-12-27, 「就这么定了」; "component" is the word for a field there, as field is an internal term):

```
A lemma with attribute [concept_export [attributes]] instructs the concept system to instantiate the lemma on the concept instances that need instantiations, apply the attributes to the result, and bind it to the name <instance>.<lemma>. A concept instance typically does not need an instantiation because the lemma should generally cover the instances. Example: a lemma about `monoid.mult ?S ?x ?y` covers an instance about `monoid.mult (group.monoid S) x y`. An exception is that an instance can declare transparent component definitions like `mult = a_const`, in which case `monoid.mult ?S ?x ?y` doesn't cover `a_const x y`, and this is where an instantiation is required to transform the original lemma about `monoid.mult ?S` into `a_const`.
```

`concept_extraction_limit_in_nested` 的说明（全文归 B 区）里列它管的地方，加上这一处：

```
…, on the premises of the goal of concept_fact, and on a fact that use_concept proves, with its premises, when it decides which rules of the concept need a copy there.
```

`del` of a `concept_import_too_general` pattern that is not declared (section 5); the pattern is printed on a line of its own, without quotes.
It is printed as it was read, as Isabelle prints a term pattern (as `find_theorems` prints its patterns), not as it is stored:
`_` under a binder shows with the bound variable, `∀x∈?var_A. _ x`.
The same application of the attribute reaching the visible theory a second time gives no second warning, as with `concept_intro del`.
The four sentences of this attribute in a local context and in a proof are in D 区文件 12.9.

```
Not a declared concept_import_too_general pattern:
_ ∈ ?var_X
```

写进用户文档的两句（合并 theory 时一个分支上的删除；副本被试的先后）。第一句讲写在块里的与写在 theory 层的删除：

- "When one of two theories that do not import each other deletes a declaration of a rule of a concept, for example by `declare (in m) foo [simp del]` in the context of the concept or by `declare m.foo [simp del]` at the top level of the theory, the deletion is not reliable in a theory that imports both: as with any deletion in Isabelle, the declaration comes back from the other theory, here on the rule and on some of its copies and not on others. Write the deletion or the declaration again in the importing theory, whichever is wanted; it then holds for the rule and all its copies."
- "The order in which a tool tries the copies of the rules of a concept is not specified."

（`m`、`foo` 换成文档里例子的名字。）

## 14. 还没有实现的部分与施工次序

下面几件除注明的外是 concept E 做的。第 1 至 4 项、第 8 项与第 10 项已经实现（第 2、3 项改了 concept 的 Isabelle 树），第 2、3、13 项在移植的库上量过（2026-12-31），第 2 项的游标正在做；
第 5 项的对照检查做过了，两步都通过；第 11 至 15 项已经实现；第 6、7、9 项还没有做。

1. `through_body` 标记随副本交给 intro table（4.3、7.2）：已经实现，在由 projection 的定义式读出的等式喂进补全之前交出。
2. theory 层写的规则记成 note（3.7）：已经实现，钩子在 Isabelle 树里（约 8 行）。每条记 note 的命令的时间分成扫 notes 与做副本两部分看：
   - The scan is what the visit of a site does apart from making copies: finding the notes that wait, the recording of groups (8.6),
     offering and marking the notes. It stays under about 10 ms in a command. For that each import site keeps a cursor (8.6):
     decided, being built.
     - No result changes: the same notes are taken and the same groups recorded, by the same ways, in the same order.
     - No index from a concept to the import sites that read its notes: the cursor passes over every visit that an index would,
       and an index does nothing for the groups read at the sites that are visited.
     - The counts are compared at every site in every round. If that comes near the bound on a larger library, they are first taken
       once per round; the index comes only after that.
     - The cost is section 15 item 67.
   - 做副本的时间：改为自动导入前，三个带参数的 import site 上每条合适的声明多 1.6 至 3.7 ms（第 15 节第 21 项）。
   - 写在 theory 层的库上导入时间多 5% 以上也报给作者：这样的库还没有，在第一个这样的库上量。
     Measured 2026-12-31 on the ported library (`library_next_fast`, 22 files, `contrib/concept` 4874779;
     `concept_E_import/library_figures_20261231/report_opus.md`): 17 commands record 17 notes.
     - The hook adds 146–177 ms in all: 99–110 ms in those commands (0.8–18.5 ms each, mostly making 33 copies at body sites, none
       of them declared) and 41–58 ms where later places judge and copy these notes. That is 13–14% of the import time
       (1.0–1.4 s), above the bound; 0.23–0.27% of the library's time (54–77 s).
     - The scan of the notes stays under 1.1 ms everywhere. One instance declaration spends 12.7–14.4 ms in the visits of its
       sites, nearly all of it the recording of groups (8.6), which runs whether a note waits or not.
     - Told to the owner on 2026-12-31; he had a larger library measured before deciding.
     Measured again on the larger library `snapshot_1231` (32 files, about 5000 lines, packages da10632 and af3f4da, tree
     b08de6e; `concept_E_import/library_figures_20261231/snapshot_1231/report_opus.md`): the same 17 notes; the hook adds
     149–154 ms, 1.2–1.3% of the import time (11.8–12.3 s), within the bound; 0.16% of the library's time (93–99 s).
     - The import time there is nearly all block notes (11.0–11.4 s in 362 calls), most of it in the chapters on translations,
       orders, finite products, generated subgroups, powers and actions.
     - The narrow scan stays under 0.5 ms in the hook's commands, but goes over 10 ms in 10–16 commands that import a block's
       notes (at most 21.5–24.6 ms, 60–120 site visits each); with the recording of groups (8.6), 89–90 such commands are over
       10 ms (at most 64.5–67.6 ms). The remedy is the cursor of the first bullet.
     Measured with a prototype of the cursor on the same library (`contrib/concept` 466d9b5, template rules 51e21e9, tree 35cb0a9,
     one run, one session; `concept_E_import/library_figures_20261231/scan/report_revised_opus.md`):
     - Without it: import time 7.98 s, the scan 3.08 s of it; 92 commands over 10 ms, at most 78.8 ms.
     - With it: import time 4.83 s, the scan 0.11 s; at most 2.5 ms in a command. 3036 of the 5954 site visits are passed over.
     - To be measured again on main, where the calls of a round run in parallel.
   - theory 层写的、形状合适或已经是 note 的规则上的 `[concept_export]` 也记在 note 上（3.2）。
   - 块里写的删除也照 3.7 的"找哪些 note"找 note，header note 不另设规矩（3.6）：用的是这一项的找法。
3. 块在 concept 自己的结构变量上导入（3.9）：已经实现。`iff` 的 classical 一半由 Isabelle 树导出一个函数；
   挑出要改写的 note 用类型层随"simp 规则先化成下层的写法"一起给出的那道不改写的检查；改写经做副本的那一个函数（6.1），不另开一条路。
   每条要改写的 fact 超过约 5 ms，或导入时间多 5% 以上，回到统筹补全的会话 concept B2。
   量过的没有超过门槛；导入时间在第一个移植的库上再核。
   On the ported library (2026-12-31, as in item 2): no own note has a redex of its concept's equations, so nothing is rewritten;
   the filter costs 0.5–0.6 ms in all (about 6 µs a note). Nothing goes to concept B2.
4. `[concept_intro]` 的 handler 在所有 import site 上都不为未标记的规则登记副本（4.3）：已经实现。
   - view 与全局实例的对照检查见第 5 项。nested concept instance 处也不登记，理由与代价见 B 32.3、33.3。
     view 处照做 note；`use_concept` 仍按结论的 selector-normalized form 判。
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
      - 丢的是"selector 在实例上的值"的情形：B 区把这种值也喂进补全，然后再做第二步；没丢就不喂，那种 field 列为例外（B 区文件）。
      - 丢了别的目标：那一种 import site 照旧由导入做副本（view 处丢的，导入继续在所在 concept 的各处、view 在内做这些副本）。
      - 都不行时的退路：由 projection 的定义式读出的等式不喂进补全，导入在 view 处照旧做副本，作为两条路报给作者。
6. `use_concept` 命题上的 mark 见 D 区文件。3.8 的 notation table 归 D 区，与导入无关。
7. 判"同一组不重复做"之前把 structure term 用 selector Simpset 改写一次（第 5 节）：第一版照写的样子比。
   Before it is done, decide when a group that a merge brings without a note is recorded (8.6); the worlds S2–S6 of
   `concept_E_import/group_record_at_merge_20261229/` are the cases.
8. `of_concept` and xOF make the copy now (10.3), a site holds what it declares and the copy of a note with inner attributes
   (7.3), and the Index holds the named copies (7.3): implemented, `contrib/concept` 0be96bc (plan
   `concept_E_import/of_concept_make_now_20261229/OF_CONCEPT_MAKE_NOW_PLAN.md`, plan review and code review in that directory).
9. 移植库时查第 15 节第 25 项那种情形多不多：parameterized concept instance 用在有 source 的实例上（如两个群的直积用在 `int.group` 上），副本碰不到目标。
   多就报作者。【待定：结果】
   The ported library has no such instance yet: the products of groups and rings come at a later stage of concept migration,
   which tells zone E when the first is written (2026-12-31).
   On `snapshot_1231` (as in item 2), with its trial products `group_product` and `group_family`:
   - In the material, 3 such uses (`use/goals.thy`, n5, n6, i5): all proved by simp, without any copy; 0 misses.
   - The trial products have opaque clauses, so they get no import site and no copies; 41 laws written at them are proved by the
     rules written at theory level.
   - With every clause made transparent (an agent's variant, not the library's): 34 of 34 laws at the products miss. 11 of 28
     only because the copies keep `fst (a, b)`, `snd (a, b)` and `(a, b) ∈ A × B`, which the user's simp normalises first (the
     fixed rules of 6.6 have no `fst_conv`, `snd_conv`, `mem_Sigma_iff`); the other 17 are this item's loss proper (normal,
     ideal, subgroup, units, the ring's `add`).
   - Reported to the owner on 2026-12-31. How products are written in the end is not settled.
10. extended cong 的规则先于它的关系存下（`[cong "R"]` 在 R 登记之前）：已经实现。cong 的副本照 4.4 用副本形状里的关系读、登记、删除，带下标前提的那一步也是；比较时两条都用一般形式形状里的关系读。
    extended cong 给 `add_extended_cong`、`del_extended_cong`、`covers_extended_cong` 加了与 `read_cong` 一样的关系参数（`SOME R` 照 `[cong "R"]` 读，`NONE` 照已登记的关系读）；关系取 `rule_kind` 给的那一个。
    结论是等式、前提里先有已登记的关系、后有没登记的关系的规则（如 `ueqx x x' ⟹ ueqy y y' ⟹ op x y = op x' y'`，ueqy 没登记）：
    `rule_kind` 给第一条前提的关系 ueqx；照它读时，没登记的那条前提按形状读，副本的存下、登记、删除与别的一样。
11. 实例按第 2 节在声明时自动导入，按实例自己的名字记 import site。已实现；`rewrites` 是否保留了等式由实例声明直接传给导入。
12. 有名字的副本与固定规则，次序如下；四个小项都已经实现：
    1. 类型层把 6.6 的固定规则放进 selector Simpset 的初值、改快速检查、给出 `meta_true_conv`；各区随之改的测试进同一个提交。【以类型层文件为准】
    2. E：`[concept_import_simp]` 改为直接增删 selector Simpset 的规则，它自己那张 simpset 与做副本时的合并去掉；6.4 第 3 步删 `True` 前提，`consumes`、case 名照位置改；第 5 节的两条不挂。
       补全跟上加进来的规则（6.6，B 区文件 33.6）由 B 区另一个提交做，已经实现。
    3. E：有名字的副本照 3.2、7.4 起名，`use_concept K:` 同样；挂声明加上第 5 节"看得出结构"的两条。
    4. E：`[concept_export]` 的 attribute 参数（3.2）：implemented (`contrib/concept` ee26232, concept B2; the theory-level part in the
       concept Isabelle tree 033dd4e; plan `CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md`).
13. Calculation 的 `trans`、`sym` 的 handler（3.1、4.4）：已经实现（`contrib/concept` bdd70a7，concept B2 做；计划 `CONCEPT_IMPORT_TRANS_SYM_PLAN.md`）。
    13 个测试 session 上量不出时间差（第 15 节第 37 项）；副本的条数在第一个移植的库上数（第 15 节第 46、47 项）。
    On the ported library (2026-12-31, as in item 2): 0. Its 8 `[trans]` and 4 `[sym]` rules are written at theory level without
    a concept premise, so none is a note.
    `also`、`finally` 按 B 10 处理 concept 前提（那份计划的 Part B）另做，归 B 区文件。
14. 声明 source 参数里的值随副本走（4.6）：已经实现（`contrib/concept` e55deb3，concept B2 做；计划 `CONCEPT_IMPORT_ARGUMENT_MORPHISM_PLAN.md`）。
    `concept_package.ML` 里把值统一成 index 0 变量的那一步归 A 区文件。代价在第 15 节第 48 至 56 项。
15. The two tests of section 5, the direction check and the pattern test, with the attribute `concept_import_too_general`
    (what follows from them is in 2.3, 3.2, 3.4, 3.5, 3.9, 4.1, 8.5, section 9, 10.4, 13.1 and INDEX 2.3): implemented (`contrib/concept` 92e8c2b, 2026-12-27).
    The author adopted the direction check on 2026-12-24 and proposed the patterns on 2026-12-25;
    plan `CONCEPT_E_DIRECTION_PLAN.md` (the reviews in its status, the trials and measurements in its section 8, the gate and its outcome in section 7).
    The costs are section 15 item 57.
16. A withheld declaration as a template rule (7.5, with `tools` in 4.1): implemented (`contrib/concept` 9183139, 2026-12-29; plan `CONCEPT_E_DIRECTION_PLAN.md` section 9).
    What it needs of zone B beside it is "待定" item 7. The costs are section 15 item 63.
17. `r[of_concept _]` as automatic reasoning (10.5): approved 2027-01-01, being implemented.
    - It needs from zone B an export of `Concept_Fact.candidates` and of the test for a determined premise.
    - Recording the use after `xwhere` needs `Minilang_Aux.xwhere` to keep the rule's name hint: concept Minilang's question to the
      owner.
    - Costs to sign【待定】:
      - no value through a user-registered entailment: signed, the owner 2027-01-02 「1. 签」;
      - no recording after `xwhere`, `where` or `of` until the name is kept: the owner 2027-01-02 asks for a way to record it
        「能想办法让 sledgehammer 记上吗？」【待定：being worked out】;
      - a premise whose only schematic variables are type variables is proved for every type, as the proof method proves it:
        signed, the owner 2027-01-02 「接受」;
      - a premise with a schematic variable that no fact at hand gives a value is searched twice, without conditions and then
        with them (code review 2027-01-02, `of_concept_bare_20261231/impl/review/ruling.md` H): 64.6 ms against 32.1 ms for
        `r[of_concept "P"]` on the error path, 98.1 ms against 65.0 ms where conditions are left; at the goal limit the error comes
        after twice the limit. One search with conditions would slow the path where a fact at hand gives values from 17.4 ms to
        33.8 ms. Decided with 10.5's choice a (full discharge), which would remove the second search: the owner 2027-01-02
        「不用跑 Fable，就按你建议的来吧」.
18. No name hint on what `of_concept` and xOF give (10.3): approved 2027-01-03, not built. With it, both approved by the owner that day:
    - auto_sledgehammer: where a fact has no name hint and its bracket holds only attributes that instantiate (`of`, `where`,
      `xwhere`, `of_concept`), its kind is read off the name before the `[` (「赞同」). With another attribute (`OF`, `THEN`,
      `symmetric`) it is read as today, since such an attribute can change the kind.
      - How: in `entry_facts` a theorem of `r[atts]` takes the name hint of the matching theorem of `r`; no text is parsed.
      - The name's kind holds only where the instance is still a rule (it has a premise, unless the rule has none but concept
        premises) and the clause of that kind accepts it; else it is read as today. So no fact is dropped:
        `monoid.memD[of_concept "monoid zf"]`, whose carrier premise is deleted at `zf`, stays a simp rule.
      - Fable, `concept_E_import/rule_name_kind_20270103/` (`decision_fable.md`, `decision_followup_fable.md`).
      - xOF is read as today, as `OF`. 【待定, the owner: read the name's kind after xOF too, or after every attribute, under the
        same two tests. AoA writes every discharge as `Minilang.xOF`.】
    - Minilang's messages: where a rule or fact has no name hint, they print the reference that the user wrote (「可以，你启动一个
      Opus agent 去修复，之后走代码评审」; `concept_E_import/minilang_rule_names_20270103/`).

## 15. 已接受的代价

1. 导入不随 user-registered entailment 走，也不随 introduction rule about an arbitrary structure 走（第 1 节）。
   结构只经这两种规则才是 D 时，得不到 D 的规则的副本：D 的被匹配部分被改写的 simp 规则在那里不出声地用不上。
   补救是 `declare D.r[of_concept "D t", simp]` 与 `use_concept "D t"`。stock 的 `sublocale` 会带上这些规则，在这一点上 concept 比 locale 少。
2. `intro`、`elim`、`dest`、`iff` 只看匹配位置（第 5 节）：只有其余前提被改写的规则不做副本；
   `blast`、`fast` 用原规则时得到的子目标是没改写的形式（如 `a ∈ carrier int.group`），`auto`、`simp` 不受影响。补救是 `use_concept`。
3. 字段是否展开由实例声明定。下游 theory 不能替整个实例改开关，事后把 `x.f` 加入 simpset 也不重写副本。需要单条规则在这个字段上展开时，用 `r[of_concept "…", unfolded x.f]`。
4. `[concept_intro]` 的自动补全至多经过一个实例（4.3）：
   - 比如整数群的子群上，写成值的目标可能没有自动补到的规则。证明里用 `use_concept`，或显式声明单条副本。子群的子群本身没有 import site。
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
13. 除 3.2 列出的例外，`[concept_export]` 带的声明照字面挂：副本会让工具报错或让 `simp` 不停机时照挂，由标这个标记的人负责。
    - A marked `[concept_intro]` copy whose concept premise has a variable that neither its conclusion nor a condition has is
      registered as written. As the search stands, such an entry proves its goal only where that premise holds for every value;
      elsewhere it is one more entry tried and failed for each goal its conclusion matches (4.3): 0.13 to 0.27 ms per entry for a goal
      that is not proved (one noisy run at load 8; concept B1 measured 0.083 to 0.105 ms on a quiet cslh19).
14. 每个是 import site 的 nested concept instance 都可能给所在 concept 增加 notes（3.5）。带 `through_body` 的 note 不再到另一个 nested concept instance。
    规则在具体实例上改写后看不出结构的，按第 5 节不挂声明，不在声明处另给 warning。
15. `intro`、`elim`、`dest` 的副本只有改写后的一种形式（6.6）：`blast`、`rule` 这类不化简目标的工具，对手写成原样的目标用不上这条副本。
16. 有名字的副本重名时短名归更具体的 concept（7.4）：后来有了更具体的同名 lemma 时短名改指它的副本，原先那条要写全名，旧证明文本里的短名意思随之改变；
    同一个 concept 里被盖住的那条 lemma 的副本不起名。A declared copy without a name is deleted only as item 62 says.
17. 不重判（8.5）：等式或 `[concept_import_simp]` 的规则出现之后才变得需要的副本没有（补救：`r[of_concept "P"]` makes the copy in
    today's form, 10.3）；已经存着的副本停在早先的形式。
18. nested concept instance 处不是每条规则都进所在 concept 的 notes（3.5）：
    某个实例的 `rewrites` 等式左边写着 nested concept instance 的项时，在那里没变样的规则到了这个实例上本该变样，却没有副本。补救是 `use_concept`、`of_concept`。
19. theory 层写的规则记成 note（3.7）：没有 concept 前提的规则、interpretation 的 fact、证明里的声明、`open_bundle` 块里声明的规则不进；先声明后删除的留成一对 note，每个 import site 都重放这一对；
    theory 层删 `A ⟹ C ?x ⟹ B` 时，变量名相同的 note `C ?x ⟹ A ⟹ B` 也被取回。
20. 块在 concept 自己的结构变量上导入（3.9）：别的 import site 可能多做出重复的 classical 副本，
    因为那里的判据只拿一般形式比、不拿这份副本比，一处的副本只是这份副本的实例时仍声明。
21. 每条记 note 的命令把各 import site 与它们 lookup chain 上的 notes 扫一遍。改为自动导入前，三个带参数的 import site 上每条合适的声明多 1.6 至 3.7 ms；
    这是原来那份材料的数字，不是自动导入后整库的开销。
22. 删除找 note（3.7）：一条 note 做出的 rewrite rule 只有一部分与被删的规则相同时，这条 note 也被取回，它在各处的副本整条删掉，theory 里它其余的 rewrite rule 还在；
    每条删除让它的工具把 concept 自己的每条 note 认一遍，一条删除的时间随 concept 自己的 note 数增长：
    simp 的删除每条 note 约多 4 µs，自己的 note 有 600 条时块里的一条删除约 3.8 ms（不认别的 note 时约 1.4 ms），与 theory 层的一条删除相当。
23. 判据在声明那一刻判，以后不重判（第 5 节）：当时证得出、后来依据被删，那一处的规则回到对得上却用不了。
24. 用户等式绕成的环由 simplifier 的循环探测停在环上最小的项（6.5）；剩下的代价：
    - 不成环、越改越大的改写，每次碰到那个项都走满一遍步数上限，副本是规则原样；
    - 一个项在自己改写的结果里又出现时，副本是规则原样。
    - 做一条副本的时间（合成的规则，cslh19，负载 2 至 3，21 次的中位数）：不改写 0.03 至 0.06 ms；成环 0.21 至 0.40 ms；走满步数上限（150 步）0.74 ms；项在结果里又出现 0.04 ms。
    - The detection is on in every run of the selector Simpset, also where nothing rewrites in a cycle. `selector_simplify`
      alone, CPU time of one run in µs, with the detection / with the option at `"none"` (cslh19, 2026-12-29, medians of 15
      batches of 100 runs, load about 8): a statement with 2 rewrite steps 22 / 20; with 31 steps 366 / 350; a rewriting that
      grows to the bound of 150 steps 1092 / 818. What it saves: a cycle at one position 30 / 638; a term that comes back inside
      its own result 15 / 478.
    - The times of the line above are of 2026-12-17, of a whole copy, with the detection as it then was. Since the simplifier's
      change of 2026-12-28 a cycle can be found one round later; they were not measured again.
25. 祖先的 note 取在 major view 上（6.8）：parameterized concept instance 的副本里带着作用在参数上的 projection，参数换成有 source 的实例之后，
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
    - `declare p [concept_intro del]` 不计变量名，删到 q 的 note；若 q 与 `[concept_export]` 一起登记，自动导入处登记过的副本也删掉。
      之后 `declare p [concept_intro]` 与 q 的命题差着变量名，不记成 note。intro table 里这条规则回来了，那些副本的登记却没有回来。证明里的删除另见第 9 节。
    - 补救：对 q 再声明一次（`declare g.qi [concept_intro]`），或把 p 的声明写在块里。
    - 要补上，"已经是 note 的规则"与"重复"都得照工具认规则的办法去比（`[concept_intro]` 不计变量名）。
31. 写下的名字相同的两个实例都导入一条有名字的 lemma 时，名字归最新的那一处，别处的副本不起名（7.4）：
    - 两个实例的有名字的副本可以并存在同一个写下的名字之下（与以前相同）：`int: group` 之后又有不在 family 里的 `int: ring` 时，
      `int.monoid.foo` 是 ring 的，`int.group.bar` 是 group 的；在后一个实例的 instance context 里，`group.bar` 可能读到前一个实例的副本。
    - 后一个实例声明之前已经绑好的名字仍归前一个。
    - 两个互不导入的 theory 合并之后，名字归哪一个随导入的先后。
      两个 theory 各自再声明了这个实例时，合并之后才读副本的地方（如之后声明的实例），每条规则的名字归没有陈述这条规则的那个 theory 的实例；两处再声明之前就有的规则随导入的先后。
    - 补救：用 `concept_family`（成员的名字不同），或写带 theory 名的名字；不起名的副本用 `r[of_concept "…"]` 取, and is deleted
      only as item 62 says.
32. selector Simpset 的固定规则只管 `UNIV` 与真值常量（6.6）：field 值写成 `Pow A`、`{a..b}`、`{x. P x}`、用户又没用 `[concept_import_simp]` 加规则时，副本里照留这种写法，
    用户的 simp 先把目标化开时（`f a b ∈ Pow A` 成 `f a b ⊆ A`），simp 规则的副本对不上。premise selection 不受影响，它看的是目标原来的写法。
33. 只给本来就做出来、又变了样的副本起名（3.2）：一处有没有某个名字，不能只照 7.4 推出来。
34. 带声明的 lemma 的副本也有名字之后（3.2）：第 16、31 项比只有 `[concept_export]` 时常见；在 `context X` 里写 `E.fact` 改指 X 上的副本（7.4 末条；the theorem under the name, for a lemma with inner attributes what the list left）的情形也更多。
    在一份量过的材料上，一个 ring 实例至多约 61 条有名字的副本；Sledgehammer 的 pool 每多 1000 条，每次调用约多 32 至 40 ms。这次测量没有计入不展开的字段有两种写法时需要的副本。
    实例不是 import site 时，连标了 `[concept_export]` 的 lemma 也没有该实例上的自动命名；用 xOF、`of_concept` 或证明里的 `use_concept K:`。
35. `[concept_import_simp del]` 的删除，intro table 不跟（6.6；B 区文件 33.6）。用户会碰到这几种情形：
    - 删除之前登记的条目照当时的 selector-normalized form 存着，照被删规则的左边写的目标对不上它。
      例：`declare Pow_iff [concept_import_simp]` 之后登记 `sfm (sfp {x. x ∈ Pow A})`，删掉 `Pow_iff` 之后，同样写的目标 `by concept_fact` 证不出，写成 `{x. x ⊆ a}` 的证得出。
    - 删除之前存下的前提照当时的 selector-normalized form 写，对不上删除之后登记的 fact。
    - 删掉实例的 `rewrites` 等式之后它仍是用户的 simp 规则：simp 把目标化成右边，之后登记的条目却照左边存下。
    - 与留着这条规则的 theory 合并时规则回来，这一边删除之后照当时的 selector-normalized form 存下的条目，对不上合并之后照规则化的目标。
    - 补救：把规则再加回来；用户自己的规则再用 `[concept_intro]` 声明一次，照现在的 selector-normalized form 登记；实例或导入放进去的，照存下的写法写目标，或者把 fact 写出来交过去；
      删 `rewrites` 等式时同时写 `[simp del]`。

第 36 至 47 项随 `trans`、`sym` 的 handler 而来（第 14 节第 13 项），作者 2026-12-23 准许写进 E 区（concept B2 的会话）；
其中第 41、44、47 项由 Fable agent 受作者委托签收（`concept_simplicity_audit_2026-12-22/trans_sym_impl/costs_fable/decision_fable.md`）。
The first bullet of item 44 was turned round by a later Fable decision on the owner's delegation (`concept_E_import/own_part_20261226/decision_fable.md`, A2; `contrib/concept` e43f6f1).
第 36 项的每处合计、第 37 项是 concept B2 量的（`trans_sym_impl/REPORT.md`）；第 36 项的一份副本的时间是以前量的（`concept_simplicity_audit_2026-12-22/import_fable.md`），第 38 项引第 34 项，
第 46 项是正则数的，第 47 项前两处的数是评审时只量过一次的。

36. 每条 `trans`、`sym` note 在每个读它的 import site 做一份副本，一份约 0.13 至 0.23 ms。
    一处有 100 条同一个关系、互相推不出的 `[trans]` note 时，做副本、判据、存下、起名、判 Calculation 是否已有能推出它的规则、挂上，合计每条约 1 ms；不判这一步时约 0.53 ms。
37. 每次挂上的添加，在每个上下文里把 Calculation 的规则逐条扫一遍，判是否已有能推出它的规则（4.4）：
    - Main 有 67 条 `[trans]`、7 条 `[sym]`；扫一遍没找到约 50 µs（其中取上下文 13 µs）；别的关系的规则每条约 0.5 µs，同一个关系的每条约 2 µs（负载下至 8 µs）。
    - 一处有 n 条同一个关系、互相推不出的副本时，是 n 遍扫加 n(n−1)/2 次匹配：照挂的先后量（负载 5），n = 30 约 2 ms（平方项 0.6 至 0.9 ms），n = 100 约 16 至 18 ms（平方项 10 至 12 ms）。
    - 13 个测试 session 上量不出差别（cslh19，5 对交替）。
    - 不建索引：Calculation 的 net 是私有的；`trans` 的 net 按第一条前提为键，同一个关系的规则共用一个键，索引只跳得过别的关系的规则；
      `sym` 的副本同一个关系、又互相推不出的少见。代价形状相同的先例是 locale 的 `redundant_ident`（先按 locale 名取，再对它的每个 registration 单向匹配）。
38. 有名字的副本更多（第 34 项：Sledgehammer 的 pool 每多 1000 条，每次调用约多 32 至 40 ms）；条数在第一个移植的库上数。
39. 一处存着、起了名的副本，它的 `trans`、`sym` 声明可能什么都没加（7.3）。
    `trans`、`sym` 的 handler 不注明"删除只交给这一处挂过它的添加的键"（4.1），所以交给这条副本的删除，在 Calculation 里有一条命题相同（变量名与类型都相同）的规则时删掉那一条，与 `simp del` 现在一样（8.4 末条）。
40. 第 2 项（工具按它匹配的那一部分判，不按它给出的判）也管 `trans`、`sym`：结论不比，它由 `also`、`symmetric` 给出。
41. `trans`、`sym` 的副本在 Calculation 已有能推出它的规则时不挂（4.4）；这一步单向，只在声明挂上的那一刻、对着当时 Calculation 里的规则判一次，以后不重判。
    - 后来才有能推出它的规则时，已挂的副本不收回；那条规则后来被删掉时，当时没挂的副本不补挂。比 Calculation 里先有的规则更一般的副本照挂，两条并存
      (a copy more general than its own general form or original rule is for the direction check of section 5)。
    - 所以同一个关系最后挂着哪几条，随 note 与 import site 到来的先后变（4.2）。import site 存着哪些副本、哪些有名字不随先后变：没挂的副本照样存下、照样起名。
    - 并存的两条 `sym` 规则的第一条前提都对得上同一条 fact 时，`symmetric` 在这个关系上报 `symmetric: multiple unifiers`。
      例：`r_sym [sym]: r x y ⟹ x ∈ carrier ⟹ r y x`；实例 `a1`（`carrier = {0}`、`r = myr`）先声明，`a2`（`carrier = UNIV`、`r = myr`）后声明，两条副本都挂；次序反过来，`a1` 的不挂。
      两处的副本各带不同的条件、互相推不出时也并存（两处的 carrier 是 `{0}` 与 `{1}`），与先后无关。开头带着前提 q 的副本不在此列：`symmetric` 拿规则的第一条前提去对。
    - `also`、`finally` 与 extended cong 先用后挂的那条。后挂的副本比先有的规则一般、又多带条件时，`also` 的结果多出这条条件。
    - stock 的 locale 重放不判这一步，上面每种情形两条都挂；stock 的 `interpretation` 跳过被已有的 registration 包含的那一个，也是单向、加的时候判、不收回。
    - 同一条命令里先删后加（`[trans del, trans]`）时，一处带条件的副本可能回不来：各处轮流先删、再加，另一处不带条件的副本还挂着、已能推出它（4.4）。
    - 补救：对多出来的那条有名字的副本写 `declare K.r_sym [sym del]`；或写 `th[THEN K.r_sym]`。
42. 合并 theory 时，第二个 parent 的 Calculation 规则作为后来的加入：它带条件的副本可能排在第一个 parent 不带条件的规则之前。
43. 一个关系有两条带不同条件的副本时，extended cong 取后挂的那条，不试别的。这是 extended cong 的规则，这里不改。
44. `trans` 的 handler 比 `also` 填的那两条前提（规则自己的头两条），`sym` 比第一条（第 5 节）。关系的陈述之前先写着两条以上条件的 `trans` 规则、先写着一条条件的 `sym` 规则，被比的是这些条件：
    - Where these conditions are all deleted at a site (as at an instance whose carrier is `UNIV`), the copy is declared (section 5):
      it begins with the statements of the relation, and it is the form that `also`, `symmetric` and extended cong use.
    - 这些条件在一处没变、关系被改写时，未标记的副本不挂；条件变了、关系没变时，副本照挂，是多出的一条。
    - 这样写的规则，一般形式在哪里都不为 `also`、`symmetric` 所用：它们拿规则的头几条前提去对。stock 相同：locale 里与它的每个 interpretation 上，`also` 报 `No matching trans rules for calculation`，`symmetric` 报 `symmetric: no unifiers`。
      HOL-Algebra 的 29 条 `[trans]` 里有 3 条、6 条 `[sym]` 里有 1 条这样写。
    - extended cong 读得了任何位置上的前提，但条件里有关系之外的变量（`x ∈ carrier`）的规则它不取作 transitivity 规则。
      `trans` 规则的条件是这种时，只有条件全被删掉的那条副本 `also` 与 extended cong 都用得上；it is declared.
    - 补救：把关系的陈述写在最前，这也是 `also`、`symmetric` 用得上这条规则的写法。
45. theory 层每条 `[trans]`、`[sym]` 声明都经过 3.7 的钩子，代价同第 10 项。
46. `trans`、`sym` 的 note 有多少没有在 concept 的材料上数过：HOL-Algebra 有 `[trans]` 29 条、`[sym]` 6 条（正则数的），已登记的那几种共 631 条。在第一个移植的库上数。
47. 挂上的 `trans`、`sym` 副本留在每个导入它的 theory 的 Calculation 里，各是多出的一条规则。`also`、`finally` 按第一条前提从 net 里取规则，不受影响；逐条扫全部规则的有三处：
    - extended cong 找一个关系的 transitivity、symmetry 规则（每次 simp 调用、每个关系一次）：每多一条副本，前者约多 10 µs（带前提 q 的约 34 µs），后者约多 6 至 8 µs；
    - `symmetric`：每多一条约 0.2 µs；
    - 以后每条 `trans`、`sym` 副本挂上时判 Calculation 是否已有能推出它的规则（4.4）：别的关系的规则每条约 0.5 µs，同一个关系的每条约 2 µs（合计见第 37 项）。
    - 前两处的数只量过一次，有负载；13 个测试 session 上量不出差别。副本的条数没有在库上量过，在第一个移植的库上量（第 14 节第 13 项）。
    - stock 的 locale 重放把每条 `[trans]`、`[sym]` 的 fact 在每个 interpretation 上都挂进 Calculation，不判；这里只挂通过判据、Calculation 又推不出的。
    - extended cong 按规则数逐条找是它那一边的做法，不靠导入少挂副本来省；条数多到要紧时交给它那一边。

第 48 至 56 项随参数里的值随副本走而来（第 14 节第 14 项），由 Fable agent 受作者委托签收
（「那几项代价交给 another Fable agent 决策；需要我决策的再上报给我」，2026-12-23；`concept_simplicity_audit_2026-12-22/import_arg_impl/costs_fable/decision_fable.md`）。
注明"读代码所得，未测"的，没有测试看到过；各项里 stock 怎样做的那些句子都是读 Isabelle 的源码所得，没有运行过。

48. 还没有求值的 attribute 的参数不换（3.2、4.6）：theory 层的陈述上写的 attribute，`definition` 与各个包自己记的 fact 上的 attribute，到钩子时还没有求值（`concept_export` 里的那一串除外，3.7）；
    带到副本上时照原文在那一处重读，名字照那一处的上下文认，与以前一样。
    - 补救：把声明写在块里（`lemma (in C)`、`declare (in C) foo […]`）。
49. ML 代码造的 attribute（`Attrib.internal`）经它的 morphism 自己造出的项不换（4.6）：换的只是 attribute 读进来的项、类型与定理。
    stock 的 interpretation 把整个 morphism 交给这种 attribute，在这一点上 concept 比 locale 少。要各处的写法时，为这个 attribute 登记 handler，从副本读。
50. 删除的参数不换（4.6）：删除不做副本，它的 source 照写下的样子交给 `declare`，随删除记进所在 concept 的 notes 时也照写下的样子。stock 的 interpretation 把删除的参数与添加的一样换。
    - 内置的删除都不读参数里的值：extended cong 的删除从副本读关系，其余只有 `del`。
    - 别的包的 handler，删除要用这一处的项时从副本读；要换，每条删除在每个存着副本的地方得多做一条副本，等有 handler 读删除的参数时再加。
51. 参数里的定理换成它在这一处的副本，不分它本意讲哪个结构（4.6）：第一条 concept 前提由这条 note 所在的组的 fact 照 xOF 的填法（10.1）填得上的都换，
    沿 concept 的定义、user-registered entailment、major view 与 `concept` 前提填上的在内（这几种都读代码所得，未测）；填不上的、没有 concept 前提的原样留着。
    - 块里的 fact 只有 global form，写进参数之后与讲任意一个结构的定理分不开：本意讲另一个结构的定理（如 group 的 note 的参数里的 `group ?K ⟹ …`）也成了这一处的。
      stock 的 interpretation 只换 locale 里的 fact，theory 层的定理不换。
    - 补救：把这条定理作为改定理的 attribute 先用在 lemma 上（`declare foo [OF bar, …]`），不放进声明的参数里。
    - 定理的副本按 note 现做，不查存着的副本：n 条 note 引同一条定理，每处做 n 次（时间见第 56 项）。
52. 参数里有块没有固定的自由变量时（如写了陈述里的变量名），这个参数整个可能不换（本项读代码所得，未测）：Isabelle 的导出把这个自由变量的类型里的类型变量留成固定的，
    这个参数里类型带着它们的变量（常常包括 `\<S>`）就对不上规则的变量，照一般形式留着；同一条声明的别的参数不受影响。
    - 那个自由变量本身留在参数里，到了一处碰巧与那里的变量同名时被当成它。stock 的 locale 同样留着它，但仍把这个参数的其余部分换成 interpretation 的写法。
    - 参数里写的 schematic 变量与块的变量同名时（`\<S>` 旁边写 `?\<S>`），存下时重新编号的结果可能与规则的对不上，这个参数同样不换。
53. 副本的变量名可能随参数而定（6.4 第 5 步；`Argument_Test` 17）：副本、它落在的项与参数里的项一起把变量编号归零。
    参数带着副本没有的变量时（参数里写的、规则没有的 schematic 变量；规则里有、副本因删掉前提或改写而没有了的变量），副本里与它同名的 import site 的参数改叫别的名字；
    view 与 nested concept instance 处记进所在 concept 的 note 同样。
    - 同一条规则的两条 note 在同一处的副本因此可能只差变量名，两条各自声明、各自存着；判据、键与起名都不看变量名。
    - stock 的 interpretation 里 fact 的变量名不随 attribute 的参数变。
54. 参数里的项另走一遍改写（在规则填好之后的前提之下），与副本那一遍各自成败（6.4 第 3 步）：只有一遍到达步数上限、或只有一遍里一个项在它自己改写的结果里又出现时，
    那一遍交回原样、另一遍照常，于是参数只是代入过的而副本改写过（反过来的情形读代码所得，未测）；都不出消息。
    - 前提走满步数上限的规则，带项或类型的参数时走满两次（第 24 项的 0.74 ms 两次）。
55. 带下标前提的 cong 规则的副本取第（二）、（三）种样子时（4.4），参数里的项仍是照第（一）种样子填、改写的；参数里写了下标前提右边的那个变量时，它不随副本换成新的变量
    （读代码所得，未测）。内置的 `cong` 从副本读关系、不读参数；没有已知的用法。
56. 参数随副本换的时间与内存（开发机，不是 cslh19，负载 0.8 至 2.6；单线程，CPU 时间减去 GC，从源码加载；每个进程每种情形 20 轮，改动前后的进程交替各 6 个、
    nested concept instance 的各 3 个；数字是各对最小值之差的中位数）：
    - 参数里没有项、类型、定理的 note（`simp`、`intro` 等）：量不出差别（300 条 simp note 的实例，改动前最小 105.8 ms，改动后 106.4 ms）。
    - 块里写的 `[cong "R"]`：每条做了副本的 note 在每处约多 0.12 ms，约 5% 至 6%（300 条都声明、每条规则一条前提的实例：改动前最小 620 ms，即每条约 2.1 ms，改动后 657 ms；
      6 对之差 +22 至 +49 ms；照各轮的中位数比是 +10.3 ms，各对在 −37 至 +44 ms 之间）。
    - 内置的 `cong` 不读这个参数，也照付这一遍：不按 attribute 的名字跳过，也不为它给 handler 加一项。做了副本、声明没挂的 note 同样付，没有单独量。
    - view 处：每条记进所在 concept 的 cong note 约多 0.10 ms、多占约 343 B（100 条：`concept` 命令改动前最小 262.4 ms，改动后 270.7 ms；这些 note 占 1,683,220 B，改动后 1,717,524 B）。
    - 带一个项参数的 note（测试用的 attribute，300 条）：每条每处约多 31 µs（86.7 → 96.2 ms），nested concept instance 处约 34 µs。
    - 带一个定理参数的 note（300 条都引同一条一条前提的定理）：每条每处约多 48 µs（86.0 → 101.6 ms），nested concept instance 处约 77 µs。
    - 证明里：第 9 项的材料上量不出差别，那份材料的 note 都没有这样的参数；带这样的参数的 note 在证明里没有量。
      参数那一遍或定理参数的副本启动了这次调用的第一次搜索时，这次调用失去第 9 节末省下的那一步，那条副本做两遍。
57. The two tests of section 5 (section 14 item 15). At an instance with a bare parameter, nested or global,
    the default simpset and claset lose the declarations that the tests withhold. They come back at a fact to which the templates are applied (7.5; item 63).
    Each cost below was judged natural by a Fable agent on the author's order of 2026-12-26 (plan `CONCEPT_E_DIRECTION_PLAN.md` section 6, with the runs).
    Figures of the first ported library are of its form with homomorphisms as concepts;
    of its import sites the library to come keeps the four nested concept instances.
    - What goes. Mostly closure rules: product, unit, inverse; on rings and modules also sum, zero, negation, scalar multiple.
      On the ported library 44 of 150 declared copies: 19 at the four nested concept instances
      (`group.subgroup`, `monoid.submonoid`, `ring.subring`, `module.submodule`), which remain in the library to come;
      20 at the views of the homomorphisms and five laws of a map at their global concept instances.
      Nine proof steps of that library fail without the templates; the fact that each needs is stated in its context.
    - It holds wherever the substructure is known from: a premise of the goal, a fact in the proof, only a rule that the search for q uses
      (`x * y ∈ kernel G K f`), and the substructure's own instance context: in `context group.sub`, closure on `H` is not proved by `simp` alone (2.3).
      HOL-Algebra has no such default rules outside the locale either and has them after `interpret`, to which `use_concept` corresponds;
      the difference is inside `locale subgroup`, where `m_closed` is a simp rule.
    - To use a withheld rule:
      - with `auto_apply_templates` on, state the fact; or `apply_templates` at it (7.5);
      - in a proof, `use_concept` at the fact declares the rules of the place
        (on the ported library 9 ms at a subgroup fact, 22 ms at a subring, 40 ms at a submodule).
        It does not bring what a pattern without a variable named `?var_…` or `?bare_var_…` withholds,
        nor a rule with a further concept premise, which stays withheld on account of that premise's variable: for it `simp add: r[of_concept "…"]`;
      - one rule at the structure: `r[of_concept "…"]`; in the instance context `simp add: m_closed[of_concept _]`, the `m_closed` of `locale subgroup`;
      - the copy by its name (`simp add: group.sub.m_closed`; in the instance context `m_closed`), where the goal writes the operation as the copy does;
      - in the instance context, a bundle of the copies written once at theory level (`bundle b = group.sub.m_closed [simp] …`)
        and opened with it (`context group.sub opening b begin … end`), or `include b` in one proof (bundles in a block: A 区文件 7.6).
        The cost of the copy that is too general then comes back in that context only; such a block cannot hold commands with `(in …)`.
    - No remedies, as each puts the copy that is too general back into the whole theory: `declare m_closed[of_concept _, simp]` in the instance context;
      a lemma restated there with `[simp]`, whose global form is that copy; the mark `[simp, concept_export]`.
    - Silent: a withheld declaration gives no warning.
    - The unit-group kind (3.5): a nested concept instance without parameters whose concept has the host among its ancestors and a type of its own.
      Its rules that are written in the host's fields alone are withheld at its site and go to the host.
      Cancellation on units by `simp` alone is then proved at a global instance of the host that is no group,
      and at a concept that has the host as a view in fields of its own (ring's multiplication).
      It is left at an abstract host (`monoid M`), also with a further condition, and at a place that is itself a group (section 5, step 2 of the order),
      where the group's own rule proves it once the memberships are written in the carrier.
      Where it is left, the fact of the unit group must be in the context: `use_concept "group (monoid.units M)"`.
      The author accepted this outcome (2026-12-25, 「这不是我们所期望的吗？这不是好事吗？」).
      An author who wants unit cancellation as a default at every monoid states it as a lemma of the host's block,
      which puts the search at every product equation back by his own choice.
      Where the instance's concept adds only assumptions (an `abelian_group` in `group`) nothing is withheld.
      The copy that went to the host is declared again at a global instance of the host, at its views, and by `use_concept` at a structure of the host
      that is no variable; at a view that keeps the host's writing it starts one search per product equation there.
    - Step 2 of the order (section 5) also holds where the place's own copy is of a rule on the note's way and not of the original rule:
      a global instance of a concept that has the cancellation through a view of its own gets no second rule with that left side
      from a nested concept instance of another concept, whether its fields are transparent or not.
      The copy keeps its name there, and a goal with the memberships in the units takes it by that name.
    - The shipped pattern withholds a membership in a bare set parameter whatever stands left of `∈`, whether or not a rule of the host overlaps it:
      also at an instance in the host's own constants, for an operation that the host lacks, and for a parameter that a view lays bare.
    - The limit that remains: a parameter at a place that no pattern names stays declared where the direction check has no rule, without a word.
      It is today's behaviour. The remedy is one pattern, declared before the instances; an earlier import site is not judged again.
    - A copy withheld at a global concept instance: `use_concept` at a fact on the instance, for a parameter of the instance;
      `r[of_concept "…"]` for a rule with a further concept premise; the copy's name where it shows a structure.
    - Names: for what stayed (3.5) the host's import sites have neither copy nor name (the numbers of a fact of several theorems: 3.2).
      At the end of the ported library's last theory 626 fact names against 641, the 15 at the views of the homomorphisms.
    - A copy that names its substructure and its parameter both (`𝔯⇘group.sub ?G ?H⇙ N x ∈ ?H`) stays declared under the shipped pattern, as today;
      it is tried only where the goal writes that substructure. `_ ∈ ?var_X` is the user's way to withhold such copies.
    - The view of a host without a field of its own (`concept dh = "dm" + v: "dg" where carrier = carrier one = one inv = "λx. x"`): no exemption.
      The copy `dh ?S ⟹ dfz (carrier ?S) = one ?S`, the only writing of that rule at `dh`, is withheld (`?S := dg.dm ?G`):
      with an exemption the simplifier would ask at every such equation whether the structure is of the view's concept.
      To use it: `use_concept "dg (dh.v M)"`, the rule with `[of_concept "dg (dh.v M)"]`, or the copy's name at the view;
      `use_concept "dh M"` imports nothing, as its structure term is a variable (section 9).
    - The direction check reads terms only: a copy more general than the rule on a structure where the rule's concept does not hold is withheld as well.
      The tool chooses a rule by its terms before it solves any premise.
    - A pattern acts on judgements made after it (8.5): a pattern declared between two import sites on a note's way leaves the copy of the earlier one declared.
    - A pattern deleted gives nothing back (8.5): what an import site withheld while it was declared stays undeclared there,
      and what stayed at that site (3.5) is still no note of the host.
      An import site judged after the `del` is judged as if the pattern had never been declared. So where the withheld declaration went to the host
      with the note (3.5), a later import site of the host takes the note's rule as declared at the earlier site (section 5):
      a copy that is an instance of it, as at a site that keeps the host's writing, is neither declared nor named there,
      while the host's import sites judged before the `del` have theirs.
      It takes a pattern with a variable named `?var_…` or `?bare_var_…` that got the host's structure variable.
      A user who deleted the pattern because the copy is not too general declares the earlier site's copy by its name;
      that rule then proves the goal at the later site as well.
    - A lemma written by hand with a declaration in a block or an instance context is not judged by import:
      its declaration stays for the whole theory as written. Its copies are judged like any others.
    - A pattern without a variable named `?var_…` or `?bare_var_…` withholds wherever it fits, also where the concept premises have no variable
      (the author, 2026-12-26). A user who declares `_ ∈ _` has no closure rule declared at a view, at a nested concept instance,
      at a global concept instance, or after `use_concept` at a fixed substructure. What it withholds never goes to a host.
      The package ships no such pattern.
58. The inner attributes of `concept_export` (3.2). Any attribute may stand inside; the user decides whether to bear these costs
    (the owner, 2026-12-26). In full, with runs: `CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md` section 3.
    - A copy has another shape at each place (premises in front, premises pruned): `[concept_export [OF mem]]` is right at one
      instance and "OF: no unifiers" at another. A wrong inner attribute is accepted at the lemma and fails the command that makes
      the copy (a later `concept_instance`), with the line of 13.1.
    - Text arguments are read at each copy: `where x = "0"` can instantiate a parameter of an instance; `where x = "pm.one 𝒮"` fails at a level.
    - `zq.foo` is what the attributes left: possibly `True`, without tags, with variables like `?x1`; a result with a free variable
      cannot be named ("Malformed global fact … Illegal fixed variable"). After a rule attribute the rules declared have no
      `consumes`, no case names, no name hint. The variable names of a named copy can depend on what an attribute reads.
    - A later bracket does not see what the lemma's own bracket did: after `[concept_export [case_names a b]]`, a later
      `[concept_export [consumes 1, cases set: pm.carrier]]` registers a rule without the names. Tags that are to count go beside.
      The order inside counts the same way: `[concept_export [cases set: pm.carrier, consumes 1, case_names a b]]` registers the copy without the tags.
    - The judgement of a declaration inside (3.2) does not see what the list did before it: `[concept_export [rotated, dest]]` on
      `x ∈ carrier ⟹ Q x ⟹ tag x` declares no `dest` at a site that pruned the first premise (remedy `declare zq.t3 [dest]`).
    - A rule attribute also runs at each level and in `use_concept` without a name, where its theorem is entered nowhere.
    - Deletions: a declaration made inside after a statement change is removed only by a bracket with the same attributes before the
      deletion, where they give the same theorem there, or at the instance by the name. `declare (in pm) d_eq [simp del]` after
      `[concept_export [simp]]` removes the copies' rules and Isabelle warns once, for the lemma itself; the quiet writing is
      `[concept_export [simp del]]`. An inner deletion that meets nothing says nothing.
      `declare (in pm) foo [concept_export [simp del]]` on a lemma not marked before also marks it.
    - An inner attribute that reads the context (4.2) can give another theorem at an old instance than at one declared later:
      another `zq.foo`, other declarations, and a later deletion after it meets one and not the other. It also reads what the steps
      before it declared, at every instance: `[concept_export [simplified, simp]]` is not undone by `[concept_export [simplified, simp del]]`,
      as Isabelle's `declare t [simplified, simp]` is not undone by `declare t [simplified, simp del]`.
      Remedy: `simplified` with its rules written, in both brackets; or the deletion at the instance by the name.
    - In `context zq` the name `pm.foo` is no way to the copy (10.5).
59. What inner attributes cost (measured; the plan's section 4). Each runs once per copy per context: the theory and, in an ordinary
    command, two levels. One copy in a command: `rotated` 6 µs, `OF` one fact 61 µs, `symmetric` 160 µs, `where x = "0"` 687 µs,
    `simplified` with one subterm rewritten 818 µs, `of_concept "pm zk"` inside 3.1 ms; making the copy itself is about 0.6 ms, once.
    - Whole commands: a lemma without a list pays nothing measurable; a list costs about 0.1 ms per copy for `[symmetric]` and 1.1 ms
      for `[simplified]`. A new instance with 100 lemmas so marked: 85 ms bare, 97 ms `[symmetric]`, 198 ms `[simplified]`.
    - A later command: per instance one copy and its inner list once per context. An inner deletion: one comparison of two
      propositions per context and one handler call per reading handed (`simp del`: 124 µs).
    - An inner `concept_intro` is one registration per copy in the theory, 15 to 76 µs more for each extra registration.
    - Not measured: theory-level statements with a list, and the patch's two passes over the sources of every theory-target note (3.7).
60. An equation with a premise that a place does not give (6.4 step 3). The copy keeps the term, and so does the rule of the concept.
    Where the equation is a simp rule and its premise holds in a goal, the user's simp rewrites the term first, and a rule or copy
    whose matched part has it does not fire: a goal that simp proved before the equation was declared is left open. Silent.
    - Where: a structure that is no place (a variable `F` with `fld F` at hand, for `fld S ⟹ mon.units (rng.mm S) = dom.nonzero S`);
      a place whose condition does not give the premise (`posn n ⟹ op (pm n) x = pinv n x` at `pm ?n`);
      a premise about a term of the rule that only another rule gives (`x ∈ carrier (units M) ⟹ inv⇘units M⇙ x = uinv M x`).
    - A rule that is unchanged at the place loses nothing: the original rule matches the rewritten goal, and the intro table proves
      the right side's concept fact, once design B's completion puts the premise in front (concept B1's plan, approved by the owner
      2026-12-28, in review; run on its prototype). Nor does a host that has the same operation
      with its own law: after the rewriting the goal stands on the host's operation, and the host's law serves it.
    - Ways to the rule: where the operation can be a field, make it one and give it in `where`, and the equation needs no premise;
      the premise as the condition of the instance on which the right side stands (6.6); one rule by
      `declare r[of_concept "p ⟹ D t", simp]`, or by `r[xOF th]` with a fact `th` on the right side; in a proof `use_concept` at the
      fact on the right side, or at the fact with the premise in front (`use_concept "p ⟹ D t"`); for a premise about a term of the
      rule, the rule stated on the right side's constant as a lemma of the host, one line from the copy.
      What is left without such a way is narrow: the right side is a value, its host has no law for it, and the operation is no field.
    - No copy is made with the premise in front, also not at import time for an equation already there.
      Such a copy is one more rule in the user's simp, tried on the terms that match its whole left side, premise first (0.16 to
      0.39 ms for each such term where the premise does not hold, about 1 ms where the premise is a membership; one rough run each);
      k such premises give up to 2^k copies of a rule at a place, each judged, stored and handed on to the host's places, against
      design E's one copy per rule and place (3.2, 7.3, 7.4, 8.6). An equation declared later would not reach the copies made
      before it anyway (8.5). Isabelle's `interpretation … rewrites` takes no premises.
    - The ported library has no selector equation with a premise. HOL-Algebra's equations of this kind (`units_of_inv`,
      `inv_FactGroup`, `inv_DirProd` and more) have their premise because the inverse is defined by a description; with the inverse
      a field given in `where` the same goals are proved with no equation (run by concept B1).
    - Decided by a Fable agent in the owner's place (`concept_E_import/conditional_copy_20261228/decision_fable.md`); concept B1,
      asked by the owner to argue for completing the copies, agreed with it (`concept_B1_mepo_2026-12-20/copies_with_premises`);
      the owner 2026-12-28 「好」.
    - The bullets below: a condition that is a concept fact is closed by the search in the pass (6.4 step 3; the owner 2026-12-28
      approved the behaviour, `NAMED_PREMISE_PLAN.md`; `contrib/concept` 17c4afe).
    - Where a place gives the premise, the equation acts in its copies (6.4 step 3): they are rules on the right side's constants
      with the premise of the place in front (`concept (wr ?R) ⟹ tagp (finv ?R ?x)`), and the user's simp tries each on every such
      term (0.17 ms for a term where that premise does not hold; one rough run).
    - In the pass, a condition that is a fact of a concept predicate and that no premise states costs one search wherever the
      left side stands; within one pass the cache gives it again, across passes and copies it does not. Measured (`contrib/concept`
      17c4afe, `NAMED_PREMISE_PLAN.md` 6, cost 1): 0.05 to 0.14 ms per copy; in a warm harness, about 0.1 ms per search that
      finds at quotient rings nested up to four deep, a failing one up to 0.37 ms there. At a fact without premise or schematic
      variable in a proof (`use_concept`, `of_concept`, xOF, Sledgehammer's `copy_at`) the first such search of a call also takes
      the fact apart: 0.1 to 10 ms once per call, as for `concept t`.
    - A copy made before the fact that gives the premise is known keeps the term, as a copy made before the equation does (8.5).
    - A loss against today, signed by the owner on 2026-12-29 (「所以你是要改成只用 concept fact 而没有 simplification fallback 是吗？若是，
      我支持，并签收代价 4」): in the pass such a condition is no longer simplified before it is closed, so an equation of the
      selector Simpset whose left side is a fact of a concept predicate (`fld (vc S) = fld (vd S)`, or a fact declared
      `[concept_import_simp]`) no longer helps to close it. Example: with `field_Units [simp, concept_import_simp]:
      field K ⟹ Units K = nonzero K` and `field_rat [simp, concept_import_simp]: field rat_ring`, the copy of `ring.one_Unit` at
      `rat_ring` keeps `1 ∈ Units rat_ring`, and that goal stays open. The way out is the implication or the fact declared
      `[concept_intro]`, the equation kept (6.6); then the copy is `1 ∈ nonzero rat_ring` again. It is what the type layer's file,
      section 14 item 26, accepted for `concept t`.
61. Notes that cancel each other still make work at a view. A rule declared `[concept_intro]` (or with another handled
    attribute) and later deleted leaves an addition and a deletion note of its concept; notes only grow. A concept declared later
    with views on whose lookup chain that concept stands prepares each view's site for them: the premise of the view is taken
    apart (`destruct_assms` at the theory's limit) and the copies are made, though they only become add/del pairs of the host
    that cancel, handed on to every later site with the host on its chain, each taking its own premise apart again. Nothing else
    differs (entries, stored work, copies held, stored facts); only `concept_extraction_trace` shows the extra lines.
    - Cost: about 0.45 ms of taking apart and 3 ms of completion per such declaration; each later concept with such a view about
      1 ms more. In the package's tests (11 of 14 directories counted) 9 sites, 8.6 ms in all.
    - Measured by concept B2's Opus agent (`concept_reasoner_next/gn_extra/REPORT_opus_2026-12-29.md`, at 11c2f25). Not fixed:
      the owner 2026-12-29 「按你建议来」 (record it as known; a fix would touch the order of notes and the completion at a merge).
62. `of_concept` and xOF make the copy now (10.3); a site holds what it declares and the copy of a note with inner attributes
    (7.3). Plan `concept_E_import/of_concept_make_now_20261229/OF_CONCEPT_MAKE_NOW_PLAN.md`; `contrib/concept` 0be96bc.
    - (a) A declared copy without a name is deleted only by `simp del: r[of_concept "P"]`, and only where the copy made now states
      what the site declared; else Isabelle's warning. Four kinds have no name:
      - a fact without a usable name (3.2);
      - a name yielded on a clash (7.4), also the shadowed lemma of one concept (item 16);
      - `use_concept` without a prefix (9);
      - a lemma with an inner list that changes the statement: the declarations beside are on the copy, the name on what the list
        left (3.2).
      The owner 2026-12-29: 「接受。这是用户决定不给名字，用户决定删不了」; 「名字冲突时让开的：接受」; 「use_concept 不写前缀时：接受」;
      「第 4 类接受」.
    - (b) The time: `r[of_concept "P"]` or `r[xOF th]` on a rule whose copy a site holds costs 281 to 352 µs made now, against
      6 to 8 µs handed back before (at `md 5`; `stored_copies_necessity_20261229/decision_fable.md` 5). Signed with the decision
      (the owner 2026-12-29 「赞同」), when told that making a copy now costs 1 to 6 ms (`copy_at`).
    - (c) A deletion written later on a lemma of which the import declared nothing at a site (the lemma is marked, or its
      addition there was on hold) no longer removes there a rule of the same statement that the user declared by hand (7.3).
      The owner 2026-12-29: 「可以，照 Fable 的结论写，第 4 条也保留」.
63. Withheld declarations as template rules (7.5). What is withheld and what is registered the owner accepted for the time being
    (2026-12-28, 「暂时同意，之后可能会改变」). The figures and the runs: plan `CONCEPT_E_DIRECTION_PLAN.md` 9.8, 9.9.
    - What does not come back:
      - where the substructure is known only from a premise that simp or another proof method assumes (`subgroup N ⟹ …` as the goal);
        stated with `assumes` it is a fact (the owner, 2026-12-26, 「接受 1. simp 和证明方法内部」);
      - at a fact with premises (`⋀H. H ∈ A ⟹ subgroup H G`): the fact for the one at hand is to be stated;
        likewise `x ∈ A ⟹ x ∈ N`, which comes at the stated fact `group (subgroup⇘subgroup N⇙ A)` and not at `subgroup N` (7.5, the trigger premise);
      - a copy without a trigger premise.
        A copy that only the direction check withholds, shows no structure and repeats a rule from before is not registered either; that rule meets its goals.
        Before 2026-12-31 `H ≠ {}` at `subgroup H` did not come back for that reason (plan 9.12).
    - On the ported library to `module_hom.thy` nine steps fail with every flag off, with the registration as without it. With `auto_apply_templates` on three do,
      and none once the library declares `normal N ⟹ subgroup N` as `[template_chain!]`. `auto_concept_extraction` alone restores nothing until zone B's step exists.
      The rewritten library, which has such declarations, has no failing step (2026-12-30).
    - Time: about 0.2 ms an instance.
      The new library (`library_1230`, 24 files) takes 39.6 s with the registration and 39.4 s without it (CPU, side by side, 2026-12-30).
      One command with 100 rules that one site withholds takes 0.77 s, without the registration 0.85 s;
      where the theory has recorded five facts on the substructure, 1.91 s against 0.65 s, for 500 instances. It grows linearly with the rules (50 to 400 run).
    - An instance is made once for each rule that gives it: a subring fact with its conditions handed on makes 14 instances of 7 propositions.
      Over the rewritten library 351 of the 1397 instances of import's rules are such a second one, about 0.07 s of 130 s. Likewise after a merge of theories whose lists differ, until the site registers the copy again.
64. Where the catch-up at a theory's beginning on several parents makes a copy (stores a fact), the beginning takes one round of
    `Theory.at_begin` more: Pure's function that empties the table of registered proofs (`thm.ML` 999–1004) changes the theory
    in the next round. The round costs 11–30 ms, nearly all of it Pure's completions of class relations and arities; E's own
    test is one look-up there (8.4). Only at such beginnings, at most one round each.
    - The owner 2026-12-29: 「先接受」. Measured by the Fable agent of `concept_E_import/sites_test_at_begin_20261229/decision_fable.md`
      (2.1, 8). A mark in Pure's completions might spare most of a beginning; not verified, a matter for the Isabelle tree.
65. A copy whose rule matches a premise of its own is not declared (section 5, the item on `simp`, `iff`, `intro`). What is lost:
    - At the unit group of a monoid, `z ∈ Units⇘units⇙ ⟹ z ∈ Units` by `simp` is proved with the copy declared and is left
      without it. It is proved again with `simp add:` the copy's name, after `use_concept "group (monoid.units 𝒮)"`, or with the
      membership as a fact at hand (`using z`), by the library's own template rule.
    - Silent, as every declaration that is not declared.
    - A global instance of the host whose `rewrites` change the defined set no longer gets its own copy, as the note is not
      passed on; it gets no name of it either (`lykr` in `tests/Import/Import_Test.thy`).
    - On the library as it was (2026-12-30) nothing changes: the same 5206 simp rules. Cost of the test: about 45 µs a copy.
    - Implemented in `contrib/concept` 4874779.
    - The owner 2026-12-31: 「准许按 Fable 的改法实施，代价签收」 (`concept_E_import/units_copy_loop_20261230/decision_fable.md`, 4.2).
66. The copy of a rule with the tag `forward_format` has the premises the place brings behind its major premises (6.4). Proofs
    written against the earlier order, with them in front, break: `[OF _ x]` and `[OF q x]`; `rule` with `[q, x]` or `[_, x]`;
    `cases` with `[q, x]`, and with `[0<n, x]` on a copy by xOF at a fact with a premise; `cases` with `[_, x]` leaves schematic
    subgoals instead of failing. The tag exists since 2026-12-31.
    - The owner 2027-01-02 「可以，普通前提也用 B 的摆法」, with this cost in the question
      (`concept_E_import/forward_format_copies_20261231/report_revised_opus.md` §4, §5 Q3 a).
67. The cursor of each import site (8.6, section 14 item 2):
    - Memory: about 100 KB on the library of section 14 item 2. It grows with the import sites and with the places on the lookup
      chain of each.
    - After a merge of theories, a site that either theory changed is read in full once.
    - The comparison of counts walks the lists of notes: 20–36 ms over that library, within the scan's 0.11 s. It grows with the
      sites and the notes; near the bound, the counts are taken once per round.
    - `concept_import.ML` gains 141 lines and loses 71 (the prototype, with its timers).
    - The owner 2027-01-02: 「接受」 for the first, the second and the last; the third he left to the session
      (`concept_E_import/library_figures_20261231/scan/decision/decision_fable.md` §4).
68. A theorem with the tag `forward_format` and one concept premise that a block stores as it is is recorded as a fact of the
    block, as one without the tag is, and no longer as a rule written in a theory (3.3): the third clause of the shape and the
    skipping of repeated additions (3.7) are not asked of it.
    - So a rule given a second name in a block gets a second copy: `lemmas (in mon) lR [dest] = rA[of_concept _]` is a note of
      its own, with a copy `ze.mon.lR` beside `ze.mon.rA`, where it was skipped as a repeat before.
    - Time: about 0.35–0.5 ms a copy per site for each such note.
    - The owner 2027-01-02: 「接受」
      (`concept_E_import/forward_format_copies_20261231/decision_note/decision_fable.md` §5).
69. A theorem with the tag `forward_format` and two or more concept premises that a block stores as it is is a note, where the
    same statement without the tag, written with a major premise in front, is none (3.3). The attribute makes one theorem of
    the two writings, so they cannot be told apart.
    - The owner 2027-01-02: 「接受」 (`thyW` against `thyV`, the same report).
70. A copy that the user declares or adds as a simp rule himself (`declare r[of_concept "P", simp]`, `simp add: r[xOF th]`) has no
    name in the simp trace, as `r[of t]` has none (10.3). `lemmas` gives it a name; the copies that the import declares keep the
    rule's name there (7.1).
    - The owner 2027-01-03: 「接受」 (`concept_E_import/copy_name_hint_20270102/decision_fable.md` §6, cost 1).
    - Costs 2 and 3 of that report are repaired instead: section 14 item 18.

## 待定

2. 库里怎样写 cong 规则的下标前提（4.4）。
3. 合并时补齐里的登记受哪个上限值管、被拦下时提示出在哪里；`of_concept` 或 xOF 在证明里现做副本、登记被上限拦下时印不印提示（与 B 区一起定）。
5. 移植库时，第 15 节第 25 项那种情形多不多（第 14 节第 9 项）：on the trial products, opaque, none; transparent, most laws miss.
7. Concept hands to the templates each concept fact that enters the intro table of a context, and each entry of a theory's table: zone B's step, decided, not built
   (plan `CONCEPT_E_DIRECTION_PLAN.md` section 9, item 11). It gives the withheld rules (7.5) in the instance context without anything written by the user:
   the axiom handed over at the opening of a block or an instance context is applied to the templates.
8. Once the two tests of section 5 are implemented, "已知、暂未签收的代价" item 3 is measured again, with zone B's changes to the search.
9. A lemma stored without the block's premise by `no_concept_axiom` is no note and has no copies at sites (3.3); it has none by
   `r[of_concept "C t"]`, and the dynamic import offers none of it on a structure in another writing (10.1): to be told to the
   owner with the library's figures; he accepts it or asks for a remedy.

## 已知、暂未签收的代价

1. 同一个 family 的成员写在一串越来越窄的 sort 上时，下层的规则在每个更窄的 sort 上各重做一份副本，工具不丢（第 11 节）；
   用 `where P = t` 接上一层的实例不重做（6.9）。
2. `[concept_import_simp]` 加进来的规则不给 intro table 条目的变量取值（6.6）：条目 `sfm (sfp {x. x ∈ ?S})` 不会由 `Pow_iff` 多出 `sfm (sfp {x. x ⊆ ?B})`（B 区文件 32.9）。
   补救：把实例上的那条陈述写出来、声明成 `[concept_intro]`；关于一个实例、要给出值的等式写进那个实例的 `rewrites`。
   关于一个结构的某个 view 的等式（如 `group.monoid (gc y) = mc y`）也是这样，补救见 B 区文件 32.9。
   An equation on a view of a bare structure variable (`group.monoid K = mbase K`) has losses of its own; they and the remedy are in 6.6.
3. 副本开头的 q 证不出时，simp 每次先为它做一次失败的搜索（6.4），在 instance context 里写的 lemma 也一样。
   例：group 的块里，`A ⊆ carrier ⟹ x ∈ A ⟹ y ∈ A ⟹ x * y ∈ A`（`A` 不知道是子群）在 `group.subgroup` 处的副本上不成功，要 0.12–0.17 秒；
   换成像集 ``f ` A`` 要 0.6–1.2 秒；q 放在后面时是 0.02–0.07 秒、0.10–0.14 秒。
   把 q 放到后面只是挪动代价：在没有登记 `subgroup carrier` 的库上，证得出的 `x ∈ carrier ⟹ y ∈ carrier ⟹ x * y ∈ carrier`
   从 0.007–0.019 秒变成 0.21–0.24 秒。九个目标在两种次序下证出与否相同。
   实测与决定：`concept_E_import/e1_premise_order_20261224/decision_fable.md`（Fable，2026-12-24；concept migration 提出的 E-1）。
   消除它属于 B 区（这次失败的搜索的代价；simp 试 concept 条件的次序），由 B 区去问作者。
   Once the two tests of section 5 are implemented, the copies of this item's examples are no longer declared, and the cost remains only
   at the copies that are still declared; it is then measured again, with zone B's changes to the search, and this item rewritten. 【待定：结果】
4. A copy can loop with no variable lost, as at a stock interpretation. `e (mult x y) = mult (e x) (e y) [simp]` at an instance on
   the integers with `e = λx. 0` is `0 = 0 + 0`, and it is declared (the item on `simp`, `iff` in section 5 does not look at it:
   it is no test for a copy that loops). `simp` then does not end, as with the same rule from a stock interpretation: the
   simplifier's loop detection is off by default (`simp_loop_detection = "none"`, since the concept tree's 80513d3, which brings
   generic_mksimps 170252d; daily has it). With `using [[simp_loop_detection = skip]]` it stops with an error that names the
   rule: "The simplifier cannot simplify 0, since this rewrite step needs 0 simplified again: 0 ≡ 0 + 0 (rule "pe.e_mult")".
   Before that merge it stopped with this error by default. The import's own pass is not concerned: it makes the copy; the loop
   is in the user's `simp`. The copy was declared before `contrib/concept` e844375 (the item on `simp`, `iff` in section 5) as well.
   Found beside that item's decision (`concept_E_import/a1_loop_20261227/decision_fable.md`); told to the owner on 2026-12-29,
   with the change of default; not signed.
   A copy whose left side (for `intro`, its conclusion) matches a premise of its own is no longer declared (the item on `simp`,
   `iff`, `intro` in section 5); the loops that remain are those through the right side and through several rules.
