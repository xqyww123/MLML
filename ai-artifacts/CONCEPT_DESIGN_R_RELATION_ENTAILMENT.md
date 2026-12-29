# relation entailment engine 设计（`Cong_Entailment`）

本文件只写 relation entailment engine 现在的设计：它回答什么、接口、规则、用户可见的文案、已接受的代价，以及 concept 怎样用它。
没有定的地方标【待定】，作者没有签的代价标【未签】，并在文末"待定"与"已知、暂未签收的代价"两节里各列一次。
engine 在 feature `extended_cong` 里；调用它的 simplifier 一侧的设计在 extended cong 的设计文件（`EXTENDED_CONG_PLAN.md`）里，不在这里。
维护：会话 relation entailment。

## 0. 本质

- extended cong 让 simplifier 在被化简的项的每个 position 上带着一个 relation（relation of a position），按它改写。
  一条规则陈述的 relation `T`（如 rewrite rule `conds ⟹ U l r` 里的 `U`）只有蕴含此处的 relation `S` 时，才能在此处用。
- relation entailment engine 只回答一个 question：一个 relation `T` 是否蕴含一个 position 上的 relation `S`。
- 谁蕴含谁，只由用户用 `[cong entailment]` 声明的 entailment rule 给出。
- engine 只看 relation 选 path，自己不证任何 condition；condition 由调用方（系统的 simplifier）去证。
- 回答是 `No_Rule`，或 `Entails {first, ties}`：`first` 是 engine 找得到的 path 里按固定次序最前的那条；`ties` 被调用时才去找与 `first` 的 cost 完全相同的别的 path。
- path 在提问时搜索，不预先算 closure。
- 回答只取决于 `T`、`S`、table 与提问的 context 的 theory 的 class algebra，所以缓存在 table value 上，跨多次化简重用。
- engine 还持有 relation 的 registry：每条 registration 带它的 reflexivity 定理；transitivity 规则不在 registry 里（3.1）。

## 1. 术语

- **relation**：一个类型为 `'a ⇒ 'a ⇒ prop` 的闭项（不含 loose bound variable，可以含 schematic variable），在 engine 里总是 β-η 范式，用 `aconv` 比较。
- 例：HOL 里用户写的 `eq G :: 'a ⇒ 'a ⇒ bool`，在 engine 里是 relation `λx y. Trueprop (eq G x y)`；下文简写成 `eq G`。`x =⇘G⇙ y` 即 `eq G x y`。
- **related terms**：relation 作用到的那两个项。
- **body**：relation 作用到 `Bound 1`、`Bound 0` 之后的 β 范式；这两个 loose bound variable 就是 body 里的 related terms。
- **head** 与 **parameter**：把 body 写成 `h t₁ … tₘ`（`h` 不是应用），`h` 是一个 head；不含 loose bound variable 的 argument 是一个 parameter；
  自己就是 related term 的 argument 原样留着；其余 argument 照样再拆（`λz. u` 拆它的 body）。
- 例：`eq G` 的 head 是 `Trueprop`、`eq`，parameter 是 `G`；`λx y. Trueprop (cong x y m)` 的 head 是 `Trueprop`、`cong`，parameter 是 `m`。
- **pattern**：带 schematic variable 的 relation（`eq ?G`）；**instance**：把 pattern 的 schematic variable 换成项得到的 relation（`eq G`）。
- **shape**：把一个 relation 的每个 parameter 换成新的 schematic variable、其中的 free type variable 也换成 schematic 的，得到的 pattern。
- **entailment rule**：用 `[cong entailment]` 声明的、relation 之间的规则，定理 `conditions ⟹ A x y ⟹ B x y`。
  最后一个前提 `A x y` 是它的 **predicate premise**，`A` 是 **premise relation**，`B` 是 **conclusion relation**，两者合称这条规则的两个 **end**；其余前提是它的 **conditions**。
  - 它与 concept 的 user-registered entailment（`C ?S ⟹ D ?S`）是两回事。单说"entailment"指的是 concept fact 之间的那一种；本文件说到自己的规则时总写全"entailment rule"。
  - 接口里的类型 `entailment`（第 8、12 节）说的是一个回答里的一条 path，两者都不是。
- **conditional rule**：至少有一个 condition 的 entailment rule。
- **related variables**：一条 entailment rule 自己的那两个被关联的 schematic variable（`?x`、`?y`）。
- **registry**：登记的 relation 的表，每一项是一条 **registration**。
- **table**：存着声明的 entailment rule 的数据；**table value**：某一时刻的 table，是一个不可变的值。
- **record**：table 里的一条规则；**stamp**：record 在 table 里的先后，后存的大。
- **question**：一对 relation（`T`，`S`），问 `T` 是否蕴含 `S`；一次调用问一个 question。
- **variables of the question**：`T`、`S` 自己带的 schematic variable（项的与类型的），来自被化简的项。
- **relation of a position**：simplifier 在被化简的项的一个 position 上带着的那一个 relation；交给 engine 的 `S` 是它照写的样子，或它的 normal form（第 9 节）。
- **path**、**edge**、**cost**、**key**、**first path**、**ties**、**identity path**：第 6 节。
- **step**、**settled**、**unsettled result**、**enlarges**、**walk from S**、**walk from T**、**walked on**、**compared only**、**kind**、**way**、**take**、**arrival**、**exhausted**：第 7 节。
- **normal form**：第 5 节。
- 强与弱：`T` 蕴含 `S` 时说 `S` 比 `T` 强（它允许的改动更多）；`≡` 最弱。
- **class algebra**：一个 theory 的 class 与 arity。
- **solver slot**：系统的 simplifier 的 simpset 里证 condition 用的那张表（feature `extended_cong` 加的；用 `Raw_Simplifier.add_condition_solver` 往里登记）。
- **visible proof context**：`Context.Proof ctxt`，并且 `Context_Position.is_visible ctxt`。

## 2. 范围、位置、性能要求

- engine 只处理二元 relation：类型为 `'a ⇒ 'a ⇒ prop` 的闭项。
- 规则用 Pure 的 `⟹` 写，不用 `≤`。
- engine 不假设任何 object logic；HOL 的 `Trueprop` 这类 judgment 只是 relation 这个项的一部分，engine 不认识它。
- engine 里用到的常量只有 Pure 的 `≡` 与 `⋀`。
- engine 不推广到 predicate 之间的蕴含（related terms 类型不同，或多于两个）。
- engine 是一个单独的 engine，与 `concept_fact` 无关；concept 的 user-registered entailment 不归它管。
- 文件 `Pure/cong_entailment.ML`，structure `Cong_Entailment`，在 feature `extended_cong` 的树里，在 `conv.ML` 之后、`raw_simplifier.ML` 之前加载。
- 缓存的机制是通用模块 `Generation_Cache`（`Pure/Concurrent/generation_cache.ML`，设计在 `GENERAL_CACHE_MODULE_PLAN.md`），也在 feature `extended_cong` 里。
- 配置项 `cong_entailment_trace`。
- engine 没有 merge hook，没有 `Theory.at_begin`、`Theory.at_end`，没有任何全局状态：缓存是 table value 的一部分。
- 没有用 engine 去证 `⋀x y. T x y ⟹ S x y` 这种目标的 proof method。
- 性能的目标：一次推理在 100 µs 以内，含找 path 与造定理，不含证 condition 的时间；化简时每秒会有上万次调用。
  少数 question 第一次问时超过（第 13 节第 13 项）。
  【待定：真实的负载、别的机器还没有量（待定 1）】

## 3. registry

### 3.1 登记

- 用户在 reflexivity 定理上写 extended cong 的 `[cong "R"]` 登记 relation（`EXTENDED_CONG_PLAN.md` 3.1）；`[cong "R"]` 由此调 `register_relation`。
- `register_relation conv {relation, reflexivity}` 把一个 relation pattern 连同它的 reflexivity 定理登记进 registry。
- transitivity 规则不随登记存：系统的 simplifier 用到一个 relation instance 时，在当前 context 的 `[trans]` 里找合它的规则，
  取条件不提这个 instance 之外的变量的最后一条（`EXTENDED_CONG_PLAN.md` 3.1）。engine 不管 transitivity。
- reflexivity 必须对整个类型成立。
- reflexivity 可以带 condition；condition 只能提到 relation 的 parameter（如 `monoid M`），不能提到 related terms。
- 例：只在 carrier 上自反的 `x ∈ carrier S ⟹ x .= x` 不能作为 reflexivity 登记。
- 每条 registration 存：
  - 登记时写的 pattern `P`（β-η 范式），连同实例化到恰好说 `P` 的 reflexivity；
  - `P′`：`P` 的每个 parameter 各自由登记时的 conversion 化成 normal form 得到的 pattern，连同改写到 `P′` 上的 reflexivity（condition 照原样）。
- `P′` 只在它与 `P` 不是同一个项、并且 `P` 的每个变量与类型变量都还在 `P′` 里时才存；否则这条 registration 只有 `P`。
- 例：登记 `eq (fst (?G, ?H))`，它的 normal form `eq ?G` 丢了 `?H`，所以只存 `P`。
- 两条 registration 相同：`P` 相同，并且 `P′` 相同（或都没有）；变量名不计。相同的再登记换掉原来那一条。
- `P` 相同、给的定理不同、而 `P′` 不同（两次之间多了 simp 规则）的再登记是新增，后登记的优先。
- 重叠的 pattern（已有 `eq ?S`，又登记 `eq G`）是新增。
- `P` 与给的 reflexivity 都相同的再登记什么也不改。
- 登记不能撤销。
- `≡` 一开始就登记着（`Drule.reflexive_thm`），不能删，也不会重复。
- registration 不带 symmetry 定理；engine 的搜索从不用 symmetry。要把规则调头的一方（系统的 simplifier）在调头时到当前 context 的 `[sym]` 里找。
- registry 与 table 是 engine 数据的两部分：登记只改 registry，不往 table 里放任何规则，不碰 table，也不碰 table 的缓存。

### 3.2 读 registry 的函数

- `has_relations ctxt`：registry 里除了 `≡` 还有别的 registration 时为真；一个也没有时，系统的 simplifier 整个跳过 extended cong 加的功能。
- `read_statement ctxt prop`：拿命题查一次 registry，对取到的各条 registration 从后登记的起，先用 `P`、再用 `P′`（有的话）单向匹配这个命题；
  第一个匹配上的给出命题所说的那个 instance 和两个 related terms；都匹配不上是 `NONE`。
- `read_statement` 不化简，不证明。
- `reflexivity ctxt maxidx V`：只管 `≡` 与 registration 的 instance；同样从后登记的起、先 `P` 后 `P′` 去匹配 `V`；
  交回的定理说的是 `V` 原样，condition 留作前提，定理自己的变量抬到 `maxidx` 之上。
- 交回的形状：`C_1 ⟹ … ⟹ C_k ⟹ V ?x ?x`。
- 都匹配不上时交回 `NONE`，不抛异常；这个函数不缓存。
- 一个 instance 若既不是 `P` 的 instance、也不是 `P′` 的 instance（例如在局部前提之下化得比 `P′` 更远），就取不到它的 reflexivity，
  `read_statement` 也读不出说它的命题。【未签】
- 例：登记 `eq (carrier_of ?G)`、`P′` 是 `eq (carrier ?G)` 时，写成这两种的 instance 都答。

### 3.3 `≡`

- 没有一条 record 的 conclusion relation 是 `≡`（检查 9），所以除了 `≡` 没有 relation 蕴含 `≡`；系统的 simplifier 依赖这一条保证。
- `≡` 不是 table 里的根：登记 relation `R` 时不往 table 里放"`≡` 蕴含 `R`"的规则。
  所以 `entailed` 只经 premise relation 是 `≡` 的、用户声明的规则回答"`≡` 蕴含 `S` 吗"。
  系统的 simplifier 不从 `≡` 出发问（本节末条），所以这样的规则它用不到；它们说的"`≡` 蕴含 `R`"，调用方本来就由 reflexivity 得到。
- "`≡` 蕴含登记过的 relation"由调用方用 reflexivity 定理得到：
  - `entailment_of_reflexivity R refl`：给 `R` 与 `conds ⟹ R ?a ?a`（`?a` 不在 `R` 里，也不在 conds 里；conds 可以已被消去），先造一次一般的定理，交回一个函数。
  - 那个函数对每一对 `(t, u)` 给出 `conds ⟹ t ≡ u ⟹ R t u`，`R`、conds、`t`、`u` 原样不动；`t`、`u` 的类型必须恰是 `R` 关联的类型。
- 从 `≡` 出发的 question（`T` 是 `≡`），系统的 simplifier 不问 `entailed`，用 `entailment_of_reflexivity` 造定理。

## 4. entailment rule

### 4.1 声明与删除的写法

- 用 `[cong entailment]` 声明，用 `[cong entailment del]` 删除。
- `[cong entailment "λx y. …"]` 可以带一个 term 指明 conclusion relation；`del` 不带 term。
- `[cong "W"]` 写在 `reads_as_rule ctxt (SOME W)` 读得出、又不是 symmetry 的形状的规则上时，同 `[cong entailment "W"]`；
  `[cong del "W"]` 同样删除它（`EXTENDED_CONG_PLAN.md` 3.5）。
- 这个 attribute 由系统的 simplifier 的 `cong` attribute 解析：读 term 时把它的类型约束到 `?'a ⇒ ?'a ⇒ _`（写错类型就是 Isabelle 自己的类型错误），
  再调 engine 的 `declare_rule`，传 `Simplifier.rewrite` 作 conversion。
- attribute 不先 rulify：定理照写出来的样子读，与 `[trans]`、`[sym]`、`[cong]`、`[cong "R"]` 一样。
  用 object logic 的 `⟶`、`∀` 写的规则没有 Pure 的前提，照文案 1 被拒绝；用户用 `⟹` 陈述，或写 `[rule_format, cong entailment]`。
  不自动 rulify 的理由：rulify 改写整个命题，分不清规则自己的 `⟶`、`∀` 与 relation 的 body 里的（如 conclusion relation `λf g. ∀x. f x = g x`）。
  TAT 在认种类之前自己先 rulify，并在 attribute 之前写出 `rule_format`（TAT 那边的设计）。
  文案 1 只说规则没有前提，不提 `rule_format`。【未签】

### 4.2 把一条定理读成规则

- 最外面的 `⋀` 先变成 schematic variable，定理化成 β-η 范式。
- 最后一个前提是 predicate premise，其余前提是 conditions。
- 没给 term 时：用 `read_statement` 读结论，后登记的优先。
- 给了 term `R` 时：只用 `R` 的 shape，把它作用到两个新的 schematic variable 上去匹配结论，那两个变量绑到的就是 related terms；
  `R` 不必登记过；`R` 里写的 parameter 与类型不拿去核对定理。
- 结论里的两个 related terms 必须是两个不同的 schematic variable，它们就是这条规则的 related variables。
- conclusion relation 是 `λx y. 结论`，premise relation 是 `λx y. predicate premise`（把 related variables 抽象出来）。
- premise relation 不必登记过。
- predicate premise 写成 `R ?y ?x` 时读成 `λx y. R y x`；所以 symmetry 定理 `R ?x ?y ⟹ R ?y ?x` 读成"`R` 的 converse 蕴含 `R`"。

### 4.3 拒绝的规则

- 读不成规则的：文案 1、2、3、4。
- premise relation 或 conclusion relation 的某个 head 是 schematic variable：文案 8。
- conclusion relation 是 `≡`：文案 9。
- 两个 end 是同一个项（`aconv`）：文案 13。
- 某个 end 不是 higher-order pattern：文案 12。
- condition 里出现 related variable：文案 6。
- condition 里有两个 end 都不出现的变量，项的变量与类型变量都算：文案 7。
- 检查的先后：1、2、3、4；8、9；13；12；6、7。报第一个不合格处。
- 两个 end 能 unify 而不是同一个项的规则照收，与别的规则一样用。
- 例：`subgroup ?H ?G ⟹ x =⇘?H⇙ y ⟹ x =⇘?G⇙ y` 的两个 end 能 unify，在两个 walk 相接处起作用；
  `x =⇘?G⇙ y ⟹ x =⇘mon_of ?G⇙ y` 换开变量名之后能接上它自己，照收，对 `?G` 写一条就够。
- 检查 6、7 保证：engine 交回的每个 condition 都不含规则的变量（可以含 variables of the question），调用方从不需要猜一个变量。

### 4.4 声明的步骤

1. 写下的定理已是声明过的规则（用 `Thm.eq_thm_prop` 比）：数据原样不动，table value 与它的缓存都留着。
2. 第一遍检查（4.3），不合格时照 4.5 报错或静默。
3. 用传来的 conversion 把两个 end 化成 normal form（第 5 节），把定理改写到它们上面，再化成 β-η 范式。
4. 对化简之后的规则做第二遍同样的检查，在任何 context 里都静默。
5. 化简之后的规则成为一条带下一个 stamp 的 record，存进 table；得到一个新的 table value，带一个新的空缓存。

- 写下时两个 end 不同、化成 normal form 之后成了同一个项的规则，在第 4 步静默地不进表。
- 过了两遍检查的规则一定存下，之后不再被拒绝；声明时不给规则分类，不与别的规则相接。
- locale 的重放（`Locale.init`、interpretation、往已有解释的 locale 里加 fact）照声明的步骤做，静默。

### 4.5 报错还是静默

- 只在 visible proof context 里，不合格的规则是 ERROR：第一遍检查的文案，后面跟打印的定理。
- 在 `Context.Theory` 上、或在不可见的 context 里（locale interpretation 的重放、`includes`、`unbundle`、`interpret` 等），不合格的规则静默地不进表；
  `cong_entailment_trace` 开着时连同文案与定理打印出来。
- 用户在 theory 层写下的 `[cong entailment]`（如 `lemma … [cong entailment]`）也在 visible proof context 里用一遍，所以照样报错。
- 所以写进 `bundle` 的不合格规则在 `bundle` 命令上报错，打开这个 bundle 时静默。
- 这个判断是导出的函数 `written_by_user`；extended cong 的 `[cong "R"]` 用同一个函数，两处在同样的地方报错、在同样的地方静默。
- 从 `context fixes … begin … end` 块导出时，块里固定的变量变成 schematic variable，只有检查 7、8、12 可能新不合格；
  这样的规则在 `end` 之后静默地不在表里，trace 开着时打印。

### 4.6 删除

- `[cong entailment del]` 拿掉写下的定理与给的定理 `Thm.eq_thm_prop` 的每一条 record；得到一个新的 table value，带新的空缓存。
- 删一条没有声明过的规则什么也不做，不出声，table value 与缓存不变。

### 4.7 `reads_as_rule`

- `reads_as_rule ctxt (SOME R | NONE) th` 恰好做 `declare_rule` 的第一遍检查，回答 `th` 过不过；term 的意思与 `declare_rule` 的相同。
- 回答与 visibility 无关，与 `th` 是否已经声明过无关。
- 第二遍检查它不做，所以它答"读得成"的规则仍可能在声明时被静默跳过。
- 系统的 simplifier 的 `rule_kind`（extended cong 的设计文件）去掉 judgment 之后，取结论的头部的参数里、在结论里只出现一次的两个同类型的变量，
  它们也须是最后一条前提的头部的参数；把这两个变量抽象出来得到候选 conclusion relation（每一对只按它们在结论里的先后取一次），
  每个候选 `R` 问一次 `reads_as_rule ctxt (SOME R) th`；
  结论已能由 registry 读出时只问 `NONE`；恰好一个候选过，就是"conclusion relation 还没登记的 entailment rule"。
- agent 经 TAT 的 `reasoning_rule` 标出的规则，由 `rule_kind` 认出是不是 entailment rule。

### 4.8 报错文案（逐字；编号不连续）

每句后面跟打印出的那条定理。`R` 是打印出的 relation，`?x`、`?p` 等是打印出的变量。

1. 没有前提：`Bad entailment rule: it has no premise:`
2. 没给 term，结论又不是任何登记过的 relation 的命题：`Bad entailment rule: its conclusion is not a statement of a registered relation; name its relation as in [cong entailment "λx y. …"]:`
3. 给了 term `R`，结论对不上它：`Bad entailment rule: its conclusion is not a statement of the relation R:`
4. 结论里的两个 related terms 不是两个不同的 schematic variable：`Bad entailment rule: the related terms of its conclusion are not distinct schematic variables:`
6. condition 里出现 related variable：
   - 一个：`Bad entailment rule: the related variable ?x occurs in its conditions:`
   - 两个：`Bad entailment rule: the related variables ?x and ?y occur in its conditions:`
7. condition 里有两个 end 都不出现的变量（类型变量打印成 `?'b`，与项的变量列在一起）：
   - 一个：`Bad entailment rule: the variable ?p of its conditions occurs in neither of its relations, so it cannot be determined:`
   - 两个：`Bad entailment rule: the variables ?p and ?q of its conditions occur in neither of its relations, so they cannot be determined:`
   - 三个以上：`Bad entailment rule: the variables ?p, ?q and ?r of its conditions occur in neither of its relations, so they cannot be determined:`
8. 某个 head 是 schematic variable：
   - premise，一个：`Bad entailment rule: its premise relation R has the schematic variable ?v as a head:`
   - premise，两个：`Bad entailment rule: its premise relation R has the schematic variables ?v and ?w as heads:`
   - premise，三个以上：`Bad entailment rule: its premise relation R has the schematic variables ?u, ?v and ?w as heads:`
   - conclusion，一个：`Bad entailment rule: its conclusion relation R has the schematic variable ?v as a head:`
   - conclusion，两个：`Bad entailment rule: its conclusion relation R has the schematic variables ?v and ?w as heads:`
   - conclusion，三个以上：`Bad entailment rule: its conclusion relation R has the schematic variables ?u, ?v and ?w as heads:`
   - 两个 end 都有：`Bad entailment rule: both of its relations have a schematic variable as a head:`
9. conclusion relation 是 `≡`：`Bad entailment rule: its conclusion relation is ≡, which nothing but ≡ may entail:`
12. 某个 end 不是 higher-order pattern（如 `mono ?f ⟹ eq ?G ⟹ eqm (?f ?G)`）：
   - premise：`Bad entailment rule: its premise relation R is not a higher-order pattern:`
   - conclusion：`Bad entailment rule: its conclusion relation R is not a higher-order pattern:`
   - 两个 end：`Bad entailment rule: neither of its relations is a higher-order pattern:`
13. 两个 end 是同一个项（如 `eq G x y ⟹ eq G x y`）：`Bad entailment rule: its premise relation and its conclusion relation should not be the same:`

- question 与缓存没有会让用户看到的失败，所以没有它们的文案。

### 4.9 打印

- 没有打印 table 的命令。`print_simpset` 在 table 里有规则时多打印一段，排在 "extended congruences:" 一段之后，标题逐字是 `entailment rules:`。
- 这一段列出 `dest_rules` 交回的东西：声明过的规则照写下的样子，先声明的在前。删掉的规则不在里面；被静默跳过的规则从没进过表，也不在里面。

## 5. normal form

- 一个 relation 的 normal form：它的每个 parameter 各自单独交给 conversion；含 loose bound variable 的 argument 往里走；head 都不动，related terms 的位置不动。
- 在 body 里走进 `λ` 时用 `Conv.abs_conv`，conversion 拿到的是多固定了那个变量的 context；在 body 的顶层，conversion 拿到给的 context 原样。
- 结果化成 β-η 范式；没有变化时 `normal_form` 交回 `NONE`。
- 化简用 contextual simplifier（`Simplifier.rewrite`），不假设任何专门的 simpset。
- 什么时候化：声明规则、登记 relation 时由 engine 化；调用方要问 normal form 之间的蕴含时，由它用自己的 conversion 化；实例化规则之后不化，搜索中走到的 relation 不化。
- 例：`mon.eq (group.monoid int.group)` 由 simp 化成 `mon.eq int.monoid`，只化 parameter 就够了。
- head 不动，所以 `eq c`（`c` 是有定义的常量）与 `c` 的定义给出的那个 relation 是两个不同的 relation。

## 6. path 与次序

- 从 `T` 到 `S` 的一条 **path** 是一串 **edge**，每条 edge 由一条 record 造出；没有 edge 的 path（`T` 与 `S` 是同一个项）是 **identity path**。
- 一条 path 的 **cost** 是一对数（用到的 conditional rule 的条数，edge 的条数），按字典序比；一条规则用两次算两次。
- 一条 path 的 **key** 是 `(c, s, q)`：`(c, s)` 是它的 cost，`q` 是它各条 edge 的 record 的 stamp，从 `S` 往 `T` 读。
- path 的次序：先比 `c`，小的在前；再比 `s`，小的在前；再按字典序比 `q`，stamp 大的在前（后存的规则在前，紧挨着 `S` 的那条先比）。
- 一个 question 的 **first path** 是 engine 找得到的 path（7.5 说的那种样子）里在这个次序下最前的一条。
- **ties**：cost 恰好等于 first path 的 `(c, s)` 的别的找得到的 path，照同一次序排；conditional rule 一样多而 edge 更多的 path 不算 ties。
- condition 不参与选 path。
- 每条存着的规则在每一步都是候选：规则不分种类，不预先相接，不算 closure。
- 一条规则在一条 path 上可以用多次；能找到的 path 的样子由 7.5 限定。
- 两个 end 相同的两条规则不合并成一条 condition 取 or 的规则：它们是 cost 相同的两条 path，依次试。

## 7. 搜索

搜索从两头同时找：walk from S 从 `S` 出发逆着规则走，walk from T 从 `T` 出发顺着规则走，各按 key 的次序 take；
两半接上就是一条 path（arrival）；最好的 arrival 不可能再被超过时停（找 ties 时见 7.8）。

### 7.1 一次调用

- `entailed ctxt T S`：`T` 在前。
- `T`、`S` 是 β-η 范式，它们的 parameter 照给的样子，不必是 normal form；可以带 variables of the question；不传 maxidx。
  - 存着的规则的两个 end 是 normal form，所以一个 parameter 不是 normal form 的 relation 只对得上照这个样子匹配它的规则。
- `entailed` 不看 registry：一个 relation 是不是某条 registration 的 instance 对它没有区别，它只按 table 回答。
- `T` 与 `S` 是同一个项：交回 identity path，没有 condition，`ties ()` 是空表，不进缓存。
- table 里一条 record 也没有：`No_Rule`，不进缓存。
- 否则查缓存（第 10 节）；命中就交回；落空时搜索（搜索时不拿锁），把回答插进缓存，再交回。

### 7.2 variables of the question 从不被实例化

- 做法与 simplifier 固定被化简的项的 schematic variable 的做法相同：搜索里用到的规则把它的变量（项的与类型的）抬到 question 自己的最大 index 之上，
  然后只做单向匹配；不用 structure `Variable`。
- engine 里任何地方都不做 unification：声明时不做，搜索时也不做。
- 抬高只在一次搜索内部：每条 edge 的匹配存成 record 自己变量名上的一次同时实例化；缓存里没有抬高过的名字，造定理时也不抬高。
- 两个 end 都不带 schematic variable 的 record 从不抬高。

### 7.3 大小

- 一个 relation 的大小是它的 body 的 term size；大小相同时再比类型的大小（不数 sort）；variables of the question 当作常量算。
- 大小只决定一个 step 的结果要不要继续走，从不用来在 path 之间选。
- 类型的大小要算：规则 `eq (k :: ?'a list T) ⟹ eq (k :: ?'a T)` 逆着走只比项的大小会永远走下去。

### 7.4 step

- 一个 relation 是 **settled**：它不含任何 record 的变量（可以含 variables of the question）；`S` 与 `T` 都是 settled。
- 从 settled 的 `X` 逆着走一个 **step**（在 walk from S 里）：取 conclusion relation 就是 `X` 的 record，
  以及 conclusion relation 带变量、经 net 筛出、单向匹配 `X` 成功的 record；结果是它们的 premise relation（作用匹配）。
- 从 settled 的 `Z` 顺着走一个 step（在 walk from T 里）：同上，把 premise 与 conclusion 对调。
- step 的结果不含它的 record 的变量时是 settled；否则是 **unsettled result**，连同 record、匹配与来处留着。
- 一个 step **enlarges**：它的结果是 settled，并且比来处大。
- step 结果的 key 是来处的 key 加上这条 record：conditional rule 时 `c` 加一；`s` 总是加一；stamp 在 walk from S 里加在 `q` 的末尾，在 walk from T 里加在 `q` 的最前。
- 这个 key 在做匹配之前就知道：key 不可能排到已找到的最好的 path 之前的 step 不去匹配。

### 7.5 两个 walk

- **walk from S** 以 `S` 为根，由逆着走的 step 组成；**walk from T** 以 `T` 为根，由顺着走的 step 组成；两个根的 key 都是 `(0, 0, [])`。
- 每个 walk 有一个按 key 排的队列；每次 **take** key 最小的一项。
- step 结果的去向：settled 且不比来处大 → **walked on**；settled 且比来处大 → **compared only**；unsettled result 不再走，只与另一个 walk 比（它没有 kind，见下）。
- walked on 与 compared only 是一个 settled relation 在一个 walk 里的两种 **kind**；一个 settled relation 以每种 kind 至多被 take 一次，
  记下它在这种 kind 下最小的 key 与 **way**（record、匹配、来处）。
- unsettled result 也进队列，按 key 被 take，每个至多被 take 一次；它没有 kind。
- 被 take 的 walked-on relation 当场做出它的各个 step；compared-only 的结果不再走，只与另一个 walk 比。
- 所以 engine 找得到的 path 是这个样子：它的两半各从自己的根读起，是一串不 enlarge 的 step，末尾可以有一步 enlarge 的；
  两半在一个 settled relation 处相接，或由一条两个 end 都匹配的规则接起来。
- 从 `T` 读到 `S`，path 上至多有一个 relation 比它两边的邻居都大。

### 7.6 arrival

- 一次 **arrival** 把 walk from S 里 take 过的一样东西与 walk from T 里 take 过的一样东西接成一条 path；有三种：
  - 同一个 settled relation 在两个 walk 里都被 take 过；arrival 的 key 是两半的 key 接起来（`S` 那一半在前）。
  - walk from S 的一个 unsettled result `(e, θ, X)` 与 walk from T 取过的 settled `Z`：record `e` 的 premise relation 接着 `θ` 单向匹配 `Z` 成功；它自己的 edge 是 `Z → X`。
  - 镜像：walk from T 的 unsettled result 与 walk from S 取过的 settled relation。
- 两个 unsettled result 从不相遇（那要 unification）。
- arrival 的 key 在匹配之前算出；不可能排到最好的之前的不去匹配。
- arrival 自己那条 edge 的规则两个 end 都匹配过，所以 condition 里不留未定的变量：condition 里带未定变量的 path 根本不会形成。
- 一次 arrival 的 path 与已记下的某次 arrival 的 path 是同一串 edge 时，是同一条 path。

### 7.7 搜索与停止

1. lookup at S：做出 `S` 的各个 step，每个结果与 `T` 比（settled 的用 `aconv`，unsettled 的接着 `θ` 匹配 `T`），得到全部一条 edge 的 path。
2. 其中有不带 condition 的，就以 key 最前的一条当场作答。
3. 否则，带 condition 的一条 edge 的 path 里最前的一条（有的话）在两个 walk 开始之前就成为目前最好的 arrival。
4. roots：`S` 与 `T` 各在自己的 walk 里先被 take（各自与另一个 walk 比）。
5. 之后，目前 take 得少的那个 walk（一样多时是 walk from S）take 它 key 最小的一项；
   key 不在目前最好的 arrival 之前的项、step 与 arrival 都丢掉；更靠前的 arrival 成为最好的。
6. 一个 walk **exhausted**：它的队列里、以及它做出过的 compared-only 结果与 unsettled result 里，都没有 key 在最好的 arrival 之前的东西。
7. 一个 walk exhausted，或两个队列里都没有 key 在最好的 arrival 之前的项：停。回答是最好的 arrival 的 path；没有 arrival 时是 `No_Rule`。

### 7.8 找 ties

- 只在一个缓存的回答的 `ties ()` 第一次被调用时找；找到后存进那个缓存的回答。
- 记 first path 的 cost 为 `(c₀, s₀)`。
- `s₀ = 1` 时：重做一次 lookup at S，取别的 cost 为 `(c₀, 1)` 的一条 edge 的 path，按 key 排。
- 否则从 7.7 第 4 步起重做两个 walk，改三处：
  - conditional rule 条数超过 `c₀` 或 edge 数超过 `s₀` 的项、step、arrival 都丢掉（代替第 5 步按最好的 arrival 丢）；
  - 没有最好的 arrival：每个不超界的 arrival 都记下；两个队列都空、即没有 cost 不超过 `(c₀, s₀)` 的项时才停（第 6、7 步不用）；
  - 每个 relation 对每种 kind 记下到它 cost 最小的每一条 way。
- 最后读出 cost 恰好是 `(c₀, s₀)` 的每一条 path（同一串 edge 算一条），按次序排，去掉 first path。

### 7.9 停机与确定性

- 搜索一定停：每个 walk 只 take 有限个 relation（每个以每种 kind 至多一次），unsettled result 也只有有限个；找 ties 也停。
- 回答只由 `T`、`S`、table（record 与 stamp）与 class algebra 定下；与哪个 walk 先走、队列里 key 相同的项的先后、回答出自缓存还是出自搜索、哪个线程、抬高的量都无关。
- 回答与任何被假设的命题无关，与被化简的项的 maxidx 无关。
- 调用方证 condition 时又问到 engine 的嵌套止于 `simp_depth_limit`（第 9 节）。

### 7.10 不搜索的三个函数

都不看 condition，不进第 10 节的缓存。

- `premise_relations ctxt S`：从 `S` 逆着走一个 step（7.4），交回其中 settled 的结果，照一条 edge 的 path 的次序（第 6 节），相同的只留第一个。
  - 用处：调用方拿它去定一条规则的 relation 里还没定下的变量（`EXTENDED_CONG_PLAN.md` 4.2）。
- `same_shape T S`：两个 relation 去掉 parameter 与类型之后是同一个项。答否时，它们的 normal form 也不同：normal form 只改 parameter（第 5 节）。
- `may_entail ctxt T S`：`same_shape`，或在规则的 shape 的图里从 `T` 走得到 `S`；图里每条规则是一条从它的 premise relation 的 shape 到它的 conclusion relation 的 shape 的边。
  - 答否时，不论 parameter 是什么，`T` 与 `S` 都不是同一个 relation，也没有 path：规则的 head 不是变量，所以每条 edge 的两端各有它的规则那一端的 shape。
  - 答是不保证有 path。

## 8. 回答与定理

- `datatype answer = No_Rule | Entails of {first: entailment, ties: unit -> entailment list}`。
- `No_Rule`：从 `T` 到 `S` 没有 7.5 说的那种样子的 path。
- 一条 path 交回成一个 `entailment = {conditions, hyps, thm}`：
  - `conditions`：路上各条 edge 的 condition，照从 `S` 往 `T` 的先后，每条 edge 内照它的定理的前提的先后，作用了最终的匹配，β-η 范式，不含规则的变量；
    在两条 edge 上都出现的 condition 出现两次。
  - `hyps`：路上各条规则的定理的 hyps。
  - `thm: cterm * cterm -> thm`：给两个新的 free variable `x`、`y`，得到 `C_1 ⟹ … ⟹ C_k ⟹ T x y ⟹ S x y`。
- `thm` 交回的定理说的正是传来的 `T` 与 `S`（回答出自缓存时可以差在 bound variable 的名字上）；
  `x`、`y` 的类型必须恰是 `T` 关联的类型，它们不在 `T`、`S` 与 context 里；调用 `thm` 不会失败。
  - 调用方自己把 `x`、`y` 推广成变量，再换成要用的项（`raw_simplifier.ML` 的 `into_fn`）。
- 每次交回一个回答，都对着传给 `entailed` 的 context 新造 `thm` 与 `ties` 两个函数；不经 `Lazy`。
- 定理每次调用时造，不留在缓存里：`T`、`S` 带着被化简的项的 sort，造它又不需要认证 parameter。
- 定理只用内核推理造：每条 edge 从它的 record 的定理出发，用存下的实例化做一次 `Thm.instantiate_beta`，再补一步 β-η；
  各条 edge 从 `S` 那一头起用 `Thm.bicompose` 相接，相接处两个命题是同一个项，unifier 是空的，不改名任何变量；identity path 用 `Thm.trivial`。
  - 实例化的值从两端的匹配里取：path 的两头对 cterm `T`、`S` 做 `Thm.match`，交回的值已经认证过；只有不在其中的才用 `Thm.cterm_of`。
- relation 在接口上是 cterm：parameter 会随走进的每层 binder 变长，每个节点重新认证它会占去大半时间。缓存与 table 的 key 仍是 term。
- engine 里凡是照一次匹配或存下的实例化去实例化一条定理（登记、`reflexivity`、edge），都用 `Thm.instantiate_beta` 再补一步 β-η。

## 9. 调用方怎样用回答

- 需要回答时就问 `entailed`。engine 的回答留在 table value 的缓存里，跨多次化简重用，重复的 question 是缓存命中；
  调用方在一次化简之内另外记下的东西（如"没有路"、已证出的蕴含）在 extended cong 的设计文件（`EXTENDED_CONG_PLAN.md`）里。
- 先问 `may_entail`，答否就不再问。否则照写的 `T`、`S` 问一次；不成时再问它们的 normal form（先后与例外在 `EXTENDED_CONG_PLAN.md` 4.6）。
- 对 `Entails {first, ties}`：按次序证 `first` 的 conditions；第一个证不出就放弃 `first`。
- `first` 不行时调 `ties ()`，对交回的 path 依次同样地试，用第一条 conditions 都成立的。
- 都不行：在这组假设之下，此处没有蕴含。
- 用上一条 path 时，把 related terms 交给它的 `thm`，用证得的定理消去 conditions（`Drule.implies_elim_list`）。
- condition 自身是蕴含 `⋀x y. A x y ⟹ B x y` 时，engine 照常把它交回，不在搜索里处理它。
- 调用方不问 engine 的情形：两头是同一个项；从 `≡` 出发（3.3）；"X 蕴含 `≡` 吗"（答案总是"不"）。
- 调用方证 condition 的先后，与它怎样证蕴含形状的 condition，在 extended cong 的设计文件（`EXTENDED_CONG_PLAN.md` 5.1）里。
- 7.9 的停机靠调用方的这一条：证一个蕴含形状的 condition 而又问到 engine 时算深一层。先查 `simp_depth_limit`，到了就算证不出；
  否则在深度加一处问，并在那里证回答的 conditions。不这样，`(⋀x y. eq ?G x y ⟹ eq ?H x y) ⟹ eq ?G ⟹ eq ?H` 这样的规则会让嵌套不停。

## 10. 缓存

- 缓存是 table value 的一部分；table 只有一个构造函数，每造一个 table value 就同时造一个新的空缓存。
- 所以改了 record 的声明、重放、合并、删除得到的都是空缓存，旧规则集的回答找不到。
- 什么都没改时交回输入的 table value 本身，缓存留着：声明一条已声明过的定理；删一条没声明过的定理；合并时两边是同一个值；
  合并时第一边一条声明过的规则也没有（交回第二边）；合并时第二边每条 record 的定理第一边都声明过（交回第一边）。
- 这五种情形各由一个明确的判断来定，不靠比较存完的结果与输入。
- 一条 record 也没有的 table 回答 question 时不用缓存。
- 缓存是 `Generation_Cache` 的一个实例 `Answers`：key 是 question（`T`，`S`），用一个一遍扫过、"相等"恰好是 `aconv` 的次序比；
  【待定：量过真实的负载之后可能改成先比结构与名字、两者相等时再比类型（待定 1）】
  每个 question 一张小表，按 class algebra 对象（`pointer_eq`）分开存回答；
  cap 是 4096：一代里插入的回答的个数（一个 question 在一个 class algebra 之下的回答算一个；只在 old 里找到、抄进 young 的也算一次）。
- young 与 old 两代：插入时 young 已到 cap 就 swap（young 变成 old，原来的 old 丢掉）；只在 old 里找到的回答抄进 young；在 young 里找到不延长寿命。
- 读不加锁；插入、抄、swap 是加锁的一次改动。
- 缓存的回答是 `No_Rule`，或 first path 与一个放 ties 的 ref；每个 entailment 存它的 edges（record 与实例化）、conditions、hyps。
- 缓存里不存 context，不存 theory；存着的定理 trim 过。
- 两个线程在同一个 question 上都落空时，两个都搜索、都插入，后一个换掉一个相等的回答；被中断的搜索什么也不插入。
- 带着同一个 table value 的 context 共用一个缓存：一条 lemma 的各个 proof context；一个 theory 里两次改规则之间的各条 lemma；
  无名的 `context begin … end` 块；只有一个父 theory 的子 theory；有两个以上父 theory、而合并没有添规则的 theory。
- 同一个缓存里按 class algebra 分开的回答：`typedecl`、`datatype`、`instance`、`class` 前后；有两个以上父 theory 的 theory 的开头。
- 不共用：声明了规则的 locale 的每条 `lemma (in L)`；声明了规则的 proof；import 两个规则不同的 theory 的 theory。
- heap image 存下 table value，连同它的缓存。
- 接口里没有任何关于缓存的函数；化简开始时没有东西要调用。
- trace：落空时打印这个 question 的搜索（lookup at S、各个 walk take 的项、arrival、停止、回答）与 `kept in the cache`；
  命中时打印 question、回答与 `answered from the cache`。
  `premise_relations` 打印 `S` 与交回的 relation；`may_entail` 答否时打印这个 question。

## 11. 数据与合并

- engine 的数据是一个 `Generic_Data` 值，有两部分：registry 与 table；proof context 里的声明只在那个 proof 里有效。
- 一个 table value 里有：声明过的规则（按写下的定理）；每个不带 schematic variable 的 end 的 entry（编号、大小、以它为 premise relation 与以它为 conclusion relation 的 record）；
  premise relation 带变量的 record 与 conclusion relation 带变量的 record 各一个 net；计数器；shape 的图（7.10，惰性的，第一次用时由声明过的规则造）；缓存。
- 一条 record 里有：写下的定理；两个 end；conditions；是否 conditional rule；hyps；化简之后的定理；related variables；stamp。
- stamp 是确定的计数：同一份源码每次得到同样的 stamp。
- 存一条 record 只有一个函数，声明、重放、合并都用它；拿掉是它的逆操作。
- 合并：registry 并起来，相同的 registration 留第一边的；第二边新有的 registration 算作后登记的。
  table 照第 10 节的三种合并情形，否则把第二边里第一边没有声明过的 record 照第二边的先后添到第一边上，各给下一个 stamp。
- 合并不需要 theory，没有检查，没有 hook，之后没有待办的事。

## 12. 接口

```sml
signature CONG_ENTAILMENT =
sig
  (*registered relations*)
  val register_relation: (Proof.context -> conv) ->
    {relation: term, reflexivity: thm} -> Context.generic -> Context.generic
  val has_relations: Proof.context -> bool   (*a relation other than ≡ is registered*)
  val read_statement: Proof.context -> term -> (term * (term * term)) option
    (*a proposition: the instance of the registered relation it states, and the two related
      terms; one lookup in the registry, then a match for each form tried (a pattern as it was
      registered, then with its parameters in normal form), the latest registration first; no
      simplification, no proof*)
  val statement_of: cterm -> cterm * cterm -> cterm
    (*R, then t and u: R t u in beta-eta normal form*)
  val relation_of: cterm * cterm -> cterm -> cterm
    (*two variables x and y, then a proposition: the relation that it states of
      them, in beta-eta normal form*)
  val dest_statement: cterm -> cterm -> cterm * cterm
    (*R, then a statement of R itself: the two related terms; Pattern.MATCH as
      Thm.match*)
  val apply_eq: thm -> cterm * cterm -> thm
    (*R ≡ R', then t and u: R t u ≡ R' t u, both sides in beta-eta normal form*)
  val inst_relation: ctyp TVars.table * cterm Vars.table -> cterm -> cterm
    (*a relation instantiated, in beta-eta normal form, as the engine keeps
      relations: a value matched in a term can be an eta redex*)
  val normal_form: Proof.context -> (Proof.context -> conv) -> cterm -> thm option
    (*R ≡ R', each parameter normalised alone; NONE: R is in normal form; the conversion gets
      the context given, extended by Conv.abs_conv under an abstraction of the body*)
  val reflexivity: Proof.context -> int -> cterm -> thm option
    (*maxidx of the term being simplified; C_1 ⟹ … ⟹ C_k ⟹ V ?x ?x, its conditions as premises:
      the theorem's own variables lie above maxidx; V, in beta-eta normal form, is matched by a
      registered pattern, as it was registered or with its parameters in normal form; the latest
      such registration answers, and the theorem is about V as given; NONE: V is neither ≡ nor
      an instance of such a pattern*)
  val entailment_of_reflexivity: cterm -> thm -> cterm * cterm -> thm
    (*R and  conds ⟹ R ?a ?a  (?a in neither R nor conds, as reflexivity returns it; conds may
      be discharged already) build the theorem once; the function returned gives
      conds ⟹ t ≡ u ⟹ R t u  for t, u exactly of the type that R relates, with R, conds, t
      and u left as they are*)

  val written_by_user: Context.generic -> bool
    (*a visible proof context: there a bad declaration is an error, elsewhere it is skipped
      silently; also for the caller's own declarations*)

  (*rules: called by the attribute "cong entailment" with Simplifier.rewrite*)
  val declare_rule: (Proof.context -> conv) -> term option -> thm ->
    Context.generic -> Context.generic
    (*the term: a relation 'a ⇒ 'a ⇒ prop whose shape picks the related terms of the
      conclusion, its parameters and types not checked; the conclusion relation then need not
      be registered; NONE: the registry reads the conclusion.  ERROR with text 1–4, 6–9, 12 or
      13 where written_by_user holds, silent elsewhere; a rule that passes both passes of the
      checks is stored and walked, never refused afterwards*)
  val reads_as_rule: Proof.context -> term option -> thm -> bool
    (*the term as for declare_rule: th passes the first pass of the checks of declare_rule,
      the pass whose failure is the ERROR; the answer depends neither on visibility nor on the
      rules declared; the second pass, after the normal form, may still skip th silently.
      A symmetry theorem R ?x ?y ⟹ R ?y ?x reads: the converse of R entails R*)
  val delete_rule: thm -> Context.generic -> Context.generic
  val dest_rules: Context.generic -> thm list   (*the declared rules, as written, oldest first*)

  (*questions: whether a relation T entails the relation S of a position; T
    and S beta-eta normal, their parameters as they are: a rule is found where
    its end, kept in normal form, matches.  No maxidx is passed: the engine
    raises the variables of its rules above those of T and S.  The engine proves
    nothing and does not consult the registry.  An answer depends only on T, S,
    the table and the class algebra of the context's theory; it is kept in the
    cache of the context's table value and handed back for the same question*)
  type entailment =
   {conditions: term list,
      (*exactly the premises of the theorem before the last, in order from S;
        no variable of a rule, variables of the question may occur*)
    hyps: term list,
      (*the hypotheses of the theorems of the path's rules*)
    thm: cterm * cterm -> thm
      (*two free variables x, y of exactly the type that T relates, new to T, S
        and the context, give
          C_1 ⟹ … ⟹ C_k ⟹ T x y ⟹ S x y,
        about T and S as passed; made at each call, in the context passed to
        entailed; calling it cannot fail*)}
  datatype answer =
    No_Rule   (*the search finds no path from T to S*)
  | Entails of
     {first: entailment,
        (*the least of the paths the search finds: fewest conditional rules,
          then fewest steps, then the later stored rules from S*)
      ties: unit -> entailment list
        (*the other paths of the same cost, in the same order; searched at the
          first call, kept in the cache*)}
  val entailed: Proof.context -> cterm -> cterm -> answer
    (*T, then S; where T aconv S, the path of no rule: no condition, no ties,
      not kept in the cache.  T ≡ is answered only through declared rules whose
      premise relation is ≡: the reflexivity of a registered relation is not in
      the table; that entailment is entailment_of_reflexivity's*)
  val premise_relations: Proof.context -> cterm -> cterm list
    (*S: the premise relations of the rules that conclude S, S matched as it
      is, each with the variables that S determines instantiated, and once;
      without those that keep a variable of their rule.  In the order of the
      paths of one rule: rules without conditions first, then the later stored.
      Conditions are not looked at; nothing is kept in the cache*)
  val may_entail: Proof.context -> term -> term -> bool
    (*T, then S; false: whatever the parameters are, T and S are not the same
      relation and no path of rules leads from T to S*)
  val same_shape: term -> term -> bool
    (*false: the relations differ whatever their parameters are, and so do
      their normal forms*)
  val trace: bool Config.T
    (*"cong_entailment_trace": stores, silent refusals; for a question to
      entailed the lookup at S, what each walk takes, arrivals, the stop, the
      answer, and "kept in the cache"; for a hit the question, the answer and
      "answered from the cache"; for premise_relations S and the relations
      given; for may_entail the question, where the answer is false*)
end;
```

- `conditions` 是项；调用方在试一个 condition 时才 certify 它。
- engine 不认任何表示 join 的常量：relation of a position 就是一个 relation。

## 13. engine 给不出的回答，与性能上的代价

engine 从不给错的回答：交回的 path 确实是 path，定理由规则的定理与调用方的证明造出，缓存的回答就是搜索会给的回答。下面各条都只让回答变少，或多花时间。
除了标【未签】的，都是已接受的代价。

功能上的：

1. first path 与它的每条 ties 都有 condition 证不出、而一条 cost 更高的 path 的 conditions 都成立时，找不到这个蕴含。
   - 例：已声明 `eq A ⟹ eq G1` 与 `subgroup ?H ?G ⟹ eq ?H ⟹ eq ?G`，`subgroup G1 B` 证得出而 `subgroup A B` 证不出；
     问 `eq A` 是否蕴含 `eq B`，engine 交回的 first path 是 `subgroup` 那条规则的一步 path，ties 是空的；`eq A → eq G1 → eq B` 的 cost 更高，不交回。
     调用方证不出 `subgroup A B`，此处就没有蕴含。
   - 在 concept 库里最尖锐：concept 块里的规则都是 conditional rule（第 14 节）。
     旁边有一条两个 end 都匹配任何 `eq` 的规则时，没有不带 condition 的 path 的 question 都只由它一条规则回答。
   - 不丢的：两条支路一样长、conditional rule 一样多的菱形（它们 cost 相同）。
   - 补救：把那种情形要的规则直接声明出来。
2. 同一侧有两步 enlarge 的 path 找不到，如 `eq A → eq (mon_of A) → eq (mon_of (mon_of A)) → eq K`。补救：声明合成的规则。
3. 两个 unsettled result 从不相遇：中间的 relation 只有 unification 才定得下的 path 找不到，如 `subgroup ?H ?G ⟹ eq ?H ⟹ eq ?G` 接它自己。补救：声明合成的规则。
4. 搜索中走到的 relation 不再化成 normal form：走到 `eq (mon_of int.group)` 不会与写成 `eq int.monoid` 的 `T` 相遇。
5. head 不动：起了名字的 relation 与它的定义是两个不同的 relation（第 5 节）。
6. registration 的两种写法之外的 instance 取不到 reflexivity，说它的命题也读不出（3.2）。【未签】
7. 从 `context fixes` 块导出时在检查 7、8、12 上新不合格的规则静默丢掉（4.5）。
8. 一个父 theory 里删掉、另一个父 theory 里留着的规则，合并之后又在。
9. 有的 `[cong entailment]` 声明写错了不报错，只是不起作用；打开 trace 看得到。这样的有：
   - normal form 之后两个 end 成了同一个项的规则静默不进表；
   - `[cong entailment "…"]` 里写的 parameter 与类型不与定理核对，只用它的 shape；
   - predicate premise 不含 related variables 的规则读得进来，但不起作用。
10. 声明之后才加的 simp 规则若改写了 parameter，question 可能对不上存着的规则：少答，不会答错。
    补救是先 `[cong entailment del]` 再重新声明（只再声明一次不起作用，见 4.4 第 1 步）。
11. 只在某些 related terms 上成立的蕴含（如只在 carrier 上）不支持：回答不依赖 related terms。
12. 有一个 end 不是 higher-order pattern 的规则被拒绝（4.3）。

性能上的：

13. 少数 question 第一次问时超过 100 µs（表里带变量的通用规则多、规则多、答 `No_Rule` 时）；每个 table value、每个 class algebra、每个 question 只付一回。不另作优化。
14. 一个 question 在一个 table value、一个 class algebra 之下第一次问要付搜索。
    量到的中位数（50 个不带变量的 relation、它们之间的 80 条规则，每个有序对第一次问）：只有这些规则时 3 µs，再加两条或四条带变量的通用规则时 14 至 17 µs；
    原型的搜索在同样再加两条、relation 50 至 150 个时是 18 至 29 µs。
    - 缓存落空时另加 1 至 4 µs 的开销，所以一串从没问过的 question，有缓存比没有缓存慢。【未签】
15. 声明了规则的普通 locale 的每条 `lemma (in L)` 从空缓存开始；同一个 `context L begin … end` 块里的 lemma 共用一个缓存。
    - 声明了规则的 proof 同样从空缓存开始。【未签】
16. 新的 class algebra 让每个 question 落空一次：`typedecl`、`datatype`、`instance`、`class` 之类的命令之后，以及每个有两个以上父 theory 的 theory 的开头。
17. 一个回答的定理每用一次造一次。对一个小目标反复化简，三条规则的 path 让每次从约 0.25 ms 变成约 0.27 ms；一条规则的 path 看不出差别。
18. 一次化简之内同一个 question 的定理由调用方留着（`raw_simplifier.ML` 的 `entails`），不再造。
19. heap image 留着缓存：每个 table value 至多 2 × 4096 个回答，至多约 4 MB。
20. 一代之内没被问到的回答要重新搜索；在用的不同 question 比 cap 多时会来回落空，那时每个 question 花的大约是一次搜索。
    "在用的"按回答数算：一个 question 在几个 class algebra 之下用就算几个；并且是带着同一个 table value、同时在跑的各个 theory 的各个阶段合起来算：
    一个库最后声明规则之后，它下面不再声明规则的 theory 都插进这同一个缓存。【未签】

## 14. concept 怎样用这个 engine

- concept 的 user-registered entailment（`C ?S ⟹ D ?S`）与本 engine 无关；本 engine 只管 relation 之间的 entailment rule。
- concept 块里声明的 `[cong entailment]` 规则，经 global form 成为 theory 层的 entailment rule，带着 concept 前提 `C ?S`，所以总是 conditional rule；
  它的 concept 前提像别的 condition 一样由调用方去证。
- concept 块不是 locale，不重放：
  - 一个声明了规则的块开着时，它的 context 带着与 theory 不同的 table value，块里后面的 lemma 共用它；
  - 重新打开的块与 `lemma (in C)` 从 theory 的 table value 开始，与 theory 共用缓存，不落在 `lemma (in L)` 那一种。
- 导入不复制 `[cong entailment]` 规则与 reflexivity 定理（`CONCEPT_DESIGN_E_IMPORT.md`）；块里的规则作为带 concept 前提的 theory 层规则，在每个满足这个前提的结构上起作用。
- 一个结构与它的 parent 用的是同一个 relation（如 group 在 monoid 这一层的相等是 `mon.eq (group.monoid G)`），两者之间不需要 entailment rule。
- 不同结构之间（sub、quotient、product）的 entailment rule，两个 end 的 parameter 要写成到了 instance 上 simp 也不再改写的样子：
  结构变量本身，或 `sub.monoid ?M ?H` 这样的项，如 `x =⇘sub.monoid ?M ?H⇙ y ⟹ x =⇘?M⇙ y`、`x =⇘?M⇙ y ⟹ x =⇘quot ?M ?N⇙ y`；
  这样嵌套几层也答得出（论证，没有测）。
- 不写成变量经 projection 取出的 view（如 `x =⇘group.monoid (sub.group ?G ?H)⇙ y ⟹ x =⇘group.monoid ?G⇙ y`）：声明时 projection 作用在变量上，simp 不改它；
  到了 instance 上，question 里的 relation 已被 simp 化掉 projection（`group.monoid int.group` 成了 `int.monoid`），规则的 end 对不上。
- 用 `[cong "R"]` 登记的 relation 的 reflexivity，与 `[trans]` 里它的 transitivity 规则，都要对整个类型成立：concept 库里带下标的相等在 carrier 之外也要自反、传递。
- relation 的 reflexivity 定理与 transitivity 规则的 condition，系统的 simplifier 与 cong rule 的 condition 一样证（`EXTENDED_CONG_PLAN.md` 5.1）：
  solver slot 里有一项接受它，就交给那一项；没有一项接受，先在根上改写一步，不成再交给 simplifier 的 prover。
  证不出，这个 position 不用这个 relation。
- 所以 reflexivity、transitivity 带 condition（如 `monoid M`）的 concept 的 relation，在 simplifier 证得出这些 condition 的 position 上用得上；
  concept 的 condition 怎样证，见 `CONCEPT_DESIGN_INDEX.md` 5.3 与 B 区文件。
- concept fact 被 activation 时，不对具体的结构另外登记 relation；带 condition 的 relation 的 condition 照上两条证。

## 待定

1. 还没有做的测量：真实的负载（concept 已经建在 extended_cong 上，还没有在它上面量）；别的机器（多于 4 个线程、ARM64）；heap image 的大小与安静机器上的计时。
   - 量真实的负载时也要看：命中时问的项与缓存里存着的项，类型的对象是不是多半是新造的。
     若是，找 question 的次序（第 10 节）改成先比结构与名字、两者相等时再比类型：缓存里有 4000 个 question 时一次命中快 0.2 至 1 µs，只有 10 个时差不多；
     问的项与存着的项共用对象时，这个次序每次命中慢 0.15 µs 以内。

## 已知、暂未签收的代价

1. registration 的两种写法之外的 instance 取不到 reflexivity（3.2；第 13 节第 6 项）。
2. 缓存落空时另加 1 至 4 µs；一串从没问过的 question，有缓存比没有缓存慢（第 13 节第 14 项）。
3. 声明了规则的 proof 从空缓存开始（第 13 节第 15 项）。
4. 一代之内没被问到的回答要重新搜索；在用的 question 比 cap 多时来回落空（第 13 节第 20 项）。
5. 互不 import 的 theory 轮流用同一个回答时轮流造定理（第 13 节第 18 项）。
6. 用 `⟶`、`∀` 写 entailment rule 的用户得到文案 1，它不提 `rule_format`（4.1）。
