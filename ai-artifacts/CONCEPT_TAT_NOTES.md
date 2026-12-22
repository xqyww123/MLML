# concept 与 TAT：将来要交给 TAT 的事项

本文件收集 concept 设计讨论中作者要求"将来在 TAT 里体现"的事项：TAT 的使用说明里要给的例子、TAT 节点要有的字段、要交给 TAT 的输出。设计本身以 `CONCEPT_UNARY_PLAN.md`（主计划）为准，这里只记"TAT 那边要做什么"，并指回主计划的出处。由 unary concept 会话维护（作者 2026-11-16「我感觉我们已经记过不少要给 TAT 的点了，也许你可以专门搞一个文件来维护这些记录」）。

## 1. `concept_instance` 节点给 `(in C)` 一个字段

出处：主计划 2.5（`concept_instance (in C) x: …` 是在体外定义带参数实例的推荐写法；"TAT 的节点给 `in` 一个字段"是那一条里的一句）。
作者的原话（会话 unary concept，2026-11-07 10:14:37 UTC，会话 TAT concept 2026-12-02 在转录里核过）：「在 TAT 中的 concept_instance 节点会有一个字段专门允许用户写 the `in` clause」。
同一条消息里"于是也自动会继承 the contextual concept 的 more 槽"那半句随 `more` 没有了；`in` 这个字段没有被撤回。

## 2. 只写 `where group = t` 这样的子句不会让新实例带上 `t` 的条件

作者 2026-11-16：「记一下将来在做 TAT 的时候要提醒用户（比如通过一个 example）单纯在 where super = some_concept_instance 并不足以 constrain it with its concept. 需要用户显式写 `if subgroup: "sub H"`」。
（他说的 `super = …` 现在写成 major 链上那个 concept 的名字，如 `group = "sub H"`；`super` 2026-12-09 起取消，`CONCEPT_MAJOR_PARENT_NAME_PLAN.md` 第 3 节。）

使用说明里给的例子：

```
concept_instance (in ordered_group) subog: ordered_group
  where group = "sub H"  ord.le = ord.le
  if subgroup: "sub H" and convex: "…"
  for H
```

另有一种写法，一条子句同时做这两件事（`CONCEPT_INSTANCE_WHERE_PLAN.md` 第 2 节第 4 项；作者 2026-11-22 05:24 UTC：「where subgroup: "sub N" 是同时让"N 是子群"成为新实例的一条条件」）：
`where 名字: "项"` 把结果的全部字段取自那个项，并带上一条名为 `名字` 的条件，内容是那个项的 concept fact 成立。使用说明里两种写法都要给，并说明差别：
那个项要给得出新实例的全部字段，所以它的类型要是新实例的类型或 major 链上更靠后代的类型；上面 `subog` 的 `sub H` 是群、没有序，只能用 `group = "sub H"` 的写法（取消 record extension 的设计，`CONCEPT_NO_EXTENSION_PLAN.md` 5.9）。

```
concept_instance (in group) normal: group
  where subgroup: "sub N"
  if conj: "…"
  for N
```

这里不用再写 `if subgroup: "sub N"`。只写 `monoid = "sub N"` 的仍然不带条件，上面的提醒照旧。

（`where` 右边不止一个词时要加引号，作者 2026-11-17。）`group = "sub H"` 只设置字段：结果在 group 那个节点上的字段取 `sub H` 的。`if subgroup: "sub H"` 才让 `subog` 继承 `sub H` 的条件（读作 `group (sub H)`）。少了它，`ordered_group (subog H)` 的证明义务里，群公理要由其余 `if` 子句推出。出处：主计划 3.6（"分开写"，作者 2026-11-16）。

## 3. `concept_instance` 结束时的输出要交给 TAT

作者 2026-11-16：「记一下，这些输出最后要给到 TAT 的（进行某种化简/重写后）」。三种情形的文案（作者 2026-11-16 批准，逐字）：

```
Defined the new constant
  int.group :: "int group"
Proved the concept fact
  int.group: group int.group
```

```
Defined the new constant
  group.sub :: "('a, 'b) group_scheme ⇒ 'a set ⇒ ('a, 'b) group_scheme"
Proved the concept fact
  group.sub: group (group.sub ?S ?H) ⟷ group ?S ∧ (∀x y. x ∈ ?H ⟶ y ∈ ?H ⟶ x * y ∈ ?H) ∧ … ∧ ?H ⊆ carrier
```

```
Defined no new constant: comm_monoid shares the type of monoid, so the existing int.monoid is used
Proved the concept fact
  int.comm_monoid: comm_monoid int.monoid
```

怎么化简、重写后交给 TAT，到做 TAT 时再定。出处：主计划 2.2。

## 4. "本结构还满足另一个 concept"用 `assumes` 写

作者 2026-11-16：「记一笔，之后给 TAT 的使用说明中要给这个例子」。

```
concept 'a cring = "'a ring" + assumes cm: "comm_monoid \<S>"
```

它只是一条假设，再加一条 parent 规则 `cring.cm : cring ?S ⟹ comm_monoid ?S`：不生成常量，不导入 comm_monoid 的 lemma。对照写法 `cm: "'a comm_monoid" where monoid = \<S>` 是一个带自己名字的 parent：生成常量 `cring.cm`，声明时自动导入，comm_monoid 的 lemma 会在 `cring.cm \<S>` 上复制一份。这条写法由作者 2026-11-16 提出，取代"第二项及以后的裸类型是假设"的写法，已写入主计划 2.1。

## 5. TAT 拒绝裸写的 `'a monoid`

【2026-11-21：本条的前提又变了，以第 11 条为准。`'a monoid` 现在处处是 `('a, unit) monoid_scheme`；"哪些位置要写全"全部由 TAT 的接口层检查，Isabelle 这一层不加限制、不发 warning。下面的文字留作经过。】

【2026-11-19：本条的前提变了，要重看。`'a monoid` 不再读作 more 槽为 `unit`，而是 `('a, _) monoid_scheme`，`_` 由类型推断填；Isabelle 这边那句 warning 作废（主计划 3.7、第 10 条）。TAT 在哪些位置还拒绝它没有重新定；作者同日的相关裁定是：`consts`、`datatype`、`typedef`、`record` 里拒绝，`concept_instance` 的 `for`、`if K:` 与 concept 的 parent 里必须写全。】

作者 2026-11-16：「我建议就直接报警好了，然后 TAT 那边的 Theorem, Definition, Inductive 等（包括其他）直接拒绝 fixing 的 types 以及 the declaring constants' types 中出现 `'a monoid`」。

TAT 的所有节点（Theorem、Definition、Inductive 等）里，固定变量的类型和声明的常量类型中出现裸写的 concept 类型（`'a monoid`、`'a group`）就拒绝，要求写 `('a, 'm) monoid_scheme`。原因：裸写的 `'a monoid` 读作 more 槽为 `unit` 的类型（作者同日改定，取代 5.2 的 dummy 读法），用它陈述的 lemma 不适用于 ring 等扩展。Isabelle 文本里同一情形只发 warning（主计划 5.2）。检测"用户写的是不是裸的缩写"的函数由 Concept 库提供，TAT 复用它。

（原第 6 条"concept 前提写在 `if` 或 `assumes` 里，不写在 `⟹` 左边"已删去，2026-11-17：作者先定 `concept_fact` 不用 `⟹` 左边的前提，同日改定 simp 与 proof method 都用它们，主计划 7.1，这条提醒不再需要。）

## 7. 待讨论：在 TAT 里禁用整个已有的 locale 系统

作者 2026-11-18：「在未来的 TAT 中，我们可以直接禁用所有的 locales 吗？记一下吧，等 concept 完成后我们要讨论禁用整个已有的 locale 系统，把一切都遮蔽起来的方案」。

起因：HOL 的 Main 本来就有 locale `semigroup`、`monoid`、`comm_monoid`、`group`（`Groups.thy:52-85`），与 concept 的常用名字相同。`concept monoid` 之后，`interpretation monoid …` 会作用在 `Groups.monoid` 这个 locale 上，而 `context monoid begin` 打开的是 concept（主计划第 9 节"作者确认的后果"一条，原型代码评审 `wf_0f8cd71e-123` 指出）。concept 完成后讨论，也记在主计划 11.5。

## 8. SKILL 文件：用 `hom` 表达基于函数的概念

作者 2026-11-18（14:48 UTC，concept C 会话）：「上面这两个例子要给进 TAT 里作为一个 SKILL 文件（你先记一下，之后具体 SKILL 的写法到时候再说）」。

作者给的两个例子，逐字：

```
concept ('a,'b,'\<s>a,'\<s>b) hom = A: "('a, '\<s>a) carrier_scheme" + B :: "('b, '\<s>b) carrier_scheme" + f :: "'a => 'b"
  + assumes f_closed: "\forall a \in A.carrier. f a \in B.carrier"
```

```
concept ('a,'b,'\<s>a,'\<s>b) semigroup_hom = ('a, 'b, '\<s>a semigroup_extension, '\<s>b semigroup_extension) hom + assume "f preserves the associativity law"
```

作者的说明：「这个 hom 实际对应范畴论中的 hom，能够表达包括 group homomorphism 在内的几乎所有基于函数的概念」。

【2026-11-21 更新状态，以第 11 条与 A 区文件 3.7"现行的规定"为准：系统不再靠名字前缀认 row variable，例子里的类型参数随便起名；
第二个例子里 major parent 的写法已定，就是四个参数的类型缩写。下面 2026-11-19 的状态说明里"现在该写 `'\<e>a`""major parent 的写法还没定"两句作废。】
【2026-11-19 更新状态：作者「提案的主体采纳」，已写进主计划 3.7；前缀由 `\<s>` 改为 `\<e>`，所以上面两个例子里的 `'\<s>a`、`'\<s>b` 现在该写 `'\<e>a`、`'\<e>b`（例子保留作者的原文未改）；第二个例子里 major parent 的写法还没定（主计划 11.2）。下面一段是此前的状态。】

状态：例子所依赖的设计（视图的 more 槽作成类型参数、名字以 `\<s>` 开头的类型变量在缩写里隐藏）是作者同一条消息里的提议，还没有定，主计划里也还没有。第二个例子里 `'\<s>a semigroup_extension` 的写法作者自己标了不确定；按类型层现在的命名，扩展类型叫 `semigroup.extension`，参数是该层用到的类型参数加 more，即 `('a, '\<s>a) semigroup.extension`。SKILL 的写法到做 TAT 时再定。

## 9. SKILL 文件：`truncate` 怎么写、谁有 `truncate`

作者 2026-11-18（16:20 UTC，concept A1 会话）：「赞同只有拥有自己类型的 concept 才有 C.truncate。这点要记得之后提醒 TAT（最终写进 TAT's SKILL 里）」。

**本条不再有对象**：用户可见的 `C.truncate` 随取消 record extension 的设计没有了（`CONCEPT_NO_EXTENSION_PLAN.md` 1.2，作者 2026-11-29 17:06:18 UTC 确认）。SKILL 里不写 `truncate`。
与它相当的东西现在是 major parent 的视图。下面三点是 concept C 2026-12-02 照那份设计补的，供写 SKILL 时用，不是作者的原话：
- 把一个后代类型的结构当作祖先类型的结构用，经视图：有序群 `O` 的群那一部分是 `ordered_group.group O`，群 `G` 的幺半群那一部分是 `group.monoid G`。视图常量用 parent 的名字。
- 只有拥有自己类型、并且有 major parent 的 concept 才有这样的视图（`monoid` 没有 major parent，没有）；refinement（如 `comm_group`，它和 `group` 是同一个类型）没有。
- 读取时系统自动补上这种视图、打印时隐藏（细节归 D 区）；实例的视图在有来源时由 `simp` 化成来源，等式可能带 `concept _` 条件，上下文里有相应的 concept fact 时自动消掉。

## 10. SKILL 文件：类型缩写 `'a group` 的读法

作者 2026-11-19（04:05 UTC，concept A1 会话）：「然后我们在 TAT 的 SKILL 中写 `'a group = ('a, _) group_scheme`，`_` 表示此处的类型是自动推断出来的」。

作者令写的是上面这一句。下面是 concept A1 按同一天的裁定补的展开（主计划 3.7，类型层计划 0.1 第 77 条）：
- `consts`、`datatype`、`typedef`、`record` 里不能写它，那里推断不出 `_`。
- `concept_instance` 的 `for` 子句、`if K: "…"` 与 concept 的 parent 里要把 row variable 写全。
- 类型一律印成全名 `C_scheme`。
- `obtain`、`define` 的类型里写了它而本语句没把 `_` 定下来时报错（`define` 是否同样处理作者还没最后答，主计划 11.2）。

【2026-11-21：本条作废，以第 11 条为准。类型缩写不再是 `('a, _) group_scheme`，上面四点里只有"类型一律印成全名 `C_scheme`"还成立。SKILL 里要写的读法见第 11 条。】

## 11. 类型的写法由 TAT 的接口层检查；类型的 JSON schema（作者 2026-11-21）

**取消 record extension 之后本条还剩什么**（`CONCEPT_NO_EXTENSION_PLAN.md` 1.2、2.1；concept C 2026-12-02 照那份设计的第 7 节写）：
concept 的类型只有一种写法，`'a group` 就是群的类型，`lemma fixes G :: "'a group"` 说的是所有的群；没有 `_scheme`、没有扩展、没有 `more`。
所以下面"TAT 那边要做的"第 2 至 7 项（写全的要求、schema 里的 `extension` 字段、Lemma 节点的那项检查、`_` 的检查、类型缩写的读法、`more` 的提醒）都不再有对象，TAT 不用做。
还留着的是第 1 项的原则（检查放在 TAT 的接口层，不在 concept 的系统设计里做特别处理）与第 8 项（header 里用 `type_synonym` 写的项；它引的那句报错随 A 区重拟）。
下面是 2026-11-21 的原文。

作者 2026-11-21 在 concept A1 的会话里改定了 concept 类型缩写的读法，并把"哪里必须写全"的检查从 concept 这一层挪到 TAT。
作者 02:46 UTC：「TAT 这边的我的指令你也要记下来的」。下面是他的原话（都是 2026-11-21 UTC），由 concept A1 记；concept 这一层相应的设计在 A 区文件 `CONCEPT_A_DECLARATION_PLAN.md` 3.7 开头。

**原话**：
- 02:32：「其实 “concept 的 parent 里不许写类型缩写，必须写全” 这个动机是为 TAT 考虑的。现在我认为我们设计的 concept 系统还是应该允许短名，且短名的语义不变，一般情况下就是把 the extension 设置为 unit。
  但在 TAT 那里，对于 major parent 之外的但凡能写全的场合都是要要求写全的。我认为这个可以在 TAT 的接口层做检查，而非一般地在 concept 层」
- 02:37：「1. 一并放开，限制全部做到 TAT 里。…」（说的是 `concept_instance` 的 `for` 子句与 `if K:`）
  「2. 建议读作 unit. 但在 TAT 中，未来的 JSON 里很有可能会有一个 bool field 来问用户是否是 the group exactly 还是任意扩展。在语法这里维持 Isabelle 社区习惯」
- 02:45：「类型缩写是处处都读作 unit」；对"`lemma fixes G :: "'a group"` 说的只是没有扩展的群"：「没错。在 TAT 中也要对 Lemma nodes 做检查。
  实际上我建议 TAT 的 Isabelle 类型 JSON schema 是一个 Union，either a single string for the type or `{concept: string, extension: bool}` for a concept.
  原则上我们不再在 concept 的系统设计上做 hack，而是把类似的检查移到 TAT 上」
- 02:45，对"2026-11-19 为 `_` 定的那几条规矩，不再由类型缩写触发"：「很好。这些相关的也全部移动到 TAT 层面」

**TAT 那边要做的**（concept A1 照原话整理；标"读法"的是 concept A1 的理解，没有经作者逐条确认）：
1. **原则**：concept 的系统设计里不再为这类事做特别处理，检查放在 TAT 的接口层。
2. **写全的要求**：除 major parent 之外，凡是写得全的位置，TAT 都要求写全，不接受类型缩写。
   作者点到要写全的位置：concept 的 parent（视图）、`concept_instance` 的 `for` 子句、`if K: "…"`。
   Lemma 节点作者说的是「在 TAT 中也要对 Lemma nodes 做检查」，没有说在那里拒绝类型缩写；怎样查见第 3、4 项（用 schema 的 bool 字段让用户明确选）。
   major parent 例外，因为它没有可写全的形式：那里写的是 parent concept 连同它的类型参数，它的 more 槽由新 concept 自己的那一层占。
3. **类型的 JSON schema 是一个 Union**：要么是一个字符串（普通的 Isabelle 类型），要么是 `{concept: string, extension: bool}`（一个 concept 的类型）。
   `extension` 这个 bool 字段问的是"恰好是这个 concept 的结构，还是任意扩展"。
   - 读法：`extension = false` 对应扩展为 `unit` 的类型，即 `('a, unit) group_scheme`；`extension = true` 对应带 row variable 的全名 `('a, 'm) group_scheme`。
   - 没有定的：`concept` 这个字符串里类型参数怎么写（`"'a group"` 还是别的形式）；`extension = true` 时 row variable 的名字由谁起；带 row variable 的视图（`('a, '\<e>a) carrier_scheme`）在这个 schema 里怎么表示。
4. **Lemma 节点也要查**：用类型缩写标注的固定变量说的只是没有扩展的结构，用它陈述的 lemma 不适用于扩展；TAT 要让用户明确选"恰好"还是"任意扩展"（第 3 项的 bool 字段）。
5. **2026-11-19 为 `_` 定的那几条规矩相关的检查也挪到 TAT**。Isabelle 这一层撤掉的有：`obtain`、`define` 里 `_` 定不下来时的报错（Pure 的那处改动与已批的文案都撤掉，作者 02:45「确认撤掉obtain、define 那处 Pure 的改动和它的报错文案」）；
   `consts`、`datatype`、`typedef`、`record` 里把 `_` 的报错说清楚的改动。
   - 读法：TAT 的节点若允许用户在类型里写 `_`，定不下来的 `_` 由 TAT 拒绝或提示；具体查哪些节点没有定。
6. **SKILL 文件里类型缩写的读法**（取代第 10 条；这一项与下一项是 concept A1 照今天的裁定补的提醒，不是作者关于 TAT 的原话）：`'a group` 就是 `('a, unit) group_scheme`，与 Isabelle 的 record 相同；想让定理对带扩展的结构也成立，写全名 `('a, 'm) group_scheme`。
7. **`concept_instance` 的 `more`**（concept 这一层的改动，SKILL 里要提醒）：体内实例不再默认继承宿主的 `more`；要继承就在 `where` 里写 `more = \<S>.more`，不写时结果的扩展是 `unit`。
   只在结果与宿主是同一个类型时才有意义，如 `sub`、`normal`；结果的类型不同时不要写，如 `quotient`（元素是陪集，宿主的扩展接上去读不对）、`ring` 体内的 `ideal: comm_group`。
   写错了定义时不报错，到结果被用在类型写死的位置时才报类型错误。（此前这里把 `quotient` 也列为要写的，评审 `wf_cdfbbd33-fa9` 指出不对，2026-11-21 改。）
8. **header 里用 `type_synonym` 写的项**（候选，不是 concept 这一层的检查）：concept 命令按用户写的类型名认 parent，用户自己的 `type_synonym` 展开后是 concept 类型也不算 parent：写在带名字的项上读作普通字段，写在不带名字的 major parent 处报错
   （与写了 `_scheme` 的全名报的是同一句 `The parent type "…" of concept … must be a concept type without "_scheme", such as "'a group"`；A 区文件 3.7"现行的规定"第 3 条）。
   TAT 可以在读作普通字段的那种项上提示用户。

## 12. 带参数的 family 成员一次定义多个常量时，TAT 报错

【落空，2026-11-21 08:37 UTC】作者同日「正式撤回定义成员时顺带定义祖先的常量」，一条命令不再定义多个常量，本条的检查没有对象了。
它要防的事（带参数的 family 先声明了深的成员）改由第 13 条的提示来管。下面是原来记的。

作者 2026-11-21（concept C 会话）：「接受带参数的成员先定义时，自动建出的祖先不太自然。记一笔，此时在 TAT 上要报错。TAT 不允许对带参数的 family 一次定义多个」。

背景：作者同日定了，定义 family 的成员时，顺带定义它 major 链上每个拥有自己类型、而本 family 还没有常量的祖先的常量（C 区文件 5.6）。
成员带参数时，自动建出的祖先带着这个成员的参数类型与条件。例：先写 `sub.group G H`，自动建出的 `sub.monoid G H` 的参数 `G` 是群，条件也是 group 的那一套，不是"任意 monoid 的子幺半群"。

TAT 要做的：`concept_instance` 节点定义的是带参数的 family 成员、而这条命令会顺带建出祖先的常量时，TAT 拒绝，让用户先逐个定义各层（先 `sub.monoid`，再 `sub.group`）。Isabelle 文本里不拦。
判断"会不会顺带建出祖先的常量"要知道 family 里哪些层已有常量；这份信息由 Concept 库给，怎么给到做 TAT 时再定。

## 13. 给 TAT 的指示：family 的实例定义在哪个 theory、按什么顺序（作者 2026-11-21，concept C 会话）

- 定义在哪个 theory。作者约 08:05 UTC：「记一下：之后给 TAT 的指示中要说明，某个 family 的 instances 应该尽量定义在 the family 所在的 theory 中，或者是若 the concept 后于 the family 定义，定义 its instance in the theory of the concept.」
- 按什么顺序。作者约 07:55 UTC：「维持"不得插入祖先"加一条 TAT 提示」。提示的内容是 family 要从浅到深声明；文字没有拟。
  背景：family 里一个成员定义之后，比它浅的成员不能再补进来（C 区文件 5.6"不得插入祖先"）；
  几个成员要共用的那一层必须先有自己的成员，refinement 的成员要先有拥有它类型的成员（5.6"common base 必须有自己的常量"）。
- 第 12 条已落空，见那里开头的注。

## 14. TAT 的 `concept_instance` 节点可以直接带子节点（作者 2026-11-22，concept C 会话）

- 来由：`concept_instance` 命令不带 `begin`（C 区文件 5.1）。作者 2026-11-18 问：「但我们的 TAT 是允许即刻开块的对吗？」concept C 答可以。
- 内容：TAT 的 `concept_instance` 节点可以直接带子节点；文本由 TAT 拼成 `concept_instance …` 加证明，再接 `context C.x begin … end`，子节点的内容放在这个块里。
- 这个节点类还没有设计。
- 记进本文件是作者 2026-11-22 06:59 UTC 对 concept C 的清单第 16 条答的：「1-17 按你建议来」（concept C 的建议是记）。

## 15. Lemma node 读入后要回显给 agent，回显里把隐藏的结构都印出来（作者 2026-11-22，concept D 会话）

- 作者 2026-11-22 08:41 UTC：「记一下，TAT 中的 Lemma node 必须在读取后回显给 agent，回显中要开启 show_structure，把一切隐藏的都打印出来以让 agent 确认是否书写正确」。
- 来由：notation 的读法由 agent 写出来的标记与所在块的结构决定（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 第 1、4 节；D 区文件 `CONCEPT_D_NOTATION_PLAN.md` 6.3.7），没有标记时 `x * y` 读成 Isabelle 自己的运算而不报错；agent 写的 `x * y`、`carrier` 被读成了哪个结构的运算，要靠回显确认。
- "show_structure"我读作 concept 的打印开关 `show_concepts`（D 区文件 6.4"打印"）：打开时带结构的运算不印成省略结构的写法，印成带下标的 `x *⇘G⇙ y`、`carrier⇘G⇙`（名字的带下标写法 2026-11-22 采纳）。stock 里对应的开关是 `show_structs`。这是 concept D 的读法，作者没有单独确认。
  2026-11-22 concept D 自决（作者当日 08:41 UTC 授权，讨论 `wf_10bfad0f-fd5` 的 P 包，D 区文件 6.8 的 P3）：这个开关就是 `show_concepts`。D 区保证两点：它打开时，印出来不带下标的符号或名字一定不是某个结构的运算；回显在"语句为它的证明造出的那个 context"里印时，印出来的就是读入时的读法。
  另有一个 ML 函数印某个 context 的符号列表，TAT 与 AoA 可以调（名字实现时起）。回显里其余的东西归 TAT 定；建议同时开 `show_types`（类型在同一个结构的几个类型不同的条目之间做选择），不开 `show_sorts`。
- 相关的另一条要求（同一天，D 区文件 6.4"打印符号列表"）：AoA 的每个 agent 与 subagent 启动时，在它的上下文里打印当前 context 生效的符号列表。
- 回显与目标里可能出现 `m +⇩∅ n`（2026-12-09 作者批的写法，D 区文件 6.1"带下标的写法里的下标"、6.4"打印"第 3 步）：意思是这个符号的类型自带的运算（自然数的加法 `Groups.plus`），不看任何结构；
  裸写的 `m + n` 在那里会读成某个结构的运算时才这样印。agent 可以照写；给 agent 的说明里要不要提它，归 TAT、AoA 那边定。
- **要给 agent 一个工具：打印一个 node 上的 notation table**【作者 2026-12-04 14:2x UTC 在会话 concept D：「备忘一下，TAT, AoA 那边要给一个工具，在 concept 模块被启用时提供一个 tool 以打印一个 node 上的 notation table」】。
  只在启用了 concept 模块时提供。印的内容由 D 区的那个打印符号列表的 ML 函数给出（`print_concept_notations` 用的同一个，D 区文件 6.4"打印符号列表"、6.8 的 P2），在那个 node 的 context 里调。归 TAT、AoA 那边实现；工具的名字、参数与给 agent 的描述待拟、待作者批。
- **"一切隐藏的"包括变量的类型**【已定，作者 2026-11-27 05:35 UTC 前「赞同 (b)」】。concept D 问的是：除了结构，还包括变量的类型吗；(a) 只印结构，(b) 结构之外，再把每个变量的类型列一遍，类型变量带上它的 sort，例如 `n :: 'a::{one,plus,ord}`。作者选 (b)。
  例：agent 写 `n + 1 > n` 而没有标类型，`n` 被推成任意类型而不是自然数，光看结构的下标发现不了，列出 `n :: 'a::{one,plus,ord}` 就看得见。
  上面第三条里"建议同时开 `show_types`，不开 `show_sorts`"随之作废：类型是每个变量列一遍，sort 要印。
- 这个回显的其余部分还没有设计：回显哪些部分（语句，还是连同假设）、类型列在哪里、排成什么样子，到设计 TAT 的 Lemma node 时定。

## 16. 条件里一个参数都没提到时，TAT 提示（concept C 的提议，2026-11-22）

- 情形：`concept_instance` 的某条条件不依赖任何参数。两种写法会这样：
  `where 名字: "项"` 的右边是不带参数的闭项，如 `concept_instance zadd: comm_group where g: "int_add.group"`；
  `if` 子句说的是一个不含参数的命题，如 `if p: "prime (37::nat)"`。
- concept 这一层接受它：全局实例可以只有条件、没有参数（C 区文件 `CONCEPT_C_INSTANCE_PLAN.md` 5.2"全局实例可以只有条件、没有参数"）；`名字: "项"` 的右边不另设限制（`CONCEPT_INSTANCE_WHERE_PLAN.md` 第 2 节第 11 项）。
- 后果：这个实例是带条件的实例。它的常量照样定义，但"它满足 concept"不是一条无条件的 fact：实例的裸名上绑的是 iff，要用它的结论得先证出那条条件。
  用户多半只是想让字段取自那个项，并不想要这条条件。
- TAT 该做的是提示，不是拒绝：
  右边是闭项的 `名字: "项"`，建议改写成 `concept_instance x: D = 项`（字段取自那个项，不加条件）；
  不含参数的 `if` 子句，建议把那个命题先证成一条 lemma、去掉这条 `if`。
- 来由：讨论小组 `wf_c55b5899-cc4` 的 Q24 原来主张在 Isabelle 这一层拒绝闭项；照作者 2026-11-22 09:23 UTC 的尺度（只为早报错而加的检查不加）没有采用，改记在这里。
  这一条是 concept C 的提议，作者没有单独说过。

## 块里的 lemma 盖住 concept 已有的 fact 时要报警（2026-11-23，作者定）

- 情形：在声明 concept 的 theory 之外的 theory 里重开它的块，证一条 lemma，名字与这个 concept 已有的 fact 相同。
  例：theory B 导入了声明 `ordered_group` 的 theory，在 B 里写 `context ordered_group begin lemma group: … end`，
  而 `ordered_group.group` 是声明时自动造的规则（"有序群是群"）。
- Isabelle 这一层不报错：新 lemma 存成 `B.ordered_group.group`，全名不相撞；此后在 B 里按短名写 `group` 读到的是新的这条。
  （在声明的 theory 里同样的写法全名相撞，是报错，不属于本条。）
- 作者 2026-11-23 09:36:32 UTC 对会话 concept A1：「这里我建议是报警。且记一下：TAT 也要报警」。
  所以 Isabelle 的命令在这种情形出 warning（文案待作者批，记在 A 区计划 10.1），**TAT 也要出同样意思的提示**。
- 同一条消息里他对"块里的 lemma 与用户自己写的假设同名"说的是「这个你最多给个警报」：TAT 可以同样提示，不必拒绝。
- concept A1 写入；TAT 一侧怎样出、文字怎样写，做 TAT 的时候定。

## 17. 项里有 concept 谓词、符号却被读成系统符号时，每个 node 提示一次（作者 2026-11-27，concept D 会话）

- 背景：作者 2026-11-27 提出由用户显式指定 implicit structure（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`）：只有标记过的结构给 notation。
  标记的各种写法在同一文件第 3 节：语句头上的 `fixes G :: "'a group" (structure)`、`structure "G" :: "'a group"`、`assumes "group G" (structure)`；没有语句头的命令的括号写法；写在项里面的几种。
  没有标记时，`x * y`、`x + y` 一律读作 Isabelle 自己的运算，Isabelle 这一层不 warning（作者同日：「我担心这里用户很容易犯错，但我认为给 warning 也并不好。我建议就这样接受了」）。
- 作者 2026-11-27 07:26 UTC 前：「但在 TAT 那里，对每个 Theorem node 等，如果用户没指定 structure clause，且用户给的 term 中出现了 concept_predicate 以及可以被 concept 解释的符号 `+` 等，要对每个 node 一条 notice 并对每个 node 唯一地显示一次直到 the term 发生改变」。
- 例：agent 写 `assumes "group G" and "x ∈ carrier G" shows "x * y = y * x"`，没有标记。`*` 读成了 Isabelle 自己的乘法，`'a` 悄悄得到 sort `times`，印出来仍是 `x * y`，从文本上看不出错。
- 触发条件按下面两点细化（concept D 提的；作者 2026-12-01 15:5x UTC 在 concept D 会话听完说明后「同意」）：
  (a) 按出现处判断，不按"有没有 structure 子句"判断：项里有 concept 谓词 `C K`，并且某一处符号被读成了系统符号，而 `C` 提供这个符号，就提示。这样标了 `G`、漏了 `H` 的情形也能提示，三种标记都算在内。
  (b) 加一条类型条件减少误报：只有那一处按 concept 读在类型上也说得通时才提示。`assumes "group G" shows "card (carrier G) + 1 > 0"` 的 `+` 在 `nat` 上，不提示。
- 名字同样（concept D 2026-12-05 加，自决）：名字类 key 在没有标记的地方读成 Isabelle 在那里的常量（D 区文件 6.1"名字类 trigger"后果第 3 条），而项里的 concept 谓词 `C` 提供这个名字时，同样提示。
  例：导入了 HOL-Algebra 的 theory 里 `lemma "group G ⟹ x ∈ carrier"` 没有标记，`carrier` 读成 HOL-Algebra 的 selector，得到 Isabelle 的类型错误。
- 分工：判断由 D 区提供一个 ML 函数（名字实现时起）；"每个 node 只显示一次、项变了再显示"是 TAT 的实现。
- notice 的文案是 agent 看得见的，待拟、待作者批。
- 与第 15 节的关系：第 15 节的回显让 agent 看见读成了什么；本节在最容易错的情形主动提醒。

## 18. 标记里写 concept 的类型时，提示 agent 想清楚要不要写 `_scheme`（作者 2026-11-29，concept D 会话）

**本节没有对象了，不要做**：作者 2026-11-29、11-30 定了取消 record extension，concept 的类型没有 `_scheme`、没有扩展（`CONCEPT_NO_EXTENSION_PLAN.md`；`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 第 12 节）。下面留作当时的记录。

- 背景：标记可以写成"项加类型"（`structure "M" :: "'a div_monoid"`、`fixes G :: "'a group" (structure)`；`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 3.1、3.2）。
  `'a div_monoid`、`'a group` 是没有扩展的类型（`('a, unit) …_scheme`）；结构带扩展时要写 `(_, _) div_monoid_scheme`、`('a, 'm) group_scheme`。
  写了不带 `_scheme` 的形式，这条语句就只说没有扩展的结构，对带扩展的结构（如把一个环当群用）不适用。
- 作者 2026-11-29 11:18 UTC 前：「备忘一下 TAT 到时候要明确提示让 the agent 想清楚要不要写 _scheme 形式」。
- 与第 11 节第 3、4 项是同一件事在标记上的延伸：那里定了类型的 JSON schema 用 `extension` 这个 bool 字段让用户明确选"恰好是这个 concept 的结构"还是"任意扩展"，并说 Lemma 节点也要查。
  标记的类型怎样接到那个 schema 上、提示怎样写，做 TAT 的时候定。

## 19. 目标是两个结构相等时，提示可以引用 `C.equality`（作者 2026-11-30，concept 0 会话）

- 作者 2026-11-30 02:41:12 UTC：「给 TAT 那边备忘：针对 `x = (y :: 'a :: concept)` 的形状的 goal 要有一个 hint: 可以引用 INFERENCE_RULE ordered_group.equality 来进行证明，并给出 ordered_group.equality 的表达式」。
- 什么时候给：目标是一条等式，两边的类型是 concept 的类型。照 `CONCEPT_NO_EXTENSION_PLAN.md`（作者 2026-11-30 02:22:37 UTC 定）每个 concept 的类型都是 type class `concept` 的实例，所以"两边的类型属于 sort `concept`"就是判别的办法。
- 给什么：那个类型所属 concept 的相等定理的名字，作为可以引用的 INFERENCE_RULE，连同它的陈述。例：两边是有序群时给 `ordered_group.equality` 与它的陈述。
  refinement 与 major parent 共用类型，用拥有这个类型的 concept 的那一条（比较两个交换群用 `group.equality`；A 区声明计划 3.3）。
- 这条定理的形状在 `CONCEPT_NO_EXTENSION_PLAN.md` 5.5（沿用作者 2026-11-17 批的形状、去掉 `more` 那条前提；作者 2026-11-30 02:49:49 UTC「赞同 C.equality 沿用批过的形状、去掉 more」）。
  它挂 `[intro?]`（作者 2026-11-30 02:41:25 UTC「赞同 `[intro?]`」），不挂 `[intro]`、`[intro!]`：不带参数的 `proof` 会选中它，自动证明工具不会自己用它，所以要靠这条 hint 让 agent 想到它。
- hint 的文案是 agent 看得见的，待拟、待作者批。

## 20. `auto_concept_extraction` 在 TAT 里关掉之后，谁在什么时候调 `concept_extract`（作者 2026-11-27 至 2026-11-29，concept B2 会话）

**【2026-11-30 改了，下面各条按这一段读】** 作者 2026-11-30 15:16:15 UTC（直接对 concept B1）：「…钩子留着，auto_concept_extraction 默认关，在 TAT 上不启用，
Minilang 在 auto_concept_extraction 被关闭的时候，通过自己的钩子，自己手动调用 contract extraction…／Minilang 那里我会 fork 你去做，不用你去做」；
15:32:05 UTC 定了函数 `concept_extract` 由 `extract_concepts: thm list -> Proof.context -> Proof.context` 取代。所以：
- `TAT_Std` 里不用为 `auto_concept_extraction` 关什么（选项默认就是关的）。
  它仍要导入 `Concept`：为打开 strict mode 的那一句声明（第 25 节，2026-12-02）。
- 下面"要调 `concept_extract` 的地方"第 1、2 处（AoA 的入口、TAT 的证明检查）改成：Minilang 在得到 fact 的命令之后经它自己的钩子调 `extract_concepts`，
  陈述自己的假设在证明开头交过来；由 concept B1 的一个 fork 做。
- 第 3 处（`Define` 的两个 method）不经过 Minilang：选项关着时它们拿到的 concept fact 只来自 `simp` 自己收前提的那一路；怎样让它们用得上陈述里的 concept fact，没有定。
- 下面"没有定的一处"（成品构建时选项也是关的）随之没有了；成品文件里那两个 method 是裸的 `by …` 这一点仍在，归到上一条。

设计在 `CONCEPT_FACT_ENTRY_PLAN.md` 1.3；这里只记 TAT、AoA 那边要做什么。TAT 现在在 Isabelle2025-2 上，concept 只在 2026 的私有树上能跑，所以这些都随 TAT 移植到 2026 做。

- 背景：`auto_concept_extraction` 是 concept 的一个配置项，默认开。关着的时候，陈述里的假设不拆，原样存着；ML 函数 `concept_extract` 把存着的假设取出来拆掉，再调一次什么都不做。
  它是为 TAT 设的：TAT 求值时只跑陈述、用 `sorry` 收下，陈述里的假设一进来就拆的话每求值一次白拆一次。
- 作者 2026-11-29 11:13:24 UTC：「TAT 是要在全局关闭 auto_concept_extraction 然后让在 AoA 自己调用是吗？那样的话，应该在 TAT 的 boot 阶段，the preliminary theory 中全部关闭」；
  11:21:17 UTC：「让 TAT_Std 也导入 Concept」。所以：`Isabelle_Std/TAT_Std/TAT_Std.thy` 导入 `Concept`，里面写一句 `declare [[auto_concept_extraction = false]]`。
- 要调 `concept_extract` 的地方：
  1. AoA 的入口 `hammer_or_AoA'`（`contrib/Isa-Mini/Agent/agent_server.ML`），在它的两个分支之前。
     Isa-Mini 不导入 `Concept`，叫不出这个函数的名字；方案评审建议 Isa-Mini 留一个可选的钩子、由 `TAT_Std` 填上（没有定）。
  2. TAT 的证明检查（经 `Proof_Store_AoA.replay_record`，绕过上面那个入口），要另调。
  3. `Define` 的两个 method 之前。`Define` 在 AoA 之外自己跑 `lexicographic_order`（termination）与 `pat_completeness auto`（完备性），失败了才把目标交给 AoA
     （`Isabelle_Std/ML/TAT_Define.ML` 的 `close`）【作者 2026-11-29 12:46:38 UTC：「我能想到的需要注意的只是 Define 的 termination 的自动证明需要启用
     concept_extraction 如果是 conditional definition 的话。这个你备忘一下就好」；完备性那一个是 concept B2 读代码补上的】。
- 别的证明义务（`Theorem`、`Typedef`、`Quotient_Type`、`Lift_Definition`、`Inductive` 的单调性引理）都经 `TAT_Proof_Obligation` 走上面第 1、2 处，不用另管。
- **没有定的一处，做之前要问作者**：`TAT_Std` 也是成品文件构建时导入的 theory（它自己写着 "a finished forest builds on this session alone"），
  所以在它里面关掉，成品构建时也是关的。构建时证明是真跑的，关掉什么也不省；而 `Define` 的成品文件里写的是裸的 `by lexicographic_order`、`by pat_completeness auto`，
  文件里没有办法写"先调 `concept_extract`"，求值时证得出、构建时可能证不出。方案评审提的出路：只在 TAT 求值的那个进程里关，由 TAT 启动时设，不写进 `TAT_Std` 的正文。
  这会改动他上面两句，2026-11-29 已报给他，他还没有答。
- 代价【作者 2026-11-29 12:46:38 UTC：「接受」】：选项关着时，不经上面几处、自己也不调 `concept_extract` 的证明，陈述里的 fact 不拆。TAT 的树里没有手写的证明，所以实际只剩上面列的几处要记得调。

## 21. assumption destruction 探测到循环时的报警要告知给 LLM（作者 2026-11-30，concept B1 会话）

作者 2026-11-30 13:16:18 UTC（concept B1 的转录）：「TAT 那边备忘：这个循环报警要告知给 LLM」。

- 说的是哪条报警：assumption destruction 证明出"照这几步规则重复下去，fact 会无穷变大"时，这个循环只转一圈，并发一条提示，写明进来的 fact、这一圈的各步（每一步用的规则与得出的 fact）、这一圈一般地把什么样的 fact 变成什么样的 fact（`in general: "‹D›" becomes "‹D'›"`）。
  提示里不写哪条规则没有再用，也不写怎样得到下一圈：作者 2026-11-30 13:18:43 UTC「"not applied again" 不需要显示。这个报警只要把循环报出就够了"in general" 可以留」，13:20:52 UTC 去掉了讲下一圈的末行。
  方案作者 2026-11-30 10:55:53 UTC 已批（「好的，我通过你的方案。请走方案评审」），评审与复审已过；提示的文案作者 2026-11-30 13:20:52 UTC 已逐字批（「赞同去掉这一行／然后批准此文案」），原文在 `ai-artifacts/concept_ending_cost_sheet_2026-11-30.md` 附录 C。
- 包自己在哪里印它：fact 由命令进入证明时、以及声明 concept、实例、`[concept_intro]` 规则时，作为 warning 印出，每条 fact 至多一条；`simp` 与 proof method 内部只在 `concept_extraction_trace` 打开时印（同一份代价表第 12 条）。
- **要不要让 AoA 知道这些 warning，现在是待考虑的问题，不是定论。** 作者 2026-11-30 15:47:17 UTC（concept B1 的转录）：
  「TAT 备忘：需要考虑这些 warning 是否要给 AoA 知道，我感觉不需要？但不确定」。
  "这些 warning"指 assumption destruction 的两条：探测到循环的提示，与撞上限的那一行
  （`concept extraction stopped at its limit (concept_extraction_limit = ‹N›): some concept facts may be missing; …`，作者 2026-11-30 14:52:33 UTC 批，末尾的建议在改）。
  他 13:16:18 那句"要告知给 LLM"由此变成"要考虑、倾向不需要、不确定"；做 TAT 这一块时先问他。
- 若要告知，TAT 要做的：让 LLM 看到提示的内容（进来的 fact、循环的各步、`in general` 一行；撞上限的那一行），而不只是人看到 warning。
- 做的时候要定的（concept B1 列的，都没有定）：
  0. 2026-11-30 起 fact 怎样进来改了（作者 15:16:15、15:32:05 UTC 定）：`auto_concept_extraction` 默认关、TAT 上不启用，Minilang 用自己的钩子把得到的 fact 交给
     `Concept_Reasoner.extract_concepts`（取代 `concept_extract`）；warning 就在这个函数被调用的地方印。下面第 1 项里的 `concept_extract` 读作这个函数。
  1. TAT 里 fact 多半不是"由命令进入证明"，而是在 `concept_extract` 被调用时或在 proof method 内部被拆（第 20 条）；那里默认不印。要么 TAT 的求值进程打开 `concept_extraction_trace`，要么由包给一个 ML 接口把这次拆的提示交回来；哪一种，没有定。
  2. 撞上限的提示（同一份代价表附录 D）要不要一并告知 LLM；作者这句话只说了循环的报警。

## 22. 规则说的是"变量的视图"、目标里视图已化成来源时，规则用不上，而印出来看不到原因（concept D 2026-12-01 记；不是作者的决定）

来源：会话 concept 0 的算法核对裁定 `concept_no_extension_2026-11-29/algorithm_check_ruling.md` 的 gap 14，它的计划 2.11 第 1 条。
- **现象**：用户的规则 `finite_field ?F ⟹ cyclic_group (monoid.units (ring.monoid ?F))`，结论里是变量 `?F` 套着 major parent 视图 `ring.monoid`。
  目标是 `cyclic_group (monoid.units gf7.monoid)`：实例的视图 `ring.monoid gf7.ring` 已被 simp 化成它的来源 `gf7.monoid`
  （作者 2026-11-30「赞同 simp 把"实例的视图"化成它的来源」）。规则的 `ring.monoid ?F` 匹配不上常量 `gf7.monoid`，规则用不上。
- **为什么 agent 看不出原因**：D 区打印时把读得回去的 major parent 视图藏掉（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 12.1），
  规则印出来没有 `ring.monoid`，目标印出来是 `gf7.monoid` 的东西；挡住匹配的那个视图在两边都看不见。
- **做 TAT 这一块时要定的**（都没有定，也没有试过）：
  1. 规则用不上、且属于这种形状（规则里某处是变量套着 major parent 视图，目标的对应处是一个实例的来源）时，要不要给 agent 一条提示。
  2. 提示里建议什么。候选：打开 `show_concepts` 再看两边；把规则实例化到那个实例上再化简（`foo[of gf7.ring, simplified]`）；把目标里的来源改写回视图的形式再用规则。哪一种在 B 区的搜索与化简下真的走得通，要先试。
- D 区的打印规则不为此改：藏不藏只看印出来的文本读回去是不是同一个项。`show_concepts` 打开时所有视图都显示；两个及以上直接套着的印成合成名（如 `group.semigroup ?F`），要看整串视图时关掉 Isabelle 的 `show_abbrevs`（`CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md` 3.3）。
- 合成名（作者 2026-12-05）：agent 看到的目标里可能出现 `group.semigroup G`，它就是 `monoid.semigroup (group.monoid G)`，可以照写；一串视图只有一个合成名（以最外层视图命名）；合成名是 abbreviation，没有 `_def` 可展开。

## 23. 每个 Theorem 节点之后，自动判断这条定理可以注册成 `[concept_intro]` 还是 `[concept_extraction]`（作者 2026-12-01 定了方向，concept B2 记）

作者 2026-12-01 12:48:20 UTC（会话 concept B2）：「TAT 那边，有办法/有规则在每个 Theorem 节点后自动识别此 theorem 是否应该注册为 concept_intro / concept_extraction 吗？」

**定了的**【作者 2026-12-01 13:16:50 UTC，对下面 concept B2 的建议：「赞同“可作 [concept_intro] 的由 TAT 自动注册”／
赞同可作向前用的：只把判断结果提示给 agent，由它决定，不自动注册」】：
- 形状上可作 `[concept_intro]` 的定理，TAT 在 Theorem 节点之后自动注册。
- 形状上可作向前用的 `[concept_extraction]` 的定理，TAT 只把判断结果提示给 agent，由 agent 决定，不自动注册。
- concept B2 的那条建议（12:49:36 UTC）里带着一句「搜索因此慢多少，要在真实的库上量过再定」；他赞同时引的那句没有带"量过再定"。测量还没有人做。

- **"可以注册成哪一种"能自动判断**：它只看定理的形状，就是两个 attribute 声明时自己做的检查（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5 的判据与表）。
  对一条定理，答案出自四种：可作 `[concept_intro]`（结论是 concept fact，结构项以常量开头）；可作向前用的 `[concept_extraction]`
  （第一个前提是 concept fact，结论倒着搜索用不了）；可作普通的 `[concept_extraction]`（第一个前提是关系）；都不行。
  第一个前提是 concept fact 的定理，答案至多一种。第一个前提是关系、结论以常量开头的定理（`sub ?H ?G ⟹ cgrp (center ?H)`）两个 attribute 都收：
  既可作 `[concept_intro]`，又可作普通的 `[concept_extraction]`，与今天一样；TAT 怎样对待它属于下面"第一个前提是关系的定理"那一条没有定的。
  【2026-12-02：TAT 在 strict mode 下工作（第 25 节）。那里的检查启用之后，`[concept_extraction]` 在这种定理上报错，
  在 TAT 里它只可作 `[concept_intro]`；"可作普通的 `[concept_extraction]`"只剩检查接受的那些。判断由第 25 节的导出函数给。】
  （concept B2 12:49:36 UTC 对他说的是"四种之一"，说窄了。）包现在没有把这个判断作为函数导出；要 concept B1 导出一个。
- **"应不应该注册"形状定不了**：intro rule 每多一条，同一个头下的搜索多一个候选，它的条件只是充分的；
  向前用的规则在每条对得上的 fact 上都付一次工夫，还可能有循环与 warning。
- 做 TAT 这一块时还要定的：自动注册时安全标记给哪一种（concept B2 的读法：不带 `!` 的 `[concept_intro]`，即不安全的；`!` 从不自动给；没有问过他）；
  第一个前提是关系的定理（可作普通的 `[concept_extraction]`）怎样对待，他没有说；agent 能不能撤掉一条自动注册的；提示的文字；
  向前用的规则本身还没有实现，机制在查（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5）。

## 24. AoA 的 `INTERPRET` 改名为 `IMPORT`，并自动认出是 locale 还是 concept（作者 2026-12-02 备忘，concept E 记）

【已被作者后来的决定取代；下面的原文只作来历。concept Minilang 2026-12-20 记】现行设计在 `CONCEPT_DESIGN_INDEX.md` 7.4 与 `CONCEPT_A_MINILANG_PLAN.md` 第 3 节：
`INTERPRET` 不改名、只管 locale；concept 由 AoA 的 `Have` 自动试证、提取、导入。先后如下，都在会话 concept Minilang：
- 改名：2026-12-17 07:47:34 UTC 起不做。作者：「我建议别改名。要改名的话可能是 AoA 那边的工作」「但 INTERPRET 的确是要能支持 use_concept. …」。所以到这时，`INTERPRET` 支持 concept 仍是要的。
- concept 一路：2026-12-20 起不做。
  - 08:58:10 UTC：「赞同保留现有的 Interpret_Locale」「赞同保留现有 Have 的 schema 不动，自动试证、自动提取、自动导入，不新增 Use_Concept operation」；
  - 会话随即问他是否取消 `INTERPRET` 的 concept 扩展、让它只处理 locale，08:59:53 UTC 他答：「赞同，照这样写进计划走评审」。

作者 2026-12-02 03:41:12 UTC（会话 concept E）：「备忘：AoA 那边需要把 INTERPRET 改名为 IMPORT，然后要能自动识别是 locale 还是 concept，并使用对应的操作」。

- 要做的：AoA（Minilang）的命令 `INTERPRET` 改名为 `IMPORT`；参数指的是 locale 时做 locale 的操作（现在 `INTERPRET` 做的事），指的是 concept 时做 concept 的导入。
- 起因：他同一时刻在与 concept E 谈"让用户在证明里显式调用 `import_concept`，效果像 `interpret`"（他 03:40:26 UTC 的话）。
  证明体里的 `import_concept` 现在还不存在：E 区计划里 `import_concept` 是 theory 层或 concept 块里的命令，证明里只有逐条的 `r[of_concept "P"]`；
  作者 03:41:38 UTC 定了要做这个证明命令（「要做证明体里的 import_concept」），随后提议它叫 `use_concept`；其余写法还在拟（concept E 的工作记录 2026-12-02）。`IMPORT` 对 concept 的那一半要等它的写法定了才能做。
- 没有定的：怎样从参数认出是 locale 还是 concept；两种操作在 agent 看到的结果与报错上怎样一致。
- **`use_concept` 的写法与 `INTERPRET` 现在的参数对不上，AoA 那边要改**【作者 2026-12-03 令备忘：「不兼容的话就备忘一下，我们得改 AoA 那边」；concept E 2026-12-03 读了 AoA 的代码后记】。
  - `INTERPRET` 现在的参数（`contrib/Isa-Mini/IsaMini/AoA/model.py` 的 `Minilang_Operation.INTERPRET`，`docs/INTERPRET_LOCALE_DESIGN.md` 第 0 节）：
    `qualifier`（必给）、`locale`（一个 locale 的名字）、`instantiations`（一组"参数名 = 项"）；ML 一侧拼成 `<qualifier>: <locale> where p = <v> and …` 再读。
  - `use_concept` 的写法（E 区计划 5.3"证明里的导入"）：`use_concept K: "D t"`，`K` 是可省的前缀，`D t` 是一条 concept fact，即 concept 的名字作用在**一个结构项**上；
    几条都要起名时写 `use_concept K1: "…" and K2: "…"`，一个前缀只管一条命题【作者 2026-12-03】。
  - 对得上的：`qualifier` 对前缀 `K`；`locale` 对 concept 的名字 `D`；`INTERPRET` 结构上只有一个实例，对 `use_concept` 的一条命题。
  - 对不上的：concept 只有一个参数（那个结构），没有"参数名 = 项"的一组；`instantiations` 里的参数名在 concept 这边没有对应物。
    所以指的是 concept 时，这个操作要的是一个结构项，ML 一侧要拼的是命题 `D t`，不是 locale expression。
  - 没有定的：schema 怎样改（给 concept 另开一个"结构项"的参数，还是规定 `instantiations` 在 concept 时只有一项）；agent 手上只有各字段的值、没有现成的结构项时怎样办；
    locale 那边证的是拆开的各条叶子假设（`auto_unfold_locale = true`），concept 这边 `use_concept` 交给用户的目标是整条 `D t`，要不要、怎样拆成各条件。

## 25. `[concept_extraction]` 的 strict mode：TAT 与 AoA 在 strict mode 下工作（作者 2026-12-02 定，concept B2 记）

设计在 `CONCEPT_FACT_ENTRY_PLAN.md` 3.6；这里只记 TAT、AoA 那边要做什么。没有实现；什么时候启用没有定（那一节"没有定的"第 2 项）。
检查的各条判法与文案写在那一节（"检查""文案草稿"两块）；文案作者 2026-12-03 批了，不是他逐字批的两处在那一节里标着。

- 背景：包在声明处检查一条引理该不该标 `[concept_extraction]`（结论里造了新的项、或有第一个前提没有的变量的，不该）。
  包有一个 configuration option，两个模式：flex mode（默认）只报警、引理照旧向前用；strict mode 报错、什么都不登记。
- 作者 2026-12-02 12:24:13 UTC（会话 concept B2）：「否则，我建议只是报警，但在 TAT 中是报错且拒绝。可以给 TAT 事先留好进行这种检查的接口。
  例如一个 configuration option 用于切换 concept flex mode 或者 strict mode，然后让 TAT 工作在 strict mode 下，此时你这里就是报错」；
  12:27:17 UTC，对"AoA 在哪个模式下工作"：「2. 那肯定是 strict 啊！…」；对在哪里设：「4. 在 boost strap theory 上设」。
- 要做的：
  1. `Isabelle_Std/TAT_Std/TAT_Std.thy` 里写一句打开 strict mode 的声明；为此 `TAT_Std` 要导入 `Concept`（上面第 20 节那一句已照此改）。
     选项的名字是 `concept_strict_mode`（布尔，默认 `false`）【作者 2026-12-03 05:00:48 UTC：「2 批准，但建议叫 concept_strict_mode」】。
  2. 包导出一个函数：对一条引理答出检查的结论连同文案；第 23 节的自动判断调它。结论是四种之一（入口计划 3.6"检查"末）：
     一句拒绝（3.4 的九句之一，或第 1 步两个模式下都报错的那一句）；接受；不接受、提示改标 `[concept_intro]`；不接受、提示当普通的引理用。
     这个函数是合并小组设计里的，concept B2 照留、告诉了作者，他没有另说；不是他的原话。
     - 拒绝不等于"哪个 attribute 都不合适"：被 `[concept_extraction]` 拒绝的定理，`[concept_intro]` 仍可能收【检查的代码评审的裁决】。
     - strict mode 下，一个 stock locale 里带着这种声明时，它的 `interpretation` 在解释处失败，报错的文案不说是哪一条 fact【同一份裁决】。
- 后果（问作者时写明了的）：迁移出的库和导入它的 theory 都是 strict mode；人要 flex mode，在自己的 theory 里写一句声明切回去。
  `TAT_Std` 导入 `Concept` 给不用 concept 的 forest 带来多少开销，没有量过。
- 定了【concept B2，在作者的委托下：2026-12-02 14:43:39 UTC「交给你自决了，…」；依据是他的"在 TAT 中是报错且拒绝"与「那肯定是 strict 啊！…」】：
  TAT 保证每个 forest theory 都在 strict mode 下，不论它导入什么。怎样做到见本条末 TAT concept 的设计（作者批了）；
  concept B2 起先想的"在每个 forest theory 的 `begin` 之后写一句声明"不用，TAT 也做不了。起因：Isabelle 算 parent 时丢掉被别的导入包含的导入，
  `header()` 只在没有一个导入是 forest 的 theory 时才补上 `TAT_Std`（`isabelle_theory_agent/model.py` 的 `header`）；
  所以一个 forest theory 的第一个或唯一的 parent 是一个人写的、明写了 flex mode、建在迁移库上的 theory 时，它是 flex mode。
  TAT 今天做不了"`begin` 之后写一句"【TAT concept 2026-12-02 查过，TAT 9a27505：头部是一整段 `theory … imports … begin`
  （`Theory.header`，`model.py` 2913），求值的与写进文件的是同一段，`begin` 之后没有位置；plugin 只能经它声明的 imports 影响头部】。
  怎样做到归 TAT concept【作者 2026-12-03 05:00:48 UTC 在会话 concept B2 里：「这个你交给 TAT concept agent 去做。我建议用 begin_theory 等 hooks 设置」】。
  钩子要顾到的一处：它若对 `TAT_Std` 下面每个 theory 都设 strict mode，人写的"切回 flex mode"就只在写它的那一个 theory 里有效；只对 forest theory 动手就没有这件事。
  TAT concept 的设计【作者 2026-12-03 05:31:44 UTC 在会话 TAT concept 里批了：「strict mode 那个设计（由 TAT 自己的 begin_theory 给每个 forest theory 打开 concept_strict_mode）同意」；
  TAT 挪到 Isabelle2026、选项提交之后做；没有写也没有建】：钩子用 TAT 自己的 `begin_theory`（`ML/TAT_Framework.ML` 502），
  每个 forest theory、也只有 forest theory 从那里开始；它对新 theory 施行各 plugin 登记的设置，plugin `Isabelle_Std` 登记对 `concept_strict_mode` 的
  `Config.put_global`。所以它只在 TAT 求值时、只对 forest theory 起作用，人写的 theory 照 Isabelle 平常的继承；写出的文件里不用加一行。
  文件不用加一行靠的前提，concept B2 在检查的代码里核过（concept B1 的移植 `port/check_concept/concept_reasoner.ML`，不提交）：这个选项只在两处被读，
  theory 层声明 `[concept_extraction]` 时决定不被接受的引理是报错还是报警，与给工具用的函数的文案里的 `cannot`/`should not`。
  所以在 strict mode 下求值成功的 forest theory 里只有被接受的声明，构建时在 flex mode 下读它，登记的东西相同，也不印报警。
  选项的 ML 名字在移植里是 `Concept_Reasoner.extraction_strict`，没有提交。
- 没有查的：AoA 不经 TAT 单独跑时不经过 `TAT_Std`（它的 REPL 会话建在 `Minilang_AoA` 上）；只在 AoA 在 theory 层声明 `[concept_extraction]` 时才有关系。
- TAT 迁移出的 concept：除了 `C ?S` 没有别的前提、不是 concept fact、里面出现结构的 header 假设（如 `assumes iI: "ideal I (C.ring 𝒮)"`），TAT 不用标什么：
  包自己给它加一条 simp 规则 `C ?S ⟹ 假设 ≡ True`【作者在会话 concept B1 里：规则与头两个条件 2026-12-03 02:12:58 UTC「同意」，
  第三个条件 02:34:37 UTC「好」；`CONCEPT_FACT_ENTRY_PLAN.md` 3.6"包不另存结论是关系的定理"末条】。
  自己带前提的 header 假设标不标 `[simp]` 仍由写 concept 的一方定，TAT 怎样定没有设计。
- 同一类的另一条：一条 concept fact 被拆时，concept 的不带前提的 header 假设（导出之后如 `mon ?S ⟹ one ?S ∈ carrier ?S`）的结论不会自动在手上
  （`CONCEPT_FACT_CONDITION_PLAN.md` 第 8 节第 1 项，concept B2 2026-12-02 定）；满足上一条三个条件的，由那条自动加的 simp 规则在证条件时用上。
  迁移一个 locale 时，原来标 `[simp]` 的等式与带前提的引理在 concept 里照样标 `[simp]`；
  要某条 header 假设在每条 concept fact 上都向前给出结论，给它标 `[concept_extraction]`（等向前用的规则做出来）。

## 26. strict mode 下，新写 Isabelle 原有的 implicit structure 写法报错（作者 2026-12-06 定，concept D 记）

设计在 `CONCEPT_D_INDEXED_SYNTAX_PLAN.md` 3.5；这里只记 TAT、AoA 的 agent 会碰到什么。没有实现；文案作者 2026-12-06 已批，在 `CONCEPT_D_NOTATION_PLAN.md` 10.1。

- 在导入了 `Concept` 的 theory 里，下面三样在 strict mode 下报错（flex mode 下在 concept 的块外只打 "obsolete usage" warning，块里报错）
  【作者 2026-12-06「赞同strict mode 下，块外新写这三样是报错」】：
  - 不是 concept 类型的变量上写 `(structure)`，如 `fixes G :: "('a, 'b) monoid_scheme" (structure)`；
  - 新声明带 `\<index>` 的 mixfix；
  - 新写类型里有 `index` 的 `syntax` 声明。
- 已有库照常能用，TAT 给 agent 的说明里要写这两种写法：
  - 打开库里的 locale：`lemma (in Group.group) "x ⊗ 𝟭 = x"`；
  - 把结构写出来：`x ⊗⇘G⇙ 𝟭⇘G⇙ = x`，不需要 `(structure)`。
- 新声明带 `\<index>` 的记号没有替代写法，改用 concept。

## 27. concept 的名字规则、`where` 左边的名字、`(no_type_reuse)`（作者 2026-12-09 定，concept E 记）

设计在 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md`；这里只记 TAT、AoA 的 agent 会碰到什么。没有实现；文案作者 2026-12-09 已批，在那份计划第 7 节。

- **字段不能叫它所在的 concept 的名字，concept 不能叫它继承来的字段的名字**（那份计划第 2 节的 R1、R2）。agent 最容易碰到的是只有一个字段的 concept：`concept 'a carrier = carrier :: "'a set"` 报错。
  给 agent 的说明里写两种改法，各给一个例子：给 concept 加后缀（`concept 'a carrier_struct = carrier :: "'a set"`，报错里也这样提示）；
  或给字段换名（`concept 'a topology = opens :: "'a set set" + …`）。
  同一组里其余几条（R3 至 R5：concept 不叫 `others`，不与它 major 链上的 concept 同名；字段不与 major 链上的 concept 同名）碰到的少，说明里列出规则即可。
- **`where` 左边用 major 链上 concept 的名字**（第 3 节）：`concept_instance int: ring where monoid = int_mult.monoid`；更远的祖先直接写它的名字（`where semigroup = …`）。没有 `super` 这个词。
  右边的类型可以是那部分的类型，也可以是 major 链上更靠后代的类型（如 `\<S>`），后一种系统补上视图。major 链上的名字不能在右边裸写：项里裸写的这些名字只是谓词。
- **`concept (no_type_reuse) …`**（第 5 节）：一个 concept 只在 major parent 上加假设、不加字段时，默认与 major parent 共用类型。
  它是"同一种对象多几条定律"（`comm_group`）时用默认；它是另一种对象、要类型照自己的名字打印或要自己的 notation 时（建在集合族上的拓扑、用 `+` 的加法幺半群）写这个选项。
  代价也要告诉 agent：写了之后，从 major parent 的值到它的值要经一个实例造一次（一条 `where carrier_struct = t` 这样的子句）。
