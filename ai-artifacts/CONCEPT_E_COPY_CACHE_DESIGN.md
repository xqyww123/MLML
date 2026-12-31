# concept E：动态导入与导入缓存（设计草案）

状态：草案，未实施。两轮设计都由三个提示词相同的 agent 各自独立出稿、再互相交换意见：
缓存在 `concept_E_import/copy_cache_2026-12-17/`，动态导入在 `concept_E_import/dynamic_import_2026-12-17/`（brief、report_N、round2 与各 addendum）。
除标了"量过"的以外，都是读代码与文档得出的，没有跑过。

名字（自拟，待一并批准）：ML 模块 `Concept_Import_Cache`；Python 包 `Isabelle_Concept`，模块 `Isabelle_Concept.import_cache`。
不用"经验"一词，它已是 AoA 的经验记忆。

## 0. 方向与已定的

作者：
- 「判断是否做副本这个问题本身是困难的，也许我们可以取一个 tough 的 heuristic, under estimate the need of the copy, 然后我们搞一个缓存：
  在 xOF 那里，但凡用户把一个 concept-premised lemma 用一个 concept 实例化了（并被非平凡地化简了）我们就把这个经验记录下来，
  然后之后再 premise selection 的时候就把这条惰性展开的 lemma 给出」
- 「注意此 lemma 可能含有 local variables，所以实际上我们加入缓存的不是这个 lemma 的原样，而是根据 xOF 的参数，去学习到 the lemma 被这个 concept 去展开（import）会有用」
- 「这个缓存池容量是固定的，很久没用的就会被移除」「我建议你把缓存的本体放在 Python 上，因为 TAT 是会有集群，会有多个 runner nodes」
- 「能设计某种基于 MePo 的动态 import/xOF 机制吗？动态 xOF 出的不会丢弃，而是会以低优先级放入到缓存中」
- 「xwhere 也要做 concept premises 的自动消除 …… 然后这里的经验跟 xOF 一样也同样利用起来」
- Sledgehammer trigger 的接口：「改，当然能改」。
- 「Python 端的库建议放在 Concept 包里。concept 包可以依赖 RPC 包」。
- 挂声明的规则：先采用了「看不出属于哪个结构的副本不进 simp、intro 等」，后换成第 9 节的两条：「可以，用这条替换原来那条」。`where` 组上的 `[simp]:` 开关保留。

## 1. 一句话

- 缓存记着"哪条规则在哪个结构上被用过"。
- Sledgehammer 选 fact 时，一个 trigger 按目标挑出"哪条规则套到哪个结构上"，连同用过的记录一起交给 MePo 打分；MePo 选中的才真的做成副本，做好的留在缓存里。
- 它不是导入：不打开 import site，不挂声明，theory 里不存任何东西。它只是替 prover 先写好 `r[of_concept "D t"]`。

## 2. 记录

- 键是一对：一条有名字的 global 规则（全名与序号），与填它第一条 concept 前提的那条 concept fact `D t` 的骨架 `D s`。
- 骨架用类型层现成的 `Concept_Type.skeleton`：实例与 view 的常量留着，别的子项换成 schematic 变量；类型取最一般的。
  例：`monoid.m_closed[xOF sg …]`（`sg: group (group.sub G H)`）记成（`monoid.m_closed`，`group (group.sub ?x ?y)`）；`int_mod 5` 与 `int_mod 7` 共用一条。
- 记录里没有局部变量与假设。
- 每个键有一种身份：
  - **用过的**（正式记录）：有过一次真正的使用（第 3 节）。先交出，存到 Python。
  - **只做过的**（临时记录）：MePo 选中而做了副本，还没有人用。留着副本，免得重做；只有 trigger 为某个目标再挑到它时才交出；先淘汰；不存到 Python。
- 这只是缓存内部的两个分区：都在进程的缓存里，theory 里什么也不写（作者：「若是这种“分区”，我赞同」）。

## 3. 什么算一次使用

- 只有一条规则：xOF、`of_concept` 或 xwhere 在可见的上下文里求值（`Context_Position.is_visible`），就算用了一次。"只做过的"由此升为"用过的"，"用过的"刷新时间。
  不用 `is_really_visible`：写在 `simp add:`、`intro:` 后面的 fact，Isabelle 只求值一次，而且把这一次标成"不是真正的使用"，用它就记不到。
- 为什么看可见：Sledgehammer 试 prover、做 preplay 时在静默的状态里把候选的名字全求值一遍，那不是使用。`sledgehammer` 命令与 auto_sledgehammer 都先把状态静默了。
- Sledgehammer 找到的证明因此自动教会缓存，不在 Sledgehammer 里加钩子：
  - auto_sledgehammer 找到证明后，在没有静默的状态里把证明文本再跑一遍（`replay`）；存着的证明重放时也在调用者的上下文里求值。
  - `sledgehammer` 命令打印的文本，用户放进文档时求值。
- auto_sledgehammer 的 `fastforce` 那一路要改一处：它把 MePo 选的全部 fact 写进一条 `fastforce`，在可见的上下文里逐级试（`run_mepo_and_render`），不论证没证出。改成在静默的上下文里试，
  这一路就什么也不教。存下的 `fastforce` 文本以后重放时，里面的副本都算用过（多算几条，接受）。
- 一次使用要记下，还要满足：
  1. 规则是带着名字交给 attribute 的、某条 global fact 的实例；填的是它的第一条 concept 前提。
  2. 骨架不是变量。
  3. 这一处没有这条规则的有名字的副本。
  4. 副本变了：去掉 concept 前提后不是一般形式的实例（单向匹配，连类型），也不是平凡的或空的。
- xOF 先填别的位置，规则到做副本的函数手里时名字已经丢了，所以 xOF 把交给它的那条规则作为参数传过去；否则 `r[xOF f a b]` 一条都学不到。
- `use_concept` 与导入不记：它们指一处，不指一条规则。
- 一个配置选项关掉整个缓存（不记，trigger 也不读不写），供不许依赖历史的评测用。

## 4. 缓存（ML 一侧）

- session `Concept` 里的一个 `Synchronized.var`，没有 Python 时独自工作，随进程消失；批量构建时随会话的 image 存下，库里的使用因此留给建在它上面的会话。
- 容量：用过的 1024 条，只做过的另占 1024 条，各自最久没用的先走，所以只做过的挤不掉用过的。
- 两张表：用过的按（规则，骨架）记，不存副本；副本按（规则，完整的 concept fact）存，所以 `int_mod 5` 与 `int_mod 7` 的不会混。
- 副本去掉 context 存着。有效的条件：做它的 theory 是当前 theory 或它的祖先，并且 selector Simpset 还是同一个（比指针）。
- 做出来发现平凡或没变样的，按完整的 concept fact 记下不再交出，有效的条件与副本相同；没用上的不记负面的东西。
- attribute 从不读缓存：`r[of_concept "D t"]` 的含义不随历史变。

## 5. 动态导入：挑与做

只在 trigger 被叫的第一次（MePo 第一轮之前）做。

1. **找结构**，每次至多 8 个：
   - 目标里出现了某个实例的、会展开的字段的值（如 `tm` 的 `f`、`e`）；没标 `[simp]` 的字段不展开，那里的副本等于一般形式，不用找；
   - 证明里的 concept fact（`sg: group (G.sub H)`、`ring R`、`use_concept K:` 的 `K`），它的项里有变量或常量出现在目标里时才算。
     沿 parent edge 走遍，带 qualifier 的 view 也走：`ring R` 给出 `comm_group (ring.add R)`；结构是变量的跳过，一般规则在那里本来就能用。
   - 只算 `concept_fact` 证得出的。普通的 `assumes sg: "group (G.sub H)"` 不算：`auto_concept_extraction` 默认是关的，`concept_fact` 不认得它，副本做不成。
     标了 `[extract_concepts]` 的、`use_concept` 给出的才算。
2. **找规则**：Sledgehammer 自己的 fact pool 就是索引。取第一条 concept 前提在这个结构上成立的 global 规则；有名字的副本已在的跳过。
3. **没用过的规则的门槛**：
   - 结构由证明里的 fact 给出：不看值，只要副本会与一般形式不同。
   - 结构由目标里的值猜出：估计的陈述里还留着的每个字段值，都要出现在目标里。化简掉的不算：carrier 是 `UNIV` 时 `x ∈ UNIV` 会去掉，
     而 `UNIV` 从不写在用户的目标里，要求它出现就会漏掉几乎所有带 carrier 前提的规则。不放宽到"可以缺一个"（第 12 节第 1 项）。
   - 用过的记录：它的结构在这次找到的结构里就行。
4. **估计的陈述**：把规则的陈述里的结构变量代成这个结构，字段换成值，去掉这条 concept 前提，得到副本大概的样子，只为打分，不产生定理。副本做好以后改用它自己的陈述。
   - 照 selector Simpset 的固定规则把 `x ∈ UNIV` 这类前提也去掉，否则多出常量，权重偏低。
   - 不存：一对只要 0.015 ms，与查表差不多。
5. **做**：MePo 选中了才做，用 `of_concept` 背后的那一个函数，做在目标给出的那个项上、在目标的上下文里，所以名字与定理自然一致。
   项是封闭的、没有假设的存进缓存；带着证明里的变量或假设的每次现做。

分工：
- 第 1 至 4 步与次序由类型层的函数做（A1 写）。它只挑，不做副本。它今天的原型只认不带参数的实例；
  带参数的实例（匹配时定出参数）与抽象结构上的 view 是要加的两处推广。
- 第 4 步原型里已经有（`statement_at`）。量过：6510 对里 6505 对与真副本相同，其余 5 对真副本是 `True`（第 6 节）；库里有 `UNIV` 的 carrier 与参数，没有条件与 `rewrites`。
- E 给它一个判断："这条规则在这一处绑着有名字的副本"；E 管缓存、做副本、交给 MePo。
- A1 原来的"一般引理加连接事实"不做。它在测量里胜出的那些目标，对照里缺了同一结构上别的规则的副本（量过），动态导入会一并交出。第 12 节第 4 项的测量确认了。

## 6. 交给 Sledgehammer

- 名字 `r[of_concept "D t"]`，Isar 读得回来；证明文本不依赖缓存。
- 权重照规则自己的 theory 算。不取目标的 theory：那样权重恰为 1.0，会一次涌到最前（量过：至多 206 条）。也不取"规则与实例的 theory 里较晚的"：
  agent 的工作里实例往往就声明在当前 theory，结果一样。规则也写在当前 theory 时权重仍是 1.0，那时靠下面的上限与次序挡。
- 与别的 fact 完全分开：不带进常量，不动阈值，不占名额，不触发别的 trigger。这样别的 fact 的选择与今天完全相同（量过，1260/1260）。
- 常量的频率：所有候选一起计入一张表（pool 加全部候选），别的 fact 仍用今天的表。今天的代码对每条候选只用"pool 加它自己"，
  于是同一个常量多出现一次权重就低一点，长的规则被一百多条无关的压在上限之外，次序救不了（量过）。一起计，候选的权重就是假如它们都起了名字时的权重。
- 同权重时：结论（等式取左边）能与目标里某个子项合一的在先；再是用过的；再是短的。
  不把用过的放最前：16 条用过的就能占满小的上限，没用过的进不来（量过：`max_facts` 24 与 50 时几乎所有目标都丢掉需要的那条）。
- 每次至多接受 `min (64, max_facts div 4)` 条，64 是一个选项的默认值。上限放在 MePo 里，因为只有它知道权重。
  一度改成 128，理由是原型的列表上三个目标需要的副本排第 85、85、86。真的 MePo 文件把陈述相同的候选只算一次，去重后那几条是第 46、47 个被收的，
  64 之内就有；A1 的检查 M2 里 128 也不更早证出。所以按事先定的条件退回 64（`concept_A_dynamic_rank_2026-12-17/checks/REPORT_M123.md`）。
- 排在哪里：照权重，但只要后面还有别的 fact，前 n 条里副本至多占一半（向上取整），多出来的往后等。
  否则 64 条同权重的副本会占满前 64 条；量到过一个目标，今天 7 个 prover 全证得出，加了副本一个也证不出，因为需要的一般引理被挤到第 65 条。
  A1 的检查 M3（默认的整次调用，MaSh 开与关）：两种放法都次次证出 13 个目标；副本挪了位的六个目标上"至多一半"从不更晚，所以留着。
  只在固定前缀上有依据；在真实文本上的得失由 `concept_E_import/trigger_experiment_2026-12-18/ruling.md` 的实验量。
- 估计的陈述结论是 `… ∈ UNIV` 的不交：真副本是 `True`。

接口（`sledgehammer_fact_trigger`，字段名待批准）：

```ML
type candidate =
  {name : unit -> string, thm : thm lazy, prop : term, stature : stature,
   apart : {theory : string, order : int} option}   (*NONE: as today*)

type trigger_input =
  {ctxt, hyp_ts, concl_t, new_consts, rel_consts, accepted,
   facts : lazy_fact list}                          (*the facts MePo was given*)
```

- `apart = NONE` 与今天完全一样，已有的 trigger 只多写一个字段。
- 参考实现：类型层的试验代码 `concept_A_trigger_M2b_M3_2026-12-17/lmepo.ML` 与 `lmepo_M2b.diff`。

## 7. Python 一侧

- 包在 `contrib/concept` 里；session `Concept` 依赖 `Isabelle_RPC`（它只依赖 `Performant_Isabelle_ML`，不成环）。用 `Remote_Procedure_Calling.load` 装载。
- 一个自己的 LMDB 文件，只存用过的记录：规则名、`D s` 的文本（`Roundtrip_Syntax` 的 elaborated 写法）、最近使用时间、它要哪些 theory。容量 65536。
- 交换只在 trigger 入口，一个进程至多每分钟一次，限时 2 秒：送出新用过的，收回这个进程加载了所需 theory 的、最近用过的。attribute 里从不交换，所以批量构建不会碰 host。
- 从不自己启动 host。第一版只在设了 `RPC_Host` 时交换；没有 host、装不上、超时都忽略，ML 一侧照常工作。
- 节点之间的汇总靠 TAT 的集群计划（每个 Isabelle 连同一个 RPC host），那个计划还没有实现。

## 8. xwhere

- Withdrawn. The owner 2026-12-31: 「那就不做了」 (after 「xwhere 那个其实我想也许别做自动 concept premise 消除了，有点怪，不好控制对吗？」).
  xwhere stays the pure instantiation. A user who wants the copy writes `r[of_concept "C t"]`, or gives the concept fact to xOF.
  The design work and prototypes are in `concept_E_import/xwhere_fill_20261231/` (not committed). The draft below is kept as a record.

- 照 Minilang 现在的 `xwhere` 代入，结果留着规则的名字。
- 然后，结果里每条没有 schematic 变量（项的与类型的）的 concept 前提，用 `concept_fact` 不留条件地证；证出的照 xOF 的那一步填进去，证不出的留着，不出消息。
- 所以 `r[xwhere G = "int.group"]` 就是 `r[where G = "int.group", of_concept "group int.group"]`，使用也由那一步记。
- 同一个括号里后面再写按位置的 `xOF` 时，填掉的前提与改写后删掉的 `True` 前提会让位置错开。AoA 一侧的办法：先代入，再填 agent 给的 fact，最后才消去 concept 前提。这是 Minilang 区的事。

## 9. 起名与挂声明随之怎样改

- 挂声明：照旧，加上两条，只管带着 concept 前提的副本；看的是那种声明的工具匹配的部分（simp、iff 的左边，intro 的结论，elim、dest 的 major premise）：
  1. 各条 concept 前提里的每个 schematic 变量（项的与类型的）都在这一部分里出现，匹配之后定得下来；
  2. 这一部分里至少有一个 concept 类型的子项，看得出规则在讲一个结构。
  - `𝟭⇘?G⇙ ∈ ?H`、`?x ⊗⇘?G⇙ ?y ∈ ?H`（子群，前提 `group (group.sub ?G ?H)`）：挂。整数上的 `0 ∈ ?H`、`?x + ?y ∈ ?H`：不挂，第 2 条。
    `?H ≠ {}`：不挂，`?G` 定不下来。没有 concept 前提的副本（`int.group` 上的 `- (- ?x) = ?x`、multiset 的 lattice）不受影响。
  - concept 前提里没有 schematic 变量的副本（不带参数、带 `if` 的实例，如 `concept cnd ⟹ ?x + 0 = ?x`）不受这两条影响，照今天挂。
  - 代价：抽象的群上目标是 `𝟭⇘G⇙ ∈ S` 而 `S` 不是子群时，白搜一次前提（约 0.5 ms）；整数的子群上要写 `use_concept` 或 `foo[of_concept "…"]`。
  - 缓存与动态导入帮不到 simp、auto，所以不因它们再收紧。
- 起名，`use_concept K:` 与 import site 用同一条规则：只给本来就做出来的副本起名，不为起名多做一条。
  - 为判断要不要挂声明，本来就给每条带声明的规则做了副本；其中变了样的都起名，挂没挂上都算。标了 `[concept_export]` 的照旧。
    名字按 fact 给：一个 fact 有几条定理时，只要有一条够起名，它在那里做出来的副本一起起名，`foo(1)` 才不会指错。
    例：`unitsI [intro]` 在 `int.group` 上结论没变、只少了前提 `x ∈ UNIV`，不挂，但有名字。
  - 没挂声明、也没标记的 lemma 不做副本：写 `foo[xOF K]`、`foo[of_concept "…"]`，或由动态导入给出。
  - 作者：「我不反对。而且我觉得“只给本来就做出来的副本起名”可以扩展到一般的 concept instance 中，不只是 use_concept」。
  - 例外（作者同意）：因上面两条而一种声明都不挂的副本，在 import site 上也不起名，于是不存。`use_concept` 里结构是固定的项，没有这个问题。
  - 量过的一份材料：一个 ring 实例至多约 61 条有名字的副本；变了样的全做是约 340 条，每个展开的域的实例约多 1327 份。
- 动态导入的副本排得不比有名字的差（第 12 节第 1 项），所以不必为了 Sledgehammer 多起名。
- 不做"引用时才做"的名字（dynamic fact）：每次 `find_theorems` 都会把它们全做一遍，还要为每个 concept 另存一份名单。

## 10. 够不到的目标

1. 目标缺一个规则要读的值，规则又从没用过。
2. 值里有参数、λ 或模式，证明里又没有 concept fact 说出这个结构（参数那一种在类型层推广之后到得了）。
3. 目标里写着没标 `[simp]` 的字段的值：那里的副本等于一般形式，帮不上，要用那个字段的等式 `x.f`。
4. `fact_filter = mash`、`sledgehammer (facts)`：MePo 不跑。MaSh 也学不到这种名字；有名字的副本它认得（量过：学过之后五个目标里三个排进前三）。
5. pool 之外的规则；auto_sledgehammer 只用局部 fact 的几级里从没用过的规则。
6. 第二条及以后的 concept 前提；concept 前提说的不是变量的规则。
7. Sledgehammer 之外的：`simp`、`auto`、`find_theorems` 按值搜、`int.group.foo` 这样的短名字。要时写 `foo[of_concept "…"]` 或标 `[concept_export]`。

## 11. 代价

- 每次 Sledgehammer 调用（今天一次调用收 fact 与 MePo 共 0.6–1 秒）：
  - 挑约 4 ms，最多 14 ms（量过：1.53 万条 fact，其中 222 条有 concept 前提；真实规模没有量过）。目标与任何结构无关时只有查表。
  - 第一次遇到一个结构：证 `D t` 与打印约 1 ms，量到过一次冷启动 31.5 ms；估计陈述每对规则与结构 0.015 ms（量过，连次序的判断）。
  - MePo 加不加候选，时间量不出差别（量过，至多 208 对）。
  - 做副本每条约 0.3 ms（量过，0.18–0.54），至多 64 条。
- 重放一条引用了 `r[of_concept …]` 的证明，每处 0.8–1.9 ms（量过）。
- Sledgehammer 的结果随历史变，与 MaSh 一样；证明文本自足，重放不受影响。

## 12. 先量后定

用临时的 MePo 副本与现成的测试库量，不改任何发布的代码：

1. **名次与噪声**：量过，`concept_A_dynamic_rank_2026-12-17/item1/REPORT.md`。合成的小库，13 个目标，对照是每条副本都起名。
   - 9 个目标上，动态的副本不比有名字的差，多数好得多（第 1–3 名对第 14–17 名）。
   - 1 个目标被挤出上限；候选的频率一起计之后排第 5。
   - 3 个目标没挑中，因为目标里缺一个值（`0`）；门槛放宽到"可以缺一个"之后都进来了（第 5–43 名，对照第 14–237 名）。
     放宽的噪声：前 100 条里不多挤掉今天的 fact，300 条里多挤掉至多 60 来条。
   - 频率一起计与放宽门槛合起来再量（`REPORT_followup.md`）：只多救回两个目标上的各一条，另外三个目标上多收约 60 条不需要的。所以门槛不放宽。
   - 局限：一个结构上用过、又都能与目标合一的规则多过上限（默认 64）时，没用过的进不来，换次序也没用。遇到了再给没用过的留位置。
2. 带参数的实例、证明里的结构、抽象结构上的 view：到不到得了，prover 证不证得出，交出的与重放得到的是否同一条。
3. 真实规模（一个结构约 1300 条 lemma）的时间。
4. prover：一整套副本对"一般引理加连接事实"。量过，副本不差，连接事实不做。9 个目标 × 4 种条数 × 7 个 prover 共 252 格，今天的列表一格都证不出：
   - 副本 215 格，一般引理加连接事实 211 格；两者都放 215 格，与只放副本逐格相同；每条都起名的对照 245 格。
   - 起名多出的 30 格里，27 格是同一个目标，它缺一个不在目标里的值（`0`），是第 5 节的门槛挡的。
   - 两边都证出的格里，prover 用时中位 74 ms 对 121 ms，整次调用 351 ms 对 2368 ms。

## 13. 第一版不做

- Python 一侧（先做 trigger 与 MePo 的改动，再做"用过的"身份，最后做 Python）；
- 放宽的门槛；目标前提里的 concept fact 作来源；骨架上带条件的副本；
- "只做过的"自己再交出；Sledgehammer 里的钩子；连接事实；引用时才做的名字；
- MePo 的反向索引：候选每次至多两千来条，打分不贵；真正贵的是库里的 fact，那是 Sledgehammer 自己的事。

## 14. 待作者定

1. 名字与文案：接口的 `apart`、`theory`、`order`、`facts`，上限的选项名，README 的改动，Python 的包名与模块名；以及发布 `sledgehammer_fact_trigger`。实现好了一起报。

## 15. 没核实的

- 有 `UNIV` 的 carrier、条件、`rewrites`、参数时，估计的陈述与真副本是否相符；`of_concept` 在证明里的项上剩下的条件，在 trigger 里与重放时是否相同；
- Minilang 的调用者里有没有把上下文弄成不可见的（Isa-Mini、Isa-REPL、TAT 的代码里没有 `set_visible`）；
- `fastforce` 那一路静默以后除了消息还有没有别的变化；
- elaborated 文本在别的 theory 里读得回来；集群计划做到了哪一步。


## 16. 语义检索看得到副本

底稿：`concept_E_import/copy_reach_2026-12-17/`（brief、report_N、检索会话的回信 engine_session_reply.md）。检索引擎一侧由检索会话设计；它的计划都还没有实现。

作者：「我们的缓存能否跟 AoA 的 semantic search 引擎对接起来……让检索也能看到这些 imported thms / 于是我认为存储 thms 还是有必要的，因为可能要被 pattern matching」。

作者对下面的办法：「可以，请检索会话按 fold 的方向设计」。
- **按模式搜：fold 模式。** 模式里的一项若是某个结构的、会展开的字段的值，也把它读成那个字段。整数上的 `- (- ?x)` 因此也读成 `group.inv ?v (group.inv ?v ?x)`，
  经检索自己的索引找到 `group.inv_inv`。没有人用过的规则也找得到，不存任何东西。
  - 不选方向：一个符号同时是它自己和它可能是的每个字段（整数的 `+` 是 `+`、群的 `mult`、环的 `add`），每个位置各自核对，不枚举组合。
  - 结构换成变量，所以实例多了，意思并不多。
- **显示：** 这样找到的规则，连同它在那个结构上的副本一起印，副本只为印出来的几条现做（每条约 0.2 ms）。名字用 import site 上绑的名字，没有时用 `r[of_concept "D t"]`。
  - The search shows a copy as E's function gives it; there is no check before printing (the search plan 7.3, "No other check",
    signed by the owner with its section 3).
  - 合适的结构有几个时，证明里正在用的在先，至多两三个。
  为显示做的副本是临时记录；agent 引用了它，才算一次使用。
- **有名字的副本** 不作单独的候选，印在它的规则下面，也不交给 LLM 写解释。照检索现在的计划它们会被当成普通 fact。E 给一个"这个名字是哪条规则在哪个结构上的副本"的查询。
- **用文字搜：** 照今天，按规则自己的解释找到规则。副本要不要自己的向量，先量再说：规则的向量不能代替副本的（量过，一例相似度 0.737 降到 0.402），
  合成一段文字再算向量几乎不掉名次，每条一次 embedding 请求，不用 LLM。
- **以后可以加：** 把正式记录作为另一批候选交给检索（每次查询约多 2–15 ms，检索会话的估计）。只在 fold 漏得多时才值得：它只找得到用过的。
- thm 留在 Isabelle 进程里：匹配在 ML 里做，thm 出不了进程；存成文本的陈述既不能在 Python 里匹配，又会过时。

INDEX 第 8 节随之要改（检索会话起草，等它的设计定了）；作者 2026-11-22 的两条决定：
- 「赞同 "副本不进候选"」：仍成立。
- 「取消"为前 k 条做副本"」：改成只为"模式指出了结构"的结果做。当时的理由是不知道用哪个结构来实例化；现在结构由模式给出。只用文字搜、模式又没有指出结构时，仍不做。
- 那一节未签的代价（具体实例上的模式找不到规则）缩小到：值是 λ 或模式的、靠 `rewrites` 改写的。
  A rule with a second or later concept premise is not missed: it is found and shown at its first concept premise, the others
  left open (the search plan 12.3).

先量：从真副本上截模式，看有多少 fold 得回原来的规则（低于九成就加上"以后可以加"的那一条）；`+`、`0` 这样的常见符号带进多少无关的结果；
用实例的说法写的文字查询，规则排不排得进显示的 15 条。

## 17. MaSh

- 今天就学得到：`of_concept` 做出的副本带着规则的名字，MaSh 按名字认 fact，所以用了副本的证明算在规则头上。auto_sledgehammer 跑 Sledgehammer 的那一路默认开着学习。
- 缺的是回来的路：MaSh 以后推荐的是规则的一般形式，不是副本。
- 最简单的扩展约十几行：两个 filter 合并时，MePo 交出的副本若与 MaSh 推荐的规则同名，就取那条规则在 MaSh 里的位置。只动 `sledgehammer_fact_trigger` 已改过的那个文件。
- 放在第二步，动态副本做出来以后才量得了：学过一次用了副本的证明之后，副本在合并的表里排第几，与只靠"用过的在先"比；
  被 MaSh 抬高的规则一般形式有没有把需要的 fact 挤出去。不改不是没有代价：agent 的 Sledgehammer 那一路 MaSh 学着，抬高的却是对 prover 较少有用的那个形式。
- MaSh 只在规则已进了它的图时才记得下；建图要 Sledgehammer 的 timeout 不少于 10 秒。agent 实际设的 timeout 没有核实。
- 不做：给副本在 MaSh 里单独建条目；`fact_filter = mash` 时也跑 trigger。

## 18. 特异还是一般

- 不用它决定 import site 上做哪些副本、起哪些名字：
  - 常量少见与否随导入的库变，名字会时有时无，引用它的证明会坏；
  - 同一个实例的副本用的是同一批常量，分数差不多，它分得出实例，分不出 lemma；
  - 特异的副本，目标里的值自己就指出了结构，动态导入找得到；难找的是只含 `+`、`0` 的，起了名字也难找（量过一例：有名字的副本在 MaSh 里排 736 与 592）。
- 挂不挂声明已有稳定的版本：看不看得出属于哪个结构。
- 用在动态导入里：
  - MePo 给估计的陈述打分，用的就是这个量；
  - 涉及的结构多于 8 个时，先取由少见的值指出的；
  - 第 5 节的门槛要放宽时，只对由少见的值指出的结构放宽。
