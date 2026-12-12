# concept F 区：隐藏已有的 locale【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_A_DECLARATION.md` 第 10 节为准；本文件不再改，只留作来历、测试与测量的记录】

本文件是 F 区的计划，由会话 concept F 维护。
F 区做一件事：把 Isabelle 里已有的 locale 隐藏（hide）起来，把名字让给 concept；type class 照常能用。
状态：第二轮方案评审之后的修订稿（2026-12-11）。
本文件里的探针都在 `ai-artifacts/concept_F_probes/`，在 Main 上实测，不提交。

## 1. 要做的事

**作者的要求**（2026-11-22 11:09 UTC）：
「我们需要一个额外的 ML 命令与 configuration option 开关来禁用已有的 locales，hide 它们的存在，且令之后 typeclass 自动构建的 locales 也被隐藏。以此来为 concept 系统让路」。

两个入口：
- 一个 ML 函数：把当前 theory 里已有的全部 locale 隐藏起来。
- 一个 configuration option：打开之后，此后每条 `class` 命令替 type class 建出来的 locale，一建好就隐藏。
- 两者互不牵连：ML 函数只管调用时已有的 locale，option 只管此后 `class` 建的 locale。
- 不加 Isar 命令【已定，作者 2026-12-10 08:47 UTC「建议只给 ML 接口，不需要新的 Isar 命令」】。用户在 theory 里写 `setup \<open>Locale.hide_all\<close>` 调用 ML 函数；option 用现成的 `declare [[hide_class_locales]]` 打开。
- 在 theory 层打开的 option，import 这个 theory 的 theory 里也是开着的（Isabelle 的 configuration option 本来如此，探针 `Config_A.thy`、`Config_B.thy` 实测）。

不受影响的：
- type class 本身：`'a::order`、`class`、`instantiation`、`instance`、`subclass`、在 `class … begin … end` 体里写 `definition` 与 `lemma`（探针 `Hidden_Class_Reopen_Probe.thy` 实测，见第 2 节）。
- 在别处用一个 locale 得到的结果，即 interpretation 的结果，如 `add.left_neutral`、`sum.cong`、`add.monoid_axioms`。这些是库的主体，名字不隐藏。

**隐藏之后不能再声明新的 locale**【已定，作者 2026-12-10 10:42 UTC「且进一步，一旦隐藏作用后，最好 the locale Isar command 都无法用了」；
2026-12-11 05:43 UTC「是的，是禁止声明新 locale 的命令」「interpretation 也可以考虑禁，但留下来也好」】：
- 调用过 `Locale.hide_all` 的 theory 及它的后代里，声明新 locale 的命令报错：`locale`、`experiment`（声明一个无名 locale）、HOL-Statespace 的 `statespace`。
- 它们都经 `Expression.add_locale_cmd`（`experiment.ML:42`；`state_space.ML` 在两次内部的 `add_locale` 之后调它，失败时整条命令作废），报错就放在这个函数里。`class` 走 `Expression.add_locale`（`class_declaration.ML:337`），不受影响。
- 文案（一行，这几条命令共用）【已定，作者同一条消息给出】：`Locales are disabled and replaced by the concept command`
- 使用已有 locale 的命令照第 3 节保留，写全名可用：`interpretation`、`context … begin`、`lemma (in …)`、`interpret`、`sublocale`。
- 只看 `hide_all`，不看 option：option 只管 `class` 建的 locale。
  所以禁止与否看 theory data 里的布尔值"调用过 `hide_all`"（第 8 节），`add_locale_cmd` 只问它。不能从"被隐藏的 locale 的集合"推出来：option 也往这个集合里加；对一个没有 locale 的 theory 调 `hide_all`，集合是空的，却要禁止。

## 2. 隐藏什么

【已定，作者 2026-12-10 08:47 UTC「是的全部范围」】

下面把一个 locale `L` 留下的四类名字合称"`L` 的名字"。例子用 Main 里的 locale `Groups.monoid`、`Groups_Big.comm_monoid_set` 与 class `Orderings.ord`。
1. locale 自己的名字（locale 的名字空间里）：`Groups.monoid`。`context monoid begin`、`interpretation monoid …`、`lemma (in monoid)` 靠它。
2. 声明 locale 时定义的谓词常量和它们的定理：
   - 常量 `Groups.monoid`、`Groups.monoid_axioms`；class 的谓词叫 `class.C`，如 `Orderings.class.ord`。
   - 定理 `monoid_def`、`monoid_axioms_def`、`monoid.intro`、`monoid_axioms.intro`、`monoid.axioms`；class 另有 `C.intro_of_class`。
3. 在 `L` 的 target 里定义的常量，在哪个 theory 定义的都算：`Groups_Big.comm_monoid_set.F`、`Orderings.ord.max`、`List.ord.lexordp`（后者在 theory List 里定义）。abbreviation 也算。
4. 在 `L` 的 target 里存下的定理：`Groups.monoid.left_neutral`、`Orderings.ord.max_def`，定义附带的 `ord.max.cong`，`List.ord.lexordp.induct`。
   class 声明时它的 `assumes` 也存成这一类定理（如 class `twice` 的 `twice.ff`）：`add_locale` 自己开一个 target 存它们。

class 的两侧要分清：
- 在 class 的体里写一个 `definition`，Isabelle 定义两个常量。
  - locale 这一侧的带显式参数：`Orderings.ord.max`，印作 `ord.max`。这一个隐藏。
  - type class 这一侧的：`Orderings.ord_class.max`，印作 `max`。这一个不动。
- 定理也一样（探针 `Hidden_Class_Reopen_Probe.thy` 里的 class `twice`）：体里证的 `g_le` 存成两条，locale 这一侧的 `twice.g_le` 隐藏，type class 这一侧的 `twice_class.g_le`（写作 `g_le`）不动。
- type class 的名字空间（`'a::order` 里的 `order`）不动。

Main 里的数量（探针 `Locale_Inventory_Probe.thy`）：
- 243 个 locale：194 个是 `class` 建的，49 个是用 `locale` 命令写的。
- 第 3、4 类按"名字形如 `T.L.x`"粗算：常量 160 个，定理约 4000 条；Main 共有常量约 3300 个、定理约 25000 条。

**类型也算**【已定，作者 2026-12-10 10:42 UTC「算」】：
- 在 `L` 的 target 里声明的类型（如 `typedecl`，它用 target 的 naming 起名，`typedecl.ML:68-69`）也算 `L` 的名字。
- 第 4 节的判断对所有名字空间一样，扫描时多扫类型的名字空间即可，不添机制。Main 里没有找到这样的类型。

**locale 的参数不是常量**：`fixes` 声明的参数（如 `Groups.monoid` 的 `f`、`z`）没有全局常量，定理里它们是变量（`Groups.monoid ?f ?z ⟹ …`），所以无论隐藏与否都没有 `Groups.monoid.f` 这个名字。
在 locale 的 target 里定义的常量（第 3 类）才有全名，隐藏之后照第 3 节用全名读得到。

## 3. 隐藏到什么程度：只留带 theory 名的全名，并且检索不到

【已定，作者 2026-12-10 09:26 UTC「赞同只留带 theory 名的全名。对，monoid.left_neutral 不能写」；
起点是作者 08:47 UTC 的提议「藏的话我建议是 `hide_const (open)` 这样用户如果真的需要还是可以通过 the fully quantified theory name 来访问的」】

隐藏之后，每个名字只能用带 theory 名的全名写出：
- 能写：`Groups.monoid`、`Groups.monoid.left_neutral`、`Orderings.ord.max`，locale `Groups.monoid`。
- 不能写：`monoid`、`monoid.left_neutral`、`left_neutral`、`ord.max`、`comm_monoid_set.F`。
- 印出来也是全名：库里的 `append.monoid_axioms` 印作 `Groups.monoid (@) []`，定理名印作 `Groups.monoid.left_neutral`。

为什么不用 stock 的 `(open)`（探针 `Open_Hide_Probe.thy`）：
- `(open)` 只去掉最短的名字。`monoid.left_neutral`、`comm_monoid_set.F`、`ord.max` 照样读得出，`Groups.monoid.left_neutral` 也印成 `monoid.left_neutral`。
- 带 locale 名的写法与 concept 撞：concept `monoid` 自己的定理也写作 `monoid.xxx`。
  concept monoid 也有一条 `left_neutral` 时，`monoid.left_neutral` 同时指两条定理，Isabelle 不出声地取其一；concept 没有这一条时，它读成 locale 的定理，也不出声。

**隐藏一个名字**是一个函数，做三步，凡是要隐藏的地方都调用它：
1. 全藏：`Sign.hide_const true`、`Global_Theory.hide_fact true`、`Sign.hide_type true`；locale 的名字空间用 `Name_Space.hide_table true`。
2. 给它起一个别名，别名就是它的全名本身，每一段 qualifier 都是 mandatory：`Sign.const_alias`、`Global_Theory.alias_fact`、`Sign.type_alias`、`Name_Space.alias_table`，在 `Sign.root_path` 下做。
   - 第 1、2 步用 stock 已有的函数（探针 `Full_Name_Only_Probe.thy` 实测只剩全名能读）。
   - 第 1 步也删掉此前起的别名，所以两步总是一起做；对同一个名字再做一次，结果不变（探针 `Rehide_Cost_Probe.thy`）。
3. 在 feature `search_visibility`（第 6 节）里把它设为两侧都 invisible。

后果【已定，作者 2026-12-10 08:47 UTC「不，不能用了，否则会跟 concept 机制冲突」，09:26 UTC「赞同第 3 点」】：
- `context order begin`、`lemma (in order)`、`interpretation monoid …` 不再找到这个 locale：concept 的钩子 `Named_Target.Other_Target` 先认名字，认不得时报 stock 的 `Undefined locale`。
- 写全名仍然可以：`context Orderings.order begin` 打开 class，`interpretation Groups.monoid …` 照 stock 做。这是作者说的"真的需要时"。
- concept 的谓词不再印成带 theory 名的长名：`Groups.monoid` 的短名去掉之后，concept `monoid` 的谓词印作 `monoid G`（探针 `Hide_Effect_Probe.thy`）。A 区文件 2.6 节"先接受"的那条后果随之消失。

## 4. 怎样知道一个名字是哪个 locale 的

**不能按名字的样子认**。名字形如 `T.L.x` 的，不一定是 locale `L` 的：
- theory Finite_Set 里有 class `finite`，也有 inductive 定义的常量 `Finite_Set.finite`，它的定理叫 `Finite_Set.finite.induct`、`finite.intros`。
- theory Typerep 里有 class `typerep`，也有 datatype `typerep`，它的构造子叫 `Typerep.typerep.Typerep`。
- 两个 theory 各有一个叫 `monoid` 的 locale（如 HOL 的 `Groups.monoid` 与 HOL-Algebra 的 `Group.monoid`），在第三个 theory 里各开一次 target，定理都叫 `T.monoid.x`。
- 第 2 类的名字也不都在 `T.L.` 下：`Groups.monoid_def`、`Groups.monoid_axioms`。

所以在名字产生的时候记下它属于哪个 locale。用的是名字空间条目（`Name_Space` 的 entry）本来就带的两样东西：`serial`（声明时取的全局序号）与 `theory_long_name`（在哪个 theory 声明的），`name_space.ML:588-601`。

**记录**：每条记录有 locale 名、theory 的 long name、一段 serial 区间，以及一个可以没有的路径。
- 一个名字（常量、定理、类型、locale 名）属于 locale `L`，当且仅当有一条 `L` 的记录，使它的条目：
  - serial 落在记录的区间里，
  - `theory_long_name` 等于记录的 theory，
  - 记录有路径时，全名以路径加 `.` 开头。
- 记录在三处产生：
  - (a) `Expression.add_locale`：从定义谓词（`define_preds`）之前到登记 locale（`Locale.register_locale`）之后取一段区间，不带路径。这段时间里这个 theory 新声明的条目只有第 1、2 类名字。
  - (b) `Class_Declaration`：在存 `intro_of_class`（`Global_Theory.store_thm`）的前后取一段区间，不带路径。它不包含前面的 `adjungate_axclass` 与 `Class.register`，那两步声明的是 type class 这一侧的名字。
  - (c) `Named_Target`：打开一个 `Locale` 或 `Class` target 时取一个 serial，关闭时（`Local_Theory.init` 的 `conclude`）再取一个；路径是这个 target 的 background naming 的路径（如 `List.ord`）。
- 为什么 (c) 准：
  - target 打开期间，这个 theory 停在 target 里，这期间在这个 theory 里声明的全局名字都是经 target 产生的；`theory_long_name` 把同时在跑的别的 theory 排除在外，base name 相同的两个 theory 也分得开。
  - 同一个区间里 type class 这一侧的名字（`T.ord_class.max`、`Class.const` 定义的常量）路径是 `T.ord_class`，对不上，不算。
  - 它覆盖经 target 产生名字的所有代码：`notes`、`define`（连同 foundation interpretation 产生的 `c.cong`）、`abbrev`，以及在 target 里跑的 `function`、`inductive`、`primrec` 等包。
- 记录不扫描任何东西。每个 target 关闭时记一条，`lemma (in L)` 也算一次 target；Main 里的记录数以千计。
- 记录按 theory 的 long name 建索引，每个 theory 的记录按 serial 排序。判断一个条目只要：取它的条目，按 `theory_long_name` 查一次表，在这个 theory 的记录里找区间，再比一次路径。每个条目的代价与记录的总数无关。

**算出一组 locale 的名字**：扫一遍常量、定理、类型的名字空间，对每个条目做上面的判断。
在 Main 上（约 28700 个条目）实测每扫一遍约 16 至 25 ms（探针 `Membership_Cost_Probe.thy`，用人造的记录：每个 theory 40 段区间，在区间里逐个找）。
只在第 5 节的几个时刻扫，平常不扫。

## 5. 什么时候隐藏

**不变式**：在每个 theory 里，每个被隐藏的 locale 的每个名字都隐藏了（第 3 节的三步）。下面每一处都保持它。

第 1、2、4 条是对一组 locale 调用同一个函数：把它们记为被隐藏的，扫一遍名字空间算出它们的名字，逐个隐藏；各处只是这一组不同。第 3 条只隐藏一个 target 的记录所含的名字，用的是同一个"隐藏一个名字"的函数（第 3 节）。
1. `Locale.hide_all thy`：这一组是 `thy` 里已有的全部 locale；另把"调用过 `hide_all`"设为真（第 1 节）。
2. option `hide_class_locales` 开着时：`class` 命令（`Class_Declaration.gen_class`）调用 `Locale.hide`，这一组只有新 class 的 locale。
   - 位置：存完 `intro_of_class` 之后、打开 class 的体（`Named_Target.init`）之前。
   - 这时 `add_locale` 自己开过的 target 已经关了，`assumes` 存成的定理（如 `twice.ff`）已有记录，同一次扫描就隐藏了它们。
3. 被隐藏的 locale 后来又有了新名字：在它的 target 关闭时，扫一次，隐藏这个 target 的记录所含的名字。
   - 例：option 开着时 `class C … begin definition h … end`，或写全名 `context Orderings.order begin … end`。
   - 在 target 关闭之前，它里面新产生的名字仍然能写【作者 2026-12-12 09:16 UTC 在会话 B3 签收（那里第 5 组代价的第 9 条）】。
   - 为什么不在 target 打开时就让它的 background naming 全部 mandatory，从而一开始就没有短名：这只管得住普通的操作，管不住另换 naming 产生的名字（`Typedef.interpretation` 换成 `root_path` 加非 mandatory 的路径，`typedef.ML:89-95`）与 binding 自带非 mandatory qualifier 的名字（inductive 的 intro 规则，`inductive.ML:1034`、`1057`），关闭时仍要补一步；只留关闭时这一步，机制只有一个。
4. theory 合并之后补隐藏。
   - 原因：Isabelle 合并两个 theory 的名字空间时取并集，一边隐藏了、另一边没隐藏的名字，合并后又露出来（探针 `Merge_A.thy` 至 `Merge_D.thy` 实测）。
   - theory data 里有"要补隐藏的 locale 的集合"。本区 theory data 的 merge 函数（Isabelle 对 parent 两两合并）返回：两边这个集合的并，再并上两边"被隐藏的 locale 的集合"的对称差。两两合并下来，它就是"在某个 parent 里被隐藏、不是在每个 parent 里都被隐藏"的 locale。
   - 用 `Theory.at_begin` 登记一个函数（Pure 自己用它补全 type class 的关系，`thm.ML:2756-2759`）：
     - 这个集合是空的：返回 `NONE`。
     - 不空：用合并后的记录算出这些 locale 的名字，逐个隐藏，清空这个集合，返回 `SOME`。下一轮它返回 `NONE`，所以一定结束（`Theory.at_begin` 的函数会被反复调用，直到都返回 `NONE`）。
   - 它覆盖从没隐藏过的 parent 带来的名字。例：`theory U imports T "HOL-Library.Multiset"`，`T` 里调过 `hide_all`；Multiset 在 `context linorder begin` 里定义的 `Multiset.linorder.sorted_list_of_multiset` 在两个 parent 里都没隐藏，合并后用合并的记录算得出它，于是隐藏。
   - 为什么对：在每个 parent 里都被隐藏的 locale，按不变式在每个 parent 里它的名字都隐藏了，并集也是隐藏的，不用补。只有一个 parent 的 theory 不合并。
   - 什么时候发生：每个 parent 对"被隐藏的 locale"意见不一的 theory 都有这一步。典型的是 import 了隐藏过的 theory、又 import 了一个它之外的库 theory 的每个用户 theory（如上例的 `U`；`V imports U "HOL-Library.FSet"` 也是，FSet 的名字空间里有读得到的短名）。
     option 开着时，两个各自声明了 class 的兄弟 theory 相遇，这一组只是两边新 class 的 locale。
   - 代价（待作者签收：等 `search_visibility` 做成、第 3 步量得出来，量了再报）：这一组是全部被隐藏的 locale 时，扫一遍名字空间（约 16 至 25 ms）再隐藏全部名字；在 Main 上对约 4200 个名字做第 1、2 步约 0.06 至 0.08 秒（探针 `Rehide_Cost_Probe.thy`）；第 3 步要等 `search_visibility`，没测。

隐藏是单向的：不提供恢复【作者 2026-12-12 09:16 UTC 在会话 B3 签收（同上第 9 条）】。

## 6. 检索工具不给出被隐藏的名字

【已定，作者 2026-12-10 08:47 UTC「对，而且 Semantic search engine 那边也要同样」，09:26 UTC「我建议直接隐藏了吧。至少对于 语义检索（contrib/Semantic_Embedding）我认为是要完全隐藏的」】

**作者这两句的读法**（concept F 提的读法，作者 2026-12-10 10:42 UTC 答「对」）：
- "直接隐藏"：各检索工具不给出被隐藏的名字。
- "完全隐藏"：语义检索还不给出命题里提到被隐藏常量的定理，也不给出 locale 本身。
- 后果：语义检索不再给出 `sum_def`（`sum = comm_monoid_set.F (+) 0`）、`add.monoid_axioms`（`Groups.monoid (+) 0`）这样的定理；`find_theorems` 与 Sledgehammer 仍给出它们，因为它们是 interpretation 的结果，名字不隐藏。
- 后果【作者 2026-12-11 07:57 UTC 接受：「接受在建在被隐藏的 locale 上的上下文里，语义检索不再给出局部定理"来自某个模板定理"的那条说明」】：
  在建在被隐藏的 locale 上的上下文里（如在 `comm_monoid_add` 上新声明的 class 的体里，或 `context Orderings.order begin` 里），语义检索仍列出继承来的局部定理，但不再给出"它是某个 locale 的模板定理的实例"那条说明。
  这种局部定理自己没有存下的解释，那条说明是它唯一的文字；没有了它，只列出名字（`SEARCH_VISIBILITY_PLAN.md` 第 7 节）。
- 后果【作者同一条消息接受：「接受语义检索不改写文字。看得见的实体，它存下的解释和源文本里，仍可能提到被隐藏的名字」】：
  语义检索不给出被隐藏的实体与提到它们的说明，但不改写文字。看得见的实体存下的解释、声明它的那段源文本，仍可能提到被隐藏的名字（如 `sum` 怎样由 `comm_monoid_set.F` 定义）。

**用一个管检索可见性的 feature：`search_visibility`**【已定，作者 2026-12-11 05:43 UTC：「我比较建议走新机制。且此新机制可能需要作为一个 feature，去一并管理是否可以被 find theorems 找到（最好是接口可分别配置是否被两者找到），然后让 Semantic Embedding 去调用此库（走 ML Compiling trick 来探测新库是否被加载了，来 access the new interfaces）」】：
- 它是一个单独的 patch feature，叫 `search_visibility`，放在 concept 正下方：它的 base 是 concept 原来的 base（现在是 `extended_cong`），concept 的 base 改为它【已定，作者 2026-12-11 07:06 UTC「单开 feature，叫 search_visibility，放在 concept 正下方」】。
  它的设计在 `ai-artifacts/SEARCH_VISIBILITY_PLAN.md`，以它为准。
- 两侧是 find_theorems 一侧（Isabelle 自己的检索）与语义检索一侧（`contrib/Semantic_Embedding`）；一个名字在某一侧 invisible，就是那一侧的检索找不到它。各侧包括哪些工具、语义检索怎样探测它，见那份计划的第 1、4、5 节。
- 本区用它：第 3 节第 3 步把被隐藏的 locale 的每个名字设为两侧都 invisible。
- 分工：本区只把被隐藏的 locale 的名字（第 2 节的四类）设为 invisible；提到它们的定理也不给出，是语义检索那一侧的事（那份计划第 5 节），那里 invisible 的常量胜过其他一切判断。

不把 stock 用 `(open)` 隐藏的名字当作被隐藏的：
- 库里用 `(open)` 的是要求写 qualifier 的普通常量，如 `List.product`、`List.coset`、`Set.member`、`Map.empty`、`Finite_Set.fold`（`List.thy:188`、`823`，`Set.thy:2041`，`Map.thy:1018`，`Finite_Set.thy:2971`），检索照常要给出它们。

## 7. 其他命令

要改的：
- `print_locales` 不列被隐藏的 locale，`print_locales!` 列出全部：`Locale.pretty_locales` 用本区"被隐藏的 locale 的集合"滤。
- `locale_deps`：`Locale.pretty_locale_deps` 给每个点列出它的 parent，`locale_deps` 的画图函数按名字找 parent，找不到就出错（`graph_display.ML:65-77`）。
  改法：先定下要画的 locale（不画被隐藏的），每个点的 parent 只留在这个集合里的。
  后果：建在被隐藏的 locale 上、自己没被隐藏的 locale 画成没有 parent 的点【作者 2026-12-12 09:16 UTC 在会话 B3 签收（那里第 5 组代价的第 10 条）】。例：option 关着时声明的 `class C = order + …`，它的 locale 没被隐藏，parent `order` 被隐藏了。

不变的：
- `print_locale Groups.monoid`、`print_interps Groups.monoid` 写全名照常。
- 找不到 locale 时都是 stock 的报错。新的用户可见文案只有第 1 节 `locale` 等命令那一句。
- 不用 concealed，所以 completion、`print_theorems`、`thm_deps` 照 stock。

## 8. ML 接口与 theory data

在 `Locale` 里（`src/Pure/Isar/locale.ML`），名字待评审：

```
val hide_all: theory -> theory
val hide: string -> theory -> theory            (*one locale, by its full name*)
val hide_class_locales: bool Config.T           (*"hide_class_locales", default false*)
```

- 不提供"某个名字是否被隐藏"的判断：检索工具问 `search_visibility`。
- 第 4 节记录用的函数（取 serial、记一条）给 `Expression`、`Class_Declaration`、`Named_Target` 用，不对外。
- 第 1 节的报错：`Locale` 给 `Expression.add_locale_cmd` 一个函数，"调用过 `hide_all`"为真时报那一句。文案与那个布尔值放在一起（`locale.ML`）。

theory data：
- 每个 locale 的记录（第 4 节），按 theory 的 long name 建索引。合并取并集。
- 被隐藏的 locale 的集合。合并取并集。
- 布尔值"调用过 `hide_all`"（第 1 节）。合并取 `orelse`。
- 要补隐藏的 locale 的集合（第 5 节第 4 条）。合并见那里。
- 不存被隐藏的名字：一个名字是否属于被隐藏的 locale，只由记录算出，只有这一个来源。

## 9. 代码位置

concept 的私有树 `contrib/concept/worktrees/Isabelle2026-concept`【已定，作者 2026-12-10 08:47 UTC「放进 concept 的私有树」】：
- `src/Pure/Isar/locale.ML`：theory data、隐藏、`Theory.at_begin` 的函数、option、`pretty_locales`、`pretty_locale_deps`。
- `src/Pure/Isar/named_target.ML`：`Locale`、`Class` target 打开与关闭时记录。
- `src/Pure/Isar/expression.ML`：`add_locale` 记录；`add_locale_cmd` 调 `Locale` 给的那个函数（第 8 节），只看"调用过 `hide_all`"。
- `src/Pure/Isar/class_declaration.ML`：`intro_of_class` 的记录；option 开着时调用 `Locale.hide`。

本区依赖 feature `search_visibility`（第 6 节），它是 concept 的 base。检索工具与 Semantic_Embedding 的改动都归它，不在本区。

`named_target.ML` 也被 concept 的 A 区改过（`Other_Target`）。动它之前先告诉在这棵树上工作的 concept 会话。

## 10. 测试

测试 theory 放在 `ai-artifacts/concept_F_tests/`，不提交；在私有树上构建，构建前问作者。每条断言做变异检查。
1. `hide_all` 之后：`monoid` 不再读成 locale 的谓词，`Groups.monoid` 能读、印作全名；`monoid.left_neutral` 读不到，`Groups.monoid.left_neutral` 能读。
2. 不误伤：`finite.induct`（inductive 的 `finite`）、`Typerep.typerep.Typerep`（datatype 的构造子）、`max`、`add.left_neutral` 照常读得出。
3. `context order begin` 不打开 class；`context Orderings.order begin` 打开。
4. option 开着时新声明一个 class：
   - `assumes` 存成的定理（如 `twice.ff`）、`twice.intro_of_class`、体里与之后写全名的 `context` 里定义的名字，短名都读不到，全名读得到；
   - `instantiation`、`subclass`、class 的 lemma 照常。
5. 合并：
   - `theory U imports T "HOL-Library.Multiset"`（`T` 调过 `hide_all`）：`U` 开得起来（`Theory.at_begin` 的函数会结束）；`linorder.sorted_list_of_multiset_empty` 读不到，`Multiset.linorder.sorted_list_of_multiset_empty` 读得到，且两侧都 invisible。
   - import 两个都调过 `hide_all` 的分支：名字仍是隐藏的；在 merge 函数的结果上直接断言"要补隐藏的集合"是空的（theory 开头之后它总是空的，所以不在开头之后测）。
   - option 开着时，import 两个各自声明了一个 class 的兄弟 theory：两边新 class 的 locale 的名字都隐藏了。
6. 工具：
   - `find_theorems` 与 Sledgehammer 的候选定理（`Sledgehammer_Fact.all_facts`）里没有被隐藏的 locale 的定理；`find_consts` 不给出被隐藏的常量。
   - 仍然给出：`add.left_neutral`、`sum.cong`、`sum.comm_monoid_set_axioms`、`add.monoid_axioms`。这一条防止有人在这些工具里加上"提到被隐藏常量就跳过"。
7. 第 7 节：`hide_all` 之后，option 关着时声明一个建在 `order` 上的 class `C`；`print_locales` 不列被隐藏的、`print_locales!` 列出；`locale_deps` 不出错，`C` 画成没有 parent 的点。
8. 第 1 节：
   - `hide_all` 之后 `locale`、`experiment` 报 `Locales are disabled and replaced by the concept command`；`class` 照常；写全名的 `interpretation` 照常。
   - 只开了 option、没调过 `hide_all`、声明过一个 class：`locale`、`experiment` 照常。
   - 对一个没有 locale 的 theory 调 `hide_all`：`locale` 报错。
9. 语义检索（等 `search_visibility` 与 Semantic_Embedding 的改动做完）：在 Main 的缓存已建好的 theory 上调 `hide_all`，然后建 `make_entity_callbacks`：
   - 给不出：被隐藏的 locale、常量、定理，命题里提到被隐藏常量的定理；
   - 还给出：`add.left_neutral`、`sum.cong`；
   - 另测一条只提到参数、不提到谓词的被隐藏的定理（如没有 `assumes` 的 class 里证的 lemma），它要靠自己 invisible 滤掉，不靠"提到被隐藏常量"；
   - 在 `comm_monoid_add` 上新声明的 class 的体里：没有一条 link 的文字提到 `Groups.monoid` 或 `Groups.monoid.left_neutral`；局部定理 `add.left_neutral` 仍列出。

## 11. 已知的限制

下面前两条还没给作者看过、没签收（第 3 条已签，第 5 节第 3 条；第 4 条的两处后果作者 2026-12-11 07:57 UTC 已接受）。

- locale 里的定义在 theory 的 axiom 表里另有一条（`Thm.add_def`），不隐藏；Isar 里不能按名字引用 axiom。
- 不经 `add_locale`、`class` 命令、也不在 `L` 的 target 里为 `L` 产生的名字，不记录。HOL 里没有找到这样的代码。
- 被隐藏的 locale 的 target 里新产生的名字，到这个 target 关闭时才隐藏（第 5 节第 3 条）。
- 语义检索一侧不改写文字（第 6 节的后果）；详见 `SEARCH_VISIBILITY_PLAN.md` 第 7 节。

## 12. 别的计划文件要随之改的

本区不改别区的文件；方案定下后通知各区的会话：
- A 区 `CONCEPT_A_DECLARATION_PLAN.md` 2.6 节"同名的 locale"：
  "concept 没有而 locale 有的带前缀的名字（`monoid.intro`、`monoid.left_neutral`）在 theory 层仍读成 locale 的定理"与"谓词印成长名，先接受"两条，在调用 `Locale.hide_all` 的 theory 里不再成立；
  "隐藏 locale 的新功能归作者 fork 出的会话做"一句改为指向本文件。
- D 区：库里的 locale 写全名才找得到，这一点不变；全名之外的写法（`monoid.x`）不再能读到 locale 的定理。
