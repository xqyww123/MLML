# concept 设计计划，E 区专题：证明里的导入的两项时间优化【已冻结（2026-12-12）：以 `CONCEPT_DESIGN_E_IMPORT.md` 为准；本文件不再改，只留作来历、测试与测量的记录】

本文件是 E 区的专题计划，由会话 concept E 写、由它维护，2026-12-06 新写。
作者 2026-12-06 11:10:21 UTC：「但现在你先别开工，你可以先写一个专项计划文件，走方案评审」。

- 它讲导入（`CONCEPT_E_IMPORT_PLAN.md` 5.3）在证明里的两项时间上的优化：**只在需要时才拆 fact**（作者已定做这一项），与**缓存**，即重用证明里做过的副本（作者已定本轮开发不做，方案留着）。
  导入本身的设计以那份文件为准，本文件不重复。
- 只在需要时才拆 fact 加快证明里的 `use_concept`、`r[of_concept "P"]` 与 xOF；缓存只加快 `use_concept`（1.2）。导入处、搜索、`concept_instance`、别处的拆 fact 都不变。
- 作者把"先做好存着、用时再取"这一类优化叫"预存"。他最初设想的形式在第 2 节（不做）；本文件的缓存是比它窄的一种。
- 每条标 **【已定】**（作者已批）或 **【提案】**（concept E 提出、作者尚未表态）。"作者"指项目所有者。词义以 `CONCEPT_PLAN_INDEX.md` 第 0 节的术语表为准。
- 本文件只写现行设计、没有定的问题与作者的决定。经过记在工作记录 `concept_plan_split_worklog_2026-11-19.md`。
- 文中凡说代码里的事实，都标明是"跑出来的"（探针与输出的位置）还是"读代码得来的"（谁读的）。
  研究小组指 2026-12-06 的九个 Opus agent（四个提示词相同的设计者、四个找反例的、一个汇总），它们只读代码、没有运行；
  任务书与全部结果在 `concept_E_probes/prestore_team_2026-12-06/`（`brief.md`、`result.json`），我的对照实验在同一目录的 `experiments.md`。
  方案评审指同日对本文件的评审，结果在同一目录的 `plan_review_result.json`；复审指同日对改写后的本文件的聚焦复审，结果在 `plan_rereview_result.json`；
  核对指复审之后两个 agent 对改过的几处的核对，结果在 `plan_check_lazy.md`（只在需要时才拆 fact）与 `plan_check_cache.md`（缓存）。
- 代码位置写作"文件:行"，指原型 `ai-artifacts/concept_E_import/import/concept_import.ML` 与它的底座 `ai-artifacts/concept_E_import/base/`（`contrib/concept` 的 `a15ae59`）在 2026-12-06 做第 4 节之前的样子。
  做第 4 节时原型的底座换到了 `5c7f952`（第 8 节），做之前的原型留在同目录的 `concept_import.ML.before_lazy_destruct`，旧底座留在 `concept_E_import/base_a15ae59/`。


## 0. 作者的决定

都是 2026-12-06（UTC）。
- 【已定，09:31:02】「我认为预存如果能安全的话会是很好的功能，请积极研究」。
- 【已定，11:09:57】先做能确保安全的：「那我赞同先做能确保安全的情况下，尽可能优化的」。
  他在同一句里问这是不是 concept E 提的那种窄的形式；concept E 答是 1.2 的做法，他 12:32:16 确认（「1. 确认」）。
- 【已定，11:09:57】比较时两个数都报：「但关于比较的话，两个数据都报给我」。
  两个数是：整条 `use_concept` 命令快多少；只算做副本的那一步快多少（5.8）。
- 【已定，11:10:21】先写本文件、走方案评审（文件头的原话）。
- 【已定，12:32:16】「那缓存先不做，但方案要留下来且依旧要经过评审，只做"只在需要时才拆 fact"」。
- 【已定，12:32:16】方案评审提的改法他同意（「2. 同意」）。其中"`concept_extraction_trace` 开着就不用"一条，被 13:28:09 的决定取代。
- 【已定，12:32:16，「按你建议来」】十倍那条线不再自动生效：量出来两个数都报给他，由他定缓存加不加进正式代码。
  那条线是 2026-12-02 concept E 提、他批的："预存比现做快到十倍以上才加"（他的原话「按你建议来，但一定要记得测量」，转录 2026-12-02T05:16:16 UTC）。
- 【已定，12:32:16，「按你建议来」】缓存的依赖里加登记过的 datatype 的个数，管之后对旧常量做 `free_constructors` 的情形（5.2）。
- 【已定，12:56:17】「"只在需要时才拆 fact" 现在就做（等你 compact 后，且如果评审通过了的话），可以现在就向 A1 要那约 5 行」。观察点（3.3）已向 concept A1 提（第 8 节）。
- 【已定，13:28:09】trace 选项之下打印的东西不算在"与现在相同"里：「赞同你的建议，赞同略放宽要求」。
  保证的是用户得到的定理、声明、名字，以及 trace 选项之外的所有消息与现在相同；trace 选项之下打印的是实际做了的工作（第 1 节末）。
  所以不再有"某些 trace 选项开着就不用这两项"的选项清单。
- 【已定，13:37:33】「同意，缓存不服务 of_concept 和 xOF」（1.2）。
- 【已定，13:37:33】复审提的其余改法由 concept E 定：「不需要跟我讨论的我就交给你了」。又：「开工前需要 compact」。
  所以只在需要时才拆 fact 在改过的几处核对通过（文件头）、concept E compact 之后开工。核对判照改后通过，改法已照做。
- 【已定，14:15:34】拆 fact 以异常结束时与现在不同，接受：「接受」（第 1 节末、4.2 第 6 条）。又，14:15:42：「但开工前必须先 compact」。
- 【已定，2026-12-07 07:49:37 UTC】缓存本轮开发不做：「最近一个月都不会做的，本轮开发不做」。方案留在本文件里；向 concept A1 要缓存用的那个函数也就不要（第 9 节）。


## 1. 两项各是什么

### 1.1 只在需要时才拆 fact【已定：做这一项】

- 现在证明里每次导入都先把交来的 concept fact 拆开（assumption destruction），供改写时的搜索用。只有改写时启动搜索的规则才用得上这一步。
- 这一项：合条件的调用先不拆。做副本时一旦有一条规则的改写要启动搜索，才拆，并从那条规则起照现在的办法做。没有规则要搜索的调用，拆 fact 整步省掉。
- 它不存任何东西。所以每次调用（包括第一次）都可能受益，也没有"存的东西过时"的问题。

### 1.2 缓存：重用证明里做过的副本【已定：本轮开发不做；方案留着】

- 证明里一次 `use_concept` 做出的副本留着。以后的调用，只要它的 concept fact 是同一个命题、只差自由变量的名字，就直接重用，不再做。
- 重不重用是逐组定的。一组是一个 concept 加一个结构项（E 区计划 5.3）；一次调用要用到查找链上各 concept 的组，**组的 fact** 指这次调用里这一组的 concept fact：
  调用自己的那一组的 fact 就是交来的 fact，查找链上其余各组的由它推出（`by_steps`）。
  交来的 fact 只差名字时，各组的 fact 也只差同一个改名，所以上面的条件是充分的。
- `r[of_concept "P"]` 与 xOF 不用缓存【已定，作者 13:37:33】，两个理由：
  - 在那里几乎省不下时间：缓存只替得掉做副本那一步，查导入处存着的副本那一步（约 280 微秒）还在（5.8）。
    这一条 2026-12-07 已不成立：那一步改快了，找到存着的副本 17.8 微秒、找不到而现做 126.5 微秒（5.8），重用能省下现做的大半。决定照旧，靠的是下一条理由；已报作者。
  - 要认出"同一条规则"，Isabelle 给有名字的定理的身份 `Thm.derivation_id` 要等这条定理和它依赖的、还没证完的定理都证完，证明失败时还把那个错误抛出来
    （`thm.ML:1186-1187、826-837`，`proofterm.ML:268-283`）；在 PIDE 与并行构建里顶层证明在后台跑，现在的 `copy_at` 不等。【读代码得来的，复审；concept E 核过】
- 存的地方是全局的，不属于某个证明：前一个 lemma 的证明里做的副本，后面的 lemma 的证明里可以重用，只要两次调用之间依赖（5.2）没有变。
- 例：一个 lemma 的证明里写过 `use_concept "group (G.sub H)"`，下一个 lemma 里写 `use_concept "group (A.sub B)"`：第二次不再把 group 的每条规则在 `A.sub B` 上重做，
  而是取第一次留下的副本，把里面的 `G`、`H` 换成 `A`、`B`。再次写 `use_concept "monoid (capped 5)"` 也是重用。
- 不重用的例：`capped 7` 上做过的副本不给 `capped 5` 用。值不同，就现做。
- 留着的只是"副本"这一步的结果。副本该不该声明（"判据"）、声明的先后、删除、起名、一组只经一条路径取（"不重复做"），全都照旧，每次调用照现在的代码重新算。
- 导入处（全局实例、视图、打开过的体内实例）不变：它们在 theory 里做副本、声明，走现在的路。

两项省的都只是时间：用户得到的定理、声明、名字，以及 trace 选项之外的所有消息，与不做时逐条相同（4.2、5.7）。
例外只有一个：拆 fact 因 ML 代码的 bug 抛出异常时，现在整次调用失败，只在需要时才拆 fact 之后没有规则要搜索的调用不拆、照常成功（4.2 第 6 条）【已定，作者 14:15:34】。
trace 选项（如 `simp_trace`、`simp_trace_new`、`unify_trace_failure`、`concept_extraction_trace`）之下打印的，是实际做了的工作：被跳过的步骤不打印，被多做一遍的打印两遍【已定，作者 13:28:09】。


## 2. 为什么不做"带变量存着、用时代入具体的值"

作者最初设想的形式是：对带参数的实例（`capped ?n`）把副本带着参数变量做好存着，调用时把 `?n` 换成 5。【提案】不做这一种。理由：

- **simplifier 跑一遍的结果，在"先带变量化简、再代入"与"先代入、再化简"之间不保证相同。**
  - 参数本身是结构、代入一个现成的实例时：存着的是 `monoid.one ?M`，代入 `zint` 得 `monoid.one zint`；现做得 `0`。【跑出来的：`experiments.md`，运行 `pp3`，`dual ?M` 在 `zint` 上 17 行都不同】
  - `concept_import_simp` 里的规则要见到具体值才对得上（`{0..7} = {..7}`）。【跑出来的：同上，`pp ?n` 在 7 上 9 行都不同】
  - 函数值留下 beta 可约式。【跑出来的：同上，`pf ?f` 在 λ 式上 9 行】
- **"代入之后再化简一遍"补不回来**，因为规则之间不保证殊途同归。
  小组追出的例子【读代码得来的，小组；concept E 的探针已写好、还没有跑成】：`concept_import_simp` 里同时有 `{0..7} = {..7}` 与 `atLeastAtMost_iff` 时，
  `pp ?n` 上由 header 里的一条假设来的那条规则，副本是 `0 ≤ ?n ∧ ?n ≤ ?n`，代入 7 后再化简不动；现做先把 `{0..7}` 化成 `{..7}`，得 `7 ∈ {..7}`。
  在我的实验里"再化简一遍之后全同"只对测试的那几例成立。
- **靠一串对值的检查堵不住。** 四个设计里三个是"代入，加检查"，各被找反例的 agent 再找出五到九种漏掉的情形【读代码得来的，小组】：
  simplifier 把整个可约式 eta 收缩（`Collect (λx. 0 < x)`）、显式的 pair、`case_prod` 值、左边不是 pattern 的规则按一阶匹配、之后才声明的 arity、两个类型变量并成一个。
  这张清单要随类型层一直加，全靠人记。
- 时间上也不占优：这种形式与缓存在导入这一步上估计快得差不多【估的，小组：对现在的代码比，两者都约 3 至 4 倍；对 5.8 的比较基准，即只开第 4 节的代码，两者都低一些】。
  跑出来的只有其中一部分：17 条副本代入、消前提并各按 simp 判一遍，共 147.6 微秒（`experiments.md`，运行 `pp3`）；调用的其余部分没有单独量。
- 另两种被否掉的：
  - 把导入处存着的副本代入：导入处是照带 `?n`、带前提的形式判的，代入之后少规则。【跑出来的：`concept_E_import/logs/measure_rv5.out` 末尾，现做 5 条 simp 规则，代入只有 2 条】
  - 在实例声明时就做好存进 theory：每个带参数的实例都要付，而这种实例上的副本很少被用（作者 2026-11-22 据调查定"带参数的实例不自动导入"）；证明里也写不了 theory 的数据。


## 3. 两项共用的

以下各条都是【提案】，出自研究小组的汇总（`result.json` 的 `synthesis.design`）与方案评审的改法，concept E 改写成本文件的说法。标"concept E 核过"的是我对着代码看过的，其余是小组或评审读代码得来的。

### 3.1 改的是哪几个函数

- 做一条副本的函数是 `make_copy`（`concept_import.ML:590`）；它之前的准备是 `prepare`（:519），拆 fact 是其中的 `destruct_assms` 一步（:549-553）。
- 证明里：`use_concept` 经 `import_at`、`import_rows` 到 `make_copy`；`of_concept` 与 xOF 经 `copy_at` 到它（先照旧查导入处存着的副本 `stored_copy`，查不到才到这里）。
  只在需要时才拆 fact 改这两条路；缓存只改 `import_at` 那一条（1.2）。
- 导入处的调用不变。

### 3.2 哪些调用合条件

一次调用满足下表里某一项的各条，才对它用这一项；否则整次照现在的代码。

| 条件 | 只在需要时才拆 fact | 缓存 |
|---|---|---|
| 交来的 fact 没有前提，也没有 schematic 的项变量与类型变量 | 要 | 要 |
| 调用是 `use_concept`（经 `import_at`） | 不要 | 要 |
| 没有开证明项的记录（`Proofterm.any_proofs_enabled ()` 为假） | 不要 | 要 |
| 5.2 的"每套依赖查一次"通过 | 不要 | 要 |

trace 选项开不开都不影响合不合条件（第 1 节末）。

### 3.3 观察点（concept A1 的代码，约 5 行）

- 改写一条规则时，条件 `concept t` 由 solver `concept_condition` 去证，它会启动一次搜索。
- 每次搜索都从 `Concept_Search.run`（`base/concept_search.ML:2997`，concept E 核过这个函数在这里；这个文件归 concept A1）进。
  `Concept_Search` 里有一个证明上下文的数据槽，放一个可选的计数器（一个 `int Unsynchronized.ref`），由 `with_search_counter` 放进上下文；
  `run` 判过"是不是 concept 的 goal"之后，见到计数器就把它加一并抛出 `Search_Needed`，不搜索。没有放计数器时 `run` 与现在一样。
  【concept A1 照这个形状写好，`contrib/concept` 的 `5c7f952`，2026-12-06 提交，已推送】
- 一次做的结果用不用，看计数器动没动，不看那个异常，所以中间有代码吞掉异常、或把它换成别的异常也不影响。
  这一次做不论以什么结束（做出定理、填不上前提、抛出 interrupt 以外的异常），计数器动了就丢掉结果；interrupt 照样往外抛。
- 计数器只在 3.4 的那一步里面放在上下文里，每一步用一个新的。

### 3.4 做一种形式的那一步

- 一条副本有两种形式：完整改写的（`make_copy` 的 `copy`），与只经 selector Simpset 改写的（`plain`，某些处理函数判的是它）。
- `make_copy` 现在交回一个记录，其中两个字段事后才算：`plain`（:638-642），与给宿主的行用的 `hosted`（:632-637）。
  事后才算的东西若是在放着计数器的上下文里建的，就把计数器带了出去：之后它一搜索就撞上计数器。
- 所以两项都把"做"收成这样一步：给定用哪个 simpset（`import_simpset thy` 得 `copy`，`Simplifier.empty_ss` 得 `plain`；这正是 `make_copy` 自己算这两种形式的办法，:628-629 与 :641-642），
  做出这一种形式，**只交回一条定理**（或"填不上前提"），不交回事后才算的东西。计数器只在这一步里面存在。
- 原型里这一步（`form_at`）就是用给定的 simpset 调 `make_copy`、只取 `copy`：记录里事后才算的两项没有被算、随记录丢掉，所以不另写做副本的代码。
  `make_copy` 的记录里原有的落在的项（`landing`）没有人读，做这一项时删掉了，落在的项只在 `hosted` 里。
- `import_rows` 多一个参数"怎样做一条副本"。导入处传现在的 `make_copy`。
- `copy_at` 不经 `import_rows`，只要 `copy`（:1523-1525），直接用这一步做它。【读代码得来的，核对；concept E 核过】
- `import_at` 传一个由这一步拼出记录的函数（原型里的 `proof_copy`）：
  - `copy`：用 `import_simpset thy` 走这一步；
  - `plain`：`concept_import_simp` 里没有 simp 规则时就是 `copy`（现在的代码也是这样，:639）；否则事后才算，被读到时用 `Simplifier.empty_ss` 走这一步；
  - `hosted`：事后才算，被读到时照现在的办法现做。证明里的调用不读它（`import_at` 传的导入处种类是 `Apart`，`hosted` 只在视图与体内实例这两种导入处要做行时才被读），所以它不被算。
    不把它写成现成的 `copy` 加落在的项：缓存重用时手里没有落在的项。
- 这一步里面怎样做，两项各说各的（4.1、5.4）。


## 4. 只在需要时才拆 fact【已定：做这一项】

过程与论证是【提案】，复审与核对都判照改后通过（第 0 节）。
2026-12-06 在原型里做好：`prepare` 拆成 `prepare_parts`，合不合条件由 `proof_parts` 判，3.4 的那一步是 `form_at`，`import_at` 用的记录由 `proof_copy` 拼。
两半只是两个上下文：`prepare_parts` 交回不带上下文的导入处、没拆的上下文、拆过的上下文（事后才算），做副本的函数另收它在哪个上下文里做（2026-12-07 代码评审 A1）。
对拍与测试都通过（7.2），量出的数在 4.3。
代码在 `contrib/concept` 里（`7328b05` 起），不带对拍；对拍与读调用记录的 `Lazy_Test` 只在原型 `ai-artifacts/concept_E_import/import/` 里，它建在原型自己的一份包上（`base/`，`contrib/concept` 的 `38c1763` 去掉导入与类型短名的两个文件；2026-12-07 换上后对拍通过）。
仓库的 `Import_Test` 有 `Lazy_Test` 里要搜索的那几个场景，查的是副本改没改写、intro table 里有没有没改写的那一条（2026-12-07 评审 BD1）。
它还有一个带前提的 fact，前提不是 concept fact：改写只在拆过的上下文里用得上这条前提，所以这一例查的是立刻拆 fact 的那一支（同日复审 RC1，`mkq`），是仓库里唯一看着这一支的检查。

### 4.1 过程

- `prepare` 分成两半：拆 fact 之前的一半照旧立刻做；拆 fact 的一半（`destruct_assms`）做成事后才算的（`Lazy`）。
- 导入处、不合 3.2 条件的调用：两半都立刻做，之后与现在相同。
- 合条件的调用里，3.4 的那一步这样做：
  1. 拆的一半已经算过：在拆过的上下文里照现在的办法做这一种形式。
  2. 还没有算过：在没拆的上下文里放一个新的计数器，照现在的 `make_copy` 做这一种形式。
     - 计数器没动：这次的结果就是这一步的结果。
     - 计数器动了：丢掉这次的结果（不论它以什么结束，3.3），算出拆的一半，照第 1 条重做。
- 所以一次调用里，至多有一条规则的一种形式白做一次：通常做到搜索开始就停；搜索抛的异常在 `further_forms` 里被吞掉时（4.2 第 2 条），会做到底。
  从这条规则起，这次调用余下的都照现在的办法做。

### 4.2 为什么结果与现在相同

读代码得出的（小组；标"concept E 核过"的除外）：
1. 对 3.2 的那种 fact，`prepare` 什么都不假设（没有前提时 `assumed` 是空的，:533-540，concept E 核过）；两个上下文只差 `destruct_assms` 那一步。
2. 搜索都看得见：每次搜索都从 `run` 进，不论是 selector Simpset 的 `concept_condition` 启动的，还是做副本时 theory 的 simpset 里的 `concept_fact` solver 启动的。
   后一种：concept 的 mksimps 处理函数假设一个前提时，经 `Form.of_thm`、`hold_premises`、`enter_lookup`、`further_forms` 用 theory 的 simpset 化简（`base/concept_reasoner.ML:1513-1541、1661-1666`）；
   这条路上搜索抛的异常被 `further_forms` 的 `try` 吞掉，所以看计数器（3.3）。拆 fact 不改 simpset，所以两个上下文里这一步读到的 simpset 相同。【读代码得来的，复审；concept E 核过前两处】
   "每次搜索都从 `run` 进"已由 concept A1 对着代码确认（第 8 节）。
3. 计数器带不出去：3.4 的那一步只交回一条定理，计数器只在这一步里面。
4. 拆的一半算过之后，走的就是现在的代码。
5. trace 选项之外的消息相同。
   - 被跳过的拆 fact 在 trace 选项之外不打印：循环与到了上限只在 `concept_extraction_trace` 之下报（`base/concept_reasoner.ML:3400-3405、3233`）；
     它启动的搜索只在 `concept_fact_trace` 之下打印（`base/concept_search.ML:1145、1167`；solver 不报 goal 的上限，`base/concept_fact.ML:501`）。
   - 被多做一遍的是一种形式的一次做：填前提不打印（`base/concept_package.ML:567-617`）；改写时 simplifier 在不可见的上下文里跑
     （`Context_Position.set_visible false`，原版 Isabelle2026 的 `raw_simplifier.ML:1464-1467`，concept 的 Isabelle 树里是 1678-1681），它自己的警告不打印；
     selector Simpset 到了步数上限的消息只在 `concept_fact_trace` 之下打印（`base/concept_type.ML:1382、1423-1428`）。
   - `concept_import.ML` 自己不打印。【读代码得来的，核对；concept E 核过】
6. 唯一的例外：拆 fact 以 interrupt 以外的异常结束时。现在每次调用一开头就拆，整次调用失败；改后只在有规则要搜索时才拆，没有规则要搜索的调用不会遇到这个异常。【已定接受，作者 14:15:34】
   - 找到的来源只有一个：selector Simpset 里的 procedure 抛出的异常，被 `with_restoring` 往外抛（`base/concept_type.ML:1415`），经 `leaf_of` 里的 `fixed_form` 到拆 fact（`base/concept_reasoner.ML:189、3266`）。
     拆 fact 的代码里没有 `error` 与 `raise`，只有内部不变式的 `the`。没有证明别处不抛。【读代码得来的，核对；concept E 核过】
   - 两样都是 ML 代码的 bug，theory 里写的东西引不起；不另处理（作者 2026-11-14 定的"ML 层的用户可信，不做防御"）。

靠假设、要跑测试来确认的：
- **T2 一次做副本里，拆 fact 写下的东西在搜索之外只有 concept 的 mksimps 处理函数读，而它只往同样的表里写。**
  拆 fact 写下的是 intro table 的 contextual part、context 的 concept facts 与停下的工作。做副本时 selector Simpset 假设规则余下的前提，
  处理函数在做 form 时经 `put_premise` 读前两样、只往这两样里写（`base/concept_reasoner.ML:4271-4284、1646-1654、776-799、580-600`）。【读代码得来的，复审；concept E 核过前两处】
  其余读它们的，做副本时都只在搜索里被用到：
  - 做副本时每次 simplifier 都在做 form（`base/concept_type.ML:1553、1657`），这时处理函数不拆 fact（`base/concept_reasoner.ML:4277`）；
  - theory 的 simpset 里的 `concept_fact` solver，不走不经搜索就读 context 的 concept facts 的 `instantiations`：
    会代入的那个在做 form 时走 `unconditional_tac`，不代入的那个传 `instantiate = false`（`base/concept_fact.ML:497、466、437、337`）；
  - lookup table 拆 fact 不留下：`hold_premises` 写的只在 `Form.of_thm` 那一次改写的上下文里；
  - `prepare` 做出的上下文只交给做副本的那一步（:590），调用之后不留下。【读代码得来的，核对；concept E 核过第一、二、四条】
  在一次做副本之外这句话不成立（例如 `instantiations` 不经搜索读 context 的 concept facts），所以它只说一次做副本里。
  它成立时，一次不启动搜索的做法在两个上下文里结果相同。以后若有代码（例如在 selector Simpset 里新加的 procedure）在搜索之外读这几样，T2 就不成立。
  concept B1 2026-12-06 对着 `contrib/concept` 的 `18b0ccf` 确认了这句话，四条理由都成立，它的 `65fe4ed`、`1a28c07` 没有加读这几样的代码（第 8 节）。
  没有东西自动看着它：`form_at` 的注释写明了这条约定；原型里的对拍（7.2）是 concept E 手动跑的回归，不随别的区改代码跑。
  selector Simpset 加了 procedure，或 `concept_reasoner.ML` 的 mksimps 处理函数读的东西变了时，先把 `base/` 换成当时的 `contrib/concept`，再跑一次对拍。
  `use_concept` 在声明之后调的 `extract_concepts []` 会写 lookup table，它在做副本之外，不在这句话里（concept B1 同日提醒）。
  不加运行时的检查：往 selector Simpset 里加 procedure 的是 ML 层的用户，可信。

### 4.3 花费与受益

- 省的：没有规则要搜索的调用，省掉拆 fact。
- 多花的：每做一种形式多一个计数器与一次上下文数据的写入；有规则要搜索的调用，一种形式多白做一次（4.1）。
- 原型上量出的（下表）：测试用的小 concept 上，不搜索的 `use_concept` 每次省 38 至 61 微秒，约 4 至 5%；不搜索的 `of_concept` 省 15% 至 27%；
  要搜索的调用慢 2% 至 12%。小组原先估 `capped 5` 上省 150 至 210 微秒，量出的是 61 微秒。
  【跑出来的：一次运行，`concept_E_import/import/Lazy_Measure.thy`，输出 `concept_E_import/logs/lazy_measure_lz9.out`；cslh19，2026-12-06 17:03 UTC，负载约 0.5；
  对拍关着；每项先量现在的做法、再量只在需要时才拆 fact，各 5 轮取最快的一轮，`use_concept` 一轮 40 次、`of_concept` 一轮 200 次】

  | 一次调用（`import_at` 或 `copy_at`） | 微秒 |
  |---|---|
  | `use_concept`，`capped 5` 上的 monoid，不搜索：现在 | 1,300.4 |
  | 同上：只在需要时才拆 fact | 1,239.6 |
  | `use_concept`，`lp 5` 上的 s1，不搜索：现在 | 864.9 |
  | 同上：只在需要时才拆 fact | 826.6 |
  | `use_concept`，`c1 True` 上的 g1，第一行要搜索：现在 | 3,696.2 |
  | 同上：只在需要时才拆 fact | 3,769.6 |
  | `use_concept`，`c3 True` 上的 g3，三行里最后一行要搜索：现在 | 883.9 |
  | 同上：只在需要时才拆 fact | 940.1 |
  | `of_concept`，`capped 5` 上的 `monoid.twice`，不搜索：现在 | 539.9 |
  | 同上：只在需要时才拆 fact | 461.4 |
  | `of_concept`，`lp 5` 上的 `s1.a_field`，不搜索：现在 | 103.5 |
  | 同上：只在需要时才拆 fact | 75.9 |
  | `of_concept`，`c1 True` 上的 `s1.a_field`，要搜索：现在 | 669.1 |
  | 同上：只在需要时才拆 fact | 748.0 |

- stock 库的替身上，拆一条 fact 是 0.1 至 10 毫秒【跑出来的，替身上；E 区计划 5.3"证明里的导入"里"不做的"一条】。真代码上没有量过，那里省的可能比上表多。
- 不知道的：真代码里多大比例的调用里一条要搜索的规则都没有。原型的测试里，除了专为搜索写的那份（7.2），1,340 次调用没有一次要搜索（运行 `lz8` 的 `lazy_summary_lz8.out`）；那些测试不代表真代码。
- `use_concept` 命令证完交来的 fact 时，B 区的代码把它拆进证明上下文，供之后的证明用。那一次不归这一项管，照旧。


## 5. 缓存【已定：本轮开发不做；方案留着】

以下各条都是【提案】。它用到第 4 节：没查到时在没拆的上下文里做，要搜索时才拆。

### 5.1 键

- 规则的身份：表里的行的编号（`id`，:49）。
- 填的是第几个 concept 前提；要的是 `copy` 还是 `plain`（3.4）。
- 交给 `make_copy` 的那条组的 fact：取它的命题，自由的项变量与类型变量按第一次出现的先后改成规范的名字（`Logic.varify_global` 之后 `Concept_Reasoner.canonical`）。

规则的命题、标签、多出的 sort 假设、视图处或体内实例处做出的行落在的项都不放进键：依赖里有该行的定理对象（5.2），同一个对象就是同一条行的记录，这些都由它定。
每做一行都经 `Thm.trim_context` 新建一个定理对象（`trim_row`，:133-136；`trim_context` 先 `solve_constraints`，它总是新建，`thm.ML:1073-1091、1216`）。【读代码得来的，核对；concept E 核过】

比较的次序：行的编号用 `id_ord`（:51）；规范化的 fact 用 `Term_Ord.syntax_term_ord`（`term_ord.ML:114`），它连约束变量的名字一起比；其余两项按值比。

所以两条组的 fact 共用一个键，恰好当它们是同一个命题、只差一个保持类型、sort 与约束变量名的一一改名。相等的变量仍相等，所以 `prodm A A` 与 `prodm A B` 的键不同。

为什么既要行的编号又要行的定理对象：
- 只看规则的命题不够：两条不同的定理可以有相同的命题、标签与 sort 假设（一条用 `sorry` 证、一条正经证），重用就会把一条的 oracle 与依赖的定理带给另一条（`deriv_rule2` 总是把两边的并起来，`thm.ML:791-807`）。【读代码得来的，方案评审；concept E 核过】
- 只看行的编号也不够：视图处做出的行，同一个编号在两个 theory 里可以带着不同的规则，合并时留第一个 theory 的（:152-154）。【读代码得来的，小组】
- 一个 theory 里、以及沿着各只有一个 parent 的 theory，行表只往后加（:1155、1402），只在合并时由 `merge_rows` 重建（:152-154），一处导入只取每一行一次，所以一个编号只指一条规则。
  跨过合并，一个编号可以指两条命题相同、推导不同的规则：编号 `Made (name, id)` 是定的（:903），两条分支各自在同名的导入处做出同一编号的行；
  做行时的改写可以启动搜索，而搜索读的 intro table 与 `[simp]` lemma 不在依赖里，比如一边用了一条 `sorry` 证的 `[concept_intro]` lemma。【读代码得来的，复审】
- 所以依赖里再放该行的定理对象，按对象是否同一个比（5.2）：同一个对象就是同一条推导，合并的情形由形状保证安全，不靠下面这条 Pure 的细节。
  那条细节是：每个有两个以上 parent 的 theory 都新建一份 sort algebra（`context.ML:447-456` → `sign.ML:147-153` → `type.ML:716-727` → `sorts.ML:284-305` 末尾的 `make_algebra`），
  所以合并之前存的副本合并之后本来也对不上依赖。【读代码得来的，复审；concept E 核过】

### 5.2 依赖

一条存着的副本只在它读过的 theory 数据还是同一份、行也是同一行的记录时才重用。
- 按对象是否同一个（`pointer_eq`）比：
  - theory 的 selector Simpset；
  - `concept_import_simp` 的 simpset（`import_simpset thy`）；
  - sort algebra（`Sign.classes_of thy`：类、类之间的关系、arity）。
- 不比整个类型签名（`Sign.tsig_of thy`）：每条顶层命令都重建这个对象，其中 sort algebra 原样传下去
  （`Local_Theory.init` 里的 `Sign.change_begin` 与 `Sign.change_end_local`，`local_theory.ML:416-420`；`Type.change_base` 总是新建，`type.ML:192-193`）。
  【跑出来的：`concept_E_probes/prestore_team_2026-12-06/Tsig_Probe.thy`，原版 Isabelle2026，输出在同目录 `tsig_probe_output.txt`：
  相邻两个顶层 lemma 之间 `Sign.tsig_of thy` 不是同一个对象，`Sign.classes_of thy` 是；同一个 `context` 块里两个都是；`typedecl` 之后两个都不是】
- 按值比：
  - `concept_selector_simp_step_limit`；`simp_depth_limit`；
  - 登记过的 datatype 的个数【已定加，作者 2026-12-06 12:32:16 UTC】：由 Ctr_Sugar 的 interpretation 推动，每登记一个 datatype 加一。
    它管的情形：之后对一个旧常量做 `free_constructors`，把它变成只有一个构造子的 datatype 的 case 常量，
    从而改变 selector Simpset 对"以它开头的字段值"的处理（类型层的 `single_case`，`base/concept_type.ML:1789-1797`，concept E 核过它读 `Case_Translation` 与 `Ctr_Sugar` 的数据）。
    约 15 行【估的，小组】。登记时不带这个 plugin 的，它仍看不见（第 6 节）。
    这个设计没有对着代码核过，开工前先核；其中要核：在 locale 里做的 `free_constructors`，interpretation 时重放是否绕过这个 plugin（复审时一个挑战者提的，没有核）。
- 另按对象是否同一个比该行的定理对象：取它在 theory 的行表里存着的那个，在 `rows_of` 把它转到现在的 theory 之前取（:276-281；转过之后每次都是新对象）。
  它是被改写的规则，不是改写从 theory 里读的数据：不属于最后一条说的清单，不由 concept A1 的函数交出，下一条的检查也不看它。【核对；concept E 核过】
- 每套依赖查一次、结果与它记在一起（只看两个 simpset）：两个 simpset 里都没有 permutative 的改写规则；selector Simpset 里除 selector simproc 外没有别的 simproc 与 congruence procedure。
  有一样不满足，就什么都不存、不重用。
- 这张清单的意思是"一次不启动搜索的改写，从 theory 里只读这些"。它要靠人记（第 6 节第 1 条）；提议由 concept A1 在 `selector_simplify` 旁边给一个函数交出这些对象与这项检查，让清单挨着读数据的代码（第 8 节）。

### 5.3 存什么

一个键下存两种之一：
- **做成了**：定理"组的 fact ⟹ 副本"，其中组的 fact 里的自由变量已泛化成 schematic 变量、定理不带 theory 的引用；
  连同副本的标签、被泛化的变量（按第一次出现的先后）、现做给出的那条副本的 maxidx（定理里 schematic 变量下标的上界）。
- **要搜索**：做这条副本时启动了搜索（3.3）。这样的副本不存，以后每次照现在的办法做。

不另记"做它时的 theory"：定理自己带着它所在 theory 的标识（`Thm.theory_id`）。不存"该不该声明"的判断结果，也不存"填不上前提"。

### 5.4 做与重用的过程

`use_concept` 的调用里（3.2），3.4 的那一步按键查缓存：
1. **查到"做成了"、并且那条定理所在的 theory 包含在现在的 theory 里**（`Context.subthy_id`，与类型层的值缓存同一做法，`base/concept_type.ML:1758`）：
   把定理转到现在的 theory，把泛化的变量换成这次 fact 里的自由变量，用这次的组的 fact 消掉前提，放回标签，把 maxidx 调回存着的那个数（`Thm.adjust_maxidx_thm`）。
2. **查到"要搜索"**：算出拆的一半（4.1），照现在的办法做。
3. **没查到**：在没拆的上下文里放一个新的计数器，把组的 fact 当假设交给 `make_copy`，做这一种形式。
   - 计数器没动、也做出了副本：记下它的 maxidx；把假设引出来，再用真的组的 fact 消掉、放回标签、把 maxidx 调回记下的数，得到这次的副本；
     引出假设的那条定理没有别的假设与别的自由变量时，泛化后存成"做成了"。
   - 计数器动了：存成"要搜索"，照第 2 条重做。
   - 填不上前提：答"没有"，什么都不存。

为什么要调 maxidx：现做的副本最后一步是 `Drule.zero_var_indexes`，它把 maxidx 收成精确值（`drule.ML:220`）；用 fact 消前提取的是两边的较大者（`thm.ML:1353、1381`），
而查找链上根以外各组的 fact 由 `RS` 得来（`base/concept_package.ML:512-519`），maxidx 偏大。不调的话，之后拿这条副本去 `rule` 或 `OF` 时新变量的下标与现在不同。【读代码得来的，方案评审；concept E 核过前两处】

### 5.5 存在哪里

- 一个全局的、分两代的缓存：键，加一份用 `pointer_eq` 比的依赖，每代有上限（例如 4,096 次写入）。证明里写不了 theory 的数据，所以不能放在 theory 里。
- 用 extended cong 那个 feature 的 Isabelle 树里现成的 `Generation_Cache`（`contrib/extended_cong/worktrees/Isabelle2026-extended_cong/src/Pure/Concurrent/generation_cache.ML`，103 行，concept E 核过文件在）。
  concept 的底座还没有它。B 区代码里的那个 memo（`base/concept_reasoner.ML:3429-3447`）是每个前提一张、只留最近 16 条的表，接口不同，不拿来用（concept E 核过）。
- 开工时底座若已有 `Generation_Cache`，直接用。若还没有：把那一个文件一字不改地照抄进 E 区自己的文件，换一个本地的名字，底座有了就删。
  【提案；这是临时照抄别的 feature 的一个文件，要作者批】
- 引用是强引用，定理不带 theory 的引用。
- 副本只在证明里 `use_concept` 的调用中存。声明实例时、`import_concept` 时、concept 加规则时都不做任何事。

### 5.6 之后的规则、合并、"不重复做"、名字

- 新的行有新的键；删除照现在的代码。
- 依赖变了，之前存的都要重做一次：`concept_import_simp` 加规则、`rewrites` 等式、新的 concept 或视图（新的 simproc）、
  sort algebra 变了（新的类、类之间的关系、arity；HOL 的 `typedecl`、`datatype` 都加 arity）、登记了新的 datatype、上限变了。
- 新的 `[simp]` lemma、新的 `[concept_intro]` 规则不使存着的副本失效：只有搜索读它们，而启动过搜索的副本不存。
- 有两个以上 parent 的 theory（parent 指 `make_parents` 留下的、不被别的 import 包含的那些，`context.ML:531-533`），依赖总是新的：每次合并都新建 sort algebra（5.1）。
  合并之前存的副本合并之后一条也不重用。
  即使将来合并不新建 sort algebra，也不会错用：两条分支各自做的同一编号的行是不同的定理对象，对不上依赖；对得上的只有同一个对象，即同一条推导（5.1）。
  那时第一个 parent 的行与两边从共同祖先继承的行，合并后仍是原来的对象（`merge_rows`，:152-154），它们的副本会被重用，这是对的。【核对；concept E 核过】
- 证明里记取过哪些组的记录、只经一条路径取、带名字的调用绑名字、声明的先后，都是现在的代码，跑在相同的副本上。

### 5.7 为什么结果与现在相同

要证的是：每次调用，5.4 的过程给出的副本，与现在的 `make_copy` 给出的相同——命题（连变量的名字与下标）、maxidx、假设、多出的 sort 假设、标签、依赖的 oracle 与定理都相同。副本之后的一切都是现在的代码。

读代码得出的（小组；标出处的除外）：
1. 只换掉了"做副本"这一步的结果，`import_rows`、`import_at` 的其余部分只读副本或不读它。
2. 4.2 的各条：两个上下文只差拆没拆；搜索都看得见；计数器带不出去。
   重用时跳过整次 `make_copy`，它在 trace 选项之外不打印（4.2 第 5 条的第二、三点），所以 trace 选项之外的消息不变。【读代码得来的，核对；concept E 核过】
3. `make_copy` 只经匹配与 `implies_elim` 读组的 fact 的命题，所以用假设做出的副本的命题与现在的相同；再用真的 fact 消掉，加进来的正是它的假设与它的出身。
4. 内核的步骤会丢标签、会抬高 maxidx，过程把两样都放回（5.4）。
5. 定理只转到包含它自己的 theory 的 theory 里。
6. 一次改写若不启动搜索、也没有 permutative 规则，把自由变量一一改名只是把结果改名：selector 的值缓存的键里没有自由变量；`fix_schematics` 造的名字由 `thaw` 还原；
   改写里用到项的次序的只有 permutative 的判断；规则的左边与 simproc 的 pattern 里没有自由变量；副本的 schematic 变量都是规则自己的；步数按用了几次改写规则算。
7. 重用的副本出自同一条规则：键里有行的编号、依赖里有行的定理对象（5.1、5.2），存着的定理里没有第一次调用的 fact 的出身（它当时是假设），所以依赖的 oracle 与定理和现做的相同。【concept E 读代码得出的】

靠假设、要跑测试来确认的：
- **T1 依赖的清单是全的。** 一次不启动搜索的改写，从 theory 里只读：合并后的 simpset、sort algebra、两个上限、类型层对项里已有常量的数据（声明之后不变）、包里填前提用的数据、以及 `single_case`（它会变，由 5.2 的登记过的 datatype 的个数管）。
  其中"从类型签名里只读 sort algebra"的理由：一次做副本经 `of_sort`、`typ_match`、`typ_instance`、`unify` 读类型签名，这些只用 sort algebra；再就是把已经声明的类型重新 certify。【读代码得来的，方案评审的裁判】
- **T2**：见 4.2。
- **T3 改名从头到尾成立。** 用排在规则自己的变量名之前与之后的名字、以及随机的改名来测。
- **T4** sort 假设相同。

### 5.8 花费与预期

跑出来的（都是测试用的小 concept，一次运行；`measure_rv5.out` 是 `concept_E_import/logs/` 下的文件）：
- `capped 5` 上 monoid 的 17 行，导入这一步（`import_at`：现做、判、声明）：1,014.6 微秒（`experiments.md`，运行 `pp3`）。
- 一条副本连同 fact 的准备，经 `of_concept`：500.5 微秒；`of_concept` 找到导入处存着的副本：283.6 微秒；一条存着的副本代入并消前提：0.8 微秒（`measure_rv5.out`）。
- 2026-12-07 查存着的副本那一步改快之后（先按结构项匹配筛掉对不上的导入处，`stored_copy`）：找到存着的副本 17.8 微秒，找不到而现做（连 fact 的准备）126.5 微秒，
  一条存着的副本代入并消前提 0.8 微秒（运行 `of1` 的 `measure_of1.out`，同一次运行；改前的运行 `cx6` 里找到存着的副本是 323.4 微秒）。
- 三个各自的总数（`experiments.md`）：17 条副本代入并消前提，54.4 微秒；代入、消前提并各按 simp 判一遍，147.6 微秒；代入、消前提并各改写一遍，539.8 微秒。

比较的基准是只开第 4 节的代码：缓存建在第 4 节之上（第 5 节开头），作者也是在它之上定缓存加不加。

小组据这些数估的（没有跑过；17 行那一行由复审改到这个基准上）：

| 表的大小 | 导入这一步（`import_at`），重用对现做 | 只算做副本的一步 |
|---|---|---|
| 17 行（`capped 5`） | 约 2.3 至 3.2 倍 | 约 6 至 20 倍 |
| 约 50 行 | 约 6 至 8 倍 | 更高 |
| 约 150 行 | 约 10 至 18 倍 | 更高 |

- 这张表的假设【估的】：做一条副本，测试 concept 上按 30 至 40 微秒，约 50 行的表按 80 微秒，约 150 行的表按 120 至 250 微秒；重用一条按 2 至 5 微秒；调用的其余部分当作不变；声明一条约 4 微秒。
  拆 fact 两边都不算：两边都有第 4 节，不搜索的调用两边都省掉它，要搜索的两边都拆。
- 约 50 行那一行的单价、与约 150 行那一行单价的下端，据的是真代码探针（E 区计划 11.5"要做的测量"：一条规则在一处中位数 61 至 150 微秒，48 行的一处 5.3 至 8.2 毫秒）；
  约 150 行这个大小与单价的上端 250 微秒，据的是 stock 库的替身（E 区计划 5.3"证明里的导入"：讲 ring 大小的具体结构项的 fact 约 140 至 170 条副本，分式域 `Frac` 上每行 241 至 248 微秒）。
  真代码上没有量过这么大的表。
- **整条 `use_concept` 命令的倍数比第一列低**：命令还要证一个 `have`、做 `extract_concepts`、最后调一次 `extract_concepts []`，并把 `[concept_intro]` 的副本登记进 intro table
  （真代码探针上每条 206 微秒，做这条副本本身 32 微秒，E 区计划 5.3"导入带来什么"）。这些重用都省不了，这张表也没有算进去。
- 第一次调用（没有可重用的）总比只开第 4 节时慢一点：每行多约 4 至 10 微秒、每次调用多约 5 至 15 微秒【估的】。省掉拆 fact 的那部分归第 4 节（4.3）。
  依赖变了之后的每种调用都算第一次。
- `of_concept` 与 xOF 不用缓存（1.2）：原来的估算是重用也几乎不快（约 1 倍），因为查导入处的那一步（约 280 微秒）还在；
  那一步 2026-12-07 改快之后（17.8 微秒）这个估算不再成立，不用缓存靠的是 1.2 的第二条理由。
- 声明实例时、concept 加规则时：0。
- 内存：每条约 1 至 3 KB，至多两代上限那么多条；存着的副本让它依赖的对象（旧的 simpset 等）一直活着，直到被挤出去。
- 代码量【估的，小组】：E 区约 150 至 200 行；5.2 的登记过的 datatype 的个数约 15 行；concept A1 那边见第 8 节。
- 有用的地方：同一个 concept fact（只差名字）在两次依赖变化之间反复出现，如跨 lemma 的子群推理、反复用的具体结构；大的 concept。
- 没用的地方：第一次调用；不同的值；带前提或带 schematic 变量的 fact；要搜索的行；依赖常变的 theory；
  有两个以上 parent 的 theory 开始时没有可重用的副本（5.6）。

【已定，作者 2026-12-06 11:09:57 UTC】量的时候两个数都报：整条 `use_concept` 命令快多少（连同上面这张表没有算进去的各部分，7.3）；只算做副本的一步快多少。
两个数都是对只开第 4 节的代码比的；对现在的代码，各自再乘上第 4 节自己的倍数（`capped 5` 上至多约 1.25 倍，4.3）。

### 5.9 现在不做、量过再说的

- 连处理函数的判断结果一起存：它的依赖要算上 theory 的 simpset 与处理函数表，每个 `[simp]` lemma 都会使它失效；能省的是每行约 5.5 微秒【跑出来的，`experiments.md`】。
- 把 `sites_of_group`、`stored_copy` 对每个导入处重算的东西缓存起来：那不是存副本，对现做与重用都有好处。


## 6. 留下的风险

只在需要时才拆 fact 的：
1. T2（4.2）若不成立，这一项在修好之前不对。缓存也靠它。

缓存的：
1. 5.2 的依赖清单靠人记，不是由形状保证的：以后类型层、包或导入里的代码让"不启动搜索的改写"多读了一样 theory 数据，旧副本就可能被错用，而且不报错。
   减轻的办法：清单由 concept A1 的那个函数给出，挨着 `selector_simplify`；第 7 节的对拍测试长期开着。
   已经知道要重查清单、重跑 T1 与 T3 的一处：concept 的底座 2026-12-11 换到了 extended cong，做副本的步骤也随之多了 cong 规则下标前提的那几种样子（导入计划 5.3）；缓存要做时先重查、重跑。
   "改写里的 case 分解"作者 2026-12-12 定不做，不再是一处。
2. 登记 datatype 时不带 Ctr_Sugar 的那个 plugin 的，5.2 的登记过的 datatype 的个数看不见。
3. 值不值没有量过：重用多不多不知道；导入这一步在小 concept 上估计不到十倍，整条命令更低（5.8）。
4. 作者最初的例子不被服务：`capped 7` 做过的不给 `capped 5` 用。


## 7. 怎样验证

【提案】下面都要跑 Isabelle。

### 7.1 两项共用的

- **只给 ML 用的开关**：每一项各一个开或关；对拍（每次合条件的调用同时照现在的办法做一遍，任何不同就报错）；强制跳过某一项防护（用来做正例对照）。
- **比什么**：每条副本的命题（用 `=`，变量名与下标都算）、maxidx（`Thm.maxidx_of`）、假设、多出的 sort 假设、标签、依赖的 oracle 与依赖的定理（`Thm_Deps`）；
  每次调用声明的步骤与先后、绑的名字，以及调用之后的 simp 规则、classical 规则、intro table 的条目、fact、取过的组的记录。
- **正例对照**：用强制开关逐项去掉防护，每一项都必须让对拍报出不同，证明对拍看得见。
- **跑哪些**：`Import_Test.thy`、`Measure.thy`、各个 `Merge*` 全部开着对拍。
- 只在需要时才拆 fact 这一边已照上面做好、跑过（2026-12-06）：
  - 开关是原型里只给 ML 用的三个 `Config`（没有 attribute）：`concept_import_lazy_destruct`（这一项，默认开）、`concept_import_shadow`（对拍，测试的 session 在 `Concept_Import.thy` 里整个打开）、
    `concept_import_unwatched`（做的时候不放计数器，正例对照用）。比的就是上面"比什么"的各样（`thm_differences`、`call_differences`）；只经 selector Simpset 改写的那种形式只在处理函数读它的声明上比，与调用一样（2026-12-07 代码评审 A2）；
    `Measure.thy` 量时间时关掉对拍。
  - 结果：所有测试开着对拍，证明里的调用 1,373 次，合条件的 1,371 次，其中拆了 fact 的 19 次，没有一次报出不同。
    【跑出来的：运行 `lz8`，cslh19，底座 `5c7f952`；汇总在 `concept_E_import/logs/lazy_summary_lz8.out`，由 `Lazy_Summary.thy` 写】

### 7.2 只在需要时才拆 fact

另写一份 theory，覆盖：
- 没有规则要搜索的调用；有规则要搜索的调用，第一条要搜索的在最前、在中间、在最后；
- 一条 `[concept_intro]` 的行，它的 `copy` 的改写不搜索、`plain` 的改写要搜索，`concept_import_simp` 非空；
- 不合条件的调用：带前提的 fact、带 schematic 变量的 fact；
- 处理函数在不启动搜索时起作用的两例（T2），各要真的走到那条路上：
  - 规则在被填的那条之后还留着一条 concept 前提、拆 fact 也会给出这条前提的行，结构项是 theory 的表里没有这条 concept fact 的（如证明里的自由变量做的 `G.sub H`）：
    theory 的表里已经有时，处理函数在两个上下文里都不写（`base/concept_reasoner.ML:783-792`）；
  - 有一条前提 `A ⟹ C t`、selector Simpset 可能改写 t 的行，A 不是 concept fact、lookup table 里还没有它：
    A 是 concept fact 时 `lookup_parts` 把它去掉，走不到 `further_forms`（`base/concept_reasoner.ML:1497-1502、1539`）；【读代码得来的，核对；concept E 核过】
- 一次合条件的调用，theory 层开着一个 trace 选项，在对拍下跑：确认 trace 选项开着时定理、声明、名字仍与现在相同；
- 带 congruence rule 的行；标签（`carrE2`）；删除、名字、同一个证明块里两次调用；多线程。

量：拆 fact 在一次 `use_concept` 里占多少；没有规则要搜索的调用占多少；有规则要搜索的调用比现在慢多少。

做过的（2026-12-06，`concept_E_import/import/Lazy_Test.thy`，14 项检查都通过，运行 `lz8`，输出 `logs/lazy_test_lz8.out`）：
- 上面各条都写进了这份 theory。量出的数在 4.3。
- selector Simpset 里会启动搜索的改写只有一类：selector simproc 把实例的 view 改写到它的 source 上（`source_equation`、`at_source_fixed`）。
  这种等式带前提 `concept _`，由 `concept_condition` 去证；字段的值（`select`）与 view 的节点等式不带前提，不启动搜索。
  做副本时另一处会启动搜索的是处理函数经 `further_forms` 用 theory 的 simpset 化简（4.2 第 2 条）。【读代码得来的，`base/concept_type.ML`，concept E】
- 所以要搜索的例子用的是带条件的别名实例：`cK b` 用一条以 major parent 的名字写的子句（那份 theory 里按当时的写法是 `super = "zsK 0"`）给出 major parent 的值、条件是不可判定的 `qc b`。
  于是 `concept (cK b)` 只能从交来的 fact 拆出来，拆与不拆结果真的不同。
- 正例对照：不放计数器时，对拍在 `use_concept` 与 `of_concept` 上都报出不同（命题相同、依赖的定理不同）；不搜索的调用不放计数器也没有不同。
- 处理函数的两例（T2）：在一份不提交的 `concept_reasoner.ML` 副本里，在那几处写文件做记号，只构建 `Lazy_Test`（concept B1 建议的做法；`concept_E_import/probe_t2/`，脚本 `scripts/run_probe.sh`）。
  B 区不在正式代码里加计数器：那是为一个测试在正式路径上加全局状态，而且并行跑的东西会把计数搅在一起（concept B1 2026-12-07）。
  - 第一例走到了：`a_twoc` 的副本做的时候，处理函数经 `put_premise` 写表 143 次。
  - 第二例：`a_hp` 走不到 `hold_premises`。`Form.of_thm` 只在前提结论的结构项里有 selector Simpset 认的常量时才假设它的前提
    （`may_rewrite` 是按字面判的，不问改不改得动；concept B1 2026-12-07 指出）；`wrapt {5}` 里没有。
    为此加了一行 `a_hp2`（前提 `x ∈ s1.carrier \<S> ⟹ t0 (wrapt (s1.carrier G))`，`G` 是规则自己的变量，所以 `s1.carrier G` 化不掉）：
    它走完了 `hold_premises`、`enter_lookup`、`further_forms`，共 41 次。
  - 把 `put_premise` 改成什么都不写之后，或把 `further_forms` 改成什么都不给之后，测试的输出都与原来逐字相同，几行的副本也相同。
    这正是 T2 的论证说的：做副本时处理函数写下的东西只有搜索读，而在没拆的上下文里一启动搜索，计数器就让这次的结果作废。
    所以不启动搜索的做法里这些东西影响不到副本，测试也就找不到"副本依赖它、又不搜索"的行。
  【跑出来的：运行 `pr2`、`pr4`（记号）、`pr3`（`put_premise` 不写）、`pr5`（`further_forms` 不给），2026-12-07，cslh19；
  输出在 `concept_E_import/logs/` 下的 `probe_pr2.log`、`probe_pr4.log` 与 `lazy_test_pr2.out` 至 `lazy_test_pr5.out`】

### 7.3 缓存

另写的 theory 再覆盖：
- 改名（名字排在规则自己的变量之前与之后）；对每个 concept 的每一行做随机改名；
- 相同与近似相同的 fact（`pf (λx. x + 1)` 对 `pf (λy. y + 1)`，`(A, A)` 对 `(A, B)`）；带假设的 fact；
- 同一个命题的两条定理，一条用 `sorry` 证，两种先后都试，作为同一个 concept 的两行；
- 两次调用之间声明各种东西：`[simp]` lemma、`concept_import_simp` 的规则、新 concept、arity、上限、`free_constructors`；
- **合并**，在对拍下跑：
  - 一个共同的 parent 声明 concept C 与实例 x；两条分支各在 C 的块里 `import_concept x`；
  - 第二条分支有一条用 `sorry` 证的 `[concept_intro]` lemma，第一条分支正经证同一个命题；那处导入有一行的改写用到这条 lemma，
    所以两条分支都有 `Made ("C.x", id)`，命题相同、oracle 不同；
  - 只有第二条分支在证明里存下副本；一个 theory import 两条分支，再做同样的调用；
  - 要求：对拍通过，分支里存下的副本重用 0 次；
  - 正例对照分两步（用 7.1 的强制跳过某一项防护）：
    - 只跳过依赖里 sort algebra 那一项（合并总新建它，5.1）：对拍仍须通过，分支里存下的副本仍重用 0 次。这一步看的是行的定理对象那一项。
    - 再把行的定理对象那一项也跳过：对拍必须在那一行上报出 oracle 不同。
      报不出，说明第二条分支没有存下那一行的副本，或合并后别的依赖也变了（例如 `import_concept` 改了 selector Simpset），要改测试的布置。【核对】
- **数重用的次数**：同样的 `use_concept`（只差名字）、中间什么都不声明，在下面三种位置上必须重用到：相邻的两个顶层 lemma；顶层 lemma 之后的 `lemma (in C)`；同一个 `context` 块里的两个 lemma。
  这也显示两个 simpset 对象与行的定理对象跨命令是不是同一个（读代码看是：它们都是从 theory 数据里原样取出的字段，concept E 读的；没有跑过）。
  `of_concept` 与 xOF 的调用一次也不能重用。
- maxidx 的正例对照：关掉 5.4 里调回 maxidx 的那一步，对拍必须在查找链上根以外的某一组的一行上报出不同。

量（两边都开着第 4 节，用 7.1 的开关）：
- 一次 `use_concept` 拆成各步，连同 `have`、`extract_concepts`、`extract_concepts []` 与登记进 intro table；
- `capped 5`、`shifted a`、`monoid.sub G H`、约 50 行与约 150 行的链；第一次调用对只开第 4 节的；要搜索的行占多少；内存；
- 在移植过来的库上：调用次数、其中重用的比例、每个顶层 lemma 重用几次、每个 theory 里依赖变几次、整个构建开与关的时间。
- 报两个比值（5.8），写明比的是只开第 4 节的代码。同样的调用重复出现多少，不做缓存也数得出来（只算键、不存），可以先数。


## 8. 要别的会话做的

【提案；要作者下令才向别的会话要代码】
- concept A1，两项都要：`Concept_Search` 里的观察点（3.3），约 5 行，不放计数器时什么都不变。没有它，两项都做不了。
  作者 2026-12-06 12:56:17 UTC 准了，当时就提了。concept E compact 之后确认了形状，concept A1 写好、测过，2026-12-06 提交为 `contrib/concept` 的 `5c7f952`，已推送。
- concept A1，只有缓存要：`selector_simplify` 旁边一个函数，交出 5.2 的那些对象，并说 selector Simpset 里有没有 selector simproc 之外的 procedure。没有提（作者「以后再说」）。
- T2（4.2）的两半：
  - "每次搜索都从 `run` 进"：concept A1 2026-12-06 对着 `contrib/concept` 的 `65fe4ed` 确认。内核的搜索只在 `searched` 里调，`searched` 只由 `run` 调，嵌套的搜索也经 `run`；
    导出的会搜索的入口都是 `run` 的包装；`concept_fact.ML` 只经这些入口搜索，solver `concept_condition` 与 simproc 都在内；
    类型层加载在搜索之前，调不到它，只能经 `concept_fact.ML` 登记的 solver 到搜索。所以在 `run` 里、判过"是不是 concept 的 goal"之后查计数器，看得见每一次搜索。
  - "一次做副本里，拆 fact 写下的东西在搜索之外只有 concept 的 mksimps 处理函数读，而它只往同样的表里写"（4.2 的 T2 那一段）：concept B1 2026-12-06 对着 `18b0ccf` 确认。


## 9. 没有定的问题

1. **缓存做不做。** 本轮开发不做（作者 2026-12-07，第 0 节）。以后做时，量出两个数（5.8）报给作者，由他定加不加进正式代码；不向 concept A1 要缓存用的那个函数。
2. **5.5 的临时照抄。** 只在缓存开工时底座还没有 `Generation_Cache` 才成为问题。
3. **第 2 节那个没跑成的例子。** 探针已写在 `concept_E_import/prestore/Prestore_Probe.thy` 末尾，构建命令被权限检查拦下，等作者放行后跑。它只影响第 2 节的一句话，不影响设计。
