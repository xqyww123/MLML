# feature search_visibility：一个名字能不能被检索到

本文件是 patch feature `search_visibility` 的计划，由会话 concept F 维护。
状态（2026-12-12）：第 3、4 节（表与 find_theorems 一侧）与第 5 节（语义检索一侧）都已实现、代码评审通过、测试通过，已提交并推送；concept 已建在它上面。
它的第一个用户是 concept 的 F 区（`CONCEPT_F_LOCALE_HIDING_PLAN.md`）：被隐藏的 locale 的名字要检索不到。

## 1. 要做的事

**作者的要求**（2026-12-11 05:43 UTC）：
「我比较建议走新机制。且此新机制可能需要作为一个 feature，去一并管理是否可以被 find theorems 找到（最好是接口可分别配置是否被两者找到），然后让 Semantic Embedding 去调用此库（走 ML Compiling trick 来探测新库是否被加载了，来 access the new interfaces）」。
07:06 UTC：「单开 feature，叫 search_visibility，放在 concept 正下方」。

一句话：给 Isabelle 加一张表，记"哪些名字不让哪一侧的检索找到"；检索工具查这张表。

**invisible**：一个名字在某一侧 invisible，就是那一侧的检索找不到它。两侧分别设：
- **find_theorems 一侧**：Isabelle 自己的检索。
  - `find_theorems`（连同 jEdit 的 Query 面板，它调同一个函数）；
  - `find_consts`；
  - Sledgehammer 挑候选定理（`Sledgehammer_Fact.all_facts`）。Sledgehammer 归这一侧，因为它和 `find_theorems` 一样从全部定理里挑。
- **语义检索一侧**：`contrib/Semantic_Embedding`。

不做的：
- 不影响读与印：invisible 的名字照样能写、能印。名字空间的隐藏（hide）是用户（如 F 区）自己的事，与本 feature 无关。
- 不提供撤销：一个名字设为 invisible 之后不能再设回来。理由：表在 theory 合并时取并集，撤销在合并之后保不住；F 区也不需要。
- 不用 Isabelle 的 concealed 标记：所有 stock 工具都无条件跳过 concealed 的条目，做不到两侧分别设。
- 不加 Isar 命令与 attribute，只给 ML 接口（与 F 区相同，作者 2026-12-10 08:47 UTC「建议只给 ML 接口」说的是 F 区；这里照办，以后要 attribute 再加）。

## 2. 补丁链上的位置

- 放在 concept 正下方（作者 07:06 UTC）：base 是 concept 原来的 base，concept 的 base 改为 `search_visibility`。
  concept 的 base 已于 2026-12-11 由 `generic_mksimps` 改为 `extended_cong`（作者在会话 extended cong 里下令），所以本 feature 的 base 随之由开立时的 `generic_mksimps` 改为 `extended_cong`（SKILL 3.7；`extended_cong` 的 `26e52a6` 包含 `generic_mksimps` 的 `c1a7604`，前提成立）。
- 它随 concept 进 daily。在那之前共享树上没有它，Semantic_Embedding 照第 5 节的办法不受影响。
- 开 feature 照 SKILL `isabelle-patch-feature` 3.6；改 concept 的 base 照 3.7。
  - 仓库 `xqyww123/isabelle-search-visibility` 已建（作者令用 gh 建），克隆在 `contrib/search_visibility`；私有树 `worktrees/Isabelle2026-search_visibility` 在分支 `Isabelle2026/search_visibility` 上，已推送。
  - 登记提交（`init.sh`、`.gitattributes`、README 与两棵树）已做并推送，MLML 里已登记子模块（作者 2026-12-11 07:57 UTC 批准）。
  - 代码：私有树提交 `8bae6aa`（`search_visibility.ML` 与三处检索工具），测试：仓库提交 `3c443d6`（`tests/`），都已推送（作者 2026-12-12 批准）。
  - concept 的 base 已改为本 feature（作者 2026-12-12 令）：concept 私有树的合并提交 `dcb0fa7`（构建 Pure、HOL、Concept、`Search_Visibility_Test` 通过），`contrib/concept` 的提交 `99bb32c`，都已推送。
  - 语义检索一侧：Semantic_Embedding 的提交 `530c832`（`master`），已推送。
    两个测试 session 在共享树与本 feature 的私有树上通过；Semantic_Embedding 原有的整套测试在共享树上跑过，失败的两处与本改动无关（`HEAD` 上同样失败的一处，随 heap 状态时过时不过的一处）。
    要在本 feature 的私有树上构建 Semantic_Embedding，须在这棵树的用户目录 `~/.isabelle/Isabelle2026-search_visibility/etc/components` 里登记 `Isabelle_RPC` 与 `Semantic_Embedding`（已登记）。

## 3. ML 接口

新文件 `src/Pure/search_visibility.ML`，结构 `Search_Visibility`，在 `global_theory.ML` 之后、`Isar/locale.ML` 与 `Tools/find_theorems.ML` 之前加载（`ROOT.ML`）。
这个位置在 `ML/ml_antiquotations.ML` 之前，代码里不用 antiquotation。

```
datatype side = Find | Semantic
val make_invisible: side list -> string * string -> theory -> theory  (*(name space kind, full name)*)
val is_invisible: Context.generic -> side -> string * string -> bool
val any_invisible: Context.generic -> side -> bool                   (*anything invisible on this side*)
```

- 不叫 hide：在 Isabelle 里 hide 指名字空间的隐藏（`Name_Space.hide`、`Long_Name.is_hidden`），本 feature 是另一回事。
- 一个名字由"名字空间的 kind"与全名确定，kind 就是 `Name_Space.kind_of` 给的那个字符串（`Markup.factN`、`Markup.constantN`、`Markup.type_nameN`、`Markup.localeN`、`Markup.classN`）。不另设枚举，任何名字空间都能用。
- 定理按 fact 的全名设（`Groups.monoid.left_neutral`），不按 `name(i)`。
- theory data：每一侧一个集合，元素是（kind，全名）。合并取并集。
- 什么都没设时 `is_invisible` 总是假，find_theorems 一侧各工具的结果与 stock 逐字节相同，不需要另设门槛。
  `any_invisible` 只给持久缓存那一遍用（第 5 节 (4)）：什么都没设时那一遍不做。

## 4. find_theorems 一侧要改的

- `src/Pure/Tools/find_theorems.ML`，`all_facts_of`：滤掉在 `Find` 一侧 invisible 的全局 fact。证明里的局部 fact 不动。
  （这里 stock 跳过 concealed 的那一步是 `Facts` 里的 `included`（`facts.ML:232-234`），`print_theorems` 也经它，所以新的一步加在 `all_facts_of`，不加在 `Facts` 里。）
- `src/Pure/Tools/find_consts.ML`，`user_visible`（`:105-107`）：在 `Find` 一侧 invisible 的常量与 concealed 一样处理。
- `src/HOL/Tools/Sledgehammer/sledgehammer_fact.ML`，`all_facts` 里的 `add_facts`（`:488-493`）：在 `Find` 一侧 invisible 的 fact 与 concealed 一样处理，用户用 `add:` 明写时照用。

不连带：命题里提到 invisible 常量的定理，这一侧照常给出（F 区的读法，作者 2026-12-10 10:42 UTC 答「对」）。

## 5. 语义检索一侧要改的（仓库 `contrib/Semantic_Embedding`）

**探测 `search_visibility` 在不在**，照 Minilang 的办法（`Isa-Mini/library/concept_hooks.ML`、`Isa-Mini/Minilang.thy:93-110`）：
- 新文件放一个结构，里面一个 `Unsynchronized.ref`，初值 `NONE`，类型是 `{is_invisible: Context.generic -> string * string -> bool, any_invisible: Context.generic -> bool} option`；两个函数都只问 `Semantic` 一侧。
- `Semantic_Embedding.thy` 在加载 `Tools/infra_filter.ML`（`:11`）之前加载它，并试编译一行把它设成 `SOME`，引用 `Search_Visibility.is_invisible … Search_Visibility.Semantic`；编译失败（没有本 feature 的 Isabelle）就留着 `NONE`。
- 同一结构里还有两个同名函数 `is_invisible`、`any_invisible`，引用是 `NONE` 时都答"否"；下面各处只经这两个函数，"没有本 feature 就什么都不 invisible"只写这一次。

语义检索一侧的判断都在 `Tools/infra_filter.ML` 的 `gen_infra_filters` 里，另加 link 那一处。下面说的"新规则"，规则名一律叫 `search_invisible`，不叫 hidden（那里的 `is_hidden`、规则名 "hidden" 指名字空间的隐藏）。

**(1) 常量**：在 `infra_const_rule`（`:503-563`）没命中缓存的那一支的最前面，在查用户声明（`decl_consts`，`:509`）之前：invisible 的常量判为 `Infra "search_invisible"`。
- 放在最前面，"invisible ⇒ 连带到提到它的定理"就由代码的形状保证，不会被后面的判断（用户声明、theory 的标记、`preserved_set`）改成 `Kept` 或 `Uninterpreted`。只有 `Infra` 连带（`:566`）。
- 本 feature 不能撤销，所以用户的声明也不应部分撤销它。

**(2) 定理**：在 `infra_thm_rule` 的规则表（`:627-640`）与 `is_infra_dynamic_fact`（`:726-733`）里各加新规则。位置不要紧，这两处每条都会滤掉。

**(3) 类型、class、locale、proof method**：`is_infra_type`、`is_infra_class`、`is_infra_locale`（`:749-758`）与 `is_infra_method` 各加新规则。
- proof method 是作者 2026-12-12 定的：语义检索也返回 proof method，按第 1 节的定义它也该查表。

**(4) 持久缓存**：放宽 `is_declared_infra_thm`（`:735-746`，签名 `:23-25`），不另加一步。
- 它本来就是做这件事的：缓存建好之后才出现的滤除。它的唯一用户是 `semantic_store.ML:1435-1440` 的 `drop_declared`（用在 `:1441-1445`）。
- 门槛改为 `has_thm_decls orelse has_infra_const_decls orelse any_invisible`。
- 函数体另滤掉两种：名字 invisible 的定理（用上它原来没用的名字参数；`fact_base_name` 给的是全名或 collection 的名字），命题里有 invisible 常量的定理。
- 函数体直接问引用里的 `is_invisible`，不经 `infra_const_rule`，所以这一遍的代价与现在一样，不在缓存上重跑那些启发式规则。
- 改它在 `:735-740` 的注释与 `semantic_store.ML:1424-1432` 的注释；`semantic_store.ML` 的代码不动。

**(5) link**：规则是"模板定理 invisible 的 link 不给"，两种 link 都照此办。都在 `Tools/link_finder.ML` 的 `unprinted_links`（`:1229`）里的 `link` 函数，直接问 `is_invisible`，不先问 `any_invisible`。
- `Note` link（`:1269-1272`，那里算出了来源 locale `S` 与模板定理的全名 `template_name S binding (hd thms)`）：来源 locale（`(Markup.localeN, S)`）或模板定理（`(Markup.factN, 模板定理的全名)`）invisible 的，这条 link 不给（`NONE`）。
- `Block_Lemma` link：不带名字的 `context … begin … end` 块里的引理，模板定理是它导出的全局定理（`Block_Lemma` 里的 `name`）。这条定理 invisible 的，这条 link 不给；局部那条引理照样列出。判断放在 `link` 里，不放在 `find` 里：`find` 的结果也给 `report` 用。
- 这两条（不先问 `any_invisible`、`Block_Lemma` link 也扣下）是作者 2026-12-12 交给一个 Fable agent 决定的：先问 `any_invisible` 省不了任何工作（表是空的时，查一下立刻就是否）；`Block_Lemma` link 会把 invisible 定理存下的解释带给局部那条引理。
- 不改 `template_global_fact`：离线的解释流程（`locale_instance.ML:138`）也调它，改它会改变看得见的 interpretation 结果存下的解释。
  `unprinted_links` 经 `Link_Finder.links`（`:1328`，唯一的调用者是 `semantic_store.ML:1354`）与 `links_of`（`:1319`，只有 `Test/` 下的 theory 调它）用到，都不是离线流程。
- 加载顺序没问题：引用在 `infra_filter.ML`（`:11`）之前加载，`link_finder.ML` 在 `:15`。

改 Semantic_Embedding 之前先告诉维护它的会话。

## 6. 测试

feature 自己的测试 theory 放在 `contrib/search_visibility` 的测试目录里（照 light_locale 的 `tests/`）；在私有树上构建，构建前问作者。不做变异检查，测试够不够由代码评审判断（作者 2026-12-12 13:26 UTC 令所有会话照此办）。
1. 只在 `Find` 一侧设一条定理 invisible：`find_theorems` 不列它，Sledgehammer 的候选里没有它；`is_invisible … Semantic` 为假。
2. 只在 `Semantic` 一侧设：`find_theorems` 照列。
3. 设一个常量（`Find`）：`find_consts` 不列它；提到它的定理 `find_theorems` 照列（不连带）。
4. Sledgehammer 的 `add:` 明写 invisible 的定理时照用。
5. 合并：import 两个各设了不同名字的 theory，两边设的都还在。
6. 什么都没设时：两侧都是空的（`any_invisible` 为假），`find_theorems` 搜的定理列表与 stock 的列举逐项相同。
   `find_consts` 与 Sledgehammer 不另比：它们的改动都是"原有条件 `orelse` `is_invisible …`"，表是空的时 `is_invisible` 总为假，结果与 stock 相同（第 3 节）。

Semantic_Embedding 的测试：
7. 在没有本 feature 的 Isabelle（共享树）上加载：引用保持 `NONE`，结果与改之前相同。
8. 在有本 feature 的 Isabelle 上：
   - 设一个常量在 `Semantic` 一侧 invisible：它与提到它的定理都给不出；只提到别的常量的定理照常给出；缓存里的条目照样滤掉。
   - 同时用户把它声明为 `uninterpreted_constant`：它仍连带（新规则在最前面）。
   - 设一个类型、一个 class、一个动态 fact、一个 proof method：各自给不出。
   - 设一个 locale 与它 target 里的定理在 `Semantic` 一侧 invisible，在建在它上面的 class 的体里检索：没有一条 link 的文字提到那个 locale 或它的模板定理；局部定理仍列出。
   - 只设一条模板定理 invisible、它的 locale 不设：用到这条模板的 link 不给，用到同一 locale 其他模板的 link 照给。
   - 不带名字的块里的引理：它导出的全局定理设为 invisible 之后，`Block_Lemma` link 不给，局部那条引理仍列出。

## 7. 已知的限制

- 只能在 theory 层设（theory data）。证明里、局部的上下文里不能设。
- 名字只认全名；别名（`alias`）指向的是同一个全名，设全名即可。
- 语义检索一侧只扣下实体与提到它们的 link，不改写文字（作者 2026-12-11 07:57 UTC 接受）：
  - link 被扣下的局部定理仍列出，但只剩名字：它自己没有存下的解释，link 给的那段说明是它唯一的文字（`semantics.py` 的 `_resolve` 给的是只带种类与名字的记录）；它也没有向量，排序用局部实体的默认分。
  - 看得见的实体存下的解释、`declaring_commands` 给的源文本、来源看得见的 link 里的实体与改写子句，仍可能提到 invisible 的名字（如 `sum` 怎样由 `comm_monoid_set.F` 定义）。
  - 不为这些文字另加机制。
- 已存下的语义解释不变：设 invisible 不碰语义数据库，系统数据库里的解释是在没设过的库上做的，照原样读出。
- 在设过 invisible 的 theory 里新做语义解释时，用的是同一个 `Infra_Filter`：
  - invisible 的实体、命题里有 invisible 常量的定理不做解释；
  - 给别的实体做解释时，invisible 的常量不再作为注解交给解释的 agent（`explain_term.ML` 的 `extract_nontrivial_constants`）。Main 里的常量本来就不注解，所以只影响 Main 之外的 locale（如 HOL-Library、AFP 里的）的常量。
