# concept E：实例默认不展开之后的导入（草案）

状态：草案，作者已同意放开推进，照第 9 节的次序：A1、C，然后 E（D 在 E 之前或同时）。作者已定：`where` 组上的 `[simp]:` 开关保留；第 7 节的挂声明规则采用。
等待的前提已满足：起名规则已提交（`contrib/concept` 3cf0a69），动态导入与缓存已实现、在做实验。E 的部分先对账：照已实现的起名规则与动态导入重看第 1–6 节，
列出要改的地方，并把第 10 节第 2 项要作者定的整理成短清单；对账由 Fable 做，报告在 `concept_E_import/transparent_2026-12-17/reconcile/`。
评审过的英文稿（两轮对抗评审，接受）：`concept_E_import/transparent_2026-12-17/proposal.md`，细节、代码位置与测试清单以它为准。
起名与挂声明的规则另有三个 Fable agent 的共识：`concept_E_import/transparent_2026-12-17/named_copies_consensus.md`。

## 0. 已定的前提

- 作者：
  - 「concept_instance 大多数时候不应该（默认） import / import 实际上是 unfold 了 the instance definition / 而就像 `zmod n` 这是一个抽象，人们不想随便 unfold 它」
  - 「我们只是把"是否展开 the rewriting transparently"交给用户去定了，用户完全可以全部展开于是得到了今天的形状」
  - 「此外，每个等式无论 opaque or not 必须有名，这样 opaque clause 就能被手动展开了」
- 经 C 区问作者定下的：
  - 开关按 `where` 子句的组：组上标 `[simp]:` 的子句展开，组之间用 `and` 隔开，写法同 Isar 的 `assumes a [simp]: "A" "B" and "C"`。
  - 默认不展开，也就不导入。
  - class 的默认实例暂不考虑。
  - 字段等式的名字由系统照字段起（`x.f`），用户不能改名，类型层在用到时现做（dynamic fact）。
- 与 A1、C 的约定：
  - 包按开关读，与用户的 simp 一样；只有比较两个值时读全部值；证明义务照 C 区文件 8.4。
  - `rewrites` 等式不论字段展不展开都在用户的 simp 里。
  - 只有 `where` 组上的 `[simp]:` 在声明时定开关；事后的 `declare x.f [simp]` 是普通的声明。
  - 什么都没标时，实例的部分是否仍改写成它所取自的结构（view = source），是 A1 的 Q1，由 A1 问作者。
  - 同类型的 source 由一个子句给出时（`= t`、整体的 `others = t`、`name: "t"`、refinement 的 `P = t`），实例是别名，整个跟着那个子句的标记走（C 区的决定）。

## 1. 哪些实例是 import site

- 用户的 simp 在一个实例上改写得了东西，它就是 import site，声明时自动导入：有标 `[simp]` 的组；有在用户的 simp 里的 source（照 Q1 的答案）；带 `rewrites`。
- 不论带不带参数、带不带 `if`、是不是多态、是不是 nested，一样。2.2 的多态例外、2.3"带参数的不自动导入"、第 15 节第 3 项都去掉。
- 前两样由类型层的查询给出，E 自己加 `rewrites`。
- family：接在另一个类型的成员上的成员以它为 source；不定义常量的成员跟它所接的成员；第一个成员、什么都没接的成员照上面判；同类型的条件 refinement 成员总是 site。
- `[concept_export]` 不使实例成为 site。

## 2. 去掉 `import_concept`

- 有了第 1 节，用户的 simp 改写得了东西的实例都已是 site，只除了"nested 实例作用在 nested 实例的项上"（子群的子群）；用户的 simp 什么都不改的实例不需要 site。三种写法都去掉。
- 随之去掉：按路径找实例、instance context 与实例共用的记录、instance context 里打开的 site 的名字、`import_concept` 的文案、钩子 `Body_Opened`。
- notation（D 区的决定）：不带参数的 nested 实例在声明结束时就把它的符号并进所在 concept 的 notation table，不论它是不是 import site，没有单独的一步。
- 3.5 的机制留着：是 site 的 nested 实例的副本带着 `through_body` 进所在 concept 的 notes。

## 3. 副本跟着开关走

- 所有副本由 `selector_simplify` 不带请求改写，按开关读：不展开的字段在副本里留着 selector 项，与用户的目标一样。
- `[concept_intro]` 的 handler 在任何 import site 上都不声明，只在 `use_concept` 里、以及标了 `[concept_export]` 的 note 上声明；在那里按结论的 form 判。B 区"更深的组合只在用户要时做"不变。
- `use_concept` 暂不加"给出几条等式、这次调用的副本照它们改写"的子句。手动展开之后用 `foo[of_concept "…", unfolded x.f]`。

## 4. 判据与 6.9

- 经 view 或 nested 实例来的 note，副本还要与原规则按整条陈述比一次：只是把原规则搬到 source 上重述的，不声明也不起名。
- 6.9 第一处排除的条件不变，理由改写；`provided_elsewhere` 的 `counts` 另要求 source 在用户的 simp 里被改写到（A1 的查询）。

## 5. 事后的声明

- 哪些字段展开，只由声明时的 `[simp]` 组定。事后 `declare X.f [simp]` 只改用户的 simp，规则与副本都不跟；要一条规则展开后的形式写 `r[of_concept …, unfolded X.f]`。

## 6. `[concept_export]`

- 只在 import site 上起作用。什么都不展开的实例上没有有名字的副本，标记一起写的声明也不挂；要时写 `foo[xOF zg]`、`lemmas`、或证明里的 `use_concept K:`。

## 7. 起名与挂声明（三个 Fable agent 的共识）

- 起名（未采用；`CONCEPT_E_COPY_CACHE_DESIGN.md` 第 9 节的规则不需要它）：副本与一般形式（经 view、nested 实例来的还有原规则）比，两边去掉 concept 前提与"单变量前提"后用同一个代换对得上，
  并且结构落在 site 自己的项上、或落在另一个在这一处满足 concept 的结构上（这时副本不丢单变量前提），就不起名。挂了声明的照起名。
  - 单变量前提：不含 `⟹`、`⋀`、逻辑连接词与约束变量，只含一个不在 concept 前提里的规则变量，且这个变量在别处也出现；结论是裸 `?P` 时被消耗的前提不算。
  - 结构变量只出现在单变量前提里时照起名。不拿副本与实例自己的 `if` 子句比。
- 挂声明：共识的那条已由作者换成两条，见 `CONCEPT_E_COPY_CACHE_DESIGN.md` 第 9 节；`use_concept K:` 的名字也在那里。
- 既不挂声明也不起名的副本不做（例：整数的子群上的 `0 ∈ ?H`）。

## 8. 代价（未签）

- 子群的子群这种形状上没有 import site，也没有 theory 层的、有名字的副本。
- 实例展不展开由写它的人定，下游 theory 不能整体打开；以后可由 A1 与 E 一起加"下游打开"。
- nested 实例在 theory 层不再有更深的 `[concept_intro]` 组合。
- 第 15 节第 14、21、34 项按新的触发条件重写；ring 这类实例上桥接的副本仍可多到每个实例约 340 条，等移植第一个库时量。
- 实例有没有标记过的 lemma 的名字，随它是不是 site，也就随它的 `where` 怎么写。
- 证明里手动展开一个字段之后，副本不跟着展开。
- 照挂声明的两条：具体实例的子结构上写成值的目标（整数上的 `a + b ∈ H`）在 theory 层找不到规则，要 `use_concept`；带条件、参数不是结构的实例只剩值的规则在 theory 层不挂声明。
  抽象的群上 `a ⊗⇘G⇙ b ∈ H` 照常有规则。
  不挂的这些在声明处不给 warning（见第 10 节第 3 项）。

## 9. 施工次序

- A1 的提交（C 的现有调用把每个开关都设上，行为与今天相同）；C 的提交（`[simp]` 组的语法、开关取自组，同时给全部测试实例标 `[simp]`）；然后 E：
  改写入口与 `[concept_intro]` 的判法；第 1、2 节与 6.9 一起，附删、改、新增测试的清单，D 区的提交在它之前或同时；第 4 节的比较；默认不展开的新测试。

## 10. 待定

1. A1 的 Q1：什么都没标时，实例的部分是否仍改写成它所取自的结构。第 1 节随它。
2. 第 1–6 节作者是否认可；第 8 节的代价签不签。
3. 已定（C 区的 Fable）：`[simp]` 组的值只是一个非结构类型的裸参数时不给 warning；不挂的声明来自已批的挂声明规则，不是标记造成的。
   理由见 `concept_C_core/simp_groups_2026-12-17/bare_parameter_warning_decision.md`；共识第 "Still split" 节第 4 项随之了结。作者可在签第 8 节时推翻。
