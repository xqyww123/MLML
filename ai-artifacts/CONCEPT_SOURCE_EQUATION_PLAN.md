# 实例的 source 等式：前提由 hidden field 成立时，定义时就消掉

状态：已实现，contrib/concept 3908e4f。第 1 稿经方案评审（`concept_A_source_equation_plan_review_2026-12-15/ruling.md`）：修改后接受，不必复审，没有要作者决定的。
代码评审（`concept_A_source_equation_code_review_2026-12-15/ruling.md`）：改注释与测试后提交，不必复审，没有要作者决定的。
维护：concept A1。
作者 2026-12-15 让我先做细分测量（「好，先做细分测量」），看过结果后令我自主推进（「请你自主推进，遇到你不确定的问题交给 Fable agents 去决策」）。

## 1. 问题

- 实例 `x` 的一个 source `s` 给出 node `N x`（`N` 是到 node 的那串 view）。类型层为它存一条模板
  `fields: concept (N (c ?xs)) ⟹ concept s ⟹ N (c ?xs) = s`（`concept_type.ML` 的 `source_of`）。
- selector simproc 每次要把 `N x` 换成 `s`，都经 `at_source` 调 `at_source_fixed`：代入模板，再证 `concept x`、`concept (N x)`、`concept s` 来消两个前提。
- 测量依据（B 区 T7 基准：300 个 `domain` 实例，`where monoid = Zm add = Za`；B 区原样的 `Run_C7`，各段取 8 轮中最小）：
  - 计数（与负载无关）：fdu、Lp、D 三段各调 `at_source_fixed` 600、900、900 次（C 段 0 次）；改动之后这些调用全部直接取存下的等式，消前提的 0 次。
  - 时间：contrib/concept 7b775c2 原样与改动后的副本；数字见第 6 节。
  - 早先在别的副本上的细分（每段计时自身约 6 µs，机器有负载，只作方向）：三次 `concept_holds` 约占八成，把两个前提做成 cterm 约一成多。

## 2. 做法

- 判据（照 `kept_sources` 的注释的说法，"the two tests of at_source_fixed"）：source 的项与"path 上的 view 作用在实例上"两者的 hidden field 都是 True。
  - 实例无条件时，path 上的项都满足；实例有条件时，path 停在带 qualifier 的 view 上的也满足（view 的 hidden field 总是 True）。
  - 这两者只看项的头常量与常量 True，在用到这条 source 的任何地方都一样。
- 定义实例时（`define_instance` 的 `defined`），对每条新证出的模板，在定义所在 theory 的全局上下文 `ctxt2` 里调一次 `at_source_fixed`：
  - 结果没有前提（即上面的判据成立）：存这条等式本身（`Drule.export_without_context`，参数成为 schematic 变量），作为它的 `fields`；否则照旧存模板。
  - 没有前提就没有假设：`ctxt2` 里 `forward` 是 NONE、上下文不假设任何蕴含，假设只可能来自两个前提的 `Thm.assume`，而它们都已消掉。
- `at_source`：`fields` 不带前提时，把它代入到 `nx` 上直接返回（与 `node_equation` 用存下的 node 等式相同的做法），在判 schematic 变量、做 `fixing` 之前；
  否则照旧。`at_source_fixed` 不变，仍只从模板推。
- 所有 source 都照此办：写出的、经 major chain 的、family 成员的、由 node 等式推出的。
- 不是缓存：没有键、没有"在哪些 theory 有效"、没有回收；存的是在定义的 theory 里证出的定理。

## 3. 读 `fields` 的地方（都已核对）

- `at_source`：加上面那一个分支。`instance_equations` 经 `source_equation` 走它，带 schematic 参数的也直接取存下的等式，不再 `fixing`。
- `instance_equations` 本身只取结论的左边（`lhs_of` 先 `strip_imp_concl`），不受影响。
- `whole`（带名字的子句的实例）就是第一条子句的 source 的 `fields`，所以也可能不带前提；读它的 `whole_equation` 交给 C 区的
  `concept_instance.ML:1683`，那里用 `discharge`，没有前提时原样返回（`concept_instance.ML:950-952`）。
- 注释照改：`source_of` 的 `fields`、`instance_entry` 的 `whole`、`whole_equation`；`at_source_fixed` 的注释写明它只用于存着前提的 source。
- 别处读 source 只读 `term`、`path`、`origin`（`concept_instance.ML:1707`、`concept_import.ML` 的 `provided_elsewhere`）。

## 4. 代价与不受益的

- 推导不是新增，是挪了位置：每次声明本来就经 `instance_equations` 为每条存下的 source 推一次（`concept_instance.ML:1291-1294` → `concept_reasoner.ML:6555-6558`）。
  新增的只有 `instance_equations` 不取的那一条：没有 major parent 的类型上、路径为空的 source，每个实例至多一条。
- 类型层改约 20 行。
- 不受益的：
  - path 上的项（在 major parent 的 view 之下）就是一个有条件的实例：路径为空，或只沿 major chain 走；
  - source 的项的 hidden field 不是 True（如参数 `G`）。
- `forward`（"实例成立则 source 成立"的蕴含，`add_implication` 在定义之后才加上）给出的情形同样与上下文无关，但有意不做：
  它在 `defined` 之后才到，要让 `add_implication` 也写 `fields`；这种情形少见，T7 里没有，也没有量过。

## 5. 测试与测量

- 测试放在已有的实例上，不另造实例：`tests/Declaration/Node_Test.thy` 在 `instance_equations_are` 那一组之后加一条：
  `int.og3`、`cg.int`、`int.eer`、`ee.of`、`og.r`、`grp.res` 存下的各条 source 的前提数。
  测得 `[[0], [0], [0, 0, 0], [2, 0], [2], [2]]`；`int.eer` 的第一条是它自己类型上、路径为空的那条（`instance_equations` 不取它），我原先的预测漏了它。
  代码评审之后加上 `eeo.p`（有条件的实例），预期 `[2, 2, 0]`：
  - 不带前提的：`eeo.p` 在 `od` 处，是有条件的实例停在带 qualifier 的 view 上；
  - 带两个前提的：项在 major parent 的 view 之下是参数的（`ee.of` 与 `eeo.p` 在 `v` 处、`og.r` 在 `ord` 处、`grp.res`），
    路径只沿有条件的实例的 major chain 走的（`eeo.p` 在 `ee` 处、`grp.res`；`grp.res` 两条理由都占）。
- "与改动前相同"由已有的测试守着：`instance_equations_are`（每条等式的命题、没有假设与自由变量、selector simproc 给出同一条）、
  `Instance_Test.thy:195-230` 与 `Family_Test.thy:63` 的 `expect`、`Node_Test.thy` 里各处的前提数，`forward` 的路由
  （`Instance_Test.thy:238-249`、`Core_Test.thy:306`、`Core_Test2.thy:288`）。
- 十一个测试 session 照旧通过。
- 时间：第 6 节。预测：fdu、Lp、D 三段各少约 25 到 40 ms（每次推导约 40 µs 以上，600 到 900 次）。

## 6. 测得的时间

T7 基准，B 区的 `Run_C7`；各段 8 轮取最小；单位 ms；"改动前"是 contrib/concept 7b775c2 原样。

- `source_equation` 在各段里花的总时间：副本 `concept_A_prototype/srceq_base_t` 与 `srceq_v2_t`，只在 `source_equation` 外面加了计时；
  各跑两次，表里是留在 `bench7/run_c7.out` 里的第二次（第一次的输出被覆盖，当时读到的是 30.5、37.7、31.8 对 4.4、5.9、6.1，相近）：

  | 段 | 调用次数 | 改动前 | 改动后 |
  |---|---|---|---|
  | fdu（声明 `fdu`） | 600 | 32.4 | 4.3 |
  | Lp（声明 `Lp`） | 908 | 38.3 | 5.8 |
  | D（合并两个 theory 时补全） | 906 | 36.0 | 5.4 |

  改动后每次约 6 到 7 µs（查 source 与代入），改动前约 40 到 54 µs。
  调用次数比第 1 节的 `at_source_fixed` 多出的几次，是查了却没有 source 的项。

- 各段的总时间（不计时的副本，改动前后交替各跑三次，负载低于 6 时开始；三次的最小值）。
  "改动后"一栏是方案评审之前的副本 `srceq_new`（捷径在 `at_source_fixed` 里，不在 `at_source` 里）；在不带 schematic 变量的项上它与定稿做同样的事：

  | 段 | 改动前 | 改动后 |
  |---|---|---|
  | fdu | 129.3、131.7、129.6 | 105.3、103.2、106.9 |
  | Lp | 193.2、193.9、193.3 | 175.2、177.9、171.4 |
  | C（合并 A、B，不调 `source_equation`） | 27.3、25.9、26.2 | 33.7、31.9、34.2 |
  | D | 203.7、199.3、197.4 | 202.5、199.8、189.2 |

  - fdu 少约 25（19%），Lp 少约 18（9%）。
  - D 的总时间逐轮单调变慢（第 1 轮约 200，第 8 轮约 260），最小值总是第 1 轮，每次运行只有一个样本，看不出省下的部分；
    上一张表直接量到 D 里的 `source_equation` 少了约 26。
  - C 的最小值改动后多约 7：改动前只有第 1、2 轮快（约 26），第 3 到 8 轮两边都约 33；C 里几乎没有垃圾回收，也不调 `source_equation`；
    类型层的数据合并只按名字合并表，不比较存下的等式。原因没有找到。
