# concept 的 Agent readme：各计划文件里共用的规则与注意事项

- 本文件把 Isabelle feature `concept` 的各计划文件里散着的、每个会话都可能碰到的规则与注意事项收在一处。
- 2026-11-30 由一个 agent 照作者的命令整理（作者：「把各个计划文件中的公共规则、注意事项提取到一个专门的文件」）；文中的行号都是这一天的。
- `CONCEPT_A_IMPLEMENTATION_KICKOFF.md` 还在往中间加条目，指向它的行号会往后移；对不上时按引文搜。
- 自 2026-12-12 起，设计以八份最终设计文件为准：`CONCEPT_DESIGN_INDEX.md`（入口与术语表）与 `CONCEPT_DESIGN_{A_DECLARATION,T_TYPE_LAYER,B_REASONING,C_INSTANCE,D_NOTATION,E_IMPORT,R_RELATION_ENTAILMENT}.md`。
  各份 `CONCEPT_*_PLAN.md` 已冻结（标题行写着以哪份为准），不再改，只留作来历、测试与测量的记录；新的决定由各区的会话手写进对应的最终文件（只写设计），来历记在各自的备忘里。
- 本文件只指路：每条后面写着出处（文件、节、行号，指的是冻结的计划）；与最终设计文件不一致时以最终设计文件为准。
- 什么时候读：开工前通读一遍；拟用户可见的文案、提一个名字、改计划文件之前，再读第 1、2、3 节。
- `CLAUDE.md` 的规矩（不凭猜测、评审流程、构建与提交要下令、计划手改、讲话从零讲起等）每个会话本来就有，这里不重复，只收计划文件对它们的补充。
- 写法：「」里是作者原话；时刻都是 UTC；文件都在 `ai-artifacts/` 下；"公共文件"指 `CONCEPT_PLAN_INDEX.md`（各计划自己的叫法）。

## 1. 用户可见的文案

### 1.1 谁批、能改什么

- 新的用户可见文案要作者逐字批；改已批的文案也要他批。
  出处：`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :2197、:4435。TAT 给 agent 看的提示同样"待拟、待作者批"（`CONCEPT_TAT_NOTES.md` :257、:277）。
- D 区文件写明：已批的文案在它仍然为真的情形里一字不改，新情形只加变体（`CONCEPT_D_NOTATION_PLAN.md` 10.1 :1792）。
- 已批文案与后来定的规则不符（缺引号、仍把字段叫 parent）时，各区会话先列出、逐句请作者批改，不自己改；他批之前代码里的文案不动。
  出处：公共文件第 0 节 :135、第 10 节 :445。
  - 例外（concept A1 提，作者「好」）：A 区与类型层已批文案补引号由 concept A1 照他定的读法补，改过的列成表留他过目（公共文件 :142-143）。
- 单复数两版的文案一起报批（`CONCEPT_B_FACT_PLAN.md` 11.2 :1828）。
- 报批的文案放在一轮的最后一条消息里、停下来发（干活中途发的文字到作者那边只剩概述，`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :4432，concept A1 的记录）。
  每句只印一次，放进代码块；不再另写一遍加粗的行内文字【作者 2026-12-06 在会话 concept D 里「为什么你总是同一句话打印两次？不需要」】。

### 1.2 格式

- `⌂` 表示附位置（`Position.here`）：PIDE 里是红线，批构建里印成 `(line N of "file")`；不手写行号，不复述操作数。
  出处：`CONCEPT_D_NOTATION_PLAN.md` 10.1 :1664；`CONCEPT_A_DECLARATION_PLAN.md` 10.1 :1020。
- 已批例句里引号中的名字、项、类型是例子，用的时候填实际的（`CONCEPT_A_DECLARATION_PLAN.md` 10.1 :1055）。
- 句末不带句号：concept 的所有报错，多行的每一行行末都不带；同一行里两句之间的句号保留。
  - 例：`… not defined yet. Move "add" before "ord"`。
  - 作者 2026-11-18「可以统一没有句号结尾」，范围「建议 concept 的所有报错」（公共文件 10.1 :442）。
- 双引号的现行规则：会有断句歧义的地方必须加，没有歧义的地方可加可不加。
  - 作者 2026-11-23 02:52「让我更正一下，没有断句歧义的地方不需要加引号。」公共文件写明以它为准（10.1 :452-453）。
  - 同一条消息的例子：句子里的 `the field "carrier" of "int.ring"`「这里都可以」；单独成行的 `carrier⌂ = UNIV` 里的值「这里不用加引号」（:454）。
  - 此前的规则是 2026-11-22 15:15 的「meet，magma 这些都要加双引号（一般地对所有文案都要这样）」（:444）。
- 怎样判断歧义：把句子当一句英文读一遍，名字会被读成普通单词、或看不出名字从哪儿到哪儿的地方加双引号。
  - 名字的样子本身不像英文单词的（带点的 `int.group`）不用加；不按"哪一类名字"机械地分。
  - 作者 2026-11-23 07:37「一般地对你所有的文案，会引起歧义的地方一定要加双引号啊」；07:58 对上面这个读法「对的」（公共文件 :455-459）。
  - 错的例子：草稿 `Cannot give more⌂ to int.group: …`，作者「"give more" 你不觉得读起来很怪的吗？」。
  - 对的例子（他自己写的）：`Cannot assign the field "more"⌂ to int.group, a member of a family "int", because …`（公共文件 :456-459）。
- 值与项也加引号：作者 2026-11-23 02:39「值与项也要加，任何 Isabelle term 都要加，因为中间可能会有空格」（公共文件 :447）。
  - 同一条消息：已经在引号里的不再加；参数名加，如 `"sub.monoid" has the parameters "G", "H"`；"the monoid part" 里的 concept 名可以不加（:447-449）。
- 句子里的类型加引号，候选列表里单独成行的项不加：作者 2026-11-23 02:50「句子里的类型也加引号 要加引号，候选列表的行 不要」。
  出处：`CONCEPT_D_NOTATION_PLAN.md` 10.1 :1809。例：`Annotate an operand with "'a"`、`the type "?'a" of its operands`。
  - 公共文件 :444 的半句"候选列表里单独成行的项与类型、mixfix 标注不属于这一条"是 concept D 此前的读法，它当时把句子里的类型也算在外（D :1808）；
    句子里的类型由这一条改为要加，候选列表里单独成行的项与类型、mixfix 标注仍不加（D :1809）。
- 哪些算名字、单独成行的行怎样处理，由各会话自定（作者 02:39「1. 哪些算名字你可以自决」「5. 你可以自决」，公共文件 :450）。
  C 区的做法（如 `⌂` 写在后引号的后面）在 `CONCEPT_C_INSTANCE_PLAN.md` 10.1 :1016-1020。
- 单复数照个数算出来，不写 `(s)`；is/are 同样照个数算。
  - 作者 2026-11-18「单复数必须手动计算，不能写 `(s)`」（`CONCEPT_OWN_TYPE_PLAN.md` 3.11 :889；`CONCEPT_D_NOTATION_PLAN.md` :1799）。
  - 例：次数是 1 时印 `1 time`（`CONCEPT_B_FACT_PLAN.md` :1369）；目标数是 1 时印 `1 goal`（`CONCEPT_FACT_CACHE_PLAN.md` :747）。

### 1.3 措辞

- 叫用户去做什么的那句以 "Please" 开头（`Please annotate "G" with its type`）。作者 2026-12-05「统一加」；已批的句子由各区列出、逐句请他批改。出处：公共文件第 10 节"叫用户去做什么的那句"一条。
- 报错不猜用户想用哪个结构或哪个项，只说事实与写法（作者 2026-12-04「我建议你别假设用户的意图，太危险。」）；一段报错里不重复信息（作者 2026-12-05「我只是叫你别重复信息，不是叫你紧凑」）。出处：`CONCEPT_D_NOTATION_PLAN.md` 10.1 的通用规则。
- 内部的词不进用户可见的文字：view（视图）、mapping；leaf 等同样不用（leaf 一类是类型层会话的引申）。
  - 出处：作者 2026-11-11 定（`CONCEPT_A_DECLARATION_PLAN.md` 10.1 :1043；`CONCEPT_OWN_TYPE_PLAN.md` 第 1 节 :401）。
  - 作者 2026-11-23 09:36「注意"视图"是内部概念，对外部我们说的应该是 parent 或者字段之类」（公共文件 :131-132）。
- 对用户：parent 只指第一个不带名字的那一项，带名字的项都叫 component（复数 components）。
  - 例：已批的 `The first parent has no name; every later parent and every assumption has one`
    改成 `The parent has no name; every component and every assumption has one`（作者 2026-11-23 11:11「#1 批准」；`CONCEPT_A_DECLARATION_PLAN.md` 10.1 :972）。
  - 报错、warning 与打印里原来说 field 的，2026-12-06 起一律说 component，只换单词【作者 2026-12-06 约 02:14 UTC「确认 把 field 统一改成 component，只改单词」；公共文件第 10 节 :493】。
- 给字段写值，英文说 assign，不说 give。
  - 作者 2026-11-23 07:37 至 07:58 之间「你为什么总喜欢说 "give" 这里恰当吗？」「别的你用 "give" 的地方也要自查一下，我一直都觉得很怪了」。
  - 例：`… but the given value …` 改成 `… but the assigned value …`；`… 2 given, 1 expected`（说写了几个类型参数）他同意不改。
  - 出处：公共文件 :460-462；`CONCEPT_A_DECLARATION_PLAN.md` :1152-1154。
- 语法错误：concept 命令自己的语法出的错报 `Bad syntax`，并给出正确写法的例子；Isabelle 自己的子语法内部出的错保留 Isabelle 的报错。
  - 前一种：`=`、项与项之间的 `+`、名字后面的 `:` 与 `::`、`where` 与它的各条、`assumes` 与 `and`、假设的名字。后一种：mixfix 标注、类型参数里的 sort、attribute 的参数、`(is …)`。
  - 作者「我建议类似这种情况直接统一报错：Bad Syntax, 然后把正确的语法实例给出来」；2026-11-23 08:18 对放宽"一律"答「按你建议来」。
  - 出处：`CONCEPT_A_DECLARATION_PLAN.md` 10.1 :1057-1063；`concept_instance` 共用这些例句（`CONCEPT_C_INSTANCE_PLAN.md` 10.1 :1010）。
- 不说 index、subscript；对用户说 write the structure、written without a structure（公共文件 :224；`CONCEPT_D_NOTATION_PLAN.md` :1798）。
- 文案末尾不加最后用到的规则：作者 2026-11-21 08:52「不需要加 “The last rule it used is...” 别的地方也不需要加这句」。
  出处：`CONCEPT_B_FACT_PLAN.md` 10.1 :1371。
- `[concept_intro]`、`[concept_extraction]` 的拒绝文案里不印整条规则，写 `your rule`：作者 2026-11-28 08:26:23「建议别把 the rule 全都答应出来，可能会很长」。
  用在哪些句子上，他 09:14:37「交给你自决了」（`CONCEPT_FACT_ENTRY_PLAN.md` 3.4 :417-418、:436-438）。
- 可读性先于紧凑：对一版把冲突压成"每处一行"的报错，作者 2026-11-21 13:14「你这优化的人类根本看不懂了。求你别过度！可读性是基础要求！」。
  出处：`CONCEPT_C_INSTANCE_PLAN.md` 10.1 :1259（日期据这份计划 2026-12-02 改写之前那一版 :1379-1380 的前后文：在 11-21 08:45 与 11-22 05:24 之间）。
- 例句里印出的类型一律是全名 `C_scheme`（作者「我建议始终打印 scheme 表达，不用 int group」，公共文件 10.1 :440）。取消 record extension 之后要变，见第 8 节。

## 2. 术语

- 词义以公共文件第 0 节的术语表为准（公共文件 :117；各区文件头都这样写）。
- 每个术语固定一个英文写法，写在术语表的括号里；代码、注释、英文文档一律用它（作者 2026-11-15，公共文件 :119）。
- 行文里只用英文的词（作者 2026-11-15，公共文件 :119、:223、:240）：
  - notation（不说"记法"）；type pattern（不说"类型模式"）；trigger head、trigger payload（不说"载体""载荷"）；static notation table（不说"静态表"）。
- 说 syntactic、syntax，不说"句法"（作者 2026-11-16，公共文件 :210）。
- parent 只指 major parent，即 header 里第一个不带名字的项；header 里带名字的项一律叫字段（field）。
  - 作者 2026-11-23 10:03「我建议把 non-major parent 叫作 field，因为实际就是一个 field 只不过类型/constraint 是 a concept」「而 parent 始终只明确地指 the major parent」。
  - 这是计划里的词；用户可见的文字（报错、warning、打印）里这个词是 component，见 1.3【作者 2026-12-06 约 02:14 UTC；公共文件第 10 节 :493】。
  - 单指类型是 concept 的那种字段时，用描述的说法"类型是 concept 的字段"，不另造名词（concept A1 的读法，公共文件 :128-129）。
  - 旧文里的 non-major parent、带 qualifier 的 parent、带名字的 parent 照此读，不逐处改；新写的文字用新说法
    （concept A1 提的做法，已报作者；公共文件 :121-134）。
- 类型是 concept 的字段的那条规则叫"字段 `ord` 的规则"；parent rule 只指第一个 parent 的那条。
  - 作者 2026-11-23 11:17「赞同叫"字段 ord 的规则"」（公共文件 :138-141）。
  - 例：`ordered_group ?S ⟹ order (ordered_group.ord ?S)` 是字段 `ord` 的规则；`ordered_group ?S ⟹ group ?S` 是 parent rule。
- "视图（view）"是内部的词，指投影常量 `C.q`；代码里的名字 `View`、`views` 不改（公共文件 :131-132）。
- `'a group` 这种不带 `_scheme` 的类型名叫"类型缩写"，不叫"短名"；"短名"指体内的短标识符。
  出处：公共文件术语表 :148；`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :284。
- 不再用的词（箭头后是现在的说法；没写文件名的行号都在公共文件的术语表里）：
  - 叶子 fact、叶子 concept（英文 leaf fact、leaf concept 也不写）→ 实例自己的规则、实例的裸名 fact、实例所声明的 concept（:160）。"叶子"一行本身仍有效。
  - instance constant、concept function（作者未批）→ 前者不设术语、直说；后者说带参数的实例（parameterized concept instance）（:171-172）。
  - 链常量（作废，:176）；deriving rule（退役，:179）。
  - `implications`、`concept_implications`（2026-11-23 起不再有，:194）；extraction rule 的段名（2026-11-23 去掉，:202）。
  - dynamic notation table、priority（2026-11-22 作废）、contextual notation table（2026-12-03 起不再用）→ 一个位置上的来源列表：notation 的来源只有写出来的标记与所在块的结构（公共文件术语表这三行；`CONCEPT_D_NOTATION_PLAN.md` 6.3.7）。
  - attribute `[import]`、`[export]` → `[concept_export]`；`[import no]` 删去（:189、:495）。
  - installation、安装、reactivation、重放 → import、导入（作者 2026-11-10，:218）。
  - `if` 子句的展开叫"展开 `if` 子句"，不叫导入（`CONCEPT_INSTANCE_CONTEXT_PLAN.md` :274）。
  - 导入的过滤条件 F1、F2（2026-11-22 取消，:220）。
  - `C_axioms`、`sub_axioms` → `C_axiom`、`sub_axiom`（作者 2026-11-23 16:30「group_axioms 要改名 group_axiom」；2026-11-24 04:59 对实例上下文，:190、:286）。
  - opening the defining context、"清单"、`concept activation`、`[concept_dest]`（`CONCEPT_DEFINING_CONTEXT_PLAN.md` :126-131）。
  - Config 选项 `concept_fact_user_limit` 已完全删除，由目标数的上限取代（`CONCEPT_FACT_CACHE_PLAN.md` :24-25、:732）。
    作者 2026-11-30 02:22:02「但如果要取消的话，要完全删除，而非设置了之后报错」。
- "激活"有新旧两个意思：A 区 2.3 标题"打开 concept 时不激活"与公共文件第 9 节里的"激活"是旧的，指给 lemma 造本地副本。
  现在的"激活"是 assumption destruction 的第二阶段（公共文件 :198）。
- 激活列表的元素叫"激活列表里的一条"，不叫"项"；"项"只指 term（如结构项）与编了号的要点。`C t` 里的 `t` 叫"结构项"，不单说"结构"。
  作者 2026-12-05 14:38:46 UTC 在会话 concept B1 里「赞同。且如果你的同事有误用的话也要纠正」（公共文件术语表"激活列表里的一条"一行）。
- selector Simpset 化简一个命题之后的命题叫 selector-normalized form；此前各计划写的"形式""化成形式"作者没有批过，改用这个词。
  作者 2026-12-06 03:15:13 UTC 在会话 concept B2 里「建议把术语改为 "selector-normalized form"」；写法（每一节头一次写全称，之后可简作 form）在公共文件术语表同名的一行。
- 一条 concept fact 的去处分开说，不用笼统的"登记"：进 intro table、挂 `[intro!]`（`CONCEPT_DEFINING_CONTEXT_PLAN.md` :122-124）。那里列的第三种"作 notation 的来源"已取消：concept fact 从不是 notation 的来源（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 第 1 节）。
- Isabelle 的 higher-order pattern 指好的那一类（`pattern.ML:380`），不要拿它叫"以 schematic 函数变量为头的项"（公共文件 :241）。
- "顶替"的英文写法是 displace，不叫 rebind（rebind 留给"改绑"）：concept D 2026-11-22 照作者当日的授权自决，作者本人没有单独批。
  出处：`CONCEPT_D_NOTATION_PLAN.md` 11.3 :2246；公共文件 :227。公共文件 :119、:491 说它"尚未批""还没定"，是这之前的文字。
- 计划里单独出现的"A1"有时指 A 区评审的第 1 条意见，有时指会话 concept A1，看上下文（公共文件"约定" :64）。
- 会话的名字：
  - 原来叫 unary concept 的会话 2026-11-21 改名 concept D，原来的 concept D 已退出（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :5571）。
  - concept maintain 与 concept E 是同一个会话（公共文件 :113）。
  - concept B 2026-11-27 05:22 分成两个：它自己之后写代码，叫 concept B1；它的 fork 写计划，先叫 concept B discussion。
    2026-11-28 约 12:58 这个 fork 又分成两个：原来的 transcript 成了会话 relation entailment，新的叫 concept B2（`CONCEPT_FACT_CONDITION_PLAN.md` :33-34）。

## 3. 决策怎样记、谁能定什么

- 每条标【已定】（作者已批）或【提案】（写这一条的会话提出、作者尚未表态）（公共文件"约定" :61）。
- 各文件另有几种标法，标着它们的都不是作者逐条批的：
  - 【concept B 的设计】（`CONCEPT_B_FACT_PLAN.md` :7）；【实现】【concept A1 定】（`CONCEPT_FACT_SEARCH_PLAN.md` :24-28）。
  - 【自决（作者 … 授权）】（D 区各节标题）；【自决，小组 编号】【待定】【待核】（`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` :9-13）。
  - 【已定：作者提出，concept B 赞同】（作者以建议或问句提出，concept B 赞同，作者此后没有改口）、【concept C 定】（作者授权之下由 concept C 定）（`CONCEPT_INSTANCE_WHERE_PLAN.md` :6-7）。
- 引作者的话要逐字，带日期与 UTC 时刻；问句不能写成定论；会话提出而作者没有明确批的，写明是谁提的。
  出处：`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :284；公共文件 :106。
- 时刻先查（`date -u` 或转录），不按记忆估；那份文件记着一次把 11-18 的裁定错写成 11-19（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :284、:2198）。
- D 区文件里有一批日期是本机时间（UTC+8）的会话日，不是 UTC 日期：6.1 到 6.5、5.x、7.x 里标 2026-11-14 的，与全文标 2026-11-15 的。
  与别的文件对日期时要留意（`CONCEPT_D_NOTATION_PLAN.md` :19-20）。
- 作者常在发出后几十秒内改发同一条消息，文字与时刻都取最后送达的那一版（`CONCEPT_FACT_SEARCH_PLAN.md` :30）。
- 别的会话转来的"作者已定"，写进计划之前在那个会话的转录里核原话，转录要带上插队消息。
  - 写明核过没有，如"concept C 在它的转录里核过""concept B 没有核它的转录"（例：`CONCEPT_B_FACT_PLAN.md` :1359-1360）。
  - 出处：`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :179、:2198、:5572。
- 公共文件第 11 节里由别的会话登记的跨区条目：照例向作者核实，不以该条为批准（公共文件 :472、:480）。
- 作者的授权是按会话、按事给的，不是长期规则。
  - 类型层的会话提议把授权写进 memory，作者「否决。我是针对 agent 逐案例给授权的」（`CONCEPT_OWN_TYPE_PLAN.md` 0.1 第 42 条 :311）。
  - 「交给你自主决定」只就那一件说，不要读宽（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :2666）。
- 有授权时，能自己定的以授权的话为界。两个例子：
  - concept A1 记的它对 `concept_fact` 算法的范围：只属于读法或实现的定了再报；改变用户写什么、看到什么的，和给用户看的文案，仍请作者定（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :639）。
  - 给类型层会话的原话「与具体实现相关的，在不改变需求与我的决策的前提下，你可以自决」（`CONCEPT_OWN_TYPE_PLAN.md` :311）。
- 有自决授权的会话，下面这些动作仍要作者下令：构建、提交、开工写代码、改别的会话的代码。
  - 这是 concept D 记的它在作者 2026-11-22 授权之下的界线（`CONCEPT_D_NOTATION_PLAN.md` :2054）。
  - 一例：`concept_instance` 的原型要等 concept A1 与 concept B 的原型写好再开工，作者 2026-11-23 07:56 对 concept C：
    「我不是跟你说过了要等 concept A B 吗？」（C 区计划 2026-12-02 改写之前那一版 :13，存在 `concept_unary_C_probes/CONCEPT_C_INSTANCE_PLAN_before_no_extension_2026-12-02.md`；改写后的计划不再记这一句）。
- 凡是"用户因此得不到什么"的限制都是设计元素，要明确请作者定；不能当参考意见带过去，更不能写在"没有需要您定的事"下面。
  实现上的方便不是限制的理由（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :2998）。
- 功能上的代价每条都要作者亲自签；agent 不替他接受，也不由 agent 来判什么算少见。
  - 2026-12-06，会话 concept B1：05:22:33「功能性上的代价需要能 justify 此功能性上的缺口很罕见，只在不合理的情况下出现」；
    05:51:28「无论如何，请一定让我明白最后你给功能性上带来的代价。每条代价都必须我亲自签收」。
  - 2026-12-10，会话 concept B1：16:59:38「可以牺牲的：step limit 的边缘情况可自动推倒的，schematic variables 的实例化顺序/结果等」；
    16:59:57「我奉劝你不要妄图定义什么是罕见」；17:00:10「你以为的罕见可能是未来大量使用的场景」；
    17:00:25「你拼命想守住的可能是毫无意义的东西」；17:00:35「请你从正常的理性直觉去判断」。
  - 读法【concept B1 与 concept B2 的，concept B1 在向他确认】：每一处功能上的差别照常理判断，用户照常理会期待的就保住；
    一处损失只有属于他接受过的那几类才可以留下、摆给他签；别的损失设计掉，有不丢东西的做法就取它；
    "少见"不是 agent 可以替他下的判断；也不为守住一个不是他定的机制或小优化而丢功能。
  - 受托替他做决定的 agent 接受的功能损失不算他的签收，照样拿给他（他 2026-12-10 16:36:08「…代价要我来签」）。
  - 起因：concept B1 2026-12-10 的一份设计稿列了八件要他签或确认的损失与代价，他 16:54:25「…你的各种设计难道不是在疯狂牺牲功能吗？」。
- 作者不亲自读整份计划：整份计划交计划评审，只把要他决策的问题拿给他。"整份设计你还没有看过"不是一件要他定的事。
  - 作者 2026-12-11 09:09:22 UTC 在会话 concept B1 里：「我想你忘记了我们的工作流程。我是不会亲自读整份计划的。只需要把需要跟我决策的问题跟我决策了即可。这份计划是交给计划评审的」。
  - 09:13:29 他令把这一条写进 `CLAUDE.md` 方案评审那一部分（「否决记忆，这一点应该写进 CLAUDE.md 的方案评审那部分。要简洁，用英文写」），concept B1 写了一句，没有提交。
- 反过来，实现层面的取舍不要拿去问作者；自己定，定不了就自己起 Opus 小组讨论；拿出来的必须是优雅的做法（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :2826）。
  - 作者 2026-11-27：「这是一个实现上的问题，有很多方法都可以解决。当然你必须用优雅的方法。你的做法 B 太笨了。」
  - 接着：「这种问题本应该你自己找到优雅的做法。本不需要来打扰我的。如果你自己敲不定应该自行 run Opus agent team 讨论的。」（同文件 :2824-2825）
  - 作者 2026-11-29 11:34:23「求你有一点主动性，不要把一切都推给我，求你自己多想一想」（`CONCEPT_FACT_CONDITION_PLAN.md` :481-482）。
  - 作者 2026-12-15 02:00:28 UTC 对会话 concept B2（它自己定了 B 区文件 32.6 里一处实现层面的取舍，又单独报给他）：
    「这种问题需要上报给我吗？我当时不是说你不决的可以先交给 Fable agent 去决策，Fable agent 认为必须我介入的再上报给我吗」。
    02:02:41 UTC：「别写 memory，可以写入项目文件之类的」。
  - 读法【concept B2 的】：定得了的自己定；定不了的交 Fable agent，提示不带倾向；只有 Fable agent 认为必须他介入的才拿给他。
    自己定的与 Fable agent 定的写进文档、标明谁定的，不逐条向他报。偏离他明说过的设计、给用户看的文案、功能上的代价仍归他（本节与 1.1）。
- 评审之后，意见里不需要和作者讨论的由会话自决：照裁判的裁定改，改完送复查，做了什么报给他，不先逐条请他同意；需要和他讨论的，一条一条讲给他。
  - 作者对会话 concept E：2026-12-07 05:16:44 UTC「不需要跟我讨论的我交给你自决，否则请一条一条讲」；2026-12-10 14:36:59 UTC，对第二轮代码评审的改法，同一句。
  - 2026-12-11 10:03:52 UTC 许写进本文件、不进 memory：「工作方式你可以写进 AGENT README 但不要写入记忆」。
  - 读法【concept E 的】：要讨论的，是改变设计、改变用户写什么或看到什么、带来功能上的代价、或给用户看的文案的意见；注释、测试、实现上的整理不用讨论。
    它放宽了 `CLAUDE.md` 评审流程里"每条意见与改法都告诉作者、他同意之前不改目标"那一句，只对不用讨论的那部分。
- 回答一个设计问题或提建议之前，先查作者已经定过什么：这个对象的，与受同一条规矩管的相邻对象的；压缩或换模型之后尤其如此。
  - 查哪里：各计划文件；concept B 区另有决策清单 `concept_B2_decision_ledger_2026-12-10/ledger.md`，
    与前向、后向的考古 `concept_B2_forward_backward_archaeology_2026-12-10/synthesis.md` 连同它的两份核对（都不提交，只在本机）。
  - 找到的决定带着时刻与原话并排写出；记录里的规矩只定在一处时，问作者它是否也管别处，不另提新方案；没有新的事实不改口。
  - 起因：concept B2 2026-12-10 凭压缩后的摘要从头推，一小时内换了三次建议，还说一处损失"从没摆到你面前"，而那些都讨论过、定过。
    作者 06:16:05「我的决策都已经定好了，都在你的历史记录里，只是你单方面忘了一切！」；
    08:13:39（此后两次改发）「我感觉之前我们辛辛苦苦得到的讨论结论到了你这里就全他妈都忘了！」。
  - 作者 2026-12-10 13:02:18 许写进本文件、不进 memory：「否决此 memory，但你可以写到 AGENT README 里」。
- 请作者定事时，先用一句话说清在讨论什么，从零讲，例子每一行都写出来，不用代号。
  - 作者的话：「R3 R4 是什么？求你耐心一点！」（2026-11-19）；「提醒我一下你在讨论什么问题？」（2026-11-26 14:24:54）；「你这个例子很烂，我看不懂」。
  - 出处：`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :261、:2668、:2737、:4250-4251。
- 新定的决定写进计划之前要作者准许，并记下许可的原话与时刻（例：`CONCEPT_B_FACT_PLAN.md` 文件头逐批记的许可 :7-68）。
  每次的许可只管那一次，不是长期的（`CONCEPT_DEFINING_CONTEXT_PLAN.md` :32）。
- 写完之后自己通读，再 run Opus agent proofread，查有没有决策落下或漂移。
  出处：作者对 concept B 的多次命令（`CONCEPT_DEFINING_CONTEXT_PLAN.md` :15-30）；对 concept A1（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :257）。
- 新的决定另起一行或另起一条，不往长行后面接（公共文件 :108）。
- 删掉的条目编号不复用、不重排，免得别处的引用跟着变（公共文件 :513；`CONCEPT_C_INSTANCE_PLAN.md` :783）。
- 计划文件只手改：用 Edit 的 `replace_all` 改时刻也不合规矩；用 sed 改会被权限拦下（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :643、:3711）。

## 4. 文件与代码的分工

- 冻结的主计划 `CONCEPT_UNARY_PLAN.md` 不改，只作查旧文字用；唯一的例外是 2026-11-21 加在它第 1 行的冻结说明（公共文件 :5、:103-104）。
- `CONCEPT_FACT_SEARCH_PLAN.md` 2026-11-26 起冻结，已实现的搜索仍以它为准；往后的事写在 `CONCEPT_FACT_CACHE_PLAN.md`（`CONCEPT_FACT_SEARCH_PLAN.md` :1-7）。
- 公共文件不设专人维护：哪个会话让作者定了影响它的事，哪个会话自己改对应的条目，写明日期和出处（作者原话与 UTC 时刻）。
  作者 2026-11-21 05:28「全部同意」（公共文件 :105-107）。
- A、B、C、D 区文件由各区自己的会话维护（作者 2026-11-20「由各自的 agents 维护」，公共文件 :103）。
- E 区文件由 concept E 维护；别的会话有影响 E 区的裁定或发现，告诉它（公共文件 :112-113；`CONCEPT_E_IMPORT_PLAN.md` :8）。
- 专题文件的维护者（照各文件头）：
  - concept A1：`CONCEPT_TRUNCATE_CONG_PLAN.md`（:5）、`CONCEPT_FACT_SEARCH_PLAN.md`（:20）、`CONCEPT_FACT_CACHE_PLAN.md`（公共文件 :31）；`CONCEPT_BLOCK_NOTES_PLAN.md` 是它写的（:3）。
  - concept B2：`CONCEPT_DEFINING_CONTEXT_PLAN.md`（:14）、`CONCEPT_FACT_ENTRY_PLAN.md`、`CONCEPT_FACT_CONDITION_PLAN.md`（后两份的 :3）。代码归 concept B1。
    `CONCEPT_DEFINING_CONTEXT_PLAN.md` 是 concept B 写的；"assumption destruction 怎样停"的设计归 concept B1，它定的由 concept B2 写进那份文件（:14）。
  - concept C：`CONCEPT_INSTANCE_WHERE_PLAN.md`（:4）。concept 0：`CONCEPT_NO_EXTENSION_PLAN.md`（:3）。
  - concept D：`CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md`（:3）、`CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md`（:15-16）。
  - 类型层计划、分册与 TAT 笔记的维护者见第 9 节。
- 不要删形如 `<!-- 冻结主计划 … 第 N–M 行 -->` 的注释，对照工具 `concept_plan_split/audit.py` 靠它定位（公共文件 :62）。
- 节号沿用冻结主计划，各处写的"见 5.3"指同一个节号；它在哪个文件，查公共文件开头的表（公共文件 :37）。
- `CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md` 第 2 至 8 节只为备查，不要照它们动手（该文件 :12）。
- 代码，原型阶段（公共文件第 9 节 :338-368）：
  - 各会话各写各的文件；命令要调后加载的代码时经 Pure 的 `Hooks` 实例；稳定后由 concept A1 并回，各区核对自己那部分（:338-344、:367-368）。
  - concept A1：`concept_type.ML`、`concept_package.ML`（`concept` 命令、每个 concept 的数据、命名 target）、`concept_search.ML`（搜索）（:340、:345-361）。
  - concept B（2026-11-27 起由 concept B1 写代码）：`concept_reasoner.ML`（2026-12-01 之前叫 `concept_intro_table.ML`，`contrib/concept` `40f3dd0` 改名；结构 `Concept_Reasoner`）、`forward_loop_detection.ML`（2026-12-02 起，`96e1a22`：向前用的规则的循环探测）、`concept_fact.ML`（intro table、匹配、激活与 assumption destruction、`prove`、`name_of` 等）（:351、:360-362）。
  - concept C：`concept_instance` 命令的流程，类型层给的几样归 concept A1（`CONCEPT_C_INSTANCE_PLAN.md` :18-19）；concept D：`concept_notation.ML`；C、E 区各放自己的文件（:342）。
  - 各自往 `Concept.thy`、`ROOT` 加 `ML_file` 行之前，在会话间说一声（:366）。
- 互相告知的约定：
  - A、C 两区动 5.x 之前先告诉对方（公共文件 :99）。
  - concept B 动 5.x、第 9 节、类型层计划之前告诉 concept A1；concept A1 动第 7 节、分册第 2 节之前告诉 concept B（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :179）。
  - concept B 在 concept 的私有树里构建时，每次构建包在 `flock ~/.isabelle/Isabelle2026-concept/build.lock` 里（同文件 :4262）。
- 不碰的东西：
  - 共享树 `contrib/Isabelle2026`、ICSE27*（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :16、:3515）。
  - `contrib/light_locale` 的仓库与分支（公共文件 :377）；light_locale 私有树里未提交的改动属 Minilang Upgrading 会话（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :17）。
  - 别的会话的代码（如 dot_syntax）要作者下令才改（`CONCEPT_D_NOTATION_PLAN.md` :2054）。提交只暂存自己的文件（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :4269）。
  - Isabelle 源码的改动要作者点头（concept A1 记的规矩，`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :2197；例：公共文件 :315）。
- Minilang 依赖的东西：
  - Pure 的结构名 `Concept` 不能动（公共文件 :312）。
  - `Concept.concept_positions`、`Rule_Cases.concept_get`、xOF 用的三个钩子（`Concept.Fill_Premise`、`Concept.Copy_Rule`、`Concept.Iff_Premise_Count`，2026-12-09 取代 `Concept.rewrite_instantiated`）、`Induct.cases_candidates`、`Induct.induct_candidates` 的名字与类型保持稳定；
    要改先通知 "Minilang Upgrading" 会话（公共文件 :514-530）。
  - xOF 有两份（`rule_attributes.ML` 与 Minilang 的 `library/aux.ML`），逐字节相同、同时更新；改 Minilang 的代码要作者下令并通知 "Minilang Upgrading"（公共文件 :406-408）。
  - 改 `contrib/Isa-Mini/library/aux.ML` 之前先告诉 "Minilang Upgrading"，那个文件上有它未提交的改动（公共文件 :525）。

## 5. 跨区的设计与实现规矩

- Isabelle/ML 层的用户可信：调用 `global_form` 的包、往 intro table 登记规则的代码、调 assumption destruction 接口的代码，都假定守文档写明的契约。
  - 不加运行时的防御性检查；违约由内核兜底。
  - 作者 2026-11-12「Isabelle/ML 上的用户都是可信任的。我们要做的只是把文档/注释/代码写清楚。不需要像防贼一样做过度的安全设计」（公共文件第 1 节 :262）。
- 假设用户的行为合理：作者 2026-11-20 11:53「你必须假设用户的行为是合理的，是不会配置出故意有问题的场景的」（`CONCEPT_FACT_SEARCH_PLAN.md` :106）。
  同日 17:16「…切勿钻牛角尖，紧记我们假设一个合理的 intro table 环境」（同文件 :1346）。
- 不在 concept 的系统设计上做 hack，这类检查挪到 TAT：作者 2026-11-21 02:45「原则上我们不再在 concept 的系统设计上做 hack，而是把类似的检查移到 TAT 上」。
  出处：`CONCEPT_TAT_NOTES.md` 第 11 条 :154。要 TAT 做的事记进 `CONCEPT_TAT_NOTES.md`（:3）。
- 不过度设计：
  - 一项只为在证明开始之前报错的检查，作者 2026-11-22 09:23「这纯粹是过度设计」；对"错误要到证明里才暴露"，「这一点问题都没有」（`CONCEPT_C_INSTANCE_PLAN.md` :909）。
  - 作者 2026-11-22 15:29「那我觉得不用做了，别过度设计」（`CONCEPT_C_INSTANCE_PLAN.md` :570）。
- "少做"不是设计上的理由：推荐一个设计、或在几个设计之间取舍时，"改动少""少做一套机制""少动内核""现在先不做"本身都不算理由。
  为省事选的折中不取（搜两遍、失败后重搜或重启、能做三层只做一层）。取舍最终看的是功能、性能与代码实现的优雅。
  - 作者在会话 concept B2 里三次严厉批评：2026-12-01 15:01:05「这纯粹是偷懒！严厉谴责！」（那个会话把"多做一套机制"看得比"多做 extraction"重）；
    2026-12-03 02:11:24「你真的是有在理性判断吗？还是每次都只是往偷懒的方向给自己找借口？」；
    2026-12-07 15:21:04「纯粹是偷懒！严厉谴责！」（设计小组为了少动内核，把一次搜索分成两遍）。
  - 2026-12-08：那个会话跟着"现有材料上看不到收益"，建议试 condition 的结果的复用只做一层；他 10:51:18 问「为什么只做第一层呢？」，
    11:00:27「三层都做有什么困难吗？不是最自然吗？」。那份材料其实量不出这种收益。11:33:56「最终的目的要考虑性能与代码实现上的优雅性」。
  - 怎样用：写推荐理由时逐条自问，把这条换成"这样省事"它还成立吗？成立就删掉，只留功能、性能、统一、可靠、优雅上的理由。
    说"材料上量不出收益"之前，先问这份材料量不量得出；量不出不等于没有。给设计小组与评审写任务书时写明："改动少"不作为取舍的理由。
  - 与上面"不过度设计"不矛盾：不为少见的情形加重机制仍然成立，但要拿出"少见"的证据，不能拿"省事"当理由。
  - 出处：会话 concept B2 的转录；作者 2026-12-08 11:37:13 让写进本文件（「可以写入这一项目的 AGENT README.md」）。
- 包内的证明不直接用系统的 simplifier：用固定规则的 rewrite（加 `rule`），或手动换掉规则集。
  作者「在书写 Isabelle/ML 的库的时候，直接使用系统库的 simlifier 是危险的！…」（`CONCEPT_OWN_TYPE_PLAN.md` 0.1 第 20 条 :284；公共文件 :277）。
- 把项印成文字、之后要被读回的，一律用 Performant_Isabelle_ML 的 `Roundtrip_Syntax`，不用 `Syntax.string_of_term`、`Syntax.pretty_term` 这类系统打印器。
  - 指的是：交给 Sledgehammer 的名字、生成的证明文字、存起来再解析的字符串。
  - 原因：系统印出的文字可能读成另一个项，比如略去的类型、关掉 `show_question_marks` 后不带问号的 schematic 变量、被隐藏的常量。`Roundtrip_Syntax` 只交出它读回过、确实是同一个项的文字，没有就交回 `NONE`。
  - 包里经类型层的 `Concept_Type.text_of`（印）与 `Concept_Type.read_text`（读）：都在 schematic mode 下，上下文绑定的变量改开下标，读时先用 `Roundtrip_Syntax` 的读法。`[[concept_fact "P"]]` 与 `[[concept_selector "t"]]` 都这样做（`contrib/concept` `edf6f72`）。
  - 只给人看的报错不在此列。让用户照着写的提示要不要保证读回，由该区自己定（2026-12-10 的审查里，C 区的两处定为不改）。
  - 起因：concept A1 的 Sledgehammer trigger 曾用系统打印器给 selector 等式起名，作者 2026-12-10 11:03:36「严重批评！类似的疏漏请派 an Opus agent 全面地查一下」；
    11:57:33 让写进本文件：「此事项仅是特定于 the concept work 的，应该写到项目的 AGENT_README.md 里」。
- 凡是走 simproc 的等式都必须有对应的 fact trigger：作者 2026-11-18 16:20「没错，任何走 simproc 的，都必须有 fact trigger 对应」。
  出处：`CONCEPT_A_DECLARATION_PLAN.md` :627；`CONCEPT_B_FACT_PLAN.md` :1890。日期另有一说，见第 9 节。
- 一般情况下，建议优先考虑后向：一样东西若能等目标来时由搜索去用（后向），通常比在 fact 出现时就向前做出来、存下（前向：concept extraction、激活、向前用的规则）好。
  这不是禁令，前向也有用得对的时候；但选前向要有充分的理由，写进计划，最好有实际测量。
  测量要覆盖用不到这项前向工作的证明，不能只拿用得到它的情形的数字：前向的代价落在每一条出现的 fact 上，后向的代价落在问到它的目标上。
  作者 2026-12-05 06:09:41「大多数时候能后向作用一般是比前向作用要好的。当然可能会有特例，但这些特例一定会有充分的理由」；
  06:46:41 让写进本文件：「措辞要小心，不要说满，而是提议，或是"一般情况下"，要强调"充分的理由"」。
  起因：`domain R ⟹ finite (carrier R) ⟹ field R` 这类引理，会话 concept B2 拿只覆盖"用得到它"的测量建议向前用，他定了后向（`CONCEPT_FACT_ENTRY_PLAN.md` 3.5）。
  同一方向更早的话：作者 2026-12-01「我们要尽量减少 concept extraction 的量，这个非常慢的！…」（同文件 3.5）；目的是时间，有好的缓存的前向机制可以是好设计。
- 时间开销不设死门槛：量到的开销不论大小都报作者，由他定；不要自己拿一个百分比当线，低于它就不报。
  作者 2026-12-05 11:12:05 UTC，对"5% 能不能当作一般的门槛"：「有点严格，5% 是很好的，10% 也可以跟我讲。我建议不要有死门槛，无论如何最后都是要报告我让我决策的」。
  此前各计划里的"作者的 5% 线"出自他 2026-12-03 08:44:08 UTC 对两种补全修法的一句话（「如果相对时间增量在 5% 以内那我肯定是能接受的」），不是一般的规矩。
- 停机不靠给规则计数：作者 2026-11-20 05:31 否掉"让 `concept_fact_user_limit` 数全部规则的使用"时说
  「不要依赖于规则计数，这是没有办法的办法，代价很大的很影响推理性能的。推理性能很重要的。最好是从规则上设计就不会回环」。
  出处：`CONCEPT_FACT_SEARCH_PLAN.md` 第 8 节 :1623。后来一次调用的工作量由目标数的上限管，那是作者 2026-11-29 自己提的方向（`CONCEPT_FACT_CACHE_PLAN.md` 9.8 :706、:760）。
- Pure 一侧（公共文件第 9 节）：
  - Pure 不认识 concept，没有例外（:418）。
  - 只放通用的钩子、命名 target 的扩展点、"谓词 ↦ concept"的表和 proof method 的改动；"只加钩子或一处调用"之外的几处在第 9 节逐个列着（:309、:416-418）。
  - `locale.ML`、`expression.ML` 一行不改（:279、:283）。
  - Pure 里的钩子用通用的 `Hooks` functor（`src/Pure/hooks.ML`）：作者 2026-11-16「如果你要在 Pure 里做 Hook 你就要做得通用」（:409-413）。
  - 不改任何 `.thy` 文件，Pure 与 HOL 的 stock theory 都算；Pure 的新代码作为新文件从 `ROOT.ML` 加载。目的是不改语义库的 theory key（:423-426）。
- 原型与测试里不启用 dot syntax：结构与字段写成普通常量，如 `group.sub G H`、`carrier_struct.carrier K`、`more = "group.more \<S>"`。
  块里说块自己的结构照常裸写（`carrier`、`sub H`）。作者 2026-11-22 07:50「确认不启用」（公共文件 :87-89）。
- 跨区登记：同一个 record 类型上，一个符号或短名只能指一个项，声明时看得见的冲突报错；影响 A、C、D 区。
  作者 2026-11-27 08:33 前在 concept D 的会话里「确认采纳"同一个 record 类型上，符号与短名必须一致"」；别的会话照例应向作者核实（公共文件 :471-477）。
- 上限（Config 选项）的现行值与碰到时出不出声，以这几处为准：
  - `concept_extraction_limit` 默认 100，`concept_extraction_limit_in_nested` 默认 50（作者 2026-12-05 13:49:33 UTC 从 300 与 100 降下来；
    `CONCEPT_DESTRUCTION_ENDING_PLAN.md` 第 4 节）。计数是 1 加这次激活真正化成 selector-normalized form 或存下的条数，被闸跳过的条不数（作者 2026-12-05 04:26:44 UTC；同文件第 2 节；公共文件 :201 的"两遍都计数"已过时）。
    到上限时默认给 warning（经命令进到证明里的每条 fact 一条，theory 里一个声明的每条陈述一条；simp 与 proof method 里不给，除非开着 `concept_extraction_trace`）；
    theory 层的四处也受它管。作者 2026-11-29 对 concept B1：06:21:29「按你建议来」、10:03:28「1-4 都同意」；
    它取代公共文件 :201 的"上限停下工作时不出 warning""theory 层不设上限"（`CONCEPT_DEFINING_CONTEXT_PLAN.md` 第 4 节 :1064-1077）。
  - `concept_notation_extraction_limit` 已取消，没有这个选项（公共文件术语表同名的一行；D 区文件 6.13）。
  - `concept_fact_goal_limit` 10000、`concept_fact_condition_solver_goal_limit` 1000（`CONCEPT_FACT_CACHE_PLAN.md` :735-740）。
  - `concept_fact_condition_solver_step_limit` 400、`concept_selector_simp_step_limit` 150（同文件 :741-742）。
    selector Simpset 的上限原是 1000（作者 2026-11-23 14:36「好的，定 1000」，`CONCEPT_OWN_TYPE_PLAN.md` :135），作者 2026-11-28 04:04「selector Simpset 的上限要留，但降低到 150」
    （`CONCEPT_FACT_CONDITION_PLAN.md` :379；C 区计划 :245 已照 150 写）；类型层计划那一句是旧值。

## 6. 实测得来的注意事项

- `rewrites` 是 Isabelle 外层语法的关键字（concept maintain 2026-11-20 在 stock Isabelle2026 上实测，`CONCEPT_E_IMPORT_PLAN.md` :497-501）：
  - `thm rewrites`、`using rewrites` 报 `Outer syntax error: name expected, but keyword rewrites was found`。
  - 写全名 `L.rewrites` 不用引号；只写短名要加引号，如 `thm "rewrites"`。
- 两边相同的改写规则（`c = c`、`() = ()`、`f a = f a`）登记为 simp 后，`simp` 在含这个项的目标上不返回（3 秒超时）。
  被点名交给 `simp only:`、`unfolding` 时也一样（`CONCEPT_E_IMPORT_PLAN.md` :140；`CONCEPT_NO_EXTENSION_PLAN.md` 5.12）。
- 前提与结论相同的规则：`x ∈ A ⟹ x ∈ A` 作 `intro!`、`Q x ⟹ Q x` 作 `dest!` 之后，`safe` 不返回（`CONCEPT_E_IMPORT_PLAN.md` :141）。
- 带两条前提的 `[intro!]` 规则抢在不带前提的 `[intro]` 规则之前：`auto` 留下它拆出的子目标，`blast` 失败（`CONCEPT_C_INSTANCE_PLAN.md` :632）。
- Main 本来就有 locale `semigroup`、`monoid`、`comm_monoid`、`group`（`Groups.thy:52-85`）。
  - `concept monoid` 之后，`interpretation monoid …` 作用在 locale 上，`context monoid begin` 打开 concept（公共文件 :308）。
  - 叫 `order`、`ring`、`lattice`、`field` 的 concept：`context order begin` 打开 concept，要 class 得写 `context Orderings.order begin`（`CONCEPT_A_DECLARATION_PLAN.md` :326）。
  - 与 Main 的常量同名的谓词在目标里印成带 theory 名的长名 `Lib.monoid G`（同文件 :328-329）。
- 两个 theory 定义同名的 attribute 时，同时 import 两者的地方不报错也不警告，短名静默地解析到 import 列表里后一个的那个（公共文件 :408）。
- theory 合并会把一个 theory 撤掉的产生式带回来（concept D 2026-11-22 实测，`CONCEPT_D_NOTATION_PLAN.md` :2068-2069）：
  - A 里 `no_notation plus (infixl "+" 65)` 之后给自己的常量声明 `infixl "+" 65`；C `imports A B`（B 只 imports Main）时，`term "x + y"` 报 "Ambiguous input"。
- 包在"试一下、失败了不中断"的调用里跑的探针，重跑没有报错并不能证明它试的东西成立；要看它的输出。
  出处：`CONCEPT_OWN_TYPE_PLAN.md` :1312；`CONCEPT_TRUNCATE_CONG_PLAN.md` :308。
- 封死的名字裸写时被读成自由变量，所以测试不能检查"解析报错"，要检查读出的结果里不含那个常量（`CONCEPT_OWN_TYPE_PLAN.md` 第 6 节 :1855）。
- `Name_Space.mandatory_path` 一次只加一段（`name_space.ML:493`），`group.sub` 这样的前缀要逐段加（公共文件 :307；那里没有写是不是实测）。
- 让 locale 以它自身为参数做 interpretation，会造出 `Q (Q ?n) ≡ Q (Q ?n)` 这样的循环 simp 规则，后面的 `by simp` 空转（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :1995）。

## 7. 测试、探针、评审、构建、提交

- 构建照 `CLAUDE.md`。concept A1、concept B 各有作者给的构建授权（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :15、:676；`CONCEPT_B_FACT_PLAN.md` :78-79）。
  这些授权不及于别的会话；子 agent 不构建（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :3515）。
- 高负载之前看本机是否空闲：作者 2026-11-21 13:10「请通告你的 agent concept A B C 不要把 CPU 耗尽！」「进行高负载作业前必须检查本机是否空闲！」。
  构建、起 Workflow 或多个 agent 之前都先看负载（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :715-716）。
- **不跑变异检查，改走代码评审**【作者 2026-12-12 13:26:48 UTC 对会话 concept B1：「跳过所有变异检查，改为走代码评审」；
  13:27:16 UTC：「且请通知所有你的同事，不要再浪费时间在变异检查上了，写入 AGENT README」。此前 2026-12-03 08:13 UTC 对 concept C 已说过「变异检查现在不重要，可以先不跑。先把算力让给别的 agents」】。
  - 所有变异检查都不跑，代码评审要求的变异体也不跑；测试够不够由代码评审判断。正在跑或排着的也停下。
  - 每个变异体是一次完整的构建，一轮几十上百个，占着共用的构建锁，别的会话的构建就得等。
- 构建的做法：`-o threads=2`，一次一个，`systemd-run --user --scope -q nice -n 19 choom -n 1000 --`，不加 `-c`、`-f`。
  出处：`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :1057、:2196；`CONCEPT_B_FACT_PLAN.md` :80。
- 不用 cslh19：作者 2026-11-23 17:0x「cslh19 在跑严肃的测评，别用 cslh19，就用本机」（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :4342-4343）。
  B 区文件头 2026-11-26 的一批仍写着"照旧不用 cslh19"（`CONCEPT_B_FACT_PLAN.md` :80）。
  - 这条禁令在作者明说放开的地方之外仍然有效。他放开过两处，都只对那个会话、那件事（原话在转录里，不在计划文件里；concept 0 2026-11-30 在转录里核过）：
  - concept B1，为循环探测那件工作：2026-11-29 08:46:36「允许在 cslh19 上编译+测试。你可以先把 cslh19 上的环境做好」；
    2026-11-30 03:26:14 对它与它的 agent 怎样连过去「ssh 那样可以，不用加规则」。
  - concept B2，派 agent 去做 TAT 的事时：2026-11-29 10:33:12「agent 可以 ssh cslh19」。它只准 agent 连过去，不是构建的命令。
  - 别的会话没有听到放开的话；在那台机器上 `isabelle build` 照样每次要作者明说。
- 构建被 `timeout` 掐掉之后，prover（`poly`）还在后台跑：查 `pgrep -fa poly`；会循环的测试用 `Timeout.apply` 包住（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :1526-1527）。
  `kill` 会被权限拦下，清自己的残留用 `systemctl --user stop <scope>`（同文件 :4269）。
- 后台任务（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :2157、:2507）：
  - 构建直接作为后台任务跑，不再套一层 `( … ) &`：那样任务立刻"完成"，构建其实还在跑。
  - 等后台进程用 pid 文件加 `[ -d /proc/$pid ]`，不用 `pgrep -f`；起了之后先看 `.err`。
- 作者不在、而后台还有任务时，不要结束一轮：后台任务的完成通知只在一轮进行中才到得了，曾因此空转八小时（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :4320-4321）。
- 源文件没变时加 `-o parallel_proofs=0` 不会重跑；改了 `.ML` 之后换设置重跑，要动一下 theory 文件（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :4345、:2197）。
- 测试放在 `contrib/concept/tests/`，按区分 session（公共文件 :337）；每条检查失败就让构建失败（`CONCEPT_OWN_TYPE_PLAN.md` :1846）。
  **各区的测试都放进 `contrib/concept/tests/`，每区一个 session，跟代码一起提交；这些 session 不进用户的注册，开发者自己用 `isabelle components -u` 登记**
  【作者 2026-12-07 07:47:07 UTC 对 concept 0：「赞同各区的测试都放进 contrib/concept/tests/、每区一个 session、跟代码一起提交」「但这些 session 不进用户的注册中，只是开发者上手动 isabelle components -u」；
  此前 06:48:13 UTC 他在会话 concept E 里答"测试放不放进 `contrib/concept`"：「我认为应该放的」】。
  - 样子（`contrib/concept` `7328b05`，照 light_locale）：`tests/ROOT` 里每区一个 session，各在自己的目录里；`contrib/concept/ROOT` 不提它们，所以装了 concept 的用户看不到这些 session。
  - 开发者登记一次：`isabelle components -u contrib/concept/tests`（有 ROOT 的目录就是合格的组件目录，`components.scala:251`），之后不用每次加 `-d contrib/concept/tests`。
  - 测试把检查结果写进 theory 旁边的 `NAME.out`，`tests/.gitignore` 不收它们。
  - 已提交的：E 区的 `tests/Import/`（session `Concept_Import_Test`，`7328b05`）、C 区的 `tests/Instance/`（session `Concept_Instance_Test`，`7ac9f9f`）、A 区的 `tests/Search/`（session `Concept_Search_Test`，`6d8054d`）与 `tests/Declaration/`（session `Concept_Declaration_Test`，`8f74f86`；A 区分两个 session，作者 2026-12-08 同意）、
    A 区 xOF 的 `tests/Rule_Attributes/`（session `Concept_Rule_Attributes_Test`，`eec2535`）、
    B 区的 `tests/Reasoner/`（session `Concept_Reasoner_Test`，`0853c4d`）、`tests/Item_Rules/` 与 `tests/Item_Values/`（sessions `Concept_Item_Rules_Test`、`Concept_Item_Values_Test`，`753664f`）、
    块里声明的类型的短名的 `tests/Type_Notation/`（session `Concept_Type_Notation_Test`，`f6ac124`）；到 2026-12-09 共九个 session。别的区的测试还在 `ai-artifacts`，由各区照这一条搬进来，新文件照旧逐个报作者批。
- 负例的文案逐字比对（`CONCEPT_OWN_TYPE_PLAN.md` :1860）。
- 两个 theory 的证明会并行跑，测试之间不要共用全局计数器（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :3960）。
- "实测"要写明谁测的、探针在哪（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :284）；读源码得来的与跑出来的分开标。
  出处：`CONCEPT_FACT_ENTRY_PLAN.md` :8；`CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md` :20-21。
- 讨论或设计小组的做法：几个提示词相同的 Opus agent 各自作答，再由一个裁判汇总或比较。
  出处：`CONCEPT_D_NOTATION_PLAN.md` :2053；`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :1082。
- 不提交的：探针、`ai-artifacts` 下的测试 theory 与量到的数、评审与讨论的记录、决议文件、`*_LOG.md` 记录文件。`contrib/concept/tests/` 里的测试照上面"测试放在"一条。
  出处：`CONCEPT_A_DECLARATION_PLAN.md` :12；`CONCEPT_B_FACT_PLAN.md` :74；`CONCEPT_FACT_CONDITION_PLAN.md` :11-13；`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :3515。
- 提交要作者下令（`CONCEPT_B_FACT_PLAN.md` :80；`CONCEPT_OWN_TYPE_PLAN.md` :1895）；新文件逐个批（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :3515）。
- 只推 origin（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :4269）；推之前 fetch，`origin/main..HEAD` 里有别的会话未推的提交就不推，或先问作者（同文件 :2045、:2922）。
- memory 要作者明说可以才写；写的话用英文：作者「第一条批准 / 第二条否决 / 全部用英文写」（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :4269、:4271-4273）。

## 8. 取消 record extension 之后会变的规则

- 状态：方向与 `CONCEPT_NO_EXTENSION_PLAN.md` 第 1 节是作者定的；第 2 节的设计里，类型层、reasoner、搜索与 `concept_instance` 命令已实现、2026-12-04 合入 `contrib/concept`，E 区的导入第一版 2026-12-07 合入（`7328b05`），item rule 2026-12-09 合入（`2131ab4`、`69a99c5`）；
  D 区读取的那一步在 `concept_notation.ML` 里，2026-12-13 起由 session `Concept` 加载（`contrib/concept` `96845a0`）；此后新加的测试要在加载了 D 区的情况下通过。
  2026-12-09 起 `where` 左边用 major 链上 concept 的名字、`super` 取消，另有命名规则 R1 至 R5 与 `concept (no_type_reuse)`（该文件 1.22；专题计划 `CONCEPT_MAJOR_PARENT_NAME_PLAN.md`，concept E 维护）；已实现（`contrib/concept` `7c30518`，2026-12-10）。
  补不补的问题以 concept B2 的补全方案 `CONCEPT_COMPLETION_PLAN.md` 为准（该文件 1.23；作者 2026-12-12 签了它的代价），实施的进度见那份方案第 4 节与类型层最终文件第 15 节。
  那份文件 2026-12-02 经方案评审通过（六轮评审、两次只读的复核，见它的文件头）；它作为整体通不通过由方案评审定【作者 2026-12-01 13:34:31 UTC「不是我来批准而是方案评审」】。
  作者 2026-11-29 16:59:53「我现在倾向于除了 concept 全部取消 extension」，17:06:18「确认方向与第三节」（该文件 1.1）。
- 它通过之后，各计划文件由它的维护会话照它的第 7 节改，改之前各自报作者；代码照第 7 节的次序改，类型层的重写由 concept A1 写（作者 2026-12-02 07:02:36 UTC 对 concept A1「类型层由谁你来写」；该文件的文件头与第 7 节）。
- `CONCEPT_FACT_ENTRY_PLAN.md`、`CONCEPT_DEFINING_CONTEXT_PLAN.md` 里靠截断与 extension 层级的地方，在它们照那份文件改过之前不照它们施工。
  出处：`CONCEPT_FACT_ENTRY_PLAN.md` :25-29；`CONCEPT_DEFINING_CONTEXT_PLAN.md` :8-12。
- 随之作废的（作者 17:06:18 确认，`CONCEPT_NO_EXTENSION_PLAN.md` 1.2）：
  - 用户可见的 `C.truncate`、`C.more`、`C_scheme`、`C.extension`，attribute `truncate_cong`，统一规则 `C (P.truncate t) ⟷ C t`，`CONCEPT_TRUNCATE_CONG_PLAN.md` 整份。
  - 实例里的 `more = …`、`more = \<S>.more`，family 成员不许设 `more` 的规则与它的文案；视图的 row variable；通用关系 `sub C G G'`。
- 由此会跟着变的现行规则：
  - 例句里的类型一律印全名 `C_scheme`（公共文件 :440）。
  - 已批的 `The parent type "('a, 'm) group_scheme" of concept ordered_group must be a concept type without "_scheme", such as "'a group"`（`CONCEPT_A_DECLARATION_PLAN.md` :1026）。
  - `[concept_intro]` 规则的结论"去掉外面的截断之后不得是变量"里关于截断的那一半（`CONCEPT_NO_EXTENSION_PLAN.md` 5.11）。
- 已经定下的新规则（同文件第 1 节）：
  - base 类型不留，每个存叶子的 concept 是 type class `concept` 的实例（1.5）。
  - `C.equality` 挂 `[intro?]`，取代 A 区计划 3.3 的"不挂 attribute"（1.8）。
  - 化完之后两边成了同一个项的 `rewrites` 等式：发 warning，然后忽略（作者 2026-11-30 10:44:45，1.13）。
    文案逐字：`The rewriting "Units int.ring = Units int.monoid" is redundant and thus ignored`。
- 另一处正在变的：notation 的来源改由用户显式标记，作者 2026-11-27「the assumption destruction 从此与 notation, syntax 毫无关系」。
  notation 的来源以 `CONCEPT_D_IMPLICIT_STRUCTURE_PLAN.md` 为准；D 区文件 `CONCEPT_D_NOTATION_PLAN.md` 已于 2026-12-03 照它全文改写（节号不变；指向它的行号都变了，对不上时按引文到 `concept_D_notation_plan_before_rewrite_2026-12-03.md` 里搜）。
  出处：公共文件的文件表 :24、第 11 节 :485（concept D 2026-11-30 把两处改成了一致的说法）。

## 9. 没有把握的地方

1. 句末不带句号：作者定的范围是「concept 的所有报错」（公共文件 :442）。已批的 trace 行却带句号：
   `CONCEPT_OWN_TYPE_PLAN.md` :26 的 `… 1000 simplifier steps.`、`CONCEPT_B_FACT_PLAN.md` :1719 的 T7、`CONCEPT_FACT_CACHE_PLAN.md` :754。warning、trace 算不算在内，没有找到明文。
2. 旧文案补引号：作者 2026-11-22 15:36「更早批准的句子要补引号」（`CONCEPT_D_NOTATION_PLAN.md` 10.1 的通用规则"引号"一条）；2026-11-23 02:52 又说没有歧义的地方不需要加。
   旧文案里没有歧义的名字现在还要不要补，没有找到明文。
3. 选项名要不要作者批：
   `concept_extraction_trace` 这个名字是设计的团队拟的，作者 2026-11-24 03:41 自己用了它，B 区文件据此算定了（`CONCEPT_B_FACT_PLAN.md` :1748、:1611）；
   作者批过的选项名如 `concept_fact_goal_limit`（`CONCEPT_FACT_CACHE_PLAN.md` :735）。没有找到通用的规定。
4. "凡走 simproc 的等式都要有 fact trigger"的日期：`CONCEPT_B_FACT_PLAN.md` :1890 是 2026-11-18 16:20（核过转录）；
   `CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :132 写 2026-11-19，而同文件 :284 自己记了一次把 11-18 错写成 11-19；`CONCEPT_A_DECLARATION_PLAN.md` :627 没有写日期。
5. 作者以问句提出、会话答"是"的事：`CONCEPT_FACT_SEARCH_PLAN.md` :24 算【已定】并写明；`CONCEPT_INSTANCE_WHERE_PLAN.md` :6 另标【已定：作者提出，concept B 赞同】；
   `CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :284 说"问句不能写成定论"。三处的标法不一。
6. "只为早报错的检查不加"能不能当作通用的尺度：作者的原话只针对 family 里比较参数的 concept 那一项（`CONCEPT_C_INSTANCE_PLAN.md` :909）；
   把它当尺度的是 concept C 的读法，`CONCEPT_INSTANCE_WHERE_PLAN.md` :72（第 2 节第 11 项）与 `CONCEPT_TAT_NOTES.md` :231 照此写。
7. 作者 2026-11-21 09:31「如果是写计划文档的话你现在就可以；如果是写代码实现的话必须等评审通过」（`CONCEPT_FACT_SEARCH_PLAN.md` :624）：说的是搜索的一处，是否通用不清楚。
8. （已定，挪到第 7 节"不用 cslh19"一条：禁令仍有效，作者对 concept B1、concept B2 各放开过一处。）
9. `CONCEPT_OWN_TYPE_PLAN.md` 文件头写"改由 unary concept 会话维护"（:7），而 unary concept 2026-11-21 已改名 concept D（`CONCEPT_A_IMPLEMENTATION_KICKOFF.md` :5571）。
   公共文件 :22 把类型层计划归 A 区，2026-11-23 起的条目是 concept A1 写的。现在归谁维护，没有找到明文。
10. 分册 `CONCEPT_INSTANCE_CONTEXT_PLAN.md` 没有写维护者；`CONCEPT_TAT_NOTES.md` 头上写"由 unary concept 会话维护"（:3），但 concept A1、C、D、B2、concept 0 都往里加过条目。
11. 公共文件的文件表列着 `NAMED_CONTEXT_IN_BLOCK_PLAN.md`（B 区，:26），它不叫 `CONCEPT_*`，不在本次的来源里，我没有读。
    `CONCEPT_NOTATION_SOURCE_SEQUENCE_PLAN.md` 不在公共文件的文件表里，我照"当前的 `CONCEPT_*_PLAN.md`"读了。
12. `CONCEPT_A_IMPLEMENTATION_KICKOFF.md` 里的规矩大多是 concept A1 记给自己的；本文件只收了看起来对每个会话都成立的几条（第 3、4、7 节）。
    其中哪些是作者对所有会话说的，那份文件多半没有写明；明说对几个会话的，如 :715 那两句（「请通告你的 agent concept A B C …」）。
（原第 13、14 项已由维护会话在计划文件里改定：notation 的来源以哪份为准见第 8 节末条；B 区两份计划归谁维护见第 4 节。）
