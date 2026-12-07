# 把 entailment 引擎里的缓存做成一个单独的通用模块（方案，第二版）

**本文件的地位**：会话 relation entailment 写的方案（时刻一律是 UTC）。本文件 2026-12-07 提交（作者 07:34：「可以提交了」）。代码已照它写出并提交了（第 11 节）。
作者下令写它并走方案评审（第 3 节第 5 条）。名字是作者批的；设计（第 5、6、9 节）由本会话定（第 3 节第 6 条）；放在哪个 feature 里作者交给本会话定，定了放在 `extended_cong` 里（第 8 节）。
第二版写于 2026-12-02 05:49，是照方案评审的裁决改过的第一版（第 11 节）；裁决认定机制与接口成立，改的是事实、理由、测试、放在哪里的几种选择，
以及接口上的两处细化（键作为 `Key: KEY` 传进来、锁的名字固定）与小表改用 `AList`。
标记：【作者】是他的原话或他批过的；【本会话定】是本会话定的；【事实】后面写依据：读到的（文件:行）、量到的（出处）、论证的。

## 1. 本质

**一个缓存是一个可以改的值：往里放"（键，依赖）→ 结果"，以后用同样的键、同一个依赖去问，就拿回那个结果；它自己限制大小、自己丢掉很久没人问的，多个线程同时用也不出错。**
引擎（`Pure/cong_entailment.ML`）里原来就有这样一个东西，四十来行，写在引擎里：键是一个问题，依赖是 class algebra，结果是引擎缓存的回答。
本方案把这四十来行搬成了一个 functor，键、依赖、结果的类型由用它的一方给；引擎已改用这个 functor 的一个实例（第 6 节）；
concept extraction 的缓存可以用同一个 functor 的另一个实例。
它**不**管两件事：一个缓存放在哪里（放在谁的数据里、活多久），一个结果到底依赖哪些东西。这两件由用它的一方设计，理由见 5.4 与第 7 节。

一个贯穿全文的例子。引擎被问"成员 `eq_on A` 能不能推出 `eq_on B`"：键是这个问题（成员的列表与 `eq_on B`），依赖是提问的 context 的 class algebra 对象。
第一次问：两代里都没有，引擎去搜索，把（键，algebra）→ 回答放进缓存。第二次用同一个 algebra 对象问：直接拿回回答，不加锁。
之后执行了一条 `instance`，class algebra 换了一个新对象：同一个键、新的 algebra，落空一次，新的回答放在旧的旁边；还带着旧 algebra 的 context（比如较早一条引理的 forked proof）照旧命中旧的那一个。

## 2. 名词

用的是引擎计划（`ai-artifacts/RELATION_ENTAILMENT_SOLVER_PLAN.md`）4.3.1 的词，不另起新词：

- **缓存**：本模块的类型 `'a T` 的一个值：一个指着不可变的状态的 `Unsynchronized.ref`，一把锁，和它的上限。
- **键**（`key`）：问的是什么。两个键是不是同一个，由用它的一方给的全序 `ord` 说了算（`ord` 说相等就是同一个）。
- **依赖**（`dep`）：除了键之外，结果还取决于的东西；作者的话是「所依赖的表」。两个依赖是不是同一个，由用它的一方给的 `eq_dep` 说了算，通常是逐个对象比指针（`pointer_eq`）。
- **结果**（`'a`）：缓存里存的值，类型由用它的一方定。
- **小表**：一个键在一代里的全部（依赖，结果）对子：一张从依赖到结果的关联表（Isabelle 的 `AList`），每个依赖至多一对，新来的依赖放在前面。
- **新的一代、旧的一代、状态、上限、交换、命中、落空、过期**：5.3 是它们的定义；引擎计划 4.3.1 用的是同样的词，机制那几条指到 5.3。
- **用它的一方**：实例化这个 functor 的代码。现在有一个（引擎），可能有第二个（concept extraction）。

## 3. 作者的话

1. 【作者】2026-12-01 02:03:41（对本会话，说引擎的缓存）：
   「我们用 Proof_Data 中的 Unsynchronized.ref 去维护一个缓存表，缓存 key 中记录 the 规则集，于是当规则集发生改动时缓存就能自动失效。每个缓存有 TTL 记录上次使用它的时间或者 generation 等某种测度你来小组讨论决定，你有一个接口去单独维护删除过期缓存，每次 the simplifier 启动时有个计数器，计数器每次到了某个倍数的时候就维护一下。」
   照这段话设计出来的就是引擎现在的缓存；它与这段话的三处出入及理由在 `ai-artifacts/cong_entailment_cache_discussion_2026-12-01.md` 7.1，他 2026-12-01 06:17:15 批了（「1. 可接受。交给你自决」）。
2. 【作者】2026-12-02 04:35:20（在会话 concept B2 里，说 concept extraction 的结果；第 2、3、4 条本会话在它的转录 `206bd1d6-b66e-4c3f-9e74-fe93159b4a34.jsonl` 里逐字核对过）：
   「我知道 simplifier 不能返回 context, 但我们可以用 Synchronized/Unsynchronized.ref 以所依赖的表为 key（用 pointer eq）来确保缓存生效、失效」
3. 【作者】同一会话 04:35:44 与 04:36:03：「我之前在另一个 agent 里说过可以把这缓存机制做成通用的模块，具体落实如何？」「当时还提出过对缓存的自动维护，自动删除过期缓存等机制」。
   concept B2 查了转录，没有找到他说"通用模块"的原话，并告诉了他；引擎的缓存确实写在引擎里面，不是通用模块。
4. 【作者】同一会话 04:37:33（问锁）：「我感觉用了 Unsynchonized.ref 也没事？因为赋值是原子的，最糟就是丢失一些缓存而已？」
   他说的对：不加锁不会读到错的东西，只会丢。丢多少量过（第 4 节第 2 条），所以本方案照引擎已批的做法：读不加锁，写加锁（5.5 第 8 条）。
5. 【作者】2026-12-02 04:52:56（对本会话）：「这里的重构成一个单独的通用模块你先写一个计划，走方案评审」。
   本会话的理解：「这里的」指引擎里的缓存；先写方案、评审，他同意之后才动代码。
6. 【作者】2026-12-02 07:29:16（对本会话；答本会话在方案评审之后报给他的三件：设计批不批、名字、放在哪个 feature 里）：
   「1. 不需要跟我讨论的不要推卸给我！／名字可以 Generation_Cache／放在哪个 feature 里，哪四种？」
   本会话的读法：设计（接口与行为）不必拿去请他批，由本会话自己定、自己负责；名字他批了；放在哪里他要先知道是哪四种，07:29 讲给了他。
7. 【作者】2026-12-02 08:08:23（对本会话；听了四种放法之后）：
   「concept 会 rebase 到 extended_cong 上面／> 放在哪个 feature 里／交给你自决了／但我反对 contrib/isabelle-base-features，这个名字太 general，要 specific 一点」
   三件事：concept 的 base 会改成 `extended_cong`（他的安排，不由本会话下令）；放在哪里由本会话定（第 8 节）；
   为这个模块建仓库的话名字要具体，不用 `contrib/isabelle-base-features`。

## 4. 已有的东西【事实】

路径都在 `contrib/extended_cong/worktrees/Isabelle2026-extended_cong/src/Pure/` 之下，除非另写。

1. **改用模块之前引擎的缓存**（读到：改用模块之前的 `cong_entailment.ML`（1759 行）312–362，用它的地方 366–387、1621–1684；
   现在这些行换成了实例 `Answers`，第 6 节）。
   - 状态 `{young, size, old}`：两张 `Table`（键是问题），`size` 是新的一代造出来之后插入的次数；上限 4096。
   - 每个问题一张小表 `(Sorts.algebra * cached) list`，用 `pointer_eq` 找提问者的 algebra。
   - 读：直接读 ref，先找新的一代，再找旧的一代；只在旧的一代里找到的，由调用处再插入一次（抄进新的一代）。
   - 写：`Synchronized.change lock (fn () => state := fold insert_answer entries (! state))`；`size` 到上限的那一次插入做交换。
   - 缓存是表的值的一个字段，由唯一的构造函数 `make_table` 造：每个表的值有自己的空缓存，所以规则集一变，缓存自然是新的、空的。
   - 这四十来行里引擎特有的有五处：键的类型与次序（`Questions`）、依赖的类型与比法（`Sorts.algebra`、`pointer_eq`）、结果的类型（`cached`），这三处成为 functor 的参数；
     上限（4096），成为 `make` 的参数；锁的名字（`"Cong_Entailment.cache"`），在模块里固定（5.1）。其余与引擎无关。
2. **量过的**（引擎计划 4.3.1，第一轮的原型；出处在那里）：四个线程同时做 12,000 次插入，读不加锁、写加锁时留下 12,000 个，什么都不加锁只留下 3,099 个，都没有读到过错的回答；
   1、2、4 个线程下一次命中 137、139、153 纳秒，每次读都加锁是 157、176、376 纳秒；一次交换 10 至 14 纳秒；找 algebra 那一步 15 纳秒。
3. **Isabelle 自己的 `Cache.create`**（读到：`Concurrent/cache.ML` 全文 31 行；用它的有 `Ctermtab.cterm_cache`、`Thmtab.thm_cache`、`Termtab.term_cache`、`Conv.cache_conv`）。
   它把一个函数 `f` 包成带记忆的函数：表在一个 `Synchronized.var` 里，每次调用都 `Synchronized.change_result`，结果是 `Lazy` 的，所以同一个键只算一次。
   它每次查找都拿锁；什么都不丢，表只增不减；没有"依赖"；函数在造的时候就定死。它是"一个函数的记忆"，不是"一个可以查、可以放、会过期的表"。
4. **`Synchronized.value` 也拿锁**（读到：`Concurrent/synchronized.ML` 43–50：可变的变量走 `Multithreading.synchronized name lock`）。所以"把状态直接放在 `Synchronized.var` 里、用 `value` 读"就是每次读都加锁的那个做法。
5. **Isabelle 里"一个可改的格子放在 theory 的数据里、只对一个依赖有效"的先例**（读到：`Isar/code.ML` 463–510）：code generator 的 `Code_Data` 在 theory 的数据里放一个 `Synchronized.var`，
   里面是（数据，`Context.theory_id`）；问的 theory 不是记下的那一个，就当它是空的；规格一改就换一个新的格子。它一次只留一个依赖之下的东西。
6. **`pointer_eq`** 是 `PolyML.pointerEq`（读到：`ML/ml_init.ML` 18），`'a * 'a -> bool`。地址在回收时会变，所以指针不能当表的键、不能排序，只能拿两个对象当面比；这就是小表是一张关联表的原因。
7. **两棵树的关系**（读到：`contrib/extended_cong/.gitmodules`、`contrib/concept/.gitmodules`）：feature `extended_cong` 与 feature `concept` 的 base 都是 `Isabelle2026/generic_mksimps`，两者互不包含。
   照作者定的（引擎计划 4.5），引擎将在 Pure 自举时编译，排在 `raw_simplifier.ML` 之前；今天私有树的 `ROOT.ML` 里还没有它那一行，它是在 HOL 之上的小 session 里用 `ML_file` 加载来测的。
   concept 的包是 HOL 之上的 session（`contrib/concept/ROOT`：`session Concept = HOL +`），跑在 concept 自己那棵打过补丁的树上。
8. **`contrib/Performant_Isabelle_ML`** 是 Pure 之上的 session（读到：它的 `ROOT`：`session Performant_Isabelle_ML = Pure +`）。Pure 自举时它还不存在，所以引擎用不了放在那里的模块。
9. **Isabelle 的 `Table.unsynchronized_cache`**（读到：`General/table.ML` 594–614）：给一个定死的函数做记忆，两个 `Unsynchronized.ref`，不加锁；没有依赖；什么都不过期，只有一个要人去调的 `reset`。
10. **weak reference**（读到：`Concurrent/unsynchronized.ML` 51–63 的 `weak_ref`，`Concurrent/synchronized.ML` 115–157 的 `Synchronized.cache`）：
    它不让被它指着的值活下去；别处没有人拿着那个值时，任何一次垃圾回收都可以把它收走。
11. **concept 的包里已有的两个缓存**：
    - `Concept_Type.cache`（读到：`contrib/concept/concept_type.ML` 1429–1523）：一个全局的 `Synchronized.var`，键是等式的左边，存的定理经 weak reference 指着，每存 256 次清一遍已被回收的；
      一条存着的等式对"包含它的 theory 的 theory"有效（`Context.subthy_id`）；每个键只留一条；读的时候拿锁（1517 的 `Synchronized.value`）。
    - "搜索的缓存"（`ai-artifacts/WITH_CONCEPT_CACHE_PLAN.md`）：它的表还没有代码（那份文件的第 3 行）；有代码的只是它在 Pure 里的部分
      （读到：concept 的树的 `src/Pure/concept.ML` 64–108：`Call_Simpset`、`Cache_Slot`、`with_concept_cache`），管的是一张表放在哪里、哪些调用共用它。

## 5. 设计【本会话定；经方案评审；名字是作者批的】

### 5.1 模块是什么

- 一个 functor，名字 `Generation_Cache`【作者 12-02 07:29】（"generation"是作者第 3 节第 1 条里的词；Isabelle 已有结构 `Cache`，不能重名）。
- 一个新文件 `src/Pure/Concurrent/generation_cache.ML`，属于 feature `extended_cong`（第 8 节），在 `ROOT.ML` 里排在 `Concurrent/cache.ML`（现在的第 141 行）之后。
  它只用到 `Table`（第 50 行已加载）、`AList`、`Synchronized` 与 `Unsynchronized`（第 30、31 行）；不用任何 antiquotation。它在这个位置上能不能编过，只有构建 Pure 才查得出（第 9 节）。
- 内容是引擎原来那四十来行，把引擎特有的东西换成参数（锁的名字除外，见下一条）。不添任何引擎原来没有的机制。
- 锁的名字固定为 `"Generation_Cache"`：Isabelle 自己建在 `Synchronized.var` 上的通用容器都这样固定名字
  （读到：`Concurrent/cache.ML` 19 的 `"cache"`、`mailbox.ML` 22、`counter.ML` 19）；这个名字只在打开锁的 tracing 并且有人等锁时才打印（读到：`Concurrent/multithreading.ML` 86–101）。

### 5.2 接口

```sml
signature GENERATION_CACHE_ARGS =
sig
  structure Key: KEY              (*what is asked: type key, val ord*)
  type dep                        (*what a result depends on besides the key*)
  val eq_dep: dep * dep -> bool   (*typically pointer_eq on each object*)
end;

signature GENERATION_CACHE =
sig
  type key
  type dep
  type 'a T
  val make: int -> 'a T           (*the limit: the insertions of one generation*)
  val lookup: 'a T -> key * dep -> 'a option
  val insert: 'a T -> ((key * dep) * 'a) list -> unit
end;

functor Generation_Cache(Args: GENERATION_CACHE_ARGS): GENERATION_CACHE
```

- 键照 Pure 里每个以键为参数的 functor 的写法，作为 `Key: KEY` 传进来（读到：`General/table.ML` 8–12 的 `KEY`，74 的 `Table(Key: KEY)`；`Set`、`Graph` 相同），所以现成的键（比如 `Termtab.Key`）可以直接用；`type key = Key.key`。
- `make limit`：一个空的缓存。每调一次是一个新的、与别的无关的缓存。
- `lookup cache (key, dep)`：5.3 的"查"。
- `insert cache entries`：5.3 的"插入"，一次加锁放进一批。引擎一次调用里所有落空的问题一起搜索、一起放进去，所以是一批而不是一个。
- 没有删除、没有清空、没有维护函数：过期就是交换（5.3），在插入里自己发生。

### 5.3 行为

- **状态**是不可变的 `{young, size, old}`：两张以 `key` 为键的 `Table`，每个键一张小表；`size` 是新的一代造出来之后插入的次数。
- **查** `(key, dep)`：读 ref（不加锁）。先在新的一代里找 `key` 的小表，在里面找 `dep`（`AList.lookup eq_dep`）：找到是**命中**，什么也不写。
  否则同样地找旧的一代：找到也是命中，并把这一对插入（抄进新的一代）。两代里都没有：**落空**，交回 `NONE`。
- **插入**一批（拿着锁）：读状态，逐个放。放一个时：`size` 已到上限，就**交换**：新的一代变成旧的一代，原来旧的一代丢掉，新造的一代里只有这一对，`size` 为 1；
  否则把这一对放进 `key` 在新的一代里的小表（`AList.update eq_dep`：这个依赖已有一对就换掉它，没有就放在最前面），`size` 加一。最后把新的状态赋给 ref。
- **过期**：交换时旧的一代整个丢掉，新的一代成为旧的一代。一个对子进入新的一代只有两条路：被插入；只在旧的一代里时被查到（抄进来）。
  所以一个对子在它最后一次进入新的一代之后的第二次交换时被丢掉；在新的一代里被查到不延长它的寿命。不给每个结果记时间，不扫描。
- **内存**：一个缓存至多有 2 × 上限 个对子（每次插入至多添一对、`size` 加一）。一个对子留着它的键、依赖、结果，直到过期；没有人拿着的缓存整个被回收。
- **为什么留着依赖对象很要紧**：小表里留着比过的那个依赖对象，所以在还找得到它的时候，它不会被回收，它的地址不会被别的对象用上，`pointer_eq` 说"是"就不会是碰巧。
- **线程**：读不加锁；每次改动是锁上的一次 `Synchronized.change`（读 ref、造出新的不可变状态、赋值）。读的人看到的总是一个完整的状态：
  一次赋值发布一个不可变的值，Isabelle 自己的 `Single_Assignment.peek` 不加锁读一个赋过值的变量靠的是同一条性质（读到：`Concurrent/single_assignment.ML` 31–39）。
  两个线程在同一个（键，依赖）上都落空时，两个都算、都插入，后一个换掉前一个；所以用它的一方的计算必须是确定的，或者两个结果都可用。
  同一个键只算一次（`Cache.create` 用 `Lazy` 做的那件事）本模块不做：引擎不要它（落空的问题要放在一起搜索）。
- **中断**（由形状得出，读代码核对，不另写测试）：一次插入在 `Synchronized.change` 里面造出新的状态，最后用一次赋值放上去；锁在任何情况下都会放开（读到：`Concurrent/multithreading.ML` 86–109）。
  所以插入途中被中断，状态要么原样、要么整个是新的：一批要么全进、要么全不进。`lookup` 只在从旧的一代抄的时候拿锁；在那里被中断，调用者收到中断，状态原样或已带上抄的那一对。
- **模块对用它的一方的要求**（ML 的调用方守约，不做运行时检查）：
  1. `Key.ord` 是全序。
  2. `eq_dep` 说"是"时，两个依赖之下的结果确实可以互换。
  3. 用 `pointer_eq` 时，它是"内容相同"的一个快的判断，像在 Isabelle 里别处一样：存 heap 时内容相同的不可变对象会被并成一个（`ML_Heap.share_common_data`）。
     所以结果可以取决于依赖对象的**内容**，不可以取决于"是哪一个对象"；真要认"是哪一个"，那个东西得是一个 `ref` 或带一个编号。
  4. 结果是不可变的值，或者像引擎那样，里面的 ref 每次赋的都是一个完整的不可变的值。
  5. **结果里带着定理的**：依赖对象相同，不等于提问的 theory 包含造出结果的那个 theory。兄弟 theory、同一个 theory 较早与较晚的阶段，会带着同样的对象够到 theory 数据里的同一个缓存；
     一条在其中一个里造的定理，另一个不一定用得了（`Thm.transfer` 报 "not a super theory"）。两种办法：存的定理 trim 过，命中时只在"存着的定理的 theory 被提问的 theory 包含"时转过去
     （`Context.subthy_id`），否则重造，引擎的 `kept_theorem` 就是这样做的（读到：`cong_entailment.ML` 1553–1566）；或者把 theory 的标识放进 `dep`，那样不同的 theory 之间就什么都不共用。

### 5.4 一个结果依赖的东西，有两种写法；模块两种都不拦

- **写进 `dep`**：查的时候当面比。同一个键在不同的依赖之下的结果并排留着，轮流问都命中。引擎的 class algebra 是这样写的。
  依赖有好几个对象时，`dep` 是用它的一方自己的记录或元组，`eq_dep` 逐个比指针。
- **让缓存属于它**：把缓存做成那个东西的值的一部分，由它唯一的构造函数造（在那个构造函数里写 `make limit`）。那个东西一变就是一个新的值，带着一个新的空缓存；查的时候什么都不用比。
  引擎的规则集（表的值）是这样写的。这种写法除了在构造函数里调 `make`，不经过本模块的任何函数：查的时候不比这个东西。
- **选哪一种**：能带着缓存的，只能是用它的一方自己的类型的值，由它自己的构造函数造，提问的人经 context 够得到它。还拿着旧的值的 context 照旧命中那个旧值自己的缓存，缓存随那个值一起被回收。
  结果还依赖的别的东西，凡是在那个值不变的时候自己会变的，都写进 `dep`。引擎的规则集是它自己的表的值；class algebra 是 Isabelle 的值，在 `instance` 处变而表的值不变，所以写进 `dep`。
- 所以"缓存放在哪里"不进模块：它决定缓存活多久、哪些 context 共用它（引擎计划 4.3.1 的那张表），每个用它的一方各不相同。

### 5.5 不做的，各带理由

1. **不用 `Cache.create` 改造**：它每次查找都拿锁（第 4 节第 3、4 条；量到每次读都加锁时 4 个线程下一次命中 376 纳秒，不加锁 153 纳秒），不丢东西，没有依赖。
   也不用 `Table.unsynchronized_cache`（第 4 节第 9 条）：它完全不加锁，同时的插入会丢；没有依赖；不过期。
2. **不照 `Code_Data` 的格子做**（一次只留一个依赖之下的东西）：两个阶段轮流问时每次都落空；引擎量过轮流问（引擎计划 4.3.1，`s8_item1`、`s8_item23`），要求不落空。
3. **不把依赖做成"若干个任意类型的对象的列表"**：Isabelle 的通用类型 `Any.T` 装得下它们，但每包一次是一个新的值，对包好的值 `pointer_eq` 永远说"不是"；
   要比里面的东西，每种类型都得用自己的构造子拆开、按自己的类型比。那正是用它的一方自己的 `dep` 加 `eq_dep`，只是多了包与拆。
4. **不给依赖编号、不把它放进键里排序**：那要求每种依赖（`Sorts.algebra`、simpset、各张表）都带一个编号，它们没有；作者的话是「用 pointer eq」。
5. **不提供"查不到就算、算完放进去"的函数**：引擎用不上；concept 那边若要，是 `lookup` 与 `insert` 上的三行，到时再添。
6. **不限制一张小表的长度**：见第 10 节第 3 条（没有定）。
7. **不带 trace、不带计数**：引擎的 trace 行（`answered from the cache`、`kept in the cache`）是引擎自己在调用处打印的，留在引擎里。
8. **不做"完全不加锁"**（第 3 节第 4 条他问的）：完全不加锁时回答不会错，但四个线程同时放 12,000 个只留下 3,099 个，丢掉的要重算；
   写加锁之后一个不丢，而命中照旧不拿锁，所以锁不花命中的时间（第 4 节第 2 条）。
9. **不用 weak reference 做过期**（第 4 节第 10 条；`Concept_Type.cache` 用的是它）：一次垃圾回收可以在任何时刻收走任何一项或全部，量到的命中率和一个算得清的上限都保不住；
   两代用插入的次数限制内存，并且留着在用的（引擎计划 4.2.3；`cong_entailment_cache_discussion_2026-12-01.md` 4.2.3 与 4.5）。
10. **concept 的包里已有的两个缓存不改成本模块的实例，`eq_dep` 也不为它们放宽成一个关系**（第 4 节第 11 条）。
    `Concept_Type.cache` 的有效是"提问的 theory 包含存着的定理的 theory"，每个键只留一条，靠 weak reference 过期：把它做成实例会改变它留什么、留多久。搜索的缓存见 7.4。
    引擎与作者说的 concept extraction 的缓存（第 3 节第 2 条：「用 pointer eq」）要的有效都只是"相同"，不需要别的；
    结果里带着定理时，theory 之间的包含由用它的一方在命中之后查（5.3 的要求第 5 条），不进模块。

## 6. 引擎怎样用它【本会话定；已照做】

- `cong_entailment.ML` 里原来那四十来行（第 4 节第 1 条）换成了模块的一个实例：

  ```sml
  structure Answers = Generation_Cache
  (
    structure Key =
    struct
      type key = term list * term;
      val ord = prod_ord (dict_ord relation_ord) relation_ord;
    end;
    type dep = Sorts.algebra;
    val eq_dep = pointer_eq;
  );

  val limit = 4096;
  ```

- 表的字段 `cache` 的类型成为 `cached Answers.T`；`make_table` 里写 `cache = Answers.make limit`。
- `decide` 里：`Answers.lookup cache ((members, T), algebra)` 取代"读状态、`lookup_cache`、在旧的一代里找到就再插入"那几行；`Answers.insert cache …` 取代 `insert_cache cache …`。
- **照旧的**：两代、上限 4096、读不加锁写加锁、从旧的一代抄、一次调用里落空的一起插入、trace 的两句话、"表里没有记录就不查缓存"、缓存归表的值所有。回答一个都不变（引擎计划 4.3.1：缓存不改变回答）。
- **与原来的三处出入**：
  1. 原来 `decide` 在一次调用开头读一次状态、各个 `Tᵢ` 都在这一份里找；现在每次 `lookup` 各读一次 ref。区别有这几样：
     - 后面的 `Tᵢ` 可以命中别的线程在这次调用开头之后才放进去的一对。
     - 后面的 `Tᵢ` 也可以落空，如果中间有一次交换把旧的一代丢掉了（交换可以由这次调用自己从旧的一代抄的那一下引起，也可以由别的线程的插入引起）。
       那个 `Tᵢ` 就再搜索一次，trace 打印的是落空的那句。
     - 抄不抄也可以不同：开头时在新的一代里、中间被一次交换挪进旧的一代的一对，现在被找到时抄回新的一代（多一次加锁的插入），
       原来算新的一代里的命中、什么也不写；开头时只在旧的一代里、而别的线程已经把它抄进新的一代的一对，原来再抄一次，现在什么也不写。
       所以插入的次数、交换的时刻、一对留多久都可以不同。

     回答相同；代价是交换前后多几次落空。为了留住"一次调用只读一次"而给接口再添一种查法，不值得。
  2. 锁的名字是 `Generation_Cache` 而不是 `Cong_Entailment.cache`；只有锁的 tracing 看得到。
  3. 新的一代里一个问题的小表已有某个 algebra 的一对时再插入这个（问题，algebra）（两个线程同时落空，或同时从旧的一代抄同一对）：
     新的一对换掉旧的，位置不变（原来是挪到小表最前面）。每个 algebra 至多一对，所以找到的回答不变，只有比的先后变。
- **花费**（论证；Poly/ML 是否把 functor 的参数内联没有查过）：一次命中现在多做的是每个 `Tᵢ` 各读一次 ref（原来一次调用读一次）；
  比 algebra 现在经 `AList.lookup` 调用传进来的 `eq_dep`，原来经给 `get_first` 的闭包调用 `pointer_eq`，每比一次都是一次经函数值的调用。
  不再做的：每个 `Tᵢ` 造两个闭包（`for_algebra algebra` 与给 `get_first` 的函数）和一个（回答，是否只在旧的一代）的对子。
  量到（cslh19，机器不安静）：改之后（07:34）命中 340、519、388 纳秒（同一批项对象、新造的项对象、一族每对再问一遍）。
  改之前没有同一遍的三个数：06:48 那一遍只记下了第一项 345，07:14 那一遍没有记下；03:24 至 06:21 的四遍在 337–345、499–514、367–390 之间
  （其中 06:10、06:21 两遍在 06:25 改代码之前）。差别在抖动之内。
  机器安静时（09:23，三遍的中位数）：329、504、367 纳秒（引擎计划第 7 节"计时"）。
- 引擎的接口（引擎计划 4.8）一个字不变；extended cong 那边什么都不用改。
- 引擎计划 4.3.1 已照这样改写（07:36）：机制的那几条（状态、插入、过期、线程）指到本方案，"过期"那一句照 5.3 改准确；
  引擎特有的留在那里（键的次序、为什么分 class algebra、存什么、哪些 context 共用、trace、为什么缓存不改变回答、被中断的搜索什么也不插入）。

## 7. concept extraction 那边【事实与论证；它的设计不归本会话】

concept B2 说它需要的（它的消息，2026-12-02 04:52；清单出自 concept B1，在 `ai-artifacts/concept_relation_facts_redesign_2026-12-02/brief.md` 第 19 至 21 条）：

- 要缓存的是"这个命题拆开得到这些条目"，以及每条 `lemma (in C)` 开头那个块的准备工作。
- 结果依赖**好几张表**：theory 的数据（十来个）与 context 的数据（近十个），外加几个选项的值。
- 格子要能从一个 method 里够到，块的准备工作要能从 theory 够到。过期照两代的办法就行。

本模块给它的，不用改模块：键是命题连同它的假设与这次调用的那几个值（次序用 `Term_Ord` 的）；`dep` 是它自己的记录，放它依赖的那些对象，`eq_dep` 逐个比指针、对值用 `=`；
结果是它要放回去的那些对象；缓存是一个普通的值，照 5.4 的规则放（它自己某张表的值带着，或放在它的 theory 数据、context 数据里），method 经 context 够得到。
本模块**不**解决的，要它那边设计：

1. **context 的表在每个 `have` 之后都是新对象**。把整张表写进 `dep`，每添一个事实就全部落空一次。要命中，`dep` 里只能写结果真正读过的东西；哪些是真正读过的，只有 concept 的代码知道。
2. **同一个键在很多个依赖之下各有一对时，小表会变长**，查一次要顺着小表比过去（第 10 节第 3 条）。引擎没有这个问题：一个问题见过的 class algebra 只有几个。
3. **`Theory_Data` 的 `empty` 是全体 theory 共用的一个值**：把缓存直接放在 `empty` 里，就是所有没改过这个数据的 theory 共用一个缓存、共用一个上限，并且它留着的对象活到过期为止。
   回答不会错（依赖是当面比的），但内存与上限要它那边算清楚；`Code_Data` 为此在每个 theory 开头换一个新格子（第 4 节第 5 条）。
4. **搜索的缓存**（第 4 节第 11 条）不是本模块的用户，也不必是。它的表只活到带着它的那个 context 结束，所以不需要过期。
   它取的是键相同的记录里第一条同时满足几项核对的（`WITH_CONCEPT_CACHE_PLAN.md` 4.6：不相干、深度对得上、距离对得上、取用处付得起目标数与化简步数；取用处是进门要取记录的那次搜索），
   那是一条记录与一个取用处之间的关系，不是"依赖相同"。
   它在 Pure 里的部分管的是一张表放在哪里、哪些调用共用它，这正是 5.4 留给用它的一方的事，所以两者不重叠。
5. **它的结果里带着定理**（concept B1 提议放回去的那些对象里有）：5.3 的要求第 5 条说的陷阱对它是实在的，两种办法它要选一种。

## 8. 模块放在哪里【本会话定：放在 `extended_cong` 的分支里；作者把这件事交给了本会话，第 3 节第 7 条】

- **定下的**：文件 `src/Pure/Concurrent/generation_cache.ML` 是 feature `extended_cong` 的一个文件，与引擎一起在它的分支里；不为它另开 feature。
- **为什么够**：模块必须是 `src/Pure` 里的文件（第 4 节第 7、8 条），并且引擎与 concept 两边都要有它。
  作者说了 concept 会 rebase 到 `extended_cong` 上面（第 3 节第 7 条）：那之后 concept 的分支包含 `extended_cong` 的全部文件，这个文件随之就有了。
  所以两个用它的一方都拿得到，不需要新的 feature、新的仓库、第二个 base，也没有一件事要作者去做。
- **为什么不另开一个 feature**（一个只含这个文件、建在 `pristine` 上的 feature，加为 `extended_cong` 的第二个 base）：那样模块不绑在任何 feature 上，
  可是现在没有一个不在 `extended_cong` 之上而要用它的 feature；为它付的是一个要作者建的仓库、和这条线上第一个带两个 base 的 feature
  （Isabelle2026 这条线上十五个 feature 现在每个只有一个 base；带两个 base 的每次合并 base 都照"多个 base 一起合"的规矩，SKILL.md 3.3）。
  这个文件不依赖 `extended_cong` 的任何别的改动，将来真有这样的 feature 时把它原样挪进一个自己的 feature 即可。
  到那时那个 feature 的仓库要有一个具体的名字（如 `contrib/generation_cache`），不放进 `contrib/isabelle-base-features`【作者 12-02 08:08：那个名字太 general】。
- **先例**：一个 feature 的分支里带着一个通用的 functor：`generic_mksimps` 的 `Bounded_Count`（提交 `f8728c6`）、concept 的 `Hooks`（它的树的 `src/Pure/hooks.ML`）。
- **没有选的另外两种**：放进 `generic_mksimps` 的分支（文件与那个 feature 无关，那棵树不归本会话）；
  新开一个建在 `generic_mksimps` 上的 feature、把两边的 base 改成它（有新 feature 的代价，而它包含 `generic_mksimps` 整条链，并不独立）。
- **由此要做的，都不归本会话下令**：
  - `extended_cong` 的工作（引擎、这个模块、extended cong 对 simplifier 的改动）照作者的命令提交之后，concept 才拿得到这个文件。
  - concept 改 base 之前，`extended_cong` 要先包含 concept 已经合并的 `generic_mksimps` 的提交：`extended_cong` 现在在 `efe13d7`，concept 已含 `f8728c6`，
    中间的四个提交（`f38db34` 至 `f8728c6`，其中 `f38db34`、`2543cae` 改了 `raw_simplifier.ML`）`extended_cong` 还没有合并（读到：两棵树的 git；SKILL.md 3.7 第 1 步）。
  - 发布 `extended_cong` 时，它的 `tools/patched_files.txt` 与 `tools/signature_additions.txt` 要带上这个文件和它的两个签名（SKILL.md 3.4 第 3 步）。

## 9. 测试与测量【本会话定；已照做，结果在第 11 节】

办法与引擎的测试相同：源文件用 `ML_file` 装进 cslh19 共享树上 HOL 之上的一个小 session（经作者批过的 `run.sh`），失败就是构建出错；测试不提交。

- **模块自己的测试**（`ai-artifacts/cong_entailment_engine_tests/Test_Generation_Cache.thy`；键用整数，依赖用几个当场造的 ref；除写明的之外上限用 4）：
  1. 放了能查到；别的键查不到；别的依赖对象查不到；内容相等但不是同一个对象的依赖查不到（`eq_dep` 是 `pointer_eq` 时）。
  2. 同一个键、两个依赖：并排留着，轮流查都命中；同一个键、同一个依赖再放一次：查到的是后放的那个结果。
     （"每个依赖至多一对"从接口看不出来；2 × 上限 这个界不靠它；它靠读代码核对。）
  3. 交换：放满上限再放一个，先前的还查得到（在旧的一代里）；在旧的一代里被查到过的，再过一次交换还在；没被查到过的，第二次交换之后查不到。
     （查到一次会抄一次、多算一次插入，所以这一项在查过之后再放四个：抄了的话在第三个上交换，没抄的话在第四个上交换，两种情形都交换一次。）
  4. 在新的一代里命中什么也不写：放 3 对，把其中一对查 8 次；另外两对仍然查得到。
  5. 一批跨过上限：往空的缓存里一批放 2 × 上限 + 1 个不同的键；前"上限"个查不到（先查它们），后"上限 + 1"个都查得到。
  6. 线程，两趟：上限不小于 12,000（不发生交换）时四个线程同时插入 12,000 个不同的键，全部查得到；上限为 4 时读与带交换的写同时跑，每次命中拿到的都是为那个键放进去的结果。
  7. mutant（故意做错的一份代码，装回去时上面的测试必须失败），七个：查的时候不比依赖；在旧的一代里找到不抄；交换时丢掉新的一代而不是旧的；`size` 在交换后不归一；
     插入不拿锁（第 6 项的第一趟失败）；在新的一代里命中也插入（第 4 项失败）；一批只在开头查一次上限（第 5 项失败）。
     另有一个针对引擎的测试的：完全不查旧的一代（引擎的 `Test_Cache` 里"在旧的一代里命中交回存着的回答"那一项失败）。
- **只靠读代码与论证、没有测试的**（5.3）：中断；每个依赖至多一对（第 2 项）；2 × 上限 这个界（接口里没有数对子的函数）；
  在新的一代里命中不拿锁（一个每次查都拿锁、但不插入的 mutant 能通过上面全部测试，单线程下命中的花费也分不出来）；
  新来的依赖放在小表最前面；小表留着依赖对象，所以它的地址不被别的对象用上；
  两个线程在同一个（键，依赖）上同时落空时后插入的换掉先插入的；弱序的处理器（ARM64）上不加锁的读（引擎计划 6.3）。
- **在 Pure 自举里编得过**：小 session 里的 `ML_file` 查不出这一点。模块在 `ROOT.ML` 里的那一行（`Concurrent/cache.ML` 之后）随引擎的那一行一起加，照同一条规矩（引擎计划第 7 节"接下来"第 1 点）；
  两行都靠在 cslh19 的私有树里构建 Pure 与 HOL 来查【作者 2026-12-02 02:31 的授权，引擎计划 2.5】。树里多一个文件 `Concurrent/generation_cache.ML` 这件事 07:44 告诉了 extended cong；`ROOT.ML` 的两行加之前再告诉它。
- **引擎**：`Engine.thy` 在 `cong_entailment.ML` 之前加载 `generation_cache.ML`，`run_tests.sh` 两个文件都送。
  整套测试重跑（`Test_Cache`：换 class algebra、7140 个问题超过上限、多线程；oracle 的 172,970 个有序对），结果与改之前相同。
  "缓存一次都不命中"现有的测试查得出：`Test_Basic` 把同一个问题问两次，要求两次交回的条件是同一个对象（338–341）。
- **测量**：改前改后的一次命中（第 6 节"花费"）。

## 10. 各项由谁定了；现在没有等作者定的

1. 【作者 12-02 07:29 定了】模块的名字：`Generation_Cache`（文件名随它；放在 `Pure/Concurrent/` 是本会话定的）。
2. 【本会话定了；作者 12-02 08:08 交给本会话】放在哪里：`extended_cong` 的分支里（第 8 节）。
3. 【本会话定：第一版不做；concept 那边若要，到时再定】要不要限制一张小表的长度（比如每个键只留最新的若干个依赖）。
   引擎用不上；concept 那边要不要，取决于它的 `dep` 最后写成什么（第 7 节第 1、2 条），现在定不了。
   模块的说明（`generation_cache.ML` 里小表那条注释）写明了查一次的花费随小表的长度增长。
4. 【本会话定了】整个设计（第 5、6 节）：本会话报给他请他批；照本会话对他 07:29 那句话的读法（第 3 节第 6 条），这不必拿去问他；
   本会话照方案评审通过的第二版定下并写了代码。
5. 引擎的代码评审（2026-12-02 04:56 至 06:01，裁决 `ai-artifacts/cong_entailment_code_review_team_2026-12-02/judgement.md`）没有改缓存的机制（它的第 4 节）。
   与模块有关的带进模块：K20（每个键的那张小表在代码里不叫 `slot`，那个词在引擎计划里指 extended cong 的求解槽）；K11（`Test_Cache` 添一个在旧的一代里命中的测试）。
   方案评审的裁决附的条件（那次代码评审若改到缓存的机制，带进模块的那处改动要单独评审）因此没有触发。

## 11. 做到哪里

- **代码写了**（2026-12-02 07:31 至 07:42），**提交了**（10:03，分支 `Isabelle2026/extended_cong`：模块 `86fcbee`，引擎 `bdb386a`；
  作者 10:03 批的：「批准提交，可以随推送一起推到 origin」；随 extended cong 合并 base 之后的推送到了 origin）。测试没有提交；本文件 12-07 提交在 MLML 的 `main` 上。
  - 模块 `src/Pure/Concurrent/generation_cache.ML`（103 行）在 extended_cong 的私有树里，照 5.2、5.3；一个键在一代里的那张小表在代码里叫 `results`；
    文件开头的说明里写着 5.3 对用它的一方的要求。
    还没有进 `Pure/ROOT.ML`（随引擎的那一行一起加，第 9 节）；现在与引擎一样，在小 session 里用 `ML_file` 加载。
  - 引擎 `src/Pure/cong_entailment.ML` 照第 6 节改用它（实例 `Answers`；1721 行，少了原来那四十来行）。
  - 测试 `ai-artifacts/cong_entailment_engine_tests/Test_Generation_Cache.thy`（第 9 节的第 1 至 6 项）；`Engine.thy` 先加载模块再加载引擎，`run_tests.sh` 两个文件都送。
  - 全套（模块的测试加引擎的全部测试）07:34 通过；对照程序 172,970 个有序对，0 处差异；命中的花费没有变（第 6 节）。
  - mutant 07:41 全部跑过：模块的七个各自失败在自己针对的那项测试上；"完全不查旧的一代"那个失败在引擎的 `Test_Cache` 上；
    引擎自己的二十个在改用模块之后的代码上又各跑一次，都被抓到。
  - 一个 Opus agent 核对了代码、测试与两份计划的文字（`ai-artifacts/generation_cache_code_and_plans_check_2026-12-02.md`）：没有错的结果，它指出的十七处都改了。
    之后代码只动了注释与一处小标题；全套 08:05 再跑通过（mutant 是在动注释之前的代码上跑的）。
  - 在 Pure 自举里编过了：`ROOT.ML` 的那一行 12-02 10:12 加了，cslh19 的私有树里构建 Pure 10:19 通过（引擎计划第 7 节）。
  - 对着 Pure 里加载的模块与引擎跑了一遍测试（12-02 11:09，私有树；模块自己的测试与引擎的全部测试都通过，引擎计划第 7 节）。
  - `ROOT.ML` 的两行与 `attrib.ML` 的一行 11:47 提交并推送了（`ba0dcc9`；作者 11:46：「提交并推送那三行」）。模块这边没有剩下要做的。
- 方案评审做完了（2026-12-02 05:05 至 05:44；三个评审员、一个汇总、四个辩护、一个裁决，只读不跑）：
  任务书 `ai-artifacts/general_cache_module_plan_review_brief_2026-12-02.md`，结果在 `ai-artifacts/general_cache_module_plan_review_2026-12-02/`，裁决 `judgement.md`。
  - 裁决：机制与接口成立，没有一条意见找到错的结果、破掉的上限或线程上的危险。十六条意见里一条不成立，其余成立或部分成立。
  - 评审的意见里判为要作者定的只有一件：放在哪里（裁决指出第一版建议的那种放法并不独立于 `generic_mksimps`、真正独立的那一种没有列）；
    四种放法 07:29 讲给了他，他 08:08 把这件事交给本会话定（第 3 节第 7 条；第 8 节）。
    名字他 07:29 批了；整个设计照本会话对他那句话的读法由本会话定（第 3 节第 6 条；第 10 节第 1、4 条）。
  - 其余由本会话在方案里改，都已改进本版：接口的键改为 `Key: KEY`、小表改用 `AList`、锁的名字固定（5.1、5.2、5.3）；"过期"的说法改准确（5.3）；
    补上中断、不加锁的读为什么安全、`pointer_eq` 的含义、结果带定理时的陷阱（5.3）；5.4 的选法改对；5.5 的一处理由改对、第 1 条补了一句、添了第 9、10 条；
    第 6 节写明与原来的三处出入；第 7 节第 4 条重写、添第 5 条；第 9 节的测试改了一处做不到的、添了两个测试与两个 mutant、写明自举与引擎测试 session 的事；
    第 4 节改了两处事实、添了三条。
  - **裁决明说：照它写的改完之后只要校对、不必再评审，然后可以报给作者批。** 06:07 报给了他。
- 校对做过了（一个 Opus agent，`ai-artifacts/general_cache_module_plan_proofread_1_2026-12-02.md`）：十五处修补都在、没有一处比裁决写的大、裁决判不成立的都没有采纳；
  它另指出十一处（三处事实不准、三处状态、五处措辞），都已改；它在纸上推过第 9 节的测试与 mutant，核过第 8 节的事实、接口与第 6 节的实例是合法的 ML。裁决的两个条件都满足。
- concept B2 的四个问题 05:05 答了（答案就是第一版的第 4 至 8 节），并告诉它：作者批之前不要照本方案动手。
  第二版改到的、与它有关的（5.2 的键改为 `Key: KEY`；5.3 的要求第 3、5 条；第 7 节第 4、5 条；第 8 节的四种放法）06:06 告诉了它。
  07:44 又告诉了它：模块已有代码、名字批了、接口定了；它可以照接口设计，但从 concept 的树里还加载不到这个文件。
  08:10 告诉了它与 extended cong：文件定在 `extended_cong` 的分支里；作者说 concept 会 rebase 到 `extended_cong` 上面（原话与转录的位置给了它们，
  请它们各自向他确认）；第 8 节"由此要做的"那三件。
