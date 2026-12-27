# Plan: in concept extraction, the steps at the fact handed over itself always begin

- Zone B (the reasoner). Keeper: concept B2. Written 2026-12-26 from the decision of a dedicated Fable agent
  (`concept_simplicity_audit_2026-12-22/root_in_full/REPORT_fable_2026-12-26.md`; its probes and their outputs are in that directory).
- State: reviewed three times, 2026-12-26 (`concept_simplicity_audit_2026-12-22/root_in_full/plan_review/ruling.md`, `plan_review2/ruling.md`,
  and the narrow third on section 3.9 and its fit with 3.8, `plan_review3/ruling.md`): accepted by the third review's judge once its six rulings
  are entered, all of them the keeper's to settle; they are entered below. No further review is asked.
  Decided by dedicated Fable agents, for the owner (section 9): the relation route (section 3.8), a stored item with premises (section 3.9)
  and a fact whose entry is new (section 10). Nothing is implemented.
- Line numbers: `contrib/concept/concept_reasoner.ML` ("CR") at commit a7e698a.
  At HEAD 2e19454 (other sessions' commits; they change CR at lines 150 and 3103 to 3145 only) every CR line below is +1.
- "D" is `CONCEPT_DESIGN_B_REASONING.md`.

## 1. The rule

- The owner, 2026-12-26 06:21:31 UTC: 「可以」, to
  "concept 这边也照你的规矩改，交来的 fact 自己身上的规则不看预算、总是开始，可以吗？".
- His reason, 03:22:51: 「如果一个节点（无论是 concept fact 还是 template）的前向作用分支很多时，如果预算太少，那似乎就永远没有办法把这些分支激活了。
  对于非 root 的 node，我们可以 note node[apply_template] 或者 note node[concept_intro] 来令其作为 root 来去扩散。
  但如果这样还不足以作用其所有前向分支，那这些前向分支在此预算下就永远没有办法被作用了」.
- It is his rule for the walk of template applications (2026-12-25 14:37:28, decided there 16:02:49), now for concept:
  the fact handed over is opened whatever the limit and the count; any other step begins only while the count allows; a step begun is completed.
- What must hold afterwards: under a fixed limit every branch can be reached by handing over the fact and then, where needed, the nodes below it.
- The order of work is his, 06:26:26: 「建议要先写方案，走方案评审后再动代码，动完代码要代码评审」.

## 2. What fails today

At a limit n ≥ 1 (D 13.2, 13.3; CR as cited):
- A concept fact whose activation list will form about n − 1 items or more: its instance term is not taken apart.
  The fact counts 1 and its estimate `to_form` enters `full` (CR 5091) before the check (CR 6471).
- A counted batch in the fact's own activation comes after the whole first stage (`rounds`, CR 6764 to 6769) and is stopped where that stage used the count (CR 6296).
- A relation part of a conjunction, and a later part after earlier parts used the count (`qr Zr' ∧ qr Zr ∧ P 0` at the limits 2 to 5).
- A fact with a premise at the limit 2: the batch is refused by the size reading alone (CR 5101), the count being 1.
- At the limit 0 nothing at the fact begins.
- The fact is then noted `Capped {limit = n}`; handed over again at n nothing is done (CR 7080 to 7085).
- Probe (`root_in_full/probes/own_0.out`): at the limits 0 and 1, `bag (bprod (bprod Ba Bb) Bc)`, then `bag (bprod Ba Bb)`, then `bag Ba` handed over
  one after the other: none of the three hand-overs does anything.

## 3. The change

### 3.1 The fact itself
- One notion, which the code and D already have: the fact that came in and, where it is a conjunction or a universal quantification, each of its parts.
  In the code: a node with `stated = true` (CR 6772 to 6775, 6804 to 6807). In D: 28, "遍历的根，即进来的那条 fact 与它打开成的各部分".
- A HOL implication or a bounded quantification is opened by the ordinary rules `mp` and `bspec` (D 23): the root's own step is that rule,
  and what is inside is its product, a node below. Stated with `⟹` and `⋀`, the same fact is the fact itself.

### 3.2 The steps that always begin
A step at such a node, on the node's own fact, begins whatever the limit: neither the count, nor the estimate, nor the size is asked. Four places:
1. the batch of `[concept_extraction]` rules on it (`visit_relation`, CR 6550);
2. taking its instance term apart (`visit_entries`, CR 6471);
3. the batch at each entry that it puts for itself (`fetch_at`, CR 6296), reached from its activation (CR 6083)
   and from the forward-use rules fetched alone where the table already has its entry (CR 6451).
   Its entries are what `strengthen` makes of the fact (CR 3568 to 3610): the fact, its companion, its base fact.
   - Whichever node comes to that batch first: the batch is the part's own where the theorem it is applied to is the fact of a
     stated node or one of its entries. In one hand-over with several parts, a part can be an item of an earlier part's list
     (`Q ⟹ hold Hc ∧ bag Bc`, `bag Bc` an item of `hold`); the batch is then reached first through that item.
     (The code review, ruling 1; section 9 item 1, the second decision.)
   - By the theorem, not by the place: a batch at the same stand-in on another theorem stays a node below. A passed-over item with a
     mark stands, under premises, on the rule of its mark (`ring R ⟹ comm_group (ring.add R)`), not on the stated
     `Q ⟹ comm_group (ring.add R)`: its stop holds real work (run: `owner_items_2026-12-26/OS11/logs/p1_os11.compact`, sections MV, MA).
   - Run (`OS11/logs/p0_pkg.compact`, `p1_os11.compact`): with the test made by the route that reached the batch, `Q ⟹ hold Hc ∧ bag Bc` at
     0 to 3 is capped, prints the line and leaves the piece `bag Bc ⟹ bag Bc` although its entries are those of the limit 4, and
     `Q ⟹ bag Bc ∧ hold Hc` is clean; a theory keeps the piece and a later fact that meets it warns in turn.
     With the test on the theorem both orders are clean at 0 to 4, with the same entries, also declared in a theory.
   - What remains of the order (the narrow review, ruling 1): a part's entries count as the fact itself once that part is
     visited in the traversal. The relation route's work in the first stage can come before a later part's visit, so there the order
     matters where the root's premises are exactly a `D s` that the relation part's rules give, or the form of an item of it
     (a fact whose premise one of its own parts gives; no natural instance is known). A part already noted complete has no
     recorded entries, so only its key counts. Before this test that batch was refused in both orders.
     Run on a built case (`root_in_full/impl/os11_optional_runs.md`, O1 and O4; probe `impl/probe/os11/OS11_Opt_C.thy`):
     `dk3 zmk ⟹ qk3 zmk ∧ ka ki` (the relation part first) at 0 to 3 is capped with the piece `kb ki ⟹ kb ki` and the line, before and
     after the test; `dk3 zmk ⟹ ka ki ∧ qk3 zmk` has that piece before and is clean after; the entries are the same in every case.
     After `Q ⟹ ka ki` alone at 100, both orders of the conjunction at 0 to 3 leave the piece, before and after.
4. the continuation of a piece of work that the limit stopped earlier at this very fact (`continue`, CR 6697).
   Without it, a node below whose entry the table has, handed over itself, gets its rules applied, but the old piece stays,
   the fact is noted capped and the limit's line is printed.
   - A piece is met once in a traversal, by the first node that meets it (CR 5459 to 5467), and in a conjunction another part may meet it first
     (a part that is passed over as capped still meets its entries, CR 6477 to 6484). So the test is on the piece, against all the stated nodes,
     whichever node met it (the second review, concern 4; the first probe tested only the node that met it, and the result then depends on the
     order of the parts; run: section 5, `premised_item/probes/P/PI_Conj.thy`).
   - The batch of an entry with premises is kept at its stand-in `P ⟹ P` (CR 6114, 6136, 6291 to 6292; D 28), shared by every route that reaches it.
     It is the fact's own batch, as `kept_here` (CR 6116) already treats it; so place 4 takes the stand-in's piece too (the first review, concern 1).
   - Run (`root_in_full/relation_route/logs/p_4s`, `p_4`), in a proof, `Q ⟹ bag (bprod Ba Bb)` and then the node below `Q ⟹ bag Ba` at the same limit:
     with the stand-in, at the limits 0 to 3, the piece is continued, none is left, the node is not capped, no line is printed;
     where the batch holds rules about an arbitrary structure they are applied, and the entries equal those of one hand-over at 100.
     Without it, at 0 to 2: "did not continue 1 piece", the node capped, the line printed, those rules not applied.
   - Its continuation applies the batch's forward-use rules again on the stand-in (`bag Ba ⟹ relb Ba` beside `Q ⟹ relb Ba`),
     as such a continuation does today at a higher limit.
   - The stand-in of the fact's own key counts too. A stated node's key is the fact's own proposition; its entries are what `strengthen` gives.
     The key is not among the entries in one case: strengthening has put a companion in the fact's place (D 3.6).
     The batch at such a fact is fetched at the fact's own form before it is stored, and under premises it is keyed by the stand-in of that form,
     not of the companion's (`fetch_item`, `store`, `fetch_at`).
     Place 3 already runs at that stand-in with `own = true`, and a theory's kept piece there is continued by identity.
     So "own" at place 4 is: the key of a stated node, one of its entries, or the stand-in of any of these that has premises.
     (Section 9 item 3, the second decision; the probes of sections 3.8 and 3.9 were all run with this form.)
   - Run (`owner_items_2026-12-26/OS10/logs/p1_pkg.compact`, `p1_pkg_form_s.compact`; limits 0 to 3 alike), in a proof: `comm_monoid zmk` stores its item
     `kt zmk ⟹ ka ki` as the companion `kt zmk ⟹ kb ki` and leaves two pieces, keyed `ka ki ⟹ ka ki` and `kt zmk ⟹ ka ki`. The item handed over:
     with the stand-in of its own key, "continued 2 pieces", nothing left, not capped, no line;
     with the entries' stand-ins only, "continued 1", "did not continue 1", capped, the line, and no later hand-over at that limit continues the other.
   - The companion `kt zmk ⟹ kb ki` handed over continues neither piece at those limits: they were stopped at the item, another proposition.
     It meets them (they are named under its entry) and continues them while the count and the size allow; else D 34's line. An accepted cost (section 9 item 3).

### 3.3 What does not change
- Counting: a step at the fact itself counts what it counts today (nothing for the rules batch at a fact that came in or for taking apart;
  1 for a batch with a forward-use rule or a repeat; 1 per concept fact it gives, with the items its activation forms; 1 per continued piece).
- `full`, `fits`, `may_begin`, `to_form` for every other step. The loop detection is asked before the limit, as today, and its bound (CR 5210) stays.
- Nodes below, which look at the count as today: an item of the fact's activation list and the batch at it (unless the item's theorem is
  itself a stated part or one of its entries: section 3.2 item 3); the facts that a rule about an arbitrary structure
  walks to (`run_extra`); products of forward-use rules; places; further work of results; supplementary activations.
- Activations are never refused (D 13.3).
- The note's rule: `Capped {limit = n}` where the limit left work below the fact, else `Not_Capped`. New is only that no refusal is at the fact itself.

### 3.4 Every start of a traversal alike
No site is excepted; the test is `stated` everywhere.

| Start | The fact itself | What changes there |
|---|---|---|
| a single theorem (proof, attribute, hook) | the root | as section 2 |
| a conjunction or `∀` | each part | both parts' steps begin, whichever part comes to them first (section 3.2 item 3). Work below the parts uses the count in the order of work: at a limit exactly used up the order of the parts decides which of it begins, and under which part what the limit stops there is named, as today (section 9 item 1) |
| several facts together | each theorem (its own traversal and count, CR 7124) | each alike |
| the second traversal at a higher limit (`again`, CR 7001) | the same root | alike; at the same or a lower limit nothing, as today |
| a late pass (`late_start`; `complete_layer`) | its root (`stated`) | the limit 0; and, at a walked row with premises, the small limits where the stand-in is more than the limit larger than the row (CR 6114, 6296, 5101; `gm ?S ⟹ comm_group (gprod …)`: 15 symbols against 11, refused by size at 1 to 3 today; read, not run). The tests reach only 0 |
| a theory-level declaration (`destruction_entries`, CR 7553) | the root; its own step is the continuation of a kept piece of the same identity | alike |
| nested runs at the limit 50 (the handler of simp, premises of `concept_fact`, host premises) | the root | alike; a fact capped outside is still passed over inside (CR 7086) |
| computing an activation list (`declare_activation`, CR 7314) | the root | alike; what the limit stops there is dropped today, so this only adds |
| a continued piece | place 4 where the piece is a step at the fact itself | else it looks at the count as today |

### 3.5 Afterwards
- The same fact handed over again at n: nothing, rightly: its own steps are done.
- A node below has no note (CR 6883 to 6889): handed over itself it is a first traversal with its own count, and its own steps begin.
- Probe (`own_4.out`, part F, run at the limits 0, 1 and 2; not at 3): the chain of section 2 gives all three `relb` facts.
  The first two hand-overs stop work below them, are noted capped and print the limit's line, rightly;
  the last continues its piece: no piece is left and no line is printed. Part B (one fact with a chain of rules) ran at 0 to 3 and behaves alike.
- Not covered by the four places:
  - The relation route (the first review, concern 2): section 3.8, decided by a Fable agent, for the owner.
  - A fact whose entry is new, such as a passed-over item handed over itself (the first review, concern 9): section 10, decided by a Fable agent, for the owner.
  - A stored item with premises (the second review, concern 6): section 3.9, decided by a Fable agent, for the owner.
- Still not reached under a fixed limit, as today:
  - a product that cannot be handed over (a structure term headed by a schematic variable);
  - work stopped in an activation list or a nested run is dropped (D 13.3, 13.4).
- A piece named under no entry is dropped (CR 6897), but nothing is lost: its node has no note, and stated by the user it is a root.
- As today (the code review, ruling 13): a relation node below, handed over alone in a proof, gets its own rules (place 1).
  It has no entries and meets nothing, so the piece stopped at it stays, named under the entries above it, and the fact above stays capped.
  A later fact that meets those entries continues it (counted 1, its rules applied again, nothing new) or, refused, prints D 34's line.
  Handed over within a conjunction whose concept part meets the piece, it is continued by place 4. At theory level `continuing` takes it by identity.
  As today at the limits 1 and above; at 0 today the relation's own rules do not begin either.

### 3.6 The limits 0, 1, 2 (probe: `own_0.out` today, `own_3.out`, `own_4.out`)

| Fact | Limit | Today | Changed |
|---|---|---|---|
| `ev (Suc 0) 0`, two rules | 0 | nothing | `ev 0 (Suc (Suc 0))`; its batch stopped: a capped note and the line, no piece (it is named under no entry, section 3.5) |
| | 1, 2 | 2 and 3 products | the same |
| `bag (bprod Ba Bb)`, forward-use rules | 0, 1 | entry only | `relb (bprod Ba Bb)`, `bag Ba`; the batch at `bag Ba` stopped |
| `twin (pair G K)`, an instance | 0 to 3 | not taken apart (count 1, estimate 4) | `comm_group G`, `comm_group K`; not capped, no line |
| `bag Bc ∧ ev (Suc 0) 0` | 0, 1 | nothing at either part | both parts' rules |
| `Q ⟹ bag (bprod Ba Bb)` | 0, 1, 2 | nothing | `Q ⟹ bag Ba` |

At 0: the fact's own steps and nothing behind them; where nothing behind was wanted, no warning.

### 3.7 The end, and the bound
- Only steps at `stated` nodes are freed: the parts of the fact, finitely many, fixed before the traversal runs. No product is `stated`.
- Each freed step is made once (CR 6537, 6468, 5630; a piece is continued once, CR 6699).
- Every other counted step begins only below the limit and adds at least 1, as today (D 13.2).
- Beyond the limit one traversal makes at most, for each part of the fact: one application of each extraction rule that fits it;
  or one taking apart of its instance term and one batch at each of its at most 2 entries, each rule once; and one continuation of each piece stopped at it,
  the piece at the stand-in of its key or of an entry with premises included (it counts 1, as every continued piece).
  What these give is put, counted and activated, as for any step begun today.

### 3.8 The relation route: its stopped work is named under the product put too

Decided by a dedicated Fable agent (`root_in_full/relation_route/REPORT_fable_2026-12-26.md`, with its runs); it changes a sentence of D 31.2
that the owner approved, so it needs his approval (section 9 item 7). Probe rules: `ringI_q: qr ?R ⟹ comm_group (ring.add ?R) ⟹ ring ?R`
(a rule about an arbitrary structure under the relation `qr`), `rq: ring ?R ⟹ relq ?R` (forward-use), `rs: ring ?R ⟹ sring ?R` (a user-registered entailment).
- Today (D 31.2): the relation fact `qr Rc` puts the product `comm_group (ring.add Rc) ⟹ ring Rc`; the product put on this route always has premises
  (CR 3740 to 3741, 3759, 6512). It is not taken apart or activated: that is done at the stand-in `ring Rc ⟹ ring Rc` (`run_extra … NONE NONE`, CR 6558),
  and a batch that the limit stops there is named under the stand-in's entries alone (CR 6388 to 6390, 6853).
- What fails, run (`logs/p_0`, `p_4s`): `qr Rc` at the limits 0 to 3 stops the batch at `ring Rc` (at 1 to 3 by the size reading alone, the count being 0)
  and prints the line. Then the product as it was put (`ringI_q[OF ‹qr Rc›]`), handed over in a proof at the same limit: `rq` is applied on it,
  `rs` is not, the piece stays, and nothing is printed. So the owner's rule itself fails at this fact, silently.
  Today this shows at the limits 2 and 3; with the four places alone, at 0 to 3.
- `ring Rc` itself is never put by this route. Stated without premises it is new, is activated, and gets every rule at the limits 0 to 3;
  the old piece and the capped note of `qr Rc` stay. Where the other premises of the rule cannot be proved, `ring Rc` cannot be stated,
  and then no hand-over reaches those rules at that limit.
- The change: what the limit stops at the stand-in or below it is named under the entries of the product put too. `put_product` gives the entries of its place,
  and `visit_relation` puts them at the head of the chain that it hands to `run_extra`. Then the product handed over meets the stopped batch as every fact
  meets work named under its entry (CR 6435, unchanged), and place 4 continues it: the product has premises, and the batch's key is its stand-in.
  Six code lines in two functions; no new function, field, data or text; `meet`, `continue`, `fetch_at`, `visit_entries` are untouched.
- Why this and not an exception: an entry that a traversal puts has had its batch, or the stopped batch is named under it
  (items without premises: CR 5921 to 5924 with 6291 to 6293; first-stage facts: CR 6433, 6586); the product is put without either.
  So is a stored item with premises: its stopped batch is named under the stand-in's entries and the chain of the fact above it
  (CR 6136, 6291 to 6293, 6853; `item_meet` probe M1). That case is section 3.9: the two are one rule in words and two sites in code.
- Run with it (`logs/p_4sn`, `q_4sn`, `r_4sn`), limits 0 to 3: the product continues the piece ("continued 1 piece … entry: comm_group (ring.add Rc) ⟹ ring Rc"),
  `sring Rc ⟹ comm_group undefined` is stored, none is left, the product is not capped, no line. Alike for a relation fact with a premise
  at the limit 0 (at 1 to 3 the premise makes the fact larger, the size reading lets the batch at the stand-in begin, and nothing is stopped),
  for a relation below a concept fact, and for two rules under one relation: each product continues its own piece and only its own.
- What comes with it:
  - At theory level the stopped batch, dropped today, is kept under the product's entry; a later declaration or proof that reaches the product continues it.
    A piece can stay kept after `ring Rc` itself was declared without premises, until something reaches the product.
  - The product handed over prints the limit's line wherever the relation fact left work below the stand-in's items that the product meets and
    cannot continue (D 34). On this route that is usual at small limits, not only at a count exactly used up: a piece is read against the size of the
    fact that recorded it (D 13.2; CR 6852, 6697, 5101), here the small relation fact, so a piece that the size reading stopped is continued
    at the same limit only by the node at which it was stopped, handed over (place 4).
    Run (`q_4sn`, part D): with `rf: ring ?R ⟹ bag (bfor ?R)`, `qr Rc` at the limits 4 and 5 leaves the batch of `ring Rc ⟹ bag (bfor Rc)`,
    refused by size (9 symbols against 3 and the limit, the count being 3); the product at 4 and 5 prints the line; that node handed over then continues it.
    At 0 to 3 the product's own continuation leaves the deeper batch likewise.
  - Another relation fact that puts the same product meets those pieces at the put, one step before the stand-in; the trace's `entry:` is the product.
  - Beyond the limit, at the product: one continuation of each piece at its stand-in that is named under it, each counting 1:
    the batch and, on a term made by an instance, the taking apart at the stand-in (CR 6407, 6471; dropped today at a root, kept and continued with this;
    read, not run). There is one piece per fact that recorded the stop, a piece that another fact left at the stand-in included;
    a second continuation of one batch applies nothing.
- If the owner refuses: the exception as he would be told it. On the relation route, after the limit stops the batch at `D t`, the product handed over
  with its premises gets the forward-use rules only; the rules about an arbitrary structure under `D` are not applied at that limit and nothing says so.
  The user proves `D t` itself and hands it over, or raises the limit and hands the relation fact over again;
  where the rule's other premises cannot be proved there is no way at that limit.

### 3.9 A stored item with premises: its stopped batch is named under the item's own entries too

Decided by a dedicated Fable agent (`root_in_full/premised_item/REPORT_fable_2026-12-26.md`, with its runs; the second review, concern 6),
for the owner (section 9 item 9). Probe (`premised_item/probes/P/PI_Item.thy`): `hold` has one item `bag Bc` without a mark, stored on
`Q ⟹ hold Hc` as `Q ⟹ bag Bc`; under `bag` the forward-use rule `bq` and the row `rb: bag ?B ⟹ sbag ?B`; `sbag` has one more item,
so that "`rb` was applied" shows as the entry `sbag Bc ⟹ pt Pc`.
- Today, and with the pieces of sections 3.1 to 3.8 and 10: the batch at an item is fetched before the item is stored, at the node and chain of the
  activation that stores it (`fetch_item`, CR 5916 to 5925; `store`, CR 6055, 6076). For an item with premises its place is the stand-in
  (CR 6114, 6136), and a batch that the limit stops there is named under the stand-in's entries and that chain, not under the item's own entry
  (CR 6291 to 6293, 6853). An item without premises has the naming already: the fact of its place is the item itself.
- What fails, run (`logs/b_*`, 729 hand-overs each, in a proof): `Q ⟹ hold Hc` at the limits 0, 1, 2 stores the item, the batch at `bag Bc` is refused,
  the fact is capped and the limit's line printed. Then `Q ⟹ bag Bc` at the same limit: with the plan's other pieces it is silent, `bq` alone is applied
  (at 0 and 1 by place 3), `rb` never; the piece stays, the item is not capped, nothing is printed. At the limit 100 afterwards the same: nothing at all.
  So no limit gets the item's rows by handing the item over; only the fact handed over again at a higher limit does.
- The change: what the limit stops at a place that stands on a stand-in is named under the entries of the theorem at that place too;
  for a stored item, the entry of the item as stored (CR 6033, 6055, 6076): `Q ⟹ P` for an item without a mark (probe S);
  for an item with a mark on a fact with premises, `E w ⟹ P`, its mark's rule on the term recorded for its premise (D 26).
  `Q ⟹ P` handed over in that case is a new fact and does its own steps.
  The case with a mark is run (`root_in_full/marked_item/REPORT_opus_2026-12-26.md`, probe `MI_Item.thy`, after the pattern of
  `tests/Item_Rules/Items_Moved.thy`): `Q ⟹ mh (mkh c)` stores `mh (mkh c) ⟹ bag (Fh c)`; with the change the stopped batch is named under that
  entry too, the stored item handed over at 0, 1, 2 (or at 100 afterwards) continues it, the row is applied, no piece is left, no line;
  without the change it is silent at every limit; `Q ⟹ bag (Fh c)` handed over is a new entry and does its own steps under both,
  and does not meet the fact's piece, which stays until the stored item is handed over.
  One function, `fetch_at`'s local `batch ()` (CR 6293), three lines (`premised_item/name_under_item.diff`);
  no new place in the owner's rule, no new test in `continue`, nothing new that a fact meets.
  The item handed over is a stated node whose entry is not new, so it meets the piece (CR 6435); the piece's key is the stand-in of that entry,
  so place 4 with the stand-in begins it whatever the limit.
- Run with it: "continued 1 … entry: Q ⟹ bag Bc" at 0, 1, 2, `rb` applied, `sbag Bc ⟹ pt Pc` stored, no piece left, no line; handed over again: nothing.
  At 3 and above nothing is stopped and every variant agrees. After the fact at 0 and the item at 0, the item at 100 does everything.
- The same gap, closed by it (each run at the limits named in the report): the forward half's extra item; a stored item below the product of the
  relation route; an item with a schematic variable; two facts that stored the same item ("continued 2", the second continuation applies nothing);
  an item recorded as complete before the fact left its piece. Two levels: the item continues its batch, the batch of the item below is refused as a
  node below, the new piece is named under the item handed over, the item is capped and the line printed; the item below, handed over, continues it.
- Not a gap without it (run): theory level and a proof of that theory (the item continues the kept piece at its place; for the item handed over
  only the kept piece's names change); an item without premises; the fact and its stored item in one conjunction (place 4 on all the stated nodes);
  an item with premises that is passed over and not stored, and an instance of a stored schematic item: handed over, each is a new fact and does its own steps.
  - For a passed-over item the theorem at its place is its mark's rule (`ring R ⟹ comm_group (ring.add R)`; CR 5964 to 5992), so its hand-over
    is as before (probe PC: only the names differ). What the change gives it is the naming that an item without premises has today:
    a later fact that passes the same item meets the piece and, where it may, continues it (PA at 4, 5 and 100 with the change is PB today);
    where it may not, D 34's line (PA at 3; PB at 2 and 3 today).
- With section 3.8 it is one rule in words: what the limit stops at a place is named under the entries of the theorem at that place.
  - In `fetch_at` that is the theorem it holds, put or not: a stored item, and also a passed-over item, as without premises.
    At an item it is the refused batch alone that gets the name.
  - On the relation route it is the product put, through the chain, and so for everything below the stand-in (section 3.8).
  - It is needed wherever the theorem is put, because a put theorem handed over is not activated and fetches without rows (CR 6449 to 6457).
  - `run_extra` also makes a stand-in on the walked route (CR 6203, 6331). Its product is never put (D 31.2), so nothing is named under it and
    nothing needs to be: handed over it is new and does its own steps (place 3; probe `PI_More` I for another theorem at the same stand-in;
    for a walked product read, not run).
  - It stays two sites in code: `fetch_at` (CR 6136) holds the theorem; `run_extra` (CR 6340) on the relation route holds none where the row has
    further premises; there `put_product` puts it and section 3.8 hands its entries in. Neither covers the other (run at 0, 1, 3): section 3.9
    without 3.8, the product handed over is silent; 3.8 without 3.9, the product continues its piece and the stored item below it is silent;
    both, each continues its own.
- The whole change then reads as two rules.
  - Rule A (the owner's of 2026-12-26 06:21:31 UTC; sections 3.1 to 3.7): at the fact handed over, at each of its stated parts, its own steps
    always begin: its rules, its taking apart, the batch at each of its entries, and the continuation of the work it meets (rule B) that was stopped
    before at that same place, the place of a fact or entry with premises being its stand-in.
  - Rule B (sections 3.8, 3.9, 10): what the limit stops at a place is named under the entries of the theorem at that place,
    and a fact handed over meets each of its entries, new or not.
  - B is what the code's comment states for items (CR 5861 to 5870) and D 13.3 for the routes; it failed at three places.
  - That these are all rests on where a theorem is put: the callers of `put_entries` are `visit_entries` (CR 6427), which names under the fact's
    entries already; `store` (CR 5563), section 3.9; `put_product` (CR 6517), section 3.8. The walked product is not put.
    Read; the completeness is inferred.
- What comes with it:
  - Beyond the limit: one counted step per piece left at the item (the batch that was refused), nothing below it; what the continued batch makes
    are nodes below and begin only while the count allows.
  - At another fact (D 34's exception): once the piece is named under the item's entry, every later node that meets that entry meets the piece:
    a fact that stores or passes over the item, or one that a rule gives or walks to. Unless that node is the item handed over (place 4),
    the piece begins only while the count and the size reading allow, the size being that of the fact that recorded it (CR 6697, 6852, 5101).
    Refused, it marks that node's fact as stopped and prints the line, although that fact's own work is complete.
    Run: `Q ⟹ hold Hc` at 1, then `Q ⟹ hold2 Hd` at 3 or 4 (at 5 it continues the piece instead); passed over: `Q ⟹ ring R` at 1, then
    `Q ⟹ cring R` at 3. It happens today for items without premises (`hold Hc` at 1, then `hold2 Hd` at 1 to 3).
    At equal limits the runs show no false line only where the second fact reaches the item as the first did; a lower count, a larger fact,
    or a product can get the line at an equal limit (inferred, not run).
  - A later fact that continues the piece counts 1, and the batch's forward-use rules are applied once more, on the stand-in:
    the continuation keys them by `P ⟹ P`, the fact's own batch by `Q ⟹ P` (CR 5625 to 5629, 6235, 6682). Rows are not applied again
    (run: B3b at 100, B4b at 5, PA at 4). So that fact's later steps can be refused, with a true warning (inferred, not run).
  - At theory level the kept piece is now named under the item's entry too (CR 1630 to 1638). A later declaration or a fact in a proof that meets
    that entry without making the batch itself takes the piece in and continues it, counted, or meets it with its count used up
    (`take_in_kept`, CR 5374, 5457). So a kept piece at an item's stand-in can be continued by more than one late pass of one declaration,
    each pass whose road passes the item, each bounded by the limit. `Late_Kept` is the one case in the tests (92 more row applications of 26,929,
    the same entries, output and warnings). The same should hold today for an item without premises (read, not run).
  - Pieces carry one more name: 3,418 pieces in `Item_Rules`; no recorded output and no existing check changes.
- If the owner refuses: the exception as he would be told it. After the limit stops the rules at an item with premises, that item handed over gets
  the forward-use rules only, at every limit, and nothing says so; the user raises the limit and hands over the fact that has the item again.
  D 38.1's sentence on a node with stopped work below it (l.3302) would then not hold for such items.

## 4. The code

All in `traverse` of CR; about 15 lines for the four places, 6 for the relation route and 3 for the stored item with premises. The probe's diff, with a switch and log lines that the change does not keep: `root_in_full/root_in_full_probe.diff`.
- Places 1 and 2 test `#stated nd`, written so at each; places 3 and 4 use `stated_props ()` (below).
- `visit_entries` (CR 6471) and `visit_relation` (CR 6550): `#stated nd orelse may_begin …`.
- `fetch_at` (CR 6296): the batch is a step at the fact itself where the theorem at the place is the fact of a stated node or one of
  its entries: a local test on that theorem against `stated_props ()`, a function beside `entries_at` that gives the propositions of
  the stated nodes and of their entries; the refusal reads `counted andalso not (fits …) andalso not (own ())`.
  No field from the caller, in `fetch_at` or in `activate`: every caller that would pass "own" passes a theorem whose proposition is
  the node's key or one of its entries, set before the call (`activate_entry`, the fetch alone in `visit_entries`, `late_start`),
  so the test covers them and adds the case of section 3.2 item 3. (`owner_items_2026-12-26/OS11/os11.diff`.)
- `continue` (CR 6697): a piece begins also where `#key piece` is the key of a stated node, one of its `entries_at`,
  or the stand-in of any of these that has premises, built by `standing_key` (CR 5635), which the code has for this; whichever node met the piece.
  The keys and entries are those of `stated_props ()`: one definition serves places 3 and 4.
  The stated nodes are all visited in the first stage, before anything scheduled begins; the relation route's own work in that
  stage can come before a later part's visit (section 3.2 item 3, what remains of the order).
- Comments at CR 5025 to 5042, 5098 to 5100, 6096 to 6098, 6411 to 6420, 6526 to 6529, 6645 to 6647.
- The relation route (section 3.8; `root_in_full/relation_route/name_under_product.diff`, against a7e698a):
  `put_product` (CR 6508 to 6524) gives the entries of its place (`[]` where nothing is put);
  `visit_relation` (CR 6555 to 6558) runs each rule with `run_extra false nd (own @ #chain nd) …`, `own` being its product's entries.
  The chain is read for names only (CR 5462, 6853). Comments at CR 6382 to 6387 and 6499 to 6507.
- A stored item with premises (section 3.9; `root_in_full/premised_item/name_under_item.diff`, against a7e698a; it applies with offset 1 at 2e19454):
  in `fetch_at`'s local `batch ()` (CR 6289 to 6294), line 6293, `set_entry_props place (entries_of ctxt fact)` becomes
  `set_entry_props place (entries_of ctxt fact @ (if premised then entries_of ctxt (Form.formed ctxt (thm ())) else []))`, with its comment.
  `batch ()` runs only where a counted batch is refused (CR 6296 to 6297) or continues a kept piece of the theory (CR 6303 to 6306);
  a resumed batch does not call it (CR 6116, 6288, 6680 to 6684). At the fact's own batch (CR 6083) and at a stated entry (CR 6451) the added
  entries are the node's already; the list may then hold an entry twice, which the name set absorbs (CR 6853).
- A fact whose entry is new (section 10): in `visit_entries`, CR 6435, `(if new then () else meet nd (entry_prop fact');` becomes `(meet nd (entry_prop fact');`.
  Its comment (CR 6411 to 6420): every entry is met, a new one too. `meet` (CR 5455) and `continue` are unchanged by it.
- What a traversal computes more (the code review, ruling 2; read, not timed one by one; none changes the order of a traversal):
  - place 3: `fits` (two reads, a table lookup and the size of the place's proposition) runs at every counted batch, the fact's own
    included. Where it fails (a full count or the size bound), whether the batch is then refused or begun as the fact's own, one
    comparison: a pass over all the nodes the traversal has made so far (it grows with the traversal), one entries lookup for each
    stated node, one `canonical`, one `aconv` for each stated proposition. Counted: 3,689 comparisons in `Item_Rules` (true 106 times,
    53 of them at the limit 0; 17,057 nodes read, 4.6 on average, 63 at most), 0 in `Reasoner`, 1 in `Search`
    (`OS11/logs/count_*.txt`; the narrow review, ruling 5); no time measured;
  - place 4: the list of own keys, one pass over the traversal's nodes with 1 to 3 entries for each stated node and one `standing_key` for each of
    these with premises; built for each `continue` call, that is, for each meeting that finds pieces not yet met; never without stopped work;
  - section 10: one more `meet` for each new first-stage entry: without stopped work one lookup of the theory's kept pieces, an empty filter and
    one cons; with stopped pieces the filter runs over the context's pieces;
  - section 3.8: one `entries_at` and one short append for each rule of the relation route; the pieces below the stand-in carry the product's entries,
    and at theory level they are kept where they were dropped;
  - section 3.9: one more `entries_of` for each refusal at a place with premises (3,423 in `Item_Rules`, section 11); at `run_extra`'s stand-ins
    the theorem is the stand-in itself, so that call repeats the same list; where the theorem was not yet made the line makes it
    (one resolution, as at a passed-over item with premises).

## 5. Tests and recorded outputs

Found by running all 13 test directories from source with the patched copy, which writes a line wherever a freed step begins that the limit refuses
(96 lines, all at limits 0 to 5; none at a limit above 5). One of the 13, `Item_Values`, loads no theory in the harness
(its `Items_M6` imports `Concept_Item_Rules_Test.Items_Base`), so 12 ran; no limit is set in it.
- Test theories that fail (8): in `tests/Item_Rules/`: `Forward_Use_Items_Test.thy` (8 commands, 22 checks), `Forward_Half_Items_Test.thy` (1 check),
  `Gap_Second_Stop.thy`, `Items_Meet.thy` (3 assertions), `Late_Block_Put.thy`, `Late_Blocks.thy`, `Late_Trigger.thy`; `tests/Search/Covering_Test.thy` (1 check).
- Recorded outputs that change (16): in `tests/Item_Rules/`: `forward_half_relation_counted.out`, `forward_use_count.out`, `forward_use_kept_piece.out`,
  `forward_use_late_kept_piece.out`, `forward_use_late_limit.out`, `forward_use_late_merge.out`, `forward_use_premises_limit.out`, `forward_use_root.out`,
  `forward_use_walked_meets.out`, `Gap_Second_Stop.out`, `Late_Block_Put.out`, `Late_Blocks.out`, `Late_Trigger.out`, `meet_kept_p.out`, `meet_proof_p.out`;
  and `tests/Search/covering_test.out`.
- Unchanged by the four places: `forward_use_part.out` (section 10 adds checks to it), `Gap_Relation.out` (section 3.8 changes it), all of `Reasoner`.
  Behaviour changes without a check or an output changing: `Items_Steps.thy`, `Units_Count.thy`.
- Why they fail: they make a stopped piece by handing a fact over at the limit 0 or 1 so that its own step is refused;
  three of them also read the estimate through the limit at which the fact's own taking apart begins.
- How they are rebuilt, so that each test still pins what it pinned:
  - A check about work below the fact moves one node lower (for example the fact is handed over as the product of a one-premise extraction rule).
  - A check about a step that exists only at the fact itself cannot move: the forward-use rules fetched alone at a root whose entry the table has
    (CR 6449 to 6457). Such a check is turned to the new rule: `forward_use_root` at the limits 0 and 1 expects the products with no stopped work,
    and nothing more at 100; in `forward_use_count`, "a root whose entry is not new" expects its batch made at the limit 0.
  - Every changed line of the 16 outputs is read, the lines that still pass included; a check that still passes but no longer pins is rebuilt too.
    Known: the six by-the-limit checks of `Late_Trigger` read the taking apart of `group (group.sub zg Hg)`, which becomes the fact itself
    in the fixtures `cj_un`, `cj_zu` and `cj_mixed` of `Late_Put_World.thy`; five of them then pass as 0 = 0.
    The three fixtures move one node lower together, with their comment.
- The relation route (section 3.8), found by running the 13 directories with that change alone: only `tests/Item_Rules/Gap_Relation.thy` and its output.
  Four checks are turned: twice "it meets the piece at the stand-in and continues it" (the piece is continued, met at the product),
  twice "the piece kept, named under the item's entry alone" (the names are the item's entry and the product's); 14 of the 36 lines of `Gap_Relation.out`.
  New checks: a relation fact and then its product in a proof at a fixed limit (continued, the rule applied, none left, not capped, no line);
  the same below a concept fact; in a theory (kept under the product; the product declared begins it; in a proof of that theory the product continues it);
  a relation fact whose `D s` is on a term made by an instance, at a limit that refuses that taking apart, then the product at the same limit.
- A fact whose entry is new (section 10): no existing check or output changes; and no existing test reaches a meeting at a new entry at all
  (the logs of such meetings stayed empty in all 13 directories), so the identity of the outputs covers nothing: the new checks are what pins it.
  New checks in `tests/Item_Rules/Forward_Use_Items_Test.thy`, written for the rules that their blocks declare, the expected values taken from a run
  against the patched copy in the harness (until then expected, not observed):
  in the block of `forward_use_part.out` (it declares a rule on the product, as probe C does), after `ring R` at 1, the item handed over at 1, 3, 4 and 100,
  the rows at 3 and 4 pinning the cost of section 9 item 8; in the block of `forward_use_walked_meets.out` (its `cyc` has a further rule),
  `cyc G` at 1 and then `comm_group G` at 1 and at 100; a new small block for a rule that gives the item, at 100 after the fact at 1.
- Place 4 on all the stated nodes (section 3.2 item 4), new checks: in a proof, `ring R` at 1 and then `ring R ∧ comm_group (ring.add R)` at 1,
  and the same with the parts reversed; a fact G at a small limit and then `G ∧ B`, B a product of G, at the same limit.
  In each the piece is continued, B's rules about an arbitrary structure are applied, none is left, not capped, no warning.
  Observed in the probe (`premised_item/probes/P/PI_Conj.thy`, at 0 and 1, and 0 to 2 for G): against the meeting node only it is "did not continue",
  the line, the conjunction capped, the piece left; in G, where B was put by G's traversal, B's rows `rc` and `rb` are never applied (only `bq`,
  by place 3); in the `ring R` case, where B is new, B's own batch is applied; reversed order continues under both.
  Of 902 probe hand-overs 19 differ between the two readings.
- A stored item with a mark on a fact with premises (section 3.9; D 26's shape `graded (mkm c) ⟹ comm_group (Fm c ?i)`): a new check,
  the item handed over as stored after the fact at 0 to 2. Run in the probe copy (`root_in_full/marked_item/probes/P/MI_Item.thy`,
  100 hand-overs under each of three variants, 0 errors): the source of the check.
- A stored item with premises (section 3.9): no existing check or output changes; no existing test has the case. New checks, from the probe theories
  in `premised_item/probes/P/`: `PI_Item.thy` S at 0 to 3 (the item after its fact: continued, the row's entry, no piece, no line; again nothing);
  `PI_Deep.thy` DQ (the item at a higher limit does everything) and DP at 0 (the node below is refused, the item capped, the line printed,
  the piece named under the item); `PI_Fwd.thy` F at 0 to 3 and `PI_RelItem.thy` RJ at 0, 1, 3; `PI_More.thy` B2 (two facts) and B4,
  `PI_Pass.thy` PA (the rows of D 34's exception at another fact); `PI_Item.thy` T (at theory level the kept piece's names include the item's entry;
  behaviour as before).
- Everything together (the four places, the stand-in, place 4 on all the stated nodes, sections 3.8, 3.9 and 10), run in the harness on the three
  directories that set a limit: 17 recorded outputs differ from the unchanged package, exactly this section's lists: the 16 of the four places
  and `Gap_Relation.out`; place 4 on all the stated nodes, section 10 and section 3.9 change no recorded output and no existing check.
  Of the ten directories that set no limit nine ran: 0 of the 29 outputs that the run writes differ.
  `Item_Values` (`Items_M6`) loads no theory in the harness (it imports `Concept_Item_Rules_Test.Items_Base`); the build of section 12 step 4 covers it.
- New checks: section 3.6's rows; the chain of section 3.5 at a fixed limit, in a proof and as theory-level declarations (no piece left, no line at the end);
  a late pass at the limit 0 where the rule at the walked row begins (in the rebuilt `forward_use_late_merge` or `forward_use_late_limit`),
  which is what pins the `true` that `late_start` passes; a node below with premises handed over (place 4's stand-in).
- No existing test reaches place 4 (of the 96 freed steps in the 13 directories none is a continuation): the new checks are all that
  pins it. Among them a check with two recording facts, which pins the count ("continued 2"; from `premised_item/probes/P/PI_More.thy`, B2).
- A check where a companion stands in the fact's place (`Own_Steps_Companion`; section 3.2 item 4): at 0 to 3 the item handed over continues both pieces,
  none is left, it is not capped, no line; the companion handed over continues neither, is capped, and the line is printed.
  The theory hands over in a theory's context, where D 25's exception activates the companion; a variant in a proof pins that the companion adds nothing there.
- A check with the item as a later part of the fact (`Own_Steps_Item`, output `own_steps_item_part.out`; section 3.2 item 3):
  `Q ⟹ hold Hc ∧ bag Bc` and `Q ⟹ bag Bc ∧ hold Hc` at 0 to 4: the same entries, nothing stopped, not capped, no line.
- A check that pins "by the theorem, not by the place" (`Own_Steps_Item`, a section of its own; the narrow review, ruling 4): with
  `qv: comm_group (ring.add R) ⟹ bag (bof R)`, both orders of `Q ⟹ ring R ∧ comm_group (ring.add R)` at 0 to 2 do not make
  `ring R ⟹ bag (bof R)`, leave the piece named under `ring R ⟹ comm_group (ring.add R)` and print the line; that theorem handed
  over at the same limit continues the piece and makes the entry.
- A check that pins the size alone at place 4 (the agent for section 9 item 4): `qr Rc` at the limit 4 or 5 leaves the rules at
  `ring Rc ⟹ bag (bfor Rc)` stopped by the size alone (the count is 3); that fact handed over at the same limit continues them and nothing
  is left (run: `relation_route/logs/q_4sn.compact`, hand-over D3).

## 6. Texts

- The warning at the limit and every trace line: unchanged. For the fact itself, `not taken further: ‹the fact›` and
  `instance not taken apart: ‹the fact›` no longer occur.
- `concept_extraction_limit` (D 15.6), one sentence at the end of the first paragraph. APPROVED verbatim by the owner, 2026-12-27
  05:27:20 UTC (「可以」, with the whole explanation before him). It goes into the comment of `concept_reasoner.ML` with this
  plan's commit and into D 15.6 after it.
  The second paragraph of the explanation stays as it is (left to the keeper, the same message: 「你自决」): its remedy, to prove
  a missing concept fact with the attribute `extract_concepts`, is the very act that the new sentence speaks of, and the
  warning names no fact at which the work stopped (only the trace does), so a sentence on "the fact that the warning names"
  would be false. The sentence:
  `The rules that fit the fact itself are applied to it whatever the limit; the limit stops only the work on the facts obtained from it, those worked out from the definition of a concept included.`
  (The first draft ended "the work on what they give": in 15.6's terms that left out the facts worked out from the definition,
  on which the work is stopped as before.)
- No number is printed in it, so there is no singular or plural form. `concept_extraction_limit_in_nested`: no change.

## 7. Design B

- 13.2 (what is asked before a step begins; the size reading), 13.3 (work stopped by the limit; the same fact again), 13.4 (the sites: no exception),
  15.6 (the sentence), 31.5 with item 30 of the list at the end (a counted batch at the fact itself is not stopped),
  38.1 (the entry of this rule turns from "decided, not implemented" and moves out from under the walk's bullet, a pointer left there;
  it names whatever section 3.5 leaves as exceptions).
- 34, rewritten: the exception no longer arises for work stopped at the fact itself (place 4). It still arises for work below it that the fact meets,
  wherever the continuation is refused, by the count or by the size reading. Its sentence 「只在计数恰好用完时出现」 is corrected:
  it is false today too (run `p_0`, RO2 at the limits 1 to 3: the size reading, the count below the limit); the same framing at 13.3 (l.1234)
  and 31.2 (l.2249) is corrected with it. With section 10 the same can fall on a node that has no parent (below an activation result's further work,
  or below a continued piece), as it does today at an entry the table had.
- 16, the accepted costs that change: item 18 (stopping early only at the items the gate skips; the taking apart again of simp premises the cache
  does not hold) and item 25 (the size limit): neither the estimate nor the size is read at the fact itself.
  Item 26 (`⟶` counts 1 more than `⟹`): the count is unchanged, but at the fact itself the two now differ in kind: stated with `⟹` the fact gets its own
  steps at once; stated with `⟶` or `∀x∈A` its own step is `mp` or `bspec` and the inner fact is a node below (D 23).
- With section 3.8: 31.2 (the route's own stopped work is named under `D t ⟹ D t` and under the entries of the product put; the product handed over
  meets it; today's sentence says it is not named under the product), 13.3 (at theory level it is kept under the item's entry and the product's;
  the batch at the stand-in is kept) and 34 (the product handed over is such a fact, usually so at small limits).
- With section 3.9:
  - 13.3 (the routes) states rule B once, in section 3.9's form: what the limit stops at a place is named under the entries of the theorem at that
    place; it is needed wherever the theorem is put. Its two cases: the relation route's product, and the item with premises, stored or passed over
    (handed over, the stored item continues it). At theory level the kept piece is named under the item's entry too, and a later declaration or
    a fact in a proof that meets that entry takes it in. For the item with premises a continuation by a later fact also applies the forward-use
    rules once more on the stand-in, so 13.3's clause 「只计数、不做事」 stays scoped to the relation route's product and to items without premises.
  - 31.5 (the sentence 「这一批记在它那一处自己的 fact 名下」): where the place has premises its fact is the stand-in, and the batch is named
    under the entries of the theorem at the place too.
  - 34: the exception can arise at a later fact that reaches the same item with premises by any route, the continuation refused by the count
    or by the size reading, as it does today without premises.
  - 38.1's sentence on a node with stopped work below it holds for a stored item with premises only with this; no text change.
- The line numbers of D in this section are to be checked again when D is edited: D has been edited since they were taken
  (on 2026-12-26 12:35 UTC: 13.3 begins at l.1226, 31.5's sentence is l.2401, 34 begins at l.3037, 38.1's sentence is l.3308).
- With section 10: 25, the bullet on meeting (a fact of the first stage meets each of its entries, whether the table had it or not);
  13.3 (one route more: the item or the walked fact handed over itself or given by a rule; the accepted "counts and does nothing" covers the cost in kind).
- 28's sentence on the root is the definition used; it does not change.

## 8. When

- Made now, in concept as it stands, under `concept_extraction_limit`, as its own commit, before the walk of template applications exists.
  It is local to `traverse`, mends a failure that exists today, and the walk's first stage needs it.
- With the walk one more argument will say whether the root is the fact handed to the walk or a node of a later level; it is not added now.

## 9. For the owner

After the second plan review, only what he must decide:
1. The parts of a conjunction or `∀` are the fact itself (cost: one step per part beyond the limit).
   A second decision, made after the code review by a dedicated Fable agent in his place
   (`owner_items_2026-12-26/OS11/REPORT_fable_2026-12-26.md`, 2026-12-26; section 3.2 item 3): the rules on a part begin whatever the
   limit, whichever part comes to them first. Told to him:
   - before, `Q ⟹ hold Hc ∧ bag Bc` at 0 to 3 warned and was noted as stopped although every entry was made, and
     `Q ⟹ bag Bc ∧ hold Hc` was clean; now both are clean. Cost: no step more beyond the limit; one comparison where a counted batch
     does not fit (section 4); the reasoner is one line shorter; no time measured.
   - as it stays, a true warning: where the definition gives a part's conclusion under another premise
     (`ring R ⟹ comm_group (ring.add R)` beside the stated `Q ⟹ comm_group (ring.add R)`), the rules on it are a node below: at 0 to 2
     `ring R ⟹ bag (bof R)` is not made, and the trace's "not taken further: comm_group add_R" prints the same words as the part's
     conclusion; stating `ring R ⟹ comm_group (ring.add R)` gives it. He may prefer the test by the place, which makes these clean
     at the price of applying rules to a node below beyond the limit.
   - as it stays: at a limit exactly used up, the order of the parts decides which work below them begins
     (`Q ⟹ ring R ∧ comm_group (ring.add R)` at 3 is clean, the reverse at 3 is capped with a true line).
     The order also decides under which part what the limit stops below them is named: a later part that an earlier part's item
     reaches is noted complete, and handed over alone it does not continue that work; the node that the trace names does
     (as from the limit 4 on before this decision; the narrow review, ruling 2), and so does the whole fact handed over again at a
     higher limit (run: `impl/os11_optional_runs.md`, O2). With a shared item that is not a part, the work stopped below it is named
     under the first part only, before and after this decision (run: O3).
   - what remains of the order for the rules on the parts themselves, in one corner (section 3.2 item 3; run on a built case): a relation
     part before a concept part, under a premise that the relation part's own rules give. Closing it would mean computing a part's
     entries before the part is visited (one strengthening for each part not yet visited, at such a refusal). Told to him, not asked;
     a deciding agent only if he asks or a natural instance turns up. The same for naming the stopped work under both parts.
2. No site is excepted, the nested runs at 50 included (a premise `twin (pair G K)` of simp is taken apart whatever its estimate).
   A late pass changes at the limit 0 and, at a walked row with premises, at the small limits where the size reading refuses it today (section 3.4).
3. A fourth place beside the three he was told: the continuation of a piece stopped earlier at this very fact,
   including a batch stopped under premises, which is kept at its stand-in (cost: 1 counted per such piece).
   Decided in his place by a dedicated Fable agent, as he ordered for this item by name (2026-12-26 13:02:11 UTC;
   `owner_items_2026-12-26/OS3/REPORT_fable_2026-12-26.md`): yes, the stand-in included, against all the stated nodes.
   Told to him with it: one piece per earlier fact that was stopped there, each counts 1 ("continued 2" where two facts were stopped at
   the same item); in a proof the stopped work is redone beside the fact's own steps, not merged with them: for a fact with premises its
   `[concept_extraction]` rules are applied on the fact and on the stand-in (`Q ⟹ relb Bc` and `bag Bc ⟹ relb Bc`); a taking apart
   is made twice, and its copies can be refused at a full count (inferred, not run).
   A second decision, made after the implementation by a dedicated Fable agent in his place
   (`owner_items_2026-12-26/OS10/REPORT_fable_2026-12-26.md`, 2026-12-26; section 3.2 item 4):
   - the stand-in of the fact's own key counts as the fact's own too, so that the work stopped at a fact begins whatever the limit also where
     the table holds a stronger fact in its place. Cost: no line of code more; 1 more counted beyond the limit in that case; the batch's
     forward-use rules applied a second time, on the stand-in, as above. Of 313 outputs in `Item_Rules`, `Reasoner`, `Search` one differs
     (the new check).
   - a cost accepted in his place, which he may overturn: stating the stronger fact that the table holds (`kt zmk ⟹ kb ki`) does not continue
     that work at the same small limit: "did not continue 2 pieces", capped, the line, and in a proof nothing is added, also not
     `kt zmk ⟹ csg zsk`, which the same statement gives when nothing was stopped before. The item at the same limit, or the stronger fact
     at 100, gives everything. The window: limits below 4 in the example. So the sentence of section 6 for `concept_extraction_limit`
     has this exception.
   - A third decision, on the owner's question why a fact is not strengthened first (2026-12-27 03:06:16 and 03:50:08 UTC,
     「为何不统一先补强再前向作用？」, 「run a Fable agent 去决策」), by a dedicated Fable agent in his place
     (`owner_items_2026-12-26/OS12/REPORT_fable_2026-12-27.md`): an item that an activation stores is strengthened first, as a fact
     handed over already is; its rules are fetched, and its stopped work recorded, at what the table holds for it.
     That is a change of its own, with a plan and reviews of its own, after this plan's commit and after the audit's fixes.
     When it lands, the cost above and the last two sub-bullets of 3.2 item 4 fall away, and 12 checks of
     `Own_Steps_Companion` turn; until then the exception exists as written. This plan's change is committed as it stands.
4. The size is not read at the fact itself.
   Decided in his place by a dedicated Fable agent (2026-12-26; `owner_items_2026-12-26/OS4/REPORT_fable_2026-12-26.md`), as he ordered for
   the easier items (13:01:37 UTC): not read, at every step at the fact itself and at every site; nodes below are read as today.
   Told to him: `Q ⟹ bag (bprod Ba Bb)` (8 symbols) at the limit 2 does nothing today although the count is 1, because the stand-in (11 symbols)
   is measured against the fact; and, read in the code, a fact with one premise whose conclusion is more than 100 symbols longer than the
   premise (50 in nested runs) gets none of its own rules today at the default limit.
5. Made now, before the walk: 8 test theories rebuilt, the three fixtures of `Late_Put_World.thy` among them, 16 outputs recorded again.
   Decided in his place by a dedicated Fable agent (2026-12-26; `owner_items_2026-12-26/OS5/REPORT_fable_2026-12-26.md`): made now, as its
   own commit, in the order of work he gave; nothing of the walk is added. Against "with the walk": 5 of the 17 outputs are recorded twice
   and one build more (392 s of session time today); the walk has no date. For the checks: where a check can pin either entries, stopped
   pieces and applied rules or the text of the limit's line or of the capped note, it pins the former, which the walk's first stage keeps.
6. The sentence of section 6, verbatim.
7. Decided in his place by a dedicated Fable agent (2026-12-26; `owner_items_2026-12-26/OS7/REPORT_fable_2026-12-26.md`): as written below,
   by the whole chain. The sentence of D 31.2 was the drafting agent's description of the code then, not a question put to him; his
   「1(1) 准许」 of 2026-12-23 08:07:29 UTC (that putting the product counts as meeting it and continues that work) stays. Told to him.
   The relation route (section 3.8): its stopped work is named under the product put too. It changes the sentence of D 31.2 that he approved
   (「这一路自己被拦下的工作不记在产物名下」). Example: in a proof at the limit 1, `qr Rc` puts `comm_group (ring.add Rc) ⟹ ring Rc` and the batch at `ring Rc`
   is stopped; that product handed over at 1 gets `rq` and never `rs`, and nothing is printed; with the change the batch is continued and nothing is left.
   Cost: 6 lines; 1 counted per piece continued; one test theory; at theory level the stopped batch is kept, where today it is dropped;
   the product handed over prints the limit's line where the relation fact left work further below that it cannot continue,
   which at small limits is usual on this route (the size reading), and the node below handed over then continues it.
   A stored item with premises has the same gap: item 9.
8. Decided in his place by a dedicated Fable agent (2026-12-26; `owner_items_2026-12-26/OS8/REPORT_fable_2026-12-26.md`): as written below,
   for every fact of the first stage; taken whatever becomes of item 3, which only decides whether the hand-over is clean at the same small
   limit. Added by it to the cost (inferred, not run): the 1 is counted again in each later traversal that starts with the piece present,
   so also when the fact is taken apart again at a higher limit. Told to him.
   A fact meets each of its entries also where the table did not have the entry yet (section 10).
   Example: `ring R` at the limit 1 does not apply `comm_group (ring.add ?R) ⟹ qrr ?R` at its item, and the stop is kept; he states
   `comm_group (ring.add R)` with `extract_concepts` at 1. With the four places alone `qrr R` is made, but the warning tells him again to use
   `extract_concepts`, and again each time he states it at a higher limit; with this, no warning and nothing left.
   Cost: 1 counted per old piece continued (after `ring R` at 1, the item at the limit 3 no longer applies a rule on `qrr R` in that hand-over,
   and the warning there is then true); one condition deleted; no text; no existing test changes.
   At a node below an activation result's further work or below a continued piece, that count can fall on a hand-over that printed nothing before
   (inferred, not run); such a node does the same today at an entry the table had.
   Told with it: it holds for every fact, also one that a rule gives or walks to; theory level is unaffected.
9. Decided in his place by a dedicated Fable agent (2026-12-26; `owner_items_2026-12-26/OS9/REPORT_fable_2026-12-26.md`): as written below,
   the uniform rule (it also names under a passed-over item with premises, where it brings the user nothing and can cost the superfluous
   line at another fact; restricting it to stored items would need a flag for one case: he may prefer that). Told to him.
   The case "without item 3" below has a run of the decision alone on today's package: `premised_item/logs/c_i.view`, P6b.
   A stored item with premises (section 3.9): what the limit stops at it is recorded under the item itself as it is stored, as it already is
   for an item without premises; so handing the stored item over continues it.
   (For an item with a mark the stored item is its mark's rule on the term of its premise, `E w ⟹ P`, not `Q ⟹ P`; D 26.)
   Example, in a proof at the limit 1: `Q ⟹ hold Hc` is handed over; its item `Q ⟹ bag Bc` is stored and the rules at it are stopped (warning printed).
   Then `Q ⟹ bag Bc` is handed over. Without this only the forward-use rule `bq` is applied; the row `rb` is never applied, nothing is printed,
   and at the limit 100 the same. With it the trace says "continued", `rb` is applied and `sbag Bc ⟹ pt Pc` is stored.
   A passed-over item gets its rows with or without this (handed over it is a new fact); it gets from this only what an item without premises
   has today: a later fact that passes the same item meets the stopped work.
   Cost: 3 lines in one function; 1 counted per piece left at the item, nothing below it; one more name on each stopped piece
   (3,418 in `Item_Rules`); no recorded output and no existing check changes.
   At another fact, in D 34's accepted way: any later fact that reaches the same item (it stores it or passes it over, or a rule gives or walks
   to it) meets the stopped work; where its count or the size reading refuses the continuation, that fact is marked as stopped and prints the line
   although its own work is complete (`Q ⟹ hold Hc` at 1, then `Q ⟹ hold2 Hd` at 3 or 4; it happens today for items without premises);
   where it continues, it counts 1 and applies the forward-use rules of the batch once more on the stand-in, so its own later steps can be
   refused, with a true warning (inferred, not run).
   At theory level the stopped work is kept under the item too: a later declaration or a fact in a proof that meets the item takes it in and
   continues it, counted; so a kept piece can be continued by more than one late pass of one declaration
   (once in the tests: 92 more row applications of 26,929, the same entries and warnings).
   Told with it: items 7, 8 and 9 are one rule, the existing naming rule made to hold at the three places where it failed (section 3.9, rule B).
   Rule B only names the stopped work so that the hand-over meets it. That the hand-over continues it at the same limit is item 3:
   in the example the continuation is a step that the limit refuses at 0, 1 and 2, begun by item 3's stand-in (run: `b_4snaAi`, S2).
   Without item 3 the item handed over meets the piece but does not continue it: it is capped and the line is printed, and handed over at a higher
   limit it continues it (read, not run; DQ at 100 continues without place 4). Item 7 rests on item 3's stand-in in the same way.
Told, not asked:
- An item of the fact's list is a node below, as he was told; counting stays as it is.
- On the relation route the size reading alone stops the batch at small limits, the count being 0 (run: `qr Rc` at the limits 1 to 3).
- At a small limit a fact stated with `⟶` differs from the same fact stated with `⟹`: with `⟹` its own steps begin at once;
  with `⟶` its own step is `mp`, and the inner fact is a node below, which the limit can stop.

## 10. A fact meets each of its entries, new or not

Part of this change, decided by a dedicated Fable agent (`root_in_full/item_meet/REPORT_fable_2026-12-26.md`, with its runs; the first review,
concern 9); for the owner (section 9 item 8). Probe rules: `comm_group (ring.add ?R) ⟹ qrr ?R`; `pq ?R ⟹ comm_group (ring.add ?R)`;
`cyc ?G ⟹ comm_group ?G` (a rule about an arbitrary structure); `qrr ?R ⟹ qrs ?R`.
- What fails: a fact whose entry is new does not meet work named under that entry (CR 6435, `if new then ()`), so place 4 is never reached for it.
  A batch stopped at an item without premises or at a fact walked to without premises is named under that fact's own entries whether or not they are put
  (CR 6289 to 6294, 6850 to 6853). An item with premises is another case (section 3.9).
- Run, in a proof, `ring R` and then its passed-over item `comm_group (ring.add R)`:
  - today, both at 0 or 1: the item's own batch is stopped too, no `qrr R`, a true warning; the fact at 1 and the item at 100: `qrr R` is made,
    but the old piece stays, the item is noted capped at 100 and the warning tells the user to use `extract_concepts`, which he has just done;
    at 200 it is taken apart again and warns again;
  - with the four places alone, both at 0 or 1: `qrr R` is made, the old piece stays, the item is noted capped, the warning is false;
  - with the change below: `qrr R`, "continued 1 piece of work", no piece, not capped, no warning; again: nothing.
- The same at other facts whose entry is new: a fact that a rule about an arbitrary structure walks to (`cyc G`, then `comm_group G`);
  a fact that a rule gives (`ring R` at 1, then `pq R` at 100: warning at 100 and again at 200, also with the narrower remedy of the first probe).
- The change: in `visit_entries` every fact of the first stage meets each of its entries, new or not (one condition deleted, CR 6435).
  With place 4 the fact handed over then continues the piece at its own entry whatever the count; a fact that a rule gives continues it only
  while the count allows, as any meeting does.
- Why this line: an activation that passes such an item already meets these entries (`meet_unstored`, CR 5872; tested in `forward_use_part.out`),
  and the end of the traversal already counts every node with such an entry as not complete (CR 6864 to 6868); only the fact itself,
  coming in with that entry new, does not meet it. D 13.3 and D 25 already say that meeting depends neither on the route nor on how the item is stored.
- Cost: 1 counted for each old piece continued, one per earlier fact that recorded the stop; that continuation applies nothing, since its rules
  were used already in this traversal (CR 5627 to 5633, 6190, 6240). Run: `ring R` at 1, then the item at 3: without the change `qrs R` is made with
  a false warning; with it the count is 3 instead of 2, the rule on `qrr R` is not applied and the warning is true. At 4 both make `qrs R`.
  At a node that has no parent (below an activation result's further work, CR 5856 to 5861, or below a continued piece, CR 6657 to 6661)
  the same count can fall on a hand-over that printed nothing: a later step refused with a true warning, or, the count used up, the warning of D 34
  through the meeting's names (CR 5462, 6838 to 6849). Such a node does this today at an entry the table had. Inferred, not run.
- Theory level: nothing changes (run: declarations of the fact and its item at 0, 1, 2, 100 give the same messages and kept work with and without);
  there the pieces are continued by identity (`continuing`, CR 5411 to 5447; `kept_here`, CR 6116), and `take_in_kept` at a new entry finds nothing,
  since the theory names a piece only under entries of its own table (CR 1630 to 1638, 2173).
- Unchanged: `ring R` stays noted as stopped at 1 after its item is done, until it is handed over at a higher limit.
- With section 3.8: no shared line and no interaction. Section 3.8 names the route's piece only under entries that `put_product` has put,
  so the product handed over meets it by the line as it is; where nothing is put, nothing is named under the product
  (run: the relation route's probes are identical with and without this change, `relation_route/logs/p_5sn` against `p_4sn`).

## 11. Not verified, and what to run

- The probes ran in the console of the concept tree on its HOL heap, the package loaded from a copy, not in a build. Nine outputs of `Item_Rules` differ from the
  committed ones by line breaks even unpatched; patched was compared against unpatched in the same harness.
- Not run (they import sessions outside that heap): `Reasoner/Local_Context_Warn_Test`, `Declaration/Short_Names_B`, `_C`, `_Side`, `Notation/Rewrite_Test`,
  `Locale_Hiding/Merge_Three`, `Merge_U`.
- Not run (they did not parse in the harness; no limit is set in that directory): `Notation/Indexed_Test`, `Indexed_Two_Reg`, `Indexed_Two_Rev`, `Indexed_Two_Test`.
- Read, not run: the case of `mp` and `bspec`; stopped further work; a batch with a rule about an arbitrary structure stopped at an entry the table has;
  nested sites at 50; an activation list at a small limit; a late pass with a counted root batch at the limits 1 to 5; the chain of section 3.5 at the limit 3.
- Nothing was measured on the ported library, and no time was measured.
- That a check can be rebuilt one node lower is inferred for each of the 8 tests; the turned checks of section 5 cannot be moved.
- Run by the Fable agent of the relation route (in the same harness, the package copy at a7e698a; results in sections 3.2 and 3.8):
  place 4 with the stand-in; the relation route with and without section 3.8's change, in a proof and in a theory;
  the 13 directories with section 3.8's change alone; `Item_Rules`, `Reasoner` and `Search` with the four places, the stand-in and that change together.
  Not run there: the other 10 directories with all three together; a late pass at a product whose piece the theory keeps; masked and nested runs;
  a block level; the order of scheduled work with several rules under one relation; the taking apart at the stand-in on a term made by an instance
  (CR 6407, 6471); no time was measured.
- Run by the Fable agent of section 10 (same harness): the cases of section 10 in a proof and at theory level; the 13 directories with the four places
  against the same with the widest form of the change; `Item_Rules` with the change itself; the probe with the stand-in in place 4 (identical).
  Read, not run: an item formed and not stored (CR 6051 to 6071); levels of a block; the premises of an ambient structure at 50; a late pass.
  Inferred: at a node linked to the root the change adds no warning, since that node already counts as not complete; for a node that has no parent
  see section 10's cost.
- What ran together: the four places, the stand-in and section 3.8 on `Item_Rules`, `Reasoner` and `Search`, the three directories that set a limit.
  Nothing ran on HEAD (2e19454; the reasoner differs from a7e698a at line 150 and near line 3103 only); section 3.9's diff applies there
  (dry run only).
- Run by the Fable agent of section 3.9 (`root_in_full/premised_item/`; the package copy at a7e698a with the working tree's uncommitted
  `concept_import.ML`, as in every earlier harness copy; from 11:11 UTC on a snapshot of the heaps, byte-identical to the live ones):
  a stored item with premises handed over, today, with the plan's other pieces and with section 3.9's change, the cases of section 3.9;
  place 4 on all the stated nodes against place 4 on the node that met the piece (16 probe theories, 902 hand-overs);
  all the pieces together on the three directories that set a limit and on the ten that set none (section 5);
  the relation fact on a term made by an instance, then its product, at 0, 1, 3, 5: without section 3.8 the taking apart stopped at the stand-in is
  not continued (2 of the 4 entries), with it "continued", all 4 entries, no piece left; section 3.9 changes nothing there.
  Not probed there: an item with a mark stored on a fact with premises whose selector-normalized form the selector Simpset changes;
  facts with a mask (simp's local assumptions, D 36); nested runs; block levels and late passes beyond what `Item_Rules` exercises;
  section 3.9 without the stand-in in place 4; the double continuation by late passes for an item without premises (read).
  In that harness `Search` has 23 failing commands without any change (not looked into); `Local_Context_Warn_Test` does not load;
  `Item_Values/Items_M6` loads no theory in any harness (the build of section 12 step 4 covers it).
- Run after the third review (an Opus agent, `root_in_full/marked_item/`, same probe copy and snapshot heaps): a stored item with a mark on a
  fact with premises, handed over as stored: section 3.9's three claims for it hold. Seen there too: `premised_item/view.py` merges, in its "did"
  column only, the notes of hand-overs whose text is repeated (6 texts in `b_*.view`, 10 in `e_*.view`); said, pieces and capped are not affected.
- Read or inferred for section 3.9, not run (the third review): D 34's line at another fact reached through a product, through the size reading, and at an equal limit with a smaller
  list; the theory-level taking in of a kept piece by a passed-over item or a product; a walked product at a stand-in handed over;
  the refusal of a later fact's own steps after it continued a piece.
- To run in the probe copy (its switch for section 3.9) before the code is changed, or at the start of step 2 of section 12:
  the time of `Item_Rules` with and without section 3.9's line, one run each,
  on an idle machine under the heavy-job rule (`entries_of` runs at each refusal at a stand-in: 3,423 in `Item_Rules`).
  At the keeper's choice, the inferred cases of the item above.
- To run in step 2 of section 12, before the code review: the whole change as the owner decides it, on the 13 directories in the harness,
  with the 8 rebuilt tests, the turned and new checks of `Gap_Relation.thy` and every new check of section 5, the relation fact on an instance term
  among them. Then one build of the 13 test sessions.
- To measure on the ported library: how many traversals free a step at the limits 100 and 50 (expected: none), and the time of simp calls where
  one does at a nested site. Recorded apart: the freed steps whose count with the estimate is below the limit, which is how often today's
  refusal by size strikes a fact itself.
- Noted by the agent for section 9 item 4, not decided: what a continued piece gives is read against the size of the fact that recorded the
  stop, not of the fact now handed over (CR 6656; `continuing` takes the larger of the two, CR 5429); those are nodes below.

## 12. Order of work

1. Plan review (two-turn adversarial debate): three are done (`root_in_full/plan_review/ruling.md`, `plan_review2/ruling.md`, and the narrow
   third on section 3.9, `plan_review3/ruling.md`); the third accepts the plan with its rulings entered and asks for no further review.
   Next: the questions to the owner with section 9; the two runs of section 11 in the probe copy.
2. An Opus agent changes `concept_reasoner.ML` and the tests, on the working tree as it then is, and runs them in the probe's harness
   as section 11 says, before the code review.
   Done in three rounds (`root_in_full/impl/REPORT_opus_2026-12-26.md`, `REPORT_round2_opus.md`, `REPORT_round3_opus.md`);
   the whole change against f5b6714 is `root_in_full/impl/own_steps_3.diff`, and it is in the package's working tree, uncommitted.
3. Code review.
   Done (`root_in_full/code_review/ruling.md`: the code does what the plan says; its upheld rulings are in rounds 2 and 3),
   and the narrow review of the second decision of section 9 item 1 (`owner_items_2026-12-26/OS11/narrow_review/ruling.md`).
4. Concept B2's build of the 13 test sessions; the measurement on the ported library (concept B1 holds the corpus).
   The build is done on f5b6714 with the change (2026-12-26 22:22 UTC): all 13 test sessions pass; `tests/Item_Rules` 4183 checks,
   none failing; against the commit without the change, 9 of its 260 outputs differ (those this plan names) and no output of
   `tests/Search` or `tests/Reasoner`. The library measurement follows the commit.
   Built again on c3f3ea1 with only this change, before the commit (2026-12-27 06:14 UTC): all 13 test sessions pass.
   The library measurement, 8c91517 against c3f3ea1, by concept B1 on cslh19 (2026-12-27,
   `concept_B1_mepo_2026-12-20/eta_final/OWN_STEPS_LIBRARY_2026-12-27.md`): at the default limits nothing differs (2,442 RESULT lines,
   96,297 searches, 232,895 goals, 7,122 traversals, each the same; no traversal comes near a limit, the greatest count is 34;
   252 goals in 9.955 s against 10.034 s, within the spread of the passes). With `concept_extraction_limit = 10`: 2 failing steps
   become 0; traversals stopped by the limit 49 to 29; warnings 14 to 9; goals 19,324 to 11,582; the searches differ in 82 of
   2,800 commands, because more facts are there (one command tells 817 goals before and 967 after).
5. The owner's order for the commit; then D as in section 7.
   Ordered 2026-12-27 06:19:09 UTC (「可以；批准」, the seven new test theories and this plan's file with it);
   committed and pushed as `contrib/concept` 8c91517; design B's text, MLML d682c95a.

## 13. Considered and not taken

- Items of the list as the fact itself: a larger overrun, against what the owner was told, and each item can be handed over.
- Three places only: a node below whose entry the table has, handed over itself, then prints a false stop.
- Place 3 decided by a flag from the caller (this plan's wording until 2026-12-26, and the first implementation): the batch at a part's
  own place, reached first through an earlier part's item, is refused; the part then does the same work and the refusal stays as a
  piece: a false stop that depends on the order of the parts, kept by a theory and warned of again by a later fact (section 3.2 item 3).
- For that case: accepting it as an exception (the false piece is kept and spreads, above); the test by the place (it frees a batch on
  another theorem at a shared stand-in, a node below: `ring R ⟹ bag (bof R)` made at 0 to 2, and the relation route's batch beside a
  part `Q ⟹ ring Rc`; run for comparison, `OS11/logs/p2_place.compact`); dropping the refusal at the end (by place it drops real work
  of another theorem; by uses it needs a new record in every refusal); leaving the batch to the part (the part's own batch has no rows
  where the table had its entry); every part's own batch before any item (it changes the order of every traversal).
- The fact's own step being itself the continuation of its stopped piece, as `continuing` does for the theory's pieces: a new mechanism for the context's pieces.
- Every piece that the fact meets under its entries, not only those at it: that frees steps of nodes below.
- Not counting the fact's own steps: changes what counts (D 13.2) for no gain.
- Excepting nested runs or late passes: a special case.
- Place 4 without the stand-in of an entry with premises: the false stop that place 4 is there to remove would stay for a product with premises
  handed over (for a stored item with premises the stand-in alone does not help: section 3.9).
- Place 4 tested at the node that met the piece: in a conjunction the result depends on the order of the parts.
- Place 4 with the stand-ins of the entries only, not of the fact's own key (this plan's wording until 2026-12-26, and the first implementation):
  where a companion stands in the fact's place the fact's own batch stays stopped at every hand-over at that limit, and an item with premises
  then differs from one without (section 3.2 item 4).
- Counting the pieces stopped at an item as the own work of its companion handed over: a second notion of "at the fact"
  (a new field in every stopped piece, or a second test that strengthens the fact of each met piece; about 10 lines, not written), for a case that
  needs a limit below 4 in the example. A narrower clause for the further work alone (about 4 lines) leaves the batch and the line: a clause for half the case.
- Fetching the rules about an arbitrary structure again at a root whose entry the table has: more work at every limit for every fact stated twice.
- Products of `mp` and `bspec` as the fact itself: a special case for two rules.
- Waiting for the walk's first stage: it needs this, and the tests are rebuilt on the same rule either way.
- For a fact whose entry is new (section 10):
  - Nothing changes: the false warning stays in the owner's own way and repeats at every higher limit.
  - Only the fact that came in meets its new entries (the first probe's remedy): a special case; the false warning stays where a rule gives the fact.
  - Meeting also where an activation result is stored and where a product is put: no false warning arises there; the tests are identical with it.
  - Not counting a continuation that applies nothing: changes D 13.2.
  - Its own change afterwards: the new checks of this plan and D 38.1 would carry the exception in between, for one line.
- For the relation route (section 3.8):
  - A fact that came in also meets the stand-in of its form: a new clause in what a fact meets, for stated facts only;
    `ring Rc` handed over then traces "did not continue" for work it has just done; the theory still drops the piece.
    (That it continues other facts' batches at a shared stand-in does not tell it apart: section 3.8 with place 4 does that too.)
    Weighed again with the stored item with premises: below.
  - Naming under the product only the batch at the stand-in, not the work below its items: a parameter for one place; the general rule names by the whole chain.
  - The product's entries in place of the stand-in's: a relation fact with other premises puts another product and would no longer meet the piece.
  - Activating the product in a proof as at theory level: D 25 excludes proofs; more work at every limit.
  - The batch at the stand-in as the relation fact's own step: it is a node below by the owner's rule, and a relation below another fact would not be covered.
- For a stored item with premises (section 3.9; each run as a switch in the probe copy unless marked):
  - A named exception: the item handed over gets its rows at no limit, silently (nothing at 100); the user's only way is to raise the limit and
    hand over the fact again; D 38.1's sentence (l.3302) would be false for such items.
  - A stated node also meets the stand-in of each of its entries with premises, section 3.8 kept: it covers the case and costs no warning at a
    second fact, but what is stopped below the continued batch is named under the stand-in and not the item (CR 6659): at 0 to 2 the item handed
    over is not capped and prints no line, and at 100 it then does nothing: a silent stop that a higher limit does not repair.
    It is a clause for stated facts only: a later fact that stores the item does not continue the piece.
  - That clause, or every first-stage fact meeting the stand-in, in place of section 3.8, as one rule about what a fact meets: on the relation route
    the product handed over is not capped and prints no line when work below is refused; the theory keeps nothing under the product, so in a proof
    of that theory the product gets no row; `Gap_Relation.out` stays as without section 3.8. Names are what capping (CR 6864 to 6877),
    `status_of` (CR 4659 to 4668) and the theory's keeping (CR 1630 to 1638) read; meeting alone does not reach them.
  - The item's entries at the head of the chain in `fetch_item` (section 3.8's shape): identical on the three directories and on all but 9 of 650
    probe hand-overs, but it computes the entries at every item with premises, limit or not, and names the work below the item's batch more widely
    than an item without premises has it.
  - Fetching the rows again at a stated root with premises whose entry the table has: it reaches the row at 1 and 2 but leaves the piece and the
    capped note, and applies rows again at every limit (63 of 249 probe hand-overs at limits of 4 and above do more row work).
  - Continuing a context's piece by identity at its place, as a theory's kept piece is (it would also remove the warning at another fact):
    refused in this plan already (the third item of this section); not run.
  - The item's entry in place of the stand-in's as the place's entry: other theorems with the same conclusion would no longer meet the batch (read).
  - One code site for sections 3.8 and 3.9: `run_extra` has no product theorem on the relation route (read).
  - Naming also under the item on the fact (`Q ⟹ P` for an item with a mark, as `meet_on_fact` does for meeting; the third review):
    it names under a theorem that is neither at the place nor put, and gains only the clearing of a piece that nobody sees (probe PC).
