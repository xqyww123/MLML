# Design: overloaded syntax as a feature of its own

Status: 2027-01-02, by session concept D.
Step 1 (section 6) is implemented: contrib/concept 3828d9d with the concept Isabelle tree at 7568207, and a84a78b for the last line of the warnings. The rule for several candidates at stage −200 and step 2 are not begun.
The design was reviewed twice and the code of step 1 three times; what the reviews changed is in the text.
Items marked 【owner】 wait for the owner's word.

## 0. Sources and names

The surveys and the reviews are in this directory on the machine where the design was made; they are not in the repository.
- `SURVEY_ZONE_D.md`: what in zone D's code, data, tests and texts needs nothing of concept. Cited as Z.
- `SURVEY_ISABELLE.md`: the routes by which a production enters a grammar, Isabelle's handling of ambiguity, shared symbols in HOL, how patch features are organised, the owner's rulings. Cited as I.
- `review/JUDGE.md`: the rulings on the first draft, cited as R with the number. `review2/JUDGE.md`: the rulings on the second, cited as Q with the number.
- DD = `ai-artifacts/CONCEPT_DESIGN_D_NOTATION.md`, the design of zone D. Its section 1 defines the terms used here: overloaded symbol, production, overloaded symbol registry, overloaded syntax constant, trigger shape, original constant, displace, entry, implicit structure, placeholder, deferred node.
- CN = `contrib/concept/concept_notation.ML`; the line numbers are those of the code before step 1 (contrib/concept 466d9b5). TREE = `contrib/concept/worktrees/Isabelle2026-concept`.
- "The feature" is overloaded syntax as this document designs it.
- "Precedence" is what Isabelle's manual calls the priorities of a mixfix annotation: the `70` of `infixl "⊗" 70`. "Associativity" is the difference between `infixl`, `infixr` and `infix`. Two annotations that differ only in layout do not differ here (DD 2.7).
- "A package asks for a symbol": a package that builds on the feature registers the symbol for an operation of its own, as a concept does for an entry (DD 2.6).
- "A constant is on a symbol": it is one of the original constants or of the displaced indexed constants of a displaced symbol.

## 1. The requirement

- The owner, 2027-01-01 04:14:39 UTC: 「你这边做的 overloaded syntax 本质跟 concept 无关…我们接下来会扩展到 concept 之外」.
- The owner, 2027-01-01 11:41:26 UTC: 「我建议做成一个针对任意 types 的扩展，甚至应该从 concept feature 中独立出来单独做一个 feature / 用一个 configuration option 来开启（也可以默认开启 / 开启后所有的 term notation 都走你这边的 overloaded feature」.
- The owner, 11:51:06 UTC, on what "all term notation" covers: 「交给你自决了」; 11:51:32 UTC: 「你就是 Fable 建议你亲自来设计」; 11:52:44 UTC: the rule must hold when two theories are merged.
- The owner, 12:10:58 UTC: the mixfix on `definition`, `abbreviation` and `consts` matters (「这挺重要的吧？」); 12:17:21 UTC: how it is taken is an implementation matter of this session.
- Accepted by the owner for `notation group_product (infixr "×" 80)` (12:10:58 UTC and after): an occurrence whose types do not decide is refused; the reading time; the view projection printed by DD item 66. The rewording of DD 2.6: 「准许」 (12:19:13 UTC).
- Constants that give one symbol different precedences (R6). The owner, 2027-01-02 03:24:06 UTC: 「(ii) 绝对不行」 (leaving such constants not overloaded), and 03:29:06 UTC: 「我建议：import A B，若 B 中的 syntax precedence 跟 A 不一致，直接改成 A 的，然后报警」.
  Approved 03:34:11 UTC (「可以，批准」): at a merge, and for a later declaration in the same theory, the constant is read by the precedence that came first, with the existing warning of DD 12.5 on the `theory` line or on the command.
- Changing the precedence of a symbol. The owner, 03:45:15 UTC, on `no_notation` and `notation`: 「这里的语法还是以 term 为主的」; 03:45:55 UTC: 「我们是否应该提供一个 attribute 以允许 `declare [[notation_precedence infixl "$" 75]]`」.
  Approved 03:59:29 UTC (「可以，批准」): the attribute with the semantics of 2.3, also for symbols that a concept registered, in place of the rule by removals.
- Costs 4, 5 and 6 of section 8 (local-only notation; a displaced symbol stays displaced; reserved and syntax constants): signed 2027-01-02 04:16:42 UTC (「三条都签，恢复原样不用做」). Putting a stock production back for one remaining constant is not built.
- Where the feature lives, its names, the two steps: approved 2027-01-02 04:18:49 UTC (「可以，批准，开始第一步」). The repository on GitHub, by his order (「用 gh 开 Github public repo」): xqyww123/isabelle-overloaded-syntax.
- Declarations in the body of a class or of a locale (2.3, 2.6): accepted 2027-01-02 08:36:49 UTC (「接受」): the attribute `notation_precedence` and a `notation` of a global constant act on the theory at once in a class body, and in a locale body when the locale is interpreted at theory level.
- Several candidates decided at stage −200 where the types already known decide (DD 5.3 (d), 2.8 here): the owner, 2027-01-02 09:13:54 UTC: 「全做，等 node kind 落地后再实现」. The alternative put to him was only the case where every candidate is an original constant.
- The warnings for an ignored annotation name the way out (2.5): the owner, 2027-01-02 09:51:47 UTC, 「按你建议来」 to the proposal of one more last line, `Please use the attribute "notation_precedence" to give "$" another precedence`, and for the table `… to give a symbol another precedence`; the texts before it stay as approved.

## 2. What the feature does

### 2.1 The rule in one paragraph

In a theory where the feature is on, every theory-level notation of a logical constant is known to the overloaded symbol registry.
An overloaded symbol is displaced when two or more logical constants share it (the exact condition is in 2.3), or when a package asks for it.
A displaced symbol has one production, the production in force; each occurrence is read as one of its candidates, chosen by type, by the reading rules of DD section 5.
Every logical constant that is given the symbol is read by the production in force; an annotation with another precedence or associativity is ignored, with the warning of DD 12.5.
A symbol that was never displaced keeps its stock productions and costs nothing.
Once displaced, a symbol stays displaced in that theory and in the theories that import it, as long as it has a constant or a package asked for it (2.4).

### 2.2 Why not displace every symbol

Displacing a symbol that has one candidate gains nothing and costs:
- reading time: with `+ * ≤` displaced, 564 HOL propositions read in 1178.2 µs against 1019.3 µs in `Main`, 1.16 (DD section 14, row A2);
- DD item 44: library translations that recognise the constant by name stop working for that symbol (`∀x≤n. P x` prints as `∀x. x ≤⇩∅ n ⟶ P x`);
- DD item 45: other input forms of the same constant (`≥`, `<=`, `∀x≤y. P`) are not displaced with it.

The registry knows every notation, so the rule of 2.1 holds at a declaration and at a merge alike; that is what "all term notation goes through the feature" needs.

### 2.3 The condition, stated once

2.1, 2.4, 2.5, section 5 and the hooks refer to this subsection.

- **What is looked at.** Only productions at the level of terms (as `term_level`, CN:598-599, does today), in any mode that adds to the input; so an ASCII input form (`|` of `disj`) is a symbol of its own. Print-only modes are not looked at.
  A production is taken for what its target is: a logical constant (`\<^const>c`), an indexed logical constant (`\<^indexed>\<^const>c`, recorded as DD 2.6 and 2.11 say, not as an original constant), a syntax constant (a `syntax` line; a `binder`, whose production targets a syntax constant), a fixed variable, a type.
- **The section of an infix** (Q7). Every infix has a second production, `(⊗)` as one delimiter (`Mixfix.syn_ext_consts`). It belongs to the infix's symbol (DD 2.8): it is not recorded, not compared and never displaced by itself; it leaves the grammar with its constant's infix and stays where that infix stays. A section declared apart, before or after the infix, is treated the same.
- **When a symbol becomes displaced by sharing.** When two of its productions have different logical constants as targets, and none of its productions has a reserved constant (the constants of Pure: `≡`, `⟹`, `&&&` and the rest, DD 2.6) or a syntax constant as target, or gives a proposition or takes an argument of `prop`.
  (Productions on propositions: the symbol's own production is at the level of terms only, so a displaced `=simp=>` could not be read any more. The owner was told with the report of step 1.)
  Where a production of a reserved or syntax constant arrives at a symbol already displaced, the symbol stays displaced and the production stands beside it, as DD 2.7 says.
  A package that asks for a symbol with such a production is refused, as DD 2.6 says.
- **The production in force.** A symbol has one. For a symbol first displaced by sharing it is the earliest production of a logical constant in the record (section 5): in one theory the first declared; at a merge the first import's (2.5).
  One exception follows from what a grammar keeps: where the record is rebuilt from a grammar (2.5), the productions of one command stand in it in the order of their declaration, so of two constants declared on one symbol by one command of a library without the feature, the last counts as the earliest.
  The declaration that first displaces a symbol prints the warning for every recorded annotation that differs from the production in force, since all of them stop being read at that command. The warning says `in the notation of "c"` on every route; the hook cannot tell a `notation` from a mixfix on a `definition`.
- **Which constant joins a displaced symbol.** Every logical constant that is given a production of the symbol. No production is added. An annotation that differs from the production in force in precedence or associativity is ignored, with the warning of DD 12.5: on the command at a declaration, on the `theory` line at a merge. This also holds for a constant that is on the symbol already and is declared again.
- **A constant on a displaced symbol stays on it** in every importing theory; its stock productions of that symbol are in no grammar, whichever import brings them.
- **Beside a displaced symbol** stand only productions that are not taken: those of reserved and syntax constants that arrived later, and local-only notation (2.6). Isabelle checks each parse tree by itself: where two trees check, it is Isabelle's "Ambiguous input"; where one does, Isabelle reads it, with its warning (Q8).
- **Setting the production in force: the attribute `notation_precedence`** (the owner's, section 1). `declare [[notation_precedence infixl "$" 75]]` at theory level gives the symbol of the annotation this annotation's production in force, from this line on, in this theory and in the theories that import it. The argument is a mixfix annotation; the general form `("_ $ _" [75, 76] 75)` is accepted too.
  - Every constant on the symbol is read by it. For the constants already on the symbol nothing is printed, whatever they were declared with.
  - A constant declared later with an annotation that differs joins and is read by it, with the declaration-time warning of DD 12.5, whose `⌂` points to the attribute.
  - A symbol that is not displaced and has a logical constant is displaced by this line, as at a registration.
  - A symbol with a production of a reserved or syntax constant is refused. The text (the owner, 2027-01-02 04:14:05 UTC 「按你建议来」; `⌂` at the annotation written in the attribute):
    `The precedence of the notation "≡"⌂ cannot be set: the notation is reserved`
  - A symbol that no logical constant has is refused. The text (approved with the one above), one line:
    `The notation "⊠"⌂ is not declared for any constant`
    For a notation that is no infix the delimiters are quoted by DD 12.1: `The notation "⟪_, _⟫"⌂ is not declared for any constant`.
  - It holds for a symbol that a package asked for too; this is an exception to DD 2.7's "the production first registered stays in force".
  - At a merge 2.5 decides as for any displaced symbol: the first import's production is in force, with the merge warning where they differ; the theory can say the attribute again.
  - It acts only on a theory, whatever the option says. Written in the body of a locale it is stored there and applied to the registrations the locale has at theory level, as every declaration of a locale body is: in a locale that has none it does nothing until the locale is interpreted at theory level; a class has a registration of its own from the start, so in a class body it acts on the theory at once.
    (Accepted by the owner, 2027-01-02 08:36:49 UTC, with the same for a `notation` of a global constant, 2.6.)
  - It is the only way to change the production in force: `no_notation` and `notation` take constants off a symbol and put them on it, and never change its precedence. (A rule by removals, "the earliest remaining production comes into force", which the owner had permitted at 03:44:06 UTC, is withdrawn by his approval of the attribute.)

### 2.4 Declarations: every theory-level route

- All additions and removals of productions in a theory's grammar pass `Sign.syntax` (I 1.1): constants declared with mixfix (`consts`, `definition`, `axiomatization`, `fun`, `inductive`, `datatype`, record fields, class parameters), `notation` and `no_notation`, the mixfix of an `abbreviation`, `syntax` and `no_syntax`, `unbundle` and `open_bundle` at theory level, interpretations at theory level.
- The feature answers a general hook there (4.1). It goes by the productions a declaration makes (`Mixfix.syn_ext_consts`), not by the kind of its name, and takes several declarations of one command in their order:
  - the symbol is displaced: the constant joins by 2.3; the declaration is passed on as print-only (2.8), so no production enters the grammar;
  - the declaration makes the symbol displaced by sharing (2.3): the symbol is displaced now, as DD 2.6 does at a registration (the productions of its logical constants leave the grammar, the constants become original constants); the new constant joins;
  - otherwise Isabelle adds the production as always.
  In every case the production enters the record (section 5). After an addition or a removal the condition of 2.3 is asked for the symbols touched.
- Displacing takes the production of a plain original constant out of the grammar and leaves its formats in the print tables (2.8). Displaced indexed productions, and the symbol's own productions that are not in force (DD 2.7), lose theirs as today.
- The same declaration made inside a block whose target is the theory (`context … begin`, `context includes … begin`, `instantiation`, `overloading`) also leaves a copy in the block's local grammar, and Isabelle rebuilds a local grammar from the theory's plus the stored copies (R2).
  A second general hook (4.2) passes a stored copy on as print-only when its constant is on the displaced symbol of its annotation in the theory's registry. So "at once" holds in these blocks too.
- A removal (`no_notation`, `no_syntax`, `unbundle no`) at theory level deletes the equal productions from the record, as it does in Isabelle's grammar, and is passed on to Isabelle (Q3). A constant leaves a displaced symbol when the record has no production of it on that symbol any more. A removal in a print-only mode does not touch the record.
- A displaced symbol stays displaced when removals leave it one constant (R11): its readings are right; it pays what 2.2 lists.
  Putting its stock production back is not built. It would need one general function in Pure that puts given productions into a grammar, and for an indexed constant its translation rules again; the case is rare and its cost is small.
- A removal that leaves a displaced symbol with no constant, plain or indexed, where no package asked for it, frees the symbol (Q5): its productions leave the grammar (`Syntax.remove_xprods`, by their target) and its registration goes. 2.3 then applies to the productions that stood beside it.
- DD item 79 remains for local-only notation of a constant that is not on the symbol, and for the productions that 2.3 leaves beside a symbol. For the other declarations at theory level it no longer applies: a mixfix on `definition` acts at once.

### 2.5 Merges

- The registry is theory data; a merge joins the records of a symbol (the union of its productions, those of an earlier import first) and the registrations (the union of the constants on it; the disjunction of "a package asked").
- At the beginning of each theory, before any text is parsed (the existing step of DD 2.7, `Theory.at_begin`), the merged grammar is put in order: a symbol is displaced when a parent has it displaced, or when 2.3 makes it displaced by sharing in the joined record.
- The production in force (R5):
  (a) a symbol displaced in some parent: that of the first such parent in the order of the imports, as DD 2.7 says; a parent where the symbol is only recorded does not override it. The constants of all parents are its constants.
  (b) a symbol first displaced at this merge: by 2.3, the earliest production of a logical constant in the joined record, that is the first import's.
  Where the annotations differ, the merge warning of DD 12.5 is printed on the `theory` line.
- A parent that never had the feature brings productions that the registry has not seen.
  Whether the record is complete is read from each parent (R1): Isabelle's merge of theory data never sees a parent that holds no entry, so the merge cannot tell.
  Where some parent's record is not complete, the step reads the whole merged grammar once and rebuilds the record, in the grammar's order (the earliest production is the last in the grammar's list).
- A theory with one parent whose record is complete does nothing in this step.

Example: `A` has `notation f (infixl "$" 90)`, `B` has `notation g (infixl "$" 75)`, neither imports the other, `theory U imports A B`.
In `A` and in `B`, `$` is recorded with one production and keeps it.
At the beginning of `U` the join gives `$` the productions of `f` and `g`; the step removes both, puts the one production of the symbol with `A`'s precedence, and `x $ y` in `U` reads as `f` or `g` by type. The `theory` line prints:

```
The mixfix syntax of "$" is already specified as infixl ‹$› 90, and the incompatible specification "infixl ‹$› 75" of theory "B" is ignored
Please use the attribute "notation_precedence" to give "$" another precedence
```

In one theory, `notation g (infixl "$" 75)` after `f`'s 90 prints on that command:

```
The mixfix syntax of "$" is already specified as infixl ‹$› 90 by "f", and the incompatible specification "infixl ‹$› 75" in the notation of "g" is ignored
Please use the attribute "notation_precedence" to give "$" another precedence
```

The last line of each is new with this feature (the owner, section 1); after the table for several rows it reads `Please use the attribute "notation_precedence" to give a symbol another precedence`.

### 2.6 Local contexts

- A notation that exists only in a local context is not taken: a `notation` or a mixfix of something local in a locale body, `write`, `includes` on a statement, and the replay of these when a locale is opened (I 1.2).
  A `notation` of a global constant in a class body is not local-only: the class has a registration at theory level from the start, the declaration reaches the theory's grammar through it, and the feature takes it there as 2.4 says. The same holds in a locale that is interpreted at theory level.
  Such a production stands beside the symbol's own in that context, as 2.3 says ("beside a displaced symbol"). So where the types do not decide between the symbol's candidates and the tree with the local notation checks, Isabelle reads that one, with its warning; stock refuses such a text as ambiguous.
  Exception, by the hook of 4.2: a local declaration of a constant that is on that displaced symbol adds no production; its precedence is ignored without a message, because the hook runs at every build.
- A local removal (`context includes no … begin`, `including no`, a `no_notation` of a locale body) has no effect on the reading of a displaced symbol (R10): the constant remains a candidate there. Printing follows Isabelle's local print tables (2.8).
  Text whose types decide reads as before; where they do not, the writer gives a type or the constant's name. No mechanism is built for it.
- A package with its own target takes the notation of its blocks itself, as concept does through `Local_Theory.Local_Notation`.

### 2.7 The option

- `overloaded_syntax`: a configuration option (an attribute, `Attrib.setup_config_bool`), default on. No system option (R8).
- It is read from the theory whose grammar changes, on every route: `Config.get_global` of the theory of the context. A value set only in a local context has no effect.
  `declare [[overloaded_syntax = b]]` at theory level acts from that point on, in this theory and in the theories that import it, as every configuration option does.
- Off: the feature adds nothing. The hook of 4.1 leaves declarations and removals to Isabelle and marks the record not complete; no symbol is newly displaced because it became shared.
- Off does not stop what DD 2.7 does today at the beginning of a theory (R7): productions the registry displaced stay out of the merged grammar, stock productions of a displaced symbol's shape join it, the merge warning is printed.
  The filter of 4.2 does not read the option.
- On again: at the first theory-level declaration after it, or at the beginning of the next theory, whichever comes first, the theory is put in order with its grammar (the function of section 5): the record is rebuilt, what 2.3 lets join joins, what is shared is displaced.

### 2.8 Reading, printing, messages

- Reading: DD section 5 unchanged. With no package on top, the candidates of an occurrence are the symbol's original constants and, on Isabelle's default structure, its displaced indexed constants; a written index `k⇘X⇙` reads as a displaced indexed constant applied to `X`, chosen by the type of `X` (DD 2.11).
- Printing (R3, Q6): an original constant prints in the notation that Isabelle would use for it: the newest one in the current print modes that fits the number of arguments.
  Where that notation is on a displaced symbol of which it is an original constant, it prints through the symbol by DD 8.4, the reads-back test included. Elsewhere Isabelle prints it.
  This holds for its print translation, its row of the printing table and the form by name. DD 8.4's special case for a constant of several symbols goes.
  So `notation par (infixr "|" 30)` beside `disj` leaves `A ∨ B` printed as `A ∨ B`, and a constant given a newer notation prints in the newer one, as in stock.
- For this, a constant's formats stay in the print tables when its production is displaced (2.4), and a declaration that the feature takes is passed on as print-only (4.1, 4.2).
- Further rules of printing:
  where no format is left for a constant in the current print modes (only an input notation; its notation removed locally), Isabelle prints it, by its name;
  Isabelle's notation for a constant, where it is not on a displaced symbol, ranks after the forms without a structure that the implicit structures give and before every form with an index, so `plus` with a newer `⊞` prints `i ⊞ j` and not `i +⇩∅ j`;
  one printed constant costs two queries of the print tables (the uncheck, and one of the two translations), neither of them a pass over the grammar or the registry;
  a constant printed by its name with folding off has no typing markup;
  the rule is for original constants: a displaced indexed constant prints by the row of its symbol as before, also where it has a newer notation.
- What Isabelle's own print rules and print translations see. An original constant stays a constant until they have run: the print AST translation writes the symbol after them, so `[a, b]` prints as `[a, b]` and `∄x. P x` as written also where `#` or `¬` is shared. What remains:
  - a constant that the symbol does not read back for is printed by its name, out of reach of print rules (with a second constant of `Cons`'s type on `#`, `[a, b]` prints `Cons a (Cons b [])`); the same holds for text without types and for a type that mentions a type of a package (lists over such types print `G # H # []`);
  - a print rule written after the displacement with the displaced symbol in its pattern (`translations "my x y" ⇌ "x ⊗ y"`) does not match original constants; the way out is `CONST f x y` in the rule;
  - a constant that a print rule produces is printed through its symbol without the reads-back test (the stock case is `¬ surj f`).
- Where an original constant printed by its name before step 1 (folding off, text without types, a type that mentions a type of a package, no form reads back), it still prints by its name although its formats are now in the print tables: its name goes to the printer under a mark by which an entity prints by its name whatever formats it has (4.4).
- Texts: DD 12.2 unchanged in step 1; the warnings of DD 12.5 keep their texts and get the last line shown in 2.5, on every variant (also for symbols that a concept registered). The merge warning names the first import whose grammar has the notation. Which words a theory without concept sees (`(without a structure)`, "no concept …") is decided with the texts in step 2. 【owner: verbatim, at step 2】
- Several candidates decided at stage −200 (DD 5.3 (d); Part 2 of `fable/product_notation_decision.md`, a Fable decision that is not in the repository). Decided by the owner (section 1): the whole rule, implemented after the node kind has landed (section 6).
  - The rule: where an occurrence has several candidates, the judgement of DD 5.7 for one placeholder is asked once on the types known at stage −200 (the operands' known types, new type variables for the rest and for the result). If it decides a candidate that uses each written part once, that candidate is substituted on the spot; otherwise the occurrence becomes a placeholder as before, with all its candidates.
  - Known at stage −200: a variable with a declared type; a bound variable whose binder has a written type; a constant at a new instance of its type; an application of such a head, at the result of the head's type; an occurrence substituted on the spot; a placeholder at its type; a type written on the operand. Unification only, no coercion.
  - What it gives. Measured after step 1, for a concept `og` with the field `og_el` and `notation gprod (infixr "×" 80)` on its product: `og.og_el (gprod G K)` prints `og_el⇘gprod G K⇙`, since inside a written structure a form must be substituted on the spot to print as notation (DD 8.4); with this rule it prints `og_el⇘G × K⇙`. The text `og_el⇘G × K⇙` reads either way. Reading is also faster where the rule decides (an estimate: about 50 µs an occurrence, DD section 14 row C2).
  - Its costs, as the owner saw them: a later clash is Isabelle's unification error that names the chosen term, where zone D lists the candidates today; a reading that needs a coercion on an operand whose type is known at stage −200, while another candidate unifies with that operand, is no longer found (no certain example; to be run when the node kind is in); a structure written in a subscript that contains such an occurrence with typed operands is recognised as the implicit structure it is, so the outer symbol then reads by the mark and not by type (reasoned, not run); one judgement more for each occurrence with several candidates (a few µs, an estimate).

### 2.9 Isabelle's own facilities for one notation with several meanings

COERCION_PLAN section 23 asks whether the notation can be built on `adhoc_overloading`. The answer for this feature, from `Pure/Tools/adhoc_overloading.ML` and I 2 and 3 (read, not run):

- `adhoc_overloading` has one declared overloaded constant with a global list of variants; the notation is that constant's. An occurrence is replaced at stage 0 when exactly one variant's type unifies; the stage loops; stage 1 rejects what is left ("Unresolved adhoc overloading"). Printing rewrites a variant back to the constant; a variant that is an abbreviation is stored expanded.
- The feature is not built on it, because:
  1. it needs a new logical constant for the symbol and a declaration of its variants, where the requirement is a `notation` line on constants that exist;
  2. it runs after the coercion engine (stage −100), which sees the overloaded constant at its declared type, so no coercion is placed by the types of the variant chosen;
  3. nothing is learned from the candidates before one is chosen: no narrowing to their common shape and no deciding of several occurrences together; each round of its loop infers the whole batch, which is the cost the stage −1 check has today (DD section 13, row C4);
  4. its variants do not depend on the place, so the candidates that a package gives by place (a concept's implicit structures) cannot be variants, and one symbol would then be decided by two resolvers;
  5. stage −200 cannot see it, where a structure written in a subscript must be known.
- The general need that COERCION_PLAN 23 names, deciding among candidate terms by type during inference, is what the deferred-node interface provides; the feature's node kind is a client of it.
- `adhoc_overloading` stays Isabelle's facility for a declared overloaded constant and composes with the feature: such a constant is one constant on its symbol.
- Isabelle's other facility is several parse trees, each checked by itself: k^n trees and full checks for n occurrences with k readings, each tree checked without the other terms of the batch, a warning at every use that reads, "Ambiguous input" where two trees check. The feature replaces it for symbols that 2.3 displaces and leaves it where 2.3 and 2.6 leave productions beside each other.

## 3. Where the feature lives

### 3.1 The target: three layers

1. Pure, general interfaces with no word of concept, in a feature branch `Isabelle2026/overloaded_syntax` whose bases are `coercion` (the deferred-node interface) and `hooks`:
   the hooks and functions of section 4; `Syntax.remove_xprods`; `Sign.map_syn`; the hooks `Head_Position` and `Decode_Free`; the position table of a check; the term check that returns its context; the head of the trigger shape.
   All of them are in the concept branch now (section 4's since step 1, the others before, Z 5) and move down.
2. A session `Overloaded_Syntax` in a feature repository `contrib/overloaded_syntax`, one theory, with the ML of:
   overloaded symbols and their syntax constants; the registry, displacement, the step at the beginning of a theory, the warnings; productions and the parse translation;
   the nonterminal of the index slot with its empty and `⇘_⇙` productions, and the reading and printing of `k⇘X⇙` for displaced indexed constants (R4);
   a reader of its own at stage −200 whose candidates are original constants and displaced indexed constants; the node kind for placeholders; the printing of original constants; the option.
3. Concept, on top: entries and static notation tables, implicit structures and marks, its explicit forms and the ∅ index, overloaded names, the header, the list of notations, aliases, the view step.

- The feature is on where its theory is imported; `Concept` imports it. HOL and `Main` are not changed.
  Reason: the owner's words on existing libraries (2026-12-05: 「我主要是想对已有库的兼容性」, 「我们提供的兼容性是对使用了 Concept 机制的新写的 theories」), and on Pure (2026-11-16: 「我们能否不新增 ML 文件，尽量不改变 Pure.thy 的内容」).
- A theory without concept gets the feature by importing its theory alone.

### 3.2 What concept gives the lower layer (R12)

- Concept's reading shapes the whole batch (marks are read before any occurrence, the view step wraps the reading), so it does not fit functions asked per occurrence.
- Layer 2 exports its building blocks (the registry, the candidate type, the candidates from original constants and from indexed constants, the judgement "on the spot", placeholder creation and the node kind, the reports, the messages for original constants, the reads-back test).
- One hook at the check and one at the uncheck, invoked with `Hooks.invoke_until_success`, layer 2's reader as the fallback: concept's handlers are today's check and uncheck, rebuilt on the exported blocks.
- The one question asked per occurrence: whether a type mentions a type of the package (today `printed_key`, CN:753-759).
- The records: layer 2 holds the symbol, positions, operands, candidates and the implicit form; what is concept's (a candidate's concept and entry, a placeholder's copies and marks) is reached through closures, as `from` is today.
- The exact forms are settled in step 2's plan, from the code as the node kind leaves it.

### 3.3 Names

- Feature, session, ML structure, option: `overloaded_syntax`, `Overloaded_Syntax`, `Overloaded_Syntax`, `overloaded_syntax`; the attribute `notation_precedence` (approved, section 1).
- Names that say concept for a thing of the symbol mechanism (Z 11: `Pure.concept_notation`, `_concept_placeholder`, `concept_index`, the check names, `concept_notation_folding`) are renamed in step 2, in one commit, with no change of behaviour.

## 4. The changes to Pure

All are general: none says overloading, and with no handler Isabelle behaves as before.

### 4.1 A hook where a theory's grammar takes declarations

- `Sign.Syntax_Declarations`, in `Sign.syntax` (TREE `src/Pure/sign.ML`), made with the `Hooks` functor:
  the argument is the context, the flag add or remove, the mode and the declarations `(target, type, mixfix)`;
  the state is the theory and the declarations still left to Isabelle, each with its mode.
  A handler changes the theory and takes declarations out of the list, or passes one on with the mode's flag for input off (print-only, as `notation (output)` has it).
- It does not replace `Syntax.New_Mixfix` (first declarations only, an observer; concept uses it for the checks of DD 12.4) nor `Local_Theory.Local_Notation` (the `notation` command in a package's target).

### 4.2 A filter where a local grammar takes constant declarations

- `Local_Syntax.Const_Declarations`, in `Local_Syntax.build_syntax` (TREE `src/Pure/Syntax/local_syntax.ML`), before `Syntax.update_const_gram` for constants, so that it runs at every build.
- The argument is the context's theory and the flag; the state is the declarations of logical constants left to Isabelle, in groups with their modes. A handler can take a declaration out or pass it on as print-only. Syntax constants and fixed variables do not pass it.
- The feature's answer: one lookup per stored constant declaration, by the pair of constant and symbol. Print-only declarations and removals pass unchanged.

### 4.3 A query on the print tables

- `Syntax.print_format`: which format Isabelle would use for a constant with n arguments in the current print modes, as its delimiters and argument places. It is the choice the printer makes (`find_entry` in TREE `src/Pure/Syntax/printer.ML`, which the printer itself now calls), asked of the context's syntax.

### 4.4 Small additions to what exists

- `Syntax.remove_xprods` can leave the print tables alone for given productions (`{keep_formats}`); `Syntax.get_xprods` asks for productions without removing any.
- A mark on the name of an entity (`Lexicon.mark_extern`) under which it is printed by its name whatever formats it has; for print translations.
- The production removal itself, the export of `Sign.map_syn` and the other interfaces of 3.1 exist; step 2 moves them to the lower branch unchanged.

## 5. The registry

- Before step 1 (CN:555-593): `Templates`, a table from the name of an overloaded syntax constant to a registration `{template, theory, owner, pos, originals, indexed}`, for displaced symbols only; `Tidied`, the theory whose grammar was put right.
- Added by step 1, each in a slot of theory data of its own (the caches compare `Templates` by pointer, CN:734 and 5921-5931):
  - the record (Q3): a table from the symbol's name to the productions of this symbol at the level of terms that were declared and not removed, latest first as in the grammar, whatever their target.
    The productions of constants on a displaced symbol stay in it, and so do those left beside the symbol. The symbol's own productions and the sections of infixes (2.3) do not enter it. There is no separate mark for reserved or syntax constants: their productions are in the record.
    A merge is the union, the productions of an earlier import being the earlier ones. A rebuild keeps the productions of constants on displaced symbols and reads the rest from the grammar.
  - the flag `complete` (Q4). It means three things: the record agrees with the grammar, every symbol that 2.3 displaces is displaced, and no production that 2.3 lets join stands beside a displaced symbol.
    The step and the hook write it; it is read per parent, and a parent that never had the feature reads false.
- Added to a registration: whether a package asked for the symbol. A package's registration sets it; a merge takes the disjunction. It decides whether a symbol with no constant is freed (2.4). The attribute `notation_precedence` does not set it.
- **The attribute `notation_precedence`** (2.3): it replaces the symbol's own productions by those of the new annotation (the old ones leave the grammar as productions not in force do today, CN:1012-1058), and puts the annotation and the attribute's position into the registration, so that a later warning points there. For a symbol not displaced it first displaces it, by the path of `register_template` without the flag.
  The field `owner` cannot serve as that flag: it is `Of_Constant` whenever productions were found (CN:845-853). It is now `Of_Annotation | Of_Constant of string`; the string of the former `Of_Concept` was never read (Z 4).
- A template holds the symbols of its annotation, not its text, so that two spellings of one layout give one template.
- **One function** puts a theory in order with its own grammar and asks nothing about parents. In one pass over the grammar it rebuilds the record; lets join what 2.3 lets join, with the warning for an ignored annotation; displaces what is shared (2.3, 2.5 (b)); adds the print translations of the new original constants; sets the flag.
- **The step at the beginning of a theory** (CN:1012-1058, `tidy`), extended:
  1. one parent, complete: stop, whatever the option says.
  2. what DD 2.7 does today, whatever the option says, with the comparison with the parents and its warnings.
  3. the option off: mark not complete, set `Tidied`, stop.
  4. some parent not complete: the function. Otherwise displace, by 2.5, each symbol whose record differs from a parent's.
  5. the print translations, the flag, `Tidied`.
- **The answer to the hook of 4.1**:
  - the option off: leave the declaration or removal to Isabelle, and mark the record not complete;
  - the option on, the record not complete: the function first, then 2.4;
  - the option on, complete: 2.4.
- **`register_template`** (CN:815-864), changed (Q2): it returns at once only where a package has asked already. A symbol not registered and one displaced only by sharing take one path: read the symbol's productions without the symbol's own; refuse reserved and syntax constants as DD 2.6 does; keep the production in force if there is one; set the flag "a package asked"; let the constants found join; then `remove_displaced` and the print translations.
  A first registration prints what it printed before. It no longer takes an owner; otherwise its callers are unchanged.
- **`declarations`** (CN:484-508), changed (Q7): every infix symbol gets one more production, its section as the one delimiter `(⊗)` without an index, declared before the two it has. So `foldr (⊗) xs e` reads beside a local infix of the same delimiter.

## 6. Steps

### Step 1: the behaviour, in place

Done, in `contrib/concept` (3828d9d) and the concept branch of the Isabelle tree (7568207), one commit each:
- Pure: section 4.
- CN: the record and the flag of section 5; the function, the extended step, the answers to the two hooks; `register_template` and `declarations` as section 5 says; the option; the attribute; the printing rule of 2.8.
- `block_notation` and the other callers of `register_template` changed only in the argument that is gone.
- It touches the registry part of CN, the print translations of original constants, the printing table and the setup; the node kind and the levels of DD 4.7 (session D2) touch other sections.
- The code was reviewed three times; the last review found no defect.

Tests (the theories `Overloaded_*` under `tests/Notation`, with small library theories for the merges; those that load HOL's libraries are the session `Concept_Overloaded_Library_Test` in `tests/Overloaded_Library`):
1. `notation c (infixr "×" 80)` for a constant on a concept type and for one on a plain type: the registry has `×` with `Times` and `c`; no production targets either; `G × K`, `G × K × L` and the set products read with no warning.
2. The same through `definition … (infixr "×" 80)`, `abbreviation`, `consts`, `unbundle` of a bundle, and an interpretation at theory level: each acts at once. The declarations of `Stock_Merge_Test` from its line 132 on, with the option on.
3. The `notation` of test 1 and the routes of test 2, without `consts` and with `global_interpretation`, inside `context begin … end`, `context includes X begin`, `instantiation` and `overloading`, and in a nested context: no production targets `c` in the block's grammar, inside the block and after `end`; `G × K` and `A × B` read with no warning and no error. `f` alone on a new symbol, then `g`, in one block.
4. Different precedences (the owner's rule).
   `A`, `B`, `U` of 2.5 in both orders of the imports: the record in each; the first import's precedence in force; how `a $ b $ c` and `x $ n ^ 2` read at `f`'s type and at `g`'s; the exact warning on the `theory` line, naming the other annotation.
   In one theory, `f` at 90 and then `notation g (infixl "$" 75)`, and the same through a mixfix on `definition`: `g` reads at 90; the exact warning on the command.
   An untyped occurrence with both constants on the symbol is refused (DD 12.2).
   `HOL-Analysis.Finite_Cartesian_Product` with `HOL-Computational_Algebra.Formal_Power_Series` and `unbundle fps_syntax`: `$` is displaced with `vec_nth`'s 90 in force; the warning on the `unbundle` line; `f $ n ^ 2` reads as `fps_nth f n ^ 2`; `f $ (n ^ 2)` as written.
   `notation par (infixl "|" 70)` over `Main`: `par` reads at `disj`'s `infixr 30`, with the warning on the command.
5. A parent that never had the feature brings the second constant. Two parents that never had it share a symbol (`HOL-Library.IArray` and `HOL-Library.Stream`, `!!`): displaced with both; a later `notation` on `!!` joins.
   `imports P Y`, where `P` has displaced `×` and `Y` imports `Main` and never had the feature: `Times`'s production, brought back by the union, is removed again.
6. The production in force.
   A parent without the feature declares in this order on `⊗`: `h` (`infixl 60`), `f1` (70), `g1` (65). In the theory that imports it with the feature: `h`'s precedence is in force, all three are original constants, the warning names the two other annotations.
   `A` with `f1`, `f2` (`infixl "⊗" 70`) and `B` with `g1`, `g2` (`infixr "⊗" 65`), each displaced, merged in both orders: one production with the four constants, the first import's in force; the warning names the other annotation; with a third import without the feature that brings `g1`'s stock production, no production targets any of the four.
   A symbol displaced in one parent and only recorded in the other, in both orders: the displaced parent's production is in force.
7. One parent, complete: a counter of passes over the grammar is 0, with the option on and with it off.
8. Removals at theory level:
   the constant leaves the candidates, the symbol stays displaced with one constant;
   a removal with an annotation the constant was not declared with, and one in mode `output`: record and candidates unchanged;
   a constant that joined at a merge, removed with its own annotation: it leaves the symbol;
   `⊗` displaced with `f` and `g`, both removed: no production, no registration, the delimiter is no keyword; then `notation h (infixr "⊗" 65)`, and separately a locale with `fixes m (infix "⊗" 60)`: one parse tree and no warning, in the same theory and in a child; a symbol that a concept asked for keeps its production.
   `f` at 90 and `g` at 75 on `$`; `no_notation f (infixl "$" 90)`: 90 stays in force; `notation f (infixl "$" 75)`: `f` joins, read at 90, with the warning on the command.
9. The option.
   A `definition` and a `notation` on one symbol inside `context notes [[overloaded_syntax = false]] begin … end`: the local value has no effect, both are treated alike.
   `T1` turns it off at theory level and has `notation f (infix "⊗" 70)`, `T2` imports it, turns it on, then has `notation g (infix "⊗" 70)`: `⊗` is displaced at once.
   Inside one theory: off, `notation f`, on, `notation g` on the same symbol: displaced at once; off, `f` and `g` on `⊗`, on, a declaration on another symbol: `⊗` is displaced, there and in a child; off, a constant declared on a symbol already displaced, on, a declaration on another symbol: it has joined, and a child with this one parent has no ambiguity.
   A parent turns it off after `+` was displaced, a child imports it with a library that brings `plus`'s stock production: `a + b` at `nat` reads with no ambiguity.
10. Not displaced by sharing, nothing displaced in any of these: two user constants with `infixl "≡" 50`, at theory level and by a merge; `f x ≡ g x` reads as `Pure.eq`; a `syntax` line on a symbol and then two notations in one theory, and after `no_syntax` the symbol is displaced; two constants with the same `binder`.
    The other order: a theory with two notations `infixl "⪢" 54`, merged with `HOL-Library.Monad_Syntax` in both orders: `⪢` stays displaced, and the production of `_thenM` stands beside it.
11. Printing.
    `notation par (infixr "|" 30)`: `|` is displaced with `disj` and `par`; `A ∨ B` prints as `A ∨ B`; `P | Q` reads by type.
    A constant sharing `:`: `x ∈ A` prints as `x ∈ A`. A constant sharing `^`: `power` prints with a superscript under the latex mode.
    `DirProd` given `infixr "×" 80` beside its `××`: prints `G × H`.
    `f` with `##` and then `⊗`, then `g` on `⊗` by a declaration and by an import: `x ⊗ y` still prints.
    A constant on `∧` and on ASCII `&`: `A ∧ B`, and `A & B` under the ASCII mode.
    `*` displaced, then `notation times (infixl "⋅" 70)` at theory level, in a locale body and by `write`: prints `⋅`.
    `=` displaced by a concept: `(=)` and `rel_fun (=) R` print as written, and `HOL.eq` at the operation's type prints in a form that reads back.
    The by-name records of `Print_Test` stay as they are.
12. Indexed: HOL-Algebra's `<+>` with `Sum_Type.Plus`: `<+>` is displaced, `Plus` is an original constant and `set_add` a displaced indexed constant; which production is in force and the warning; `I <+>⇘R⇙ J` reads and prints back; `A <+> B` reads as `Plus`.
13. Local contexts.
    Not taken, for a constant that is not on the symbol: a notation in a locale body, `write`, a print-only mode; an untyped occurrence beside such a local notation reads as the local one, with Isabelle's warning (2.6), recorded.
    `notation c (infixr "×" 50)` in a locale body for a `c` already on `×`: no production targets `c`, also when the locale is opened again, and nothing is printed.
    A local removal on a displaced symbol: the refusal recorded (`context includes no set_product_syntax begin`, an untyped `a × b = c`).
14. Sections: `foldr (⊗) xs e` at the type of a displaced constant, and beside a local `fixes h (infixl "⊗" 70)` at `h`'s type; a `notation` that writes the section first, then the infix, on a displaced symbol: no production targets the constant; `(-1)`, `(- x)` and `(*)` of `Template_Test` still read.
15. A package's request (Q2): `f` and `g` on `⊗`, displaced by sharing; then a concept with a field on `⊗` in the same theory: the flag is set, `⊗` in the block has one parse tree, and `f`, `g` are candidates after the block's. The same where the request comes through a merge.
    A differing theory-level declaration on a symbol a concept asked for, and one of a constant already on the symbol: one parse tree, the warning on the command, the same in a child.
16. A symbol with one constant keeps its stock production: its text reads and prints as in `Main`.
17. The exact paragraph for untyped operands (DD 12.2).
18. The attribute `notation_precedence` (2.3).
    `f` at 90 (in force) and `g` at 75 on `$`; `declare [[notation_precedence infixl "$" 75]]`: one production, at 75; `x $ n ^ 2` reads as `x $ (n ^ 2)` at `f`'s type and at `g`'s, and prints back so; nothing is printed at the line; the same in a child.
    Then `notation h (infixl "$" 90)`: `h` joins, read at 75; the exact warning, its `⌂` at the attribute.
    The general form `("_ $ _" [75, 76] 75)`.
    A symbol with one constant: displaced by the line, read by the new precedence. A symbol with no logical constant, an infix and one that is no infix: refused, the exact text. `≡`, and a symbol with a `syntax` declaration: refused, the exact text.
    A symbol that a concept asked for: the precedence changes, in the block and outside.
    Two theories that set different precedences for one symbol, merged in both orders: the first import's is in force, the warning on the `theory` line; the attribute said again in the merged theory takes effect.
    Inside `context begin … end` of a theory it acts; in a class body it acts on the theory at once; in the body of a locale without an interpretation it does nothing until the locale is interpreted at theory level; with the option off it acts.

Added by the code reviews of step 1: a `notation` with `prop` (`=simp=>`) is not displaced; an indexed constant declared at theory level on a displaced symbol; the text of every term-level production of `Main` read back; two constants in one command, with the feature and in a library without it; the attribute and a `notation` of a global constant in a class body, and the attribute in a locale body before and after an interpretation.

Existing theories that change:
- `View_Step_Test` J4 is recorded again (two constants, one notation).
- `Print_Test`: the constant of two symbols prints in its newer notation (DD 8.4's special case is gone), and two rows of the list of notations change places (original constants of one command are kept latest first).
- `Stock_Merge_Test` turns the option off before its declarations of stock notation on registered symbols, so that it and `Stock_Below_Test` pin "off means DD 2.7 as before".
- `Marks_Test`, `Search_Reader_Test`, `Header_For_Test` and the text run in `Command_Test` (`AMB`) have their parts about Isabelle's check of several parse trees as the last sections of the theory, with the option off only there.
- The other notation tests ask for productions with `Syntax.get_xprods`.

Not tested as routes of 2.4: `fun`, `inductive`, `datatype`, record fields, class parameters, `axiomatization`.

Timing, on cslh19 by the method of DD section 14, against the same commits without step 1 (the results are in section 8 item 7; the tables are in `TIMING.md` of this directory, not in the repository):
- rows A1, A1t, A2, A3, A2n, A3n of reading;
- the beginning of a theory: one parent; two complete parents with 10, 100 and 1000 symbols, all their own and all shared; a parent that never had the feature (a theory on `Main`; `HOL-Library`);
- 100 `notation` lines: first constants, lines that each displace a symbol, lines that each join one, removals, and the lines inside one `context begin … end` with the build of a local grammar that holds them;
- printing: the existing rows, and terms of original constants against the same terms in `Main`.

### After the node kind: several candidates decided at stage −200

The rule of 2.8 (DD 5.3 (d)), in `check` at stage −200 with the judgement that the node kind uses; not begun. It waits for the node kind of session D2, which changes that judgement.
- Tests: the product inside a written structure prints and reads back (`og_el⇘G × K⇙`, `og_el⇘G × K⇙ = og_el⇘G⇙ × og_el⇘K⇙`); a product under a mark; operands whose types are not known at stage −200 stay placeholders; the coercion case of 2.8 run with coercions on and off, and the outcome told to the owner where a reading is lost; the corner with a marked structure in a subscript.
- Timing: the rows of reading with shared symbols (A2, A3, A2n, A3n) before and after.

### Step 2: the feature of its own

After the node kind and the levels of DD 4.7 have landed (session D2 tells when). On the owner's orders for each repository and branch action:
- the feature repository and branch; the interfaces of 3.1 committed afresh on the lower branch; concept takes `overloaded_syntax` as a base;
- the session with the ML of layer 2, moved out of CN; the two hooks of 3.2; the renames of 3.3;
- the tests that need no concept (Z 9: `Template_Test`, the registry and merge theories, the `Stock_*` theories) move with it; in a theory without `Concept`: the tests of step 1 that name no concept, and the indexed tests (`x ⊕⇘P⇙ y` of `Indexed_Lib`, `I <+>⇘R⇙ J`, `a <#⇘G⇙ H`);
- the texts of 2.8; DD reorganised so that the feature has its own document.

Step 2 gets its own plan and review when it is due.

## 7. What changes in design D

Session D2 edits DD; the sentences go to it now that step 1 is in.
- 1: original constant, also a constant whose notation is taken at a declaration or at a merge.
- 2.6: the sentence permitted on 2027-01-01 12:19:13 UTC, with "直接写在 theory 上的 `notation`" widened to every theory-level declaration.
- 2.7: the items on stock notation declared in a theory that has the symbol, and on merges, by 2.3 to 2.5 here; the local cases by 2.6 here; the attribute `notation_precedence` as the exception to "the production first registered stays in force".
- 12: the two texts of the attribute `notation_precedence` (2.3), approved 2027-01-02 04:14:05 UTC.
- 12.5: the declaration-time warning says `in the notation of "c"` on every route, and is printed for every recorded annotation that stops being read at the command; the merge warning names the first import whose grammar has the notation (2.3, 2.8); every warning for an ignored annotation ends with the line that names the attribute (2.5).
- 2.7 and 2.9: a declaration in the body of a class, or of a locale that is interpreted at theory level, acts on the theory (2.3, 2.6).
- 2.8: an infix symbol has both forms of its section (section 5, `declarations`).
- 2.9: only blocks.
- 2.11: indexed productions are displaced at a declaration too.
- 8.4: the printing rule of 2.8; the special case for a constant of several symbols goes.
- 9.1: section 4.
- 5.3 (a) and (d), 5.8 (its first consequence), 8.4 (the parenthesis that quotes 5.3 (d), and the example with `n +⇩∅ 1`), 14 item 118: the rule of 2.8 for several candidates at stage −200; 13: one line while it is not implemented.
- 14: item 9 (scope); item 79 (it remains for local-only notation of a constant that is not on the symbol and for productions left beside a symbol; its third bullet is withdrawn); new items for the costs of section 8.

## 8. Costs

1. An occurrence of a displaced symbol whose types do not decide is refused (accepted by the owner for `×`). With the feature on it holds for every symbol that sharing displaces, also one shared by two stock libraries (in HOL-Library `!!` of `IArray` and `Stream`).
2. For a symbol displaced by sharing, DD items 44 and 45 apply in part. Reading: translations that look for one of its constants in the text as written do not find it, and other input forms of that constant are not displaced with it. Printing: Isabelle's print rules and print translations see the constant, except in the three cases listed in 2.8.
3. Constants that give a symbol different precedences or associativity (decided by the owner, section 1): the one that came first is in force for all. Text written for the other can fail to parse or read as another well-typed term with no message at the text: `f $ n ^ 2` with `f :: 'a fps` reads as `fps_nth f n ^ 2` where stock reads `fps_nth f (n ^ 2)`, once `vec_nth`'s `infixl "$" 90` is in force over `fps_nth`'s `infixl "$" 75`.
   The only signal is the warning at the declaration or on the `theory` line, and the order of the imports decides which library's text is affected.
   The same holds for one constant that a user's theory declares on a symbol of HOL, and HOL's ASCII input forms are such symbols (`|`, `&`, `~`, `-->`, `~=`, `:`, `~:`, `Int`, `Un`, `o`, `<=`): `notation par (infixl "|" 70)` over `Main` is then read at `infixr 30`.
   Ways out in the user's own theory: parentheses; and `declare [[notation_precedence …]]`, which sets the precedence of the symbol for all its constants (2.3).
4. Local-only notation of a constant that is not on the symbol is not taken; beside it, an occurrence whose types do not decide reads as the local one, with Isabelle's warning. A local declaration of a constant that is on the symbol has its precedence ignored without a message. A local removal has no effect on the reading of a displaced symbol (2.6).
   A `notation` of a global constant, and the attribute `notation_precedence`, in the body of a class act on the theory at once; in the body of a locale they act when the locale is interpreted at theory level (accepted by the owner, section 1).
5. A symbol once displaced stays displaced in the theory and its descendants, also when removals leave it one constant; it then pays what 2.2 lists. Removing the last one frees it (2.4).
   Putting the stock production back for one remaining constant is possible and not built: it needs one more general function in Pure and, for an indexed constant, its translation rules again.
6. A symbol with a production of a reserved constant or of a syntax constant does not become overloaded by sharing. Where such a production comes after the displacement, it stands beside the symbol's own, with Isabelle's ambiguity; so the order of the declarations matters (2.3).
7. Time: per declaration a table update, and a pass over the grammar where a declaration displaces a symbol or joins a displaced one (the pass removes a section that was declared apart); per stored constant declaration of a local grammar one lookup at each build; at the beginning of a theory nothing with one complete parent, otherwise a join and the pass that the step made before; per printed original constant two queries of the print tables.
   Measured on cslh19 (one thread, CPU without GC, the least of 8 rounds; the machine was not quiet), step 1 against the same commits without it:
   - reading is unchanged (HOL text without displaced symbols 675 µs per statement against 681 µs, both 1.05 of `Main`);
   - the beginning of a theory with one parent costs nothing (no pass); with a parent that never had the feature 87.3 ms against 83.2 ms; where 100 symbols become shared at the merge 82 ms against 102 ms, since their productions do not enter the grammar;
   - a `notation` line: the first constant of a symbol 172 µs against 147 µs; a line that displaces a symbol 586 µs, and the next parse then builds the whole grammar anew, about 55 ms on a theory above `Main`, once for each displacing declaration that a parse follows (Isabelle's `no_notation` costs the same, 78 ms measured); a line that joins a displaced symbol 364 µs and no rebuild;
   - one build of a local grammar with 100 stored declarations 1.8 ms against 1.0 ms;
   - printing of symbols that a concept displaced is unchanged; text with a symbol displaced by sharing prints at about twice the time of `Main` (lists with `#` shared: 29.8 µs against 15.7 µs per statement).
8. The option, turned off at theory level, stays off in importing theories until turned on; between conflicting values of unrelated parents the first import's holds, as for every configuration option.

## 9. Not verified

Step 1 is built and its tests pass (all test sessions of contrib/concept, on cslh19). What is left unverified:
- The routes `fun`, `inductive`, `datatype`, record fields, class parameters and `axiomatization`: they pass `Sign.syntax` by the code (I 1.2), and no test runs them.
- The typing markup of a constant printed by its name under PIDE: no test.
- The timing was taken on a machine that was not quiet; identical stock work differed by up to 5 per cent between two processes.
- Step 2: nothing of it is built; 3.1 and 3.2 are a design in outline.
