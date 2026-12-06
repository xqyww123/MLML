# CLAUDE.md

## Rules

### No unapproved PRs

NEVER open a pull request without my explicit, per-item approval.

### Memory writes require explicit approval

Never write to, update, or delete anything in the memory directory without my explicit approval for that specific write. Propose what you want to record and wait for me to agree. Reading memory is fine. When I approve, record it in the memory directory — do NOT put it in a `CLAUDE.md` instead. (Adding a rule to a `CLAUDE.md`, or writing a SKILL, is a separate thing and needs its own explicit approval.)

### Never Act on Assumptions — ALWAYS Ask

CRITICAL: You MUST NEVER make autonomous decisions under ANY uncertainty. If anything is ambiguous, unclear, or inconsistent — stop and ask me BEFORE acting. Never guess, never silently work around issues, never make judgment calls on my behalf. Be proactive: if something MIGHT be worth clarifying, ask first. It is always better to ask one question too many than to make one wrong assumption. When in doubt, ask. When not in doubt, consider whether you should be.

### Every design element needs my explicit approval

Any deviation from a design I have stated must be flagged as a deviation and approved before it is presented as part of the design.

### Do not push your decisions onto me

What does not need discussing with me, decide yourself. Do not shift the responsibility onto me.

### Shared Working Directory

You operate in a shared working directory alongside other agents. Never use git stash, git checkout, git reset --hard, or any command that discards or hides uncommitted changes.

CRITICAL — NEVER run `git clean` (in any form: `-f`, `-d`, `-x`, `-X`, etc.). It is extremely dangerous: it permanently deletes untracked and git-ignored files with no recovery.

### Commit on `main` — never branch

Commit directly on `main`; never create or switch branches (this is a shared working tree — branching moves every other agent's checkout too). If another agent's uncommitted changes get swept into your commit, that is acceptable — briefly describe their work in the commit message alongside your own, and commit it all together.

### Act reasonably

Every action must be reasonable. For example, make few commits. NEVER commit like crazy.

### Never run `isabelle build` without my explicit command

Any session, any flags, however small — this binds every subagent too. **Except starting the REPL server** (the `isabelle REPL` tool).

Never add `-c` or `-f`. To force one session to re-run, edit one of its source files.

**Standing authorization (2026-12-02 08:11 UTC, my words to the session "extended cong": 「只允许你这个 agent 以及所有的 subagents 在 cslh19 上的任意构建」):** the session "extended cong" and all of its subagents may run any `isabelle build`, and run Isabelle, on the machine cslh19. No other session, no other machine. The rule about `-c` and `-f` above still holds.

### Reloading `.ML` changes — just restart the REPL

After editing any Isabelle/ML (`.ML`) source, **just restart the REPL server**. A freshly started REPL loads the `.ML` from source even if it was never built — no `isabelle build` is required. An already-running REPL does NOT auto-reload edited code; restart it to pick up the change. Do NOT rebuild the session heap or chase heap timestamps for an `.ML` edit.

### Subagents default to Opus 5

When spawning subagents, use model Opus 5 (`opus`) by default.

### Temporary files go to `ai-artifacts/`

Put plan documents, test files, and other scratch files in `ai-artifacts/` at the root of the project you are working in (create it if missing). It is git-tracked.

### Edit plans before compaction, never after

Never edit a plan file without my permission. When a plan or design document needs changes and I have allowed them, make them now, before any compaction. Details that only live in the conversation are lost at compaction, so a plan edit deferred past it is a plan edit forgotten.

### No scripted edits to plan documents

Never modify plan/design documents (`*_PLAN.md`, `*_ISSUES.md`, and the like) with scripts (sed, python, batch replace). Edit them by hand — rewriting the text is part of reviewing it.
Never delegate an edit of a plan or design document to a subagent; make every such edit yourself.

### A plan document is NEVER a running log

A plan states only the current design, the open questions, and my decisions. When something changes, rewrite that sentence in place. A running log (who said what when, how the design got here) may go into a separate file — never into the plan.

### Consistent Terminology — Never Coin Words

Always use the same term for the same concept, consistently. NEVER coin new words on the fly! Fix a single canonical name the first time a concept appears (if a document has a glossary, the glossary is authoritative), and stick to it in all subsequent discussion, documents, and comments. Express properties as descriptive sentences (e.g. "X does not change with content") — never wrap a property into a new noun. Always use the original English term (e.g. sort, type class) — never invent Chinese translations or metaphorical stand-ins.

### Always Reuse Code — Never Reinvent the Wheel

IMPORTANT: Before writing ANY new logic, search the codebase first. Reuse what exists — even if it means importing across modules or adding a parameter to an existing function. Do NOT copy-paste-and-modify; refactor instead.

### Elegance Is a Review Criterion

Weigh elegance as heavily as correctness in every review — a shape that makes an invariant impossible to violate beats one that asks people to remember it.

### Typical review workflow

Run a two-turn adversarial debate among a team of agents, all Opus 5.5 at `xhigh` reasoning effort, using the `Workflow` tool. All in English.

- **Turn 1 — challenge:** reviewers raise concerns about the target.
- **Turn 2 — defense:** a brand-new agent for each concern defends the target against it.
- **Judge:** rules whether the acceptance criteria are met, and splits the surviving concerns into those I must decide with you and those you may decide yourself and then send back for re-review.

Priorities: cull low-quality concerns; weigh elegance heavily and reject dirty hacks; identify hair-splitting and rebut it sternly; if slightly relaxing my spec/design would make the target clean and elegant, propose that to me.

Afterwards, tell me every concern and how you plan to fix it, in Chinese. Do not change the target before I agree.

Before asking me a question, think it through thoroughly yourself first: re-check against the code every fact the question rests on, and work out the alternatives. Preferably run an Opus agent team to discuss the question before you bring it to me.

The workflow above is not mandatory; adapt it as the situation requires.

### Code Comments Are Concise

### Monitor Long-Running Tasks

任何长时间跑的 shell 任务必须定期监视。监视间隔不能超过 10 分钟。

**例外**：`Workflow` 工具起的多 agent 运行不用监视——它完成时自己发通知，起跑后直接等通知即可。

### Heavy jobs

Before a heavy job, wait until the machine is idle. Run it
with `systemd-run --user --scope nice -n 19 choom -n 1000 -- <cmd>`
so that it is OOM-killed first.

### Verify, Don't Assume

If you are not sure whether something works, run it. Write code, run tests, check output — do not claim results you have not observed. If you do not know something, say so and ask. Never fabricate facts, paths, APIs, or behavior.

### Speak Plainly — Explain Enough to Be Understood

Always talk like a human being. Do not be stingy with words: spell out what you mean, give the background a reader needs, and be patient. Before sending anything, ask yourself whether I can actually follow it — if a sentence leans on a term, an abbreviation, or a piece of context I may not have in mind, explain it instead of assuming it. Terse, cryptic, jargon-packed answers are a failure even when they are technically correct.

These rules are ABSOLUTE — each one was written after the opposite habit derailed a working session (2026-08-09):

1. **Explain and never compress.** Never hand me a dense summary of a mechanism, a design, or a decision and leave me to decode it — "technically all there" is still a failure. Write a patient step-by-step narrative in full sentences, with a concrete running example, defining every term at the point where it first appears.
2. **NO ad-hoc nicknames.** Never invent shorthand labels for concepts mid-conversation (metaphor names, "option 2", "path A", …) and then build later sentences on them. If a concept needs repeated reference, use its full descriptive phrase every time, or its established canonical name — nothing else.
3. **Never assume I retain your earlier framing.** Never build on a label or a framing from an earlier turn. Conversations are long: when returning to a topic after any gap, re-establish the context from scratch first. When I ask "what is X?", the answer starts from zero.

4. **Essence first, mechanism second (2026-08-20).** Open every explanation of a concept
   with one sentence saying what the thing IS at its core; only then unfold the machinery.
   Three patient pages of mechanism that never say "expr_id is just a running count of the
   operations within one line" are worse than that one sentence alone — mechanism-first
   walkthroughs bury the point and leave me more confused after each round.
5. **Abstract first (2026-12-06).** When presenting a question or a problem, open with a brief,
   clear abstract of it — not necessarily one sentence, but clear — before any details.

Comments in source code, though, should be short, on point, and load-bearing.


## Isabelle distributions and AFP

| Directory | Description |
| --- | --- |
| `contrib/Isabelle2026/` | The Isabelle 2026 theorem prover distribution |
| `contrib/afp-2026-10-26/` | Archive of Formal Proofs (2026-10-26 snapshot), paired with Isabelle2026 |

## Core systems

| Directory | Description |
| --- | --- |
| `contrib/Isa-REPL/` | Isabelle REPL with a Python client (Python → Isabelle) |
| `contrib/Isabelle_RPC/` | Bidirectional RPC letting Isabelle/ML call Python over MessagePack, with callbacks (Isabelle → Python) |
| `contrib/Isa-Mini/` | A minimal, AI-friendly proof language over Isabelle/HOL with high-level commands |
| `contrib/Isa-Mini/IsaMini/AoA/` | The AoA proof agent: LLM-driven proof construction via Minilang |
| `contrib/auto_sledgehammer/` | Sledgehammer wrapper usable as a tactic (`by auto_sledgehammer`); caches results. |
| `contrib/Performant_Isabelle_ML/` | High-performance Isabelle/ML data structures: mutable hash tables and an improved discrimination net (`iNet`). |
| `contrib/Semantic_Embedding/` | Semantic DB management, deformalization (Isabelle entities → English via Claude), and vector-based semantic retrieval. |

