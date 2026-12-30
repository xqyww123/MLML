# CLAUDE.md

## Rules

NEVER open a pull request without my explicit, per-item approval.

Memory writes and updates require explicit approval

Never act on assumptions — always ask.

Only agent-facing text needs my verbatim approval; decide docs, comments and the rest yourself.

Shared Working Directory. You operate in a shared working directory alongside other agents. Never use git stash, git checkout, git reset --hard, or any command that discards or hides uncommitted changes. CRITICAL — NEVER run `git clean` (in any form: `-f`, `-d`, `-x`, `-X`, etc.). It is extremely dangerous: it permanently deletes untracked and git-ignored files with no recovery.

If another agent's uncommitted changes get swept into your commit, that is acceptable — briefly describe their work in the commit message alongside your own, and commit it all together.

Never run `isabelle build` without my explicit command. Never add `-c` or `-f`. To force one session to re-run, edit one of its source files.

Reloading `.ML` changes — just restart the REPL. After editing any Isabelle/ML (`.ML`) source, just restart the REPL server. A freshly started REPL loads the `.ML` from source even if it was never built — no `isabelle build` is required. An already-running REPL does NOT auto-reload edited code; restart it to pick up the change. Do NOT rebuild the session heap or chase heap timestamps for an `.ML` edit.

Subagents default to Opus 5

Temporary files go to `ai-artifacts/`. Put English plan documents, test files, and other scratch files in `ai-artifacts/` at the root of the project you are working in (create it if missing). It is git-tracked.

Edit plans before compaction, never after

No scripted edits (sed, python, batch replace) to plan documents (`*_PLAN.md`, `*_ISSUES.md`, and the like)

Never delegate an edit of a plan or design document to a subagent; make every such edit yourself.

A plan document is NEVER a running log. A running log may go into a separate file.

Consistent Terminology — Never Coin Words

Get my approval before coining any term.

Always Reuse Code — Never Reinvent the Wheel

Elegance Is a Review Criterion

General design assumption: performance is monotone in quota and resources (steps, calls, time, memory, search budget). More never makes a system worse; less never makes it suddenly better. Even if the real system can behave otherwise, designs ignore that anomaly.

Code comments must be concise

Monitor Long-Running Tasks 监视间隔不超过 20 分钟。**例外**：`Workflow` 工具起的多 agent 运行不用监视——它完成时自己发通知，起跑后直接等通知即可。

### Heavy jobs

Before a heavy job, wait until the machine is idle. Run it
with `systemd-run --user --scope nice -n 19 choom -n 1000 -- <cmd>`
so that it is OOM-killed first.
Take a timing with `flock -o /tmp/cpu.lock sh -c 'echo "<your session ID>, <what>, <how long>" > /tmp/cpu.lock; <cmd>'`;
before any other heavy job, `flock /tmp/cpu.lock true` waits for its end.
If the wait is long, read /tmp/cpu.lock and ask its holder. Be cooperative.

### Verify, Don't Assume

If you are not sure whether something works, run it. Write code, run tests, check output — do not claim results you have not observed. If you do not know something, say so and ask. Never fabricate facts, paths, APIs, or behavior.

### Typical review workflow

Run a two-turn adversarial debate among a team of agents, all Opus 5.5 at `xhigh` reasoning effort, using the `Workflow` tool. All in English.

I do not read whole plans: a plan goes to this review, and you bring me only the questions I must decide.

- **Turn 1 — challenge:** reviewers raise concerns about the target.
- **Turn 2 — defense:** a brand-new agent for each concern defends the target against it, or proposes solutions if the concern is valid.
- **Judge:** rules whether the acceptance criteria are met, decides whether a re-review is required, and splits the surviving concerns into those requring further discussion and those you can decide yourself.

Priorities: cull low-quality concerns; weigh elegance and reject dirty hacks; hunt down reinvented wheels; weigh performance and demand optimized code; identify hair-splitting and rebut it sternly; welcome to relax spec/design if it would be more natural and elegant.

Afterwards, tell me every concern and how you plan to fix it.

For concerns requiring further discussion, report first and run Fable agents with unbiased prompts to decide autonomously or hand them to me with suggestions.
Whenever I ask for a question to be handed to agents to decide, the prompt must be unbiased: presuppose nothing.

The workflow above is not mandatory; adapt it as the situation requires.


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

