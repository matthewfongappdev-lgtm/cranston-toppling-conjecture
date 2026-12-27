# Equal toppling numbers force a tree: a proof of Cranston's conjecture

Note: [PDF](paper/Fong-Cranston-toppling.pdf), [LaTeX source](paper/Fong-Cranston-toppling.tex). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026. No human referee has checked the result.

**Source.** D. B. West, *Games built on chip-firing*, [dwest.web.illinois.edu/regs/gamechip.html](https://dwest.web.illinois.edu/regs/gamechip.html), Question 3 (Cranston's conjecture).

`P105.main_theorem`: for every finite connected simple graph G, if the optimal toppling-game lengths with Max starting and with Min starting are equal, then G is a tree. This is Cranston's conjecture. The file also proves the stronger `toppling_parity`: on every connected graph with a cycle, the Max-start length is even and the Min-start length is odd, so optimal play always ends on a move of Min.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P105.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P105.main_theorem` use only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/cranston-toppling-conjecture
cd cranston-toppling-conjecture
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
