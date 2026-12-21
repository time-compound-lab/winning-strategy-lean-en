# Code for *Is There a Winning Strategy?*

Puzzles, Combinatorial Game Theory, and Surreal Numbers in Lean 4

All the code from *Is There a Winning Strategy?* by Cole Ducade (Time & Compound Lab).

## Get the code

- Click the green **Code** button, then **Download ZIP**.
- Or with git: `git clone https://github.com/time-compound-lab/winning-strategy-lean-en.git`

## Run it

Requirements: Lean 4 (install with elan; the version, 4.34.1, is set by lean-toolchain) and Mathlib v4.34.1 (fetched by lake exe cache get below). Appendix B shows how to install them.

Example:

```
lake exe cache get
lake build
```

## Layout

**Play in your browser**: [Nim against the computer](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Ftime-compound-lab%2Fwinning-strategy-lean-en%2Fmain%2Fweb%2Fnim.lean) and [check a hand of cards](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2Ftime-compound-lab%2Fwinning-strategy-lean-en%2Fmain%2Fweb%2Fcards.lean) (edit only the `[ ]` on the last line; the answer can take about a minute to appear). **To print**: [the game cards](print/cards.pdf) and [the Chomp board](print/chomp.pdf). Up to Chapter 11, each chapter of the book is one file: `WinningStrategy/Ch01.lean` is Chapter 1, `WinningStrategy/Ch11.lean` is Chapter 11 (`Ch00.lean` is the Introduction). `companion` is the Code Companion: the long proofs that the book does not print, chapter by chapter, with notes on how to read them ([start here](companion/README.md)). The chapter files in `WinningStrategy/` hold the same code in the same order. The short code in the book is `WinningStrategy/InText.lean`. The code for Chapters 12–15 is in `Ch12.lean` and its continuation `Ch13.lean`. If `lake build` succeeds, Lean has accepted the code of every chapter. To check one chapter, type `lake build WinningStrategy.Ch05`.

## License

MIT. Copy it, change it, use it.
