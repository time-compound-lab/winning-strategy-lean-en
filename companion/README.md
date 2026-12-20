# Code Companion

This is all the code that proves the theorems of *Is There a Winning Strategy?* in Lean, all the way to the end, along with a guide to reading it. **The book holds together without these pages.** They are for readers who want to check things in code to the very end.

- **Each chapter stands on its own.** You can start with any chapter. If the first line of a piece of code is `import Mathlib`, paste it into an empty window; if it starts with `-- continued`, paste it below the previous code. Paste from top to bottom, and everything goes through to the end of that chapter.
- **Section numbers continue the book.** For example, Section 1.4 here continues Section 1.3 of Chapter 1 of the book. A number that isn't on these pages, such as “Section 1.1,” points to a section of the book. Chapters 12 through 15 are covered by one continuous run, D.1 through D.12.
- **“The main text” means the main text of the book.**
- **You don't need to read it all at once.** At first, read only the `theorem` lines (the statements), and read the proofs only for the ones you are curious about.

**If you're new, start here.** If Lean is new to you, we recommend these three. In each one, a proof you read in the book is copied straight into a few lines of code.

| Section | What you'll see |
| --- | --- |
| [The take-away game](ch00.md) | Where the Introduction's “make it 4 together” becomes three lines |
| [Section 1.5 of Chapter 1](ch01.md) | “Once the holes are chosen, the proof is one line”: that one line |
| [Section 10.8 of Chapter 10](ch10.md) | Strategy stealing. Where “I make the first move myself” becomes the last line |

| Page | Contents | Code-only file |
| --- | --- | --- |
| [Introduction](ch00.md) | The take-away game | `WinningStrategy/Ch00.lean` |
| [Chapter 1](ch01.md) | The pigeonhole principle | `WinningStrategy/Ch01.lean` |
| [Chapter 2](ch02.md) | Six people at a party | `WinningStrategy/Ch02.lean` |
| [Chapter 3](ch03.md) | The mutilated chessboard | `WinningStrategy/Ch03.lean` |
| [Chapter 4](ch04.md) | The 15 puzzle | `WinningStrategy/Ch04.lean` |
| [Chapter 5](ch05.md) | Drawing a figure in one stroke | `WinningStrategy/Ch05.lean` |
| [Chapter 6](ch06.md) | The Tower of Hanoi | `WinningStrategy/Ch06.lean` |
| [Chapter 7](ch07.md) | Winning and losing in the take-away game | `WinningStrategy/Ch07.lean` |
| [Chapter 8](ch08.md) | Quantifiers and games | `WinningStrategy/Ch08.lean` |
| [Chapter 9](ch09.md) | Nim | `WinningStrategy/Ch09.lean` |
| [Chapter 10](ch10.md) | Zermelo's theorem and Chomp | `WinningStrategy/Ch10.lean` |
| [Chapter 11](ch11.md) | Adding games | `WinningStrategy/Ch11.lean` |
| [Chapters 12–15](ch12-15.md) | Comparing games, and numbers | `WinningStrategy/Ch12.lean`, `WinningStrategy/Ch13.lean` |
| [Table of tactics and names](tactics.md) | Tactics not in Appendix A of the book, and the names we gave in Lean | |
