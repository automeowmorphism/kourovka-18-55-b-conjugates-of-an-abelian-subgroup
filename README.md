# Locally finite groups of prime exponent covered by the conjugates of an abelian subgroup

[Hexagon publication](https://hexagonmath.org/2701.00958) · [Paper](paper.pdf) · [Lean statement](ConjugatesOfAbelianChallenge.lean) · [Lean proof](ConjugatesOfAbelian.lean)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Question** (G. Cutolo, [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.55): "a) Can a locally finite p-group G of finite exponent be the union of conjugates of an abelian proper subgroup? b) Can this happen when G is of exponent p?"

**Answer to b):** No. This is the theorem `Kourovka.«18.55».not_kourovka_18_55_ii`. The Lean proof assumes a published theorem of Zel'manov (1993): for each prime p, the locally finite groups of exponent p satisfy a common law of a certain form. We do not know the answer to a) when the exponent is pᵉ with e > 1.

## Details

- **Terms:** a group is locally finite if all its finitely generated subgroups are finite. It has exponent p if xᵖ = 1 for all x and it is not trivial.
- **Also answered:** Question 2 of [Cutolo, Smith and Wiegold](https://doi.org/10.1016/j.jalgebra.2005.02.024) (2005). A locally finite p-group that is the union of the conjugates of an elementary abelian subgroup H is equal to H.
- **Known before:** Cutolo, Smith and Wiegold showed that some locally finite p-groups of unbounded exponent are the union of the conjugates of an abelian proper subgroup. It follows from their Lemma 6 that no soluble group is such a union. The paper has the full credits.
- **New, as far as we know:** the answer to b) and to Question 2. We searched arXiv, Hexagon, Zenodo, GitHub, Semantic Scholar and the web, but not MathSciNet or Google Scholar.
- **Zel'manov's theorem:** E. I. Zel'manov, *On additional laws in the Burnside problem on periodic groups*, Internat. J. Algebra Comput. 3 (1993), 583–600. M. Vaughan-Lee and Zel'manov restate it in [*Bounds in the restricted Burnside problem*](https://doi.org/10.1017/S144678870000121X) (1999), Section 2. We use one direction only.
- **Proved in Lean without Zel'manov's theorem:** if a group G satisfies xᵖ = 1 for all x and one of Zel'manov's laws, then every abelian subgroup whose conjugates cover G is equal to G.
- **Written by:** Claude Opus 5.6 wrote the Lean proof and the paper. GPT-6.3 Astra first proved two of the lemmas, and audited the statement and the match between paper and Lean proof. The Lean statement follows an open [pull request](https://github.com/google-deepmind/formal-conjectures/pull/12003) to Formal Conjectures. Not peer reviewed.

## Checking the Lean proof

[`ConjugatesOfAbelianChallenge.lean`](ConjugatesOfAbelianChallenge.lean) holds only the statements and the definitions they use, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
