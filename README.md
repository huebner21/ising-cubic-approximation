# Intervals of Ising critical couplings near the cubic lattice

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527)

[Read the paper](Paper/main.pdf) · [LaTeX source](Paper/main.tex) · [Lean companion](Lean/README.md) · [Checks](Checks)

Can the exact frequencies of all graph neighbourhoods up to a finite radius determine the magnetic phase? We count the fraction of sites in a finite fundamental domain with each pattern of nearby sites and bonds in the infinite graph. All bonds have the same strength and every site has six neighbours in the three-dimensional construction. Two such systems can have identical local data and opposite phases at the same coupling, even when both transitions lie close to that of the simple-cubic lattice.

- Theorem 1 and Table 1 locate a whole interval of critical couplings near the lattice threshold in each dimension from two upwards.
- Theorem 2 quantifies how much freedom survives after fixing the neighbourhood distribution at a chosen radius. The graphs compared may change with the radius.
- Theorem 5 controls the loss of spin correlation under bond deletion using the losses along a path.
- Section 10.1 identifies each three-dimensional left endpoint using an explicit integer polynomial. These transcendental critical couplings converge to the cubic value, as do rational critical couplings in the same intervals. A closed form and the arithmetic nature of the lattice limit remain open.

Sections 9.1 and 9.2 prove the two approximation theorems. Lemma 4 specializes Proposition 2 of K. Hübner, [*Prescribing the Ising critical coupling on Cayley graphs*](https://hexagonmath.org/2612.11626v1), Hexagon 2612.11626v1, §5.3. The second proof uses its quantitative overlap estimate.

## Reproduction

Run pdfLaTeX three times on `main.tex` from the Paper directory with newpx and TikZ installed. The [Lean guide](Lean/README.md) identifies the mathematical inputs of each module and gives build and replay commands. Neither main theorem has been formalized in full.

With Python 3.9 or later and assertions enabled, run the following from the repository root.

~~~sh
python3 Checks/finite.py
python3 Checks/controls.py
~~~

Both scripts use only the standard library. The recorded outputs are in Checks. The tests on small systems supplement the proofs.

The manuscript includes a disclosure of extensive use of OpenAI Codex. See [licensing](LICENSE.md) and [credits](NOTICE.md).
