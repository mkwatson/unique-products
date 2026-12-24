# Unique products in virtually abelian and metabelian groups

A group has unique products if, for any two finite nonempty subsets $X,Y$, some element of $XY$ has exactly one expression $xy$ with $x\in X$ and $y\in Y$.

We prove that if $G$ has an abelian subgroup of finite index or $[G,G]$ is abelian, then
$$
\text{unique products}\iff\text{diffuse}\iff\text{left-orderable}\iff\text{locally indicable}.
$$
In particular, unique products force every nontrivial finitely generated subgroup to map onto $\mathbb Z$. We impose no finite generation or torsion hypothesis on $G$. This answers [Kionke and Raimbault's Question 1](https://content.ems.press/assets/public/full-texts/serials/dm/21/8965479/online/10.4171-dm-548.pdf#page=6) negatively for crystallographic groups. The general case remains open here.

The [paper](PAPER.pdf) gives a finite test. Starting with $G_0=G$, put
$$
G_{i+1}=\ker\left(G_i\longrightarrow (G_i)_{\rm ab}/\operatorname{Tor}((G_i)_{\rm ab})\right).
$$
If $G$ maps to a finite group of order $q$ with abelian kernel, it has unique products exactly when $G_{1+\lfloor\log_2 q\rfloor}=1$. For Bieberbach groups one can take the holonomy group.

The witness bounds control $|X|$ alone. For CARAT min.88.1.1.15 we obtain $|X|\le32$. Lean checks the affine model, its generators and torsion-freeness. The identification, the absence of a Promislow subgroup and the census in §10 come from Gąsior, Lutowski and Szczepański. We neither reran GAP nor formalized the census. The application to Dietzel's question uses the external theorem of Bachiller, Cedó and Vendramin.

## Verification

With Lean and Mathlib 4.35.0, run

```sh
lake exe cache get
lake build
lake env leanchecker -v Order Solution
```

[Solution](Solution.lean) proves the five comparison statements without importing `Challenge.lean`, which contains the five intentional placeholders. The proof library has no holes. See the [formalization record](formalization.yaml) for the correspondence with the paper.

## Credits and license

Mark Watson directed the work. OpenAI Codex developed the argument and Lean proofs, with Anthropic Claude coordinating.

The original material is available under the [MIT license](LICENSE).
