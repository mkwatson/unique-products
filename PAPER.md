# Unique products in virtually abelian and metabelian groups

Mark Watson

**Abstract.** Let $G$ be virtually abelian or metabelian. We prove that $G$ has unique products if and only if every nontrivial finitely generated subgroup maps onto $\mathbb Z$. This answers the crystallographic case of a question of Kionke and Raimbault. The proof constructs two finite sets by matching rows and columns in a table over a finite quotient. A ball in the translation lattice turns inequalities between entries into equalities of products. We give a test with a logarithmic bound in the order of the holonomy group, a two-generator bound and a five-dimensional example without a Promislow subgroup.

## 1. The classification

A group $G$ has **unique products** (UP) if, whenever $X,Y\subseteq G$ are finite and nonempty, some $g\in XY$ has exactly one expression $g=xy$ with $(x,y)\in X\times Y$. We call $(X,Y)$ a *witness* to failure of UP if every element of $XY$ has at least two such expressions.

An element $x$ of a finite set $A$ is *extreme* if $xg,xg^{-1}\in A$ implies $g=1$. We call $G$ *diffuse* if every finite set with at least two elements has two distinct extreme points. Inversion of $A$ exchanges this convention with the one using left neighbours. A *left order* is a strict total order invariant under left multiplication. A group is *locally indicable* if each nontrivial finitely generated subgroup maps onto $\mathbb Z$. Equivalently, each such subgroup has infinite abelianization, by the structure theorem for finitely generated abelian groups.

**Theorem 1.** Suppose that $G$ has an abelian subgroup of finite index or that $[G,G]$ is abelian. The following conditions are equivalent.

1. $G$ has unique products.
2. $G$ is diffuse.
3. $G$ admits a left order.
4. $G$ is locally indicable.

There is no finite generation or torsion hypothesis on $G$. The new implication is (1) to (4). Kionke and Raimbault [KR, §2.2, Question 1, p. 878] ask whether a group with unique products can fail to be diffuse. They single out crystallographic groups among the cases of interest. Theorem 1 gives a negative answer in that class. Our argument leaves the unrestricted question open.

The other implications have a long history. Burns and Hale [BH] give (4) to (3), and Bowditch [B, Proposition 1.1] deduces the stronger two unique products property from diffuseness. Both classes in Theorem 1 are amenable. In that setting Witte Morris [M, Theorem B] and Linnell and Witte Morris [LM, Theorem 1.1, Proposition 6.2 and Theorem 6.4] already give the equivalence of (2), (3) and (4). See also [KR, Theorem 3.3] for virtually abelian groups.

<!-- page -->

## 2. The obstruction in a finite extension

Let $\pi:G\to H$ be onto, with $|H|=q$, and write the kernel additively as $L$. Assume for now that $L$ is abelian. Write $\tau:L\to G$ for the inclusion. Choose a section $\rho:H\to G$ and set

$$
g=\rho(\pi g)\tau(z(g)),\qquad
w(g,s)=z(g\rho(s)),\qquad
T_s v=w(\tau(v),s).
$$

Thus $\tau(T_s v)=\rho(s)^{-1}\tau(v)\rho(s)$. Since $L$ is abelian the action is independent of the section and $T_{ds}=T_s T_d$. Keeping the translation on the right gives

$$
\begin{aligned}
 z(gh)&=w(g,\pi h)+z(h),\\
 w(gh,s)&=w(g,(\pi h)s)+w(h,s).
\end{aligned}\tag{1}
$$

Indeed, expand $h$, or $h\rho(s)$, in the chosen section and use $z(g\tau(v))=z(g)+v$. The second identity shows that $V(g)=\sum_{s\in H} w(g,s)$ is a homomorphism into $L$, since left multiplication by $\pi h$ permutes $H$. This is transfer in these coordinates. In particular,

$$
 V(\tau(v))=\sum_{s\in H} T_s v .
$$

If $L$ is torsion-free, $V$ vanishes on all elements whose image in $G_{\rm ab}$ has finite order.

**Theorem 2.** Suppose $L=\mathbb Z^r$ with $r>0$, and let $n>0$ satisfy $h^n=1$ for every $h\in H$. If $\sum_s T_s v=0$ for all $v\in L$, there is a witness $(X,Y)$ with $|X|\le qn^r$.

The theorem bounds just one factor. Sections 3 to 6 give the construction. We first explain why even a qualitative version suffices for the classification.

**Lemma 3.** Suppose $L$ is abelian and $G$ is torsion-free. If a nontrivial finitely generated subgroup $K$ maps onto $H$ and has torsion image in $G_{\rm ab}$, then $K$ fails UP.

*Proof.* The subgroup $K\cap L$ has finite index in $K$, so it is finitely generated free abelian. It has positive rank, since otherwise $K$ would be finite. Choose the representatives $\rho(s)$ in $K$. The conjugate sum on $K\cap L$ is the restriction of the sum on $L$. Its image under the inclusion in $L$ vanishes by transfer in $G$. Apply Theorem 2 to $K$. $\square$

It matters here that the transfer is computed in $G$. The abelianization of a subgroup may be infinite even when the ambient abelianization is finite. We will use Lemma 3 again when we pass to the kernel of the maximal torsion-free abelian quotient.

The rest of the construction separates two tasks. In each fixed direction we find either a duplicate product or another product farther out in that direction. We then choose a finite set of translations large enough to correct the difference in the second case. Keeping the two right factors in distinct cosets prevents that correction from identifying them.

<!-- page -->

## 3. A table of translations

We now take $L=\mathbb Z^r$. Call $\pi(g)$ the *colour* of $g$. We build a list of left factors $A(h,i)$, with $\pi A(h,i)=h$, indexed by $h\in H$ and a finite nonempty set $I$. Repetitions are allowed. For output colour $k$ and right colour $s$ the table entry is

$$
 W(k,s,i)=w(A(ks^{-1},i),s).
$$

If $y=\rho(s)\tau(u)$, the corresponding product has colour $k$ and coordinate $W(k,s,i)+u$, by (1). For each fixed column the map $k\mapsto ks^{-1}$ is bijective. Thus a single column describes multiplication of the whole list by a right factor of that colour.

Fix $0\ne p\in\mathbb Z^r$, and put $b=\|p\|_\infty$ and $\lambda(v)=p\cdot v$. We say that $A$ and a finite nonempty right set $B$ satisfy the *comparison* for $p$ if for each $x$ in the list and $y\in B$ there are $x'$ in the list and $y'\in B$ such that

$$
\begin{gathered}
 \pi(x'y')=\pi(xy),\qquad \pi(y')\ne\pi(y),\\
 x'y'=xy \quad\text{or}\quad
 \lambda(z(x'y'))\ge\lambda(z(xy))+b .
\end{gathered}\tag{2}
$$

The equality clause requires the full vector. A tie in one linear functional would be insufficient.

Fix a row $a$. For each $s$ take every bijection $\sigma:H\setminus\{a\}\to H\setminus\{s\}$ and each choice of indices $i_h\in I$. Put into $B_a$ the element

$$
 \rho(s)\tau\left(\sum_{h\ne a} W(h,\sigma(h),i_h)\right).
 \tag{3}
$$

Think of this sum as a term in the expansion of a minor, with addition in place of multiplication and no signs. The set $B_a$ contains every colour.

**Lemma 4 (exchange).** Suppose $a\ne c$ and there is a vector $u$ with the following property in every column. An entry $v$ of row $a$ and an entry $v+u$ of row $c$ are called partners. An entry may have several partners. Each entry in either row without a partner can be replaced in its own cell by one with $\lambda$ larger by at least $b$. Then $A,B_a$ satisfy (2).

*Proof.* Choose a representation (3) of the right factor. A product of colour $k$ adds an entry of cell $(k,s)$ to this sum. If $k\ne a$, row $k$ occurs twice, in columns $s$ and $t=\sigma(k)$. Exchange which of these entries belongs to the sum. The missing column becomes $t$, and the product stays the same.

If $k=a$, take $t=\sigma(c)$. Replace any unpaired entry in $(a,s)$ or $(c,t)$ by a maximum in its cell. Such a maximum has a partner. The two entries now have partners. Write the entries as $v,w+u$. Exchange them for $w,v+u$ in $(a,t),(c,s)$ respectively. The sum is unchanged by this exchange. Any replacement made before it gained at least $b$. In both cases the new right colour is $t\ne s$. $\square$

<!-- page -->

## 4. Making two rows agree

The operation on the left list is simple. Given a finite nonempty list of prefixes $f_j$, replace $A$ by

$$
 A'(h,(j,i))=f_j A((\pi f_j)^{-1}h,i).
 \tag{4}
$$

Every comparison already obtained for $A,B$ survives for $A',B$. Indeed, use the same prefix on both products in (2). Their output colours agree, so (1) adds the same vector to both coordinates. This observation permits the successive use of elements of a nonabelian quotient.

Take $d\in H$, $x\in\pi^{-1}(d)$, $v\in L$ and a positive integer $n$ with $d^n=1$. Use the prefixes

$$
 f_j=x^j\tau(Nv),\qquad 0\le j<n.
$$

For each $a\in H$ write $F_a=T_a v-T_{da}v$. The object of this step is to obtain a comparison for all directions in which some $F_a$ is large.

**Lemma 5.** One integer $N\ge0$ suffices for all $a$ and all $p\ne0$ such that $2p\cdot F_a\ge\|p\|_\infty$. For each such pair the extended list satisfies (2) with the right set obtained by deleting row $a$ of its table.

*Proof.* Write $E_j(k,s,i;N)$ for the entry of the extended table at $(k,s)$ with index $(j,i)$. Two identities account for the choice of prefixes. For $0\le j<n-1$,

$$
 E_{j+1}(da,s,i;N)=E_j(a,s,i;N)+w(x,a).
 \tag{5}
$$

In fact $f_{j+1}=xf_j$, and $d^{-(j+1)}da=d^{-j}a$ selects the same old factor in (4). Apply (1) to multiplication by $x$. For every $j$ we also have

$$
 E_j(k,s,i;N)=E_j(k,s,i;0)+N T_{d^{-j}k}v .
 \tag{6}
$$

To see this, the product of the old factor with $\rho(s)$ has colour $d^{-j}k$. Inserting $\tau(Nv)$ just before it contributes the last term in (6). Prefixing by $x^j$ preserves this difference.

The inequality on $p$ forces $d\ne1$, hence $n\ge2$. Equation (5) pairs the two rows with translation $w(x,a)$ except possibly at $j=n-1$ in row $a$ and $j=0$ in row $da$. Replace those indices by $0$ and $1$, respectively, keeping $i$ and $s$ fixed. In both cases (6) changes the term involving $N$ from $NT_{da}v$ to $NT_av$, since $d^{-(n-1)}=d$.

Let $C$ bound the $\ell^1$ norms of all differences at $N=0$ involved in these replacements, over the finite table and all rows $a$. The gain is at least $Np\cdot F_a-Cb$. Take $N=2C+2$, rounding $C$ up to an integer. Lemma 4 applies. $\square$

<!-- page -->

## 5. From comparisons to equal products

**Proposition 6.** Let $(d_i,v_i)\in H\times L$ for $1\le i\le t$, with $d_i^n=1$. Suppose that

$$
 \max_{i,a} p\cdot F_{i,a}\ge\|p\|_\infty,\qquad
 F_{i,a}=T_a v_i-T_{d_i a}v_i
 \tag{7}
$$

for every $p\in\mathbb Z^r$. Then $G$ has a witness with $|X|\le qn^t$.

*Proof.* Start with the transversal $\rho(h)$, one entry per colour. Apply Lemma 5 once for each $i$. The resulting list has $qn^t$ entries. For each $\alpha=(i,a)$ retain the right set $B_\alpha$ from the step at which it was made. By (4) it works with the final list whenever $2p\cdot F_\alpha\ge b>0$. Let $X$ be the set underlying this list.

**Combining the right sets.** Let $C$ bound the $\ell^1$ distances between coordinates of all products from $X$ and $\bigcup_\alpha B_\alpha$. For an integer $M\ge2C+2$ put

$$
 D=\bigcup_\alpha B_\alpha\,\tau(MF_\alpha).
$$

We claim that $X,D$ satisfy (2) for every $p\ne0$. Consider $xy\tau(MF_\alpha)$ with $y\in B_\alpha$. If $2p\cdot F_\alpha\ge b$, translate the comparison for $B_\alpha$ on the right by $\tau(MF_\alpha)$. Both coordinates increase by the same vector.

Otherwise choose $\beta$ with $p\cdot F_\beta\ge b$. There are at least two colours since (7) rules out $H=1$. Choose $y'\in B_\beta$ of colour different from $\pi y$, then $x'\in X$ with $\pi(x'y')=\pi(xy)$. Both choices are possible since all colours occur. The gain in passing to $x'y'\tau(MF_\beta)$ is at least $Mb/2-Cb\ge b$. This proves the claim.

**Correcting a product.** Let $\Delta$ consist of the finitely many differences $z(xy)-z(x'y')$ with $x,x'\in X$ and $y,y'\in D$. Put $E=\max_{\delta\in\Delta}\|\delta\|_2^2$. Choose $R$ large enough that the closed ball of radius $R$ contains every $u+\delta$ with $\|u\|_\infty\le E$ and $\delta\in\Delta$. Write $U$ for its lattice points and take $Y=D\tau(U)$.

Given $xy\tau(u)$, use (2) for $xy$ with $p=u$ if $u\ne0$ and any nonzero $p$ otherwise. Put $\delta=z(xy)-z(x'y')$. If $\|u\|_\infty>E$ and $\delta\ne0$, then

$$
 \|u+\delta\|_2^2\le\|u\|_2^2-2\|u\|_\infty+E\le R^2.
$$

In the remaining cases $u+\delta\in U$ by construction. Thus $xy\tau(u)=x'y'\tau(u+\delta)$ by (1) and equality of colours. The two right factors have different colours even after correction. In particular, discarding repetitions from the lists cannot destroy the second representation. $\square$

<!-- page -->

## 6. How many pairs are needed?

For any fixed $(d,v)$ the displacements $F_a=T_av-T_{da}v$ sum to zero, since $a\mapsto da$ permutes $H$. Hence

$$
 |p\cdot F_1|\le q\max_a p\cdot F_a.
 \tag{8}
$$

Indeed the maximum is nonnegative, and the negative of the term at $1$ is the sum of the other terms. Varying the deleted row in (3) costs no extra left factors.

*Proof of Theorem 2.* Take the finite family $e-T_de$, where $e$ runs over the signed standard basis vectors and $d$ runs over $H$. For a given $p$ choose $e$ with $p\cdot e=\|p\|_\infty$. Since $\sum_d T_d e=0$, some $d$ gives $p\cdot T_d e\le0$. Thus the maximum on the family is at least $\|p\|_\infty$.

Extract a rational basis $f_i=e_i'-T_{d_i}e_i'$ of the span of this family, with $t\le r$ members. Let $K$ be a positive integer bounding the sum of the absolute values of the coefficients needed to express any member in this basis. Then

$$
 \|p\|_\infty \le K\max_i |p\cdot f_i|
 \le Kq\max_{i,a} p\cdot (T_a e_i'-T_{d_i a} e_i').
$$

The second inequality is (8). Take $v_i=Kq e_i'$ in Proposition 6. $\square$

**Theorem 7 (two generators).** Let $G=\langle x,y\rangle$ be a nontrivial torsion-free metabelian group with finite abelianization $H$ of order $q$. For every positive multiple $n$ of the exponent of $H$ there is a witness with $|X|\le qn^2$.

*Proof.* Put $L=[G,G]$. This is a finite-index free abelian subgroup of positive rank. Write $c\in L$ for $xyx^{-1}y^{-1}$ in additive coordinates. Its conjugates generate $L$, since killing this commutator makes the two generators commute. Let $d_1,d_2$ be their images in $H$.

The vectors $T_a c-T_{d_i a}c$ span $L\otimes\mathbb Q$. Indeed, modulo their span, $T_a c$ is constant on the connected graph with edges $a\leftrightarrow d_i a$. Its sum over $a$ vanishes by transfer, so the common class is zero. The conjugates generate, proving the assertion.

Express the standard basis in this spanning family. As above, for some integer $K>0$ we get $\|p\|_\infty\le K\max_{i,a}|p\cdot(T_a c-T_{d_i a}c)|$. For each $i$ the terms sum to zero. Applying the argument of (8) at any index removes the absolute value at cost $q$. Take $v_1=v_2=Kq c$ in Proposition 6. Only two pairs are needed, regardless of the rank of $L$. $\square$

<!-- page -->

## 7. Proof of the classification

UP passes to subgroups. It also implies torsion-freeness. If $g\ne1$ has finite order then $\{1,g\}$ and $\langle g\rangle$ form a witness.

**Corollary 8.** A nontrivial group with finite abelianization and a finite-index abelian subgroup fails UP. In particular every nontrivial metabelian group with finite abelianization fails UP.

*Proof.* Suppose there were such a group with UP. It is torsion-free. Pass to the normal core of the abelian subgroup, still abelian and of finite index, and take the corresponding finite quotient. Let $K$ be generated by representatives of its elements and one nonidentity element. Its image in the ambient abelianization is finite, so Lemma 3 contradicts UP in $K$. For the last assertion use the commutator subgroup itself. $\square$

*Proof of Theorem 1.* Let $K$ be a nontrivial finitely generated subgroup of a UP group as in the theorem. If $G$ is virtually abelian, so is $K$, by intersection with a finite-index abelian subgroup. If $G$ is metabelian then $[K,K]\le[G,G]$ is abelian. In either case Corollary 8 excludes finite abelianization of $K$. This proves (1) to (4).

For completeness we give the other implications in the form used in the formal proof. Suppose $G$ is locally indicable. For each finite $S\subset G\setminus\{1\}$ there is a multiplicatively closed set $P\subset G$ omitting $1$ and meeting $\{s,s^{-1}\}$ for each $s\in S$. The empty case allows $P=\varnothing$. Otherwise take a nonzero integer character $\chi$ on $\langle S\rangle$. Some generator has nonzero image. By induction obtain $P_0$ for the smaller set $S\cap\ker\chi$. Use

$$
 P=\{g\in\langle S\rangle:\chi(g)>0\}\ \cup\ (P_0\cap\ker\chi).
$$

This set has the desired closure and sign properties. In the compact space $\{0,1\}^G$ of subsets, multiplicative closure, exclusion of $1$ and each sign condition are closed. The finite intersection property gives a single $P$ for all $s\ne1$. It cannot contain both $s$ and $s^{-1}$. Now $x<y$ if $x^{-1}y\in P$ gives a left order.

For $g\ne1$, the elements $g$ and $g^{-1}$ lie on opposite sides of $1$. Thus the minimum and maximum of a finite set in a left order are extreme. They are distinct whenever required. Finally take an extreme $z$ of $XY$, using its sole element if $XY$ is a singleton. If $z=xy=x'y'$, set $g=y^{-1}y'$. Then

$$
 zg=xy'\in XY,\qquad zg^{-1}=x'y\in XY.
$$

Extremality gives $g=1$, so $y=y'$ and $x=x'$. This proves (3) to (2) to (1). $\square$

<!-- page -->

## 8. A finite test for Bieberbach groups

For any group $S$ define

$$
 R(S)=\ker\left(S\longrightarrow S_{\rm ab}/\operatorname{Tor}(S_{\rm ab})\right),
 \qquad G_0=G,\quad G_{i+1}=R(G_i).
$$

This is the rational derived series. The subgroup at each step is intrinsic. We bound the number of steps using any given finite quotient with abelian kernel.

**Theorem 9.** Let $\pi:G\to H$ have abelian kernel, with $H$ finite of order $q$. For any $k$ with $2^k>q$,

$$
 G\ \text{has UP}\quad\Longleftrightarrow\quad G_k=1.
$$

In particular one can take $k=1+\lfloor\log_2 q\rfloor$. Surjectivity is unnecessary.

*Proof.* Suppose $G$ has UP. Write $H_i=\pi(G_i)$. We show that $H_{i+1}$ is a proper subgroup of $H_i$ whenever $G_{i+1}\ne1$. If equality held, choose in $G_{i+1}$ a representative for each element of $H_i$ and one nonidentity element. They generate a nontrivial finitely generated subgroup $K$ whose image in $(G_i)_{\rm ab}$ consists of torsion elements. Apply Lemma 3 to the surjection $G_i\to H_i$. Its kernel is abelian, and $G_i$ is torsion-free by UP. The conclusion contradicts UP in $K$.

Consequently if $G_k\ne1$ then each of the $k$ steps decreases the order of the image by a factor of at least two. This gives $q\ge2^k|H_k|\ge2^k$.

Conversely, a map from a group with finite abelianization to $G_i$ has image in $G_{i+1}$, since every map from it to a torsion-free abelian group vanishes. If $G_k=1$, applying this successively to a subgroup inclusion shows that no nontrivial subgroup of $G$ has finite abelianization. Thus $G$ is locally indicable and has UP. $\square$

**Computing the terms.** For a Bieberbach group take $\pi$ to be the linear part, with kernel the translation lattice $L$. The descent by a free abelian quotient is the Calabi method used for diffuseness in [GLS, §2, equation (1)]. The bound above counts strict drops of holonomy image, even when a single step removes several dimensions.

Here is one implementation with exact lattice data. At a term $S$ keep a basis of $S\cap L$ and one lift for each element of $\pi(S)$. The conjugation and multiplication tables of the lifts, together with the lattice relations, give a finite presentation by reduction to normal form. Abelianize and use Smith normal form to obtain the free quotient map $\chi$. Compute a basis of $\ker(\chi|_{S\cap L})$. Retain a lift $g$ precisely when $-\chi(g)$ belongs to $\chi(S\cap L)$, and multiply it by a lattice solution to obtain a lift in $\ker\chi$. These data describe the next term. Triviality means zero lattice rank and trivial image.

<!-- page -->

## 9. An example without a Promislow subgroup

Gąsior, Lutowski and Szczepański [GLS, Proposition 1] exhibit a nondiffuse five-dimensional Bieberbach group containing no copy of the Promislow group. It is CARAT `min.88.1.1.15`. Theorem 1 therefore rules out UP. We give a direct calculation that also bounds a witness.

**Theorem 10.** The group `min.88.1.1.15` has a witness $(X,Y)$ with $|X|\le32$.

*Proof.* Multiply the coordinates in [GLS] by four. Take all translations by $4\mathbb Z^5$ and the affine generators with linear parts $a,b$ and translation vectors $u_a,u_b$ given by

$$
\begin{aligned}
 ax&=(x_2,x_1,x_3,-x_4,-x_5),& u_a&=(0,0,2,1,0),\\
 bx&=(x_1,-x_2,-x_3,-x_4,x_5),& u_b&=(2,0,0,0,2).
\end{aligned}
$$

Write $s=ab$. The linear parts form a dihedral group of order eight with elements $s^i a^j$, $0\le i<4$, $0\le j<2$. Indeed $s$ rotates the first two coordinates through a quarter turn and $asa=s^{-1}$. In the product $(h,u)(k,v)=(hk,u+hv)$, the residues of the translations modulo four are

$$
\begin{array}{c|rrrr}
 &i=0&i=1&i=2&i=3\\ \hline
 j=0 &(0,0,0,0,0)&(0,2,2,1,2)&(2,2,0,2,0)&(2,0,2,3,2)\\
 j=1 &(0,0,2,1,0)&(0,2,0,2,2)&(2,2,2,3,0)&(2,0,0,0,2).
\end{array}
$$

These entries follow by powering the lift of $s$ and multiplying by the lift of $a$. The squares of the two generators and the fourth power of their product translate by $(0,0,4,0,0)$, $(4,0,0,0,4)$ and $(0,0,0,4,0)$ respectively. Hence the dihedral relations hold modulo the lattice, proving that the table exhausts the group modulo translations. For $s^i\ne1$ coordinate 4 is fixed and has nonzero residue. For $s^ia^j$ with $j=1$ use coordinate 3 for even $i$ and coordinate 5 for odd $i$. In each case powers add that coordinate, excluding torsion.

Identify $L$ with $\mathbb Z^5$ via $\tau(v)=(1,4v)$. Then $T_h=h^{-1}$. Use $(a,(1,0,0,1,1))$ and $(b,(0,0,1,0,0))$ in (7). The two displacements at the identity are $(1,-1,0,2,2)$ and $(0,0,2,0,0)$. Applying $h^{-1}$ gives all the displacements. Taking scalar products, their maximum is

$$
 \max\{ |p_1-p_2|+2|p_4+p_5|,\ |p_1+p_2|+2|p_4-p_5|,\ 2|p_3|\}.
$$

Indeed, for each of the first two expressions the orbit realizes the two signs independently. The maximum dominates $\|p\|_\infty$ since $\max(|u+v|,|u-v|)=|u|+|v|$. Both steps are involutions. Proposition 6 gives $8\cdot2^2=32$. $\square$

<!-- page -->

## 10. Consequences and prior work

**Small dimensions.** Promislow [P] found a set of fourteen elements in the three-dimensional Hantzsche-Wendt group whose square has no uniquely represented element. See Gardam [G1, §2] for the size and [G1, §4, Question 1] for the converse to Bowditch's implication. Craig and Linnell [CL, Proposition 3.4 and Corollary 3.5] prove failure of UP for their groups $G_n$, $n\ge2$, by embedding the Promislow group. The example in §9 shows why this alone cannot detect all failures among Bieberbach groups.

Kionke and Raimbault [KR, §3.4] treated dimensions through four. Gąsior, Lutowski and Szczepański [GLS, Example 1 and Theorem 1] supplied an omitted four-dimensional case and computed diffuseness through dimension six. Theorem 1 reads their table as follows.

$$
\begin{array}{r|r|r|r}
\text{Dimension}&\text{Total}&\text{UP}&\text{Failure of UP}\\ \hline
1&1&1&0\\
2&2&2&0\\
3&10&9&1\\
4&74&57&17\\
5&1\,060&708&352\\
6&38\,746&19\,490&19\,256
\end{array}
$$

These are published numerical counts. We have neither repeated the GAP census nor formalized it. The absence of a Promislow subgroup in §9 also comes from [GLS].

**Structure groups.** For a finite nondegenerate involutive set-theoretic solution $(X,r)$ of the Yang-Baxter equation, write $G(X,r)$ for the group on $X$ with relations $xy=uv$ whenever $r(x,y)=(u,v)$. Dietzel [D, p. 2] asks when this group has UP. He proves the following characterization for $|X|\le8$ [D, Theorem 3.6] and constructs examples without a Promislow subgroup.

**Corollary 11.** For every such solution, $G(X,r)$ has UP if and only if $(X,r)$ has finite multipermutation level.

*Proof.* The structure group is Bieberbach. Bachiller, Cedó and Vendramin [BCV, Theorem 2.1 and its proof] identify left-orderability with the condition that iterated retraction reaches a one-point solution. Apply Theorem 1. $\square$

**Scope.** Nielsen and Soelberg [NS, Theorems 1.2 and 1.4] give the sharp lower bound $|X|+|Y|\ge16$ for witnesses in torsion-free groups. Our estimates concern one side and need not be sharp. Gardam [G1, G2] finds nontrivial group-ring units over $\mathbb F_2$ and $\mathbb C$. A repeated product table alone supplies no coefficients for such a unit. Finally, Dunfield [KR, Appendix B, Theorem B.1] gives a diffuse hyperbolic 3-manifold group without a left order. Thus the four-way equivalence cannot hold for all groups.

<!-- page -->

## Proofs and credits

Mark Watson directed the work. OpenAI Codex developed the argument and Lean proofs with Anthropic Claude coordinating.

The Lean library proves Theorems 1, 2, 7, 9 and 10. For Theorem 7 the formal proof works in affine coordinates and pairs both rows and columns. Here a single application of Proposition 6 with two prefix steps suffices. The formal test is an equivalence of propositions. The lattice computation in §8 describes how to use it. The identification with CARAT uses the published matrices. Corollary 11 uses external results on solutions. We make no separate priority claim for the example or the bounds.

## References

<!-- refs -->

**[B]** B. H. Bowditch, [A variation on the unique product property](https://doi.org/10.1112/S0024610700001307), *J. London Math. Soc.* (2) **62** (2000), 813–826.

**[BCV]** D. Bachiller, F. Cedó and L. Vendramin, [A characterization of finite multipermutation solutions of the Yang-Baxter equation](https://arxiv.org/pdf/1701.09109#page=4), *Publ. Mat.* **62** (2018), 641–649.

**[BH]** R. G. Burns and V. W. D. Hale, [A note on group rings of certain torsion-free groups](https://doi.org/10.4153/CMB-1972-080-3), *Canad. Math. Bull.* **15** (1972), 441–445.

**[CL]** W. Craig and P. A. Linnell, [Unique product groups and congruence subgroups](https://arxiv.org/pdf/2003.04945#page=5), arXiv:2003.04945v3 (2020).

**[D]** C. Dietzel, [Structure groups of solutions to the Yang-Baxter equation without the unique product property](https://arxiv.org/pdf/2611.36590), arXiv:2611.36590v1 (2026).

**[G1]** G. Gardam, [A counterexample to the unit conjecture for group rings](https://annals.math.princeton.edu/2021/194-3/p09), *Ann. of Math.* (2) **194** (2021), 967–979. Section references follow [arXiv:2102.11818v4](https://arxiv.org/pdf/2102.11818).

**[G2]** G. Gardam, [Non-trivial units of complex group rings](https://arxiv.org/abs/2312.05240), arXiv:2312.05240v2 (2024).

**[GLS]** A. Gąsior, R. Lutowski and A. Szczepański, [A short note about diffuse Bieberbach groups](https://doi.org/10.1016/j.jalgebra.2017.08.033), *J. Algebra* **494** (2018), 237–245. Numbering follows [arXiv:1703.04972v3](https://arxiv.org/pdf/1703.04972), with the authors listed there in a different order.

**[KR]** S. Kionke and J. Raimbault, [On geometric aspects of diffuse groups](https://doi.org/10.4171/DM/548), with an appendix by N. Dunfield, *Doc. Math.* **21** (2016), 873–915.

**[LM]** P. Linnell and D. Witte Morris, [Amenable groups with a locally invariant order are locally indicable](https://doi.org/10.4171/GGD/234), *Groups Geom. Dyn.* **8** (2014), 467–478. Numbering follows [arXiv:1202.4716v3](https://arxiv.org/pdf/1202.4716).

**[M]** D. Witte Morris, [Amenable groups that act on the line](https://arxiv.org/pdf/math/0606232), *Algebr. Geom. Topol.* **6** (2006), 2509–2518.

**[NS]** P. P. Nielsen and L. Soelberg, [Small sets without unique products in torsion-free groups](https://mathdept.byu.edu/~pace/KaplanskyConjecture_web.pdf), *J. Algebra Appl.*, [doi:10.1142/S0219498825500501](https://doi.org/10.1142/S0219498825500501).

**[P]** S. D. Promislow, [A simple example of a torsion-free, non unique product group](https://doi.org/10.1112/blms/20.4.302), *Bull. London Math. Soc.* **20** (1988), 302–304.
