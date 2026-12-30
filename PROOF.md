# Problem 1172: an extension theorem behind parts 2 and 3, and the state of the five printed parts

## 0. The question, the known answers and what is added here

Printed question (wording of erdosproblems.com as quoted in the plasma-ai index; we did not read that page).
"Establish whether the following are true assuming GCH":

1. ω₃ → (ω₂, ω₁+2)²
2. ω₃ → (ω₂+ω₁, ω₂+ω)²
3. ω₂ → (ω₁^{ω+2}+2, ω₁+2)²

"Establish whether the following is consistent with GCH":

4. ω₂ → (ω₁+ω)²₂,
5. or even ω₂ → (ξ)²₂ for all ξ < ω₂.

**None of the five answers was first obtained here.** This is who answered what:

| part | answer | first answer found | also | in this folder |
|---|---|---|---|---|
| 1 | true under GCH (2^{ℵ₁} = ℵ₂ suffices) | Erdős–Rado 1956; noted for this problem in the report [R] of 28 July 2026 | plasma-ai index; [L] in Lean | Theorem 1 |
| 2 | true under GCH | tokengr1nder [T], 20 November 2026, in Lean | [L], 21 December 2026, in Lean | short proof of a stronger statement, Corollary B |
| 3 | true under GCH | tokengr1nder [T], 20 November 2026, in Lean | [L], 21 December 2026, in Lean | Corollary A, from Theorem 4.1 of Baumgartner–Hajnal–Todorčević 1993; appendix |
| 4 | consistent with GCH, relative to a huge cardinal | Laver 1982; Foreman–Hajnal 2003; for a model of full GCH see [R] | [T] in Lean | nothing; quoted in section 6 |
| 5 | no: CH refutes it, already for ξ = ω₁²+ω² | DotCSV [D], 18 December 2026, whose manuscript states this conclusion | | Theorem 3, a more general statement with the method of [D] |

[R], [T], [L] and [D] are listed in the references. Three special cases of what follows were known before:

* In [T], `ordinalRamsey_add_two_of_core` (file `Erdos1172/Part3TwoSuccessorBootstrap.lean`, line 137, commit
  7f82f613ec) proves under GCH that ω₂ → (ω^e, ω₁+2)² implies ω₂ → (ω^e+2, ω₁+2)² whenever ω^e+2 ≤ ω₂. This is the
  case κ = ω₁, μ = ν = 2 of Theorem 2 below, for every indecomposable ρ. Together with the 1993 theorem it already
  gives part 3.
* The case τ = ω with two colours of Theorem 3 is the theorem of [D].
* Theorem 1 is the unbalanced Erdős–Rado theorem.

New here, as far as we could find: Theorem 2 in its general form with a short written proof; Corollary B, in particular
ω₃ → (ω₂+μ, ω₂+ν)² for all μ < ω₂ and all ν < ω₁ under GCH; and Theorem 3 for all τ with 2^τ = τ⁺ and for τ colours.

All statements of sections 2 to 5 are proved below and are also checked in Lean 4 (section 7).

**The original question behind part 1 is different, and we know of no answer to it.** Baumgartner, Hajnal and
Todorčević (1993, page 2) ask whether GCH implies ω₃ → (ω₂+2)²_ω, with infinitely many colours. The printed part 1 is
another, much weaker relation. Nothing here answers the 1993 question. The relations of parts 2 and 3,
ω₃ → (ω₂+ω₁, ω₂+ω)² and ω₂ → (ω₁^{ω+2}+2, ω₁+2)², are on the same page of the 1993 paper, in its list of
relations of which it was not known whether they follow from GCH.

## 1. Notation

α → (β, γ)² means: for every colouring of the pairs of α with the colours red and blue there is a red set
(all pairs red) of type β or a blue set of type γ. Products and powers inside ordinal types are ordinal
operations. "Type at least β" and "contains a subset of type β" are the same for sets of ordinals.
X < Y means x < y for all x ∈ X, y ∈ Y.

κ is a regular infinite cardinal and λ = (2^{<κ})⁺. We use two facts:

* (F1) if b < λ, then b has at most 2^{<κ} subsets of size < κ, because (2^{<κ})^{<κ} = 2^{<κ} for regular κ;
* (F2) λ is regular and λ > κ.

ρ → (ρ)¹_σ means: if a set of type ρ is divided into σ pieces, one piece has a subset of type ρ.

**Reflection lemma.** Suppose that for every a < λ a set L_a ⊆ a with |L_a| < κ is given. Then there is a set L
with |{a < λ : L_a = L}| = λ. More generally, if P(a, L) is any relation such that every a has some L ⊆ a with
|L| < κ and P(a, L), then one fixed L satisfies L ⊆ a and P(a, L) for λ many a.

*Proof.* Otherwise there is b(L) < λ, for each L with |L| < κ, such that L ⊆ a and P(a, L) imply a < b(L).
By (F1) and (F2) there is a strictly increasing continuous sequence of length κ below λ such that every L ⊆ e_i,
|L| < κ, has b(L) < e_{i+1}. Let e be its supremum. Take L ⊆ e with |L| < κ and P(e, L). As κ is regular,
L ⊆ e_i for some i < κ, so b(L) < e_{i+1} < e. This contradicts e < b(L). ∎

## 2. Theorem 1 (Erdős–Rado) and part 1

**Theorem 1.** Every colouring of the pairs of λ has a red set of size κ or a blue set of size λ.

*Proof.* Suppose there is no red set of size κ. For a < λ let L_a be a maximal red subset of
R(a) = {b < a : {b, a} red}. Then |L_a| < κ. By the reflection lemma L_a = L for all a in a set Y of size λ.
Let b < a be in Y and suppose {b, a} is red. Then b ∈ R(a). Also b ∉ L, since L = L_b ⊆ b. By maximality some
d ∈ L has {d, b} blue. But d ∈ L = L_b ⊆ R(b), a contradiction. So Y is blue. ∎

**Part 1.** Let κ = ω₂. If 2^{ℵ₁} = ℵ₂, then λ = ω₃, and Theorem 1 gives a red set of type ω₂ or a blue set of
type ω₃, which contains one of type ω₁+2.

## 3. The extension theorem

**Theorem 2.** Let κ be regular and λ = (2^{<κ})⁺. Let ℵ₀ ≤ θ ≤ κ be a cardinal, ρ < λ an ordinal with
ρ → (ρ)¹_σ for every σ < θ, and let μ ≤ ρ and ν be ordinals with |μ|, |ν| and |μ|^{|ν|} all smaller than θ. Then

  λ → (ρ, κ+ν)²  implies  λ → (ρ+μ, κ+ν)².

*Proof.* We may assume μ > 0, hence ρ > 0. Fix a colouring of the pairs of λ without a red set of type ρ+μ and
without a blue set of type κ+ν. For a < λ let B(a) = {b < a : {b, a} blue}. Call X ⊆ λ *small* if X = P ∪ Q, where
P has no red subset of type ρ and Q has no blue subset of size κ.

(a) *A union of fewer than θ small sets is small.* Unite the sets P and the sets Q separately. If the union of the
sets P_i contained a red set of type ρ, then by ρ → (ρ)¹_σ one P_i would contain one. If the union of the sets Q_i
contained a blue set of size κ, then by regularity of κ one Q_i would contain one.

(b) *Claim. There are sets T ⊆ E ⊆ λ of size λ such that for every a ∈ T the set E ∩ B(a) has no red subset of
type ρ.*

*Case 1: every a < λ is small.* Write a = P_a ∪ Q_a accordingly, and let L_a be a maximal blue subset of
Q_a ∩ B(a). Then |L_a| < κ. By the reflection lemma L_a = L for all a in a set T of size λ. Let
E = {b < λ : L ⊆ b and {d, b} is blue for all d ∈ L}. Since L = L_a ⊆ B(a) for a ∈ T, we have T ⊆ E.
Let a ∈ T and b ∈ E ∩ B(a). If b were in Q_a, then b ∉ L (because L ⊆ b), and by maximality some d ∈ L would form a
red pair with b, against b ∈ E. So E ∩ B(a) ⊆ P_a, which has no red subset of type ρ.

*Case 2: some a₀ < λ is not small.* First we show:

(∗) there is no sequence (K_j)_{j<ν} of red sets of type μ in λ∖a₀ such that K_i < K_j and all pairs between K_i
and K_j are blue whenever i < j < ν.

Suppose there is one. Every x < a₀ is red to all points of some K_j, or there is a function f with f(j) ∈ K_j and
{x, f(j)} blue for all j. This covers a₀ by |ν| + |μ|^{|ν|} < θ sets. By (a) one of them, X, is not small. In
particular X has a red subset H of type ρ and a blue subset H' of size κ (take Q = ∅ or P = ∅ in the definition of
small). If X belongs to K_j, then H ∪ K_j is a red set of type ρ+μ. If X belongs to f, then H' contains a set of
type κ, and together with {f(j) : j < ν}, which is blue of type ν, it gives a blue set of type κ+ν. Both are
impossible, so (∗) holds.

For a < λ consider sequences as in (∗), of any length, whose members are subsets of B(a)∖a₀. By (∗) all lengths are
smaller than ν, so there is one that cannot be prolonged by a further block at the end. Let L_a be the union of its
blocks. Then |L_a| ≤ |μ|·|ν| < κ, L_a ⊆ B(a), and no red set K ⊆ B(a)∖a₀ of type μ satisfies "L_a < K and all pairs
between L_a and K are blue". By the reflection lemma one set L has this property for all a in a set T₀ of size λ.
Let T = T₀∖a₀ and E = {b ≥ a₀ : L < {b} and {d, b} is blue for all d ∈ L}. Again T ⊆ E. If a ∈ T, a red set of type μ
in E ∩ B(a) would contradict the property of L. Since μ ≤ ρ, there is no red subset of type ρ either. This proves the
claim.

(c) *End of the proof.* E has size λ, so by λ → (ρ, κ+ν)² it contains a red set H of type ρ. As ρ < λ, H is bounded in
λ. The part of T above H has size λ. It contains no blue set of size λ, so by Theorem 1 it contains a red set of size
κ, and hence a red set K of type μ (|μ| < θ ≤ κ). The set H is the union of

  H_∞ = {x ∈ H : x is red to all points of K}  and  H ∩ B(a), a ∈ K.

These are at most 1+|μ| < θ pieces, so one of them contains a subset of type ρ. By the claim it is not H ∩ B(a). So
H_∞ has type ρ, and H_∞ ∪ K is a red set of type ρ+μ, a contradiction. ∎

## 4. Parts 2 and 3

**Corollary B.** Let κ be regular, λ = (2^{<κ})⁺, and let μ, ν < κ be ordinals with |μ|^{|ν|} < κ. Then
λ → (κ+μ, κ+ν)².

*Proof.* Take θ = ρ = κ in Theorem 2. Regularity gives κ → (κ)¹_σ for σ < κ, and λ → (κ, κ+ν)² is Theorem 1. ∎

**Part 2.** Assume GCH and let κ = ω₂, so λ = ω₃. For μ < ω₂ and ν < ω₁ we have |μ|^{|ν|} ≤ ℵ₁^{ℵ₀} = ℵ₁ < κ. Hence

  ω₃ → (ω₂+μ, ω₂+ν)²  for all μ < ω₂ and all ν < ω₁.

Part 2 is the case μ = ω₁, ν = ω. (Only 2^{ℵ₀} = ℵ₁ and 2^{ℵ₁} = ℵ₂ are used.)

More generally, under GCH, if κ = τ⁺ then κ⁺ → (κ+μ, κ+ν)² for all μ < κ and all ν < cf(τ).

**Lemma.** For every regular κ, every ordinal γ and every finite m, κ^γ → (κ^γ)¹_m.

*Proof.* Induction on γ; γ = 0 is trivial. *Successor.* A set of type κ^γ·κ consists of κ consecutive blocks of type
κ^γ. In each block some piece has type at least κ^γ. The same piece serves for κ many blocks and therefore has type at
least κ^γ·κ. *Limit.* If the type of the i-th piece were less than κ^{δ_i} with δ_i < γ for each i, let δ < γ be the
maximum of the finitely many δ_i. By the induction hypothesis for δ some piece has type at least κ^δ, a
contradiction. ∎

**Corollary A.** Let κ be regular, λ = (2^{<κ})⁺, 0 < γ, κ^γ < λ and m, n < ω. If λ → (κ^γ, κ+n)², then
λ → (κ^γ+m, κ+n)².

*Proof.* Theorem 2 with θ = ℵ₀, ρ = κ^γ, μ = m, ν = n, and the Lemma. ∎

**Part 3.** Theorem 4.1 of Baumgartner, Hajnal and Todorčević (1993) states, for regular κ and λ = (2^{<κ})⁺,
λ → (κ^{ω+2}+1, (κ+n)_k)² for all n, k < ω. We use k = 1, that is, two colours. With Corollary A,

  (2^{<κ})⁺ → (κ^{ω+2}+m, κ+n)²  for all m, n < ω.

Under CH and for κ = ω₁ we have λ = ω₂, and m = n = 2 is part 3. This is also what the lemma of [T] quoted in section 0
gives. The appendix proves the relation that is needed, ω₂ → (ω₁^{ω+2}, ω₁+2)², from 2^{ℵ₀} = ℵ₁ and 2^{ℵ₁} = ℵ₂, so
under GCH part 3 does not have to rest on the quoted theorem.

## 5. Part 5

**Theorem 3.** (For τ = ℵ₀ and two colours: DotCSV [D].) Let τ be an infinite cardinal with 2^τ = τ⁺, and let κ = τ⁺ and λ = κ⁺. There is a colouring c of the
pairs of λ with τ colours such that, whenever H < T are subsets of λ of types κ·κ and τ·τ, some single a ∈ H
satisfies {c(a, t) : t ∈ T} = the set of all τ colours. In particular λ ↛ (κ²+τ²)²₂.

The proof follows the manuscript [D]. The differences are: any τ, τ colours, and a simpler test function (section 5.3),
which makes the parity sums there unnecessary.

**Part 5.** Assume GCH, or only CH, and take τ = ω. Then ω₂ ↛ (ω₁²+ω²)²₂, and ω₁²+ω² < ω₂. So "ω₂ → (ξ)²₂ for all
ξ < ω₂" is refuted by CH and is not consistent with GCH. This conclusion is in [D]: its abstract says "This answers the
simultaneous consistency question of Erdős and Hajnal", and its section 1 cites the question of Erdős and Hajnal (1974,
p. 272) for all α < ω₂ together with GCH. Only the number 1172 does not occur there.

**A published theorem contradicts this.** S. Garti (Order 36 (2019), 99–106; arXiv 1812.05295v1, Theorem 2.1) states
that from a huge cardinal above a regular θ one can force the following: every colouring of κ⁺×κ⁺ with θ colours, where
κ = θ⁺, is constant on a product A×B with both sides of type τ', for every τ' < κ⁺. The model there has 2^θ = θ⁺. For
τ' = κ²+θ² this is incompatible with Theorem 3 (extend the colouring c symmetrically to the product and cut both sides at
κ²). Section 7 of [D] reports this conflict for θ = ω and locates the error; the review of that submission on
erdosproblemaday.com (19 December 2026) agrees. We read the proof as well: the point β_{h(γ)} is the least element of a set that shrinks when γ
grows and omits the earlier choices, so these points increase strictly with γ, and B has type θ⁺ and not the type τ' that
is needed. We found no published correction.

In this section "few" means "at most τ". A set X of ordinals is *thin* if every point of X has few predecessors in X,
and *small* if it is a union of few thin sets. Subsets and unions of few small sets are small.

A set of type κ·κ is not small: consider κ consecutive blocks of type κ. If few thin sets covered it, each block would
meet one of them in κ points, and two different blocks would get the same thin set. A point of the later block in
that set would then have κ predecessors in it.

### 5.1 Words

For t < λ fix an injection u_t : t → κ. For a < t let d_t(a) be the point d ∈ [a, t) with the least value u_t(d).
Define finite words over κ by recursion on t:

  x_t(a) = x_{d_t(a)}(a) ⌢ ⟨u_t(d_t(a))⟩ for a < t,  x_t(a) = ⟨⟩ for a ≥ t.

The number u_t(d_t(a)) does not decrease when a increases.

(i) *For t < λ and η < κ, few a < t have all letters of x_t(a) at most η.* Induction on t. Such an a has d = d_t(a)
with u_t(d) ≤ η, which leaves few d. For each d use the hypothesis at d for a < d, and add the point a = d.

(ii) *If H ⊆ t is not small and η < κ, there is ξ ≥ η that is a letter of x_t(a) for more than few a ∈ H.* Induction on
t. Suppose there is no such ξ. For each d with u_t(d) ≤ η consider {a ∈ H : d_t(a) = d}. Its part below d is small by
the hypothesis at d, since the letters of x_d(a) are letters of x_t(a). So the union over these few d is small. Let H'
be the set of the a ∈ H with u_t(d_t(a)) ≥ η. If a' < a are in H', then ξ = u_t(d_t(a')) satisfies
η ≤ ξ ≤ u_t(d_t(a)) and is a letter of x_t(a'). There are few such ξ, and by assumption each of them serves few a'. So
H' is thin, and H is small, a contradiction.

(iii) *For s, t < λ there is a set E ⊆ λ of few points such that, if a < min(s, t), there are words u, v with the
following property: every a' < min(s, t) that is not separated from a by E satisfies x_s(a') = p⌢u and x_t(a') = p⌢v
for some word p.* Here "not separated" means that a and a' have the same position (<, =, >) with respect to every
point of E. For s = t take E = ∅, u = v = ⟨⟩ and p = x_s(a'). For s ≠ t use induction on max(s, t); by symmetry let
s < t. Let D = {d_t(a) : a < s}. It has few points because
u_t(d_t(a)) ≤ u_t(d_t(s)). Let E consist of D and of the sets that belong to the pairs (s, d), d ∈ D. Let d = d_t(a). If
a = d, then a' = a, and p = ⟨⟩ works. If a < d and a' is not separated from a, then a' < d. Also d_t(a') = d: each of d
and d_t(a') lies in both [a, t) and [a', t), so each has the least number there. Now apply the property of (s, d) and
append u_t(d) to the word that belongs to d.

(iv) *Synchronisation. Let H < T, H not small, T nonempty with few points. There are A ⊆ H, not small, and words p(a)
(a ∈ A), r_t (t ∈ T) with x_t(a) = p(a)⌢r_t for all a ∈ A, t ∈ T.* Fix b ∈ T and let E be the union of the sets from
(iii) for the pairs (b, t). The points of H fall into few classes that E does not separate: the class of a is
determined by the least e ∈ E with a ≤ e, if there is one, and by whether a = e. So some class is not small, and even
a subset A of it on which x_b(a) has constant length is not small. For t ∈ T we now have fixed words u'_t, v'_t with
x_b(a) = p_t(a)⌢u'_t and x_t(a) = p_t(a)⌢v'_t. Choose t₁ with u'_{t₁} of maximal length and let p(a) = p_{t₁}(a). Then
p_t(a) is p(a) followed by a fixed initial part of u'_{t₁}.

### 5.2 Thresholds

Since κ^τ = κ, there is an injection "code" of the τ-sequences of finite subsets of κ×κ into κ. For a function
h : κ → κ and a finite F ⊆ κ write V_h(F) = {(v, h(v)) : v ∈ F}.

There are functions h_t : κ → κ (t < λ) with

(v) for s < t, h_s(y) < h_t(y) for all sufficiently large y;

(vi) for t < λ, every sequence (s_i)_{i<τ} of points below t and every sequence (L_i)_{i<τ} of finite subsets of κ×κ
there is b < κ such that code((L_i ∪ V_{h_{s_i}}(F))_{i<τ}) < h_t(y) for all y ≥ b and all finite F ⊆ y+1.

Recursion on t: there are at most κ requirements in (v) and (vi). Give them different numbers below κ. The value h_t(y)
is chosen above the few values that the requirements with number at most y prescribe at y. (For given y there are few
finite F ⊆ y+1.)

### 5.3 Test functions and the colouring

For every m < κ there is a function g_m from the finite subsets of κ×κ to the τ colours such that, for every
τ-sequence of pairwise different finite sets with code at most m, g_m takes all τ colours on the members of the
sequence. Indeed there are few pairs (sequence, colour). List them in type at most τ. For each pair in turn choose a
member of its sequence that was not chosen before, and give it the colour. This is possible because fewer than τ sets
were chosen before.

For a < t let m be the largest letter of x_t(a), and let

  c(a, t) = g_m({(v, h_t(v)) : v a letter of x_t(a), h_t(v) ≤ m}).

A letter v with h_t(v) ≤ m is called active at t.

### 5.4 One row sees all colours

Let H < T be of types κ·κ and τ·τ, and T = {t_{n,i} : n, i < τ} in lexicographic order. Take A, p, r from (iv), and
write R_t for the set of letters of r_t. For n < τ let b_n be the bound in (vi) for the point t_{n+1,0}, the sequence
s_i = t_{n,i} and L_i = V_{h_{s_i}}(R_{s_i}).

Choose η < κ larger than all letters of all R_t (t ∈ T), larger than all b_n, and so large that h_s(y) < h_t(y) for
all s < t in T and all y ≥ η. By (ii) at the first column there is ξ ≥ η that is a letter of the word of a in this
column for more than few a ∈ A. Since ξ is not in R_t for the first column t, it is a letter of p(a). Let β < κ be larger than h_t(v) for all
t ∈ T and v ≤ ξ. By (i) we can choose such an a whose word has a letter larger than β. Fix it. Let m be the largest
letter of p(a). It is the largest letter of x_t(a) for all t ∈ T, because the letters of R_t are below η ≤ ξ ≤ m. In
particular m is at least the letter larger than β, so m > β. Hence all letters v ≤ ξ are active at every t ∈ T, and
these include all letters of R_t.

Let F_t be the set of letters of p(a) that are active at t. If s < t are in T, then F_t ⊆ F_s: letters v ≤ ξ are always
active, and h_s(v) < h_t(v) for v > ξ. Choose t* ∈ T with |F_{t*}| minimal and let n be larger than the first index of
t*. Then F_t = F is constant for t = t_{n,i} (i < τ) and for t = t_{n+1,0}.

Let s_i = t_{n,i}. The set tested in c(a, s_i) is B_i = L_i ∪ V_{h_{s_i}}(F). These sets are pairwise different: the
only pair with first coordinate ξ in B_i is (ξ, h_{s_i}(ξ)), and these values increase strictly with i. Let y be the
largest element of F. Then y ≥ ξ ≥ b_n and F ⊆ y+1, so by (vi)

  code((B_i)_{i<τ}) < h_{t_{n+1,0}}(y) ≤ m,

where the last inequality holds because y is active at t_{n+1,0}. By the choice of g_m, the colours
c(a, s_i) = g_m(B_i), i < τ, are all τ colours. ∎

For the last statement of Theorem 3 use two colours. A homogeneous set of type κ²+τ² would give H < T of types κ² and
τ² with all pairs between them of one colour.

## 6. Part 4

Nothing in this folder proves part 4. What is known, with the source through which we quote it:

* Laver (1982): if a huge cardinal is consistent, then so is a model of 2^{ℵ₀} = ℵ₁ and 2^{ℵ₁} = ℵ₂ with
  ω₂ → (ω₁·2+1, α)² for all α < ω₂. We quote this from the plasma-ai library, whose card adds that the paper does not say
  that full GCH holds in this model, and from [T].
* Foreman and Hajnal (2003): under CH, a normal ideal on ω₁ with a dense family of ℵ₁ positive classes gives
  ω₂ → (ω₁²+1, α)² for all α < ω₂. We quote this from section 1 of [D] (which cites their Theorem 44) and from [R].
* A model of full GCH: Eskew and Hayut (arXiv 2410.14359, Main Theorem and the remark after it, which we read) obtain,
  relative to a huge cardinal, such dense ideals on all successors of regular cardinals, and these imply GCH. The report
  [R] combines this with the theorem of Foreman and Hajnal. So GCH is consistent with ω₂ → (ξ)²₂ for all ξ ≤ ω₁²+1,
  relative to a huge cardinal.
* [T] contains a formal proof, from a huge cardinal, that ω₂ → (ω₁+ω)²₂ is consistent with GCH. We did not rebuild it.

We did not open the papers of Laver and of Foreman and Hajnal. GCH alone does not prove the relation in part 4: according
to [T], it fails in L (Jensen, after Prikry and Hajnal).

Together with Theorem 3 this shows how the two halves of the consistency question differ: the targets up to ω₁²+1 are
possible with GCH, relative to a huge cardinal, and the target ω₁²+ω² is not.

## 7. Formal check

The folder `lean/` contains a Lean 4 development (Lean 4.35.0-rc2, Mathlib commit
065356127b1dc0016f66b7283ce0ce2c4055aa55).

| here | Lean name | file |
|---|---|---|
| partition relation | `Arrow` | `Basic.lean` |
| reflection lemma | `reflect` | `Basic.lean` |
| Theorem 1 | `erdos_rado`, `arrow_erdos_rado` | `Main.lean`, `Parts.lean` |
| Theorem 2 | `extension` | `Main.lean` |
| Lemma of section 4 | `indec_opow` | `Parts.lean` |
| Corollaries A, B | `theoremA`, `theoremB` | `Parts.lean` |
| parts 1, 2, 3 | `part1`, `part2`, `part3` | `Parts.lean` |
| words, (i)–(iv) | `Walk.few`, `Walk.frequent`, `Walk.comp`, `Walk.sync` | `Words.lean` |
| (v), (vi), test functions | `exists_thresholds`, `exists_tester` | `Neg.lean` |
| Theorem 3 | `theoremC`, `not_arrow_square` | `Neg.lean` |
| part 5 | `part5`, `part5_lt` | `Neg.lean` |
| all together | `erdos_1172`, `part2_strong` | `Statement.lean` |
| appendix | `bht`, `part3_gch` | `BHT/*.lean` |
| statements of Formal Conjectures | `FC.part1`, `FC.part2`, `FC.part3`, `FC.iff_arrow` | `FormalConjectures.lean` |

In Lean the cardinal 2^{<κ} is replaced by any cardinal T ≥ κ with T^σ ≤ T for all σ < κ. That T = 2^{<κ} has this
property, fact (F1), is proved by hand only; for the printed parts Lean checks the property from 2^{ℵ₀} = ℵ₁ and
2^{ℵ₁} = ℵ₂. The hypothesis `BHT` of `part3` and `erdos_1172` is the relation ω₂ → (ω₁^{ω+2}+1, ω₁+2)², which is Theorem
4.1 of the 1993 paper for κ = ω₁, k = 1 and n = 2 under CH. `part3_gch` does not need it. All theorems use only the three
standard axioms propext, Classical.choice and Quot.sound.

`FormalConjectures.lean` copies the definitions of the partition relation and of GCH from the project Formal Conjectures
and derives its statements for parts 1, 2 and 3 as printed there. That file has no statement for parts 4 and 5.

## 8. What is not answered

* The 1993 question ω₃ → (ω₂+2)²_ω under GCH. We know of no answer to it.
* Whether part 4 needs a large cardinal.
* Corollary B does not reach ω₃ → (ω₂+ω₁)²₂ under GCH, since ℵ₁^{ℵ₁} = ℵ₂.

## Appendix. The two-colour case of the 1993 theorem, under 2^κ = κ⁺

This is a remark. It is not needed if Theorem 4.1 of Baumgartner, Hajnal and Todorčević is quoted, and the two earlier Lean
proofs of part 3 do not need that hypothesis either. The 1993 proof passes to a generic extension; the argument below stays
in the ground model but assumes 2^κ = κ⁺ and treats two colours only. It uses ideals in the same spirit. The Lean files in
`lean/T1172/BHT/` prove the case κ = ω₁ that is used for part 3. The written proof below was added after the review of the other sections; no
second reader has checked it.

**Proposition.** Let κ be regular and uncountable, κ^{<κ} = κ and 2^κ = κ⁺. Then κ⁺ → (κ^{ω+2}, κ+2)².

With Corollary A (γ = ω+2, n = 2) this gives κ⁺ → (κ^{ω+2}+m, κ+2)² for all m < ω, and for κ = ω₁ part 3 under GCH.

*Proof.* Fix a colouring of the pairs of κ⁺ without a red set of type κ^{ω+2} and without a blue set of type κ+2.

**A1. Negligible sets.** Call S ⊆ κ⁺ *negligible* if one can attach to every a ∈ S a finite list of subsets of a, each of
size less than κ, so that every list is attached to a bounded set of points only. Then:
(1) subsets, unions of at most κ negligible sets and diagonal unions {a : a ∈ Z_x for some x < a} of negligible sets Z_x are
negligible (for a diagonal union choose x < a with a ∈ Z_x and add {x} to the list that a has as a point of Z_x);
(2) if S is not negligible and every a ∈ S gets such a finite list, the list is constant on a subset of S that is not
negligible (otherwise join the lists);
(3) κ⁺ is not negligible: by the reflection lemma κ⁺ many points would have the same set as union of their list, and a set
of size less than κ has at most κ finite lists of subsets.
A set of size at most κ is bounded and hence negligible. So a red set is negligible, since otherwise it would have type κ⁺.

**A2. Trees.** A *tree* is a point of κ⁺ (a leaf), or a pair (d, (c_i)_{i<κ}) of a point d and a κ-sequence of trees. The
point, or d, is the *top*. There are κ⁺ trees because (κ⁺)^κ = κ⁺. Enumerate them as e(l), l < κ⁺. Call d *closed* if
every leaf x < d has its index below d, and for every tree (d', (c_i)) with index below d all c_i have index below d. All
points except a negligible set are closed.

A set X is *small* on a leaf x if x ∉ X, and small on (d, (c_i)) if it is small on c_i for all sufficiently large i. For a
fixed tree the small sets form an ideal closed under unions of fewer than κ sets, and it does not contain the set of all
points. A point b is *red to a tree* if {x : {x, b} blue} is small on it. A tree is *thinner* than another if it arises by
passing to cofinal subsequences at all nodes; small sets stay small. Say that b is *strongly red* to η if η is thinner than
a tree with index below b to which b is red.

A tree is *good* if it is a closed leaf, or if it is (d, (c_i)) with the following properties: d is closed; all c_i are
good with top below d; top(c_i) is below all points of c_j for i < j; d is strongly red to every c_i; and for every l < d, for
all sufficiently large i, l < top(c_i) and "top(c_i) is red to e(l) if and only if d is red to e(l)" (*convergence*).

(4) If η is good, z < top(η) and {z, top(η)} is blue, then almost all points w of η (all except a small set) satisfy z < w
and {z, w} is blue. This follows by induction from convergence, applied to the index of the leaf z and to z itself.

**A3. The induction hypothesis.** For a class C of trees let P(C) be the statement: every T ⊆ κ⁺ that is not negligible
contains all points of a good tree η ∈ C such that {b ∈ T : b is red to η} is not negligible. We use the class H_n of the
trees all of whose branches have length n, the class U of the trees (d, (c_i)) such that for every m cofinally many c_i lie
in some H_n with n ≥ m, and the class U₂ of the trees (d, (c_i)) with all c_i ∈ U.

*P(H₀) holds.* Restrict T to closed points. If for every x ∈ T only negligibly many b ∈ T were red to x, then after removing
a diagonal union we would get a blue set that is not negligible, of type κ⁺.

*Step A. Let P(C_n) hold for all n < ω and let h : κ → ω. For all closed d ∈ T, except negligibly many, there is a good tree
(d, (c_i)) with points in T and c_i ∈ C_{h(i)}.* First, for each n, for all but negligibly many d ∈ T and for every L ⊆ d of size
less than κ, there is a good η ∈ C_n with points in T, with index and top below d, such that d is red to η and, for all points
t of η and all l ∈ L, l < t and (t is red to e(l) if and only if d is). Suppose this fails, with sets L_d. By (2) we find a set
S of failing points, not negligible, on which L_d and {l ∈ L_d : d is red to e(l)} are constant. Apply P(C_n) to S and take a
point d ∈ S above the index and the top of η that is red to η. This is a contradiction. Now choose c_i by recursion on i < κ,
where L consists of the first i points of an enumeration of d in type κ and of the tops chosen before.

*Step B. Let C be H_n with n ≥ 1, or U. Let T not be negligible, and for each d ∈ T let H_d ∈ C be a good tree with top d. Then
there is a good η ∈ C, thinner than some H_d, such that {b ∈ T : b is red to η} is not negligible.*

For η ∈ C let J(η) be the following ideal. If C = H_n, it consists of the sets that are small on η. If C = U and η = (d, (c_i)), it
consists of the sets X for which there is m such that, for all sufficiently large i, X is small on c_i if c_i lies in some H_n
with n ≥ m. In both cases J(η) contains all sets that are small on η and does not contain the set of all points. Write Bl(b) for
the set of points that are blue to b. We need:

(5) *If η ∈ C is good, Y ∉ J(η), V is not negligible and Bl(b) ∩ Y ∈ J(η) for all b ∈ V, then there is a good η' ∈ C, thinner than η,
such that {b ∈ V : b is red to η'} is not negligible.* For H_n pass at every node to the subtrees on which Y is not small. For U the number m depends on
b; by (1) one m serves for a set of b ∈ V that is not negligible; choose a subsequence of trees c_i of heights at least m and
unbounded, on which Y is not small, and thin each of them as before.

If for some d ∈ T the set of b ∈ T with Bl(b) ∈ J(H_d) is not negligible, use (5) with Y = κ⁺. Otherwise, by a diagonal union, there is
T' ⊆ T, not negligible, with Bl(b) ∉ J(H_d) for all b ∈ T' and all d < b in T. By (2), as in step A, there are a ∈ T' and points
γ_i ∈ T' below a (i < κ) that converge to a in the sense of A2. Call X *positive* if X ∩ Bl(a) ∉ J(H_{γ_i}) for cofinally many i.

(6) *If a < b < b' and {b, b'} is blue, then Bl(b) ∩ Bl(b') is not positive.* Otherwise choose z_k ∈ Bl(a) ∩ Bl(b) ∩ Bl(b') below a
by recursion on k < κ such that z_j < z_k and {z_j, z_k} is blue for j < k. This is possible: z_j is blue to a, so by convergence to
γ_i for all large i, and by (4) to almost all points of H_{γ_i}; and for cofinally many i the set Bl(a) ∩ Bl(b) ∩ Bl(b') is not
covered, within H_{γ_i}, by the union of fewer than κ small sets. The points z_k together with b and b' form a blue set of type
κ+2.

(7) *There are a positive X and a set V ⊆ T', not negligible, such that X ∩ Bl(b) is not positive for all b ∈ V.* If Bl(b) is not
positive for a set of b ∈ T' that is not negligible, take X = κ⁺; it is positive because a ∈ T'. Otherwise D = {b ∈ T' : a < b, Bl(b)
positive} is not negligible. If every b ∈ D were blue to only negligibly many b' > b in D, a diagonal union would leave a red set
that is not negligible. So some b ∈ D is blue to a set V of points b' > b in D that is not negligible. Take X = Bl(b) and use (6).

For b ∈ V there is i < κ with X ∩ Bl(a) ∉ J(H_{γ_i}) and Bl(b) ∩ X ∩ Bl(a) ∈ J(H_{γ_i}). By (1) one i serves for a set of b ∈ V that is
not negligible, and (5) with Y = X ∩ Bl(a) proves step B.

Steps A and B give P(H_{n+1}) from P(H_n), and P(U) from all P(H_n), with a function h that takes every value cofinally often. Step A
with C_n = U gives a good tree N ∈ U₂.

**A4. The red set.** In κ steps choose trees among N, its subtrees, their subtrees, and so on, starting with N, such that

(8) if u and v are chosen and top(u) < top(v), then top(v) is strongly red to u;

(9) for every chosen (d, (c_i)) and every m, cofinally many c_i are chosen, and if cofinally many c_i lie in some H_n with n ≥ m,
then cofinally many such c_i are chosen.

Let (d, (c_i)) be chosen and let u be one of the fewer than κ trees chosen so far. It suffices that (8) holds for u and c_i, for all
large i. If top(u) < d, there is l < d such that u is thinner than e(l) and d is red to e(l); by convergence, for large i, top(c_i)
is above l and top(u) and is red to e(l). If top(u) = d, use that d is strongly red to c_i. If d < top(u), then (d, (c_i)) is thinner
than a tree with index below top(u) to which top(u) is red; as top(u) is closed, the subtrees of that tree also have index
below top(u), and top(u) is red to all of them from some place on.

By (8) the chosen leaves form a red set. The leaves of a chosen tree in H_n have type at least κ^n, by induction on n, since the
subtrees are placed one after the other. For a chosen tree in U, between any place and a later one there are chosen subtrees of
type at least κ^m for every m; as κ is uncountable, one later place serves for all m, so this part has type at least κ^ω, and
the tree has type at least κ^ω·κ = κ^{ω+1}. So the leaves chosen below N have type at least κ^{ω+2}, a contradiction. ∎

## References

Opened:

* [R] Erdős Problem a Day, working report on Problem 1172, 28 July 2026, https://erdosproblemaday.com/report/1172
* [T] tokengr1nder, Erdos1172, 20–21 November 2026, https://github.com/tokengr1nder/Erdos1172 (text, file headers and the
  lemma quoted in section 0; not compiled by us)
* [L] lefttosolve2/open-math-agents, `proofs/erdos-1172.lean`, commit abfbdd8e of 21 December 2026,
  https://github.com/lefttosolve2/open-math-agents (2,305 lines; `main_proof`, line 2297, states parts 1, 2 and 3 under GCH
  without a further hypothesis; not compiled by us)
* [D] DotCSV, A negative partition relation at the second uncountable cardinal, 18 December 2026,
  https://github.com/dotcsv/ErdosProblems (Problem 1170), and https://erdosproblemaday.com/submission/czza6n (marked
  VERIFIED on 19 December 2026; its Lean proof was replayed there on 20 December)
* J. E. Baumgartner, A. Hajnal, S. Todorčević, Extensions of the Erdős–Rado theorem, 1993,
  https://arxiv.org/abs/math/9311207
* S. Garti, Bipartite graphs and monochromatic squares, https://arxiv.org/abs/1812.05295
* M. Eskew, Y. Hayut, Dense ideals, https://arxiv.org/abs/2410.14359 (introduction)
* plasma-ai, index page of Problem 1172 and library cards on Laver 1982, https://github.com/plasma-ai/erdos
* The Formal Conjectures Authors, file 1172.lean, https://github.com/google-deepmind/formal-conjectures

Quoted through the above, not opened:

* P. Erdős, R. Rado, A partition calculus in set theory, Bull. Amer. Math. Soc. 62 (1956), 427–489.
* P. Erdős, A. Hajnal, Unsolved and solved problems in set theory, Proc. Sympos. Pure Math. 25 (1974), 269–287.
* R. Laver, An (ℵ₂, ℵ₂, ℵ₀)-saturated ideal on ω₁, Logic Colloquium '80, North-Holland (1982), 173–180.
* M. Foreman, A. Hajnal, A partition relation for successors of large cardinals, Math. Ann. 325 (2003), 583–623.
