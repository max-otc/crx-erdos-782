# A rational Jacobian proof for square grids

This argument uses OpenAI's Vojta proof at 0a7d702, specifically the rational chart estimate in `Geometry/Boundary/TruncatedCosts.lean` and `Geometry/Jacobian/IntegerBound.lean`. It does not assume uniform bounds for rational points on curves.

## Normalization

Write x₀,…,x₄ and y₀,…,y₄ for the ten distinct labels. Require every mixed rectangle ratio to be a square. This is invariant under simultaneous fractional linear changes of variable. Fix x₀=0, x₁=1 and x₂=∞. Write t for the seven remaining coordinates, rows before columns. A nonzero polynomial vanishing on this normalized locus gives a nonzero polynomial on all square grids. Clear the denominators of the normalization and multiply by the omitted diagonals and poles. Nonvanishing follows by restricting to the slice 0,1,2 and then using the inverse of t ↦ t/(2−t).

Suppose no such polynomial exists. We can specialize along an ultrafilter avoiding every nonzero polynomial, since we can avoid each finite product. Thus the tᵢ are algebraically independent in the rational ultraproduct. The sum H of their logarithmic heights tends to infinity by Northcott.

## Local charts

For each free tᵢ allow the outputs tᵢ, tᵢ−a, (tᵢ−a)/tᵢ, where a is 1 or an earlier free label. The identity chart generates every output. Their heights are bounded by 4H eventually. With derivations taking tᵢ to the standard coordinate vectors, the logarithmic Jacobian is triangular. Its diagonal entries are 1/tᵢ, 1/(tᵢ−a) and a/(tᵢ(tᵢ−a)), respectively.

For a place v write hᵢ for log of the sup norm of the homogeneous pair representing label i. Use (t,1) and (1,0). Write ℓᵢⱼ for the logarithm of the absolute value of their determinant and δᵢⱼ=hᵢ+hⱼ−ℓᵢⱼ. Let Mᵢ be the largest δ to an earlier label, zero for the three anchors.

At each free label choose an earlier point maximizing δ. For 0 or ∞ use tᵢ. Otherwise use tᵢ−a when |a|≤1 and (tᵢ−a)/tᵢ when |a|>1. Each log diagonal entry plus 2hᵢ is at least Mᵢ. Write J for the chosen Jacobian determinant.

## Finite places

In units of log p the δ are nonnegative integral distances of coincidence. For each positive depth take all nonsingleton equivalence classes at that depth. In a class with a rows and b columns, all but the earliest label contribute to the count of M. At most one fixed label occurs. The contribution to

    250 Σ M − 104 Σmixed δ + 5 Σsame δ

is 250(a+b−1) − 104ab + 5(binomial(a,2)+binomial(b,2)). It is at least 146. If there is just one class over all depths, it cannot split both colors. A rectangle across the split would have odd valuation. In the remaining cases its contribution is at least 255. Subtracting the single charge of 250 leaves at least 5 times the number of classes and hence at least 5 max M. When no class occurs all free coordinates are units and the identity chart costs zero.

## Infinite place

Put L=log 2. The chordal triangle gives min(δᵢₖ,δⱼₖ) ≤ δᵢⱼ + L and δᵢⱼ ≥ −L. For a column of maximum N, sum its five distances to the rows by keeping the running maximum. Each new distance adds the increase in that maximum plus the smaller of the distance and the old maximum. This smaller term is at most L for each of the two additional fixed rows. For a free row it is at most min(N,Mrow+L) ≤ (4N+3Mrow+3L)/7. The final maximum is at most N.

Summing over columns gives 7 Σmixed δ ≤ 15 Σ M + 100 L. The twenty same-color pairs contribute at least −100 L after weighting. As 104×100/7 + 100 < 1800, the weighted expression is at least 5 Σ M − 1800 L.

## Summing the bounds

Each label has total coefficient 5×104−4×5=500. Substituting the diagonal bounds cancels the local h terms. At each place we obtain

    (5/7) Σ hᵢ − 1800 [v=∞] log 2
      ≤ 250 (log |J| − charge) + 104 Σmixed ℓ − 5 Σsame ℓ.

The last two sums vanish globally by the product formula. OpenAI's bound with ε=1/1000 bounds the right side after summation by H/4 eventually. This contradicts H tending to infinity. The resulting polynomial obstruction applies to the three Cartesian grid reductions: `Erdos885.transfer`, `Erdos782.no_cubes` and `Erdos782.no_progressions`.
