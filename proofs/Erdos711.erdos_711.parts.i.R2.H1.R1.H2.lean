import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H1_R1

-- Credit: @Squee451

/-!
# Finite Hall Selection Bridge (`Erdos711.erdos_711.parts.i.R2.H1.R1.H2`)

Combines the lower bound `interval_multiples_card` on small subfamilies (`S.card ≤ (L - 1) / n`)
with the large-subfamily Hall neighborhood hypothesis (`(L - 1) / n < S.card`) via
`Finset.all_card_le_biUnion_card_iff_existsInjective'` to produce an injective divisibility
choice across `(m, m + L)` on `D`.
-/

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.H2 :=
  OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.interval_large_hall
