namespace Case0

def header := include_str "Case0.header"
def proposal : KeyedValid.Chunks.Source true := keyedValidSnapshot% "Case0.body"
def body := proposal.body
-- Echo the exact expression used in the theorem for the pinned source comparison.
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : KeyedValid.Segments.check [] false
    (proposal.tree.pieces.map KeyedValid.Compact.Piece.item) = true := by kernel_rfl
theorem proved : ∀ strict, KeyedValid.Chunks.Pass strict (script strict raw) :=
  KeyedValid.Chunks.passBoth proposal.tree bind comment evaluated

theorem composed : ∀ strict, KeyedValidComposition.Pass strict (script strict raw) :=
  fun mode => KeyedValidComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
