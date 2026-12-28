namespace Case0

def header := include_str "Case0.header"
def body := include_str "Case0.body"
-- Echo the exact expression used in the theorem for the pinned source comparison.
def raw := header ++ body
def proposal : KeyedValid.Chunks.Chunk true body := keyedValidSnapshot% "Case0.body"

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : KeyedValid.Segments.check [] false
    (proposal.pieces.map KeyedValid.Compact.Piece.item) = true := by kernel_rfl
theorem proved : ∀ strict, KeyedValid.Chunks.Pass strict (script strict raw) :=
  KeyedValid.Chunks.passBoth proposal bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
