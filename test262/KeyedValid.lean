namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List KeyedValid.Compact.Piece := keyedValidSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem source : body = KeyedValid.Segments.join
    (proposal.map KeyedValid.Compact.Piece.raw) := by kernel_rfl
theorem evaluated : KeyedValid.Segments.check [] false
    (proposal.map KeyedValid.Compact.Piece.item) = true := by kernel_rfl
theorem proved : ∀ strict, KeyedValid.Compact.Pass strict (script strict raw) :=
  KeyedValid.Compact.passBoth (pieces := proposal) bind comment source evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
