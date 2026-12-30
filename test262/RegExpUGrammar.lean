namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"

theorem bind : raw = header ++ body := regExpFragmentBind% "Case0"
theorem comment : headerOK header = true := by kernel_rfl
theorem spelling : RegExpNameParts.Spells (regExpFragmentList% "Case0") body :=
  regExpFragmentLink% "Case0"

theorem proved : ∀ strict, RegExpUGrammar.SegmentedPass strict (script strict raw) :=
  regExpGrammarSegments% "Case0" raw header body bind comment spelling

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
