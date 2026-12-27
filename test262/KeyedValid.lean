namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : KeyedValid.Parts × KeyedValid.Program :=
  keyedValidSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem source : body = proposal.1.source := by kernel_rfl
theorem parse : KeyedValid.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, KeyedValid.Pass strict (script strict raw) :=
  KeyedValid.passBoth bind comment source parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
