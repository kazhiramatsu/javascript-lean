namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABMapSpecies.Staged.Certificate body :=
  typedRABMapSpeciesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABMapSpecies.Staged.Pass strict (script strict raw) :=
  TypedRABMapSpecies.Staged.passBoth proposal bind comment

theorem composed : ∀ strict, ResizeMapSpecies.Pass strict (script strict raw) :=
  fun mode => ResizeMapSpecies.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
