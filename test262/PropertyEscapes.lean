namespace Case0
open JsProof.RegExp.Property
open JsProof.Test262.PropertyEscapes

def code : Nat := SLOT
def header := include_str "Case0.header"
SEGMENTS
def raw := header ++ (includedText ++ excludedText)
theorem trivia : headerOK header = true := by kernel_rfl
theorem valid : (Program.mk code included excluded).check = true := by kernel_rfl
theorem proved : ∀ strict, PropertyEscapes.Pass strict (script strict raw) :=
  PropertyEscapes.pass (id := code) (a := included) (b := excluded)
    trivia includedSpelling excludedSpelling valid
theorem composed : ∀ strict, PropertyEscapes.Composition.Pass strict (script strict raw) :=
  fun mode => PropertyEscapes.Composition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
