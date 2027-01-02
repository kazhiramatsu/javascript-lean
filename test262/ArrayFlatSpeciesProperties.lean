namespace Case0

def header := include_str "Case0.header"
def body := include_str "Case0.body"
def raw := header ++ body
def proposal : ArrayFlatSpecies.Tokens × ArrayFlatSpecies.Program :=
  arrayFlatSpeciesPropertiesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayFlatSpecies.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayFlatSpecies.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayFlatSpecies.verify .properties proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayFlatSpecies.Pass .properties strict (script strict raw) :=
  ArrayFlatSpecies.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayFlatSpecies.Pass .properties strict (script strict raw) ∧
    ArraySegment.Client ArrayFlatSpecies.lexAll ArrayFlatSpecies.parse
      (fun _ => some ArrayFlatSpecies.initial) FlatSpecies.program
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (FlatSpecies.replay (f := .properties) proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
