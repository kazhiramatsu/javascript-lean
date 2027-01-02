namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayFlat.Tokens × ArrayFlat.Program :=
  arrayFlatCompareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayFlat.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayFlat.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayFlat.verify .compare proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayFlat.Pass .compare strict (script strict raw) :=
  ArrayFlat.passBoth bind comment lex parse evaluated (by intro h; cases h)

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayFlat.Pass .compare strict (script strict raw) ∧
    ArraySegment.Client ArrayFlat.lexAll ArrayFlat.parse
      (fun _ => some ArrayFlat.initial) (FlatCalls.program .compare)
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (FlatCalls.replay (f := .compare) proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
