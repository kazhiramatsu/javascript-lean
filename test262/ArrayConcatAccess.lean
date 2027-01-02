namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayConcatAccess.Tokens × ArrayConcatAccess.Program :=
  arrayConcatAccessSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayConcatAccess.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayConcatAccess.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayConcatAccess.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayConcatAccess.Pass strict (script strict raw) :=
  ArrayConcatAccess.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayConcatAccess.Pass strict (script strict raw) ∧
    ArraySegment.Client ArrayConcatAccess.lexAll ArrayConcatAccess.parse
      (fun _ => some ArrayConcatAccess.initial) ConcatPhases.Logs.pair
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (ConcatPhases.Logs.replay proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
