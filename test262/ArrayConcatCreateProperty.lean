namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayConcatCreate.Tokens × ArrayConcatCreate.Program :=
  arrayConcatCreatePropertySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayConcatCreate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayConcatCreate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayConcatCreate.verify true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayConcatCreate.Pass true strict (script strict raw) :=
  ArrayConcatCreate.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayConcatCreate.Pass true strict (script strict raw) ∧
    ArraySegment.Client ArrayConcatCreate.lexAll ArrayConcatCreate.parse
      ConcatResult.Inherited.seed ConcatResult.Inherited.code
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (ConcatResult.Inherited.replay (helper := true) proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
