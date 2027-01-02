namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayConcatItems.Tokens × ArrayConcatItems.Program :=
  arrayConcatItemsCompareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayConcatItems.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayConcatItems.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayConcatItems.verify .compare proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayConcatItems.Pass .compare strict (script strict raw) :=
  ArrayConcatItems.passBoth (profile := .compare) (fun _ => trivial) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayConcatItems.Pass .compare strict (script strict raw) ∧
    ArraySegment.Client ArrayConcatItems.lexAll ArrayConcatItems.parse
      (fun p => some p.begin) ConcatArguments.program
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (ConcatArguments.replay (label := .compare) proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
