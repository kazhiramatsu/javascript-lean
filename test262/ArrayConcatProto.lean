namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayConcatProto.Tokens × ArrayConcatProto.Program :=
  arrayConcatProtoSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayConcatProto.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayConcatProto.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayConcatProto.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayConcatProto.Pass strict (script strict raw) :=
  ArrayConcatProto.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayConcatProto.Pass strict (script strict raw) ∧
    ArraySegment.Client ArrayConcatProto.lexAll ArrayConcatProto.parse
      (fun p => some (ArrayConcatProto.initial p.first)) ConcatWalk.Prototype.program
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (ConcatWalk.Prototype.replay proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
