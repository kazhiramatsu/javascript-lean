namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayFlatLike.Tokens × ArrayFlatLike.Program :=
  arrayFlatLikeCompareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayFlatLike.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayFlatLike.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayFlatLike.verify true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayFlatLike.Pass true strict (script strict raw) :=
  ArrayFlatLike.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ArrayFlatLike.Pass true strict (script strict raw) ∧
    ArraySegment.Client ArrayFlatLike.lexAll ArrayFlatLike.parse
      (fun _ => some ArrayFlatLike.initial) FlatLike.program
      strict (script strict raw) header body proposal.2 :=
  fun strict => ⟨proved strict,
    ArraySegment.client strict bind comment lex parse
      (FlatLike.replay (helper := true) proposal.2 evaluated)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
