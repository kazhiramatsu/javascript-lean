namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayCopyOrder.Tokens × ArrayCopyOrder.Program :=
  arrayCopyOrderSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayCopyOrder.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayCopyOrder.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayCopyOrder.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayCopyOrder.Pass strict (script strict raw) :=
  ArrayCopyOrder.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayCopyOrder.lexAll ArrayCopyOrder.parse strict (script strict raw)
      CopyOrder.Seen :=
  fun strict _ _ _ sys s =>
    (CopyOrder.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
