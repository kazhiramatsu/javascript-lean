namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × ArrayLengthRestore.Program := arrayLengthRestoreSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayLengthRestore.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayLengthRestore.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : ArrayLengthRestore.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayLengthRestore.Pass strict (script strict raw) :=
  ArrayLengthRestore.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayLengthRestore.lexAll ArrayLengthRestore.parse strict (script strict raw) LengthRestore.Seen :=
  fun strict _ _ _ sys s =>
    (LengthRestore.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
