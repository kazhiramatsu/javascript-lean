namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayCopy.Tokens × ArrayCopy.Program :=
  arrayCopyCompareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayCopy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayCopy.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayCopy.verify true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayCopy.Pass true strict (script strict raw) :=
  ArrayCopy.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayCopy.lexAll ArrayCopy.parse strict (script strict raw)
      (fun p => p.helper = true ∧ CopyTrace.Seen p) :=
  fun strict _ _ _ sys s =>
    (CopyTrace.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
