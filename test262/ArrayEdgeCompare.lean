namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayEdge.Tokens × ArrayEdge.Program :=
  arrayEdgeCompareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayEdge.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayEdge.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayEdge.verify true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayEdge.Pass true strict (script strict raw) :=
  ArrayEdge.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArrayEdge.lexAll ArrayEdge.parse strict (script strict raw)
      (fun p => true = p.helper ∧ CallbackEdge.Seen p) :=
  fun strict _ _ _ sys s =>
    (CallbackEdge.file (sys := sys) (s := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
