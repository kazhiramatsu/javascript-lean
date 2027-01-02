namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySizeOrder.Tokens × ArraySizeOrder.Program :=
  arraySizeOrderHintsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArraySizeOrder.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArraySizeOrder.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArraySizeOrder.verify true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArraySizeOrder.Pass true strict (script strict raw) :=
  ArraySizeOrder.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (s : W),
    Accepted sys s ArraySizeOrder.lexAll ArraySizeOrder.parse strict (script strict raw) (LengthOrder.Observed true) :=
  fun strict _ _ _ sys s =>
    (LengthOrder.file (sys := sys) (world := s)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
