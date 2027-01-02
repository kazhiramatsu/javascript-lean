namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayPrimitive.Tokens × ArrayPrimitive.Program :=
  arrayPrimitiveSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayPrimitive.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayPrimitive.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayPrimitive.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayPrimitive.Pass false strict (script strict raw) :=
  ArrayPrimitive.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ArrayPrimitive.lexAll ArrayPrimitive.parse strict (script strict raw) (ArrayPrimitiveVM.Checked false) :=
  fun strict _ w =>
    (ArrayPrimitiveVM.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
