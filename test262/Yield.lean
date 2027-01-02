namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Destructuring.Write.Tokens × Destructuring.Yielding.Task := yieldSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Destructuring.Write.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Destructuring.Yielding.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.all = true := by kernel_rfl
theorem proved : ∀ strict, Destructuring.Yielding.Pass strict (script strict raw) :=
  Destructuring.Yielding.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w Destructuring.Write.lexAll Destructuring.Yielding.parse strict (script strict raw)
      (fun p => ∃ t, YieldAssignment.Trace strict p t) :=
  fun strict _ w =>
    (YieldAssignment.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
