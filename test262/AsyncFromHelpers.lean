namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncFromHelpers.Tokens × AsyncFromHelpers.Program :=
  asyncFromHelpersSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncFromHelpers.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncFromHelpers.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncFromHelpers.Pass strict (script strict raw) :=
  AsyncFromHelpers.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncFromHelpers.lexAll AsyncFromHelpers.parse strict (script strict raw)
      (fun p => ∃ s js t, Helper.Path w p s js t) :=
  fun strict _ w =>
    (Helper.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
