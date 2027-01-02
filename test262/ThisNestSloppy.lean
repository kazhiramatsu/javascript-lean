namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ThisNest.Program :=
  thisNest% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ThisNest.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ThisNest.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ThisNest.succeeds false proposal.2 = true := by kernel_rfl
theorem proved : ThisNest.Pass false (script false raw) :=
  ThisNest.pass_sloppy bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ThisNest.lex ThisNest.parse false (script false raw)
      (ThisPath.Result false) :=
  fun _ w =>
    (ThisPath.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
