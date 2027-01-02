namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List LiteralScripts.Statement := literalSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : LiteralScripts.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : LiteralScripts.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : LiteralScripts.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, LiteralScripts.Pass strict (script strict raw) :=
  LiteralScripts.pass bind comment lex parse (by intro e; cases e) evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w LiteralScripts.lexAll LiteralScripts.parse strict (script strict raw)
      ArrayLiteralVM.Checked :=
  fun strict _ w =>
    (ArrayLiteralVM.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
