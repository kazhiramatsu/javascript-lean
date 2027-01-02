namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : LiteralMethod.Tokens × LiteralMethod.Program :=
  literalMethod% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : LiteralMethod.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : LiteralMethod.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : LiteralMethod.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, LiteralMethod.Pass strict (script strict raw) :=
  LiteralMethod.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, Accepted JsProof.Flow.Linear.machine LiteralMethod.initial
      LiteralMethod.lex LiteralMethod.parse strict (script strict raw)
      (fun p => ∃ r t, AsyncMachine.Ends (LiteralPlan.program strict p) LiteralMethod.initial r t) :=
  fun strict => LiteralPlan.file.mpr (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
