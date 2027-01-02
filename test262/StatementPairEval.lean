namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × StatementPairEval.Program :=
  statementPairEval% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : StatementPairEval.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : StatementPairEval.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : StatementPairEval.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, StatementPairEval.Pass strict (script strict raw) :=
  StatementPairEval.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, PairEval.Source strict (script strict raw) :=
  fun strict => PairEval.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
