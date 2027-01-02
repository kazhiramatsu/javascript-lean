namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × StatementPair.Program :=
  statementPair% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : StatementPair.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : StatementPair.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : StatementPair.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, StatementPair.Pass strict (script strict raw) :=
  StatementPair.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, PairRun.Source strict (script strict raw) :=
  fun strict => PairRun.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
