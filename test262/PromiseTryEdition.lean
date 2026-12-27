namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : PromiseTry.Tokens × AsyncPromiseTry.Family := promiseEditionSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : PromiseTry.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : PromiseTry.Boundary.read proposal.1 = some (proposal.2,[]) := by kernel_rfl
theorem outside : PromiseTry.parse proposal.1 = none := by kernel_rfl
theorem outsideAsync : AsyncPromiseTry.parse false proposal.1 = none := by kernel_rfl
theorem diagnostic : ∀ strict, PromiseTry.Boundary.Difference strict (script strict raw) proposal.2 :=
  PromiseTry.Boundary.difference bind comment lex parse

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
