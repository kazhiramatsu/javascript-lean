namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × UriReject.Program :=
  uriReject% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : UriReject.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : UriReject.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : UriReject.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, UriReject.Pass strict (script strict raw) :=
  UriReject.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, UriFailure.Source strict (script strict raw) :=
  fun strict => UriFailure.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
