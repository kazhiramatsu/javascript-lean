namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : WhiteLex.Tokens × GlobalTop.Program :=
  globalTop% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GlobalTop.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : GlobalTop.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GlobalTop.approved (some false) proposal.2 = true := by kernel_rfl
theorem proved : GlobalTop.Pass (some false) false (script false raw) :=
  GlobalTop.verified bind comment lex parse evaluated false (.inr rfl)

theorem composed : GlobalTopComposition.Pass (some false) false (script false raw) :=
  GlobalTopComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
