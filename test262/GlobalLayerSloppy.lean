namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : WhiteLex.Tokens × GlobalLayer.Program :=
  globalLayer% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GlobalLayer.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : GlobalLayer.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GlobalLayer.approved (some false) proposal.2 = true := by kernel_rfl
theorem proved : GlobalLayer.Pass (some false) false (script false raw) :=
  GlobalLayer.verified bind comment lex parse evaluated false (.inr rfl)

theorem composed : GlobalLayerComposition.Pass (some false) false (script false raw) :=
  GlobalLayerComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
