namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Classes.PrivateGenerator.Tokens × Classes.PrivateGenerator.Program :=
  privateGeneratorSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Classes.PrivateGenerator.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Classes.PrivateGenerator.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check HELPERS = true := by kernel_rfl
theorem proved : ∀ strict, Classes.PrivateGenerator.Pass HELPERS strict (script strict raw) :=
  Classes.PrivateGenerator.pass HELPERS bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncElementsComposition.PrivateMethods.Pass HELPERS strict (script strict raw) :=
  fun mode => AsyncElementsComposition.PrivateMethods.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
