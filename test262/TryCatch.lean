namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TryCatch.Program :=
  tryCatch% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TryCatch.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TryCatch.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TryCatch.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TryCatch.Pass strict (script strict raw) :=
  TryCatch.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, TryCatchComposition.Pass strict (script strict raw) :=
  fun mode => TryCatchComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
