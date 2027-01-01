namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncPromiseMixed.Tokens × AsyncPromiseMixed.File := asyncPromiseMixedHelperSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncPromiseMixed.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncPromiseMixed.parse true proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncPromiseMixed.Pass true strict (script strict raw) :=
  AsyncPromiseMixed.pass bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncPromiseMixedComposition.Pass true strict (script strict raw) :=
  fun mode => AsyncPromiseMixedComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
