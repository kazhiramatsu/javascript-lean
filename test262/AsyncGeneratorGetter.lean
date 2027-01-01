namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncGeneratorGetter.Tokens × AsyncGeneratorGetter.Program :=
  asyncGeneratorGetterSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncGeneratorGetter.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncGeneratorGetter.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncGeneratorGetter.Pass strict (script strict raw) :=
  AsyncGeneratorGetter.pass bind comment lex parse evaluated

theorem returnProtocol : ∀ strict, AsyncGeneratorDrain.Checked strict (script strict raw) :=
  fun strict => AsyncGeneratorDrain.checked_iff.mpr (proved strict)

theorem composed : ∀ strict, AsyncGetterComposition.Pass strict (script strict raw) :=
  fun mode => AsyncGetterComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.returnProtocol
#eval echo Case0.raw
