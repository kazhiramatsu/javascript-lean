namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × FunctionNew.Program :=
  ordinaryNewProperty% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : FunctionNew.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : FunctionNew.read .properties proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : FunctionNew.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, FunctionNew.Pass .properties strict (script strict raw) :=
  FunctionNew.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, FunctionNewComposition.Pass .properties strict (script strict raw) :=
  fun mode => FunctionNewComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
