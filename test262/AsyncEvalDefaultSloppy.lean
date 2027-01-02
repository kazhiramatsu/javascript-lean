namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncEvalDefault.Tokens × AsyncEvalDefault.Program :=
  asyncEvalDefaultReject% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncEvalDefault.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncEvalDefault.parse true proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncEvalDefault.check true proposal.2 = true := by kernel_rfl
theorem proved : AsyncEvalDefault.Pass true (script false raw) :=
  AsyncEvalDefault.pass bind comment lex parse evaluated

theorem composed : AsyncEvalDefaultComposition.Pass true (script false raw) :=
  AsyncEvalDefaultComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
