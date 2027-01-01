namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncSourceText.Stream × AsyncSourceText.Program :=
  asyncSourceTextSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncSourceText.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncSourceText.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncSourceText.checkFor .dynamic proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncSourceText.Pass .dynamic strict (script strict raw) :=
  AsyncSourceText.pass bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncSourceTextComposition.Pass .dynamic strict (script strict raw) :=
  fun mode => AsyncSourceTextComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
