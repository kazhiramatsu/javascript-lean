namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : PromiseDictionarySurface.Tokens × PromiseDictionarySurface.Program :=
  promiseDictionarySurfaceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : PromiseDictionarySurface.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : PromiseDictionarySurface.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : PromiseDictionarySurface.verify .construct proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, PromiseDictionarySurface.Pass .construct strict (script strict raw) :=
  PromiseDictionarySurface.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
