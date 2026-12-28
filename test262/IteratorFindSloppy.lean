namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorFind.Tokens × IteratorFind.Program :=
  iteratorFindSloppySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorFind.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorFind.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check false = true := by kernel_rfl
theorem proved : IteratorFind.Pass false (script false raw) :=
  IteratorFind.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
