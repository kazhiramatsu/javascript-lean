namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorNested.Tokens × IteratorNested.Program :=
  iteratorNestedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorNested.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorNested.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, IteratorNested.Pass strict (script strict raw) :=
  IteratorNested.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorNestedScript.Script strict (script strict raw) :=
  fun strict => IteratorNestedScript.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
