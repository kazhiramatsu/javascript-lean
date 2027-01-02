namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorShape.Tokens × IteratorShape.Program :=
  iteratorShapeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorShape.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorShape.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, IteratorShape.Pass strict (script strict raw) :=
  IteratorShape.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorShapeScript.Script strict (script strict raw) :=
  fun strict => IteratorShapeScript.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
