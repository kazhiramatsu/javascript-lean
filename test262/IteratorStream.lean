namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorStream.Tokens × IteratorStream.Program :=
  iteratorStreamSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorStream.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorStream.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, IteratorStream.Pass false strict (script strict raw) :=
  IteratorStream.passBoth (helpers := false) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorStreamScript.Script false strict (script strict raw) :=
  fun strict => IteratorStreamScript.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
