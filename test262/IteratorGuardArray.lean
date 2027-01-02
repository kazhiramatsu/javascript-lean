namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorGuard.Tokens × IteratorGuard.Program :=
  iteratorGuardSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorGuard.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorGuard.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, IteratorGuard.Pass true strict (script strict raw) :=
  IteratorGuard.passBoth (helper := true) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorGuardScript.Script true strict (script strict raw) :=
  fun strict => IteratorGuardScript.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
