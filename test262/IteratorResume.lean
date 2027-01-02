namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorResume.Tokens × IteratorResume.Program :=
  iteratorResumeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorResume.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorResume.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, IteratorResume.Pass strict (script strict raw) :=
  IteratorResume.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorResumeScript.Script strict (script strict raw) ∧
    IteratorResumeScript.Checked strict (script strict raw) :=
  fun strict => ⟨IteratorResumeScript.file.mp (proved strict),
    IteratorResumeScript.checked (lexedWith _ bind comment lex strict) parse evaluated⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
