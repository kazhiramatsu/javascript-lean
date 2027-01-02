namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × HTMLDDAFrom.Program := htmlDDAFromSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : HTMLDDAFrom.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : HTMLDDAFrom.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem branch : proposal.2.branch = .array := by kernel_rfl
theorem accepted : HTMLDDAFrom.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, HTMLDDAFrom.Pass .array strict (script strict raw) :=
  HTMLDDAFrom.pass bind comment lex parse branch accepted

theorem composed : ∀ strict, HTMLDDAFromComposition.Pass .array strict (script strict raw) :=
  fun mode => HTMLDDAFromComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
