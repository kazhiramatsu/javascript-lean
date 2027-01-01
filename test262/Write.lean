namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def required : Destructuring.Write.Modes := .REQUIRED
def proposal : Destructuring.Write.Tokens × Destructuring.Write.Program := writeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Destructuring.Write.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Destructuring.Write.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.all required HELPERS = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true →
    Destructuring.Write.Pass HELPERS strict (script strict raw) :=
  Destructuring.Write.pass bind comment lex parse evaluated

theorem composed : ∀ strict, required.includes strict = true →
    AssignmentComposition.Pass HELPERS strict (script strict raw) :=
  fun mode active => AssignmentComposition.pass_iff.mpr (proved mode active)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
