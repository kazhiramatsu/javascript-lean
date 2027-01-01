namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Classes.FieldEval.Tokens × Classes.FieldEval.Program :=
  classEvalSnapshot% "Case0.body"

def required : Classes.FieldEval.Modes := .REQUIRED

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Classes.FieldEval.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Classes.FieldEval.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check required = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true →
    Classes.FieldEval.Pass strict (script strict raw) :=
  Classes.FieldEval.pass bind comment lex parse evaluated

theorem composed : ∀ strict, required.includes strict = true →
    Classes.FieldFlow.Pass strict (script strict raw) :=
  fun mode allowed => Classes.FieldFlow.pass_iff.mpr (proved mode allowed)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
