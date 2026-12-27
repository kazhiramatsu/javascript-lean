namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def required : Destructuring.Write.Modes := .REQUIRED
def proposal : AsyncPromiseReaction.Tokens × AsyncPromiseReaction.Program :=
  asyncPromiseReactionHelperSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncPromiseReaction.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncPromiseReaction.parse true proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncPromiseReaction.check required proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true → AsyncPromiseReaction.Pass true strict (script strict raw) :=
  AsyncPromiseReaction.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
