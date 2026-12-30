namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ScriptReceiver.Program :=
  scriptReceiver% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ScriptReceiver.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ScriptReceiver.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ScriptReceiver.approved .dynamic proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ScriptReceiver.Pass .dynamic strict (script strict raw) :=
  fun strict => ScriptReceiver.verified bind comment lex parse evaluated strict rfl

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
