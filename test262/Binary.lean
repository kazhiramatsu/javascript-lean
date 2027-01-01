namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : BinaryScript.Tokens × BinaryScript.Program :=
  binaryScriptSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BinaryScript.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : BinaryScript.parse false proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BinaryScript.check false proposal.2 = true := by kernel_rfl
theorem strictParse : BinaryScript.parse true proposal.1 = some proposal.2 := by kernel_rfl
theorem strictEval : BinaryScript.check true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BinaryScript.Pass strict (script strict raw)
  | false => BinaryScript.pass bind comment lex parse evaluated
  | true => BinaryScript.pass bind comment lex strictParse strictEval

theorem composed : ∀ strict, BinaryComposition.Pass strict (script strict raw) :=
  BinaryComposition.promote proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
