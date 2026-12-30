namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × FunctionEarlyEval.Program :=
  functionEarlyEvalSnapshot% "Case0.body"
def tokens := proposal.1
def program := proposal.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : FunctionEarlyEval.lex body = .ok tokens := by kernel_rfl
theorem parse : FunctionEarlyEval.parse tokens = some program := by kernel_rfl
theorem ordinary : FunctionEarlyEval.check false program = true := by kernel_rfl
theorem injected : FunctionEarlyEval.check true program = true := by kernel_rfl
theorem proved : ∀ strict, FunctionEarlyEval.Pass strict (script strict raw)
  | false => FunctionEarlyEval.pass bind comment lex parse ordinary
  | true => FunctionEarlyEval.pass bind comment lex parse injected

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
