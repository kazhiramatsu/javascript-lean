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
theorem strictFails : FunctionEarlyEval.check true program = false := by kernel_rfl
theorem proved : FunctionEarlyEval.Pass false (script false raw) :=
  FunctionEarlyEval.pass bind comment lex parse ordinary

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
