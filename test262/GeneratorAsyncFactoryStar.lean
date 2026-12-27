namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncConstruct.Tokens := asyncIntrinsicSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncConstruct.lexAll body = .ok proposal := by kernel_rfl
theorem parse : AsyncIntrinsic.read AsyncIntrinsic.name proposal = some () := by kernel_rfl
theorem proved : ∀ strict, AsyncIntrinsic.Pass strict (script strict raw) :=
  AsyncIntrinsic.pass bind comment lex parse

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
