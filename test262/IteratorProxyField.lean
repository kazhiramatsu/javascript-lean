namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorProxyField.Program × IteratorProxyField.Ticket :=
  iteratorProxyFieldSnapshot% "Case0.body"

def program := proposal.2.1
def cut := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProxyField.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProxyField.parse proposal.1 = some program := by kernel_rfl
theorem first : IteratorProxyField.begin program = some (cut.graph,cut.helper,cut.start.expand) :=
  by kernel_rfl
theorem one : IteratorProxyField.tick cut.graph program.limit cut.helper
    cut.start.expand = some cut.one.expand := by kernel_rfl
theorem two : IteratorProxyField.tick cut.graph program.limit cut.helper
    cut.one.expand = some cut.two.expand := by kernel_rfl
theorem three : IteratorProxyField.tick cut.graph program.limit cut.helper
    cut.two.expand = some cut.three.expand := by kernel_rfl
theorem four : IteratorProxyField.tick cut.graph program.limit cut.helper
    cut.three.expand = some cut.four.expand := by kernel_rfl
theorem five : IteratorProxyField.tick cut.graph program.limit cut.helper
    cut.four.expand = some cut.five.expand := by kernel_rfl
theorem finalLog : IteratorProxyField.last program cut = some program.goal := by kernel_rfl
theorem accepted : IteratorProxyField.check program = true :=
  IteratorProxyField.replay (p := program) (c := cut) first one two three four five finalLog
theorem proved : ∀ strict, IteratorProxyField.Pass strict (script strict raw) :=
  IteratorProxyField.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
