namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorHTMLDDA.Program × IteratorHTMLDDA.Ticket :=
  iteratorHTMLDDASnapshot% "Case0.body"
def program := proposal.2.1
def cut := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorHTMLDDA.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorHTMLDDA.parse proposal.1 = some program := by kernel_rfl
theorem one : IteratorHTMLDDA.block 4 (IteratorHTMLDDA.start program) =
    some cut.one.expand := by kernel_rfl
theorem two : IteratorHTMLDDA.block 4 cut.one.expand = some cut.two.expand := by kernel_rfl
theorem three : IteratorHTMLDDA.block 4 cut.two.expand = some cut.three.expand := by kernel_rfl
theorem four : IteratorHTMLDDA.block 4 cut.three.expand = some cut.four.expand := by kernel_rfl
theorem five : IteratorHTMLDDA.block 4 cut.four.expand = some cut.five.expand := by kernel_rfl
theorem six : IteratorHTMLDDA.block 4 cut.five.expand = some cut.six.expand := by kernel_rfl
theorem finished : cut.six.pending = [] := by kernel_rfl
theorem accepted : IteratorHTMLDDA.check program = true :=
  IteratorHTMLDDA.replay (p := program) (c := cut) one two three four five six finished
theorem proved : ∀ strict, IteratorHTMLDDA.Pass strict (script strict raw) :=
  IteratorHTMLDDA.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
