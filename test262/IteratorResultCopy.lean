namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorResultCopy.Program × IteratorResultCopy.Checkpoints :=
  iteratorResultCopySnapshot% "Case0.body"

def program := proposal.2.1
def cut := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorResultCopy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorResultCopy.parse proposal.1 = some program := by kernel_rfl
theorem initial : IteratorResultCopy.setup program = some (cut.context,cut.ticket.start.expand.2) :=
  by kernel_rfl
theorem methods : cut.ticket.start.pending = program.methods := by kernel_rfl
theorem one : IteratorRows.step (IteratorResultCopy.run program.source cut.context) cut.ticket.start.expand = some cut.ticket.one.expand := by kernel_rfl
theorem two : IteratorRows.step (IteratorResultCopy.run program.source cut.context) cut.ticket.one.expand = some cut.ticket.two.expand := by kernel_rfl
theorem three : IteratorRows.step (IteratorResultCopy.run program.source cut.context) cut.ticket.two.expand = some cut.ticket.three.expand := by kernel_rfl
theorem four : IteratorRows.step (IteratorResultCopy.run program.source cut.context) cut.ticket.three.expand = some cut.ticket.four.expand := by kernel_rfl
theorem five : IteratorRows.step (IteratorResultCopy.run program.source cut.context) cut.ticket.four.expand = some cut.ticket.five.expand := by kernel_rfl
theorem finished : cut.ticket.five.pending = [] := by kernel_rfl
theorem accepted : IteratorResultCopy.check program = true :=
  IteratorResultCopy.replay (p := program) (q := cut) initial methods
    (IteratorRows.replay (c := cut.ticket) one two three four five finished)
theorem proved : ∀ strict, IteratorResultCopy.Pass strict (script strict raw) :=
  IteratorResultCopy.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
