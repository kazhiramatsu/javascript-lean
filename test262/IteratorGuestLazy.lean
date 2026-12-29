namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorGuestLazy.Program × IteratorGuest.Ticket :=
  iteratorGuestLazySnapshot% "Case0.body"

def program := proposal.2.1
def cut := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorGuestLazy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorGuestLazy.parse proposal.1 = some program := by kernel_rfl
theorem first : IteratorGuest.matrix IteratorForeign.home program.rows = some cut.start.expand := by kernel_rfl
theorem one : IteratorGuest.step (IteratorGuestLazy.run program) cut.start.expand = some cut.one.expand := by kernel_rfl
theorem two : IteratorGuest.step (IteratorGuestLazy.run program) cut.one.expand = some cut.two.expand := by kernel_rfl
theorem three : IteratorGuest.step (IteratorGuestLazy.run program) cut.two.expand = some cut.three.expand := by kernel_rfl
theorem four : IteratorGuest.step (IteratorGuestLazy.run program) cut.three.expand = some cut.four.expand := by kernel_rfl
theorem five : IteratorGuest.step (IteratorGuestLazy.run program) cut.four.expand = some cut.five.expand := by kernel_rfl
theorem finished : cut.five.pending = [] := by kernel_rfl
theorem accepted : IteratorGuestLazy.check program = true :=
  IteratorGuestLazy.replay (p := program) (c := cut) first
    (IteratorGuest.replay (c := cut) one two three four five finished)
theorem proved : ∀ strict, IteratorGuestLazy.Pass strict (script strict raw) :=
  IteratorGuestLazy.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
