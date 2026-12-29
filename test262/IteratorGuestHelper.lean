namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorGuestHelper.Program × IteratorGuestHelper.Checkpoints :=
  iteratorGuestHelperSnapshot% "Case0.body"

def program := proposal.2.1
def cut := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorGuestHelper.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorGuestHelper.parse proposal.1 = some program := by kernel_rfl
theorem initial : IteratorGuestHelper.setup program = some cut.first.start.expand := by kernel_rfl
theorem get_one : IteratorGuest.step (IteratorGuestHelper.trial program .next) cut.first.start.expand = some cut.first.one.expand := by kernel_rfl
theorem get_two : IteratorGuest.step (IteratorGuestHelper.trial program .next) cut.first.one.expand = some cut.first.two.expand := by kernel_rfl
theorem get_three : IteratorGuest.step (IteratorGuestHelper.trial program .next) cut.first.two.expand = some cut.first.three.expand := by kernel_rfl
theorem get_four : IteratorGuest.step (IteratorGuestHelper.trial program .next) cut.first.three.expand = some cut.first.four.expand := by kernel_rfl
theorem get_five : IteratorGuest.step (IteratorGuestHelper.trial program .next) cut.first.four.expand = some cut.first.five.expand := by kernel_rfl
theorem get_finished : cut.first.five.pending = [] := by kernel_rfl
theorem matrix : cut.second.start.pending = cut.first.start.pending := by kernel_rfl
theorem continued : cut.second.start.expand.2 = cut.first.five.expand.2 := by kernel_rfl
theorem close_one : IteratorGuest.step (IteratorGuestHelper.trial program .leave) cut.second.start.expand = some cut.second.one.expand := by kernel_rfl
theorem close_two : IteratorGuest.step (IteratorGuestHelper.trial program .leave) cut.second.one.expand = some cut.second.two.expand := by kernel_rfl
theorem close_three : IteratorGuest.step (IteratorGuestHelper.trial program .leave) cut.second.two.expand = some cut.second.three.expand := by kernel_rfl
theorem close_four : IteratorGuest.step (IteratorGuestHelper.trial program .leave) cut.second.three.expand = some cut.second.four.expand := by kernel_rfl
theorem close_five : IteratorGuest.step (IteratorGuestHelper.trial program .leave) cut.second.four.expand = some cut.second.five.expand := by kernel_rfl
theorem close_finished : cut.second.five.pending = [] := by kernel_rfl
theorem accepted : IteratorGuestHelper.check program = true :=
  IteratorGuestHelper.replay (p := program) (c := cut) initial
    (IteratorGuest.replay (c := cut.first) get_one get_two get_three get_four get_five get_finished)
    matrix continued
    (IteratorGuest.replay (c := cut.second) close_one close_two close_three close_four close_five close_finished)
theorem proved : ∀ strict, IteratorGuestHelper.Pass strict (script strict raw) :=
  IteratorGuestHelper.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
