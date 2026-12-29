namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorMethodChain.Program × IteratorRows.Grid.Checkpoints :=
  iteratorMethodChainSnapshot% "Case0.body"

def program := proposal.2.1
def cut := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorMethodChain.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorMethodChain.parse proposal.1 = some program := by kernel_rfl
open IteratorRows (step)
open IteratorRows.Grid (first row reopen rest)

def methods := program.methods
def pair := IteratorMethodChain.trial program cut.cls

theorem initial : IteratorRows.Grid.prepare IteratorMethodChain.origin methods = some (cut.cls,(cut.start methods).2) :=
  by kernel_rfl

theorem a_input : reopen methods (cut.start methods) = cut.a.start.expand := by kernel_rfl
theorem a_one : step (first pair (cut.start methods)) cut.a.start.expand = some cut.a.one.expand := by kernel_rfl
theorem a_two : step (first pair (cut.start methods)) cut.a.one.expand = some cut.a.two.expand := by kernel_rfl
theorem a_three : step (first pair (cut.start methods)) cut.a.two.expand = some cut.a.three.expand := by kernel_rfl
theorem a_four : step (first pair (cut.start methods)) cut.a.three.expand = some cut.a.four.expand := by kernel_rfl
theorem a_five : step (first pair (cut.start methods)) cut.a.four.expand = some cut.a.five.expand := by kernel_rfl
theorem a_finished : cut.a.five.pending = [] := by kernel_rfl
theorem a_row : step (row pair methods) (cut.start methods) = some (cut.second methods) :=
  IteratorRows.Grid.advance (s := cut.start methods) (c := cut.a) (f := pair)
    a_input (IteratorRows.replay (c := cut.a) a_one a_two a_three a_four a_five a_finished)

theorem b_input : reopen methods (cut.second methods) = cut.b.start.expand := by kernel_rfl
theorem b_one : step (first pair (cut.second methods)) cut.b.start.expand = some cut.b.one.expand := by kernel_rfl
theorem b_two : step (first pair (cut.second methods)) cut.b.one.expand = some cut.b.two.expand := by kernel_rfl
theorem b_three : step (first pair (cut.second methods)) cut.b.two.expand = some cut.b.three.expand := by kernel_rfl
theorem b_four : step (first pair (cut.second methods)) cut.b.three.expand = some cut.b.four.expand := by kernel_rfl
theorem b_five : step (first pair (cut.second methods)) cut.b.four.expand = some cut.b.five.expand := by kernel_rfl
theorem b_finished : cut.b.five.pending = [] := by kernel_rfl
theorem b_row : step (row pair methods) (cut.second methods) = some (cut.third methods) :=
  IteratorRows.Grid.advance (s := cut.second methods) (c := cut.b) (f := pair)
    b_input (IteratorRows.replay (c := cut.b) b_one b_two b_three b_four b_five b_finished)

theorem c_input : reopen methods (cut.third methods) = cut.c.start.expand := by kernel_rfl
theorem c_one : step (first pair (cut.third methods)) cut.c.start.expand = some cut.c.one.expand := by kernel_rfl
theorem c_two : step (first pair (cut.third methods)) cut.c.one.expand = some cut.c.two.expand := by kernel_rfl
theorem c_three : step (first pair (cut.third methods)) cut.c.two.expand = some cut.c.three.expand := by kernel_rfl
theorem c_four : step (first pair (cut.third methods)) cut.c.three.expand = some cut.c.four.expand := by kernel_rfl
theorem c_five : step (first pair (cut.third methods)) cut.c.four.expand = some cut.c.five.expand := by kernel_rfl
theorem c_finished : cut.c.five.pending = [] := by kernel_rfl
theorem c_row : step (row pair methods) (cut.third methods) = some (cut.fourth methods) :=
  IteratorRows.Grid.advance (s := cut.third methods) (c := cut.c) (f := pair)
    c_input (IteratorRows.replay (c := cut.c) c_one c_two c_three c_four c_five c_finished)

theorem d_input : reopen methods (cut.fourth methods) = cut.d.start.expand := by kernel_rfl
theorem d_one : step (first pair (cut.fourth methods)) cut.d.start.expand = some cut.d.one.expand := by kernel_rfl
theorem d_two : step (first pair (cut.fourth methods)) cut.d.one.expand = some cut.d.two.expand := by kernel_rfl
theorem d_three : step (first pair (cut.fourth methods)) cut.d.two.expand = some cut.d.three.expand := by kernel_rfl
theorem d_four : step (first pair (cut.fourth methods)) cut.d.three.expand = some cut.d.four.expand := by kernel_rfl
theorem d_five : step (first pair (cut.fourth methods)) cut.d.four.expand = some cut.d.five.expand := by kernel_rfl
theorem d_finished : cut.d.five.pending = [] := by kernel_rfl
theorem d_row : step (row pair methods) (cut.fourth methods) = some (cut.fifth methods) :=
  IteratorRows.Grid.advance (s := cut.fourth methods) (c := cut.d) (f := pair)
    d_input (IteratorRows.replay (c := cut.d) d_one d_two d_three d_four d_five d_finished)

theorem e_input : reopen methods (cut.fifth methods) = cut.e.start.expand := by kernel_rfl
theorem e_one : step (first pair (cut.fifth methods)) cut.e.start.expand = some cut.e.one.expand := by kernel_rfl
theorem e_two : step (first pair (cut.fifth methods)) cut.e.one.expand = some cut.e.two.expand := by kernel_rfl
theorem e_three : step (first pair (cut.fifth methods)) cut.e.two.expand = some cut.e.three.expand := by kernel_rfl
theorem e_four : step (first pair (cut.fifth methods)) cut.e.three.expand = some cut.e.four.expand := by kernel_rfl
theorem e_five : step (first pair (cut.fifth methods)) cut.e.four.expand = some cut.e.five.expand := by kernel_rfl
theorem e_finished : cut.e.five.pending = [] := by kernel_rfl
theorem e_row : step (row pair methods) (cut.fifth methods) = some (cut.last methods) :=
  IteratorRows.Grid.advance (s := cut.fifth methods) (c := cut.e) (f := pair)
    e_input (IteratorRows.replay (c := cut.e) e_one e_two e_three e_four e_five e_finished)

theorem exhausted : (cut.last methods).1 = [] := by kernel_rfl
theorem accepted : IteratorMethodChain.check program = true :=
  IteratorRows.Grid.replay (actions := IteratorMethodChain.trial program) (z := cut)
    initial a_row b_row c_row d_row e_row exhausted
theorem proved : ∀ strict, IteratorMethodChain.Pass strict (script strict raw) :=
  IteratorMethodChain.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
