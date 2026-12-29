namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorProxyBatch.Program × IteratorProxyBatch.Ticket :=
  iteratorProxyBatchSnapshot% "Case0.body"

def program := proposal.2.1
def cut := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProxyBatch.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProxyBatch.parse proposal.1 = some program := by kernel_rfl
theorem first : IteratorProxyBatch.prepare program = some cut.start.expand :=
  by kernel_rfl
theorem enter_a : IteratorProxyBatch.pause program
    cut.start.expand = some cut.a.expand := by kernel_rfl
theorem finish_a : IteratorProxyBatch.finish program
    cut.a.expand = some cut.one.expand := by kernel_rfl
theorem one : IteratorProxyBatch.step program cut.start.expand = some cut.one.expand :=
  IteratorProxyBatch.step_cut (p := program) enter_a finish_a
theorem enter_b : IteratorProxyBatch.pause program
    cut.one.expand = some cut.b.expand := by kernel_rfl
theorem finish_b : IteratorProxyBatch.finish program
    cut.b.expand = some cut.two.expand := by kernel_rfl
theorem two : IteratorProxyBatch.step program cut.one.expand = some cut.two.expand :=
  IteratorProxyBatch.step_cut (p := program) enter_b finish_b
theorem enter_c : IteratorProxyBatch.pause program
    cut.two.expand = some cut.c.expand := by kernel_rfl
theorem finish_c : IteratorProxyBatch.finish program
    cut.c.expand = some cut.three.expand := by kernel_rfl
theorem three : IteratorProxyBatch.step program cut.two.expand = some cut.three.expand :=
  IteratorProxyBatch.step_cut (p := program) enter_c finish_c
theorem enter_d : IteratorProxyBatch.pause program
    cut.three.expand = some cut.d.expand := by kernel_rfl
theorem finish_d : IteratorProxyBatch.finish program
    cut.d.expand = some cut.four.expand := by kernel_rfl
theorem four : IteratorProxyBatch.step program cut.three.expand = some cut.four.expand :=
  IteratorProxyBatch.step_cut (p := program) enter_d finish_d
theorem enter_e : IteratorProxyBatch.pause program
    cut.four.expand = some cut.e.expand := by kernel_rfl
theorem finish_e : IteratorProxyBatch.finish program
    cut.e.expand = some cut.five.expand := by kernel_rfl
theorem five : IteratorProxyBatch.step program cut.four.expand = some cut.five.expand :=
  IteratorProxyBatch.step_cut (p := program) enter_e finish_e
theorem finished : cut.five.pending = [] := by kernel_rfl
theorem accepted : IteratorProxyBatch.check program = true :=
  IteratorProxyBatch.replay (p := program) (c := cut) first one two three four five finished
theorem proved : ∀ strict, IteratorProxyBatch.Pass strict (script strict raw) :=
  IteratorProxyBatch.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
