namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorHTMLDDAFilter.Program × IteratorHTMLDDAFilter.Cut :=
  iteratorHTMLDDAFilterSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorHTMLDDAFilter.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorHTMLDDAFilter.parse proposal.1 = some proposal.2.1 := by kernel_rfl
def cut := proposal.2.2
theorem start : IteratorHTMLDDAFilter.prepare proposal.2.1.first =
    some (cut.src,cut.helper,cut.ready.expand) := by kernel_rfl
theorem loop : IteratorHTMLDDAFilter.drain cut.helper cut.src 11 cut.ready.expand =
    some cut.out.expand := by kernel_rfl
theorem head : (IteratorHTMLDDAFilter.second proposal.2.1 cut.out.expand).isSome = true :=
  by kernel_rfl
theorem accepted : IteratorHTMLDDAFilter.check proposal.2.1 = true :=
  IteratorHTMLDDAFilter.replay (p := proposal.2.1) (i := cut.out)
    (IteratorHTMLDDAFilter.resumed_loop (c := cut) start loop) head
theorem proved : ∀ strict, IteratorHTMLDDAFilter.Pass strict (script strict raw) :=
  IteratorHTMLDDAFilter.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
