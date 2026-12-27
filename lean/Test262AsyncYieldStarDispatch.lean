import Test262AsyncYieldStarContinue

/-!
Dispatch consumes one selected FIFO job. Unexpected payloads are outside the supported fragment. Each snapshot is taken just after the entire synchronous segment of that job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar
def handle (p : Program) (fresh : Nat) (d : Data) : Job → Transition
  | (.resumeReturn req,.fulfilled (.scalar v)) => do
    let a ← d.running req
    guard (a.round.request.method = .leave ∧ a.round.request.input = v)
    delegate p d fresh req .leave v
  | (.assimilate cap id fn index,.fulfilled (.scalar .undef)) => do
    let (result,h) ← thenableJob p.setup d.heap id fn index
    return ({d with heap := h},[.settle cap (.fulfilled (.object result))])
  | (.wrap cap req expected,.fulfilled (.scalar (.text value))) => do
    let _ ← d.running req
    guard (value = expected)
    return (d,[.settle cap (.fulfilled (wrapped req))])
  | (.inner req adapter,.fulfilled (.object id)) =>
    delegateResult p d fresh req adapter id
  | (.body req,.fulfilled (.scalar (.text value))) =>
    complete d req ⟨value,true⟩
  | (.observer req child,.fulfilled v) => observe p d fresh req child v
  | (.finish child paired,outcome) => finish d child paired outcome
  | _ => none

def dispatch (p : Program) (fresh : Nat) (d : Data) (j : Job) : Transition := do
  let (after,ops) ← handle p fresh d j
  return (after.note,ops)

theorem next_snapshot (p : Program) (n : Nat) (d : Data) (j : Job)
    {after : Data} {ops : List Op} (h : dispatch p n d j = some (after,ops)) :
    ∃ x, handle p n d j = some (x,ops) ∧ after = x.note := by
  unfold dispatch at h
  obtain ⟨⟨x,actions⟩,done,eq⟩ := AsyncEdge.bind_some h
  cases eq
  exact ⟨_,done,rfl⟩

end JsProof.Test262.AsyncYieldStar
