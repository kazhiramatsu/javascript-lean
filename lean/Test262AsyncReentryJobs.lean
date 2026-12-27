import Test262AsyncReentryStart

/-!
Under the default Promise.prototype.then, a fulfillment-only catch is a
pass-through job and does not invoke $DONE. Unsupported receivers and
failed assertions fail closed. The explicit Test262Error branch caused
by an empty assignment produces a rejected handler promise instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (ended)

/-- Each reaction must actually be run for the promise of the request
    whose response it inspects. Object identity alone does not supply
    the value and done fields of an iterator result. -/
def delivered (a : Actor) (id : Nat) (out : Async.Outcome) : Option Response := do
  let r ← a.queue.find id
  guard (out = r.result id)
  pure r

def success (dst : Nat) : Op := .settle dst (.fulfilled Async.undef)

def failure (dst : Nat) : Op := .settle dst (.rejected (.testError dst))

def inspectResult (p : Program) (a : Actor) (out : Async.Outcome) (dst : Nat) : Transition := do
  let r ← delivered a 0 out
  match p,r with
  | .one _ true,.item (.scalar v) done =>
    pure ({a with checks := a.checks ++ shape (.primitive v) done},[success dst])
  | .message text,.reject (.object 1) =>
    let (raises,heap) ← write a.heap text
    let s := {a with heap := heap,assignments := a.assignments ++ [text]}
    pure (s,[if raises then failure dst else success dst])
  | .message _,.item .. => pure (a,[failure dst])
  | _,_ => none

def first (p : Program) (fresh : Nat) (a : Actor) (out : Async.Outcome)
    (dst : Nat) : Transition := do
  let .nested _ _ _ test _ := p | none
  let .item val done ← delivered a 0 out | none
  let checked := resultFields a val done test
  guard (checked.checks.all id)
  let (s,ops) ← submitLast checked fresh
  pure (s,ops ++ watch fresh (fresh+1) (.last fresh (fresh+1)) ++ [success dst])

def middle (p : Program) (a : Actor) (out : Async.Outcome) (dst : Nat) : Transition := do
  let .nested _ i _ _ _ := p | none
  let r ← delivered a 1 out
  match i,r with
  | .returning _ test,.item val done =>
    let checked := resultFields {a with checks := a.checks ++ [a.ready]} val done test
    guard (checked.checks.all id)
    pure (checked,[success dst])
  | .throwing _,.reject e =>
    pure ({a with caught := some e,order := a.order+1},[success dst])
  | .throwing _,.item .. =>
    pure ({a with reports := a.reports ++ [.testError dst]},[success dst])
  | _,_ => none

def last (p : Program) (a : Actor) (out : Async.Outcome) (request dst : Nat) : Transition := do
  let .nested _ _ _ _ test := p | none
  let .item val done ← delivered a request out | none
  let checked := resultFields a val done test
  guard (checked.checks.all id)
  pure (checked,[success dst])

def report (a : Actor) (dst : Nat) (v : Async.Value) : Transition :=
  some ({a with reports := a.reports ++ [v]},[success dst])

def dispatch (p : Program) (fresh : Nat) (a : Actor) : Async.Job Task → Transition
  | (.awaitValue id k,out) => continueAt p fresh a id k out
  | (.inspect dst,out) => inspectResult p a out dst
  | (.first dst,out) => first p fresh a out dst
  | (.middle dst,out) => middle p a out dst
  | (.last id dst,out) => last p a out id dst
  | (.rescue _ dst,.fulfilled v) => some (a,[.settle dst (.fulfilled v)])
  | (.rescue _ dst,.rejected e) => report a dst e
  | (.report dst,.fulfilled v) | (.report dst,.rejected v) => report a dst v

def mark (j : Async.Job Task) := j.1.stamp

def next (p : Program) (fresh : Nat) (a : Actor) (job : Async.Job Task) : Transition := do
  let (b,ops) ← dispatch p fresh a job
  pure ({b with history := a.history ++ [mark job]},ops)

theorem recorded {p : Program} {fresh : Nat} {a b : Actor} {job : Async.Job Task} {ops}
    (h : next p fresh a job = some (b,ops)) :
    b.history = a.history ++ [mark job] := by
  obtain ⟨_,_,h⟩ := AsyncEdge.bind_some h
  cases h; rfl

theorem reason_saved (val : Values.Datum) (text : Values.Text) (tail : Tail)
    (fst lst : Fields) (a : Actor) (dst : Nat)
    (r : a.queue.find 1 = some (.reject (.object 0))) :
    middle (.nested val (.throwing text) tail fst lst) a (.rejected (.object 0)) dst =
      some ({a with caught := some (.object 0), order := a.order+1},[success dst]) := by
  have found : delivered a 1 (.rejected (.object 0)) = some (.reject (.object 0)) := by
    unfold delivered
    rw [r]; rfl
  unfold middle
  rw [found]; rfl

theorem rejection_handler (a : Actor) (old text : Values.Text) (dst : Nat)
    (r : a.queue.find 0 = some (.reject (.object 1))) (h : a.heap = errorHeap old) :
    inspectResult (.message text) a (.rejected (.object 1)) dst =
      some ({a with heap := errorHeap text,assignments := a.assignments ++ [text]},
        [if !Values.Text.truth text then failure dst else success dst]) := by
  have found : delivered a 0 (.rejected (.object 1)) = some (.reject (.object 1)) := by
    unfold delivered
    rw [r]; rfl
  unfold inspectResult
  rw [found]
  change (write a.heap text >>= _) = _
  rw [h,(assignment old text).2.1]
  rfl

end JsProof.Test262.AsyncReentry
