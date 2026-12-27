import Test262AsyncReentryState

/-!
ECMA-262 (16th edition), §§27.6.3.5–11. Fresh requests and reaction
jobs occupy separate queues. Only the expected caller can submit a
third request. While the generator is executing this only appends.
A completed generator replies synchronously from an empty queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
open AsyncGeneratorQueue (Request Response Continuation Step Cursor beginRequest resume)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

/-- Only a next request can run the tail of the generator body.
    Both abrupt forms use the existing yield-resumption semantics. -/
def afterYield (id : Nat) (tail : Tail) : Request → Step
  | .next =>
    match tail with
    | .trap _ => ⟨.answer .completed (.reject (.testError (2*id))),none⟩
    | .another v => ⟨.pause (.scalar v) (.yielding .completed),none⟩
  | req => beginRequest id (.body .propagate) req

theorem tail_skipped (id : Nat) (tail : Tail) (i : Interrupt) :
    afterYield id tail i.request = beginRequest id (.body .propagate) i.request := by
  cases i <;> rfl

theorem throw_now (id : Nat) (tail : Tail) :
    afterYield id tail (.raise .saved) =
      ⟨.answer .completed (.reject (.object 0)),none⟩ := rfl

theorem return_awaits (id : Nat) (tail : Tail) (v : Datum) :
    afterYield id tail (.ret v) = ⟨.pause (.scalar v) (.unwrap .propagate),none⟩ ∧
    resume id (.unwrap .propagate) (.fulfilled (.scalar v)) =
      ⟨.answer .completed (.item (.scalar v) true),none⟩ := ⟨rfl,rfl⟩

def waitOps (fresh id : Nat) (v : Datum) (k : Continuation) : List Op :=
  [.alloc,.settle fresh (.fulfilled (.scalar v)),.on fresh (.awaitValue id k)]

/-- Every later request belongs to the lexical next() in the first
    handler. Return/throw enter the buffer only in the body itself. -/
def drain (ids : List Nat) : List Op :=
  ids.map (fun i => AsyncEdge.Op.settle i (ended.result i))

def finish (s : Actor) (fresh id : Nat) : Step → Transition
  | ⟨.pause (.scalar v) k,none⟩ => some (s,waitOps fresh id v k)
  | ⟨.answer .completed r,none⟩ => do
    let n::more := s.queue.pending | none
    guard (id = n)
    pure ({s with phase := .completed,queue := (s.queue.reply id r more).close},
      .settle id (r.result id) :: drain more)
  | _ => none

theorem finish_reply {s : Actor} {id : Nat} {rest : List Nat}
    (hd : s.queue.pending = id::rest) (fresh : Nat) (r : Response) :
    finish s fresh id ⟨.answer .completed r,none⟩ =
      some ({s with phase := .completed,queue := (s.queue.reply id r rest).close},
        .settle id (r.result id) :: drain rest) := by
  simp only [finish,hd,guard,ite_true,bind,pure,Option.bind]

theorem ordered_close {q : Buffer} (ordered : q.Ordered) {id : Nat} {rest : List Nat}
    (hd : q.pending = id::rest) (r : Response) :
    (q.reply id r rest).close.delivered.map Prod.fst = q.issued ∧
    (q.reply id r rest).close.delivered.map Prod.snd =
      q.delivered.map Prod.snd ++ r :: rest.map (fun _ => ended) := by
  refine ⟨((ordered.reply hd r).close).drained rfl,?_⟩
  change ((q.delivered ++ [(id,r)]) ++ rest.map _).map Prod.snd = _
  rw [List.map_append,List.map_append,List.append_assoc,List.map_map]
  rfl

/-- CompleteStep must settle the first request before processing the
    already queued abrupt request. Awaiting a return value keeps the
    generator executing until that await settles. -/
def yielded (s : Actor) (fresh : Nat) (inner : Interrupt) (tail : Tail)
    (first : Response) : Transition := do
  let outer::next::rest := s.queue.pending | none
  guard (outer = 0 ∧ next = 1)
  let q := s.queue.reply outer first (next::rest)
  let (t,ops) ← finish {s with queue := q} fresh next (afterYield next tail inner.request)
  pure (t,.settle outer (first.result outer) :: ops)

def continueAt (p : Program) (fresh : Nat) (s : Actor) (id : Nat)
    (k : Continuation) (out : Async.Outcome) : Transition :=
  let step := resume id k out
  match step, p with
  | ⟨.answer (.body .propagate) first,none⟩,.nested _ i tail .. =>
    yielded s fresh i tail first
  | _,_ => finish s fresh id step

def submitLast (s : Actor) (id : Nat) : Transition := do
  let t := {s with queue := s.queue.push id, seen := some s.phase}
  match s.phase with
  | .executing => pure (t,[.alloc])
  | .completed =>
    let (r,ops) ← finish t (id+1) id (beginRequest id .completed .next)
    pure (r,.alloc::ops)
  | .draining => none

theorem queue_while_executing (s : Actor) (id : Nat) (running : s.phase = .executing) :
    submitLast s id = some
      ({s with queue := s.queue.push id,seen := some .executing},[.alloc]) := by
  simp only [submitLast,running,pure]

theorem immediate_when_completed (s : Actor) (id : Nat)
    (closed : s.phase = .completed) (empty : s.queue.pending = []) :
    submitLast s id = some
      ({s with phase := .completed,queue := ((s.queue.push id).reply id ended []).close,seen := some .completed},[.alloc,.settle id (ended.result id)]) := by
  have hd : ({s with phase := .completed,queue := s.queue.push id,seen := some .completed} : Actor).queue.pending =
      id :: [] := by
    change s.queue.pending ++ [id] = _
    rw [empty]; rfl
  have step := finish_reply hd (id+1) ended
  simp only [submitLast,closed]
  change (finish _ _ id ⟨.answer .completed ended,none⟩ >>= _) = _
  rw [step]; rfl

end JsProof.Test262.AsyncReentry
