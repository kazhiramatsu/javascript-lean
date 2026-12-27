import Test262AsyncPromiseDispatchLedger

/-!
FIFOs of already settled inputs deliver reactions in array order. An
early winner enqueues its observer behind the other element jobs. The
aggregate's payload is immutable after a settlement. Original numeric
results, rejection reasons and allSettled polarities remain in seen.
The listener's verdict and notification are separate observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Batch Work Phase Verdict bindSome guardSome arrayResult
  assertionFailure undef)

def element (op : AsyncPromiseIter.Op) (s : Ledger) (index total : Nat) (r : Async.Outcome) :
    Option Ledger :=
  match op,r with
  | .race,_ | .any,.fulfilled _ | .all,.rejected _ => s.settle 0 r
  | .any,.rejected _ => if index+1 == total then s.settle 0 aggregate else some s
  | .all,.fulfilled _ | .allSettled,_ => if index+1 == total then s.settle 0 arrayResult else some s

theorem winner_retained {s : Ledger} {winner : Async.Outcome}
    (first : s.lookup 0 = some (.settled winner)) (op : AsyncPromiseIter.Op)
    (index total : Nat) (r : Async.Outcome) :
    element op s index total r = some s := by
  cases op <;> cases r <;> simp only [element,Async.State.settle_ignored first,ite_self]

theorem reject_before_last (s : Ledger) (index total : Nat) (r : Async.Value)
    (more : index+1 ≠ total) :
    element .any s index total (.rejected r) = some s := by
  rw [element,ite_eq_right]
  exact fun eq => more (Nat.eq_of_beq_eq_true eq)

theorem reject_last {s : Ledger} {waiting : List Work}
    (noWinner : s.lookup 0 = some (.pending waiting)) (index : Nat) (r : Async.Value) :
    element .any s index (index+1) (.rejected r) = some (s.notify 0 waiting aggregate) := by
  rw [element,ite_eq_left (show (index+1 == index+1) = true from Nat.beq_refl _)]
  exact Async.State.settle_pending noWinner _ rfl

def Loop.put (b : Loop) (op : AsyncPromiseIter.Op) (index total discarded : Nat)
    (r : Async.Outcome) : Option Loop := do
  guard (b.seen.length == index && index < total)
  let s ← element op b.batch.ledger index total r
  let s ← s.settle discarded undef
  return ⟨{b.batch with ledger := s},b.seen ++ [r]⟩

def Route.observer (route : Route) (seen : List Async.Outcome) (r : Async.Outcome) :
    Option (Option Nat) :=
  match route,r with
  | .aggregate,.rejected (.object 1) => some (some seen.length)
  | .fulfilled,.fulfilled _ | .inlineReport,.fulfilled _ => some none
  | _,_ => none

def File.decision (f : File) (counts : Counts) (seen : List Async.Outcome)
    (r : Async.Outcome) : Verdict :=
  match f.route.observer seen r with
  | some errors => if holdsAll f.setup counts errors f.checks then .verified else .assertion
  | none => .complaint

theorem File.decision_iff (f : File) (counts : Counts) (seen : List Async.Outcome)
    (r : Async.Outcome) : f.decision counts seen r = .verified ↔
      ∃ errors, f.route.observer seen r = some errors ∧
        ∀ a ∈ f.checks, a.holds f.setup counts errors = true := by
  unfold decision
  cases observe : f.route.observer seen r with
  | none =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨_,hit,_⟩; cases hit
  | some n =>
    dsimp only
    constructor
    · intro ok
      cases yes : holdsAll f.setup counts n f.checks <;> rw [yes] at ok
      · cases ok
      · exact ⟨n,rfl,(holds_iff _ _ _ _).mp yes⟩
    · rintro ⟨_,hit,ok⟩
      cases hit
      rw [(holds_iff _ _ _ _).mpr ok]
      rfl

def publish : Route → Verdict → Async.Outcome → Option (Async.Outcome × List Bool)
  | .inlineReport,.verified,_ => some (undef,[true])
  | .inlineReport,.complaint,.rejected v => some (undef,[!v.truth])
  | .aggregate,.complaint,.fulfilled _ => some (undef,[false])
  | .fulfilled,.complaint,.rejected v => some (.rejected v,[])
  | _,.complaint,_ => none
  | _,.verified,_ => some (undef,[])
  | _,.assertion,_ => some (assertionFailure,[])

def Loop.inspect (b : Loop) (f : File) (counts : Counts) (r : Async.Outcome) :
    Option Loop := do
  guard (b.batch.inspected.isNone && b.batch.verdict.isNone)
  let v := f.decision counts b.seen r
  let (child,msg) ← publish f.route v r
  let s ← b.batch.ledger.settle 1 child
  return {b with batch := {b.batch with
    ledger := s,inspected := some r,verdict := some v,notices := b.batch.notices ++ msg}}

def hostNotice : Async.Outcome → Option Bool
  | .fulfilled (.scalar .undef) => some true
  | .rejected v => some (!v.truth)
  | _ => none

def Loop.report (b : Loop) (r : Async.Outcome) : Option Loop := do
  let ok ← hostNotice r
  let s ← b.batch.ledger.settle 2 undef
  return {b with batch := {b.batch with ledger := s,notices := b.batch.notices ++ [ok]}}

def Loop.shift (b : Loop) (tail : List (Async.Job Work)) : Loop :=
  {b with batch := b.batch.shift tail}

def perform (f : File) (counts : Counts) (b : Loop) : Work → Async.Outcome → Option Loop
  | .element i n discard,r => b.put f.operation i n discard r
  | .inspect,r => b.inspect f counts r
  | .report,r => b.report r

def advance (f : File) (counts : Counts) (b : Loop) (phase : Phase) : Option Loop := do
  let (task,payload) :: tail := b.batch.ledger.queue | none
  guard (task.phase == phase)
  perform f counts (b.shift tail) task payload

theorem advance_fifo {f counts b phase next} (ran : advance f counts b phase = some next) :
    ∃ task payload tail, b.batch.ledger.queue = (task,payload)::tail ∧ task.phase = phase ∧
      perform f counts (b.shift tail) task payload = some next := by
  unfold advance at ran
  split at ran
  · rename_i task payload tail queue
    obtain ⟨same,performed⟩ := guardSome ran
    exact ⟨task,payload,tail,queue,beq_iff_eq.mp same,performed⟩
  · cases ran

def drain (f : File) (counts : Counts) (b : Loop) : List Phase → Option Loop
  | [] => some b
  | p::ps => advance f counts b p >>= fun next => drain f counts next ps

inductive Runs (f : File) (counts : Counts) : Loop → List Phase → Loop → Prop
  | done {b} : Runs f counts b [] b
  | next {b p next ps last} : advance f counts b p = some next →
      Runs f counts next ps last → Runs f counts b (p::ps) last

theorem drain_iff (f : File) (counts : Counts) (b : Loop) (ps : List Phase) (last : Loop) :
    drain f counts b ps = some last ↔ Runs f counts b ps last := by
  induction ps generalizing b with
  | nil =>
    constructor
    · intro done; cases Option.some.inj done; exact .done
    · intro ran; cases ran; rfl
  | cons p ps ih =>
    rw [drain]
    constructor
    · intro ok
      obtain ⟨next,performed,done⟩ := bindSome ok
      exact .next performed ((ih _).mp done)
    · intro ran
      cases ran with
      | next step tail =>
        rw [step]
        exact (ih _).mpr tail

end JsProof.Test262.AsyncPromiseDispatch
