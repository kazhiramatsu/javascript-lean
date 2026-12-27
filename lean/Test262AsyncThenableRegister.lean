import Test262AsyncThenableCall

/-!
Nonempty dense arrays. Native PromiseResolve gets the thenable method
synchronously. The observer is installed after all elements. Completion
checks are by input index, independent of job order. A single aggregate
capability is shared by every applicable winner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open PromiseMethod (Pair)
open Async (Outcome bind_some)

def File.initial (f : File) : State := {world := f.base}

def File.setup (f : File) : Option State := do
  match f.sequence with
  | none => return f.initial
  | some (_,n) => f.initial.push n

def State.allocate (s : State) : State := s.replace s.world.allocate

def enqueue (s : State) (i : Nat) (v : Async.Value) : Option State := do
  let cap := s.world.fresh
  let t ← s.allocate.attempt cap (.fulfilled v)
  t.listen cap.dest (.element i)

def register (s : State) (i : Nat) : List Async.Value → Option State
  | [] => some s
  | v::xs => do register (← enqueue s i v) (i+1) xs

def State.observe (s : State) (chained : Bool) : Option State := do
  let t ← s.listen aggregateCap.dest .inspect
  if chained then t.listen s.world.fresh.dest .report else return t

def File.start (f : File) : Option State := do
  guard (!f.inputs.isEmpty)
  let s ← f.setup
  let t ← register s.allocate 0 f.inputs
  t.observe f.client.chained

inductive Registered : State → Nat → List Async.Value → State → Prop
  | stop {s i} : Registered s i [] s
  | next {s t u i v xs} : enqueue s i v = some t →
      Registered t (i+1) xs u → Registered s i (v::xs) u

theorem register_iff (s : State) (i : Nat) (xs : List Async.Value) (last : State) :
    register s i xs = some last ↔ Registered s i xs last := by
  induction xs generalizing s i with
  | nil =>
    constructor
    · intro ok; cases ok; exact .stop
    · intro ok; cases ok; rfl
  | cons v xs ih =>
    rw [register]
    constructor
    · intro ok
      obtain ⟨t,step,rest⟩ := bind_some ok
      exact .next step ((ih _ _).mp rest)
    · intro ok
      cases ok with
      | next step more =>
        rw [step]
        exact (ih _ _).mpr more

def State.receive (s : State) (index : Nat) (r : Outcome) : State :=
  ({s with rows := (index,r)::s.rows} : State).log (.item index r)

def completeRows (total : Nat) (entries : Rows) (rejection : Bool) :=
  entries.length == total && entries.all (fun x => x.2.isRejection == rejection)

def target (op : AsyncPromiseIter.Op) (total : Nat) (entries : Rows)
    (r : Outcome) : Option Outcome :=
  match op,r with
  | .race,_ | .any,.fulfilled _ | .all,.rejected _ => some r
  | .any,.rejected _ =>
    if completeRows total entries true then some (.rejected aggregateError) else none
  | .all,.fulfilled _ =>
    if completeRows total entries false then some (.fulfilled arrayValue) else none
  | .allSettled,_ =>
    if entries.length == total then some (.fulfilled arrayValue) else none

def State.propose (s : State) : Option Outcome → Option State
  | none => some s
  | some r => s.attempt aggregateCap r

def element (f : File) (s : State) (index : Nat) (child : Pair) (r : Outcome) :
    Option State := do
  guard (index < f.inputs.length && (PromiseMethod.lookup index s.rows).isNone)
  let t := s.receive index r
  let u ← t.propose (target f.operation f.inputs.length t.rows r)
  u.attempt child Async.unitResult

theorem element_at {f : File} {s t : State} {i : Nat} {cap : Pair} {r : Outcome}
    (entered : element f s i cap r = some t) :
    i < f.inputs.length ∧ PromiseMethod.lookup i s.rows = none ∧ t.rows = (i,r)::s.rows := by
  unfold element at entered
  obtain ⟨ok,entered⟩ := AsyncPromiseIter.guardSome entered
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true a,Option.isNone_iff_eq_none.mp b,?_⟩
  obtain ⟨u,attempt,entered⟩ := bind_some entered
  unfold State.attempt at entered
  obtain ⟨_,_,back⟩ := bind_some entered
  cases back
  generalize target _ _ _ _ = selection at attempt
  cases selection with
  | none => cases attempt; rfl
  | some r =>
    rw [State.propose] at attempt
    unfold State.attempt at attempt
    obtain ⟨_,_,back⟩ := bind_some attempt
    cases back
    rfl

theorem already_won {s : State} (first : s.world.claimed.contains aggregateCap.token = true)
    (result : Option Outcome) : s.propose result = some s := by
  cases result with
  | none => rfl
  | some r =>
    rw [State.propose,State.attempt,PromiseMethod.ignored first]
    rfl

end JsProof.Test262.AsyncThenable
