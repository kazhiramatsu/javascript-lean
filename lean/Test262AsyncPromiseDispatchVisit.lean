import Test262AsyncPromiseDispatchMethod

/-!
Source evaluation allocates every explicit input promise before the
combinator starts. Rejection tracking is live until that particular
promise is subscribed. PromiseResolve on a numeric value instead
creates a fresh settled promise during iteration. The shared ledger
enqueues element reactions and keeps the promise returned by then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Work bindSome undef reserved)

def numberValue (n : Nat) : Async.Value := .scalar (.number (Values.Number.ofNat n))

def fresh (s : Ledger) (result : Async.Outcome) : Option (Ledger × Nat) := do
  return (← s.alloc.settle s.fresh result,s.fresh)

theorem fresh_settled {s : Ledger} {result : Async.Outcome} (allowed : result.supported = true) :
    ∃ next, fresh s result = some (next,s.fresh) ∧
      next.lookup s.fresh = some (.settled result) ∧
      next.fresh = s.fresh + 1 ∧ next.queue = s.queue := by
  refine ⟨s.alloc.notify s.fresh [] result,?_,s.alloc.put_here _ _,rfl,?_⟩
  · unfold fresh
    rw [Async.State.settle_pending s.allocated result allowed]
    rfl
  · change s.queue ++ [] = s.queue
    exact List.append_nil _

def create (s : Ledger) : SourceValue → Option (Ledger × Argument)
  | .numeral n => some (s,.numeral n)
  | .resolved => do
    let (after,id) ← fresh s undef
    return (after,.promise id)
  | .rejected n => do
    let (after,id) ← fresh s (.rejected (numberValue n))
    return (after,.promise id)

def materialize (s : Ledger) : List SourceValue → Option (Ledger × List Argument)
  | [] => some (s,[])
  | x::xs => do
    let (t,a) ← create s x
    let (u,more) ← materialize t xs
    return (u,a::more)

theorem materialize_length {s t : Ledger} {values : List SourceValue} {args : List Argument}
    (made : materialize s values = some (t,args)) : args.length = values.length := by
  induction values generalizing s args with
  | nil => cases made; rfl
  | cons x xs ih =>
    rw [materialize] at made
    obtain ⟨⟨m,v⟩,_,made⟩ := bindSome made
    obtain ⟨⟨u,rest⟩,tail,done⟩ := bindSome made
    cases done
    exact congrArg Nat.succ (ih tail)

def resolve (s : Ledger) (frame : Bound) : Option (Ledger × Nat) :=
  match frame.target,frame.receiver,frame.args with
  | .resolve,_,[.numeral n] => fresh s (.fulfilled (numberValue n))
  | .resolve,.native,[.promise id] => some (s,id)
  | _,_,_ => none

theorem reuse {setup : Setup} {c : Cached} (selected : cache setup .direct = some c)
    (s : Ledger) (id : Nat) :
    resolve s (c.delegate (.promise id)) = some (s,id) := by
  rw [cached_forwards selected]
  rfl

theorem new_number {setup : Setup} {target : Target} {c : Cached}
    (selected : cache setup target = some c) (s : Ledger) (n : Nat) :
    ∃ next, resolve s (c.delegate (.numeral n)) = some (next,s.fresh) ∧
      next.lookup s.fresh = some (.settled (.fulfilled (numberValue n))) ∧
      next.fresh = s.fresh + 1 ∧ next.queue = s.queue := by
  rw [cached_forwards selected]
  exact fresh_settled rfl

def atSlot : List Argument → Nat → Option Argument
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => atSlot xs i

structure Context where
  operation : AsyncPromiseIter.Op
  setup : Setup
  input : List Argument
  selected : Cached
  deriving Repr

def checksResolve (c : Cached) (actual : List Argument) : List Bool :=
  match c.descriptor.action with
  | .inspect _ expected => [actual.length == expected,c.receiver == .native]
  | _ => []

def checksThen (environment : Context) (callCount id : Nat) : List Bool :=
  match environment.setup with
  | .forEach _ => [atSlot environment.input callCount == some (.promise id)]
  | .thenProbe n m =>
    match handlers environment.operation with
    | [a,b] => [atSlot environment.input 0 == some (.promise id),
        a.typeOf == "function",a.arity == n,b.typeOf == "function",b.arity == m]
    | _ => [false]
  | _ => []

theorem then_comparison (n m id : Nat) (selected : Cached) :
    checksThen ⟨.any,.thenProbe n m,[.promise id],selected⟩ 0 id =
      [true,true,1 == n,true,1 == m] := by
  change (some (Argument.promise id) == some (.promise id)) :: _ = _
  rw [beq_self_eq_true]
  rfl

def accepted : List Bool → Bool
  | [] => true
  | b::bs => b && accepted bs

theorem accepted_iff (xs : List Bool) : accepted xs = true ↔ ∀ b ∈ xs, b = true := by
  induction xs with
  | nil => exact ⟨fun _ _ x => (nomatch x),fun _ => rfl⟩
  | cons x xs ih =>
    rw [accepted,Bool.and_eq_true]
    constructor
    · rintro ⟨head,tail⟩ y hit
      cases hit with
      | head => exact head
      | tail _ h => exact ih.mp tail _ h
    · intro all
      exact ⟨all _ (.head _),ih.mpr fun _ h => all _ (.tail _ h)⟩

def delegateThen (ctx : Context) (id : Nat) : Frame Nat Handler :=
  let args := handlers ctx.operation
  if isThenCount ctx.setup then
    let bound : Frame Nat Handler := ⟨.andThen,id,[]⟩
    bound.enter none args
  else ⟨.andThen,id,args⟩

theorem then_receiver (ctx : Context) (id : Nat) :
    delegateThen ctx id = ⟨.andThen,id,handlers ctx.operation⟩ := by
  unfold delegateThen
  cases isThenCount ctx.setup <;> rfl

def subscribe (ctx : Context) (s : Ledger) (index id : Nat) : Option Ledger :=
  let target := delegateThen ctx id
  s.alloc.subscribe target.receiver (.element index ctx.input.length s.fresh)

theorem enqueued {ctx : Context} {s : Ledger} {index id : Nat} {r : Async.Outcome}
    (old : id < s.fresh) (ready : s.lookup id = some (.settled r)) :
    ∃ next, subscribe ctx s index id = some next ∧
      next.queue = s.queue ++ [(.element index ctx.input.length s.fresh,r)] ∧
      next.unhandled = s.unhandled.erase id := by
  have existing := (s.alloc_preserves id old).trans ready
  unfold subscribe
  rw [then_receiver]
  exact ⟨_,Async.State.subscribe_settled existing _,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseDispatch
