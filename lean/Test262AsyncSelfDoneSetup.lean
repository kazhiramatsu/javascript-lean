import Test262AsyncSelfDoneState

/-!
Resolve realDone before the global assignment. The zero-argument and one-argument calls are retained even when a formal parameter would observe undefined either way. All counters stay in the exact small integer fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfDone
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)

inductive Handler where
  | count
  | record
  | discard
  deriving Lean.ToExpr, DecidableEq

def save (strict : Bool) (h : World) : Option World := do
  let real ← fetch strict "$DONE" h
  HarnessSelf.declare strict "realDone" real h

def replace (strict : Bool) (h : World) : Option World := do
  guard (fetch strict "globalThis" h = some (.object 1))
  guard (fetch strict "$DONE" h = some (.object 43))
  let t ← write strict "$DONE" (.object 37) h
  guard (fetch strict "$DONE" t = some (.object 37))
  guard (fetch strict "realDone" t = some (.object 43))
  pure t

theorem replaced {strict h t} (ok : replace strict h = some t) :
    fetch strict "globalThis" h = some (.object 1) ∧ fetch strict "$DONE" h = some (.object 43) ∧
    write strict "$DONE" (.object 37) h = some t ∧ fetch strict "$DONE" t = some (.object 37) ∧
    fetch strict "realDone" t = some (.object 43) := by
  obtain ⟨_,g,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,d,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,w,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,l,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,r,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨gate.mp g,gate.mp d,w,gate.mp l,gate.mp r⟩

def prepare (strict : Bool) (a : Handler) : Option World := do
  let h ← AsyncSelf.withDone strict 43
  let t ← match a with
    | .count => do HarnessSelf.declare strict "doneCalls" (num 0) (← save strict h)
    | .discard => do save strict (← HarnessSelf.declare strict "doneCalls" (num 0) h)
    | .record => do save strict (← AsyncSelf.prepareLog "rejectionValues" h)
  let u ← replace strict t
  if a = .record then
    let (x,v) ← AsyncSelf.value strict u .object
    pure (AsyncSelf.bind "someObject" x v)
  else pure u

def argument : List V → V
  | [] => .undef
  | x::_ => x

def count (strict : Bool) (n : Nat) (h : World) : Option World := do
  guard (n < 65535)
  guard (fetch strict "doneCalls" h = some (num n))
  write strict "doneCalls" (num (n+1)) h

def handle (strict : Bool) (a : Handler) (xs : List V) (n : Nat) (h : World) : Option World :=
  match a with
  | .record => AsyncSelf.push strict "rejectionValues" (argument xs) h
  | .count => count strict n h
  | .discard => do
    let t ← count strict n h
    guard (returns .same (argument xs) (← fetch strict "undefined" t))
    pure t

variable {α : Type}

def report (strict : Bool) (a : Handler) (xs : List V) (s : Machine α) : Option (Machine α) := do
  guard (fetch strict "$DONE" s.world = some (.object 37))
  let world ← handle strict a xs s.calls.length s.world
  pure {s with world, calls := s.calls ++ [xs]}

theorem reported {strict a xs s t} (ok : report strict a xs s = some (t : Machine α)) :
    fetch strict "$DONE" s.world = some (.object 37) ∧
    handle strict a xs s.calls.length s.world = some t.world ∧
    t.calls = s.calls ++ [xs] ∧ t.host = s.host ∧ t.jobs = s.jobs := by
  obtain ⟨_,localDone,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,op,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨gate.mp localDone,op,rfl,rfl,rfl⟩

theorem recorded {strict xs s t} (ok : report strict .record xs s = some (t : Machine α)) :
    AsyncSelf.Pushed strict "rejectionValues" (argument xs) s.world t.world ∧ t.host = s.host :=
  ⟨AsyncSelf.pushed (reported ok).2.1,(reported ok).2.2.2.1⟩

theorem counted {strict n h t} (ok : count strict n h = some t) :
    n < 65535 ∧ fetch strict "doneCalls" h = some (num n) ∧
    write strict "doneCalls" (num (n+1)) h = some t := by
  obtain ⟨_,small,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp small,gate.mp read,last⟩

theorem discarded {strict xs s t} (ok : report strict .discard xs s = some (t : Machine α)) :
    count strict s.calls.length s.world = some t.world ∧
    fetch strict "undefined" t.world = some (argument xs) := by
  have effect := (reported ok).2.1
  obtain ⟨u,w,rest⟩ := Assign.bind_some_iff.mp effect
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,test,last⟩ := Assign.bind_some_iff.mp rest
  have eq := (same_iff _ _).mp (gate.mp test)
  rw [eq]
  exact ⟨by rw [← Option.some.inj last]; exact w,by rw [← Option.some.inj last]; exact read⟩

def real (strict : Bool) (s : Machine α) : Option (Machine α) := do
  guard (fetch strict "realDone" s.world = some (.object 43))
  pure {s with host := s.host ++ [[.undef]]}

theorem delivered {strict s t} (ok : real strict s = some (t : Machine α)) :
    fetch strict "realDone" s.world = some (.object 43) ∧ t.calls = s.calls ∧
      t.host = s.host ++ [[.undef]] := by
  obtain ⟨_,f,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨gate.mp f,rfl,rfl⟩

end JsProof.Test262.AsyncSelfDone
