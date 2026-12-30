import Test262SmShellRead
import Test262CompoundNumbers

/-!
The throwing generator has one catch at its first suspension only. The next wrapper may synthesize a terminal result. Replacement throw returns an object with a value and no done. A freshly allocated result gets its own identity after the iterator and function ids.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDispatch
open Objects YieldDelegate
open GeneratorMeta (flag)

inductive Slot where
  | builtin | absent | twice
  deriving Lean.ToExpr

inductive Point where
  | start | yielded | handler | closed

structure Inner where
  guarded : Bool
  initial : Nat
  prototype : Slot
  ownThrow : Bool := false
  ownNext : Option Nat := none
  point : Point := .start
  counter : Nat := 0
  last : V := .undef
  done : V := .undef

def natural (n : Nat) : V := .primitive (.number (.ofNat n))

def nextFn (s : Inner) : V := .object (if s.ownNext.isSome then 3 else 2)

def raising (s : Inner) : V :=
  if s.ownThrow then .object 5 else
    match s.prototype with
    | .builtin => .object 4
    | .absent => .undef
    | .twice => .object 5

abbrev Reply := Option (Response × Inner)

def put (s : Inner) (v done : V) : Reply :=
  some (.ok (.object (s.counter+7)),{s with last := v, done, counter := s.counter+1})

def advance (s : Inner) : Reply :=
  match s.point with
  | .start => put {s with point := .yielded} (natural s.initial) (flag false)
  | _ => put {s with point := .closed} .undef (flag true)

def raisingInto (s : Inner) (v : V) : Reply :=
  match s.point with
  | .yielded =>
    if s.guarded then put {s with point := .handler} v (flag false)
    else some (.error (.user v),{s with point := .closed})
  | _ => some (.error (.user v),{s with point := .closed})

def double (s : Inner) (v : V) : Reply := do
  let .primitive (.number n) := v | none
  let m ← Compound.ArithmeticNumber.product n (.ofNat 2)
  put s (.primitive (.number m)) .undef

def dispatch : Host Inner
  | s,.get 0 .iterator => some (.ok (.object 1),s)
  | s,.call .iterator 0 (.object 1) [] => some (.ok (.object 0),s)
  | s,.get 0 .next => some (.ok (nextFn s),s)
  | s,.get 0 .raise => some (.ok (raising s),s)
  | s,.get 0 .leave => some (.ok (.object 6),s)
  | s,.call (.method .next) 0 (.object 2) [.primitive .undef] => advance s
  | s,.call (.method .next) 0 (.object 3) [.primitive .undef] => do
    put s (natural (← s.ownNext)) (flag true)
  | s,.call (.method .raise) 0 (.object 4) [v] => raisingInto s v
  | s,.call (.method .raise) 0 (.object 5) [v] => double s v
  | s,.call .close 0 (.object 6) [] => put {s with point := .closed} .undef (flag true)
  | s,.get i .done =>
    if i = s.counter+6 then some (.ok s.done,s) else none
  | s,.get i .value =>
    if i = s.counter+6 then some (.ok s.last,s) else none
  | _,_ => none

theorem first_catch (s : Inner) (v : V) :
    raisingInto {s with point := .yielded, guarded := true} v =
      put {s with point := .handler, guarded := true} v (flag false) ∧
    raisingInto {s with point := .handler} v = some (.error (.user v),{s with point := .closed}) :=
  ⟨rfl,rfl⟩

theorem handler_free {s : Inner} {v : V} {rep : Response} {t : Inner}
    (patched : double s v = some (rep,t)) :
    s.point = t.point ∧ t.done = .undef ∧ rep = .ok (.object (s.counter+7)) := by
  cases v with
  | object | symbol => cases patched
  | primitive d =>
    cases d <;> try cases patched
    obtain ⟨_,_,done⟩ := unpack patched
    cases done;exact ⟨rfl,rfl,rfl⟩

theorem inherited_lookup (s : Inner) :
    raising {s with ownThrow := false,prototype := .absent} = .undef ∧
    raising {s with ownThrow := true,prototype := .absent} = .object 5 ∧
    raising {s with ownThrow := false,prototype := .builtin} = .object 4 := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.SmDispatch
