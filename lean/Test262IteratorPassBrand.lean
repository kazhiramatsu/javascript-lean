import Test262IteratorLive
import ObjectIteratorIndexedDrain
import ObjectBoxing

/-! Require the internal slot on a wrapper method receiver. Ordinary
objects, primitives and a freshly boxed Number carry no such slot.
No property of the box or its prototype is inspected by this test. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorPass
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell root)
open IteratorLive (State hooks)
open Iteration.Helper (Request)

inductive Receiver where
  | datum (d : Datum)
  | object
  | box (n : Number)
  deriving Repr, Lean.ToExpr

def boxes : Boxing.Realm Cell :=
  ⟨root,fun _ => some root,fun extra _ _ => extra⟩

def receive (h : Memory) : Receiver → Option (V × Memory)
  | .datum d => some (.primitive d,h)
  | .object =>
    let (i,t) := h.allocate {prototype := some root}
    some (.object i,t)
  | .box n => do
    let ⟨.normal i,t,_⟩ ← Boxing.run boxes h .call (.primitive (.number n)) | none
    return (.object i,t)

theorem boxed {h n v t} (ok : receive h (.box n) = some (v,t)) :
    ∃ i log, v = .object i ∧
      Boxing.Executes boxes h .call (.primitive (.number n)) ⟨.normal i,t,log⟩ := by
  rw [receive] at ok
  obtain ⟨⟨tag,u,log⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal i => cases rest;exact ⟨i,log,rfl,Boxing.run_iff.mp done⟩
  | _ => cases rest

def attempt (s : State) (q : Request) (self : V) (h : Memory) :=
  Iteration.From.apply (hooks s.receiver s.table) root h (IteratorFrom.slot s.handle self) q

def reject (s : State) (q : Request) (r : Receiver) : Bool := Id.run do
  let some (self,t) := receive s.heap r | return false
  if self = .object s.handle.id then return false
  let some (.typeError,_) := attempt s q self t | return false
  return true

def Denied (s : State) (q : Request) (r : Receiver) :=
  ∃ self t, receive s.heap r = some (self,t) ∧ self ≠ .object s.handle.id ∧
    IteratorFrom.slot s.handle self = none ∧
    Iteration.From.Applied (hooks s.receiver s.table) root t
      (IteratorFrom.slot s.handle self) q (.typeError,t)

theorem denied {s q r} (ok : reject s q r = true) : Denied s q r := by
  cases made : receive s.heap r with
  | none => simp only [reject,made] at ok; cases ok
  | some pair =>
    obtain ⟨self,t⟩ := pair
    by_cases same : self = .object s.handle.id
    · simp only [reject,made,same,ite_true] at ok; cases ok
    · have absent : IteratorFrom.slot s.handle self = none := by
        rw [IteratorFrom.slot,ite_eq_right same]
      exact ⟨self,t,made,same,absent,by rw [absent];exact .brand⟩

def deny (s : State) (q : Request) : List Receiver → Bool
  | [] => true
  | x :: xs => reject s q x && deny s q xs

inductive AllDenied (s : State) (q : Request) : List Receiver → Prop where
  | nil : AllDenied s q []
  | cons : Denied s q x → AllDenied s q xs → AllDenied s q (x :: xs)

theorem allDenied {s q xs} (ok : deny s q xs = true) : AllDenied s q xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (denied one) (ih rest)

end JsProof.Test262.IteratorPass
