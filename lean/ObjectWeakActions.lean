import ObjectWeakMemory

/-!
Synchronous transitions. A host allocation and construction gate produce
a fresh identifier before installRef or installRegistry. Caller checks
are complementary to these slot transitions. A missing internal slot
is distinct from a branded WeakRef with a cleared target.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Weak
open Values

open Keyed (eligible Registered)

abbrev Reply := Completion Value

inductive Method where
  | deref | register | unregister
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | pure (result : Reply)
  | installRef (owner : ObjectId) (target : Value)
  | installRegistry (owner callback : ObjectId)
  | call (registered : Registered) (method : Method) (receiver : Value)
      (args : List Value)

def first : List Value → Value
  | [] => .undef
  | x::_ => x

def refResult (s : Memory) : Option Value → Reply × Memory
  | none => (.normal .undef,s)
  | some v => (.normal v,keep s v)

def register (reg : Registered) (s : Memory) (i f : ObjectId) (xs : List Cell)
    (target held token : Value) : Reply × Memory :=
  if permitted reg target held token then
    (.normal .undef,put s i (.registry f (xs ++ [entry target held token])))
  else (.typeError,s)

def unregister (reg : Registered) (s : Memory) (i f : ObjectId) (xs : List Cell)
    (token : Value) : Reply × Memory :=
  if eligible reg token then
    let result := prune token xs
    (.normal (.primitive (.flag result.1)),put s i (.registry f result.2))
  else (.typeError,s)

def dispatch (reg : Registered) (s : Memory) (i : ObjectId) (args : List Value) :
    Method → Option Slot → Reply × Memory
  | .deref,some (.ref target) => refResult s target
  | .register,some (.registry f xs) =>
    register reg s i f xs (first args) (first args.tail) (first args.tail.tail)
  | .unregister,some (.registry f xs) => unregister reg s i f xs (first args)
  | _,_ => (.typeError,s)

def run (s : Memory) : Action → Reply × Memory
  | .pure r => (r,s)
  | .installRef i v => (.normal (.object i),put (keep s v) i (.ref (some v)))
  | .installRegistry i f => (.normal (.object i),put s i (.registry f []))
  | .call reg m (.object i) args => dispatch reg s i args m (s.lookup i)
  | .call .. => (.typeError,s)

variable {s t : Memory} {i f : ObjectId} {reg : Registered} {xs ys : List Cell}
  {v target held token : Value}

theorem after_construction (reg : Registered) (s : Memory) (i : ObjectId) (v : Value)
    (gc : Collections (run s (.installRef i v)).2 t) :
    run t (.call reg .deref (.object i) []) = (.normal v,keep t v) := by
  have live : v ∈ (put (keep s v) i (.ref (some v))).kept :=
    List.mem_append_right _ (.head [])
  have slot := (collected_kept (put_here (keep s v) i (.ref (some v))) live gc).1
  rw [run,slot]
  rfl

theorem after_deref {reg' args} (target : s.lookup i = some (.ref (some v)))
    (gc : Collections (run s (.call reg .deref (.object i) args)).2 t) :
    run t (.call reg' .deref (.object i) []) = (.normal v,keep t v) := by
  rw [run,target] at gc
  have slot : (keep s v).lookup i = some (.ref (some v)) := target
  have live : v ∈ (keep s v).kept := List.mem_append_right _ (.head [])
  rw [run,(collected_kept slot live gc).1]
  rfl

theorem after_clear (slot : s.lookup i = some (.ref none)) :
    run s (.call reg .deref (.object i) []) = (.normal .undef,s) := by
  rw [run,slot]
  rfl

theorem invalid_this (slot : s.lookup i = none) (m : Method) (args : List Value) :
    run s (.call reg m (.object i) args) = (.typeError,s) := by
  rw [run,slot]
  cases m <;> rfl

theorem registered_iff :
    register reg s i f xs target held token =
      (.normal .undef,put s i (.registry f (xs ++ [entry target held token]))) ↔
    eligible reg target = true ∧ target ≠ held ∧ (eligible reg token = true ∨ token = .undef) := by
  rw [← permitted_iff,register]
  split
  next yes => exact ⟨fun _ => yes,fun _ => rfl⟩
  next no => exact ⟨fun eq => (by cases eq),fun yes => False.elim (no yes)⟩

theorem removed_iff (valid : eligible reg token = true) :
    (unregister reg s i f xs token).1 = .normal (.primitive (.flag true)) ↔
      ∃ x, x ∈ xs ∧ x.token = some token := by
  rw [unregister,ite_eq_left valid,← prune_found]
  dsimp only
  constructor
  · intro eq
    exact Datum.flag.inj (Value.primitive.inj (Completion.normal.inj eq))
  · intro eq
    rw [eq]

end JsProof.Objects.Weak
