import FlowAsyncForWritePorts

/-! Each key incurs its own harness check in enumeration order.
    Abrupt assignment skips both key checks and the counter increment.
    The pattern evaluator performs the ordinary Reference writes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

open Destructuring (Key checked)
open AsyncForWrite (Names)
open BindingComposition (Exact next machine atomStep atomic chain value unavailable)

def keys : List Key → List String → BindingComposition.Code Unit
  | [],[] => .done (.ok ())
  | k :: ks,x :: xs =>
      next (atomStep (checked (decide (k = .name x)))) fun _ => keys ks xs
  | _,_ => .blocked "mismatched property names"

theorem keys_exact (ks : List Key) (xs : List String) :
    Exact machine (keys ks xs) (AsyncForWrite.names ks xs) := by
  induction ks generalizing xs with
  | nil =>
    cases xs with
    | nil => exact value ()
    | cons => exact unavailable
  | cons k ks ih =>
    cases xs with
    | nil => exact unavailable
    | cons x xs =>
      rw [keys,AsyncForWrite.names]
      exact chain (atomic _) fun _ => ih xs

def named (plan : Names) : BindingComposition.Code Unit :=
  next (atomStep (Destructuring.Write.objectFields plan.source)) fun pair =>
    let labels := pair.2.map Prod.fst
    next (atomStep (checked (decide (labels.length = plan.keys.length)))) fun _ =>
      keys labels plan.keys

theorem named_exact (plan : Names) :
    Exact machine (named plan) (AsyncForWrite.named plan) := by
  rw [named,AsyncForWrite.named]
  apply chain (atomic _)
  rintro ⟨_,fields⟩
  exact chain (atomic _) fun _ => keys_exact _ _

def count (p : AsyncForWrite.Program) : BindingComposition.Code Unit :=
  match p.names with
  | none => .send (.check false (.bump "iterCount"))
  | some plan => next (named plan) fun _ => .send (.check false (.bump "iterCount"))

theorem count_exact (p : AsyncForWrite.Program) :
    Exact machine (count p) (AsyncForWrite.countBody p) := by
  rw [count,AsyncForWrite.countBody]
  cases p.names with
  | none => exact BindingComposition.test_exact _ _
  | some plan => exact chain (named_exact plan) fun _ => BindingComposition.test_exact _ _

def iteration (strict helpers : Bool) (p : AsyncForWrite.Program) (v : Destructuring.Value) :=
  next (AssignmentComposition.body strict helpers p.loop v) fun _ => count p

theorem iteration_exact (strict helpers : Bool) (p : AsyncForWrite.Program)
    (v : Destructuring.Value) :
    Exact machine (iteration strict helpers p v) (AsyncForWrite.iteration strict helpers p v) := by
  rw [iteration,AsyncForWrite.iteration]
  exact chain (AssignmentComposition.body_exact _ _ _ _) fun _ => count_exact _

end JsProof.Test262.AsyncForWriteComposition
