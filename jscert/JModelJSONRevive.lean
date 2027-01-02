import JModelJSONChildren

/-!
Install the empty-key holder, read each property before descending and
call the reviver only after the live updates to all its children. The
completed outcome is independent of all larger depth bounds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONRevive
open Values (Text)
open Objects
open Reviver (Ops Edition)
open JSONEffect
open Flow.Linear (effect Code)
open AsyncMachine (Ends)
variable {S : Type} (ops : Ops S)

def descend (visit : JSONChildren.Visit S) (ed : Edition) :
    Objects.Value → JSONEffect.Op S Unit
  | .object i =>
    JSONEffect.proceed (JSONChildren.keys ops i)
      (JSONChildren.each ops visit (ed.descend (.object i)) i)
  | _ => .done (.normal ())

def walk : Nat → JSONChildren.Visit S
  | 0,_,_,_ => .blocked "reviver depth"
  | n+1,ed,i,k =>
    JSONEffect.proceed (lift fun h => ops.get h i k) fun v =>
      JSONEffect.proceed (descend ops (walk n) ed v) fun _ =>
        lift fun h => ops.call h i k v (ed.context v)

def start (n : Nat) (ed : Edition) (proto : ObjectId) (v : Objects.Value) : JSONEffect.Op S Objects.Value :=
  let newRoot : Code (Heap S) ObjectId :=
    .action (fun h => some (h.allocate (Reviver.root proto v))) "root"
  newRoot.bind fun holder => walk ops n ed holder []

theorem descended {visit act} (free : JSONChildren.Models visit act)
    (ed : Edition) (v : Objects.Value) (h : Heap S) :
    effect (descend ops visit ed v) h = Reviver.descend ops act ed v h := by
  cases v with
  | object i =>
    rw [descend,followed,JSONChildren.names,Reviver.descend]
    exact chain rfl fun names t => JSONChildren.walked _ _ _ free names
  | _ => rfl

theorem driven (n : Nat) : JSONChildren.Models (walk ops n) (Reviver.run ops n) := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ m ih =>
    intro ed i k h
    rw [walk,followed,lifted,Reviver.run]
    refine chain rfl fun v t => ?_
    rw [followed,descended ops ih]
    exact chain rfl fun _ _ => lifted _ _

theorem started (n ed proto v h) :
    effect (start ops n ed proto v) h = Reviver.start ops n ed proto h v := by
  unfold start
  rw [Flow.Linear.sequence,Flow.Linear.action]
  exact driven ops n _ _ _ _

variable {ops} {n m : Nat} {ed : Edition} {proto : ObjectId} {h : Heap S} {v : Objects.Value}
  {out other : Outcome S Objects.Value}

theorem run : Emit (start ops n ed proto v) h out ↔ Reviver.Starts ops n ed proto h v out := by
  rw [emitted,started,Reviver.start_iff]

theorem weaken (ran : Emit (start ops n ed proto v) h out) (more : n ≤ m) :
    Emit (start ops m ed proto v) h out := by
  rw [emitted,started]
  exact Reviver.eventual (run.mp ran) _ more

theorem unique (one : Emit (start ops n ed proto v) h out)
    (two : Emit (start ops m ed proto v) h other) : out = other :=
  Reviver.result_unique (run.mp one) (run.mp two)

def Both (ops : Ops S) (n : Nat) (proto : ObjectId) (h : Heap S) (v : Objects.Value)
    (out : Outcome S Objects.Value) :=
  (∀ table record, Emit (start ops n (.es2026 table record) proto v) h out) ∧
    Emit (start ops n .es2025 proto v) h out

theorem both : Both ops n proto h v out ↔ Reviver.Both ops n proto h v out :=
  and_congr (forall_congr' fun _ => forall_congr' fun _ => run) run

theorem free_callback (independent : Reviver.Independent ops) :
    Emit (start ops n .es2025 proto v) h out ↔ Both ops n proto h v out := by
  rw [emitted,started,Reviver.both_iff independent,both]

end JsProof.JSCert.Registered.JSONRevive
