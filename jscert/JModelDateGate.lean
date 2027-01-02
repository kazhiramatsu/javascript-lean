import Test262DateBrand
import FlowSeries

/-!
Check the Date slot before entering any method body. The continuation
may be an arbitrary plan in an open machine. A missing slot bypasses
it and preserves the entire world, including prior argument effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateGate
open Test262 Test262.DateBrand
open Objects Objects.Dates
open DateRealm (Realm Live)
open GeneratorMeta (V key str)
open Flow (Plan Runs System)


abbrev Store := Dates.World Nat
abbrev Code (Q R : Type) := Plan Store Q R
abbrev Body (Q R A : Type) :=
  ObjectId → Epoch → List V → Code Q R (Objects.Completion A)

variable {Q R : Type} {sys : System Store Q R}
  {w t : Store} {r : Realm} {m : Method} {v : V}
  {strict : Bool} {seed : SymbolId} {args : List V}
variable {A : Type} {k : Body Q R A} {out : Objects.Completion A}

def enter (self : V) (args : List V) (k : Body Q R A) : Code Q R (Objects.Completion A) :=
  .read fun w =>
    match w.slot self with
    | none => .done .typeError
    | some (i,time) => k i time args

theorem accepted {i : ObjectId} {time : Epoch} (present : w.internal i = some time) :
    Runs sys (enter (.object i) args k) w out t ↔ Runs sys (k i time args) w out t := by
  rw [enter,Runs.read_iff,Dates.World.slot,present]
  exact Iff.rfl

theorem rejected (missing : w.slot v = none) :
    Runs sys (enter v args k) w out t ↔ .typeError = out ∧ w = t := by
  rw [enter,Runs.read_iff,missing]
  exact Runs.done_iff

def lift (body : Dates.Body Nat A) : Body Q R A := fun i time args =>
  .action (body i time args) "unsupported date operation"

theorem invokes {body : Dates.Body Nat A} :
    Runs sys (enter v args (lift body)) w out t ↔ Dates.enter w v args body = some (out,t) := by
  rw [enter,Runs.read_iff,Dates.enter]
  cases w.slot v with
  | none => rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
  | some pair =>
    obtain ⟨_,_⟩ := pair
    exact Runs.action_iff

def skips (sys : System Store Q R) (w : Store) (v : V) (args : List V) :=
  ∀ (A : Type) (k : Body Q R A), Runs sys (enter v args k) w .typeError w

theorem slot_iff : skips sys w v args ↔ w.slot v = none := by
  constructor
  · intro all
    exact (Dates.rejected_iff (A := Unit) args).mp (fun body => invokes.mp (all _ (lift body)))
  · intro missing A k
    exact (rejected missing).mpr ⟨rfl,rfl⟩

theorem bypassed : skips sys w v args ↔ Rejected w v args := by
  rw [slot_iff]
  exact ⟨fun h _ => (Dates.rejected_iff args).mpr h,fun ok =>
    (Dates.rejected_iff args).mp (ok Unit)⟩

end JsProof.JSCert.Registered.DateGate
