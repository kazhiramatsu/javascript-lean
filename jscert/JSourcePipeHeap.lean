import JSourcePipeSource
import JSourceCreation

/-! Existing objects retain their exact representation as each strict
function and its prototype are created. This is stronger than liveness.
A list of method slots can be transported unchanged across these steps.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}
abbrev Ref := E .t_object_loc

variable {cfg : Input} {st mid post : St} {caller : Ctx} {recv : E .t_value}
  {fn : Ref} {fns : List Ref} {s t u : T} {out : E .t_out}

def Preserved (s t : T) : Prop :=
  ∀ k, IsObj (getObj s k) → getObj t k = getObj s k

theorem Preserved.trans (a : Preserved s t) (b : Preserved t u) : Preserved s u := by
  intro k live
  have eq := a k live
  exact (b k (eq.symm ▸ live)).trans eq

structure Basis (s : T) : Prop where
  state : StateOK s
  root : Typed.Invariant.Chain s Binding.root.val
  thrower : LiveAccessor s (some 73)

theorem basis : Basis F.state_initial_0.val :=
  ⟨initial_typed_state,Binding.caller_chain,Binding.caller_thrower⟩

theorem Basis.later (b : Basis s) (valid : StateOK t) (growth : Later s t) : Basis t :=
  ⟨valid,b.root.later growth,growth.accessor _ b.thrower⟩

def Body (s : T) (fn : Ref) (p : Package) :=
  Binding.Slots (getObj s fn.val) Binding.root.val (Binding.functionBody p.cmds (Binding.origin p.text)).val

inductive Resident (s : T) : List Ref → List Package → Prop where
  | nil : Resident s [] []
  | cons {fn : Ref} {fns : List Ref} {p : Package} {ps : List Package}
      (head : Body s fn p) (tail : Resident s fns ps) : Resident s (fn :: fns) (p :: ps)

theorem Body.preserve (present : Body s fn p) (kept : Preserved s t) : Body t fn p := by
  unfold Body
  rw [kept _ present.object]
  exact present

theorem Resident.preserve (present : Resident s fns ps) (kept : Preserved s t) :
    Resident t fns ps := by
  induction present with
  | nil => exact .nil
  | cons here _ ih => exact .cons (here.preserve kept) ih

theorem Resident.length (present : Resident s fns ps) : fns.length = ps.length := by
  induction present with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def locations (n count : Nat) : List Ref := (List.range' n count 2).map WithStmt.pointer

theorem distinct_locations (n count : Nat) : (locations n count).Nodup := by
  refine (List.nodup_range' 2).map WithStmt.pointer ?_
  intro i j ne eq
  exact ne (address_inj.mp (congrArg Subtype.val eq))

theorem locations_cons (n count : Nat) :
    locations n (count+1) = WithStmt.pointer n :: locations (n+2) count := rfl

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.Preserved.trans
#print axioms JsProof.JSCert.Source.Pipe.basis
#print axioms JsProof.JSCert.Source.Pipe.Basis.later
#print axioms JsProof.JSCert.Source.Pipe.Body.preserve
#print axioms JsProof.JSCert.Source.Pipe.Resident.preserve
#print axioms JsProof.JSCert.Source.Pipe.Resident.length
#print axioms JsProof.JSCert.Source.Pipe.distinct_locations
#print axioms JsProof.JSCert.Source.Pipe.locations_cons
