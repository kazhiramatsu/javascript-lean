import JSiteProtoCounter
import JPreservationWithConstruct

/-!
Two writes at the freshly allocated address reduce to one insertion.
The prototype has to be a live object in the old state or null. Thus
the old value cannot designate the address about to be allocated.
-/
namespace JsProof.JSCert.Typed.Invariant.Prototype
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {p : E .t_value} {i : Nat}
  {o : Objects.Object} {c m : T} {parent : Option Nat} {cfg : Input} {ctx : Typed.Context}
variable {n : Nat}

def Available (s : T) (parent : Option Nat) : Prop :=
  ∀ i, parent = some i → IsObj (getObj s (loc i))

theorem available {st : T} (value : Value st (edge parent)) : Available st parent := by
  rintro i rfl
  exact Value.location value

theorem prior (allowed : Available s.val parent) : Value s.val (edge parent) := by
  cases parent with
  | none => exact .primitive .null
  | some i => exact .object (allowed i rfl)

theorem no_alias {st : T} (alloc : Allocation st n) (allowed : Available st parent) :
    edge parent ≠ address n := by
  cases parent with
  | none => intro h; cases h
  | some i =>
    intro h
    have old := (allowed i rfl).clean
    change loc i = address n at h
    rw [h,alloc.fresh.1] at old
    simp [T.ok] at old

theorem assigned_twice (m k x y : T) : putKey (putKey m k x) k y = putKey m k y := by
  have previous : removeKey (putKey m k x) k = removeKey m k := by
    change ls ((pair k x :: m.args.filter (fun p => p.atN 0 != k)).filter
      (fun p => p.atN 0 != k)) = _
    have first : ((pair k x).atN 0 != k) = false := by
      change (k != k) = false
      simp [bne,T.beq_iff]
    rw [List.filter_cons,first]
    simp only [Bool.false_eq_true,ite_false,List.filter_filter,Bool.and_self]
    rfl
  unfold putKey at *
  rw [previous]

theorem replace_insert {st : T} (a : Allocation st n) (x y : T) :
    store (insertObject st n x) (address n) y = insertObject st n y := by
  obtain ⟨m,e,rfl⟩ := a.layout
  exact congrArg (fun objects => frame objects e (n+1)) (assigned_twice m (address n) x y)

def label := units [79,98,106,101,99,116]
def shape (parent : Option Nat) := newObject (edge parent) label
def inserted (s : T) (n : Nat) (parent : Option Nat) := insertObject s n (shape parent)

theorem body (parent : Option Nat) :
    shape parent = record { prototype := parent } label nilV := by
  cases parent <;> rfl

theorem fresh {st : T} (hs : StateOK st) (allowed : Available st parent) :
    Fresh st (shape parent) := by
  apply Fresh.ordinary hs _ [79,98,106,101,99,116]
  cases parent with
  | none => exact .inl rfl
  | some i => exact .inr ⟨i,rfl,allowed i rfl⟩

theorem prepared {st : T} (a : Allocation st n) (h : checkTables st = true) :
    checkTables (inserted st n parent) = true := by
  obtain ⟨m,e,rfl⟩ := a.layout
  unfold inserted insertObject
  apply payload_put
  · exact h
  · rw [body]; rfl
  · exact Nat.succ_pos _

end JsProof.JSCert.Typed.Invariant.Prototype
