import FlowTemporalAccessorCreate

/-!
A read uses the ordinary Get evaluator with the actual dispatch,
inherited field, newly allocated receiver and an empty argument list.
The optional typeof assertion obtains its value with another Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open TemporalWorld

def read (r : TemporalAccessor.Realm) (s : Site) (i : ObjectId) : Code S V :=
  .action (fun w => do
    let (.normal val,h) ← Objects.get (dispatch r s w) w.heap i (key s.field) (.object i) 2
      | none
    return (val,{w with heap := h})) "getter did not return a value"

theorem read_result {y : V} (h : Obtained r s t i a.expected) :
    Flow.Runs sys (read r s i) t y u ↔ a.expected.value = y ∧ t = u := by
  have known : Flow.Runs sys (read r s i) t a.expected.value t := by
    rw [read,Flow.Runs.action_iff,get_iff.mp h.inherited]
    rfl
  exact ⟨deterministic known,fun ⟨e1,e2⟩ => by cases e1; cases e2; exact known⟩

def exactValue : Scalar → Bool
  | .integer n => TemporalFields.exactInt n
  | _ => true

theorem exact_value {y : Scalar} : exactValue y = true ↔ y.Exact := by
  cases y with
  | integer => exact TemporalFields.integer_iff
  | _ => exact ⟨fun _ => trivial,fun _ => rfl⟩

def checkValue (r : TemporalAccessor.Realm) (s : Site) (a : Row)
    (i : ObjectId) (v : Payload) : Code S Unit :=
  (read r s i).bind fun y =>
    ensure (decide (Projection.read v s.field = some a.expected) &&
      exactValue a.expected && decide (y = a.expected.value))

theorem check_value (made : Made strict r s a w t i v) (live : Live r s w) :
    Flow.Runs sys (checkValue r s a i v) t () u ↔
    Projection.read v s.field = some a.expected ∧ a.expected.Exact ∧
    Obtained r s t i a.expected ∧ t = u := by
  rw [checkValue,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨y,_,get,check⟩
    rw [ensure_iff,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,exact_value] at check
    obtain ⟨⟨⟨ok,safe⟩,_⟩,rfl⟩ := check
    have hit := made.getter live ok
    exact ⟨ok,safe,hit,((read_result hit).mp get).2⟩
  · rintro ⟨ok,safe,hit,rfl⟩
    refine ⟨_,_,(read_result hit).mpr ⟨rfl,rfl⟩,ensure_iff.mpr ⟨?_,rfl⟩⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,exact_value,decide_eq_true_eq]
    exact ⟨⟨ok,safe⟩,rfl⟩

def checkType (r : TemporalAccessor.Realm) (s : Site) (a : Row)
    (i : ObjectId) : Code S Unit :=
  match a.typeTest with
  | none => .done ()
  | some label => (read r s i).bind fun y =>
    ensure (a.binding.isSome && decide (IntrinsicType.typeOf r.calls y = .primitive (.text label)))

theorem check_type (hit : Obtained r s t i a.expected) :
    Flow.Runs sys (checkType r s a i) t () u ↔ Repeated r s t i a ∧ t = u := by
  unfold checkType
  cases test : a.typeTest with
  | none =>
    rw [Flow.Runs.done_iff,and_iff_right rfl]
    have none : Repeated r s t i a := fun _ present => by rw [test] at present; cases present
    exact (and_iff_right none).symm
  | some label =>
    rw [Flow.Runs.bind_iff]
    constructor
    · rintro ⟨y,_,get,check⟩
      obtain ⟨eq,rfl⟩ := (read_result hit).mp get
      cases eq
      rw [ensure_iff,Bool.and_eq_true,decide_eq_true_eq] at check
      refine ⟨fun actual present => ?_,check.2⟩
      rw [test] at present
      cases present
      exact ⟨check.1.1,hit,check.1.2⟩
    · rintro ⟨again,rfl⟩
      obtain ⟨bound,_,tag⟩ := again _ test
      refine ⟨_,_,(read_result hit).mpr ⟨rfl,rfl⟩,ensure_iff.mpr ⟨?_,rfl⟩⟩
      exact Bool.and_eq_true_iff.mpr ⟨bound,decide_eq_true tag⟩

end JsProof.Test262.TemporalAccessorComposition
