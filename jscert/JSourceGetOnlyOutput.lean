import JSourceGetOnlySelect
import JSourceGetReceipt

/-! Invert a reply supplied to the actual Get continuation.
    A clean, typed accessor record cannot coincide with a data record.
    Derive cleanliness from the reply shape before recovering the sort. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

inductive UniqueGet.Yields : Option Descriptor → Objects.Value → Prop where
  | none : Yields none .undef
  | data {v : Objects.Value} {w e f : Bool} : Yields (some (.data v w e f)) v

theorem UniqueGet.returned
    (eq : op {} "dret" [x,y] = answer t addr) : x = t ∧ y = addr := by
  have clean := node_inputs eq
  have result : op {} "dret" [x,y] = answer x y := compute_eq r175 clean rfl
  exact pair_args (T.node.inj (result.symm.trans eq)).2

theorem UniqueGet.some_shape (x : E .t_attributes)
    (eq : op {} "full_descriptor_some" [x.val] = readDescriptor d) :
    ∃ field, d = some field ∧ x.val = .attr field := by
  cases d with
  | none => exact False.elim (Forced.attr_not_missing (a:=x) eq)
  | some field =>
    have clean := single_arg (show (op {} "full_descriptor_some" [x.val]).ok = true by
      rw [eq]; simp [readDescriptor,T.ok])
    have h : op {} "full_descriptor_some" [x.val] = x.val :=
      compute_eq r287 (single_ok clean) rfl
    exact ⟨field,rfl,h.symm.trans eq⟩

theorem UniqueGet.data_shape (a : E .t_attributes_data) (yields : UniqueGet.Yields d v)
    (eq : op {} "full_descriptor_some" [(F.attributes_data_of_1 a).val] = readDescriptor d) :
    ∃ w e f, a = Field.data v w e f := by
  obtain ⟨desc,found,cast⟩ := UniqueGet.some_shape _ eq
  cases yields with
  | none => cases found
  | @data _ w e f =>
    cases found
    have clean := single_arg (show (op {} "attributes_data_of" [a.val]).ok = true by
      change (F.attributes_data_of_1 a).val.ok = true
      rw [cast]; simp [T.ok])
    have h : (F.attributes_data_of_1 a).val = a.val :=
      compute_eq r100 (single_ok clean) rfl
    exact ⟨w,e,f,Subtype.ext (h.symm.trans cast)⟩

theorem UniqueGet.no_accessor (a : E .t_attributes_accessor)
    (yields : UniqueGet.Yields d v) :
    op {} "full_descriptor_some" [(F.attributes_accessor_of_1 a).val] ≠ readDescriptor d := by
  intro eq
  obtain ⟨desc,found,cast⟩ := UniqueGet.some_shape _ eq
  have clean := single_arg (show (op {} "attributes_accessor_of" [a.val]).ok = true by
    change (F.attributes_accessor_of_1 a).val.ok = true
    rw [cast]; simp [T.ok])
  obtain ⟨g,s,e,c,shape⟩ := Stored.typed a.property clean
  have h : (F.attributes_accessor_of_1 a).val = a.val :=
    compute_eq r89 (single_ok clean) rfl
  rw [h,shape] at cast
  cases yields <;> cases found
  cases cast

theorem UniqueGet.finish (safe : st.val.ok = true) (yields : UniqueGet.Yields d v)
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_2" [x,answer st.val (readDescriptor d)]) :
    out.val = normalOut st.val (.val v) := by
  cases at_spec_object_get_2 run code (quiet rfl) with
  | red_spec_object_get_2_undef _ t _ _ =>
    obtain ⟨se,eq⟩ := UniqueGet.returned (x:=t.val) (y:=F.full_descriptor_undef_0.val)
      (pair_args (unwrap r830 code).2).2
    have same : t = st := Subtype.ext se
    subst t
    cases yields with
    | none => exact DataGet.undefined safe
    | data => rw [missing_node] at eq; cases eq
  | red_spec_object_get_2_data _ t _ _ a _ chosen =>
    obtain ⟨se,eq⟩ := UniqueGet.returned (x:=t.val)
      (y:=(F.full_descriptor_some_1 (F.attributes_data_of_1 a)).val)
      (pair_args (unwrap r830 code).2).2
    have same : t = st := Subtype.ext se
    subst t
    obtain ⟨w,e,f,rfl⟩ := UniqueGet.data_shape a yields eq
    rw [chosen]
    exact DataGet.normal safe v w e f
  | red_spec_object_get_2_accessor _ t _ _ a _ _ =>
    exact False.elim (UniqueGet.no_accessor a yields (UniqueGet.returned (x:=t.val)
      (y:=(F.full_descriptor_some_1 (F.attributes_accessor_of_1 a)).val)
      (pair_args (unwrap r830 code).2).2).2)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.returned
#print axioms JsProof.JSCert.Source.UniqueGet.some_shape
#print axioms JsProof.JSCert.Source.UniqueGet.data_shape
#print axioms JsProof.JSCert.Source.UniqueGet.no_accessor
#print axioms JsProof.JSCert.Source.UniqueGet.finish
