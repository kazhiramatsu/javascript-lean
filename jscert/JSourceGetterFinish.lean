import JSourceGetterDispatch

/-! Rule out both the missing and data alternatives by the descriptor
    actually returned, recover the receiver and state, and expose the
    getter child with its exact arguments and outcome. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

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

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


theorem Accessor.finish
    (run : Execution.Derives cfg (.expr st cx p out))
    (code : p.val = .node "spec_object_get_2" [receiver.val,
      answer st.val (readDescriptor (some (.accessor g setter e f)))]) :
    Accessor.Next (Execution.Derives cfg) st cx receiver g out := by
  cases at_spec_object_get_2 run code (quiet rfl) with
  | red_spec_object_get_2_undef _ t _ _ =>
    have no := (UniqueGet.returned (x:=t.val) (y:=F.full_descriptor_undef_0.val)
      (pair_args (unwrap r830 code).2).2).2
    rw [missing_node] at no
    cases no
  | red_spec_object_get_2_data _ t _ _ a _ _ =>
    exact False.elim (Accessor.no_data a (UniqueGet.returned (x:=t.val)
      (y:=(F.full_descriptor_some_1 (F.attributes_data_of_1 a)).val)
      (pair_args (unwrap r830 code).2).2).2)
  | red_spec_object_get_2_accessor _ t _ this a _ child =>
    obtain ⟨stateEq,eq⟩ := UniqueGet.returned (x:=t.val)
      (y:=(F.full_descriptor_some_1 (F.attributes_accessor_of_1 a)).val)
      (pair_args (unwrap r830 code).2).2
    have same : t = st := Subtype.ext stateEq
    have got : this = receiver := Subtype.ext (pair_args (unwrap r830 code).2).1
    have clean := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at clean
    have good : receiver.val.ok = true := got ▸ clean.1
    subst t this
    cases Accessor.descriptor a eq
    apply Accessor.select child
    change op {} "spec_object_get_3" [receiver.val,
      (F.attributes_accessor_get_1 (Field.access g setter e f)).val] = _
    rw [Accessor.getter]
    exact node_eq r831 (both_ok good (Accessor.option_clean g))

theorem Accessor.recover (path : Inherited.Path st word l (some (.accessor g setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (run : Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out)) :
    Accessor.Next (Execution.Derives cfg) st cx (F.value_object_1 l) g out := by
  have code : (F.spec_object_get_2 l key).val = .node "spec_object_get" [l.val,units word] := by
    change op {} "spec_object_get" [l.val,key.val] = _
    rw [name]
    exact node_eq r828 (both_ok path.valid.2 (text_clean _))
  obtain ⟨_,next,reply⟩ := UniqueGet.tail_receiver (path.at_receiver valid get) run code
  apply Accessor.finish (setter:=setter) (e:=e) (f:=f) next
  change _ = T.node _ [op {} "value_object" [l.val],_]
  rw [ptr_node path.valid.2]
  exact reply

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.finish
#print axioms JsProof.JSCert.Source.Accessor.recover
