import JSourceGetData

/-! Lift a pair of successful own-property derivations to ordinary
    [[GetProperty]] and [[Get]]. JsPrettyRules.v 1663, 1754–1765,
    5201–5216. There is no walk up the prototype chain on a hit. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}

structure DataGet.Methods (st : E .t_state) (l : E .t_object_loc) : Prop where
  clean : st.val.ok = true
  property : holds (F.object_method_4 F.object_get_prop__0 st l F.builtin_get_prop_default_0)
  get : holds (F.object_method_4 F.object_get__0 st l F.builtin_get_default_0)

theorem DataGet.methods (ready : HeapReplay.Ready st l o c m)
    (lookup : slot (record o c m) "object_get_prop_" = atom "builtin_get_prop_default")
    (get : slot (record o c m) "object_get_" = atom "builtin_get_default") :
    DataGet.Methods st l :=
  ⟨ready.state,
    ready.method (node_eq (xs:=[]) r345 rfl) (node_eq (xs:=[]) r134 rfl) lookup,
    ready.method (node_eq (xs:=[]) r342 rfl) (node_eq (xs:=[]) r129 rfl) get⟩

structure DataGet.Both (cfg : Input) (j : Judgment) : Prop where
  reference : Typed.Derives cfg j
  execution : Execution.Derives cfg j

variable {r : E (.reply .t_full_descriptor)} {d : Descriptor}

theorem DataGet.convert (safe : st.val.ok = true)
    (issued : DataGet.Both cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) r))
    (eq : r.val = answer st.val (.attr d)) :
    DataGet.Both cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) (DataGet.own st d)) := by
  have identity : r = DataGet.own st d := Subtype.ext (eq.trans (StringOwn.emitted safe d).symm)
  exact identity ▸ issued

theorem DataGet.property (methods : DataGet.Methods st l)
    (own : DataGet.Both cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) (DataGet.own st d))) :
    DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2 l key) (DataGet.own st d)) := by
  constructor
  · refine .red_spec_object_get_prop st cx l key _ _ methods.property ?_
    exact .red_spec_object_get_prop_1_default st cx l key _ _ own.reference
      (.red_spec_object_get_prop_2_not_undef st st cx l key (HeapReplay.attribute d))
  · refine .red_spec_object_get_prop st cx l key _ _ methods.property ?_
    exact .red_spec_object_get_prop_1_default st cx l key _ _ own.execution
      (.red_spec_object_get_prop_2_not_undef st st cx l key (HeapReplay.attribute d))

theorem DataGet.finish (safe : st.val.ok = true) (receiver : E .t_value)
    (v : Objects.Value) (w e f : Bool) (cfg : Input) (cx : E .t_execution_ctx) :
    DataGet.Both cfg (.expr st cx
      (F.spec_object_get_2_2 receiver (DataGet.own st (.data v w e f))) (DataGet.result st v w e f)) := by
  rw [← DataGet.dret safe]
  exact ⟨.red_spec_object_get_2_data st st cx receiver (Field.data v w e f) _ rfl,
    .red_spec_object_get_2_data st st cx receiver (Field.data v w e f) _ rfl⟩

theorem DataGet.access (methods : DataGet.Methods st l)
    (found : DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2 l key)
      (DataGet.own st (.data v w e f)))) :
    DataGet.Both cfg (.expr st cx (F.spec_object_get_2 l key) (DataGet.result st v w e f)) := by
  have complete := DataGet.finish methods.clean (F.value_object_1 l) v w e f cfg cx
  constructor
  · refine .red_spec_object_get st cx l key _ _ methods.get ?_
    exact .red_spec_object_get_1_default st cx _ l key _ _ found.reference complete.reference
  · refine .red_spec_object_get st cx l key _ _ methods.get ?_
    exact .red_spec_object_get_1_default st cx _ l key _ _ found.execution complete.execution

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.DataGet.methods
#print axioms JsProof.JSCert.Source.DataGet.convert
#print axioms JsProof.JSCert.Source.DataGet.property
#print axioms JsProof.JSCert.Source.DataGet.finish
#print axioms JsProof.JSCert.Source.DataGet.access
