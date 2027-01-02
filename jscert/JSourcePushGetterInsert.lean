import JSourcePushGetterPath
import JSourceAddRun

/-! Ordinary Put on an extensible receiver with a vacant prototype chain. -/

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

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

variable {p : E .t_prim} {d : Values.Datum} {en co : Bool} {final : E .t_state}

variable {b : E .t_bool} {r : Getter}

theorem FreshPut.vacant (ready : HeapReplay.Ready st l o c m)
    (ordinary : slot (record o c m) "object_get_own_prop_" = atom "builtin_get_own_prop_default")
    (lookup : slot (record o c m) "object_get_prop_" = atom "builtin_get_prop_default")
    (empty : o.own (.string word) = none) : Vacant st.val l.val word := by
  refine ⟨⟨ready.pointer,⟨o,?_,empty⟩,?_⟩,?_⟩ <;> rw [ready.found]
  · rfl
  · exact ordinary
  · exact lookup

theorem FreshPut.probe (state : StateOK st.val) (chain : ChainMiss st.val word l.val)
    (name : key.val = units word) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) r) ↔
      r = DataGet.missing st := by
  constructor
  · intro run
    have reply := lookup_missing state chain run (by
      change op {} "spec_object_get_prop" [l.val,key.val] = _
      rw [name]
      exact node_eq r835 (both_ok chain.here.valid (text_clean _)))
    exact Subtype.ext (reply.trans (DataGet.empty state.clean).2.symm)
  · rintro rfl
    exact lookup_exists cfg cx state chain name rfl

/-- A direct proof for an ordinary open receiver. Both internal property
queries, CanPut, DefineOwnProperty and the final completion are derived
from the input heap. In particular, the prototype may have any number
of ordinary links before reaching null. -/
theorem FreshPut.insert (heap : FreshPut.Room st l o c m word i)
    (vacant : Vacant st.val l.val word) (valid : Text.Valid word)
    (clean : b.val.ok = true) (eq : x.val = .val v)
    (live : Typed.Invariant.Value st.val (.val v)) (cfg : Input) (cx : E .t_execution_ctx) :
    let final := heap.ready.put valid (.fresh v)
    Property.Frame st final l word ∧
    Property.readOwn final.val l.val (.string word) = some (.fresh v) ∧
    final ≠ st ∧
    ∀ out, Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 l (HeapReplay.key valid) x b) out) ↔
        out.val = normalOut final.val emptyRV := by
  intro final
  have frame : Property.Frame st final l word := Property.Frame.data heap.ready valid heap.state live
  have written : Property.readOwn final.val l.val (.string word) = some (.fresh v) := by
    unfold Property.readOwn final
    rw [(heap.ready.afterPut valid (.fresh v)).found]
    exact Object.own_put _ _ _
  have before : Property.readOwn st.val l.val (.string word) = none := by
    obtain ⟨a,here,no⟩ := vacant.object
    unfold Property.readOwn
    rw [here]
    exact no
  have chain : ChainMiss st.val word l.val := .next vacant heap.parent heap.chain
  refine ⟨frame,written,fun same => ?_,?_⟩
  · rw [same,before] at written
    cases written
  intro out
  have selected := fun p => FreshDefine.ordinary_query (cfg:=cfg) (cx:=cx) (r:=p)
    (key:=HeapReplay.key valid) heap.state vacant rfl
  have lookup := fun p => FreshPut.probe (cfg:=cfg) (cx:=cx) (r:=p) (l:=l)
    (key:=HeapReplay.key valid) heap.state chain rfl
  have value : x = StringPut.item v := Subtype.ext (eq.trans (StringPut.value v).symm)
  rw [value,FreshPut.raw_iff heap rfl clean lookup selected,
    FreshPut.commit_iff heap valid clean selected frame.state]
  exact ⟨fun h => (congrArg Subtype.val h).trans (void_result frame.state),
    fun h => Subtype.ext (h.trans (void_result frame.state).symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FreshPut.vacant
#print axioms JsProof.JSCert.Source.FreshPut.probe
#print axioms JsProof.JSCert.Source.FreshPut.insert
