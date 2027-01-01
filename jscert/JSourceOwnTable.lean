import JSourceBlockedTests
import JSourceReplayWrite

/-! The ordinary child of the string method, before character lookup.
    This is the unchanged execution judgment. Only a local typed record
    with a successful fetch is needed, not a complete initial realm. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

def StringOwn.Probe (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (k : E .t_string) (r : Getter) : Prop :=
  Execution.Derives cfg (.spec st cx
    (F.spec_object_get_own_prop_1_3 F.builtin_get_own_prop_default_0 l k) r)

theorem StringOwn.probe_exists (cfg : Input) (cx : E .t_execution_ctx)
    (r : HeapReplay.Ready st l o c m) (valid : Text.Valid word) :
    ∃ prior, StringOwn.Probe cfg st cx l (HeapReplay.key valid) prior := by
  cases seen : o.own (.string word) with
  | none =>
    exact ⟨_,Execution.Derives.red_spec_object_get_own_prop_1_default st cx l _ _ _
      ((r.property_iff valid none).mpr seen)
      (Execution.Derives.red_spec_object_get_own_prop_2_none st cx l _)⟩
  | some d =>
    exact ⟨_,Execution.Derives.red_spec_object_get_own_prop_1_default st cx l _ _ _
      ((r.property_iff valid (some d)).mpr seen)
      (Execution.Derives.red_spec_object_get_own_prop_2_some_data st cx l _
        (HeapReplay.attribute d))⟩

variable {q : GetRequest} {x y : T} {d : Option Descriptor}

theorem StringOwn.selected (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.spec st cx q out))
    (code : q.val = .node "spec_object_get_own_prop_2" [x,y,opt T.attr d]) :
    out.val = answer st.val (readDescriptor d) := by
  cases d with
  | none => exact Forced.empty safe run code
  | some desc =>
    cases at_spec_object_get_own_prop_2 run code (quiet rfl) with
    | red_spec_object_get_own_prop_2_none =>
      have noneEq := (triple (unwrap r834 code).2).2.2
      have nil : (@F.None_0 .t_attributes).val = absent := node_eq (xs := []) r69 rfl
      rw [nil] at noneEq
      exact False.elim ((by decide : ("None" : String) ≠ "Some") (T.node.inj noneEq).1)
    | red_spec_object_get_own_prop_2_some_data _ _ _ _ v =>
      have hit : v.val = .attr desc := singleton (unwrap r70
        (triple (unwrap r834 code).2).2.2).2
      change op {} "ret" [st.val,op {} "full_descriptor_some" [v.val]] = answer st.val (.attr desc)
      have good : (T.attr desc).ok = true := by simp [T.ok]
      rw [hit,compute_eq (v := .attr desc) r287 (single_ok good) rfl]
      exact compute_eq r486 (both_ok safe good) rfl

set_option backward.match.sparseCases true in
theorem StringOwn.observed (r : HeapReplay.Ready st l o c m)
    (test : op {} "object_property" [st.val,l.val,units word,y] = yes) :
    y = opt T.attr (o.own (.string word)) := by
  have byKey (s p : T) : heapOps "object_property" [s,p,units word,y] =
      match (getObj s p).atN 0 with
      | .obj obj => some (flag (opt T.attr (obj.own (.string word)) == y))
      | _ => some no := by rfl
  have calcEq : compute {} "object_property" [st.val,l.val,units word,y] =
      some (flag (opt T.attr (o.own (.string word)) == y)) := by
    rw [compute,byKey,r.found]
    rfl
  exact ((tested r356 calcEq).mp test).2

private theorem opt_clean (entry : Option Descriptor) : (opt T.attr entry).ok = true := by
  cases entry <;> simp [opt,absent,present,atom,T.ok]

theorem StringOwn.probe_result (r : HeapReplay.Ready st l o c m)
    (valid : Text.Valid word) (run : StringOwn.Probe cfg st cx l (HeapReplay.key valid) out) :
    out.val = answer st.val (readDescriptor (o.own (.string word))) := by
  have code : (F.spec_object_get_own_prop_1_3 F.builtin_get_own_prop_default_0 l
      (HeapReplay.key valid)).val = .node "spec_object_get_own_prop_1"
      [atom "builtin_get_own_prop_default",l.val,units word] := by
    change op {} "spec_object_get_own_prop_1"
      [op {} "builtin_get_own_prop_default" [],l.val,units word] = _
    rw [node_eq (xs := []) r132 rfl]
    exact node_eq r833 (three_ok (atom_clean _) r.pointer (text_clean _))
  unfold StringOwn.Probe at run
  generalize F.spec_object_get_own_prop_1_3 F.builtin_get_own_prop_default_0 l
    (HeapReplay.key valid) = q at code run
  cases at_spec_object_get_own_prop_1 run code (quiet rfl) with
  | red_spec_object_get_own_prop_1_default _ _ ptr key entry _ test next =>
    obtain ⟨_,addr,raw⟩ := triple (unwrap r833 code).2
    have g : op {} "object_property" [st.val,ptr.val,key.val,entry.val] = yes := test
    rw [addr,raw] at g
    apply StringOwn.selected (x := l.val) (y := units word) r.state next
    change op {} "spec_object_get_own_prop_2" [ptr.val,key.val,entry.val] = _
    rw [addr,raw,StringOwn.observed r g]
    exact node_eq r834 (three_ok r.pointer (text_clean _) (opt_clean _))
  | red_spec_object_get_own_prop_args_obj =>
    have eq := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_args_obj" : String) ≠
      "builtin_get_own_prop_default") (unwrap r131 eq).1)
  | red_spec_object_get_own_prop_string =>
    have eq := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_string" : String) ≠
      "builtin_get_own_prop_default") (unwrap r133 eq).1)

theorem StringOwn.probe_iff (r : HeapReplay.Ready st l o c m) (valid : Text.Valid word) :
    StringOwn.Probe cfg st cx l (HeapReplay.key valid) out ↔
    out.val = answer st.val (readDescriptor (o.own (.string word))) := by
  refine ⟨StringOwn.probe_result r valid,fun h => ?_⟩
  obtain ⟨prior,run⟩ := StringOwn.probe_exists cfg cx r valid
  have same : prior = out := Subtype.ext ((StringOwn.probe_result r valid run).trans h.symm)
  exact same ▸ run

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringOwn.probe_exists
#print axioms JsProof.JSCert.Source.StringOwn.selected
#print axioms JsProof.JSCert.Source.StringOwn.observed
#print axioms JsProof.JSCert.Source.StringOwn.probe_result
#print axioms JsProof.JSCert.Source.StringOwn.probe_iff
