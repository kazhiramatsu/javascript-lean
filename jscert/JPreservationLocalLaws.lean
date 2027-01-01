import JPreservationLocalGet

/-!
Composition and observations of the store via the actual ES5
reference judgments. The order of updates to the same variable
matters even when both input and result trees are clean.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

theorem overwrite (state : StateOK s) (l d k : T) (free : Bool) (u v : T) :
    storeValue (storeValue s l d k free u) l (table d k free u) k free v =
      storeValue s l d k free v := by
  obtain ⟨_,a⟩ := state.allocation
  obtain ⟨m,e,rfl⟩ := a.layout
  change frame m (putKey (putKey e l _) l (envDecl (table (table d k free u) k free v))) _ = _
  rw [Catch.put_twice,table,table,Catch.put_twice]
  rfl

def Cell.after (h : Cell st.val l d k free old) (v : Value st.val x) :=
  h.installed h.name free v

theorem Cell.write_read (h : Cell st.val l d k free old) (strict : Bool) (v : Value st.val x) :
    let endState := h.after v
    Response cfg st cx (.node "spec_put_value" [reference l k strict,x])
      (normalOut endState.val emptyRV) ∧
    Query cfg endState cx .t_value (.node "spec_get_value" [reference l k strict])
      (answer endState.val x) ∧
    StateOK endState.val ∧ Later st.val endState.val ∧
    (x ≠ old → endState.val ≠ st.val) := by
  have installed : Cell (h.after v).val l (table d k free x) k free x :=
    h.install h.name free v
  exact ⟨h.put strict v,installed.get strict,installed.state,
    (h.edited k (mode free) x).later,h.changed⟩

theorem Cell.write_other (h : Cell st.val l d k free old) (v : Value st.val x)
    {a y : T} {other : Bool} (keep : Cell st.val l d a other y) (different : a ≠ k) :
    Cell (h.after v).val l (table d k free x) a other y :=
  ⟨(h.install h.name free v).toRecord,
    (getKey_other h.bindings.unique different _ _).trans keep.value_at⟩

theorem Cell.write_outer (h : Cell st.val l d k free old) (v : Value st.val x)
    {a b env y : T} {other : Bool} (keep : Cell st.val env b a other y) (distinct : env ≠ l) :
    Cell (h.after v).val env b a other y := by
  obtain ⟨_,alloc⟩ := h.state.allocation
  exact ⟨⟨(h.install h.name free v).state,
    ((h.edited k (mode free) x).other alloc distinct).trans keep.hit⟩,keep.value_at⟩

theorem Cell.write_twice (h : Cell st.val l d k free old) (strict : Bool)
    (first : Value st.val x) (last : Value st.val y) :
    Response cfg st cx (.node "spec_put_value" [reference l k strict,x])
      (normalOut (h.after first).val emptyRV) ∧
    Response cfg (h.after first) cx (.node "spec_put_value" [reference l k strict,y])
      (normalOut (h.after last).val emptyRV) ∧
    Query cfg (h.after last) cx .t_value (.node "spec_get_value" [reference l k strict])
      (answer (h.after last).val y) := by
  have installed : Cell (h.after first).val l (table d k free x) k free x :=
    h.install h.name free first
  have ok : Value (h.after first).val y := last.later (h.edited k (mode free) x).later
  have second := installed.put (cfg := cfg) (cx := cx) strict ok
  have same : storeValue (h.after first).val l (table d k free x) k free y =
      (h.after last).val := overwrite h.state l d k free x y
  rw [same] at second
  exact ⟨h.put strict first,second,(h.write_read strict last).2.1⟩

theorem Cell.reject_stale (h : Cell st.val l d k free old) (strict : Bool)
    (v : Value st.val x) (ne : x ≠ old) {request : E (.request .t_value)} {r : Branch.Receipt}
    (reading : request.val = .node "spec_get_value" [reference l k strict])
    (stale : r.val = answer (h.after v).val old) :
    ¬Execution.Derives cfg (.spec (h.after v) cx request r) := by
  intro run
  have actual := (h.write_read (cfg := cfg) (cx := cx) strict v).2.1.force run reading
  exact ne (pair_args (T.node.inj (actual.symm.trans stale)).2).2

end JsProof.JSCert.Typed.Invariant.Local
