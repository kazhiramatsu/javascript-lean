import PackageReach

/-!
The proof budget is an input to witness search only. The conclusions
quantify over the operational relation, all admissible inputs and all
intermediate histories of nested calls.
-/
set_option backward.match.sparseCases false

namespace JsProof.Package

open Linked (Evidence Violation unrestricted)

variable {raw : String} {i : Image}

theorem counterexample (bound : Bound raw i) {v : Violation}
    (bad : Linked.Violated i.graph v) : ¬ Verified raw := by
  intro ok
  obtain ⟨f,g,out,history,w⟩ := bad
  have caller := functions bound ok f (List.mem_of_find?_eq_some w.caller)
  have good := (caller.2 v.args w.admitted).1 _ (sound w.execution)
    ⟨v.target,v.actual⟩ (Linked.seen w.present)
  change (match lookup i.graph.program v.target with
    | none => False
    | some f => Admits f v.actual) at good
  rw [w.callee] at good
  have no : some false = some true := w.rejected.symm.trans (show Admits g v.actual from good).2
  cases no

theorem result (bound : Bound raw i) {e : Evidence} (checked : Linked.Checked i.graph e) :
    Verified raw ↔ e.passed = true := by
  cases e with
  | tickets ts =>
    have inv := inventory_iff (p:=i.graph.program) (fs:=i.graph.program) (ts:=ts) checked
    exact ⟨fun ok => inv.mp (functions bound ok), fun pass => ⟨i,bound,inv.mpr pass⟩⟩
  | violation v =>
    exact ⟨fun ok => False.elim (counterexample (v:=v) bound checked ok), fun no => by cases no⟩

/-- Every public invocation terminates, meets its specification, calls
only functions whose contracts admit the actual arguments, and leaves
an arbitrary host state unchanged. The result and history are unique. -/
def ContractAt (p : Program) (target : String) : Prop :=
  ∃ f, lookup p target = some f ∧ Total f ∧
    ∀ vs, Typed f vs → Admits f vs ∧ CallsRespect p (start f vs) ∧
      ∃ out tr, expected f vs = some out ∧ Exec p (start f vs) out tr ∧
        (∀ out' tr', Exec p (start f vs) out' tr' → out' = out ∧ tr' = tr) ∧
        ∀ (W : Type) (host : Host W) (w : W), Reach p host (start f vs) w (.resume out [] tr) w []

private theorem unconditional {f : Function}
    (h : (match f.pre with | .lit (.boolean true) => true | _ => false) = true) :
    f.pre = .lit (.boolean true) := by
  cases e : f.pre with
  | lit v =>
    rw [e] at h
    cases v with
    | boolean b => cases b <;> first | rfl | cases h
    | big => cases h
  | _ => rw [e] at h; cases h

theorem publicAPI (bound : Bound raw i) (ok : Verified raw) :
    ∀ a ∈ i.api, ContractAt i.graph.program a.target := by
  intro a mem
  have included : a.target ∈ i.graph.entryPoints := by
    rw [bound.publicNames]
    exact Rows.dedup.mpr (Rows.mapMem API.target mem)
  have openInput := Rows.every bound.inputs a.target included
  unfold unrestricted at openInput
  cases hit : lookup i.graph.program a.target with
  | none => rw [hit] at openInput; cases openInput
  | some f =>
    rw [hit] at openInput
    have pre := unconditional (f:=f) openInput
    have valid := functions bound ok f (List.mem_of_find?_eq_some hit)
    refine ⟨f,hit,valid.1,?_⟩
    intro vs typed
    have admits : Admits f vs := by
      refine ⟨typed,?_⟩
      rw [condition,pre]
      rfl
    obtain ⟨calls,out,tr,post,ran,quiet⟩ := valid.2 vs admits
    exact ⟨admits,calls,out,tr,post,ran,fun _ _ other => deterministic other ran,quiet⟩

/-- In particular, success cannot discard a route with no obligations. -/
theorem eachRoute (bound : Bound raw i) (ok : Verified raw) :
    ∀ r ∈ i.routes, ∃ a ∈ i.api, a.subpath = r.1 ∧ a.file = r.2 ∧
      ContractAt i.graph.program a.target := by
  intro r h
  obtain ⟨a,m,k,f⟩ := entry bound r h
  exact ⟨a,m,k,f,publicAPI bound ok a m⟩

end JsProof.Package
