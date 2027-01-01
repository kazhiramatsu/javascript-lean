import JSiteReachSource

/-! Computed initial controls and the higher-order unary operation. -/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {base : Watch}

theorem computed {k : String} {xs : List T} {t : T}
    (rt : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some t) (idx : Index t.tag none [])
    (ok : (op {} k xs).ok = true) :
    Control base (op {} k xs) := by
  rw [Invariant.compute_eq rt (Site.inputs _ _ ok) eq]
  exact clear idx

theorem identifier (ctx : E .t_execution_ctx) (s : E .t_string)
    (ok : (F.spec_identifier_resolution_2 ctx s).val.ok = true) :
    Control base (F.spec_identifier_resolution_2 ctx s).val :=
  computed (k:="spec_identifier_resolution") (xs:=[ctx.val,s.val])
    (t:=.node "spec_lexical_env_get_identifier_ref" [ctx.val.atN 0,s.val,ctx.val.atN 3])
    r765 rfl (by simp only [T.tag]; decide +kernel) ok

theorem auto (v : E .t_value)
    (ok : (F.spec_to_primitive_auto_1 v).val.ok = true) :
    Control base (F.spec_to_primitive_auto_1 v).val :=
  computed (k:="spec_to_primitive_auto") (xs:=[v.val])
    (t:=.node "spec_to_primitive" [v.val,absent])
    r897 rfl (by simp only [T.tag]; decide +kernel) ok

theorem apply {f : T} (x : E .t_value)
    (names : f.ok = true → ∃ k, f = atom k ∧ k ∈ unaryFns)
    (ok : (op {} "apply" [f,x.val]).ok = true) :
    Control base (op {} "apply" [f,x.val]) := by
  obtain ⟨k,eq,hk⟩ := names (Site.first (Site.inputs _ _ ok))
  obtain ⟨v,ex⟩ := Stored.typed x.property (Site.first (Site.rest (Site.inputs _ _ ok)))
  rw [eq,ex] at ok ⊢
  let xs := if k == "spec_to_primitive_auto" then [T.val v,absent] else [T.val v]
  let y := T.node (if k == "spec_to_primitive_auto" then "spec_to_primitive" else k) xs
  refine computed (k:="apply") (xs:=[atom k,.val v]) (t:=y) r82 ?_ ?_ ok
  · unfold y xs
    simp [unaryFns] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> cases v
    all_goals first | rfl | cases ‹Values.Datum› <;> rfl
  · unfold y
    simp only [T.tag]
    simp [unaryFns] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem alt0 (f : E .t_conv) (x : E .t_value)
    (ok : (F.alt0 f x).val.ok = true) : Control base (F.alt0 f x).val :=
  apply (f:=f.val) x (Stored.typed f.property) ok

theorem alt1 (f : E .t_specfn) (x : E .t_value)
    (ok : (F.alt1 f x).val.ok = true) : Control base (F.alt1 f x).val :=
  apply (f:=f.val) x (Stored.typed f.property) ok

theorem start (eq : base.root = initial) : Retains base F.state_initial_0.val := by
  change Retains base (op {} "state_initial" [])
  rw [Invariant.compute_eq (v:=initial) r983 rfl rfl]
  rw [← eq]
  exact Retains.identity _

end JsProof.JSCert.Typed.Reach
