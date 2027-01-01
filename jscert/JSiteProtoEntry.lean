import JSiteProtoWrite

/-!
An input to the continuation can carry any valid result advancing the
initial state. This does not in general establish a prior allocation.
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

theorem emitted (addr : l.val = loc i) :
    (F.value_object_1 l).val = loc i := by
  change op {} "value_object" [l.val] = _
  rw [addr]
  exact compute_eq r1015 (by simp [loc,T.ok]) rfl

theorem undefined_value : F.undef_0.val = undef :=
  compute_eq (k:="undef") (xs:=[]) r1012 rfl rfl

theorem undefined_box : (F.value_prim_1 F.undef_0).val = undef := by
  change op {} "value_prim" [F.undef_0.val] = _
  rw [undefined_value]
  exact compute_eq r1016 (by simp [Concrete.undef,T.ok]) rfl

theorem terminal_state {u : T} (out : Outcome u) (ter : u.tag = "out_ter") :
    StateOK (u.atN 0) := by
  cases out with
  | terminated state _ => exact state
  | diverged => exact False.elim ((by decide : ("out_div" : String) ≠ "out_ter") ter)

theorem live (r : HeapReplay.Ready s l o c m) (state : StateOK s.val)
    (addr : l.val = loc i) : Value s.val (loc i) :=
  .object (addr ▸ (state.domain _).mpr (bound_record r.found))

theorem entered_stage (r : HeapReplay.Ready s l o c m)
    (before : StateOK t.val) (context : Context t.val ctx.val)
    (state : StateOK s.val) (later : Later t.val s.val)
    (addr : l.val = loc i) (value : Value t.val p.val) : InputOK (stage t ctx r p) := by
  have obj := live r state addr
  have first : (F.out_ter_2 s l).val = normalOut s.val (loc i) := PropertyRef.out_eq state.clean (emitted addr)
  have instruction : Code t.val .t_ext_expr
      (F.spec_call_object_create_2_3 (F.out_ter_2 s l) p F.undef_0).val := by
    change Code t.val .t_ext_expr (op {} "spec_call_object_create_2"
      [(F.out_ter_2 s l).val,p.val,(F.value_prim_1 F.undef_0).val])
    rw [first,undefined_box,node_eq (xs:=[normalOut s.val (loc i),p.val,undef]) r606
      (by simp [normal_ok state obj,value.clean,Concrete.undef,T.ok])]
    exact .node (.group19 .spec_call_object_create_2_3) r606
      (.args (.out (.terminated state (.normal (.value obj))) (.inr later))
        (.args (.answer (.value value)) (.args (.answer (.value (.primitive .undef))) .noArgs)))
  exact entered before context instruction

theorem final_iff (r : HeapReplay.Ready s l o c m) (val : p.val = edge parent)
    (addr : l.val = loc i) (t : State) (ctx : Typed.Context) :
    OutputOK (stage t ctx r p) ↔ StateOK (update r p).val := by
  have post := ready r val
  change (F.out_ter_2 (update r p) l).val.ok = true ∧
      Outcome (F.out_ter_2 (update r p) l).val ↔ _
  rw [PropertyRef.out_eq post.state (emitted addr)]
  constructor
  · rintro ⟨_,ends⟩
    exact terminal_state ends rfl
  · intro state
    have obj := live post state addr
    exact ⟨normal_ok state obj,.terminated state (.normal (.value obj))⟩

end JsProof.JSCert.Typed.Invariant.Prototype
