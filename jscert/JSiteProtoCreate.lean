import JSiteProtoSelectOnly

/-!
Join the actual new Object() derivation to the continuation. No result
of that child is an input assumption. We consider Object.create(parent)
with its omitted or explicitly undefined properties argument.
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
variable {n : Nat} {code : E .t_ext_expr} {out : E .t_out}

def request (p : E .t_value) := F.spec_call_object_create_1_2 p F.undef_0
def continuation (s : State) (l : E .t_object_loc) (p : E .t_value) :=
  F.spec_call_object_create_2_3 (F.out_ter_2 s l) p F.undef_0

theorem request_eq (val : p.val = edge parent) :
    (request p).val = .node "spec_call_object_create_1" [p.val,undef] := by
  change op {} "spec_call_object_create_1" [p.val,(F.value_prim_1 F.undef_0).val] = _
  rw [undefined_box,val]
  exact node_eq r605 (both_ok (defined _) (by simp [Concrete.undef,T.ok]))

theorem continuation_eq (r : HeapReplay.Ready s l o c m)
    (addr : l.val = loc i) (val : p.val = edge parent) :
    (continuation s l p).val = .node "spec_call_object_create_2"
      [normalOut s.val (loc i),p.val,undef] := by
  have h : (F.out_ter_2 s l).val = normalOut s.val (loc i) := PropertyRef.out_eq r.state (emitted addr)
  change op {} "spec_call_object_create_2" [(F.out_ter_2 s l).val,p.val,(F.value_prim_1 F.undef_0).val] = _
  rw [h,val,undefined_box]
  exact node_eq r606 (by simp [normalOut,done,Concrete.result,atom,emptyLab,T.ok,Concrete.asVal,r.state,
    defined,loc,Concrete.undef])

theorem valid_guard (val : p.val = edge parent) : Execution.Guard.prototype p.val = some true := by
  rw [val]
  cases parent <;> rfl

theorem construct (h : WithStmt.Prepared s.val n) (val : p.val = edge parent) :
    Execution.Derives cfg (.expr s ctx (request p)
      (F.out_ter_2 (update (allocated h) p) (WithStmt.pointer n))) :=
  .red_spec_call_object_object_create_1_object s ctx p F.undef_0 _ _
    (valid_guard val) h.create (run s ctx (allocated h) p cfg)

theorem create_only (h : WithStmt.Prepared s.val n) (val : p.val = edge parent)
    (d : Execution.Derives cfg (.expr s ctx code out))
    (form : code.val = .node "spec_call_object_create_1" [p.val,undef]) :
    out.val = result s n parent := by
  cases Steps.at_spec_call_object_create_1 d form (Script.Global.quiet rfl) with
  | red_spec_call_object_object_create_1_not_object _ _ proto _ _ invalid _ =>
    have same := (pair_args (unwrap r605 form).2).1
    rw [same,valid_guard val] at invalid
    cases invalid
  | red_spec_call_object_object_create_1_object _ _ proto props _ child _ enter tail =>
    obtain ⟨same,arg⟩ := pair_args (unwrap r605 form).2
    have protoEq : proto = p := Subtype.ext same
    have argEq : props = F.value_prim_1 F.undef_0 := Subtype.ext (arg.trans undefined_box.symm)
    have first : child = h.out := h.constructed enter WithStmt.constructor_eq
    subst proto
    subst props
    subst child
    have final := continuation_only (allocated h) (i:=n+65536) rfl val tail
      (continuation_eq (allocated h) (i:=n+65536) rfl val)
    rw [updated h val] at final
    exact final

theorem create_iff (h : WithStmt.Prepared s.val n) (val : p.val = edge parent) :
    Execution.Derives cfg (.expr s ctx (request p) out) ↔ out.val = result s n parent := by
  refine ⟨fun d => create_only h val d (request_eq val),?_⟩
  intro eq
  have same : out = F.out_ter_2 (update (allocated h) p) (WithStmt.pointer n) :=
    Subtype.ext (eq.trans (updated_out h val).symm)
  subst out
  exact construct h val

end JsProof.JSCert.Typed.Invariant.Prototype
