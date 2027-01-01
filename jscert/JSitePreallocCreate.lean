import JSitePreallocArgs
import JSiteProtoContrast

/-!
Split at preallocated address 50. The call itself accepts any receiver.
The omitted-properties result below uses only a live prototype or null
and an actual second argument of undefined, or no second argument.
-/
namespace JsProof.JSCert.Typed.Invariant.Preallocated
open Concrete Total Total.Heap Values Window Routing
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {p q receiver : E .t_value} {args : E (.seq .t_value)}
  {cfg : Input} {s : State} {ctx : Typed.Context} {out : E .t_out}
  {code : E .t_ext_expr} {a b : T}
variable {n : Nat} {parent : Option Nat}

def createCall (receiver : E .t_value) (args : E (.seq .t_value)) :=
  F.spec_call_prealloc_3 F.prealloc_object_create_0 receiver args

theorem create_ptr : F.prealloc_object_create_0.val = loc 50 :=
  (WithStmt.preset r411).trans rfl

theorem create_unfold (d : Execution.Derives cfg (.expr s ctx code out))
    (form : code.val = .node "spec_call_prealloc" [loc 50,a,b]) :
    ∃ p q : E .t_value, p.val = b.args.headD undef ∧ q.val = b.args.tail.headD undef ∧
      Execution.Derives cfg (.expr s ctx (F.spec_call_object_create_1_2 p q) out) := by
  have call := select d form
  change Call cfg .prealloc_object_create _ at call
  cases call with
  | red_spec_call_object_object_create _ _ first second _ actual _ guard step =>
    have args := (Control.triple (unwrap r655 form).2).2.2
    rw [← args]
    obtain ⟨left,right⟩ := arguments guard
    exact ⟨first,second,left,right,step⟩

theorem create_call_iff (h : WithStmt.Prepared s.val n) (val : p.val = Prototype.edge parent)
    (thisOK : receiver.val.ok = true) (argsOK : args.val.ok = true)
    (first : p.val = args.val.args.headD undef)
    (second : args.val.args.tail.headD undef = undef) :
    Execution.Derives cfg (.expr s ctx (createCall receiver args) out) ↔
    out.val = Prototype.result s n parent := by
  rw [← Prototype.create_iff (ctx:=ctx) (cfg:=cfg) h val]
  constructor
  · intro d
    obtain ⟨v,w,e,f,step⟩ := create_unfold d (code_eq create_ptr thisOK argsOK)
    have same : v = p := Subtype.ext (e.trans first.symm)
    have arg : w = F.value_prim_1 F.undef_0 :=
      Subtype.ext ((f.trans second).trans Prototype.undefined_box.symm)
    subst v
    subst w
    exact step
  · intro d
    have ok := (congrArg T.ok val).trans (Prototype.defined parent)
    have pad : (F.value_prim_1 F.undef_0).val.ok = true := (congrArg T.ok Prototype.undefined_box).trans (by simp [Concrete.undef,T.ok])
    exact .red_spec_call_object_object_create s ctx p F.undef_0 receiver args out
      (bind argsOK ok pad first (Prototype.undefined_box.trans second.symm)) d

theorem call_input (hs : StateOK s.val) (hc : Context s.val ctx.val)
    (value : Value s.val receiver.val) (actual : Code s.val (.seq .t_value) args.val) :
    InputOK (.expr s ctx (createCall receiver args) out) := by
  apply entered hs hc
  unfold createCall
  rw [code_eq create_ptr value.clean (actual.clean hs)]
  exact .node (.group20 .spec_call_prealloc_3) r655
    (.args (.pre (by decide) (hs.builtin (by decide)))
      (.args (.answer (.value value)) (.args actual .noArgs)))

end JsProof.JSCert.Typed.Invariant.Preallocated
