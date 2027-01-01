import JPreservationBridgeTriedCall

/-!
With a strict caller, declaration instantiation has one fresh cell.
A catch may allocate another environment. Caller objects and all
pre-existing environment records survive both additions.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed FreshEval strictRoot inEval)
open Comparison.Mutable (request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base start : St} {src : E .t_string} {file : Prog} {out : Out} {p : Program}
  {item : Objects.Value} {n : Nat} {hit : Bool}

theorem remains {q : T}
    (state : StateOK base.val) (live : Bound (base.val.atN 1) q)
    (same : getKey (st.val.atN 1) q = getKey (base.val.atN 1) q) :
    Bound (st.val.atN 1) q := by
  apply Classical.byContradiction
  intro missing
  have record := state.records q live
  rw [← same,getKey_missing missing] at record
  generalize eq : absent = value at record
  cases record with
  | object => exact (by decide : ("None" : String) ≠ "env_record_object") (T.node.inj eq).1
  | declarative => exact (by decide : ("None" : String) ≠ "env_record_decl") (T.node.inj eq).1

theorem Program.isolated (p : Program) (bridge : Projects (Execution.Derives cfg))
    (fresh : FreshEval base (Global.entry true) n) :
    ∃ file st post, Work cfg true base p file st post ∧ Change base p post true false := by
  have original := p.original bridge
  let file := original.script true
  have bound : file.val = Series.top true p.raw := original.spelling true
  obtain ⟨st,entered⟩ := fresh.bind (cfg := cfg) (p.declared bridge bound)
    (by intro k member; have eq := List.mem_singleton.mp member; exact eq.symm ▸ p.named)
  have cell := entered.declared (k := p.key) (.head _)
  have mode := Local.root_mode true
  have access := Numeric.private_access (key := p.label) cfg true
    (fresh.inherits.2.trans mode) fresh.lexical
  have alloc : Allocation st.val (n+1) := by
    rw [entered.image]
    exact (Local.initialized_image fresh.alloc [p.key]).1
  obtain ⟨post,done⟩ := p.run bridge access (fun extra => extra.binding)
    (fun write => write.allocation) alloc ⟨entered.context,_,cell⟩
  have effect := done.plan.asBlock.effect
  have later := (fresh.layout.growth.trans entered.action.install.frame).trans effect.frame
  have next : FreshEval post (Global.entry true) (n+1+p.route.count) :=
    ⟨effect.final,fresh.context.later later,done.supply⟩
  obtain ⟨before,after,first,extra,step⟩ := done.history
  have frame : Numeric.PrivateFrame (index n) after post := by
    split at step
    · exact step
    · rw [step]; exact ⟨rfl,fun _ _ => rfl,fun h => h⟩
  refine ⟨file,st,post,⟨bound,bound.symm ▸ original.syntax true,p.annotated original bound,
      _,_,_,_,_,_,_,entered.entry mode rfl,done⟩,
    .isolated fresh next (frame.objects.trans
      (extra.objects.trans (first.objects.trans entered.untouched.1))) ?_ done.counter⟩
  intro q live
  have ne : q ≠ index n := fun eq => fresh.alloc.future_env (Nat.le_refl _) (eq ▸ live)
  have same := (first.others q ne).trans (entered.untouched.2 q live)
  have bound := remains (st := before) fresh.state live same
  exact (frame.others q ne).trans ((extra.environments q bound).trans same)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
