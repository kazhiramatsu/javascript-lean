import JPreservationBridgeTriedCall

/-!
With a non-strict caller, declaration instantiation reuses a present
binding or defines a new property. In either case the final property
holds the counter value and all unrelated own descriptors are unchanged.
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

structure Available (base : St) (p : Program) : Prop where
  table : Table base
  safe : admits p.word = true
  lookup : readOwn base.val root.val (.string p.word) = none ∨
    ∃ v, Current base p.word v

theorem Available.bind (h : Available base p) :
    ∃ st old, Local.Prepare cfg base caller globalEnv p.key true false
      (readOwn base.val root.val (.string p.word)).isSome st ∧
    Frame base st root p.word ∧ Current st p.word old := by
  rcases h.lookup with missing | ⟨old,current⟩
  · obtain ⟨q,prepared,frame,valid⟩ := h.table.introduce (cfg := cfg) (cx := caller)
      (strict := false) h.safe p.valid missing
    rw [missing]
    exact ⟨q,.undef,prepared,frame,valid⟩
  · rw [current.found]
    exact ⟨base,old,current.prepare,.refl h.table.state,current⟩

theorem Available.shared (h : Available base p) (bridge : Projects (Execution.Derives cfg)) :
    ∃ file st post, Work cfg false base p file st post ∧
      Change base p post false (readOwn base.val root.val (.string p.word)).isSome := by
  have original := p.original bridge
  let file := original.script false
  have bound : file.val = Series.top false p.raw := original.spelling false
  obtain ⟨st,old,prepare,frame,current⟩ := h.bind (cfg := cfg)
  have access := Numeric.global_access (key := p.label) cfg rfl (admitted.mp h.safe).1
  obtain ⟨n,stock⟩ := h.table.state.allocation
  obtain ⟨post,done⟩ := p.run (v := .val old) bridge access
    (fun e => e.global) (fun f => object_alloc f)
    (object_alloc frame stock) ⟨old,rfl,current⟩
  obtain ⟨v,eq,stored⟩ := done.counter
  have exactVal : v = .primitive (.number p.finalValue) := (T.val.inj eq).symm
  subst v
  have live := current.bound.place.live
  have vars := Local.Hoisted.cons prepare (Local.Hoisted.nil frame.state live)
  have entered : Local.Entry cfg base caller false (Global.prepare file).val false
      (F.execution_ctx_lexical_env_1 caller) base caller globalEnv [p.key] false st := by
    refine Local.Entry.reuse (Local.root_mode false) h.table.context
      ⟨p.declared bridge bound,?_,h.table.arguments_missing,vars⟩
    exact ⟨Global.globalLoc,F.nil_0,Global.variable_head (Global.entry_root false),
      Global.location,by rw [Global.nil_eq]; exact Catch.nil_ok⟩
  obtain ⟨before,after,first,extra,step⟩ := done.history
  have last : Frame after post root p.word := by
    split at step
    · exact step
    · rw [step]; exact .refl extra.state
  have initial := frame.trans first
  refine ⟨file,st,post,⟨bound,bound.symm ▸ original.syntax false,p.annotated original bound,
      _,_,_,_,_,_,_,entered,done⟩,
    .shared rfl ⟨?_,?_,?_⟩ stored⟩
  · intro q ne
    exact (last.others q ne).trans ((extra.same _ _).trans (initial.others q ne))
  · intro k old
    rw [last.env,extra.environments k (initial.later.environment k old),initial.env]
  · intro i ha
    obtain ⟨_,_,s⟩ := stock.layout
    obtain ⟨_,_,t⟩ := ha.layout
    have same : n = i := index_inj.mp (congrArg (fun x : T => x.atN 2) (s.symm.trans t))
    rw [←same]
    exact done.supply

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
