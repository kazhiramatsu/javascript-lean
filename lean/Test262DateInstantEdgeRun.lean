import Test262DateInstantEdgeStatements

/-! Script sequencing with lexical bindings and persistent heap state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096

def confirm (ds : Decls) : List Op → Bool
  | [] => true
  | o::os => (assertion ds o).isSome && confirm ds os

def check (p : Program) :=
  allUsable p.decls && confirm p.decls p.first && confirm p.decls p.second

inductive Sequence (ids : Ids) : Store → List Op → Store → Prop where
  | done : Sequence ids s [] s
  | step : Executed ids s op m → Sequence ids m os t → Sequence ids s (op::os) t

theorem sequence {s ds ids os} (live : Active s) (env : Bindings s ds ids)
    (ok : confirm ds os = true) : ∃ t, Sequence ids s os t ∧ Extends s t := by
  induction os generalizing s with
  | nil => exact ⟨s,.done,unchanged s⟩
  | cons o os ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases h : assertion ds o with
    | none => rw [h] at ok;cases ok
    | some _ =>
      obtain ⟨m,row,ext⟩ := each live env h
      obtain ⟨t,rest,post⟩ := ih (live.keep ext) (env.keep ext) tail
      exact ⟨t,.step row rest,ext.trans post⟩

def Verified (p : Program) : Prop :=
  ∃ ids s m u t,
    Initialized initial p.decls ids s ∧ Invalid s m ∧
    Sequence ids m p.first u ∧ Sequence ids u p.second t ∧
    Bindings t p.decls ids ∧ Active t ∧ Extends initial t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨both,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,left⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨ids,s,made,env,ext⟩ := instantiated active valid
  obtain ⟨m,failed⟩ := invalid (active.keep ext)
  have live := (active.keep ext).keep failed.preserves
  have bound := env.keep failed.preserves
  obtain ⟨u,first,mid⟩ := sequence live bound left
  obtain ⟨t,second,post⟩ := sequence (live.keep mid) (bound.keep mid) right
  exact ⟨ids,s,m,u,t,made,failed,first,second,bound.keep (mid.trans post),
    live.keep (mid.trans post),ext.trans (failed.preserves.trans (mid.trans post))⟩

end JsProof.Test262.DateInstantEdge
