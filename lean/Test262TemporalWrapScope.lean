import Test262TemporalWrapEval

/-!
A declaration may only change its own lexical cell. We use this frame
property to allocate each block on top of the outer environment, then
the loop binding on top of that. All existing cells stay live.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalMove (cal policy Effect Executes)
open TemporalBoundary (Init initOther declareOther each)
open TemporalDay (Declare found)
open TemporalMatrix (allowed)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j : ObjectId} {d : Amount} {strict opt : Bool} {q : Block}

variable {k y : Key} {v : V} {ds : List Statement}

theorem other (now : Initialized (.script strict) e y v f) (outside : k ≠ y) :
    found f k = found e k := by
  have trace : Init strict e [(y,v)] f := .more now .done
  apply initOther trace
  intro h
  cases h with
  | head => exact outside rfl
  | tail _ h => cases h

theorem retained (trace : Executes strict r.prior c e w a ds f t b)
    (simple : ds.all allowed) (outside : k ∉ names ds) : found f k = found e k := by
  induction trace with
  | done => rfl
  | @next env mid stop first after finish before store later item rest step _ ih =>
    rw [List.all_cons] at simple
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp simple
    cases item with
    | calendar =>
      have sep := fun h => outside (List.mem_cons_of_mem _ h)
      exact (ih tail sep).trans (other step.1 (fun eq => outside (List.mem_cons.mpr (.inl eq))))
    | options =>
      have sep := fun h => outside (List.mem_cons_of_mem _ h)
      exact (ih tail sep).trans (other step.2.2.2 (fun eq => outside (List.mem_cons.mpr (.inl eq))))
    | date k x =>
      obtain ⟨i,v,_,now⟩ := step
      exact (ih tail (fun h => outside (List.mem_cons_of_mem _ h))).trans
        (other now (fun eq => outside (List.mem_cons.mpr (.inl eq))))
    | _ => contradiction

def Outer (e : Env) :=
  ∀ k, k ≠ cal → k ≠ policy → found e k = none

theorem locals (ds : List (Key × Start)) :
    (ds.map fun p => Statement.date p.1 p.2).all allowed := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem blockNames (ok : okNames q) :
    TemporalDay.unique (names q.locals) ∧
    ∀ k ∈ names q.locals, k ≠ cal ∧ k ≠ policy ∧ k ≠ unitKey := by
  obtain ⟨un,all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨un,fun k h => of_decide_eq_true (each all k h)⟩

end JsProof.Test262.TemporalWrap
