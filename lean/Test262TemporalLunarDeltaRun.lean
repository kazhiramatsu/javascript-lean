import Test262TemporalLunarDeltaReadback
import Test262TemporalLunarDeltaRead

/-!
A nonempty literal table has distinct own enumerable keys. Each row of
the returned array is destructured on the current heap. Later iterations
keep all previously allocated objects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl

variable {S : Type} {w t : World S} {q : Program} {r : Host} {fn i : ObjectId} {xs : List Row}

inductive Visits (strict : Bool) (r : Host) (fn : ObjectId) (p : Params) (back : Bool) :
    World S → List Row → ObjectId → World S → Prop where
  | done {w : World S} {i : ObjectId} : Visits strict r fn p back w [] i w
  | next {w u t : World S} {x : Row} {xs : List Row} {i : ObjectId} :
    Bindings w.heap x i → Comparison strict r fn p back x w u →
    Visits strict r fn p back u xs (i+4) t → Visits strict r fn p back w (x::xs) i t

theorem visit (strict : Bool) (live : Live r fn q.params w)
    (table : Present r w.heap xs i) (ok : xs.all (checkRow q.params q.since)) :
    ∃ t, Visits strict r fn q.params q.since w xs i t ∧ w.extendsHeap t := by
  induction xs generalizing w i with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases table with
    | more head rest =>
      obtain ⟨u,step⟩ := compare strict live ok.1
      have h := ok.1
      rw [checkRow,Bool.and_eq_true,Bool.and_eq_true] at h
      obtain ⟨t,tail,pres⟩ := ih (live.keep step.kept)
        (rest.keep fun j o node => (step.kept.2 j o node).1) ok.2
      exact ⟨t,.next (destructure head h.1.1) step tail,World.append step.kept pres⟩

def check (q : Program) :=
  allowed q.params.system && !q.rows.isEmpty && decide (q.rows.length ≤ Arrays.maxLength) &&
    TagOrder.ordinary (entries q.rows 0) && q.rows.all (checkRow q.params q.since)

def Executed (strict : Bool) (r : Host) (fn : ObjectId) (q : Program) (w t : World S) :=
  ∃ u, ObjectEntries r q.rows w u ∧
    Visits strict r fn q.params q.since u q.rows w.heap.nodes.length t ∧ w.extendsHeap t

def Verified (strict : Bool) (q : Program) :=
  allowed q.params.system = true ∧ q.rows.isEmpty = false ∧
  ∀ (S : Type) (r : Host) (fn : ObjectId) (w : World S),
    Live r fn q.params w → ∃ t, Executed strict r fn q w t

theorem verified (ok : check q) (strict : Bool) : Verified strict q := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1.1,ok.1.1.1.2,?_⟩
  intro S r fn w live
  obtain ⟨u,table⟩ := objectEntries r w ok.1.2 ok.1.1.2
  obtain ⟨t,steps,kept⟩ := visit (q := q) strict (live.keep table.kept) table.inner ok.2
  exact ⟨t,u,table,steps,World.append table.kept kept⟩

theorem realized {strict : Bool} (ok : Verified strict q) :
    ∃ r fn, ∃ w t : World Unit, Live r fn q.params w ∧ Executed strict r fn q w t := by
  have live := Sample.live q.params
  obtain ⟨t,steps⟩ := ok.2.2 _ _ _ _ live
  exact ⟨_,_,_,t,live,steps⟩

end JsProof.Test262.TemporalLunarDelta
