import ObjectArraySearch

/-!
Includes reads each indexed property without HasProperty. This presentation
uses only Get, the receiver, the captured window, and SameValueZero. It also
retains every intermediate heap and both kinds of abrupt completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch
open Values

variable {S : Type}

abbrev Lookup (S : Type) := Heap S → ObjectId → Key → Option (Outcome S Value)

inductive Reads (get : Lookup S) (i : ObjectId) (x : Value) (w : Window) :
    Heap S → Nat → Trail S → Prop where
  | done : ¬ p < w.count → Reads get i x w h p ⟨.normal none,h,[]⟩
  | first : p < w.count → get h i (Assign.indexKey (w.index p)) = some (.normal v,t) →
      equal .includes v x = true →
      Reads get i x w h p ⟨.normal (some (w.index p)),t,[w.index p]⟩
  | more : p < w.count → get h i (Assign.indexKey (w.index p)) = some (.normal v,t) →
      equal .includes v x = false → Reads get i x w t (p+1) rest →
      Reads get i x w h p (rest.prepend (w.index p))
  | typeError : p < w.count → get h i (Assign.indexKey (w.index p)) = some (.typeError,t) →
      Reads get i x w h p ⟨.typeError,t,[w.index p]⟩
  | thrown : p < w.count → get h i (Assign.indexKey (w.index p)) = some (.throwValue e,t) →
      Reads get i x w h p ⟨.throwValue e,t,[w.index p]⟩

variable {q : Query S} {h t : Heap S} {p : Nat} {out : Trail S}

theorem Query.includes_read (m : q.method = .includes)
    {got : Completion (Option Value)}
    (ok : q.atPosition h p = some (got,t)) :
    ∃ v, q.ops.get h q.receiver (Assign.indexKey (q.window.index p)) = some (v,t) ∧
      got = v.map some := by
  rw [Query.atPosition,m,includes_get,read] at ok
  obtain ⟨⟨v,u⟩,hit,eq⟩ := Assign.map_some ok
  cases eq
  exact ⟨_,hit,rfl⟩

theorem Visits.reads (steps : Visits q h p out) (m : q.method = .includes) :
    Reads q.ops.get q.receiver q.needle q.window h p out := by
  induction steps with
  | done finished => exact .done finished
  | stop valid got stop =>
    obtain ⟨v,hit,rfl⟩ := Query.includes_read m got
    rw [Query.stop,m] at stop
    cases v with
    | typeError => cases stop;exact .typeError valid hit
    | throwValue => cases stop;exact .thrown valid hit
    | normal v =>
      change decideStep _ _ _ (.normal (some v)) = _ at stop
      rw [decideStep] at stop
      split at stop
      next eq => cases stop;exact .first valid hit eq
      next => cases stop
  | more valid got skip _ ih =>
    obtain ⟨v,hit,rfl⟩ := Query.includes_read m got
    rw [Query.stop,m] at skip
    cases v with
    | typeError | throwValue => cases skip
    | normal v =>
      change decideStep _ _ _ (.normal (some v)) = _ at skip
      rw [decideStep] at skip
      split at skip
      next => cases skip
      next diff => exact .more valid hit (Bool.eq_false_iff.mpr diff) ih

theorem reads_iff (m : q.method = .includes) :
    Reads q.ops.get q.receiver q.needle q.window h p out ↔ Visits q h p out := by
  refine ⟨?_,fun steps => steps.reads m⟩
  intro reads
  induction reads with
  | done endOfWindow => exact .done endOfWindow
  | first valid hit eq =>
    rename_i v
    refine .stop valid (observed := .normal (some v)) ?_ ?_
    · rw [Query.atPosition,m,includes_get,read,hit];rfl
    · rw [Query.stop,m,decideStep,ite_eq_left eq]
  | more valid hit diff _ ih =>
    rename_i v _ _
    refine .more valid (observed := .normal (some v)) ?_ ?_ ih
    · rw [Query.atPosition,m,includes_get,read,hit];rfl
    · rw [Query.stop,m,decideStep,ite_eq_right (Bool.eq_false_iff.mp diff)]
  | typeError valid hit =>
    refine .stop valid (observed := .typeError) ?_ rfl
    rw [Query.atPosition,m,includes_get,read,hit];rfl
  | thrown valid hit =>
    rename_i e
    refine .stop valid (observed := .throwValue e) ?_ rfl
    rw [Query.atPosition,m,includes_get,read,hit];rfl

theorem without_has (m : q.method = .includes)
    (probe : Heap S → ObjectId → Key → Option (Outcome S Bool)) :
    Visits q h p out ↔ Visits {q with ops := {q.ops with has := probe}} h p out :=
  (reads_iff m).symm.trans (reads_iff (q:={q with ops:={q.ops with has:=probe}}) m)

end JsProof.Objects.ArraySearch
