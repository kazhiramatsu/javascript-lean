import JModelArraySortCore
import Test262ArraySortPair

/-!
Two distinct observations. Numeric comparisons bind a strict receiver
at every admissible query. Default conversions carry the actual counter
through both operands, for every nonempty admissible query schedule.
The comparison context is separate from the array being sorted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SortQueries
open Test262 Test262.ArraySortPair
open GeneratorMeta (key)
open IteratorCells (Memory)
open IteratorCells.Id (source global control)
open ArrayThis (methodId)
open ArraySortHooks (Reads)
open Objects.ArraySort.Abort (Allowed)
open Objects.TypedArrays.Order (Query)
open ArrayActions (Move)
variable {h : Memory} {p : ArraySortPair.Program}
  {s : Values.Text} {b i j : Nat} {qs : List Query}

def Check (p : ArraySortPair.Program) (_ : Unit) (q : Query) (_ : Unit) := Numeric p q

theorem each : Series.Path (Check p) () qs () ↔ ∀ q ∈ qs, Numeric p q := by
  induction qs with
  | nil =>
    rw [Series.empty]
    exact ⟨fun _ _ a => (nomatch a),fun _ => rfl⟩
  | cons q qs ih =>
    rw [Series.cons]
    constructor
    · rintro ⟨⟨⟩,head,more⟩ x member
      cases member with
      | head => exact head
      | tail _ rest => exact ih.mp more x rest
    · exact fun all => ⟨(),all q (.head _),ih.mpr fun x m => all x (.tail q m)⟩

def Compare (s : Values.Text) (b i : Nat) (q : Query) (j : Nat) :=
  Compared s b i q ∧ j = bump (bump i)

theorem counted : Series.Path (Compare s b) i qs j ↔ Sequence s b i qs j := by
  symm
  refine Series.by_steps ?_ ?_
  · intros; constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .nil _
  · intros; constructor
    · intro ok; cases ok with
      | more compared more => exact ⟨_,⟨compared,rfl⟩,more⟩
    · rintro ⟨_,⟨hit,rfl⟩,next⟩
      exact .more hit next

def Queries (p : ArraySortPair.Program) : Prop :=
  match p with
  | .numeric .. => ∀ qs, Allowed p.items qs → Series.Path (Check p) () qs ()
  | .calls s b =>
    Reads p.start global (key "object") (.object control) ∧
    (∃ qs, Allowed p.items qs ∧ 0 < qs.length) ∧
    ∀ qs, Allowed p.items qs → 0 < qs.length →
      Series.Path (Compare s b) 0 qs (count 0 qs.length) ∧
      (Values.Number.ofNat (count 0 qs.length)).lt (.ofNat b) = false

theorem queries_iff : Queries p ↔ p.Trace := by
  cases p with
  | numeric => exact forall_congr' fun _ => forall_congr' fun _ => each
  | calls => exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        and_congr counted Iff.rfl

def Seen (calls : Bool) (p : ArraySortPair.Program) :=
  p.usesDefault = calls ∧ Reads p.start source (key "sort") (.object methodId) ∧
  SortPhases.Prepared p.ops p.start p.request (.normal p.plan) p.start ∧
  SortPhases.Collected p.ops p.plan p.start p.items p.start 2 ∧ Queries p ∧
  ∃ t ys, SortPhases.Arranged p.plan p.start p.items ys ∧
    Series.Path (Move p.ops.range) p.start (Objects.ArraySort.script p.plan ys) t

theorem seen_iff {calls} : Seen calls p ↔ Passed calls p := by
  constructor
  · rintro ⟨profile,method,prep,values,queries,t,ys,ord,writes⟩
    have after : p.After t := ⟨ys,SortPhases.arranged_iff.mp ord,
      RangeWalk.run_iff.mp (ArrayActions.range_iff.mpr writes)⟩
    exact ⟨profile,⟨method,SortPhases.prepared_iff.mp prep,SortPhases.collected_iff.mp values⟩,
      queries_iff.mp queries,⟨t,after,ArraySortPair.Program.executed after⟩⟩
  · rintro ⟨profile,⟨method,prep,visits⟩,trace,⟨t,⟨ys,ord,writes⟩,_⟩⟩
    exact ⟨profile,method,SortPhases.prepared_iff.mpr prep,SortPhases.collected_iff.mpr visits,
      queries_iff.mpr trace,t,ys,SortPhases.arranged_iff.mpr ord,
      ArrayActions.range_iff.mp (RangeWalk.run_iff.mpr writes)⟩

theorem completed {calls} (ok : Seen calls p) :
    ∃ t, ∀ cap result, RangeWalk.Sorting p.ops p.start p.request cap result ↔
      result = (.normal (.object source),t) ∧ 2 ≤ cap := by
  obtain ⟨t,_,sort⟩ := (seen_iff.mp ok).finish
  exact ⟨t,fun _ _ => SortPhases.threshold (SortPhases.ordered_iff.mpr sort)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {world : W} {calls mode : Bool} {src : String} :
    Pass calls mode src ↔ (calls = true ∨ mode = false) ∧
      Accepted sys world lexAll parse mode src (Seen calls) :=
  and_congr_right fun _ => Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SortQueries
