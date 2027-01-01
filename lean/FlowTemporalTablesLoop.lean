import FlowTemporalTablesRows

/-!
The captured array length is read once. A callback series can be split
at any row, using the same array and length, and advancing the start
index by exactly the number of preceding callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTables
open Objects Objects.Temporal TemporalWorld
open GeneratorMeta (V)
open Assign (lengthKey indexKey)
open Flow (Runs)
open TemporalTypesComposition (array array_iff array_keeps)
variable {S X : Type} {w v t z : World S} {r : TemporalInvalid.Realm}
  {sys : Machine S} {i n pos : Nat} {item : X} {val : V}
  {xs ys : List X} {entries : List (X × V)}
  {make : TemporalRound.Write S X} {view : TemporalRound.ShowRow S X}
  {step : TemporalInfinity.Step S X} {values : X → V}
  {build : X → Code S V} {check : X → V → Code S Unit} {body : X → Code S Unit}

open TemporalInfinity (Series element ForEach)
open TemporalInvalidComposition (test_step read_step)

def Implements (body : X → Code S Unit) (step : TemporalInfinity.Step S X) : Prop :=
  ∀ {sys : Machine S} {item : X} {w t : World S},
    Runs sys (body item) w () t ↔ step item w t

def visit (values : X → V) (body : X → Code S Unit)
    (i n pos : Nat) (item : X) : Code S Unit :=
  seq (ensure (decide (pos < n))) <| seq (slot i (indexKey pos) (values item)) (body item)

theorem visit_iff (ok : Implements body step) :
    Runs sys (visit values body i n pos item) w () t ↔
      element values i n w pos item ∧ step item w t := by
  rw [visit,test_step,decide_eq_true_eq,read_step,ok,element,and_assoc]

def series (values : X → V) (body : X → Code S Unit) (i n pos : Nat) :
    List X → Code S Unit
  | [] => .done ()
  | x::xs => seq (visit values body i n pos x) (series values body i n (pos+1) xs)

theorem series_iff (ok : Implements body step) :
    Runs sys (series values body i n pos xs) w () t ↔
    Series step (element values i n) w pos xs t := by
  induction xs generalizing pos w with
  | nil =>
    exact ⟨fun run => (by cases run; exact .done),fun h => by cases h; exact .done⟩
  | cons item xs ih =>
    rw [series,seq_iff]
    constructor
    · rintro ⟨_,one,more⟩
      obtain ⟨got,act⟩ := (visit_iff ok).mp one
      exact .next got act (ih.mp more)
    · intro h
      cases h with
      | next got act more => exact ⟨_,(visit_iff ok).mpr ⟨got,act⟩,ih.mpr more⟩

theorem series_split :
    Runs sys (series values body i n pos (xs ++ ys)) w () t ↔
    ∃ u, Runs sys (series values body i n pos xs) w () u ∧
      Runs sys (series values body i n (pos+xs.length) ys) u () t := by
  induction xs generalizing pos w with
  | nil =>
    rw [List.nil_append,series,List.length_nil,Nat.add_zero]
    exact ⟨fun h => ⟨_,.done,h⟩,fun ⟨_,one,more⟩ => by cases one; exact more⟩
  | cons item xs ih =>
    rw [List.cons_append,series,seq_iff,List.length_cons,← Nat.add_assoc,Nat.add_right_comm pos]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨u,more,last⟩ := ih.mp tail
      exact ⟨u,seq_iff.mpr ⟨_,one,more⟩,last⟩
    · rintro ⟨_,first,last⟩
      obtain ⟨_,one,more⟩ := seq_iff.mp first
      exact ⟨_,one,ih.mpr ⟨_,more,last⟩⟩

theorem series_append :
    Trace (series values body i n pos (xs ++ ys)) w () t ↔
    ∃ u, Trace (series values body i n pos xs) w () u ∧
      Trace (series values body i n (pos+xs.length) ys) u () t := by
  rw [trace_iff,series_split]
  exact exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

def each (r : TemporalInvalid.Realm) (values : X → V) (body : X → Code S Unit)
    (xs : List X) : Code S Unit :=
  (array r (xs.map values)).bind fun id =>
    seq (slot id lengthKey (.primitive (.number (.ofNat xs.length))))
      (series values body id xs.length 0 xs)

theorem each_iff (ok : Implements body step) :
    Runs sys (each r values body xs) w () t ↔ ForEach r values step xs w t := by
  rw [each,Runs.bind_iff,ForEach]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr array_iff (read_step.trans (and_congr_right' (series_iff ok)))

end JsProof.Test262.TemporalTables
