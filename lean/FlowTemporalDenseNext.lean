import FlowTemporalDenseOpen

/-!
The next computation advances the actual indexed iterator, emitting
its result object and the successor cursor. The terminating case checks
only done. The value read occurs strictly after done has been checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

open Iteration
open TemporalMonth (running)

abbrev Position := ObjectId × Indexed.Cursor

def advance (r : Host) (i n : Nat) : Compute S Position :=
  fun w => do
    let (j,new) ← Indexed.next (Indexed.plain (layout r)) (running w i n)
    return ((j,new.cursor),new.heap)

theorem advance_iff {z : Indexed.World S} :
    advance r i n w = some ((j,z.cursor),z.heap) ↔
      Indexed.Step (Indexed.plain (layout r)) (running w i n) (j,z) := by
  rw [← Indexed.step_iff,advance]
  constructor
  · intro hit
    obtain ⟨⟨_,⟨_,_⟩⟩,ok,eq⟩ := Assign.bind_some_iff.mp hit
    cases z
    cases eq
    exact ok
  · intro hit; rw [hit]; rfl

def cursor (i n : Nat) : Option V → Indexed.Cursor
  | none => ⟨none,.value,n⟩
  | some _ => ⟨some i,.value,n+1⟩

def inspect (j : ObjectId) (item : Option V) (rest : Program S) : Program S :=
  before (fun u _ => Indexed.read u.heap j IteratorResult.doneKey =
    some (.primitive (.flag item.isNone))) <|
      match item with
      | none => rest
      | some x => before (fun u _ => Indexed.read u.heap j IteratorResult.valueKey =
          some x) rest

def next (r : Host) (i n : Nat) (item : Option V) (canonical : Bool := false) :
    Program S :=
  capture fun w _ =>
    let pos := (w.heap.nodes.length,cursor i n item)
    seq (if canonical then perform (advance r i n) none pos else recorded (advance r i n) pos)
      (inspect w.heap.nodes.length item (check fun u _ => w.extendsHeap u))

theorem next_iff {item : Option V} {canonical : Bool} :
    Pass (next r i n item canonical) w a t b ↔
      advance r i n w = some ((w.heap.nodes.length,cursor i n item),t.heap) ∧
      (canonical = true → t = frame none w t.heap) ∧
      Pass (inspect w.heap.nodes.length item (check fun u _ => w.extendsHeap u)) t b t b ∧
      b = a := by
  rw [next,capture_iff]
  dsimp only
  rw [seq_iff]
  have frameLaw {u : World S} {l : Calendars} {pos : Position} :
      Pass (if canonical then perform (advance r i n) none pos else recorded (advance r i n) pos)
        w a u l ↔ advance r i n w = some (pos,u.heap) ∧
          (canonical = true → u = frame none w u.heap) ∧ l = a := by
    cases canonical with
    | false =>
      rw [ite_eq_right Bool.false_ne_true,recorded_iff]
      exact ⟨fun ⟨ok,eq⟩ => ⟨ok,(fun p => False.elim (Bool.false_ne_true p)),eq⟩,fun ⟨ok,_,eq⟩ => ⟨ok,eq⟩⟩
    | true =>
      rw [ite_eq_left rfl,perform_iff]
      exact ⟨fun ⟨ok,eq,h⟩ => ⟨ok,fun _ => eq,h⟩,fun ⟨ok,x,h⟩ => ⟨ok,x rfl,h⟩⟩
  constructor
  · rintro ⟨m,h,first,last⟩
    have eq : t = m ∧ b = h := by
      cases item with
      | none => exact (check_iff.mp (before_iff.mp last).2).2
      | some => exact (check_iff.mp (before_iff.mp (before_iff.mp last).2).2).2
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨action,framed,same⟩ := frameLaw.mp first
    exact ⟨action,framed,last,same⟩
  · rintro ⟨action,framed,last,same⟩
    exact ⟨t,b,frameLaw.mpr ⟨action,framed,same⟩,last⟩

end JsProof.Test262.TemporalDense
