import FlowTemporalDenseProjection

/-!
Finite segment programs. A cut passes the actual heap and calendar
store to the suffix without reopening the iterator. Exhaustion is a
separate instruction and is therefore never inserted at a cut.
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

def skip : Program S := check fun _ _ => True

theorem skip_iff : Pass skip w a t b ↔ t = w ∧ b = a :=
  check_iff.trans ⟨And.right,fun eq => ⟨trivial,eq⟩⟩

def series (f : α → Program S) : List α → Program S
  | [] => skip
  | x::xs => seq (f x) (series f xs)

theorem series_append {f : α → Program S} {xs ys : List α} :
    Pass (series f (xs ++ ys)) w a t b ↔
    ∃ u l, Pass (series f xs) w a u l ∧ Pass (series f ys) u l t b := by
  induction xs generalizing w a with
  | nil =>
    rw [List.nil_append,series]
    constructor
    · exact fun h => ⟨w,a,skip_iff.mpr ⟨rfl,rfl⟩,h⟩
    · rintro ⟨m,c,start,rest⟩
      obtain ⟨rfl,rfl⟩ := skip_iff.mp start
      exact rest
  | cons x xs ih =>
    rw [List.cons_append,series,seq_iff,series]
    constructor
    · rintro ⟨m,c,one,tail⟩
      obtain ⟨u,l,first,last⟩ := ih.mp tail
      exact ⟨u,l,seq_iff.mpr ⟨m,c,one,first⟩,last⟩
    · rintro ⟨u,l,first,last⟩
      obtain ⟨m,c,one,rest⟩ := seq_iff.mp first
      exact ⟨m,c,one,ih.mpr ⟨u,l,rest,last⟩⟩

def segment (r : Host) (i : ObjectId) (cell : α → V) (body : α → Program S) :
    Nat → List α → Program S
  | _,[] => skip
  | k,x::xs => seq (next r i k (some (cell x))) (seq (body x) (segment r i cell body (k+1) xs))

theorem segment_append {cell : α → V} {body : α → Program S} {xs ys : List α} :
    Pass (segment r i cell body n (xs ++ ys)) w a t b ↔
    ∃ u l, Pass (segment r i cell body n xs) w a u l ∧
      Pass (segment r i cell body (n + xs.length) ys) u l t b := by
  induction xs generalizing n w a with
  | nil =>
    rw [List.nil_append,segment,List.length_nil,Nat.add_zero]
    constructor
    · exact fun h => ⟨w,a,skip_iff.mpr ⟨rfl,rfl⟩,h⟩
    · rintro ⟨m,c,start,rest⟩
      obtain ⟨rfl,rfl⟩ := skip_iff.mp start
      exact rest
  | cons x xs ih =>
    rw [List.cons_append,segment,seq_iff,segment,List.length_cons,Nat.add_succ n xs.length,← Nat.succ_add n xs.length]
    constructor
    · rintro ⟨m,c,read,tail⟩
      obtain ⟨s,d,one,rest⟩ := seq_iff.mp tail
      obtain ⟨u,l,first,last⟩ := ih.mp rest
      exact ⟨u,l,seq_iff.mpr ⟨m,c,read,seq_iff.mpr ⟨s,d,one,first⟩⟩,last⟩
    · rintro ⟨u,l,first,last⟩
      obtain ⟨m,c,read,tail⟩ := seq_iff.mp first
      obtain ⟨s,d,one,rest⟩ := seq_iff.mp tail
      exact ⟨m,c,read,seq_iff.mpr ⟨s,d,one,ih.mpr ⟨u,l,rest,last⟩⟩⟩

end JsProof.Test262.TemporalDense
