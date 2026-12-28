import Test262TemporalOffsetRead

/-!
Dense array iteration using intrinsic values. The length property is
read again before every pull, including the one that reports completion.
Earlier callbacks may extend the heap, so the reads use the current
world rather than a snapshot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOffset
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Row Loaded Built Dense text)

variable {S : Type}

abbrev Step (S : Type) := Text → World S → World S → Prop

inductive Walk (step : Step S) (a : ObjectId) (n : Nat) :
    World S → Nat → List Text → World S → Prop where
  | done {w} : Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Walk step a n w n [] w
  | more {start mid t i x xs} :
      Reads start.heap a lengthKey (.primitive (.number (.ofNat n))) → i < n →
      Reads start.heap a (indexKey i) (text x) → step x start mid →
      Walk step a n mid (i+1) xs t → Walk step a n start i (x::xs) t

variable {w : World S} {a i n : Nat} {xs : List Text}

def Available (w : World S) (a : ObjectId) (n i : Nat) (xs : List Text) : Prop :=
  i + xs.length = n ∧ ∀ u, w.extendsHeap u →
    Reads u.heap a lengthKey (.primitive (.number (.ofNat n))) ∧
    Loaded u a i (xs.map Row.single)

theorem walk (step : Step S) (valid : Text → Bool)
    (ready : Available w a n i xs)
    (run : ∀ x u, w.extendsHeap u → valid x = true →
      ∃ v, step x u v ∧ u.extendsHeap v)
    (ok : xs.all valid = true) :
    ∃ t, Walk step a n w i xs t ∧ w.extendsHeap t := by
  induction xs generalizing i w with
  | nil =>
    have last : i = n := ready.1
    rw [last]
    exact ⟨_,.done (ready.2 w (World.unchanged _)).1,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨m,one,pres⟩ := run x w (World.unchanged _) ok.1
    have len : i + (xs.length + 1) = n := ready.1
    have lt : i < n := by
      rw [← len,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have later : Available m a n (i+1) xs := by
      refine ⟨?_,?_⟩
      · rw [Nat.add_right_comm]; exact len
      · intro u kept
        obtain ⟨size,data⟩ := ready.2 u (World.append pres kept)
        cases data with
        | cons _ _ rest => exact ⟨size,rest⟩
    obtain ⟨v,rest,kept⟩ := ih later (fun y u e => run y u (World.append pres e)) ok.2
    obtain ⟨size,data⟩ := ready.2 w (World.unchanged _)
    cases data with
    | cons hit shape _ =>
      cases shape
      exact ⟨_,.more size lt hit one rest,World.append pres kept⟩

def ArrayLiteral (r : Realm) (w : World S) (xs : List Text) (a : ObjectId) (t : World S) :=
  Built r w (xs.map Row.single) a t

theorem literal (r : Realm) (w : World S) (small : xs.length ≤ Arrays.maxLength) :
    ∃ a t, ArrayLiteral r w xs a t ∧ Available t a xs.length 0 xs ∧ w.extendsHeap t := by
  have bound : (xs.map Row.single).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact small
  obtain ⟨a,t,built,dense,kept⟩ := TemporalInvalid.build r w bound
  refine ⟨_,_,built,⟨Nat.zero_add _,?_⟩,kept⟩
  intro u e
  obtain ⟨size,rows⟩ := dense u e
  rw [List.length_map] at size
  exact ⟨size,rows⟩

end JsProof.Test262.TemporalOffset
