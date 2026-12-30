import ObjectLiteralCallbackApply

/-! A sufficient size certificate. Count UTF-16 code units, including isolated
surrogates. Each hit consumes at most one untouched gap and two copies of
one piece separated by a hyphen. No scalar-value decoding is involved. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCallback
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open Replacement (assemble gap scan positions applyText)

def Fits (n : Nat) (t : Text) := Text.Valid t ∧ t.length ≤ n

def Body.Fits (n : Nat) : Body → Prop
  | .constant v => LiteralCallback.Fits n v
  | .slice .. => True

def cost (n k : Nat) := k * (n + (n + (1+n))) + n

variable {x y s q : Text} {p : Piece} {i m n k start cursor : Nat} {is : List Nat} {b : Body}

theorem Fits.weaken (ok : Fits m x) (bound : m ≤ n) : Fits n x :=
  ⟨ok.1,Nat.le_trans ok.2 bound⟩

theorem Fits.allowed (ok : Fits n x) (bound : n ≤ ArraySearch.limit) :
    Text.Representable x := ok.weaken bound

theorem Fits.join (left : Fits m x) (right : Fits n y) : Fits (m+n) (x ++ y) := by
  refine ⟨Text.valid_append.mpr ⟨left.1,right.1⟩,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add left.2 right.2

theorem Fits.clipped (ok : Fits n x) (k : Nat) : Fits n (x.take k) ∧ Fits n (x.drop k) := by
  have eq := List.take_append_drop k x
  have parts : Text.Valid (x.take k ++ x.drop k) := by rw [eq];exact ok.1
  obtain ⟨a,b⟩ := Text.valid_append.mp parts
  refine ⟨⟨a,?_⟩,b,?_⟩
  · rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_right ..) ok.2
  · rw [List.length_drop]
    exact Nat.le_trans (Nat.sub_le ..) ok.2

theorem piece_size (src : Fits n s) (pat : Fits n q) (p : Piece) :
    Fits n (p.value s q i) := by
  cases p with
  | before => exact (src.clipped i).1
  | found => exact pat
  | after => exact (src.clipped (i+q.length)).2

theorem value_size (src : Fits n s) (pat : Fits n q) (body : b.Fits n)
    (room : n ≤ ArraySearch.limit) (hit : At s q i) :
    Fits (n + (1+n)) (expand s q i b.template) := by
  have bound := Nat.le_trans src.2 room
  rw [← replacement_exact b bound hit]
  cases b with
  | constant v => exact Fits.weaken body (Nat.le_add_right ..)
  | slice p twice =>
    rw [Body.eval,piece_read p bound hit]
    have value := piece_size (i := i) src pat p
    cases twice with
    | false => exact value.weaken (Nat.le_add_right ..)
    | true =>
      have dash : Fits 1 [45] := ⟨Text.valid_singleton.mpr (by decide),Nat.le_refl _⟩
      exact value.join (dash.join value)

theorem assembled (src : Fits n s) (pat : Fits n q) (body : b.Fits n)
    (room : n ≤ ArraySearch.limit) (steps : Matches s q .all start is) :
    Fits (cost n is.length) (assemble s q b.template cursor is) := by
  induction is generalizing cursor start with
  | nil =>
    rw [assemble,List.length_nil,cost,Nat.zero_mul,Nat.zero_add]
    exact (src.clipped cursor).2
  | cons i rest ih =>
    cases steps with
    | more site later =>
      have left : Fits n (gap s cursor i) := ((src.clipped cursor).2.clipped (i-cursor)).1
      have center := value_size src pat body room site.2.1
      have right := ih (cursor := i+q.length) later
      have all := left.join (center.join right)
      rw [assemble,List.length_cons,cost,Nat.succ_mul,Nat.add_comm (rest.length * _),
        Nat.add_assoc,Nat.add_assoc]
      exact all

theorem scan_count (s q : Text) (start k : Nat) : (scan s q .all start k).length ≤ k := by
  induction k generalizing start with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [scan]
    split
    next => exact Nat.zero_le _
    next i _ => exact Nat.succ_le_succ (ih (Replacement.next q i))

theorem count (src : Fits n s) (q : Text) : (positions .all s q).length ≤ n + 1 :=
  Nat.le_trans (scan_count s q 0 (s.length+1)) (Nat.succ_le_succ src.2)

theorem output_size (src : Fits n s) (pat : Fits n q) (body : b.Fits n)
    (room : n ≤ ArraySearch.limit) : Fits (cost n (n+1)) (applyText .all s q b.template) :=
  (assembled (cursor := 0) src pat body room (Replacement.correct .all s q)).weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (count src q)) n)

end JsProof.Objects.LiteralCallback
