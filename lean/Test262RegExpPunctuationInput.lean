import Test262RegExpPunctuationCtor
import NumberOrder

/-! The temporary string object has a real own data descriptor for
each indexed read. The same character is used in the constructor
expression, the optional assertion message and the asserted value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPunctuation
open Objects
open Values (Text Number)
open Strings.WordPattern (At)
open RegExpSweep (text Input)
open StringScripts (World getter)
open Objects.RegExpPunctuation (punctuation)

def Indexed (h : World) (s : Text) (i u : Nat) :=
  ∀ proto, ∃ o, Assign.wrapper proto (text s) = some o ∧
    Get getter (h.allocate o).2 h.nodes.length (Assign.indexKey i) (text s) 1
      (.normal (text [u]),(h.allocate o).2)

theorem found_at {s : Text} (bound : i < s.length) : At s i s[i] := by
  induction s generalizing i with
  | nil => cases bound
  | cons x xs ih =>
    cases i with
    | zero => exact .head
    | succ i => exact .tail (ih (Nat.lt_of_succ_lt_succ bound))

theorem indexed {s : Text} (h : World) (ok : Strings.allowed s = true) (size : s.length ≤ Arrays.maxLength)
    (atIndex : At s i u) : Indexed h s i u := by
  intro proto
  obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp ok
  have yes : s.length ≤ 4294967295 ∧ s.all (fun c => c < 65536) = true := ⟨size,valid⟩
  let box := StringIndex.material 0 s (StringIndex.base (proto (text s)) s)
  have make : Assign.wrapper proto (text s) = some box := by
    unfold text Assign.wrapper
    rw [ite_eq_left yes];rfl
  have own := StringIndex.hit (StringIndex.base (proto (text s)) s)
    (n:=0) (by rw [Nat.zero_add];exact size) atIndex.bound
  rw [Nat.zero_add,← atIndex.unique (found_at atIndex.bound)] at own
  exact ⟨box,make,_,.own (h.node_allocate box) own,.data⟩

def messageFits : Option Text → Bool
  | none => true
  | some m => Strings.allowed m && decide (m.length < ArraySearch.limit)

def Message (h : World) (u : Nat) : Option Text → Prop
  | none => True
  | some m => Input.Evaluated h (.add m [u]) (m++[u])

theorem message (h : World) (ok : punctuation u = true) (fits : messageFits m = true) :
    Message h u m := by
  cases m with
  | none => trivial
  | some prefixText =>
    obtain ⟨valid,size⟩ := Bool.and_eq_true_iff.mp fits
    apply Input.evaluated (t := .add prefixText [u])
    change Strings.allowed (prefixText ++ [u]) = true
    have small : u < 65536 := Nat.lt_trans (range ok).2 (by decide)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,decide_eq_true ?_⟩
    · rw [List.all_append,(Bool.and_eq_true_iff.mp valid).1]
      exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨decide_eq_true small,rfl⟩⟩
    · rw [List.length_append]
      exact of_decide_eq_true size

theorem compare {s : Text} (size : s.length ≤ Arrays.maxLength) (bound : k ≤ s.length) :
    (Number.ofNat k).lt (.ofNat s.length) = decide (k < s.length) :=
  Number.natural_lt (Nat.le_trans bound (Nat.le_trans size (by decide)))
    (Nat.le_trans size (by decide))

end JsProof.Test262.RegExpPunctuation
