import ObjectIntlRecord
import ObjectArrayJoinDense
import ObjectArrayJoinDispatch
import ObjectArrayDenseLookup

/-!
The comma-delimited text for a dense primitive string array follows
from Array.prototype.join. Length and indexed reads use the actual
heap. The width and count bounds only limit this source fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Vector
open Values (Text)
open ArrayJoin (item render joinKey)
open Record (string)
abbrev Store := Heap Unit

def allowed (xs : List Text) :=
  decide (xs.length ≤ 10) && xs.all (fun t => Strings.allowed t && decide (t.length ≤ 128))
def joined (xs : List Text) := render [44] 0 [] xs

def base : ArraySearch.Ops Unit where
  get h i k := get Coercion.reject h i k (.object i) 2
  has _ _ _ := none
  box _ _ := none
  convert h v := match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def joinOps : ArrayJoin.Ops Unit := ⟨base,Strings.toText Range.ops⟩

def own (xs : List Text) := ArrayCallback.Dense.buffer (some 1) (xs.map string)
def prototype : Object :=
  {prototype:=some 0,properties:=[(joinKey,.data (.object 2) true false true),
    (Conversion.toStringKey,.data (.object 3) true false true)]}

structure Layout (xs : List Text) (h : Store) : Prop where
  quiet : h.node 0 = some {}
  parent : h.node 1 = some prototype
  literal : h.node 4 = some (own xs)

variable {xs : List Text} {h : Store} {i : Nat} {s : Text}

theorem fits (ok : allowed xs = true) : (xs.map string).length ≤ Arrays.maxLength := by
  rw [List.length_map]
  exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1) (by decide)

theorem entry (ok : allowed xs = true) (hit : item xs i = some s) :
    Strings.allowed s = true ∧ s.length ≤ 128 := by
  have mem : s ∈ xs := by
    clear ok
    induction xs generalizing i with
    | nil => cases hit
    | cons x tail ih =>
      cases i with
      | zero => cases hit; exact .head _
      | succ j => exact .tail _ (ih (i:=j) hit)
  rw [allowed,Bool.and_eq_true,Values.checked_all] at ok
  have selected := ok.2 _ mem
  rw [Bool.and_eq_true,decide_eq_true_eq] at selected
  exact selected

theorem property (ok : allowed xs = true) (hit : item xs i = some s) :
    (own xs).own (Assign.indexKey i) = some (.fresh (string s)) := by
  have size : xs.length ≤ Arrays.maxLength := by
    have count := fits ok
    rw [List.length_map] at count
    exact count
  rw [own,ArrayCallback.Dense.buffer,List.map_map]
  have enough : (xs.map (some ∘ string)).length ≤ Arrays.maxLength := by
    rw [List.length_map];exact size
  obtain ⟨bound,see⟩ := ArrayJoin.Dense.slot string hit
  rw [Arrays.build_slot _ _ enough (Nat.lt_of_lt_of_le bound size)]
  exact congrArg (Option.map Descriptor.fresh) see

theorem reads (layout : Layout xs h) (ok : allowed xs = true) :
    ArrayJoin.Aligned joinOps h 4 0 xs := by
  intro i t hit
  obtain ⟨well,small⟩ := entry ok hit
  have slot : Get Coercion.reject h 4 (Assign.indexKey i) (.object 4) 2
      (.normal (string t),h) := ⟨_,.own layout.literal (property ok hit),.data⟩
  have text : Range.codec.asText (string t) = some (.normal t) := by
    change (do let a ← some t; if Strings.allowed a then some (Completion.normal a) else none) = _
    dsimp only [Option.bind,Bind.bind]
    rw [well]
    rfl
  rw [Nat.zero_add]
  exact ⟨ArrayJoin.read_normal.mpr ⟨_,h,get_iff.mp slot,
    Strings.coerce_iff.mpr (Range.direct text)⟩,small⟩

theorem joined_correct (layout : Layout xs h) (ok : allowed xs = true) :
    ArrayJoin.Executes joinOps h (.object 4) .undef (.normal (joined xs),h) xs.length := by
  have small : xs.length ≤ 10 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have length : (own xs).own Assign.lengthKey = some (Arrays.lengthDesc xs.length true) := by
    unfold own ArrayCallback.Dense.buffer
    rw [List.length_map]
    rfl
  have getLength : Get Coercion.reject h 4 Assign.lengthKey (.object 4) 2
      (.normal (.primitive (.number (.ofNat xs.length))),h) :=
    ⟨_,.own layout.literal length,.data⟩
  have measured : ArrayJoin.measure joinOps h 4 = some (.normal xs.length,h) := by
    rw [ArrayJoin.length_read (get_iff.mp getLength)]
    change some (Completion.normal (ArraySearch.toLength (ArraySearch.truncate (.ofNat xs.length))),h) = _
    rw [ArraySearch.length_nat (Nat.le_trans small (by decide))]
  refine .ready ?_ ((reads layout ok).begin (sep:=[44]) (by decide) small)
  rw [ArrayJoin.before_separator (receiver:=.object 4) (i:=4) rfl measured,ArrayJoin.default_separator]
  rfl

end JsProof.Objects.Intl.Options.Vector
