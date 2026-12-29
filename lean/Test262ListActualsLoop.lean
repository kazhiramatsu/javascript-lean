import Test262ListActualsFrame

/-!
The projected loop checks the current arguments.length before each indexed read. Its counter comparison and increment are exact binary64 operations. Each append is bounded by the ECMAScript string limit. The traversal proof covers every supported list and includes the final failed condition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ListActuals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Arrays (maxLength)
open DescriptorScripts (Store root)
open AnnexProperty (allowed permit)

open Objects.Strings.Series (Sum addition exact_bound)
open Objects.Arguments (atIndex)

theorem Read.unique (first : Read f k v) (second : Read f k w) : v = w := by
  have hit := (Objects.get_iff.mp (first ArgumentProbes.invoke)).symm.trans
    (Objects.get_iff.mp (second ArgumentProbes.invoke))
  cases hit; rfl

def gather (acc : Text) : List V → Option Text
  | [] => some acc
  | .primitive (.text x)::xs => do
    guard ((acc ++ x).length ≤ 9007199254740991)
    gather (acc ++ x) xs
  | _ => none

def text (s : Text) : V := .primitive (.text s)

inductive Iteration (f : Frame) : Nat → Text → Nat → Text → Prop
  | exit : Read f lengthKey (.primitive (.number n)) →
      (Number.ofNat i).lt n = false → Iteration f i acc i acc
  | next : Read f lengthKey (.primitive (.number n)) →
      (Number.ofNat i).lt n = true → (indexKey i).arrayIndex = some i →
      Read f (indexKey i) (text x) → ObjectBox.plus (text acc) (text x) = some (text updated) →
      updated.length ≤ 9007199254740991 → Sum i 1 →
      Iteration f (i+1) updated last final → Iteration f i acc last final

theorem Iteration.unique (left : Iteration f i acc n x) (right : Iteration f i acc m y) :
    n = m ∧ x = y := by
  induction left generalizing m y with
  | exit len over =>
    cases right with
    | exit => exact ⟨rfl,rfl⟩
    | next len' more =>
      cases len.unique len'
      cases over.symm.trans more
  | next len more _ item push _ _ _ ih =>
    cases right with
    | exit len' over =>
      cases len.unique len'
      cases over.symm.trans more
    | next _ _ _ item' push' _ _ later =>
      cases item.unique item'
      cases push.symm.trans push'
      exact ih later

theorem traversal (strict : Bool) (h : Store) {vs xs : List V}
    (small : vs.length ≤ 65536) (remaining : i + xs.length = vs.length)
    (suffix : ∀ j, atIndex vs (i+j) = atIndex xs j)
    (run : gather acc xs = some final) :
    Iteration (enter strict h vs) i acc vs.length final := by
  induction xs generalizing i acc with
  | nil =>
    cases run
    change i = vs.length at remaining
    rw [remaining]
    exact .exit (length_read strict h vs) ((Number.natural_lt (exact_bound small)
      (exact_bound small)).trans (decide_eq_false (Nat.lt_irrefl _)))
  | cons v xs ih =>
    have pos : i < vs.length := by
      rw [← remaining];exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have fits := Nat.lt_of_lt_of_le pos small
    have bound : vs.length ≤ maxLength := Nat.le_trans small (by decide)
    have idx := Nat.lt_of_lt_of_le pos bound
    have test := (Number.natural_lt (exact_bound (Nat.le_of_lt fits)) (exact_bound small)).trans
      (decide_eq_true pos)
    have later : i + 1 + xs.length = vs.length := by rw [Nat.succ_add]; exact remaining
    have next : ∀ j, atIndex vs (i + 1 + j) = atIndex xs j := by
      intro j;rw [Nat.succ_add]; exact suffix (j+1)
    cases v with
    | object | symbol => cases run
    | primitive d =>
      cases d with
      | text s =>
        obtain ⟨_,space,rest⟩ := unpack run
        have item := index_read strict h bound idx (show atIndex vs i = some (text s) from suffix 0)
        exact .next (length_read strict h vs) test (Objects.Arrays.indexKey_parses idx) item rfl
          (allowed space) (addition fits) (ih later next rest)
      | _ => cases run

theorem loop (strict : Bool) (h : Store) {vs : List V}
    (small : vs.length ≤ 65536) (run : gather [] vs = some final) :
    Iteration (enter strict h vs) 0 [] vs.length final :=
  traversal strict h small (Nat.zero_add _) (by intro j; rw [Nat.zero_add]) run

end JsProof.Test262.ListActuals
