import ObjectRegExpEscapeSymbol

/-! Full consumption for the anchored positive repetition and search
for an unanchored single atom. Both reuse the very same input step.
The searched atom cannot be empty, so the end-of-input search fails. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Objects.EscapedClasses
open Values (Text)
open JsProof.RegExp.Property (Packed Block Atom text)
open RegExpFold (Alphabet)
open JsProof.Test262.Unicode (Ranges)


inductive All (m : Alphabet) (e : Escape) : Text → Prop where
  | empty : All m e []
  | more : Step m s n rest → e.includes n → All m e rest → All m e s

inductive Found (m : Alphabet) (e : Escape) : Text → Prop where
  | here : Step m s n rest → e.includes n → Found m e s
  | later : Step m s n rest → Found m e rest → Found m e s

theorem excluded (all : All m e.flip s) : ¬ Found m e s := by
  induction all with
  | empty =>
    intro h
    cases h with
    | here step _ => exact no_step step
    | later step _ => exact no_step step
  | more step own _ ih =>
    intro h
    cases h with
    | here other seen =>
      obtain ⟨rfl,_⟩ := step.unique other
      exact e.disjoint own seen
    | later other later =>
      obtain ⟨_,rfl⟩ := step.unique other
      exact ih later

theorem ordinary_units (hit : e.includes n) (more : All .units e s) :
    All .units e (Text.encode n ++ s) := by
  rw [Text.encode]
  split
  · exact .more (n := n) ⟨rfl,rfl⟩ hit more
  · next big =>
    have lo := Nat.le_of_not_gt big
    obtain ⟨a,b⟩ := e.surrogates hit lo (Text.encoded_pair lo hit.1)
    exact .more ⟨rfl,rfl⟩ a (.more ⟨rfl,rfl⟩ b more)

theorem full (m : Alphabet) (h : Packed e.atom start points) : All m e (text points) := by
  induction h with
  | empty => exact .empty
  | @add _ n ns _ hit rest ih =>
    have includes := (e.member _).mp hit
    have reads := rest.point hit.1
    cases m with
    | units => exact ordinary_units includes ih
    | unicode => exact .more ⟨reads,rfl⟩ includes ih
    | sets => exact .more ⟨reads,rfl⟩ includes ih

def Matched (m : Alphabet) (e : Escape) (anchored : Bool) (s : Text) : Prop :=
  if anchored then s ≠ [] ∧ All m e s else Found m e s

def required (e : Escape) (positive : Bool) := if positive then e else e.flip

theorem test (m : Alphabet) (h : Packed (required e positive).atom 0 points)
    (nonempty : text points ≠ []) : Matched m e positive (text points) ↔ positive = true := by
  cases positive
  · exact ⟨fun seen => (excluded (full m h) seen).elim,fun h => by cases h⟩
  · exact ⟨fun _ => rfl,fun _ => ⟨nonempty,full m h⟩⟩

end JsProof.Objects.EscapedClasses
