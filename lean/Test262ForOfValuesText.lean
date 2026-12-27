import Test262ForOfValuesGenerator

/-!
String iteration on UTF-16 code units. A valid pair advances by
two units. Every other unit, including a lone surrogate, is yielded
unchanged. The segment proof refers to CodePointAt on each suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sequence
open JsProof.Values.Text (SurrogatePair codePointAt codePointAt_pair codePointAt_unit pairPoint)

def pieces : Text → List Text
  | [] => []
  | [u] => [[u]]
  | u::v::us =>
    if SurrogatePair u v then [u,v] :: pieces us
    else [u] :: pieces (v::us)

inductive Segments : Text → List Text → Prop
  | endOf : Segments [] []
  | unit : (∀ v rest, tail = v::rest → ¬SurrogatePair u v) →
      codePointAt (u::tail) 0 = some u → Segments tail more →
      Segments (u::tail) ([u]::more)
  | pair : SurrogatePair u v → codePointAt (u::v::tail) 0 = some (pairPoint u v) →
      Segments tail more → Segments (u::v::tail) ([u,v]::more)

theorem segmentation : ∀ s, Segments s (pieces s)
  | [] => .endOf
  | [u] => .unit (fun _ _ h => by cases h)
      (codePointAt_unit rfl (fun _ h => by cases h)) .endOf
  | u::v::tail => by
    rw [pieces]
    split
    · rename_i paired
      exact .pair paired (codePointAt_pair rfl rfl paired) (segmentation tail)
    · rename_i single
      apply Segments.unit _ _ (segmentation (v::tail))
      · intro a rest eq; cases eq; exact single
      · apply codePointAt_unit rfl
        intro a eq
        have same : some v = some a := eq
        cases same
        exact single

theorem Segments.invert {s xs} (h : Segments s xs) : pieces s = xs ∧ xs.flatten = s := by
  induction h with
  | endOf => exact ⟨rfl,rfl⟩
  | @unit tail u more single _ _ ih =>
    constructor
    · cases tail with
      | nil => rw [pieces,← ih.1]; rfl
      | cons v rest => rw [pieces,ite_eq_right (single _ _ rfl),ih.1]
    · rw [List.flatten_cons,ih.2]; rfl
  | pair paired _ _ ih =>
    constructor
    · rw [pieces,ite_eq_left paired,ih.1]
    · rw [List.flatten_cons,ih.2]; rfl

theorem segments_iff {s xs} : Segments s xs ↔ pieces s = xs :=
  ⟨fun h => h.invert.1,by rintro rfl; exact segmentation _⟩

def tokens (s : Text) : List Scalar := (pieces s).map .text

def iterText (s : Text) :=
  execute id (fun n => .num (n+1)) (tokens s)

theorem text_complete (s : Text) :
    (pieces s).flatten = s ∧
    Execution (generator (observe id (fun n => .num (n+1)))) []
      ((pieces s).length+1) .undef ⟨ready false (tokens s),{}⟩
      (finish id (fun n => .num (n+1)) {} .undef (tokens s)) := by
  refine ⟨(segmentation s).invert.2,?_⟩
  have h := visits id (fun n => .num (n+1)) (tokens s) false {} .undef
  rw [tokens,List.length_map] at h
  exact h

end JsProof.Test262.ForOf.Sequence
