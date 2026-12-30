import ObjectIntlSignLocale

/-!
ECMA-402 §§16.5.6–7. Both FormatNumeric and the values in FormatNumericToParts use one partition. A visible affix on either side suffices, independently of the unit name, language, punctuation and text direction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SanctionedFormat
open Values (Text)
open Sign (Parts part)
open Options (ascii)

structure Frame where
  before : Parts
  after : Parts

def chars (ps : Parts) := ps.flatMap Prod.snd
def plain (n : Text) : Parts := [part "integer" n]
def Frame.parts (f : Frame) (n : Text) : Parts :=
  f.before ++ (part "integer" n :: f.after)

inductive Visible : Parts → Prop where
  | mark : Visible (part "unit" (x::xs)::ys)
  | skip : Visible ys → Visible (p::ys)

theorem positive {ps} (ok : Visible ps) : 0 < (chars ps).length := by
  induction ok with
  | mark => exact Nat.zero_lt_succ _
  | @skip tail p _ ih =>
    change 0 < (p.snd ++ chars tail).length
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_left _ _)

def Frame.renders (f : Frame) (n : Text) := chars (f.parts n)

theorem render (f : Frame) (n : Text) :
    f.renders n = chars f.before ++ (n ++ chars f.after) := by
  rw [Frame.renders,Frame.parts,chars,List.flatMap_append,List.flatMap_cons]
  rfl

theorem enough {f : Frame} (visible : Visible f.before ∨ Visible f.after) (n : Text) :
    (chars (plain n)).length < (f.renders n).length := by
  rw [render,List.length_append,List.length_append]
  change (n ++ []).length < _
  rw [List.append_nil]
  cases visible with
  | inl front =>
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (Nat.lt_add_of_pos_left (positive front))
  | inr back =>
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (positive back)) (Nat.le_add_left _ _)

theorem distinct {f : Frame} (visible : Visible f.before ∨ Visible f.after) (n : Text) :
    f.renders n ≠ chars (plain n) := by
  intro same
  have larger := enough visible n
  rw [same] at larger
  exact Nat.lt_irrefl _ larger

theorem empty (n : Text) : Frame.renders ⟨[],[]⟩ n = chars (plain n) := rfl

end JsProof.Objects.Intl.SanctionedFormat
