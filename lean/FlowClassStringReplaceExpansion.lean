import FlowClassStringReplaceScan

/-! Consume the template by code unit. Dollar pairs refer to the
    original subject at the chosen position. Neither a replacement
    nor a prefix is inserted into the input of a subsequent match. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TextReplacement
open Objects.Strings
open Objects.Strings.Replacement
open Linear (Code machine effect sequence)
open Values (Text)
variable {W : Type}

def substitute (s q : Text) (i : Nat) : Text → Code W Text
  | [] => .done []
  | c :: rest => .read fun _ =>
    if c = 36 then
      match rest with
      | [] => .done [36]
      | d :: xs =>
        let value := reference s q i d
        (substitute s q i xs).bind fun tail => .done (value ++ tail)
    else (substitute s q i rest).bind fun tail => .done (c :: tail)

theorem step_effect (s q i c rest) (h : W) :
    effect (substitute s q i (c :: rest)) h = effect (
    if c = 36 then
      match rest with
      | [] => .done [36]
      | d :: xs =>
        let value := reference s q i d
        (substitute s q i xs).bind fun tail => .done (value ++ tail)
    else (substitute s q i rest).bind fun tail => .done (c :: tail)) h := by
  cases rest <;> rfl

theorem substitution (s q i) (h : W) (tpl : Text) :
    effect (substitute s q i tpl) h = some (expand s q i tpl,h) := by
  cases tpl with
  | nil => rfl
  | cons c rest =>
    rw [step_effect,expand_cons]
    by_cases dollar : c = 36
    · rw [ite_eq_left dollar,ite_eq_left dollar]
      cases rest with
      | nil => rfl
      | cons d xs =>
        dsimp only
        rw [sequence,substitution s q i h xs]
        rfl
    rw [ite_eq_right dollar,ite_eq_right dollar,sequence,substitution s q i h rest]
    rfl

def fill (s q tpl : Text) (cursor : Nat) : List Nat → Code W Text
  | [] => .done (s.drop cursor)
  | i :: is => (substitute s q i tpl).bind fun added =>
    (fill s q tpl (i+q.length) is).bind fun tail =>
      .done (gap s cursor i ++ (added ++ tail))

theorem filled (s q tpl cursor is) (h : W) :
    effect (fill s q tpl cursor is) h = some (assemble s q tpl cursor is,h) := by
  induction is generalizing cursor with
  | nil => rfl
  | cons i is ih =>
    rw [fill,sequence,substitution]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

def replace (m : Mode) (s q tpl : Text) : Code W Text :=
  (findAll m s q).bind (fill s q tpl 0)

theorem replace_effect (m s q tpl) (h : W) :
    effect (replace m s q tpl) h = some (applyText m s q tpl,h) := by
  rw [replace,sequence,indices]
  exact filled ..

theorem replace_iff {m s q tpl value} {h t : W} :
    Runs machine (replace m s q tpl) h value t ↔ Replaced m s q tpl value ∧ t = h := by
  rw [Linear.runs_iff,replace_effect,← apply_iff]
  constructor
  · intro eq; cases eq; exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

end JsProof.Flow.TextReplacement
