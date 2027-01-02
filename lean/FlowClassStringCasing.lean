import FlowClassStringPoints

/-! Context for a final sigma refers to the original input. The
    reversed prefix gains one input point, even for a case mapping
    whose output occupies several points. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.UnicodeSchedule
open Objects
open Strings.Casing (Points Direction)
open Values (Text)
open Values.Text (SurrogatePair pairPoint)
open Linear (effect sequence machine Code)
variable {W : Type}

open Strings.Casing (point special scan Converted transform Transformed)

def mapping (d : Direction) (prior : Points) (c : Nat) (rest : Points) : Code W Points :=
  .read fun _ => if special d prior c rest then .done [0x3c2]
    else .done (d.table.read c)

theorem mapping_effect (d prior c rest) (w : W) :
    effect (mapping d prior c rest) w = some (point d prior c rest,w) := by
  rw [mapping,effect,point]
  cases special d prior c rest <;> rfl

def visit (d : Direction) (prior : Points) : Points → Code W Points
  | [] => .done []
  | c :: rest => (mapping d prior c rest).bind fun first =>
      (visit d (c :: prior) rest).bind fun more => .done (first ++ more)

theorem visit_effect (d prior xs) (w : W) :
    effect (visit d prior xs) w = some (scan d prior xs,w) := by
  induction xs generalizing prior with
  | nil => rfl
  | cons c xs ih =>
    rw [visit,sequence,mapping_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

theorem visit_iff {d prior xs ys} {w u : W} :
    Runs machine (visit d prior xs) w ys u ↔ Converted d prior xs ys ∧ u = w := by
  rw [Linear.runs_iff,visit_effect,Option.some.injEq,Prod.mk.injEq,Strings.Casing.scan_iff,eq_comm (a := w)]

def casing (d : Direction) (text : Text) : Code W Text :=
  (readPoints text).bind fun xs => (visit d [] xs).bind encode

theorem casing_effect (d text) (w : W) :
    effect (casing d text) w = some (transform d text,w) := by
  rw [casing,sequence,read_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,visit_effect]
  exact encode_effect ..

theorem casing_iff {d text result} {w u : W} :
    Runs machine (casing d text) w result u ↔ Transformed d text result ∧ u = w := by
  rw [Linear.runs_iff,casing_effect,Option.some.injEq,Prod.mk.injEq,
    Strings.Casing.transform_iff,eq_comm (a := w)]

end JsProof.Flow.UnicodeSchedule
