import FlowClassLinearFallback
import ObjectStringCase

/-! StringToCodePoints groups a surrogate pair only when the next
    code unit is a valid trail. Encoding preserves isolated surrogates.
    Both loops leave an arbitrary ambient state untouched. -/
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

open Strings.Casing (Decoded decoded)

def readPoints : Text → Code W Points
  | [] => .done []
  | [u] => .done [u]
  | u :: v :: rest => .read fun _ =>
    if SurrogatePair u v then
      (readPoints rest).bind fun xs => .done (pairPoint u v :: xs)
    else (readPoints (v :: rest)).bind fun xs => .done (u :: xs)

theorem read_effect (text : Text) (w : W) :
    effect (readPoints text) w = some (Strings.Casing.decode text,w) := by
  induction text using Strings.Casing.decode.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 _ _ _ paired ih =>
    rw [readPoints,effect,ite_eq_left paired,sequence,ih,Strings.Casing.decode,ite_eq_left paired]
    rfl
  | case4 _ _ _ apart ih =>
    rw [readPoints,effect,ite_eq_right apart,sequence,ih,Strings.Casing.decode,ite_eq_right apart]
    rfl

theorem read_iff {text xs} {w u : W} :
    Runs machine (readPoints text) w xs u ↔ Decoded text xs ∧ u = w := by
  rw [Linear.runs_iff,read_effect,Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun ⟨a,b⟩ => ⟨a ▸ decoded text,b.symm⟩,fun ⟨a,b⟩ => ⟨a.exact,b.symm⟩⟩

def encode : Points → Code W Text
  | [] => .done []
  | c :: rest => .read fun _ =>
    let part := Text.encode c
    (encode rest).bind fun tail => .done (part ++ tail)

theorem encode_effect (xs : Points) (w : W) :
    effect (encode xs) w = some (Strings.Casing.units xs,w) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [encode,effect]
    dsimp only
    rw [sequence,ih]
    rfl

end JsProof.Flow.UnicodeSchedule
