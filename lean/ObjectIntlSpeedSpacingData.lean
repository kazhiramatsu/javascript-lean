import ObjectIntlSpeedInput

/-!
Two requested locales and their BMP text fragments, decoded as UTF-8.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SpeedSpacing
open Values (Text)
open Sign (Site)
open Speed (Width Sample)
inductive Place where
  | japan | taiwan
  deriving Repr, Lean.ToExpr, DecidableEq

def Place.locale : Place → Site
  | .japan => .ja
  | .taiwan => .zh

structure Names where
  front : Text
  back : Text
  deriving DecidableEq, Repr, Lean.ToExpr

def headLabel (l : Place) (w : Width) : String :=
  if w = .long then if l = .japan then "時速" else "每小時" else ""

def footLabel (l : Place) (w : Width) : String :=
  if w = .long then if l = .japan then "キロメートル" else "公里"
  else if l = .japan then "km/h" else "公里/小時"

def decode (s : String) := Text.quoted '"' (bytes s ++ ['"'])
def bmp (s : String) : Text :=
  match decode s with
  | some (units,[]) => units
  | _ => []
def required (l : Place) (w : Width) : Names := ⟨bmp (headLabel l w),bmp (footLabel l w)⟩

def bodyText : Sample → String
  | .minusBig => "-987"
  | .minusSmall => "-0.001"
  | .minusZero => "-0"
  | .zero => "0"
  | .small => "0.001"
  | .big => "987"
  | .probe => "1"

theorem decoded (l : Place) (w : Width) (x : Sample) :
    decode (headLabel l w) = some (bmp (headLabel l w),[]) ∧
    decode (footLabel l w) = some (bmp (footLabel l w),[]) ∧
    decode (bodyText x) = some (bmp (bodyText x),[]) := by
  refine ⟨?_,?_,?_⟩
  · cases l <;> cases w <;> rfl
  · cases l <;> cases w <;> rfl
  · cases x <;> rfl


end JsProof.Objects.Intl.SpeedSpacing
