import Test262RegExpWideRealm
import ObjectCompoundBinary

/-! Evaluate left-associated addition with a text accumulator. A
Number operand is restricted to the maximum safe integer constant.
Its precomputed text is justified by bound_spelling. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpWide
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpSweep (text)
open RegExpSteps (ops)
open RegExpMatch (resolve Resolved resolved)

inductive Part where
  | string (s : Text)
  | safe
  deriving Lean.ToExpr

def Part.operand : Part → Objects.Value
  | .string s => text s
  | .safe => numeric maximum

def Part.output : Part → Text
  | .string s => s
  | .safe => spelling

def Part.lookups : Part → List RegExpMatch.Lookup
  | .string _ => []
  | .safe => Constant.safe.path

def Part.Rendered (p : Part) : Prop :=
  match p with
  | .string s => p.output = s
  | .safe => NumberText.render maximum = some p.output

theorem printed (p : Part) : p.Rendered := by
  cases p with
  | string => rfl
  | safe => exact bound_spelling

def sum (a b : Text) : Option (Objects.Completion Objects.Value) :=
  if Strings.allowed (a ++ b) then some (.normal (text (a ++ b))) else none

def arithmetic : Compound.Arithmetic State where
  conversion := ops.strings.conversion
  symbol := Symbols.Constant.toPrimitive.id
  numeric := fun _ => none
  compute
    | .add,.primitive (.text a),.primitive (.text b) => sum a b
    | .add,.primitive (.text a),.primitive (.number x) =>
      if x = maximum then sum a spelling else none
    | _,_,_ => none

theorem operation (h : World) (small : Strings.allowed (a ++ Part.output p) = true) :
    Compound.Calculated arithmetic .add h (text a) p.operand (.normal (text (a ++ p.output)),h) := by
  apply Compound.calculate_iff.mp
  cases p with
  | string b =>
    change (sum a b).map (fun r => (r,h)) = _
    change Strings.allowed (a ++ b) = true at small
    rw [sum,ite_eq_left small]
    rfl
  | safe =>
    change (if maximum = maximum then sum a spelling else none).map (fun r => (r,h)) = _
    change Strings.allowed (a ++ spelling) = true at small
    rw [ite_eq_left rfl,sum,ite_eq_left small]
    rfl

def expand : Text → List Part → Text
  | t,[] => t
  | t,p :: ps => expand (t ++ p.output) ps

def ready (h : World) : Text → List Part → Bool
  | _,[] => true
  | t,p :: ps => resolve h p.lookups && Strings.allowed (t ++ p.output) &&
      ready h (t ++ p.output) ps

inductive Expanded (h : World) : Text → List Part → Text → Prop where
  | stop : Expanded h t [] t
  | add {p : Part} : Resolved h p.lookups → p.Rendered →
      Compound.Calculated arithmetic .add h (text a) p.operand (.normal (text (a ++ p.output)),h) →
      Expanded h (a ++ p.output) ps result → Expanded h a (p :: ps) result

theorem expanded (ok : ready h t ps = true) : Expanded h t ps (expand t ps) := by
  induction ps generalizing t with
  | nil => exact .stop
  | cons p ps ih =>
    obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨reads,size⟩ := Bool.and_eq_true_iff.mp both
    exact .add (resolved reads) (printed _) (operation _ size) (ih rest)

end JsProof.Test262.RegExpWide
