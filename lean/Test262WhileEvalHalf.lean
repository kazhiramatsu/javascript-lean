import Test262ClassicForUpdateExact
import Test262NumberText
import ObjectStringSplit
import Test262GeneratorMetaSyntax

/-!
Division by two over exact nonnegative integral operands. Convert the rounded quotient with Number::toString and split the actual UTF-16 string at the full stop using the default split limit. Assume an unmodified String prototype and no user-supplied @@split.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileEval
open JsProof.Values (Number Text)
open JsProof.Objects.Strings
open ClassicForUpdate (fits Exact accurate)
open GeneratorMeta (unpack)

def dot : Text := [46]

structure Half where
  q : Number
  units : Text
  parts : List Text

def Half.skip (r : Half) := decide (r.parts.length > 1)

def assemble (ok : Bool) (q : Option Number) (spell : Number → Option Text)
    (fields : Text → List Text) : Option Half := do
  guard ok
  let v ← q
  let s ← spell v
  pure ⟨v,s,fields s⟩

theorem assemble_iff {ok q spell fields r} :
    assemble ok q spell fields = some r ↔
      ok = true ∧ q = some r.q ∧ spell r.q = some r.units ∧ fields r.units = r.parts := by
  constructor
  · intro h
    obtain ⟨_,checked,h⟩ := unpack h
    obtain ⟨v,division,h⟩ := unpack h
    obtain ⟨s,written,h⟩ := unpack h
    cases h
    cases ok with
    | false => cases checked
    | true => exact ⟨rfl,division,written,rfl⟩
  · rintro ⟨rfl,rfl,read,eq⟩
    change (spell r.q >>= fun s => some ⟨r.q,s,fields s⟩) = some r
    rw [read]
    change some (Half.mk r.q r.units (fields r.units)) = some r
    rw [eq]

def tokens (s : Text) := Splitting.split s (some dot) (Splitting.limit none)

def observe (n : Nat) : Option Half :=
  assemble (fits n) (Decimal.ofRatio false n 2) NumberText.render tokens

structure Computed (n : Nat) (r : Half) : Prop where
  bound : n ≤ 2^53
  dividend : Exact n
  divisor : Exact 2
  division : Decimal.Rounded false n 2 r.q
  spelling : NumberText.spelling r.q = r.units
  parsed : NumericText.toNumber r.units = some (NumberText.canonical r.q)
  fields : Splitting.Split r.units (some dot) (Splitting.limit none) r.parts

theorem observe_iff {n r} : observe n = some r ↔ Computed n r := by
  refine Iff.trans assemble_iff ?_
  constructor
  · rintro ⟨bounded,division,written,fields⟩
    exact ⟨of_decide_eq_true bounded,accurate bounded,accurate rfl,(Decimal.ofRatio_iff ..).mp division,
      (NumberText.render_iff.mp written).1,NumberText.roundtrip written,Splitting.split_iff.mp fields⟩
  · rintro ⟨bound,_,_,division,spelling,parsed,fields⟩
    exact ⟨decide_eq_true bound,(Decimal.ofRatio_iff ..).mpr division,
      NumberText.render_iff.mpr ⟨spelling,parsed⟩,Splitting.split_iff.mpr fields⟩

theorem branch (n : Nat) (r : Half) (ok : observe n = some r) :
    Computed n r ∧ (r.skip = true ↔ 1 < r.parts.length) :=
  ⟨observe_iff.mp ok,by rw [Half.skip,decide_eq_true_eq]⟩

end JsProof.Test262.WhileEval
