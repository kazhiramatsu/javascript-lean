import ObjectIntlRegionParse

/-!
Model the three fallback formulas. On alphanumeric-hyphen
subjects neither the dash pattern nor the extension pattern has a line terminator, a capture,
or an end-anchor issue. The first matching delimiter and the rest
are removed. The explicit plain-case spelling is checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Region
open Values (Text)
open Options (ascii)

inductive Source where
  | likelyRegion | overrideRegion | subdivision
  deriving DecidableEq, Repr, Lean.ToExpr

def before (u : Bool) : Text → Text
  | [] => []
  | c::cs =>
    if c = 45 ∧ (u = false ∨ cs.take 2 = [117,45]) then []
    else c::before u cs

def plain (r : Key) := Locale.plain r.language (some r.region)

def languageCase (s : ServicePart) (r : Text) : Option Candidate := do
  let ref ← expected r
  guard ((likely ref.language).isSome)
  let name := if s = .week then before false r else ref.language
  let raw ← decode name
  let fallback ← decode (name ++ ascii "-001")
  return ⟨⟨raw,ref⟩,fallback⟩

def paired (s : ServicePart) (kind : Source) (raw guide : Text) : Option Candidate := do
  let p ← entry raw guide
  let x := p.subject
  let spelling := base x.language x.explicit
  let baseName := if s = .week then before true raw else spelling
  let core ← decode baseName
  guard (baseName = spelling)
  match kind with
  | .likelyRegion => none
  | .overrideRegion =>
    guard (x.overrideRegion.isSome && x.explicit.isSome && x.subdivision.isNone)
    return ⟨p,core⟩
  | .subdivision =>
    guard (x.overrideRegion.isNone && x.explicit.isNone && x.subdivision.isSome)
    let r ← likely core.language
    return ⟨p,Locale.plain core.language (some r)⟩

/-- On the accepted shapes, the first removed hyphen or -u- leaves
exactly the requested primitive prefix. -/
theorem erase_region {lang r : Text} (letters : ∀ c ∈ lang, c ≠ 45) :
    before false (lang ++ 45::r) = lang := by
  induction lang with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,before,ite_eq_right (fun h => letters c (.head _) h.1)]
    exact congrArg (List.cons c) (ih fun x hit => letters x (.tail _ hit))

theorem erase_extensions {lang r : Text} (letters : ∀ c ∈ lang, c ≠ 45) :
    before true (lang ++ 45::117::45::r) = lang := by
  induction lang with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,before,ite_eq_right (fun h => letters c (.head _) h.1)]
    exact congrArg (List.cons c) (ih fun x hit => letters x (.tail _ hit))

end JsProof.Objects.Intl.Region
