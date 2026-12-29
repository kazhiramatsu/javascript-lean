import Test262AnnexBarrierScope

/-!
The callback passed to assert.throws observes GetValue on an unresolvable reference. A separate typeof expression on the same name returns the string undefined. Successful sameValue comparisons use the ordinary function table. Every call increments the observation count once, preserving the variable environments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBarrier
open Values (Text)
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get)
open ScopeEval (allowed)
open AnnexProperty (permit)

/-- A projected variable search reaches no declarative binding and
no ordinary global property on a pristine chain. -/
def Missing (home : Home) (s : State) :=
  (match home with
    | .caller => s.locals.read .f = none
    | .global => True) ∧ s.globals.own (key "f") = none

def absent (home : Home) (s : State) : Bool :=
  (match home with
    | .caller => (s.locals.read .f).isNone
    | .global => true) && (s.globals.own (key "f")).isNone

theorem absent_iff : absent home s = true ↔ Missing home s := by
  cases home with
  | caller =>
    rw [absent,Bool.and_eq_true,Missing]
    exact and_congr Option.isNone_iff_eq_none Option.isNone_iff_eq_none
  | global =>
    rw [absent,Bool.true_and,Missing]
    exact ⟨fun ok => ⟨trivial,Option.isNone_iff_eq_none.mp ok⟩,
      fun ok => Option.isNone_iff_eq_none.mpr ok.2⟩

theorem Missing.no_value (ok : Missing home s) : get s home .f = none := by
  cases home with
  | caller => exact ok.1
  | global =>
    change AnnexEval.own s.globals "f" = none
    rw [AnnexEval.own,ok.2];rfl

inductive Operation where
  | value | typeOf

inductive Resolution where
  | referenceError
  | normal (v : V)

inductive Resolves (home : Home) (s : State) : Operation → Resolution → Prop
  | unbound : Missing home s → Resolves home s .value .referenceError
  | typeUnbound : Missing home s → Resolves home s .typeOf (.normal (str "undefined"))
  | bound : get s home .f = some v → Resolves home s .value (.normal v)
  | typeFunction : get s home .f = some v → AnnexEval.evaluate s v .functionType = some value →
      Resolves home s .typeOf (.normal value)

theorem Resolves.unique (a : Resolves home s op x) (b : Resolves home s op y) : x = y := by
  cases a with
  | unbound no =>
    cases b with
    | unbound => rfl
    | bound yes => cases no.no_value.symm.trans yes
  | typeUnbound no =>
    cases b with
    | typeUnbound => rfl
    | typeFunction yes => cases no.no_value.symm.trans yes
  | bound yes =>
    cases b with
    | unbound no => cases no.no_value.symm.trans yes
    | bound other => cases yes.symm.trans other; rfl
  | typeFunction yes type =>
    cases b with
    | typeUnbound no => cases no.no_value.symm.trans yes
    | typeFunction other type' =>
      cases yes.symm.trans other
      cases type.symm.trans type'
      rfl

inductive Assertion where
  | referenceError
  | typeMissing
  | compare (kind : AnnexEval.Test) (expected : Literal)
  deriving Lean.ToExpr

def inspect (home : Home) (s : State) : Assertion → Option State
  | .referenceError | .typeMissing => do
    guard (absent home s)
    pure {s with checked := s.checked+1}
  | .compare k expected => AnnexEval.compare home ⟨.f,k,expected⟩ s

inductive Holds (home : Home) (s : State) : Assertion → Prop
  | throws : Resolves home s .value .referenceError → Holds home s .referenceError
  | typeMissing : Missing home s → Resolves home s .typeOf (.normal (str "undefined")) →
      Holds home s .typeMissing
  | compare : AnnexEval.Compared home ⟨.f,k,expected⟩ s → Holds home s (.compare k expected)

theorem inspect_iff : inspect home s a = some t ↔
    Holds home s a ∧ t = {s with checked := s.checked+1} := by
  constructor
  · intro ok
    cases a with
    | referenceError =>
      obtain ⟨_,hit,eq⟩ := unpack ok
      cases eq
      exact ⟨.throws (.unbound (absent_iff.mp (allowed hit))),rfl⟩
    | typeMissing =>
      obtain ⟨_,hit,eq⟩ := unpack ok
      cases eq
      have h := absent_iff.mp (allowed hit)
      exact ⟨.typeMissing h (.typeUnbound h),rfl⟩
    | compare =>
      obtain ⟨hit,eq⟩ := AnnexEval.compare_iff.mp ok
      exact ⟨.compare hit,eq⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | throws outcome =>
      cases outcome with
      | unbound no => exact repack (permit (absent_iff.mpr no)) rfl
    | typeMissing no => exact repack (permit (absent_iff.mpr no)) rfl
    | compare hit => exact AnnexEval.compare_iff.mpr ⟨hit,rfl⟩

def observe (home : Home) : List Assertion → State → Option State
  | [],s => some s
  | a::as,s => do observe home as (← inspect home s a)

inductive Observes (home : Home) : List Assertion → State → State → Prop
  | nil : Observes home [] s s
  | cons : Holds home s a → Observes home as {s with checked := s.checked+1} t →
      Observes home (a::as) s t

theorem observe_iff : observe home as s = some t ↔ Observes home as s t := by
  constructor
  · intro ok
    induction as generalizing s with
    | nil => cases ok;exact .nil
    | cons a as ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      obtain ⟨done,rfl⟩ := inspect_iff.mp first
      exact .cons done (ih rest)
  · intro steps
    induction steps with
    | nil => rfl
    | cons done _ ih => exact repack (inspect_iff.mpr ⟨done,rfl⟩) ih

theorem Observes.frame (seen : Observes home as s t) :
    t = {s with checked := s.checked + as.length} := by
  induction seen with
  | nil => rfl
  | cons _ _ ih =>
    rw [ih]
    dsimp only [List.length_cons]
    rw [Nat.succ_add]; rfl

end JsProof.Test262.AnnexBarrier
