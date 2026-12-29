import Test262EvalSpacingState

/-!
Every site calls the actual eval engine before observing the right operand. The only possible comparisons are SameValue of primitive strings and strict equality of positive infinities. The series tracks repeated global writes and adversarial changes to the operator or expected type fail closed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSpacing
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open BranchSyntaxEval (space skip skip_gap)
open AnnexProperty (allowed permit)

open ClassicForDeep (Cell)

/-- A missing expected string denotes a !== Number.POSITIVE_INFINITY
conditional followed by a throw on the mismatch path. -/
structure Site where
  arg : Text
  expected : Option Text
  message : Text
  deriving Lean.ToExpr

def Site.rhs (q : Site) : Option V :=
  match q.expected with
  | some s => some (.primitive (.text s))
  | none => getInfinity

def Site.declares (q : Site) : Bool :=
  match decode q.arg with
  | some .bound => true
  | _ => false

def step (strict : Bool) (h : Cell) (q : Site) : Option Cell := do
  let (.normal v,t) ← invoke strict h q.arg | none
  let other ← q.rhs
  guard (v = other)
  pure t

def Passed (strict : Bool) (h : Cell) (q : Site) (t : Cell) :=
  ∃ e, Spelling q.arg e ∧
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text q.arg)) h
      (.normal e.value) t ∧ q.rhs = some e.value

theorem step_iff : step strict h q = some t ↔ Passed strict h q t := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,ran,ok⟩ := unpack ok
    obtain ⟨e,seen,rfl,rfl⟩ := invoke_iff.mp ran
    obtain ⟨v,got,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    rw [← allowed same] at got
    exact ⟨e,seen,direct seen strict h,got⟩
  · rintro ⟨e,_,ran,matchRhs⟩
    exact repack (EvalResult.perform_iff.mpr ran) (repack matchRhs (repack (permit rfl) rfl))

theorem Passed.post (ok : Passed strict h q t) :
    t = if q.declares then written strict h else h := by
  obtain ⟨e,seen,ran,_⟩ := ok
  have eq := (EvalResult.deterministic ran (direct seen strict h)).2
  rw [Site.declares,decode_iff.mpr seen,eq]
  cases e <;> rfl

theorem Passed.property (ok : Passed strict h q t) (branch : q.expected = none) :
    AccessorCatalogue.Resolved AccessorCatalogue.realm 0 property infinity ∧
    Spelling q.arg .infinity ∧ t = h := by
  have post := ok.post
  obtain ⟨e,seen,_,rhs⟩ := ok
  rw [Site.rhs,branch] at rhs
  have same := Option.some.inj (number_slot.symm.trans rhs)
  cases e with
  | bound | group => cases same
  | infinity =>
    rw [Site.declares,decode_iff.mpr seen] at post
    exact ⟨AccessorCatalogue.resolve_iff.mp number_slot,seen,post⟩

inductive Series (strict : Bool) : Cell → List Site → Cell → Prop
  | done : Series strict h [] h
  | step : Passed strict h q t → Series strict t qs u → Series strict h (q::qs) u

def steps (strict : Bool) : Cell → List Site → Option Cell
  | h,[] => some h
  | h,q::qs => do steps strict (← step strict h q) qs

theorem steps_iff : steps strict h qs = some t ↔ Series strict h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons q qs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,more⟩ := unpack ok
      exact .step (step_iff.mp first) (ih.mp more)
    · intro ok
      cases ok with
      | step first more => exact repack (step_iff.mpr first) (ih.mpr more)

theorem Series.effects (ok : Series strict h qs t) :
    t = if qs.any Site.declares then written strict h else h := by
  induction ok with
  | done => rfl
  | step first _ ih =>
    rw [List.any_cons,ih,first.post]
    cases Site.declares _ <;> cases List.any _ Site.declares <;> first | rfl | exact idempotent _ _

theorem Series.split (ok : Series strict h (qs ++ rs) t) :
    ∃ u, Series strict h qs u ∧ Series strict u rs t := by
  induction qs generalizing h with
  | nil => exact ⟨h,.done,ok⟩
  | cons q qs ih =>
    cases ok with
    | step first more =>
      obtain ⟨u,a,b⟩ := ih more
      exact ⟨u,.step first a,b⟩

abbrev Program := List Site

def run (strict : Bool) (p : Program) : Option Cell := do
  guard (!p.isEmpty)
  steps strict .missing p

def Runs (strict : Bool) (p : Program) (last : Cell) :=
  (!p.isEmpty) = true ∧ Series strict .missing p last

theorem run_iff : run strict p = some t ↔ Runs strict p t := by
  constructor
  · intro ok
    obtain ⟨_,nonempty,ok⟩ := unpack ok
    exact ⟨allowed nonempty,steps_iff.mp ok⟩
  · rintro ⟨ne,ok⟩
    exact repack (permit ne) (steps_iff.mpr ok)

theorem Runs.strict (ok : Runs true p t) : t = .missing := by
  rw [ok.2.effects,private_scope]
  cases p.any Site.declares <;> rfl

theorem Runs.loose (ok : Runs false p t) :
    t = if p.any Site.declares then .own true (.num 0) else .missing := ok.2.effects

end JsProof.Test262.EvalSpacing
