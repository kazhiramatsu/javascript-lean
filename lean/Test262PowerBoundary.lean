import Test262PowerBoundaryRead

/-!
Separate diagnostic. The original comparisons all succeed with the ideal power choices. For the tested family of nearby choices they hold exactly when the answer at exponent 971 is ideal. This certificate never promotes a diagnostic to an ordinary proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PowerBoundary
open Values (Text Number)
open GradualUnderflow (magnitude ulpPower exact_power)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

def passes (a : Answer) (p : Program) :=
  ∃ out, Trace a p out ∧ out.error = none

def fails (a : Answer) (p : Program) :=
  ∃ out e, Trace a p out ∧ out.error = some e

def check (p : Program) :=
  match execute ideal p,execute adjacent p with
  | some x,some y => x.error.isNone && y.error.isSome
  | _,_ => false

theorem check_iff : check p = true ↔ passes ideal p ∧ fails adjacent p := by
  constructor
  · intro ok
    unfold check at ok
    split at ok
    next x y hit miss =>
      rw [Bool.and_eq_true] at ok
      cases yes : x.error with
      | some e => rw [yes] at ok; cases ok.1
      | none =>
        cases no : y.error with
        | none => rw [no] at ok; cases ok.2
        | some e => exact ⟨⟨x,execute_iff.mp hit,yes⟩,⟨y,e,execute_iff.mp miss,no⟩⟩
    next => cases ok
  · rintro ⟨⟨x,hit,yes⟩,⟨y,e,miss,no⟩⟩
    rw [check,execute_iff.mpr hit,execute_iff.mpr miss]
    change (x.error.isNone && y.error.isSome) = true
    rw [yes,no];rfl

theorem fails.excludes (bad : fails a p) : ¬ passes a p := by
  obtain ⟨x,_,left,err⟩ := bad
  rintro ⟨y,right,none⟩
  rw [left.unique right,none] at err
  cases err

theorem characterization (ok : check p = true) (choice : Nearby a) :
    passes a p ↔ a .scale = ideal .scale := by
  obtain ⟨⟨x,hit,yes⟩,⟨y,e,miss,no⟩⟩ := check_iff.mp ok
  rcases choice.cases with all|all
  · exact ⟨fun _ => all .scale,fun _ => ⟨x,hit.congr (fun i => (all i).symm),yes⟩⟩
  · have bad : fails a p := ⟨y,e,miss.congr (fun i => (all i).symm),no⟩
    exact ⟨fun pass => False.elim (bad.excludes pass),
      fun eq => False.elim (distinct ((all .scale).symm.trans eq))⟩

structure Findings (p : Program) : Prop where
  idealCase : passes ideal p
  changedCase : fails adjacent p
  boundary : ∀ choice, Nearby choice → (passes choice p ↔ choice .scale = ideal .scale)
  notUniversal : ¬ ∀ a, Nearby a → passes a p
  labels : ∀ result err, Trace adjacent p result → result.error = some err →
    err.actual.strictEqual err.expected = false ∧
      ∃ q ∈ p, ∃ s, err.message = q.label ++ s ∧
        NumericText.toNumber s = some (NumberText.canonical err.actual)

theorem findings (ok : check p = true) : Findings p :=
  ⟨(check_iff.mp ok).1,(check_iff.mp ok).2,fun _ => characterization ok,
    fun every => (check_iff.mp ok).2.excludes (every adjacent near_choice),
    fun _ _ trace error => trace.offender error⟩

def Diagnostic (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Findings p

theorem diagnostic_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,findings ok⟩

theorem replay {strict src} (ok : Diagnostic strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,bind,parsed,steps⟩ := ok
  exact ⟨ts,p,bind,parsed,check_iff.mpr ⟨steps.idealCase,steps.changedCase⟩⟩

end JsProof.Test262.PowerBoundary
