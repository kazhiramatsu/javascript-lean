import Test262TypedArrayConcreteRead

/-! Complete assertions for the initial concrete intrinsics. A read
of prototype.buffer follows the shared getter with its original this.
Construction, reflection and descriptor checks retain different effects. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConcrete
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayInstances TypedArrayChecks

def Throwing.check (p : Throwing) : Bool :=
  decide (p.expected = .typeError) && decide (p.getter.result = .fail .slot)

structure Throwing.Raised (p : Throwing) : Prop where
  expected : p.expected = .typeError
  cause : p.getter.result = .fail .slot
  retrieval : Returns p.kind p.getter .typeError

theorem raised_iff {p : Throwing} : p.check = true ↔ p.Raised := by
  rw [Throwing.check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨ty,fail⟩
    have step := TypedArrayInstances.getter p.kind p.getter
    rw [fail] at step
    exact ⟨ty,fail,step⟩
  · intro ok;exact ⟨ok.expected,ok.cause⟩

private def followUp : Option Throwing → Bool
  | none => true
  | some p => p.check

def check : Program → Bool
  | .typeOf kind expected thenProbe =>
    decide (TypedArrayInstances.typeOf kind = expected) &&
      followUp thenProbe
  | .throws p => p.check
  | .construct kind expected => decide ((Node.concrete kind).constructible = expected)
  | .fields target expected => TypedArrayChecks.check target expected
  | .prototype kind other expected =>
      decide (kind = other) && TypedArrayChecks.check (proto kind) expected

inductive Verified : Program → Prop where
  | typeOf : (Node.concrete kind).callable = true →
      TypedArrayInstances.typeOf kind = expected →
      (∀ p, thenProbe = some p → Throwing.Raised p) →
      Verified (.typeOf kind expected thenProbe)
  | throws : Throwing.Raised p → Verified (.throws p)
  | construct : Reflects kind → (Node.concrete kind).constructible = expected →
      Harness.Returns (some true) (.flag true) (.flag expected) →
      Created kind 0 initial → Verified (.construct kind expected)
  | fields : TypedArrayChecks.Passed t e f → Verified (.fields t e)
  | prototype : PrototypeRead kind (address .prototype kind) → Created other 0 initial →
      (created other).prototype = some (address .prototype kind) →
      TypedArrayChecks.Passed (proto kind) e f → Verified (.prototype kind other e)

theorem verified_iff {program : Program} : check program = true ↔ Verified program := by
  constructor
  · intro ok
    cases program with
    | typeOf kind expected follow =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      refine .typeOf (callable kind).2.1 ok.1 ?_
      intro p eq
      cases eq;exact raised_iff.mp ok.2
    | throws p => exact .throws (raised_iff.mp ok)
    | construct kind expected =>
      have same : (Node.concrete kind).constructible = expected := of_decide_eq_true ok
      exact .construct (reflects kind) same
        (.sameValue ((Harness.same_iff _ _).mpr (congrArg _ same))) (empty kind)
    | fields t e =>
      obtain ⟨_,passed⟩ := passed_iff.mp ok
      exact .fields passed
    | prototype kind other expected =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,passed⟩ := ok
      obtain ⟨_,verified⟩ := passed_iff.mp passed
      exact .prototype (prototype_read kind) (empty kind) rfl verified
  · intro done
    cases done with
    | @typeOf kind expected follow _ actual reports =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨actual,?_⟩
      cases follow with
      | none => rfl
      | some p => exact raised_iff.mpr (reports p rfl)
    | throws raised => exact raised_iff.mpr raised
    | construct _ equal _ _ => exact decide_eq_true equal
    | fields passed => exact passed_iff.mpr ⟨_,passed⟩
    | prototype _ _ same passed =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨(unique_parent same).symm,passed_iff.mpr ⟨_,passed⟩⟩

theorem Verified.read {t : Target} {v : V} {w en c : Bool}
    (done : Verified (.fields t (.data (some v) w en c))) (call : Calls Unit) :
    Get call t.heap t.owner t.keyValue (.object t.owner) 1 (.normal v,t.heap) := by
  cases done with
  | fields passed => exact passed.read call

def PassWith (helper : Option String) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ requires body = helper ∧ Verified body

def Pass (strict : Bool) (effective : String) : Prop := ∃ helper, PassWith helper strict effective

theorem pass_with_cut {src header body a b : String} {ts : Lex.Tokens} {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    {helper : Option String} (linked : requires program = helper)
    (ok : check program = true) (strict : Bool) : PassWith helper strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,linked,verified_iff.mp ok⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens} {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨_,pass_with_cut bind comment tokens parsed rfl ok strict⟩

end JsProof.Test262.TypedArrayConcrete
