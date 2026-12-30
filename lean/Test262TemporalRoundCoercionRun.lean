import Test262TemporalRoundCoercionCall

/-!
Bind the receiver once. All seven callbacks use this receiver, preserving its payload, and every successful invocation allocates a separate result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Enters MemberLookup)
open TemporalPrecision (Seen Bag)
open TemporalStepRound (Expected Matches matchesResult matched)
open TemporalRound (Point Held Created)
open TemporalCoercion (Context Provided Numeric InputCase casesInOrder Stopped)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalRoundUnits (Added)
open GeneratorMeta (V ascii key)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u v z : World S}
  {i j k fn : ObjectId} {p : Point} {y : Payload} {c : InputCase}
  {strict : Bool} {x : V}

structure Program where
  input : Input
  name : String
  answers : Answers
  deriving Lean.ToExpr

def Program.site (b : Program) : Site := ⟨b.input.family,.round⟩

def check (b : Program) :=
  b.site.target.admitted && (Options.readOrder .round b.input.family).isSome &&
    (TemporalRound.prepare b.input).any fun p => checkBoth p b.answers

variable {b : Program}

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (b : Program) (w z : World S) :=
  ∃ p i u, TemporalRound.Converted b.input p ∧ Created r w p i u ∧
    TemporalStringPrecision.Bound strict b.name (.object i) ∧
    Series strict r e fn p i b.answers casesInOrder u z ∧ Held r z p i ∧ w.extendsHeap z

def Verified (strict : Bool) (b : Program) :=
  b.site.target.Listed ∧ ∀ {S : Type} {r e fn} {w : World S},
    Context r e b.site fn w → ∃ z, Executed strict r e fn b w z

theorem verified (ok : check b = true) (strict : Bool) : Verified strict b := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨allowed,plan⟩,computed⟩ := ok
  refine ⟨TemporalBuiltin.listed allowed,?_⟩
  intro S r e fn w h
  cases made : TemporalRound.prepare b.input with
  | none => rw [made] at computed; cases computed
  | some p =>
    rw [made] at computed
    have cv := TemporalRound.converted made
    have same : p.site = b.site := by rw [TemporalRound.Point.site,Program.site,cv.family]
    obtain ⟨i,u,created,held,wu⟩ := TemporalRound.create r w cv.valid
    have ctx : Context r e p.site fn u := by rw [same]; exact h.more wu
    have plan' : order p.payload.family := by rw [cv.family]; exact order_of_some plan
    obtain ⟨z,body,uz⟩ := series strict ctx held plan' (a := b.answers) computed casesInOrder
    exact ⟨z,p,i,u,cv,created,TemporalStringPrecision.bound _ _ _,body,held.more uz,World.append wu uz⟩

theorem realized (ok : Verified strict b) :
    ∃ z, Executed strict TemporalDurationReject.Example.realm ⟨8,9⟩ 11 b
      (TemporalCoercion.realmWorld b.site) z :=
  ok.2 (TemporalCoercion.witness b.site)

end JsProof.Test262.TemporalRoundCoercion
