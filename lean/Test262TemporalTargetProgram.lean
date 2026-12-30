import Test262TemporalTargetAbrupt

/-!
Every branch requires successful constructor argument conversion, even
the branch expecting a throw. The source selects either Reflect.construct
with an abrupt getter or a derived class with an empty definition.
The assertions are checked on the payload of the specific object created.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTarget
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Target
open GeneratorMeta (key ascii V)
open TemporalHelpers (Matches Helper)
open TemporalBuiltin (ValueSlot PrototypeSlot)

inductive Expect where
  | throws
  | epoch (n : Int)
  | fields (kind : Helper) (xs : List Literal)
  deriving Lean.ToExpr

def Expect.helper : Expect → Bool
  | .fields _ _ => true
  | _ => false

structure Program where
  input : Input
  expect : Expect
  deriving Lean.ToExpr

def epoch : Payload → Option Int
  | .instant n | .zonedUTC n => some n
  | _ => none

def args (input : Input) := input.args.map Literal.value

def matchesResult (v : Payload) : Expect → Bool
  | .epoch n => decide (epoch v = some n)
  | .fields k xs => TemporalHelpers.check v k xs
  | .throws => true

def check (helpers : Bool) (p : Program) :=
  (p.expect.helper == helpers) && decide ((args p.input).length ≤ Arrays.maxLength) &&
  p.input.evaluate.any (fun v => matchesResult v p.expect)

variable {S : Type}

inductive Executed (r : Realm) (w : World S) (input : Input) (v : Payload) :
    Expect → World S → Prop where
  | abrupt : Throws r w (args input) v t → Executed r w input v .throws t
  | time : DerivedCase r w v t → epoch v = some n → Executed r w input v (.epoch n) t
  | fields : DerivedCase r w v t → Matches v k xs → Executed r w input v (.fields k xs) t

structure Run (strict : Bool) (r : Realm) (p : Program) (w t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.input.family.name)
  ran : ∃ v, p.input.Valid v ∧ Executed r w p.input v p.expect t
  extendsState : w.extendsHeap t

variable {p : Program} {helpers strict : Bool} {w : World S} {r : Realm}

theorem execute (strict : Bool) (live : Live r p.input.family w) {v : Payload}
    (cv : p.input.Valid v) (small : (args p.input).length ≤ Arrays.maxLength)
    (answer : matchesResult v p.expect = true) : ∃ t, Run strict r p w t := by
  have ready : Live r v.family w := cv.2.2.1.symm ▸ live
  have resolve := live.resolved strict
  cases h : p.expect with
  | throws =>
    obtain ⟨_,call,pres⟩ := abrupt ready small
    refine ⟨_,resolve,⟨v,cv,?_⟩,pres⟩
    rw [h]; exact .abrupt call
  | epoch n =>
    obtain ⟨_,caseOk,pres⟩ := subclass live cv.2.2.2
    refine ⟨_,resolve,⟨v,cv,?_⟩,pres⟩
    rw [h] at answer ⊢
    exact .time caseOk (of_decide_eq_true answer)
  | fields k xs =>
    obtain ⟨_,caseOk,pres⟩ := subclass live cv.2.2.2
    refine ⟨_,resolve,⟨v,cv,?_⟩,pres⟩
    rw [h] at answer ⊢
    exact .fields caseOk (TemporalHelpers.matches_check answer)

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  helper : p.expect.helper = helpers
  runs : ∀ {S : Type} {r : Realm} {w : World S}, Live r p.input.family w → ∃ t, Run strict r p w t

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  cases hit : p.input.evaluate with
  | none => rw [hit] at ok; cases ok.2
  | some v =>
    rw [hit,Option.any_some] at ok
    exact ⟨ok.1.1,fun live => execute strict live (TemporalConstruct.valid hit) ok.1.2 ok.2⟩

theorem realized (ok : Verified helpers strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.input.family w ∧ Run strict r p w t := by
  have live := available p.input.family
  obtain ⟨t,ran⟩ := ok.runs live
  exact ⟨_,_,t,live,ran⟩

end JsProof.Test262.TemporalTarget
