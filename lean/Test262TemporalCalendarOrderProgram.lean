import Test262TemporalCalendarOrderCompare

/-!
Combine ordinary and date-relative compare calls in one lexical environment. A literal may appear on either side of the equality assertion. Enforce distinct unshadowed declarations and a single optional reference binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration)
open TemporalRound (Point Held Created)
open TemporalDurationOrder (Names Agrees Expect find realmKey)
open TemporalPrecision (Bag Seen)
open CalendarOrder (compareAt Compared)
open GeneratorMeta (V key ascii unpack)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {day : Date} {x : String} {s : Text}
variable {bound : Option Date} {varId : Option ObjectId}
  {ref : Reference} {table : Names Duration} {env : Names ObjectId}

inductive Test where
  | plain (call : TemporalDurationOrder.Call) (reverse : Bool)
  | relative (call : Anchored)
  deriving Lean.ToExpr

inductive Step where
  | bind (id : String) (arg : Input)
  | anchor (src : Source)
  | check (test : Test)
  deriving Lean.ToExpr

structure Program where
  body : List Step
  deriving Lean.ToExpr

def reversible : Expect → Bool
  | .test true _ => true
  | _ => false

def accepts (table : Names Duration) (bound : Option Date) : Test → Bool
  | .plain c rev => TemporalDurationOrder.accepts table c && (!rev || reversible c.goal)
  | .relative q => checkAt table bound q

def steps (table : Names Duration) (bound : Option Date) : List Step → Bool
  | [] => false
  | .bind id arg :: rest =>
    (find id table).isNone && (duration arg).any (fun d => steps ((id,d)::table) bound rest)
  | .anchor src :: rest =>
    bound.isNone && (readDate src).any (fun p => steps table (some p) rest)
  | .check q :: rest => accepts table bound q && (rest.isEmpty || steps table bound rest)

def check (p : Program) := steps [] none p.body

/-- Reversing the arguments is allowed for a literal and a normal number
    result because evaluating the literal has no effects. -/
def Swappable (goal : Expect) := ∃ n, goal = .test true n ∧
    ∀ k, (Number.ofInt k).sameValue (.ofInt n) = true →
      (Number.ofInt n).sameValue (.ofInt k) = true

theorem swappable {goal} (ok : reversible goal = true) : Swappable goal := by
  cases goal with
  | range => cases ok
  | test same n =>
    cases same with
    | false => cases ok
    | true =>
      exact ⟨n,rfl,fun k eq => (Number.sameValue_iff ..).mpr ((Number.sameValue_iff ..).mp eq).symm⟩

inductive Observed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (env : Names ObjectId) (varId : Option ObjectId) (w z : World S) : Test → Prop where
  | plain {c rev} : TemporalDurationOrder.Performed strict r e env c w z →
      (rev = true → Swappable c.goal) → Observed strict r e fn env varId w z (.plain c rev)
  | relative {q} : ComparedAt strict r fn env varId q w z →
      Observed strict r e fn env varId w z (.relative q)

theorem observe {test : Test} (strict : Bool) (h : Ready r e fn w)
    (agree : Agrees r w table env) (set : Available r w bound varId)
    (ok : accepts table bound test = true) :
    ∃ z, Observed strict r e fn env varId w z test ∧ w.extendsHeap z := by
  cases test with
  | plain c rev =>
    rw [accepts,Bool.and_eq_true] at ok
    obtain ⟨z,run,ext⟩ := TemporalDurationOrder.perform strict h.base agree ok.1
    refine ⟨z,.plain run ?_,ext⟩
    intro eq
    subst rev
    exact swappable ok.2
  | relative q =>
    obtain ⟨z,run,ext⟩ := compare (q := q) strict h agree set ok
    exact ⟨_,.relative run,ext⟩

end JsProof.Test262.TemporalCalendarOrder
