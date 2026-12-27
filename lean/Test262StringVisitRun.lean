import Test262StringVisitSetup

/-! Each assertion on a variable is justified twice, by the value
read from the final heap and by the concrete log of method effects.
This also applies when assert.throws handles an abrupt completion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringVisit
open Objects
open StringScripts (World State Expected Observed)

structure Observation where
  name : String
  value : Bool
  deriving Lean.ToExpr

structure Program where
  layout : Layout
  method : Strings.Form
  expected : Expected
  observations : List Observation
  deriving Lean.ToExpr

def initialized (h : World) (name : String) : Bool :=
  match h.extra.binding name with
  | some ⟨key,.primitive (.flag false),false⟩ => decide (key = name)
  | _ => false

theorem initialized_flag {h : World} (ok : initialized h name = true) :
    h.extra.binding name = some (binding name false) := by
  rw [initialized] at ok
  split at ok
  next key eq =>
    have same : key = name := of_decide_eq_true ok
    subst key
    exact eq
  next => cases ok

def agrees (h t : World) (o : Observation) :=
  initialized h o.name &&
    decide (t.extra.read o.name = some (.primitive (.flag o.value)))

inductive Agreed (h t : World) (updates : List String) : List Observation → Prop where
  | done : Agreed h t updates []
  | step {o : Observation} : h.extra.binding o.name = some (binding o.name false) →
      t.extra.read o.name = some (.primitive (.flag o.value)) → o.value = seen o.name updates →
      Agreed h t updates rest → Agreed h t updates (o :: rest)

theorem agreed (writes : Written h t updates) (ok : xs.all (agrees h t) = true) :
    Agreed h t updates xs := by
  induction xs with
  | nil => exact .done
  | cons o xs ih =>
    rw [List.all_cons,Bool.and_eq_true,agrees,Bool.and_eq_true,decide_eq_true_eq] at ok
    have prior := initialized_flag ok.1.1
    refine .step prior ok.1.2 ?_ (ih ok.2)
    have eq := ok.1.2.symm.trans (observed writes prior)
    rw [Bool.or_false] at eq
    exact Values.Datum.flag.inj (Objects.Value.primitive.inj (Option.some.inj eq))

def check (p : Program) : Bool :=
  match setup p.layout with
  | none => false
  | some (i,x) =>
    decide (x.heap.extra.read p.layout.receiver = some (.object i)) &&
      match (p.method.plan (.object i) []).run (ops x.methods i) x.heap with
      | none => false
      | some out => p.expected.test out && p.observations.all (agrees x.heap out.heap)

def Verified (p : Program) := StringForm.library.Specified ∧
  ∃ i x out updates, Prepared p.layout i x ∧
    x.heap.extra.read p.layout.receiver = some (.object i) ∧
    Strings.Executes (ops x.methods i) x.heap (p.method.plan (.object i) []) out ∧
    Strings.Effects (ops x.methods i) x.heap out.events out.result out.heap ∧
    Observed out p.expected ∧ Written x.heap out.heap updates ∧
    Agreed x.heap out.heap updates p.observations

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check] at ok
  split at ok
  next => cases ok
  next i x init =>
    obtain ⟨receiver,more⟩ := (Bool.and_eq_true ..).mp ok
    split at more
    next => cases more
    next out hit =>
      obtain ⟨same,last⟩ := (Bool.and_eq_true ..).mp more
      have exec := Strings.run_iff.mp hit
      obtain ⟨updates,writes⟩ := retained exec
      exact ⟨StringForm.specified,i,x,out,updates,prepared init,of_decide_eq_true receiver,
        exec,Strings.effects exec,StringScripts.observed same,writes,agreed writes last⟩

end JsProof.Test262.StringVisit
