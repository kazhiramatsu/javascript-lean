import Test262TemporalSubsecondShiftRealm
import ObjectTemporalSubsecondShiftNumber

/-!
Global lexical instantiation and sequential initialization of both receivers and the large Number. The arbitrary global object's properties remain unchanged.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubsecondShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.SubsecondShift
open TemporalInvalid (Realm Site Live)
open TemporalDurationString (Ambient Expect agree Observed Stored Make allocate make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)


def stem : Family → String
  | .instant => "i"
  | .zonedDateTime => "zdt"
  | .dateTime => "pdt"
  | _ => "t"

def binding (f : Family) (late : Bool) := stem f ++ (if late then "2" else "1")

def numberValue (big : Nat) : V := .primitive (.number (.ofNat big))

/-- The three declarations coexist. In particular, the locally declared
    Number is uninitialized during the first eight queries. -/
def Locals (strict : Bool) (f : Family) (i j : ObjectId) (big : Nat) :=
  ∀ global, ∃ a b c d e h : TopLevel.Env,
    let goal := TopLevel.Goal.script strict
    let x := key (binding f false)
    let y := key (binding f true)
    let k := key "bigNumber"
    (TopLevel.Env.mk global []).declare goal x .constant = some a ∧
    a.declare goal k .constant = some b ∧ b.declare goal y .constant = some c ∧
    c.read goal x = none ∧ c.initialize x (.object i) = some d ∧
    d.read goal x = some (.object i) ∧ d.read goal k = none ∧
    d.initialize k (numberValue big) = some e ∧ e.read goal x = some (.object i) ∧
    e.read goal k = some (numberValue big) ∧ e.read goal y = none ∧
    e.initialize y (.object j) = some h ∧ h.read goal y = some (.object j) ∧
    h.read goal k = some (numberValue big) ∧ h.read goal x = some (.object i) ∧
    h.target = global ∧ ∀ name, name = x ∨ name = y ∨ name = k →
      ∀ v, h.assign goal name v = none

theorem locals (strict : Bool) (f : Family) (i j : ObjectId) (big : Nat) :
    Locals strict f i j big := by
  intro global
  let a := (TopLevel.Env.mk global []).push (key (binding f false)) ⟨none,false⟩
  let b := a.push (key "bigNumber") ⟨none,false⟩
  let c := b.push (key (binding f true)) ⟨none,false⟩
  let d := c.push (key (binding f false)) ⟨some (.object i),false⟩
  let e := d.push (key "bigNumber") ⟨some (numberValue big),false⟩
  let h := e.push (key (binding f true)) ⟨some (.object j),false⟩
  refine ⟨a,b,c,d,e,h,?_⟩
  cases f <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  all_goals
    intro name hit v
    rcases hit with rfl | rfl | rfl <;> rfl

end JsProof.Test262.TemporalSubsecondShift
