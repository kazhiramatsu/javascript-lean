import Test262TypedRABLengthRead
import Test262TypedRABLengthPrototype
import Test262TypedRABLengthSchedule

/-!
The one-shot branch checks the installed buffer object itself. This is
stronger than compareArray on two unchanged ordinary ArrayBuffers, where
both length reads return undefined and no index is compared. The legacy
prototype accessor is required only on the explicit prototypes branch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayFamily (Visits address)
open Resizable (Block)
open KeyedTable.Read (Reader Atom take word)
open IteratorResize.Read (nat)

open ForOf.Resize (constructors)
open TypedGetter (Returned)

def one (n offset w : Nat) (ex : Example) : Bool :=
  match ex.start.eval w offset none with
  | none => false
  | some start =>
    let s := Shape.mk start ex.count
    s.aligned w n && holds s w n offset none ex.test

def One (n offset : Nat) (e : Element) (ex : Example) :=
  ∃ start, ex.start.eval e.bytes offset none = some start ∧
    let s := Shape.mk start ex.count
    Created s e n ∧ Returned (s.layout e) (.live n) .buffer (.object bufferId) ∧
      Holds s e n offset none ex.test

theorem one_ok {n offset e ex} (ok : one n offset (Element.bytes e) ex = true) :
    One n offset e ex := by
  unfold one at ok
  cases eq : ex.start.eval e.bytes offset none with
  | none => rw [eq] at ok;cases ok
  | some start =>
    rw [eq] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨start,eq,created a,backing _ _ _,holds_ok b⟩

inductive All (n offset : Nat) (e : Element) : List Example → Prop
  | done : All n offset e []
  | cons : One n offset e ex → All n offset e rest → All n offset e (ex::rest)

theorem all_ok {n offset e xs} (ok : List.all xs (one n offset (Element.bytes e)) = true) :
    All n offset e xs := by
  induction xs with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (one_ok a) (ih b)

def series (n : Nat) (early : List Example) (offset : Nat) (late : List Example) (w : Nat) :=
  early.all (one n 0 w) && late.all (one n offset w)

def runPlan (n max : Nat) : Plan → Bool
  | .fixed start span first rs => cycle ⟨start,some span⟩ n max first rs
  | .tracking start first rs => cycle ⟨start,none⟩ n max first rs
  | .views early offset late => every (series n early offset late)
  | .prototypes size count => every (fun w => pair w n size count)

def Run (n max : Nat) : Plan → Prop
  | .fixed start span first rs => Cycle ⟨start,some span⟩ n max first rs
  | .tracking start first rs => Cycle ⟨start,none⟩ n max first rs
  | .views early offset late => ∀ enabled,
    Visits (fun e => TypedGetter.Width e ∧ All n 0 e early ∧ All n offset e late)
      (constructors enabled)
  | .prototypes size count => ∀ enabled,
    Visits (fun e => Prototype e n size count) (constructors enabled)

def verify (p : Program) : Bool :=
  decide (p.initial ≤ p.maximum) && decide (p.maximum ≤ 4096) &&
    runPlan p.initial p.maximum p.plan

structure Passed (p : Program) : Prop where
  allocated : p.initial ≤ p.maximum
  bounded : p.maximum ≤ 4096
  executed : Run p.initial p.maximum p.plan

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨b,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨n,m⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨of_decide_eq_true n,of_decide_eq_true m,?_⟩
  cases eq : p.plan <;> rw [eq,runPlan] at r
  · exact cycle_ok r
  · exact cycle_ok r
  · intro enabled
    refine TypedArrayFamily.visits_iff.mpr ?_
    intro e _
    obtain ⟨early,late⟩ := Bool.and_eq_true_iff.mp (each r e)
    exact ⟨TypedGetter.width e,all_ok early,all_ok late⟩
  · intro enabled
    refine TypedArrayFamily.visits_iff.mpr ?_
    intro e _
    exact prototype (each r e)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABLength
