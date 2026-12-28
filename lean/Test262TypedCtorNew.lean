import Test262TypedCtorNewCall
import Test262TypedCtorNewRead

/-!
The validated script executes every action for each selected
constructor and argument factory. Byte order and optional Float16
availability are parameters. Unfiltered calls require that the host's
factory table omit the new immutable buffer route.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

def Action.verify (via : Bool) (e : Element) : Action → Bool
  | .allocate x post => decide (x.via = via) && x.valid e && agrees e x post
  | .reject a => decide (a.via = via) && a.valid e

inductive Executed (e : Element) (f : Factory) (le : Bool) : Action → Prop where
  | created : Made x e f le mem → Holds x e f le mem post → Executed e f le (.allocate x post)
  | rejected : Rejected e f le a → Executed e f le (.reject a)

inductive Completed (e : Element) (f : Factory) (le : Bool) : List Action → Prop where
  | done : Completed e f le []
  | step : Executed e f le a → Completed e f le rest → Completed e f le (a :: rest)

inductive Factories (p : Program) (half le : Bool) : List Factory → Prop where
  | done : Factories p half le []
  | next : Visits (fun k => Completed k f le p.steps) (p.family.elements half) →
      Factories p half le fs → Factories p half le (f::fs)

def verify (p : Program) :=
  !p.steps.isEmpty && (p.family.elements true).all fun e => p.steps.all (Action.verify p.via e)

structure Passed (p : Program) : Prop where
  actions : p.steps ≠ []
  all : ∀ (flags : Features), (p.via = true → flags.immutable = false) →
    ∀ half le, Factories p half le (options p.via flags)

variable {f : Factory} {e : Element} {via : Bool} {flags : Features} {p : Program}

theorem executed {a : Action} (ok : a.verify via e = true)
    (off : via = true → flags.immutable = false)
    (selected : f ∈ options via flags) (le : Bool) : Executed e f le a := by
  cases a with
  | allocate x q =>
    rw [Action.verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,valid⟩,pass⟩ := ok
    obtain ⟨mem,built⟩ := made valid off selected le
    exact .created built (matchesPost built pass)
  | reject a =>
    rw [Action.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,valid⟩ := ok
    exact .rejected (rejected (Actual.prepared valid off selected le))

theorem completed {xs : List Action} (ok : xs.all (Action.verify via e) = true)
    (off : via = true → flags.immutable = false)
    (selected : f ∈ options via flags) (le : Bool) : Completed e f le xs := by
  induction xs with
  | nil => exact .done
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (executed ok.1 off selected le) (ih ok.2)

theorem ordered {half le : Bool} {fs : List Factory}
    (ready : ∀ f ∈ fs,
      Visits (fun k => Completed k f le p.steps) (p.family.elements half)) :
    Factories p half le fs := by
  induction fs with
  | nil => exact .done
  | cons f fs ih => exact .next (ready f (.head _)) (ih fun x h => ready x (.tail _ h))

theorem verified (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨?_,fun flags off half le => ordered ?_⟩
  · intro empty
    have nonempty := ok.1
    rw [empty] at nonempty
    cases nonempty
  · intro f selected
    apply TypedArrayFamily.visits_iff.mpr
    intro e seen
    have belongs := ((p.family.admitted e half).mp seen).1
    exact completed (ok.2 e ((p.family.admitted e true).mpr ⟨belongs,.inl rfl⟩))
      off selected le

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedCtorNew
