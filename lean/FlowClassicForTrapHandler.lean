import FlowClassicForTrapEffects
import Test262ClassicForTrapPost

/-!
A handler binds the actual exception value and retains the surviving
store. Bitwise AND evaluates both inequalities. Falsity of that result
certifies at least one matching value, while the VM records both.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForTrapComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Answer finishAt continue_iff)
open ClassicForTrap (Setup Work Slots nextCount setBody)
open ForOf (Fault Exit Scalar)
open Values (Text)
variable {c : ClassicForTrap.Code} {n : Nat} {r : ClassicFor.Final World}
open ClassicForTrap (Guard catchValue)
variable {p : ClassicForTrap.Program} {s t : World} {x : Scalar} {slots : Slots}


def inspect : Guard → Code World Bool
  | .empty => .done true
  | .notReached => .read fun s => .done s.store.reached.isNone
  | .reached val => .read fun s => .done (decide (s.store.reached = some val))
  | .count n => .read fun s =>
    .done (Harness.strict (.number (.ofNat s.store.counter)) (.number (.ofNat n)))
  | .effects a b =>
    .read fun s =>
      let left := decide (s.store.left ≠ some a)
      .read fun t =>
        let right := decide (t.store.right ≠ some b)
        if ForInEval.both left right then .done false
        else .read fun u => .done u.store.reached.isNone

theorem inspect_eq (g : Guard) (s : World) :
    effect (inspect g) s = some (g.check s.store,s) := by
  cases g with
  | effects a b =>
    rw [inspect,effect,effect,Guard.check]
    dsimp only
    cases ForInEval.both (decide (s.store.left ≠ some a)) (decide (s.store.right ≠ some b)) <;> rfl
  | _ => rfl

def capture : Exit → Code World (Scalar × Slots)
  | .raised .ordinary => .read fun s => fetch s.payload fun v => .done (v,s.store)
  | _ => .blocked "uncaught completion"

theorem capture_eq (r : ClassicFor.Final World) :
    effect (capture r.exit) r.state =
      (catchValue r).map fun caught => (caught,r.state) := by
  rw [catchValue]
  cases r.exit with
  | raised fault =>
    cases fault with
    | ordinary =>
      rw [capture,effect]
      cases r.state.payload <;> rfl
    | _ => rfl
  | _ => rfl

abbrev Report := ClassicFor.Phase × Scalar × Slots

def handler (p : ClassicForTrap.Program) (out : Answer) : Code World Report :=
  (capture out.2).bind fun thrown =>
    insist (Harness.strict thrown.1.datum p.expected.datum)
      ((inspect p.guard).bind fun passed => insist passed (.done (out.1,thrown)))

theorem handled {phase : ClassicFor.Phase} :
    Trace (handler p (r.phase,r.exit)) r.state (phase,x,slots) t ↔
      r.phase = phase ∧ catchValue r = some (x,slots) ∧
      Harness.strict x.datum p.expected.datum = true ∧ p.guard.Holds slots ∧ r.state = t := by
  have caught {x slots} (hit : catchValue r = some (x,slots)) : slots = r.state.store := by
    obtain ⟨_,e,store,payload⟩ := r
    cases e with
    | raised fault =>
      cases fault with
      | ordinary =>
        cases payload with
        | none => cases hit
        | some payload => cases hit; rfl
      | _ => cases hit
    | _ => cases hit
  rw [Trace,trace_iff,handler,sequence,capture_eq]
  cases hit : catchValue r with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.2.1⟩
  | some pair =>
    obtain ⟨v,d⟩ := pair
    obtain rfl := caught hit
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [insist]
    by_cases ok : Harness.strict v.datum p.expected.datum = true
    · rw [ite_eq_left ok,sequence,inspect_eq]
      dsimp only [Bind.bind,Option.bind]
      rw [insist]
      by_cases yes : p.guard.check r.state.store = true
      · rw [ite_eq_left yes,effect,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq,
          Option.some.injEq]
        constructor
        · rintro ⟨⟨rfl,h⟩,rfl⟩
          cases h
          exact ⟨rfl,rfl,ok,(ClassicForTrap.guards ..).mp yes,rfl⟩
        · rintro ⟨rfl,h,_,_,rfl⟩
          cases h
          exact ⟨⟨rfl,rfl⟩,rfl⟩
      · rw [ite_eq_right yes]
        constructor
        · intro bad;cases bad
        · rintro ⟨_,eq,_,good,_⟩
          cases eq
          exact False.elim (yes ((ClassicForTrap.guards ..).mpr good))
    · rw [ite_eq_right ok]
      constructor
      · intro bad;cases bad
      · rintro ⟨_,eq,good,_⟩
        cases eq
        exact False.elim (ok good)

end JsProof.Test262.ClassicForTrapComposition
