import Test262RegExpRawUnitsRun

/-! Freshness is threaded across assertions. A grant can be given
only for the actual closed source strings found by the reader. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpRawUnits
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpSteps (ops)
open RegExpCore (AnswerId Code)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)

abbrev Program := List Row

def initial : Realm := ⟨JsProof.Test262.RegExpLine.initial,{}⟩

def walk : Realm → Program → Option Realm
  | r,[] => some r
  | r,q::qs => do walk (← step r q) qs

inductive Ran (grant : Text → Bool) : Realm → Program → Realm → Prop where
  | done : Ran grant r [] r
  | next {q : Row} : q.origin.allowed grant → Step r q t → Ran grant t qs u →
      Ran grant r (q::qs) u

def Permitted (grant : Text → Bool) (xs : Program) :=
  ∀ q ∈ xs, q.origin.allowed grant

theorem walked (ok : walk r xs = some t) (yes : Permitted grant xs) : Ran grant r xs t := by
  induction xs generalizing r with
  | nil => cases ok;exact .done
  | cons q qs ih =>
    obtain ⟨u,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (yes q (.head _)) (stepped first) (ih tail (fun x mem => yes x (.tail _ mem)))

def check (xs : Program) := (walk initial xs).isSome
def Verified (xs : Program) := ∃ t, ∀ grant, Permitted grant xs → Ran grant initial xs t

theorem verified (ok : check xs = true) : Verified xs := by
  cases hit : walk initial xs with
  | none => rw [check,hit] at ok;cases ok
  | some t => exact ⟨t,fun _ yes => walked hit yes⟩

theorem Verified.enabled (ok : Verified xs) : ∃ t, Ran (fun _ => true) initial xs t := by
  obtain ⟨t,pass⟩ := ok
  refine ⟨t,pass _ ?_⟩
  intro q _
  cases q.origin <;> first | exact True.intro | rfl

end JsProof.Test262.RegExpRawUnits
