import Test262RegExpPointReferenceCall

set_option backward.match.sparseCases false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpPointReference
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern AnswerId)
open Objects.RegExpContext (Term)
open Objects.RegExpLink (Piece Linked link link_iff)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpSteps (ops)

abbrev Program := List Row

def run : Realm → Program → Option Realm
  | r,[] => some r
  | r,x::xs => do run (← step r x) xs

inductive Ran : Realm → Program → Realm → Prop where
  | done : Ran r [] r
  | next : Step r x t → Ran t xs u → Ran r (x::xs) u

theorem ran (ok : run r xs = some t) : Ran r xs t := by
  induction xs generalizing r with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨u,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped one) (ih rest)

def check (p : Program) := (run RegExpRawUnits.initial p).isSome
def Verified (p : Program) := ∃ t, Ran RegExpRawUnits.initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run RegExpRawUnits.initial p with
  | none => rw [check,hit] at ok;cases ok
  | some u => exact ⟨u,ran hit⟩

end JsProof.Test262.RegExpPointReference
