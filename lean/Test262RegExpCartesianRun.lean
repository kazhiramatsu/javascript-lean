import Test262RegExpCartesianDispatch

/-! A success requires all active loops to have consumed their done
results. The step limit bounds accepted programs and cannot turn a
partial execution into a proof. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpCartesian
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number)
open Iteration

def limit := 256

def start (p : Program) (h : World) : StateAt := ⟨h,0,[.enter p.axes]⟩

def check (p : Program) : Bool :=
  match prepare p with
  | none => false
  | some (i,h) => walk (action p i) limit (start p h)

def Verified (p : Program) := ∃ i h t n, Prepared p i h ∧ Ran (Action p i) (start p h) t n

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ready : prepare p with
  | none => rw [ready] at ok;cases ok
  | some pair =>
    obtain ⟨i,h⟩ := pair
    rw [ready] at ok
    obtain ⟨t,n,success⟩ := ran (body := action p i) (P := Action p i) acted ok
    exact ⟨i,h,t,n,prepared ready,success⟩

end JsProof.Test262.RegExpCartesian
