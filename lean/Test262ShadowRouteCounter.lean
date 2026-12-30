import Test262ShadowRouteBridge

/-!
A saved function crosses three or five wrappers. Resolving it again makes
another identity. Both calls reach the same underlying lexical counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowRoute
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

def zero := ShadowEffects.asNum 0
def one := ShadowEffects.asNum 1
def two := ShadowEffects.asNum 2
def counter : F := .wrapped 0 1 (.closure 1 0 .bump)
def begin : W := ⟨2,⟨zero,zero,.undef,none⟩⟩

theorem started :
    evaluate 0 1 (outer zero) (.create .bump) = some (.normal (.fn counter),begin) ∧
    evaluate 0 1 begin (.create .bridge) = some (.normal (.fn bridge),begin.fresh.fresh) :=
  ⟨rfl,rfl⟩

def setup (nested : Bool) := if nested then begin.fresh.fresh else begin

def installer (nested : Bool) : F :=
  if nested then .wrapped 0 6 (.wrapped 1 5 (.closure 2 4 .store))
  else .wrapped 0 3 (.closure 2 2 .store)

def installed (nested : Bool) : W := ⟨if nested then 7 else 4,⟨zero,zero,zero,none⟩⟩

def stored (nested : Bool) : F :=
  if nested then .wrapped 2 8 (.wrapped 1 7 counter) else .wrapped 2 4 counter

def sentBack (nested : Bool) : F :=
  if nested then .wrapped 0 10 (.wrapped 1 9 (stored true)) else .wrapped 0 5 (stored false)

def lookedUp (nested : Bool) : F :=
  if nested then .wrapped 0 12 (.wrapped 1 11 (stored true)) else .wrapped 0 6 (stored false)

def saved (nested : Bool) : W :=
  ⟨if nested then 11 else 6,⟨zero,zero,zero,some (stored nested)⟩⟩

def current (nested : Bool) (d : Datum) : W :=
  ⟨if nested then 13 else 7,⟨zero,d,zero,some (stored nested)⟩⟩

def Identities (b : Bool) :=
  (sentBack b).id ≠ counter.id ∧ (lookedUp b).id ≠ counter.id ∧
    (lookedUp b).id ≠ (sentBack b).id

theorem identities (b : Bool) : Identities b := by
  cases b <;> unfold Identities <;> decide

structure Route (b : Bool) (d : Decode) : Prop where
  installedOk : via b (setup b) (.create .store) = some (.normal (.fn (installer b)),installed b)
  assigned : Applies (run d) 3 (installed b) (installer b) .undef [.fn counter]
    (.normal (.fn (sentBack b)),saved b)
  retrieved : via b (saved b) .load = some (.normal (.fn (lookedUp b)),current b zero)
  separated : Identities b
  before : evaluate 0 1 (current b zero) .read = some (.normal (.data zero),current b zero)
  callOne : Applies (run d) 6 (current b zero) (lookedUp b) .undef []
    (.normal (.data one),current b one)
  afterOne : evaluate 0 1 (current b one) .read = some (.normal (.data one),current b one)
  callTwo : Applies (run d) 6 (current b one) (sentBack b) .undef []
    (.normal (.data two),current b two)
  afterTwo : evaluate 0 1 (current b two) .read = some (.normal (.data two),current b two)
  bait : via b (current b two) .read = some (.normal (.data zero),current b two)
  outer : (current b two).state.outer = zero
  firstExact : ShadowEffects.Correct .plus zero one one
  secondExact : ShadowEffects.Correct .plus one one two

theorem routed_calls (b : Bool) (d : Decode) : Route b d := by
  cases b <;> exact
    ⟨rfl,invoke_iff.mp rfl,rfl,identities _,rfl,invoke_iff.mp rfl,rfl,invoke_iff.mp rfl,
      rfl,rfl,rfl,ShadowEffects.exact_result rfl,ShadowEffects.exact_result rfl⟩

end JsProof.Test262.ShadowRoute
