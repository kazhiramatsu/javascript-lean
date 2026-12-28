import Test262RegExpPatternReplaceCall
import Test262RegExpSweepBindings
import Test262GlobalNames

/-! The optional pair of Script names occupies distinct writable
cells. Writing the expected value preserves the previously recorded
replacement result. Both Script goals see the two same strings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpPatternReplace
open Objects
open PrimitiveHome (key)
open RegExpTemplate (initial text)
open RegExpIterator (globalId)
open RegExpSweep (declare Declared declared Read Written vacant vacant_bound)
open Values (Text)
open TopLevel (Env)

def start : Env := ⟨(initial.node globalId).getD {},[]⟩

theorem origin : initial.node globalId = some start.target := rfl

abbrev Bindings := Option (String × String)

def fresh : Bindings → Bool
  | none => true
  | some (x,y) =>
    match declare [key x,key y] start with
    | none => false
    | some e => decide (key x ≠ key y) && vacant e (key x) && vacant e (key y)

inductive Observed (actual expected : Text) : Bindings → Prop where
  | direct : Observed actual expected none
  | cells : Declared [key x,key y] start e →
      Written e (key x) (text actual) u →
      Written u (key y) (text expected) t →
      Read t (key x) (text actual) →
      Read t (key y) (text expected) → Observed actual expected (some (x,y))

theorem observed (ok : fresh b = true) (a s : Text) : Observed a s b := by
  cases b with
  | none => exact .direct
  | some pair =>
    obtain ⟨x,y⟩ := pair
    rw [fresh] at ok
    split at ok
    next => cases ok
    next e made =>
      obtain ⟨ok,second⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨apart,first⟩ := Bool.and_eq_true_iff.mp ok
      have ne := of_decide_eq_true apart
      obtain ⟨wa,old⟩ := (vacant_bound first).write (text a)
      obtain ⟨wb,result⟩ := ((vacant_bound second).keep (Ne.symm ne) (text a)).write (text s)
      exact .cells (declared made) wa wb (old.keep ne _).read result.read

end JsProof.Test262.RegExpPatternReplace
