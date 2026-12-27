import Test262ArgumentEscapeSyntax
import Test262ClassReturnConstruct

/-! §10.2.2, ordinary base construction after the call. Only an object
result displaces the allocated receiver. Both branches and abrupt exits
retain the post-call store. Compare the separate derived-class rule. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

def selectObject (receiver : ObjectId) : V → V
  | .object i => .object i
  | _ => .object receiver

def finishBase (receiver : ObjectId) (out : Outcome State V) : Outcome State V :=
  out.map (selectObject receiver)

theorem store_preserved (r : ObjectId) (out : Outcome State V) : (finishBase r out).2 = out.2 := rfl

theorem object_result (r i : ObjectId) (h : Store) :
    finishBase r (.normal (.object i),h) = (.normal (.object i),h) ∧
    Classes.Derived.finish (some r) (.returned (.object i)) = .object i := ⟨rfl,rfl⟩

theorem default_receiver (r : ObjectId) (h : Store) (x : V) (other : ∀ i, x ≠ .object i) :
    finishBase r (.normal x,h) = (.normal (.object r),h) := by
  cases x with
  | object i => exact False.elim (other i rfl)
  | _ => rfl

theorem null_results (r : ObjectId) (h : Store) :
    finishBase r (.normal (.primitive .null),h) = (.normal (.object r),h) ∧
    Classes.Derived.finish (some r) (.returned (.primitive .null)) = .exception .primitive := ⟨rfl,rfl⟩

theorem abrupt (r : ObjectId) (h : Store) (v : V) :
    finishBase r (.typeError,h) = (.typeError,h) ∧
    finishBase r (.throwValue v,h) = (.throwValue v,h) := ⟨rfl,rfl⟩

end JsProof.Test262.ArgumentEscape
