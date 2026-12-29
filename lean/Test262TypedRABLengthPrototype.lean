import Test262TypedRABLengthGetter
import ObjectLineage

/-!
ECMA-262 (2025) §20.1.3.8.1 is normative optional. Only the paired
prototype test uses the installed __proto__ accessor. The unmodified
constructor and the three helper subclasses have different inheritance
chains, but neither chain depends on whether the buffer is resizable.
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

open TypedArrays.Region (Constructed)
open Prototypes (legacyKey)

-- Project the two buffers to 0 and 1, their distinct typed receivers to
-- 2 and 3, the subclass and intrinsic prototypes to 4 and 5, the shared
-- prototype to 6, Object.prototype to 7 and the legacy methods to 8,9.
def parent (derived : Bool) : ObjectId := if derived then 4 else 5

def heap (derived : Bool) : Heap Unit :=
  let receiver : Object := {prototype:=some (parent derived)}
  ⟨[{},{},receiver,receiver,{prototype:=some 5},{prototype:=some 6},
    {prototype:=some 7},{properties:=[(legacyKey,.accessor (some 8) (some 9) false true)]},
    {},{}],()⟩

def accessor : Calls Unit
  | 8,.object i,[],h => (Lineage.direct h i).getD (.typeError,h)
  | _,_,_,h => (.typeError,h)

def Prototype (e : Element) (n size count : Nat) :=
  let s := Shape.mk 0 (some count)
  Constructed (s.input e n false 0) 2 ()
    (.ok ⟨2,⟨e,0,0,some count⟩,.live n⟩,()) ∧
  Constructed (s.input e size true 1) 3 ()
    (.ok ⟨3,⟨e,1,0,some count⟩,.live size⟩,()) ∧
  ∀ derived, let h := heap derived
    Get accessor h 3 legacyKey (.object 3) 5 (.normal (.object (parent derived)),h) ∧
    Get accessor h 2 legacyKey (.object 2) 5 (.normal (.object (parent derived)),h)

def pair (w n size count : Nat) : Bool :=
  let s := Shape.mk 0 (some count)
  s.aligned w n && s.aligned w size

theorem prototype {e : Element} {n size count} (ok : pair e.bytes n size count = true) :
    Prototype e n size count := by
  obtain ⟨rab,ab⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨explicit rfl rab false 0 2,explicit rfl ab true 1 3,?_⟩
  intro derived
  cases derived <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩
end JsProof.Test262.TypedRABLength
