import Test262TypedRABBatchGate
import Test262TypedSortResizeSyntax

/-!
Method lookup, callable comparator gate and fresh typed-array witness.
The prototype projection does not change on buffer resize. A length
of zero is observable and must not be treated as an exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open Resizable (Block)
open TypedArrayFamily (projection address inherited)
open TypedArrayStates (Layout callbackId)
open TypedArrayBrands (Entry resolve)

def method : Entry := ⟨26,.prototype,"sort",1,.comparator⟩

def args : Order → List V
  | .standard => []
  | .oddFirst => [.object callbackId]

def Order.enabled (c : Context) : Order → Bool
  | .standard => true
  | .oddFirst => c.custom

def Selected (e : Element) (r : Region) (b : Block) (how : Order) :=
  let h := projection e .prototype (.named "sort")
  let k := TypedArrayProperties.propertyKey (.named "sort")
  let state := Layout.store ⟨e,r.offset*e.bytes,r.count⟩ (.live b.size)
  resolve .prototype "sort" = some method ∧ method.route = .comparator ∧
    TypedArrayBrands.comparatorOK state (args how) = true ∧
    ∀ fn : Calls Unit, Get fn h (address .prototype e) k (.object owner) 2
      (.normal (.object method.id),h)

theorem selected (e : Element) (r : Region) (b : Block) (how : Order) :
    Selected e r b how := by
  have yes : resolve .prototype "sort" = some method := rfl
  obtain ⟨missing,descriptor⟩ := TypedArrayStates.method_link yes
  exact ⟨yes,rfl,by cases how <;> rfl,fun _ => ⟨_,inherited missing descriptor e,.data⟩⟩
end JsProof.Test262.TypedSortResize
