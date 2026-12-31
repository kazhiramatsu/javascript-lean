import Test262SmTypedBridgeCompare
import Test262TypedArrayIndexRealmName
import ObjectFunctionDispatch

/-!
Look up Function.prototype.call on the local sort built-in and forward the receiver of the other realm. Realm-qualified references keep two identical local slot numbers distinct. No species allocation occurs on this path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedBridge
open Objects
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open SmTypedInput (prepare Prepared layout width)
open TypedSort (Filled Reordered Completes Opens snap)
open TypedArrays.Order (order InOrder Query Allowed)
open TypedColumn (Built witness)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedWith (Image fetches)

open GeneratorMeta (fn hidden)
open TypedArrayIndexRealm (Identity)
open TypedSort (method)
open TypedArrays.Order (Access compareAll)

def owner := Identity.mk .other targetId
def expected := Identity.mk .caller targetId
def methodId := TypedSort.method.id
def callSite : Heap Unit :=
  ⟨[{},fn 0 "" 0 [hidden "call" (.object 2) true],fn 1 "call" 1] ++
    List.replicate (methodId-3) ({} : Objects.Object) ++ [fn 1 "sort" 1],()⟩

def callable (h : Heap Unit) (i : Nat) :=
  ({} : TypedArrayBrands.Store).callable (.object i) && (h.node i).isSome

def Preserved := ∀ invoke read,
  FunctionDispatch.run callable read invoke callSite (.object owner.id) (.call [])
    (.object methodId) = invoke callSite methodId target []

structure Entered (xs : Column) : Prop where
  ctor : TypedArrayIndexRealm.Bound .int32
  distinct : owner ≠ expected
  ordinary : ∀ call, Get call callSite methodId (key "call") (.object methodId) 2
    (.normal (.object 2),callSite)
  transfer : Preserved
  actual : Opens .omitted (layout .int32 xs) (width .int32 xs)
  origin : ∀ le h, built xs le h →
    (w xs).id = owner.id ∧ (w xs).view.buffer = TypedArrayStates.bufferId

theorem entered (ok : Exact xs) : Entered xs := by
  have fit := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp ok.2.sizes).1 .passthrough
  refine ⟨TypedArrayIndexRealm.bound _,(fun neq => by cases neq),
    ?_,fun _ _ => rfl,TypedSort.opens _ fit,fun _ _ _ => ⟨rfl,rfl⟩⟩
  intro cb
  exact Objects.get_iff.mpr rfl

theorem any_schedule {xs ys le s t u} (ok : Matched xs ys le s t u)
    {qs : List Query} (admitted : Allowed xs qs) :
    ∃ answers, ∀ (S : Type) (f : Access S) (seed : S),
      compareAll k f seed qs = some (answers,seed) :=
  TypedArrays.Order.schedule ok.self.identity.2.permutation admitted

end JsProof.Test262.SmTypedBridge
