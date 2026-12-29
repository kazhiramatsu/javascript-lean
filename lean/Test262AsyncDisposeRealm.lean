import ObjectIteratorAsyncDispose
import ObjectCallbackFrames
import Test262AsyncGeneratorBrandRealm
import Test262GeneratorMetaRealm
import Test262AsyncPromise

/-!
The intrinsic is in the explicit resource management edition. Extend
the existing async-generator prototype chain, keeping the lexical
constructor, the ordinary catch object and the Promise realm distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

def root := 7
def fnProto := 6
def shared := 9
def callId := 10
def disposeFn := 11
def promiseCtor := 12
def promiseProto := 13
def returnFn := 14
def catchCtor := 15
def catchProto := 16
def rejectFn := 17
def symbols := 18
def thenFn := 19
def token := Key.symbol 14

def ordinary : Object := {prototype := some root}
def function : Object := {prototype := some fnProto}
def ref (id : Nat) := Descriptor.data (.object id) true false true
def fixed (id : Nat) := Descriptor.data (.object id) false false false
def holder := ordinary.put token (ref disposeFn)
def disposal := GeneratorMeta.fn fnProto "[Symbol.asyncDispose]" 0

def realm (draft : Bool) : Heap Unit :=
  let h := AsyncGeneratorBrand.realm
  let h := if draft then h.setNode shared holder else h
  let symbol := if draft then
    function.put (key "asyncDispose") (.data (.symbol 14) false false false) else function
  let nodes := h.nodes ++ [disposal,
    (function.put (key "prototype") (fixed promiseProto)).put (key "reject") (ref rejectFn),
    (ordinary.put (key "constructor") (ref promiseCtor)).put (key "then") (ref thenFn),function,
    (GeneratorMeta.fn fnProto "CatchError" 0).put (key "prototype") (.data (.object catchProto) true false false),
    ordinary.put (key "constructor") (ref catchCtor),function,symbol,function]
  ⟨nodes,()⟩

def noCall : Calls S := fun _ _ _ h => (.typeError,h)

def getValue (h : Heap S) (i : Nat) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get noCall h i k (.object i) h.nodes.length | none
  return v

def Found (h : Heap S) (i : Nat) (k : Key) (v : V) :=
  Get noCall h i k (.object i) h.nodes.length (.normal v,h)

private theorem unchanged {h : Heap S} {d v} {out : Outcome S V}
    (read : Objects.Read noCall h v d out) : out.2 = h := by
  cases read <;> rfl

theorem found {h : Heap S} {i k v} (yes : getValue h i k = some v) :
    Found h i k v := by
  obtain ⟨⟨out,t⟩,read,ok⟩ := unpack yes
  cases out with
  | normal =>
    cases ok
    have relation := Objects.get_iff.mpr read
    obtain ⟨chosen,walk,select⟩ := relation
    have eq : t = h := unchanged select
    subst t
    exact ⟨_,walk,select⟩
  | _ => cases ok

def locate (h : Heap S) : Option Nat := do
  let .object proto ← getValue h 0 (key "prototype") | none
  let (.normal (.object base),_) ← Lineage.direct h proto | none
  let (.normal (.object target),_) ← Lineage.direct h base | none
  return target

def symbol (h : Heap S) : Option Key := do
  let .symbol id ← getValue h symbols (key "asyncDispose") | none
  return .symbol id

def method (h : Heap S) (i : Nat) : Option Nat := do
  let .object fn ← getValue h i (← symbol h) | none
  return fn

theorem chain (draft : Bool) :
    Found (realm draft) 0 (key "prototype") (.object 8) ∧
    Lineage.direct (realm draft) 8 = some (.normal (.object 2),realm draft) ∧
    Lineage.direct (realm draft) 2 = some (.normal (.object shared),realm draft) ∧
    locate (realm draft) = some shared := by
  cases draft <;> exact ⟨found rfl,rfl,rfl,rfl⟩

theorem edition :
    symbol (realm false) = none ∧ getValue (realm false) shared token = some .undef ∧
    symbol (realm true) = some token ∧ method (realm true) shared = some disposeFn ∧
    method (realm false) shared = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem borrowed : Found (realm true) disposeFn (key "call") (.object callId) := found rfl

end JsProof.Test262.AsyncDispose
