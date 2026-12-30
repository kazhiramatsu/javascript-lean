import ObjectDefineProperty
import ObjectIntlResolveOrder
import ObjectArrayDescriptor
import ObjectHasInstance
import Test262SymbolData
import Test262Reflexivity
import Test262GeneratorMetaRealm

/-!
Install the Symbol prototype getters through real DefineProperty
and ordinary assignment. Replacing the previously assigned length
retains its attributes. A newly defined index instead gets defaults.
Use the SymbolData model and the original well-known prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Box
open SymbolPrototype (Slots World protoId Member)
open Assign (lengthKey indexKey)
open GeneratorMeta (fn)

def root : Object := {prototype:=some 3}
def symbolCtor := 8
def serviceCtor := 34
def serviceProto := 35
def listId := 32
def optionsId := 36
def valueId := 38
def boxedId := 39
def symbolId : SymbolId := 13
def primitive : V := .symbol symbolId
def boxed : V := .object boxedId
def hookKey := Key.symbol Symbols.Constant.hasInstance.id
def base := root.put hookKey (.data (.object 37) false false false)
def record (i : ObjectId) := root.put (key "get") (.fresh (.object i))
def array := Arrays.build (some 33) 0 []
def lang := root.put (key "type") (.fresh (str "language"))
def empty : World :=
  let h := SymbolPrototype.initial.setNode 4 base
  ⟨h.nodes ++ [fn 4 "get" 0,fn 4 "get" 0,record 28,record 29,array,Arrays.build (some 3) 0 [],
    fn 4 "DisplayNames" 2 [GeneratorMeta.link serviceProto false],root,lang,
    fn 4 "[Symbol.hasInstance]" 1],[]⟩

def reject : Calls Slots := fun _ _ _ h => (.typeError,h)
def hooks : Properties.Hooks Slots := ⟨reject,fun _ i => decide (i = 28 ∨ i = 29)⟩
def first := SymbolPrototype.prototype.put lengthKey (.fresh (num 1))
def getterLength := Descriptor.accessor (some 28) none true true
def getterIndex := Descriptor.accessor (some 29) none false false
def second := first.put lengthKey getterLength
def last := second.put (indexKey 0) getterIndex
def changed := empty.setNode protoId first
def redefined := changed.setNode protoId second
def ready := redefined.setNode protoId last
def service := (ready.allocate (ConstructorRealm.instanceObject serviceProto)).2
def props : ConstructorRealm.Ops Slots := ⟨reject,fun _ => none,1⟩
def fallback : ConstructorRealm.Default := fun _ => serviceProto
def wrapper : World := ⟨service.nodes ++ [SymbolPrototype.wrapper],[(boxedId,symbolId)]⟩

def member : HasInstance.Ops Slots where
  callable _ i := decide (i = symbolCtor)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get reject h i ConstructorRealm.protoKey (.object i) 1
  walk := HasInstance.ordinaryWalk

structure Installed : Prop where
  prototype : Get reject empty symbolCtor ConstructorRealm.protoKey (.object symbolCtor) 1
    (.normal (.object protoId),empty)
  assigned : Set reject empty protoId lengthKey (num 1) (.object protoId) 2 (.normal true,changed)
  replace : Properties.defineProperty .object hooks changed protoId (.object protoId)
    lengthKey (.object 30) = some (.normal (.object protoId),redefined)
  define : Properties.defineProperty .object hooks redefined protoId (.object protoId)
    (indexKey 0) (.object 31) = some (.normal (.object protoId),ready)
  firstKey : last.own lengthKey = some getterLength
  secondKey : last.own (indexKey 0) = some getterIndex
  constructed : Intl.instanceAt props fallback serviceCtor ready = some (.normal valueId,service)
  created : Boxing.Executes SymbolPrototype.realm service .call primitive
    ⟨.normal boxedId,wrapper,[.box primitive (.normal boxedId)]⟩
  distinct : primitive ≠ boxed
  unboxed : SymbolPrototype.ThisSymbolValue wrapper boxed symbolId
  instanceof : HasInstance.ResultOf member wrapper (.object symbolCtor) boxed (.normal true,wrapper)
  hook : Get reject wrapper symbolCtor hookKey (.object symbolCtor) 2 (.normal (.object 37),wrapper)

theorem installed : Installed := by
  refine ⟨get_iff.mpr ?_,set_iff.mpr ?_,?_,?_,?_,?_,?_,Boxing.run_iff.mp ?_,by decide,
    SymbolPrototype.unbox_iff.mp ?_,HasInstance.run_iff.mp ?_,get_iff.mpr ?_⟩
  all_goals kernel_rfl

end Box
end JsProof.Test262.IntlLocaleLength
