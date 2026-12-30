import Test262RegExpDuckApply
import Test262RegExpInstanceStorage
import Test262RegExpItemsRun
import ObjectCreate

/-! Only own matcher slots confer a RegExp brand. The method and
constructor references used by the script still require ordinary reads. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)

def createId := RegExpItems.initial.nodes.length
def applyId := createId + 1
def errorId := createId + 2

def initial : World :=
  let h := RegExpItems.initial.setNode builtinExec (proto functionPrototype)
  let add (h : World) i k v := h.setNode i (((h.node i).getD {}).put k (BoxedBrand.link v))
  let t := add (add h RegExpItems.objId (key "create") createId) functionPrototype (key "apply") applyId
  let u := add (add t functionPrototype (key "call") RegExpIterator.callId) globalId (key "TypeError") errorId
  let f := proto functionPrototype
  {u with nodes := u.nodes ++ [f,f,f]}

def execAt (i : ObjectId) : Lookup := ⟨i,RegExpExec.execKey,.object builtinExec⟩
def applyPath : Lookup := ⟨builtinExec,key "apply",.object applyId⟩
def typeError : Lookup := ⟨globalId,key "TypeError",.object errorId⟩
def header := RegExpDuck.basePaths ++ [execAt StringFlags.prototype]
def callPaths := [typeError, (⟨builtinExec,key "call",.object RegExpIterator.callId⟩ : Lookup)]
def createPaths : List Lookup :=
  [⟨globalId,key "Object",.object RegExpItems.objId⟩,⟨RegExpItems.objId,key "create",.object createId⟩]

theorem installed : Resolved initial header ∧ Resolved initial callPaths ∧
    Resolved initial createPaths ∧ applyPath.Read initial ∧ Resolved initial RegExpItems.brandPath :=
  ⟨resolved rfl,resolved rfl,resolved rfl,Lookup.read rfl,resolved rfl⟩

end JsProof.Test262.RegExpExecOrder
