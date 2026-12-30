import ObjectGlobalFunction
import ObjectArrayInstallAccessor
import Test262DescriptorMirrorFields
import Test262RegExpCursorStore
import Test262RegExpStrictReset

/-! A fresh realm with Array.prototype as the real parent of match arrays.
The two function declarations are installed before the var initializers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpArrayWatcher
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (flagValue number declare declared)
open RegExpStrictReset (Method protocol objectId fetch FoundHook fetched)
open RegExpExecArguments (read Saw saw)

structure Names where
  flag : String
  setter : String
  getter : String
  answer : String
  desc : String
  deriving Lean.ToExpr

structure Setup where
  names : Names
  start : Bool
  afterSet : Bool
  returned : Text
  index : Nat
  deriving Lean.ToExpr

structure Row where
  index : Nat
  letter : Text
  deriving Lean.ToExpr

structure Program where
  setup : Setup
  first : Bool
  subject : Text
  second : Bool
  size : Nat
  rows : List Row
  enumerable : Bool
  configurable : Bool
  inherited : Text
  last : Bool
  deriving Lean.ToExpr

def arrayId := RegExpStrictReset.initial.nodes.length
def descriptorId := arrayId + 1
def setterId := arrayId + 2
def getterId := arrayId + 3

def initial : World :=
  let h := RegExpStrictReset.initial
  let g := ((h.node globalId).getD {}).put (key "Array") (BoxedBrand.link arrayId)
  let obj := ((h.node objectId).getD {}).put (key "getOwnPropertyDescriptor") (BoxedBrand.link descriptorId)
  let ctor := proto functionPrototype [(key "prototype",.data (.object 1) false false false)]
  let fn := proto functionPrototype
  let t := (h.setNode globalId g).setNode objectId obj
  {t with nodes := t.nodes ++ [ctor,fn,fn,fn]}

def arrayPath : List Lookup :=
  [⟨globalId,key "Array",.object arrayId⟩,⟨arrayId,key "prototype",.object 1⟩]

def descriptorPath : List Lookup :=
  [⟨globalId,key "Object",.object objectId⟩,
   ⟨objectId,key "getOwnPropertyDescriptor",.object descriptorId⟩] ++ arrayPath

theorem intrinsic : Resolved initial (RegExpStrictReset.paths ++ arrayPath) ∧
    Resolved initial descriptorPath ∧ initial.node 1 = RegExpTemplate.initial.node 1 ∧
    getterId ≠ setterId :=
  ⟨resolved rfl,resolved rfl,rfl,by decide⟩

def Names.vars (n : Names) := [n.flag,n.answer,n.desc]

def start (p : Setup) : Option World := do
  let h ← GlobalVar.bindFunction globalId initial (key p.names.setter) setterId
  let t ← GlobalVar.bindFunction globalId h (key p.names.getter) getterId
  let u ← declare t p.names.vars
  place u p.names.flag (flagValue p.start)

def Started (p : Setup) (out : World) :=
  ∃ h t u,
    GlobalVar.FunctionBound globalId StringScripts.getter initial (key p.names.setter) setterId h ∧
    GlobalVar.FunctionBound globalId StringScripts.getter h (key p.names.getter) getterId t ∧
    (∀ strict, RegExpCursorStore.Declared strict t p.names.vars u) ∧
    Placed u p.names.flag (flagValue p.start) out

theorem started (ok : start p = some out) : Started p out := by
  unfold start at ok
  obtain ⟨h,a,t⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,b,t⟩ := Assign.bind_some_iff.mp t
  obtain ⟨u,c,d⟩ := Assign.bind_some_iff.mp t
  exact ⟨h,v,u,GlobalVar.functionBound _ a,GlobalVar.functionBound _ b,declared c,placed d⟩

end JsProof.Test262.RegExpArrayWatcher
