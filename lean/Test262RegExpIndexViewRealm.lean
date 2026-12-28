import ObjectRegExpRangeList
import Test262RegExpHierarchyRealm
import Test262OwnCheckRules

/-! Add the actual Object.getPrototypeOf, Array.isArray and
Object.prototype.hasOwnProperty paths to the existing RegExp realm.
The prototype of every newly materialized Array is the same intrinsic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpIndexView
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpMatch (Lookup)
open RegExpIterator (functionPrototype globalId)
open RegExpSource (objectCtor)
open RegExpOperand (arrayCtor)
open PrimitiveHome (key)
open RegExpSteps (ops)

def base := RegExpHierarchy.initial.heap
def getProto := base.nodes.length
def isArray := getProto + 1
def hasOwn := getProto + 2

def initial : World :=
  let global := ((base.node globalId).getD {}).put (key "undefined") (.data .undef false false false)
  let root := ((base.node 0).getD {}).put (key "hasOwnProperty") (BoxedBrand.link hasOwn)
  let obj := ((base.node objectCtor).getD {}).put (key "getPrototypeOf") (BoxedBrand.link getProto)
  let arr := ((base.node arrayCtor).getD {}).put (key "isArray") (BoxedBrand.link isArray)
  let h := (((base.setNode globalId global).setNode 0 root).setNode objectCtor obj).setNode arrayCtor arr
  let method := proto functionPrototype
  {h with nodes := h.nodes ++ [method,method,method]}

def arrayName : Lookup := ⟨globalId,key "Array",.object arrayCtor⟩
def protoPath : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,
   ⟨objectCtor,key "getPrototypeOf",.object getProto⟩,arrayName,
   ⟨arrayCtor,key "prototype",.object ops.arrayPrototype⟩]
def arrayPath : List Lookup :=
  [arrayName,⟨arrayCtor,key "isArray",.object isArray⟩]
def absentName : Lookup := ⟨globalId,key "undefined",.undef⟩
def ownName (i : ObjectId) : Lookup := ⟨i,key "hasOwnProperty",.object hasOwn⟩

structure Input where
  pattern : RegExpCore.Pattern
  captures : Nat
  indexed : Bool
  subject : Text
  deriving Repr, Lean.ToExpr

def Input.code (x : Input) : RegExpCore.Code := ⟨x.pattern,x.captures,false,false,false⟩
def Input.literal (x : Input) : RegExpSyntax.Literal :=
  ⟨x.code,if x.indexed then [100] else []⟩

def created (x : Input) := RegExpCursor.create x.literal initial
def entry (x : Input) := (created x).1
def start (x : Input) := (created x).2

theorem installed (x : Input) :
    RegExpMatch.Resolved initial protoPath ∧ RegExpMatch.Resolved initial arrayPath ∧
    absentName.Read initial ∧ initial.node (entry x).id = none ∧
    (start x).node (entry x).id = some StringFlags.literal ∧
    (RegExpCursor.Method.exec.lookup (entry x).id).Read (start x) := by
  have fresh := RegExpCursor.allocated x.literal initial
  exact ⟨RegExpMatch.resolved rfl,RegExpMatch.resolved rfl,Lookup.read rfl,
    fresh.1,fresh.2.1,Lookup.read rfl⟩

end JsProof.Test262.RegExpIndexView
