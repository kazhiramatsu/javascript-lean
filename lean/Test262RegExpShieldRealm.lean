import ObjectRegExpShield
import Test262RegExpNameReplace

/-! The intrinsic handles used before deletion and in each replacement
are distinct. The projected realm includes the array iterator, String
methods, Function.prototype.apply and the defineProperty entry point.
No test-specific value is used to initialize a property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpShield
open Objects
open StringScripts (World proto)
open RegExpIterator (globalId symbolId functionPrototype)
open RegExpMatch (Lookup Resolved resolved)
open PrimitiveHome (key)
open BoxedBrand (link)

inductive Target where
  | concat | push | iterator | apply | charAt | charCodeAt | indexOf | slice | substring
  deriving Lean.ToExpr, DecidableEq, Repr

def base := RegExpNameReplace.initial
def arrayCtor := base.nodes.length
def stringCtor := arrayCtor+1
def functionCtor := arrayCtor+2
def objectCtor := arrayCtor+3
def defineFn := arrayCtor+4
def method (n : Nat) := arrayCtor+5+n

def Target.slot : Target → ObjectId
  | .concat => method 0 | .push => method 1 | .iterator => RegExpDot.valuesId
  | .apply => method 2 | .charAt => method 3 | .charCodeAt => method 4
  | .indexOf => method 5 | .slice => method 6 | .substring => method 7

def Target.property : Target → Key
  | .concat => key "concat" | .push => key "push" | .apply => key "apply"
  | .iterator => IteratorObjects.iteratorKey
  | .charAt => key "charAt" | .charCodeAt => key "charCodeAt" | .indexOf => key "indexOf"
  | .slice => key "slice" | .substring => key "substring"

def Target.receiver : Target → ObjectId
  | .concat | .push | .iterator => 1
  | .apply => functionPrototype
  | _ => 13

def owner (name : String) (ctor origin : ObjectId) : List Lookup :=
  [⟨globalId,key name,.object ctor⟩,⟨ctor,key "prototype",.object origin⟩]

def arrayOwner := owner "Array" arrayCtor 1
def definePath : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,⟨objectCtor,key "defineProperty",.object defineFn⟩] ++
    arrayOwner

def Target.path : Target → List Lookup
  | .concat | .push => arrayOwner
  | .iterator => arrayOwner ++ RegExpMatch.symbol "iterator" Symbols.Constant.iterator.id
  | .apply => owner "Function" functionCtor functionPrototype
  | _ => owner "String" stringCtor 13

def ctor (i : ObjectId) := proto functionPrototype [(key "prototype",.data (.object i) false false false)]

def putMethod (o : Object) (x : Target) := o.put x.property (link x.slot)

def initial : World :=
  let root := (base.node globalId).getD {}
  let global := (((root.put (key "Array") (link arrayCtor)).put (key "String")
    (link stringCtor)).put (key "Function") (link functionCtor)).put (key "Object") (link objectCtor)
  let symbols := ((base.node symbolId).getD {}).put (key "iterator")
    (.data (.symbol Symbols.Constant.iterator.id) false false false)
  let arr := putMethod (putMethod ((base.node 1).getD {}) .concat) .push
  let funs := putMethod ((base.node functionPrototype).getD {}) .apply
  let str := [.charAt,.charCodeAt,.indexOf,.slice,.substring].foldl putMethod
    ((base.node 13).getD {})
  let h := (((base.setNode globalId global).setNode symbolId symbols).setNode 1 arr).setNode 13 str
  let t := h.setNode functionPrototype funs
  let obj := (ctor 0).put (key "defineProperty") (link defineFn)
  {t with nodes := t.nodes ++ [ctor 1,ctor 13,ctor functionPrototype,obj] ++
    List.replicate 9 (proto functionPrototype)}

theorem linked : Resolved initial definePath ∧
    Resolved initial (RegExpNameReplace.path StringFlags.prototype) ∧
    RegExpTemplate.baseRef.Read initial := ⟨resolved rfl,resolved rfl,Lookup.read rfl⟩

theorem member (x : Target) :
    Resolved initial x.path ∧
      (initial.node x.receiver).bind (fun o => o.own x.property) = some (link x.slot) ∧
      initial.node x.slot = some (proto functionPrototype) := by
  cases x <;> exact ⟨resolved rfl,rfl,rfl⟩

end JsProof.Test262.RegExpShield
