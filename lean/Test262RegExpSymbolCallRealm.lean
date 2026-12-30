import Test262RegExpFrozen
import Test262RegExpLiveCursor
import Test262RegExpSplitRealm
import Test262GeneratorMetaRealm
import ObjectRegExpSubstitution
import Test262RegExpClassCapture

/-! ECMA-262 §§18 and 22.2.6. The four intrinsic method slots are
the same function identities consulted by computed symbol calls.
Name and length are set before any script expectations are read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpSymbolCall
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)

def arity : RegExpProtocol.Kind → Nat
  | .matches | .search => 1
  | .replace | .split => 2

def title (k : RegExpProtocol.Kind) := "[Symbol." ++ k.symbol.name ++ "]"
def method (k : RegExpProtocol.Kind) := GeneratorMeta.fn functionPrototype (title k) (arity k)

def ownId := RegExpSplitRealm.initial.nodes.length
def jsonId := ownId + 1
def encodeId := jsonId + 1

def install (h : World) (k : RegExpProtocol.Kind) := h.setNode k.index (method k)

def initial : World :=
  let base := RegExpSplitRealm.initial
  let h := install (install (install (install base .matches) .replace) .search) .split
  let obj := ((h.node objId).getD {}).put (key "getOwnPropertyDescriptor") (link ownId)
  let root := ((h.node globalId).getD {}).put (key "JSON") (link jsonId)
  let h := (h.setNode objId obj).setNode globalId root
  let query := GeneratorMeta.fn functionPrototype "getOwnPropertyDescriptor" 2
  let json := proto 0 [(key "stringify",link encodeId)]
  let encode := GeneratorMeta.fn functionPrototype "stringify" 3
  {h with nodes := h.nodes ++ [query,json,encode]}

def basePath := [RegExpModifier.ctorName,RegExpModifier.proto]
def methodPath (k : RegExpProtocol.Kind) := basePath ++ k.path prototype
def descriptorPath (k : RegExpProtocol.Kind) :=
  [⟨globalId,key "Object",.object objId⟩,⟨objId,key "getOwnPropertyDescriptor",.object ownId⟩] ++
    basePath ++ k.name
def encodePath : List Lookup :=
  [⟨globalId,key "JSON",.object jsonId⟩,⟨jsonId,key "stringify",.object encodeId⟩]

structure Installed (k : RegExpProtocol.Kind) (h : World) : Prop where
  slot : ∃ o, h.node prototype = some o ∧
    o.own k.key = some (.data (.object k.index) true false true)
  function : h.node k.index = some (method k)
  entry : Resolved h (methodPath k)
  query : Resolved h (descriptorPath k)

theorem installed (k : RegExpProtocol.Kind) : Installed k initial := by
  cases k <;> exact ⟨⟨(initial.node prototype).getD {},rfl,rfl⟩,rfl,resolved rfl,resolved rfl⟩

theorem metadata (k : RegExpProtocol.Kind) :
    (method k).own (key "name") = some (.data (GeneratorMeta.str (title k)) false false true) ∧
    (method k).own Assign.lengthKey = some (.data (GeneratorMeta.num (arity k)) false false true) :=
  ⟨rfl,rfl⟩

structure Names where
  desc : String
  rx : String
  answer : String
  deriving Lean.ToExpr

def binding (n : String) (v : Objects.Value) : Lookup := ⟨globalId,key n,v⟩

def declare (x : Names) : Option World := do
  let a ← GlobalVar.introduce globalId initial (key x.desc)
  let b ← GlobalVar.introduce globalId a (key x.rx)
  GlobalVar.introduce globalId b (key x.answer)

def Declared (x : Names) (t : World) :=
  ∃ a b, ∀ strict, GlobalVar.Introduced globalId strict initial (key x.desc) a ∧
    GlobalVar.Introduced globalId strict a (key x.rx) b ∧
    GlobalVar.Introduced globalId strict b (key x.answer) t

theorem declared (ok : declare x = some t) : Declared x t := by
  obtain ⟨a,one,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,two,three⟩ := Assign.bind_some_iff.mp more
  exact ⟨a,b,fun mode => ⟨GlobalVar.introduced one mode,
    GlobalVar.introduced two mode,GlobalVar.introduced three mode⟩⟩

end JsProof.Test262.RegExpSymbolCall
