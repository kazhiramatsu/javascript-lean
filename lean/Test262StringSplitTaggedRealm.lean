import Test262StringSplitOrder
import Test262StringPatternSyntax
import ObjectTag

/-! ECMA-262 §§20.1.3.6 and 21.3.1.9. Object.prototype.toString
reads @@toStringTag on its receiver. The fresh Math namespace is
ordinary and extensible. A literal with an own method uses that
method instead of the inherited intrinsic. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitTagged
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open StringSplitOrder (Methods Loaded loaded load)
open RegExpMatch (Lookup)
open BoxedBrand (link)

def substring := StringCalls.Method.position (.span .substring)
def mathId := StringSplit.initial.nodes.length+1
def roots := mathId+1
def mathObject := proto 0
  [(Tagging.tagKey,.data (.primitive (.text (Tagging.ascii "Math"))) false false true)]
def initial : World :=
  let h := StringSplit.initial
  let o := (h.node 13).getD {}
  let t := h.setNode 13 (o.put substring.key (link substring.id))
  {t with nodes := t.nodes ++ [{},mathObject,
    proto 0 [(key "Math",link mathId),(key "Array",link 24)]]}

def builtinMath : Lookup := ⟨roots,key "Math",.object mathId⟩
def builtinArray : Lookup := ⟨roots,key "Array",arrayFn⟩

def tags : Tagging.Operations State where
  realm := StringEdition.boxing
  brands := {array := fun _ _ => false,proxy := fun _ _ => .ordinary}
  slots := fun _ _ => {}
  get := fun h i k r => Objects.get getter h i k r 3

theorem original :
    Tagging.tagKey = Key.symbol Symbols.Constant.toStringTag.id ∧
    builtinMath.Read initial ∧ builtinArray.Read initial ∧
    Tagging.Describes tags initial (.object mathId)
      (.normal (Tagging.surround (Tagging.ascii "Math")),initial) :=
  ⟨rfl,Lookup.read rfl,Lookup.read rfl,Tagging.sound rfl⟩

def call (fs : Methods) (h : World) (f v : Objects.Value) (xs : List Objects.Value) :=
  if f = Objects.Value.object 3 then Tagging.run tags h v else StringSplitOrder.call fs h f v xs

def ops (fs : Methods) : Strings.Ops State :=
  {StringSplitOrder.ops fs with conversion.call := call fs}

theorem inherited (ok : (ops fs).conversion.call h (.object 3) v xs = some out) :
    Tagging.Describes tags h v out := Tagging.sound ok

inductive Input where
  | math
  | method (s : Text)
  deriving Lean.ToExpr

def literal (s : Text) :=
  StringSplitOrder.Source.object [(Conversion.toStringKey,.give (.text s))]

def receive : Input → Option (ObjectId × World × Methods)
  | .math => do
    guard (builtinMath.check initial)
    return (mathId,initial,[])
  | .method s => do
    let (.object i,t,ms) ← load initial [] (literal s) | none
    return (i,t,ms)

inductive Received : Input → ObjectId → World → Methods → Prop where
  | math : builtinMath.Read initial → Received .math mathId initial []
  | method : Loaded initial [] (literal s) (.object i) h ms → Received (.method s) i h ms

theorem received (ok : receive a = some (i,h,ms)) : Received a i h ms := by
  cases a with
  | math => cases ok;exact .math original.2.1
  | method =>
    rw [receive] at ok
    obtain ⟨_,built,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next => cases done;exact .method (loaded built)
    next => cases done

end JsProof.Test262.StringSplitTagged
