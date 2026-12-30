import Test262StringBoundMatch

/-! All four var declarations are introduced before the first call.
There is one temporary limit object with its own valueOf method.
The unqualified toString() call uses undefined as this, unlike the
bound method's stored Script receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)

structure Names where
  methodId : String
  limit : String
  tag : String
  result : String
  deriving Lean.ToExpr

def Names.rest (n : Names) := [n.limit,n.tag,n.result]

def Names.valid (n : Names) :=
  localName n.methodId && n.rest.all localName && !n.rest.contains n.methodId &&
    n.limit != n.tag && n.limit != n.result && n.tag != n.result

structure Observation where
  typeName : Text
  size : Nat
  index : Nat
  lo : Nat
  hi : Nat
  value : Text
  deriving Lean.ToExpr

structure Program where
  names : Names
  source : Text
  amount : Nat
  expected : Observation
  deriving Lean.ToExpr

def literal (n : Nat) :=
  StringSplitOrder.Source.object [(Conversion.valueOfKey,.give (.number (.ofNat n)))]

def methodRead : Lookup := ⟨globalId,objectText,standard⟩
def undefTag := Tagging.surround (Tagging.ascii "Undefined")

def bare (h : World) (name : String) : Option World := do
  guard (methodRead.check h)
  let (.normal v,t) ← Tagging.run StringSplitTagged.tags h .undef | none
  place t (key name) v

def Bare (h : World) (name : String) (t : World) :=
  methodRead.Read h ∧ Tagging.Describes StringSplitTagged.tags h .undef (.normal undefTag,h) ∧
    ∀ strict, Placed strict h (key name) undefTag t

theorem bare_ok (ok : bare h name = some t) : Bare h name t := by
  obtain ⟨_,read,store⟩ := Assign.bind_some_iff.mp ok
  exact ⟨Lookup.read (GeneratorMeta.guarded read),Tagging.sound rfl,fun strict => placed store strict⟩

end JsProof.Test262.StringBoundSplit
