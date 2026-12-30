import Test262StringSplitOrder
import Test262StringPatternSyntax
import Test262GeneratorMetaRealm

/-! An ordinary one-argument error constructor, its prototype and
an unused diagnostic method. The nominal constructor comparison is
the one performed by assert.throws. A Test262Error has a different
prototype and constructor even when the messages are identical. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitFault
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey symbolKey)

open RegExpMatch (Lookup)
open BoxedBrand (link)
open RegExpMatchReject (put written)

def functionProto := StringSplit.initial.nodes.length
def intrinsicCall := functionProto+1
def err := functionProto+2
def errProto := functionProto+3
def display := functionProto+4
def symbolCtor := functionProto+5
def callKey := key "call"

def realm (name : String) : World :=
  let h := StringSplit.initial.setNode 23 (GeneratorMeta.fn functionProto "split" 2)
  {h with nodes := h.nodes ++ [
    proto 0 [(callKey,link intrinsicCall)],
    GeneratorMeta.fn functionProto "call" 1,
    GeneratorMeta.fn functionProto name 1 [GeneratorMeta.link errProto true],
    proto 0 [(key "constructor",link err)],
    GeneratorMeta.fn functionProto "" 0,
    proto functionProto [(key "toPrimitive",.data (.symbol Symbols.Constant.toPrimitive.id)
      false false false),(key "split",.data (.symbol (StringEdition.symbol .split))
      false false false)]]}

def errorPath : Lookup := ⟨err,key "prototype",.object errProto⟩

def install (name : String) : Option World := do
  guard (errorPath.check (realm name))
  put (realm name) errProto Conversion.toStringKey (.object display)

def Installed (name : String) (t : World) :=
  errorPath.Read (realm name) ∧ Set getter (realm name) errProto Conversion.toStringKey
    (.object display) (.object errProto) 3 (.normal true,t)

theorem installed (ok : install name = some t) : Installed name t := by
  unfold install at ok
  obtain ⟨_,read,write⟩ := Assign.bind_some_iff.mp ok
  exact ⟨Lookup.read (GeneratorMeta.guarded read),written write⟩

def messageKey := key "message"
def message (arg : Option Text) := Objects.Value.primitive (.text (arg.getD []))

theorem default_message (arg : Option Text) :
    (if Properties.truthy (match arg with
      | some s => Objects.Value.primitive (.text s)
      | none => .undef) then (message arg) else (.primitive (.text []))) = message arg := by
  cases arg with
  | none => rfl
  | some s => cases s <;> rfl

def construct (h : World) (msg : Option Text) : Option (Outcome State Objects.Value) := do
  guard (errorPath.check h)
  let (i,t) := h.allocate (proto errProto)
  let u ← put t i messageKey (message msg)
  return (.throwValue (.object i),u)

def Constructed (h : World) (msg : Option Text) (out : Outcome State Objects.Value) :=
  errorPath.Read h ∧
    ∃ i t u, h.allocate (proto errProto) = (i,t) ∧ h.node i = none ∧
      t.node i = some (proto errProto) ∧
      Set getter t i messageKey (message msg) (.object i) 3 (.normal true,u) ∧
      out = (.throwValue (.object i),u)

theorem constructed (ok : construct h msg = some out) : Constructed h msg out := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,write,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨Lookup.read (GeneratorMeta.guarded read),_,_,u,rfl,
    h.allocate_fresh (proto errProto),h.node_allocate _,written write,rfl⟩

end JsProof.Test262.StringSplitFault
