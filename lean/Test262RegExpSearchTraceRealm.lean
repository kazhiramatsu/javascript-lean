import Test262RegExpSearchTraceScript

/-! Function declarations and var bindings precede the accessors.
The Proxy constructor, both global functions and the three accessors
all receive distinct identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpSearchTrace
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpCartesian (loadText loaded)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def fn := proto functionPrototype
def ctor := RegExpProtocol.initial.nodes.length
def factoryId := ctor+1
def resetId := ctor+2
def global (n : String) (i : ObjectId) := binding n (.object i)
def proxyCtor := global "Proxy" ctor

def initial : World :=
  let h := RegExpProtocol.initial
  let root := ((h.node globalId).getD {}).put (key "Proxy") (BoxedBrand.link ctor)
  {(h.setNode globalId root) with nodes :=
    (h.setNode globalId root).nodes ++ [fn,fn,fn]}

theorem installed :
    Resolved initial RegExpProtocol.Kind.search.loan ∧ proxyCtor.Read initial :=
  ⟨resolved rfl,StringMutation.read_iff.mp rfl⟩

def receiver (i : ObjectId) := proto 0
  [(lastKey,.accessor (some (i+1)) (some (i+2)) true true),
   (execKey,.accessor (some (i+3)) none true true)]

def install (h : World) := {h with nodes := h.nodes ++ [receiver h.nodes.length,fn,fn,fn]}

def setup (n : Names) : Option (ObjectId × World) := do
  let h ← GlobalVar.bindFunction globalId initial (key n.factory) factoryId
  let t ← GlobalVar.bindFunction globalId h (key n.reset) resetId
  let u ← declare t n.vars
  let i := u.nodes.length
  return (i,← place (install u) n.receiver (.object i))

def Ready (n : Names) (i : ObjectId) (v : World) : Prop :=
  ∃ h t u,
    GlobalVar.FunctionBound globalId getter initial (key n.factory) factoryId h ∧
    GlobalVar.FunctionBound globalId getter h (key n.reset) resetId t ∧
    (∀ strict, Declared strict t n.vars u) ∧
    i = u.nodes.length ∧ Placed (install u) n.receiver (.object i) v

theorem ready (ok : setup n = some (i,v)) : Ready n i v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  cases j
  exact ⟨_,_,_,GlobalVar.functionBound getter a,GlobalVar.functionBound getter c,
    declared e,rfl,placed g⟩

end JsProof.Test262.RegExpSearchTrace
