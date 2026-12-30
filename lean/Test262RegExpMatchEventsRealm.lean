import Test262RegExpMatchEventsScript

/-! The own flags getter shadows RegExp.prototype.flags. Neither
global nor unicode can contribute to the flag text unless the code
actually reads the corresponding global variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)

def fn := proto functionPrototype
def ctor := RegExpSymbolCall.initial.nodes.length
def factoryId := ctor+1
def resetId := ctor+2
def proxyCtor := here "Proxy" ctor

def initial : World :=
  let h := RegExpSymbolCall.initial
  let root := ((h.node globalId).getD {}).put (key "Proxy") (BoxedBrand.link ctor)
  let t := h.setNode globalId root
  {t with nodes := t.nodes ++ [fn,fn,fn]}

theorem installed :
    Resolved initial RegExpProtocol.Kind.matches.loan ∧ proxyCtor.Read initial ∧
    Resolved initial RegExpSymbolCall.encodePath :=
  ⟨resolved rfl,StringMutation.read_iff.mp rfl,resolved rfl⟩

def receiver (i : ObjectId) := proto 0
  [(key "flags",.accessor (some (i+4)) none true true),
   (key "global",.accessor (some (i+5)) none true true),
   (key "unicode",.accessor (some (i+6)) none true true),
   (lastKey,.accessor (some (i+1)) (some (i+2)) true true),
   (execKey,.accessor (some (i+3)) none true true)]

def install (h : World) :=
  {h with nodes := h.nodes ++ [receiver h.nodes.length,fn,fn,fn,fn,fn,fn]}

def receiverId := initial.nodes.length
def setup (p : Header) : Option World := do
  let h ← GlobalVar.bindFunction globalId initial (key p.names.factory) factoryId
  let t ← GlobalVar.bindFunction globalId h (key p.names.reset) resetId
  let u ← declare t p.vars
  guard (decide (receiverId = u.nodes.length))
  place (install u) p.names.receiver (.object receiverId)

def Ready (p : Header) (v : World) : Prop :=
  ∃ h t u,
    GlobalVar.FunctionBound globalId getter initial (key p.names.factory) factoryId h ∧
    GlobalVar.FunctionBound globalId getter h (key p.names.reset) resetId t ∧
    (∀ strict, Declared strict t p.vars u) ∧ receiverId = u.nodes.length ∧
    Placed (install u) p.names.receiver (.object receiverId) v

theorem ready (ok : setup p = some v) : Ready p v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  exact ⟨_,_,_,GlobalVar.functionBound getter a,GlobalVar.functionBound getter c,
    declared e,of_decide_eq_true (GeneratorMeta.guarded g),placed j⟩

end JsProof.Test262.RegExpMatchEvents
