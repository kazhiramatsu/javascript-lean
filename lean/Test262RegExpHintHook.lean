import Test262RegExpGroups

/-! Install a fresh Symbol.toPrimitive method that records the actual
first argument before falling off the end. ToPrimitive returns that
undefined value with the method's heap, without ordinary fallback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpHint
open Objects
open RegExpClosures (write localVar read_back formal)
open RegExpIterator (symbolId functionPrototype)
open RegExpCallback (allocate install Action Library dispatch)
open RegExpMatch (symbol Resolved resolved resolve)
open RegExpMatchReject (put written)
open StringScripts (World proto primitiveKey getter)
open Conversion.Exotic (argument FromObject)

def methodPath := symbol "toPrimitive" Symbols.Constant.toPrimitive.id

def initial :=
  let h := RegExpProtocol.initial
  let symbols := (h.node symbolId).getD {}
  h.setNode symbolId (symbols.put (PrimitiveHome.key "toPrimitive")
    (.data (.symbol Symbols.Constant.toPrimitive.id) false false false))

theorem available : Resolved initial methodPath := resolved rfl

def hook (out : String) : Action := fun h _ args =>
  some (.normal .undef,write h out (formal args 0))

theorem coerced (lib : Library) (fn : ObjectId) (out : String) (i : ObjectId)
    (hint : Option Conversion.Hint)
    (hit : (install lib fn (hook out)).exec.strings.conversion.get h i primitiveKey =
      some (.normal (.object fn),t)) :
    FromObject (install lib fn (hook out)).exec.strings.conversion
      Symbols.Constant.toPrimitive.id h i hint (.normal .undef,write t out (argument hint)) ∧
    localVar (write t out (argument hint)) out = some (argument hint) := by
  obtain ⟨yes,call⟩ := dispatch lib fn (hook out) t (.object i) [argument hint]
  exact ⟨.called hit rfl yes call,read_back _ _ _⟩

def before (name out : String) (i : ObjectId) (h : World) :=
  write (write h name (.object i)) out .undef

def initHook (name out : String) : Option (ObjectId × World) := do
  let (i,t) := initial.allocate (proto 0)
  let h := before name out i t
  if resolve h methodPath then
    let (fn,u) := allocate h
    return (fn,← put u i primitiveKey (.object fn))
  else none

def Initialized (name out : String) (fn : ObjectId) (w : World) :=
  ∃ i t h u, initial.allocate (proto 0) = (i,t) ∧ initial.node i = none ∧
    h = before name out i t ∧ Resolved h methodPath ∧ allocate h = (fn,u) ∧
    h.node fn = none ∧
    Objects.Set getter u i primitiveKey (.object fn) (.object i) 3 (.normal true,w)

theorem initialized (ok : initHook name out = some (fn,w)) : Initialized name out fn w := by
  rw [initHook] at ok
  dsimp only at ok
  split at ok
  next hit =>
    obtain ⟨u,wrote,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact ⟨_,_,_,_,rfl,initial.allocate_fresh (proto 0),rfl,resolved hit,rfl,
      Heap.allocate_fresh _ (proto functionPrototype),written wrote⟩
  next => cases ok

end JsProof.Test262.RegExpHint
