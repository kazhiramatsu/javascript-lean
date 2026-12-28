import Test262RegExpGlobal
import Test262RegExpSubstitution

/-! Dedicated host assumption for scripts starting with Array.print
assignment. Resolving the supplied global print binding returns one
fresh function object without invoking user code. No call to print
is admitted. The ordinary storage operation precedes either RegExp. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobalPrint
open Objects
open StringScripts (World getter proto)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpOperand (arrayCtor)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpMatchReject (put written)
open RegExpGlobal (Receiver enable Enabled enabled)

def hostId := RegExpAttributes.initial.heap.nodes.length
def binding := key "print"

def initial : World :=
  let h := RegExpAttributes.initial.heap
  let global := ((h.node globalId).getD {}).put binding (BoxedBrand.link hostId)
  ((h.setNode globalId global).allocate (proto functionPrototype)).2

def reads : List Lookup :=
  [⟨globalId,key "Array",.object arrayCtor⟩,⟨globalId,binding,.object hostId⟩]

theorem host :
    RegExpAttributes.initial.heap.node hostId = none ∧
    initial.node hostId = some (proto functionPrototype) ∧ Resolved initial reads ∧
    (initial.node arrayCtor).bind (fun o => o.own binding) = none :=
  ⟨RegExpAttributes.initial.heap.allocate_fresh (proto functionPrototype),rfl,resolved rfl,rfl⟩

def preamble :=
  if resolve initial reads then put initial arrayCtor binding (.object hostId) else none

def Assigned (t : World) :=
  Resolved initial reads ∧
  Objects.Set getter initial arrayCtor binding (.object hostId) (.object arrayCtor) 3
    (.normal true,t) ∧
  (t.node arrayCtor).bind (fun o => o.own binding) = some (.fresh (.object hostId))

theorem assigned (ok : preamble = some t) : Assigned t := by
  unfold preamble at ok
  split at ok
  next found =>
    refine ⟨resolved found,written ok,?_⟩
    cases ok
    rfl
  next => cases ok

def make (h : World) (p : RegExpSyntax.Literal) : Option (Receiver × World) := do
  let (c,u) := RegExpCursor.create p h
  let r : Receiver := ⟨c.id,p⟩
  return (r,← enable r u .global)

def Made (h : World) (p : RegExpSyntax.Literal) (r : Receiver) (t : World) :=
  ∃ c u, RegExpCursor.create p h = (c,u) ∧ h.node c.id = none ∧
    r = ⟨c.id,p⟩ ∧ Enabled r u .global t

theorem made (ok : make h p = some (r,t)) : Made h p r t := by
  rw [make] at ok
  dsimp only at ok
  obtain ⟨u,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,_,rfl,(RegExpCursor.allocated p h).1,rfl,enabled hit⟩

end JsProof.Test262.RegExpGlobalPrint
