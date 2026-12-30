import ObjectIntlNumericAbruptReject
import ObjectIdentityCompare

/-!
Realize TypeError and RangeError as distinct fresh errors with inherited constructors. A caught value always overwrites the previous reference, including a function-scoped var reused by a for-of loop. Read the constructor before calling assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumericAbrupt
open Options (field)
open Identity (same)
abbrev Store := Heap Unit
def Error.proto : Error → ObjectId
  | .type => 1
  | .range => 2

def Error.ctor : Error → ObjectId
  | .type => 3
  | .range => 4

def parent (e : Error) : Object :=
  {prototype:=some 0, properties:=[(field "constructor",.data (.object e.ctor) true false true)]}
def base : Store := ⟨[{},parent .type,parent .range,{},{}],()⟩
def exception (e : Error) : Object := {prototype:=some e.proto}
def identity (h : Store) := Value.object h.nodes.length
def extend (h : Store) (e : Error) := (h.allocate (exception e)).2

structure Ready (h : Store) : Prop where
  type : h.node 1 = some (parent .type)
  range : h.node 2 = some (parent .range)
  typeFunction : h.node 3 = some {}
  rangeFunction : h.node 4 = some {}

theorem ready : Ready base := ⟨rfl,rfl,rfl,rfl⟩

theorem Ready.has {h} (ok : Ready h) (e : Error) : h.node e.proto = some (parent e) := by
  cases e
  · exact ok.type
  · exact ok.range

structure Caught (h : Store) (e : Error) : Prop where
  fresh : h.node h.nodes.length = none
  own : (extend h e).node h.nodes.length = some (exception e)
  keep : Ready (extend h e)
  different : same (identity h) .undef = false
  callable : (extend h e).node e.ctor = some {}
  getter : ∀ call, Get call (extend h e) h.nodes.length (field "constructor") (identity h) 2
    (.normal (.object e.ctor),extend h e)

theorem preserve {h : Store} (i o) (yes : h.node i = some o) (e : Error) :
    (extend h e).node i = some o := by
  exact Heap.allocate_preserves yes (exception e)

theorem caught {h : Store} (ok : Ready h) (e) : Caught h e := by
  have next : Ready (extend h e) := ⟨preserve _ _ ok.type e,preserve _ _ ok.range e,
    preserve _ _ ok.typeFunction e,preserve _ _ ok.rangeFunction e⟩
  have own := Heap.node_allocate h (exception e)
  refine ⟨Heap.allocate_fresh h (exception e),own,next,rfl,?_,?_⟩
  · cases e;exact next.typeFunction;exact next.rangeFunction
  intro call
  exact ⟨some ⟨e.proto,.data (.object e.ctor) true false true⟩,.parent own rfl rfl (.own (next.has e) rfl),.data⟩

def catchWith (_ : Value) (h : Store) := identity h

structure Mirrored (h : Store) (previous : Value) (e : Error) : Prop where
  direct : Caught h e
  overwritten : catchWith previous h = identity h
  delegated : Caught (extend h e) e
  later : identity h ≠ identity (extend h e)
  retained : (extend (extend h e) e).node h.nodes.length = some (exception e)
  sameClass : same (.object e.ctor) (.object e.ctor) = true

theorem mirrored {h : Store} (ok : Ready h) (previous : Value) (e) :
    Mirrored h previous e := by
  have first := caught ok e
  have second := caught first.keep e
  refine ⟨first,rfl,second,?_,preserve _ _ first.own e,(Identity.same_iff _ _).mpr rfl⟩
  intro eq
  have dup := Value.object.inj eq
  have blank := second.fresh
  rw [←dup,first.own] at blank
  cases blank

end JsProof.Objects.Intl.NumericAbrupt
