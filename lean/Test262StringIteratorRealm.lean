import ObjectStringIteratorStart
import Test262IteratorObjects
import Test262StringTrimRealm

/-! Entry into a branded String iterator. The test language provides
only one live generator. Each resume must look up the inherited method
and pass the original receiver's identity to that method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringIteration
open Objects
open Objects.Strings.Iteration
open Values (Text)
open PrimitiveHome (key)
open StringScripts (World proto getter)
open StringMethodLoan (Site Resolved)
open IteratorObjects

def iterator : Site := ⟨iteratorKey,37⟩
def base : ObjectId := 38
def prototype : ObjectId := 39
def advance : Site := ⟨nextKey,40⟩
def call : Site := ⟨key "call",42⟩

def initial : World :=
  let s := StringCreation.prototype.put iteratorKey (BoxedBrand.link iterator.id)
  let f := proto 0 [(call.key,BoxedBrand.link call.id)]
  let g := proto 0 [(key "String",BoxedBrand.link 35),(key "Symbol",BoxedBrand.link 41)]
  let h := ((StringCreation.initial.setNode 13 s).setNode 34 f).setNode 36 g
  let sym := proto 34
    [(key "iterator",.data (.symbol Symbols.Constant.iterator.id) false false false),
     (key "toStringTag",.data (.symbol Symbols.Constant.toStringTag.id) false false false)]
  {h with nodes := h.nodes ++
    [proto 34,proto 0,Kind.string.prototype base advance.id,method 34,sym,proto 34]}

theorem intrinsic :
    StringGuard.Listed .iterator ∧
    iterator.key = StringGuard.Method.iterator.property ∧
    Get getter initial 36 (key "Symbol") (.object 36) 3 (.normal (.object 41),initial) ∧
    Get getter initial 41 (key "iterator") (.object 41) 3
      (.normal (.symbol Symbols.Constant.iterator.id),initial) :=
  ⟨StringGuard.listed _,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

structure Frame where
  id : ObjectId
  cursor : Cursor
  heap : World

def install (h : World) (c : Cursor) : Frame :=
  let (id,t) := h.allocate (proto prototype)
  ⟨id,c,t⟩

def start (s : Text) := install initial (.ready s)

structure Started (s : Text) (f : Frame) : Prop where
  method : Resolved iterator initial (Strings.Composition.text s) initial
  input : Creates StringCalls.ops initial (Strings.Composition.text s) (.normal (.ready s),initial)
  frame : f = start s
  fresh : initial.node f.id = none
  parent : f.heap.node f.id = some (proto prototype)
  brand : accepts f.id (.object f.id) = true

theorem started (ok : Text.Representable s) : Started s (start s) :=
  ⟨StringMethodLoan.resolved rfl,string_input ok _ _,rfl,
   initial.allocate_fresh (proto prototype),initial.node_allocate (proto prototype),accepts_iff.mpr rfl⟩

end JsProof.Test262.StringIteration
