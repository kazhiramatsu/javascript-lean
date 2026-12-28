import ObjectTemporalNumberTrace

/-!
Allocation of both accessor functions and the holder object. The
well-known symbol check may traverse the original Object.prototype.
Both properties of the holder are own, enumerable and configurable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.NumberHook
open Values (Text Number)
open Objects.Conversion

variable {S : Type} {w t : World S} {proto : ObjectId} {sym : SymbolId}

def Base (w : World S) (proto : ObjectId) (sym : SymbolId) :=
  ∃ o, w.heap.node proto = some o ∧ o.prototype = none ∧ o.own (.symbol sym) = none

theorem Base.preserved (base : Base w proto sym) (e : w.extendsHeap t) : Base t proto sym := by
  obtain ⟨o,b,more⟩ := base
  exact ⟨o,(e.2 _ _ b).1,more⟩

def getters (w : World S) := (w.push {} none).push {} none

def configure (w : World S) (proto : ObjectId) (sym : SymbolId) (name : Text) (n : Number) : Hook :=
  ⟨proto,sym,w.heap.nodes.length,(w.push {} none).heap.nodes.length,
    (getters w).heap.nodes.length,name,n⟩

def install (w : World S) (q : Hook) := (getters w).push (observer q) none

structure Installed (q : Hook) (w t : World S) : Prop where
  identifiers : q = configure w q.proto q.symbol q.label q.result
  setup : t = install w q
  first : t.heap.node q.getter = some {}
  second : t.heap.node q.fallback = some {}
  different : q.getter ≠ q.fallback
  read : Ready q t
  ordinary : t.internal q.receiver = none
  kept : w.extendsHeap t

theorem installed (base : Base w proto sym) (name : Text) (n : Number) :
    let q := configure w proto sym name n
    Installed q w (install w q) := by
  let q := configure w proto sym name n
  obtain ⟨_,g,_,wg⟩ := World.push_state w {} none
  obtain ⟨no,f,_,gf⟩ := World.push_state (w.push {} none) {} none
  obtain ⟨_,obj,free,ft⟩ := World.push_state (getters w) (observer q) none
  have gt := World.append gf ft
  have wt := World.append wg gt
  have distinct : w.heap.nodes.length ≠ (w.push {} none).heap.nodes.length := by
    intro eq
    rw [← eq,g] at no
    cases no
  exact ⟨rfl,rfl,(gt.2 _ _ g).1,(ft.2 _ _ f).1,distinct,⟨obj,base.preserved wt⟩,free,wt⟩

end JsProof.Objects.Temporal.NumberHook
