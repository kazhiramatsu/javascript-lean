import ObjectFromEntries

/-! Distinguish failure in IteratorStepValue from an abrupt entry
access. Reading both components precedes ToPropertyKey. A failing
conversion keeps the original throw through IteratorClose. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.FromEntries
open Assignment.Closing (returnKey)
open Keyed.Constructor (Runs Step Reason Record End Origin call)
open Assign (indexKey)

variable {S : Type} {p : Policy S} {initial h s t u z : Heap S}
  {i it : ObjectId} {next key v err : Value} {k : Key} {out : End S}

def pairRecord (initial : Heap S) (it : ObjectId) (next : Value) : Record :=
  ⟨initial.nodes.length+1,it,next⟩

theorem private_add (p : Policy S) (initial h : Heap S) (key v : Value) :
    call (hooks p initial) h initial.nodes.length [key,v] (.object (initial.nodes.length+1)) =
      add p initial.nodes.length h key v := by
  simp only [call,hooks,dispatch,decide_true,Bool.true_or,ite_true,invoke]

theorem converted (read : p.propertyKey h key = (.normal k,s))
    (assigned : Created s initial.nodes.length k v t) :
    call (hooks p initial) h initial.nodes.length [key,v] (.object (initial.nodes.length+1)) =
      (.normal .undef,t) := by
  rw [private_add,add,read]
  exact create_iff.mpr assigned

theorem accept_pair
    (first : Get (hooks p initial).call h i (indexKey 0) (.object i) h.nodes.length (.normal key,s))
    (second : Get (hooks p initial).call s i (indexKey 1) (.object i) s.nodes.length (.normal v,t))
    (convert : p.propertyKey t key = (.normal k,u))
    (write : Created u initial.nodes.length k v z)
    (more : Runs (context p initial) (hooks p initial) z
      (.advance (pairRecord initial it next)) out) :
    Runs (context p initial) (hooks p initial) h
      (.entry (pairRecord initial it next) (.object i)) out := by
  let r := pairRecord initial it next
  refine .more (q := .first r i) (t := h) ⟨rfl,rfl⟩ ?_
  refine .more (q := .second r i key) ⟨_,first,rfl⟩ ?_
  refine .more (q := .add r [key,v]) ⟨_,second,rfl⟩ ?_
  exact .more ⟨_,converted convert write,rfl⟩ more

theorem conversion_failed
    (throwing : p.propertyKey h key = (.throwValue err,s)) :
    Step (context p initial) (hooks p initial) h
      (.add (pairRecord initial it next) [key,v]) s (.close it .add (.thrown err)) := by
  refine ⟨.throwValue err,?_,rfl⟩
  change call (hooks p initial) h initial.nodes.length [key,v] (.object (initial.nodes.length+1)) = _
  rw [private_add,add,throwing]

theorem close_keeps_error {got : Outcome S Value} {phase : Origin} {reason : Reason}
    (did : Get (hooks p initial).call h it returnKey (.object it) h.nodes.length got)
    (ran : Runs (context p initial) (hooks p initial) h (.close it phase reason) out) :
    out = ⟨phase,reason.completion,(Assignment.Closing.invoke (hooks p initial) it got).2⟩ :=
  Keyed.Constructor.closePriority did ran

end JsProof.Objects.FromEntries
