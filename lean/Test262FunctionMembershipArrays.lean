import Test262FunctionMembershipAtoms
import ObjectIteratorIndexedDrain
import ObjectArrayCreate

/-! Each pass constructs a fresh array iterator over the unchanged array. Values are read through the indexed iterator with one terminal step. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

open Iteration

def start (xs : List Atom) : Option (Indexed.World Unit) := do
  let arr ← Arrays.literal (some 6) ((xs.map Atom.value).map some)
  let (i,t) := initial.allocate arr
  return Indexed.start t i .value

def arrayOps : Indexed.Ops Unit := Indexed.plain ⟨0,0⟩

def visit (xs : List Atom) : Option (List V) := do
  let (vs,_) ← Indexed.collect arrayOps (xs.length+1) (← start xs)
  return vs

def Traversed (xs : List Atom) :=
  ∃ w t, start xs = some w ∧ Indexed.Collected arrayOps w (xs.map Atom.value) t

theorem traversed {xs} (ok : visit xs = some (xs.map Atom.value)) : Traversed xs := by
  unfold visit at ok
  obtain ⟨w,a,r⟩ := unpack ok
  obtain ⟨⟨vs,t⟩,b,r⟩ := unpack r
  have e : vs = xs.map Atom.value := Option.some.inj r
  subst vs
  exact ⟨_,_,a,(Indexed.collected b).1⟩

end JsProof.Test262.FunctionMembership
