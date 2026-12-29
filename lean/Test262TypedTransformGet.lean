import Test262TypedArrayLinks

/-!
Observe both inherited getters in one brand store with separate live backing buffers. The newly allocated cells follow all source, callback and reserved identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open TypedArrays TypedArrayFamily TypedArrayStates TypedArrayInstances
open TypedArrayBrands (Entry Observation method_flags method_node)

def destBuf := secondId + 1
def destId := secondId + 2
def store (l : Layout) (cap n : Nat) :=
  ((l.store (.live cap)).push (.buffer (.live (n*l.kind.bytes)))).push
    (.typed ⟨l.kind,destBuf,0,some n⟩)

def Access (l : Layout) (cap n id : Nat) (g : Getter) (v : Objects.Value) :=
  let h := projection l.kind .prototype g.key
  let k := TypedArrayProperties.propertyKey g.key
  ∀ fallback : Calls Unit, Get (TypedArrayInstances.dispatch (store l cap n) fallback)
    h (address .prototype l.kind) k (.object id) 2 (.normal v,h)

theorem accessed {l : Layout} {cap n id : Nat} {g : Getter} {v : Objects.Value}
    (ok : TypedArrayBrands.enter (store l cap n) (.object id) [] g.entry.route =
      some (.returned v)) : Access l cap n id g v := by
  unfold Access
  intro h _ fallback
  have run : TypedArrayInstances.dispatch (store l cap n) fallback g.entry.id (.object id) [] h =
      (.normal v,h) := by
    rw [TypedArrayInstances.dispatch,TypedArrayBrands.call,(method_flags _ g.located).1]
    dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
    rw [method_node _ g.located]
    exact (congrArg (fun result : Option Observation => match result with
      | some x => (x.completion,h)
      | none => fallback g.entry.id (.object id) [] h) ok)
  exact ⟨_,inherited g.descriptor.1 g.descriptor.2 l.kind,run ▸ Read.getter⟩

structure Accessed (l : Layout) (cap n : Nat) : Prop where
  fresh : targetId ≠ destId ∧ bufferId ≠ destBuf
  prior : (l.store (.live cap)).node destBuf = none ∧ (l.store (.live cap)).node destId = none
  input : Access l cap n targetId .buffer (.object bufferId)
  result : Access l cap n destId .buffer (.object destBuf)
  length : Access l cap n destId .length (TypedArrayBrands.number n)

theorem accesses (l : Layout) (cap n : Nat) : Accessed l cap n := by
  have fits : (TypedArrays.View.mk l.kind destBuf 0 (some n)).Fits (n*l.kind.bytes) :=
    (fixed_iff (count:=n) rfl).mpr (Nat.le_of_eq (Nat.zero_add _))
  have exactSize := live_length (i:=destId) fits
  refine ⟨by decide,⟨rfl,rfl⟩,accessed rfl,accessed rfl,accessed ?_⟩
  change some (Observation.returned (TypedArrayBrands.number
    ((Witness.mk destId ⟨l.kind,destBuf,0,some n⟩ (.live (n*l.kind.bytes))).length.getD 0))) = _
  rw [exactSize]
  rfl
end JsProof.Test262.TypedTransform
