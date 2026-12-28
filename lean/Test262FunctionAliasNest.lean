import Test262FunctionReturnWorld

/-!
Arbitrary finite depth of nested immediately invoked ordinary functions. Every activation returns implicitly, preserving all old nodes and leaving a fresh function and prototype in the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAlias
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)
open FunctionReturn (World State Frame enter Env setup putAt readAt create initial)

namespace Nest
variable {S : Type}

def allocate : Nat → Heap S → Heap S
  | 0,h => h
  | n+1,h => allocate n (ordinary h "" 0).2

def code : Nat → TryFlow.Action (Heap S) V
  | 0 => fun h => some (.normal none,h)
  | n+1 => fun h => do
    let (_,t) := ordinary h "" 0
    let (.ok v,u) ← ReturnFlow.invoke .undef (code n) t | none
    pure (.normal (some v),u)

theorem falls_through (n : Nat) (h : Heap S) :
    ReturnFlow.Invocation .undef (code n) h (.ok .undef) (allocate n h) := by
  induction n generalizing h with
  | zero => exact ReturnFlow.invoke_iff.mp rfl
  | succ n ih =>
    let t := (ordinary h "" 0).2
    have called : code (n+1) h = some (.normal (some .undef),allocate n t) :=
      repack (ReturnFlow.invoke_iff.mpr (ih t)) rfl
    exact ReturnFlow.invoke_iff.mp (repack called rfl)

theorem complete (n : Nat) (h : Heap S) :
    code (n+1) h = some (.normal (some .undef),allocate (n+1) h) :=
  repack (ReturnFlow.invoke_iff.mpr (falls_through n (ordinary h "" 0).2)) rfl

theorem growth (n : Nat) (h : Heap S) :
    (allocate n h).nodes.length = h.nodes.length + n*2 ∧
    (allocate n h).extra = h.extra ∧
    (∀ i o, h.node i = some o → (allocate n h).node i = some o) := by
  induction n generalizing h with
  | zero => exact ⟨rfl,rfl,fun _ _ hit => hit⟩
  | succ n ih =>
    obtain ⟨len,extra,keep⟩ := ih (ordinary h "" 0).2
    obtain ⟨_,_,_,_,_,first,same⟩ := FunctionNew.pair h "" 0
    refine ⟨?_,extra.trans same,fun i o hit => keep i o (first i o hit)⟩
    rw [allocate,len]
    have grows : (ordinary h "" 0).2.nodes.length = h.nodes.length+2 := by
      change ((h.nodes ++ [_]) ++ [_]).length = _
      rw [List.length_append,List.length_append]
      rfl
    rw [grows,Nat.succ_mul,Nat.add_assoc,Nat.add_comm 2]

theorem declared (h : Heap S) (s : String) (arity : Nat) :
    let (i,t) := ordinary h s arity
    t.node i = some (FunctionNew.ordinaryFunction s arity h.nodes.length) ∧
    h.node i = none ∧ t.extra = h.extra := by
  obtain ⟨_,_,a,_,b,_,c⟩ := FunctionNew.pair h s arity
  exact ⟨b,a,c⟩

end Nest

end JsProof.Test262.FunctionAlias
