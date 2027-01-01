import FlowTemporalDenseFrame

/-!
Construction derives the fresh id and heap from the literal evaluator.
The no-note version realizes every fitting array using the canonical
Temporal world extension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

def literal (r : Host) (xs : List V) : Compute S ObjectId :=
  fun w => Enumerate.create (TemporalChain.factory r.host) w.heap xs

def array (r : Host) (xs : List V) (i : ObjectId) (canonical : Bool := false) :
    Program S :=
  capture fun start _ =>
    after (if canonical then perform (literal r xs) none i else recorded (literal r xs) i)
      fun u _ => u.heap.node i = some (TemporalChain.dense r.host xs) ∧
        xs.length ≤ Arrays.maxLength ∧ start.extendsHeap u

theorem array_iff :
    Pass (array r vs i) w a t b ↔ Build r w vs i t ∧ b = a := by
  rw [array,capture_iff,after_iff]
  rw [ite_eq_right Bool.false_ne_true,recorded_iff]
  exact ⟨fun ⟨⟨made,eq⟩,node,fits,ex⟩ => ⟨⟨made,⟨node,fits⟩,ex⟩,eq⟩,
    fun ⟨⟨made,⟨node,fits⟩,ex⟩,eq⟩ => ⟨⟨made,eq⟩,node,fits,ex⟩⟩

theorem canonical_array :
    Pass (array r vs i true) w a t b ↔ Build r w vs i t ∧
      t = frame none w t.heap ∧ b = a := by
  rw [array,capture_iff,after_iff,ite_eq_left rfl,perform_iff]
  exact ⟨fun ⟨⟨made,clear,eq⟩,node,fits,ex⟩ => ⟨⟨made,⟨node,fits⟩,ex⟩,clear,eq⟩,
    fun ⟨⟨made,⟨node,fits⟩,ex⟩,clear,eq⟩ => ⟨⟨made,clear,eq⟩,node,fits,ex⟩⟩

theorem allocate (r : Host) (w : World S) (a : Calendars) (fits : vs.length ≤ Arrays.maxLength) :
    Pass (array r vs w.heap.nodes.length true) w a
      (w.push (TemporalChain.dense r.host vs) none) a := by
  refine canonical_array.mpr ⟨⟨?_,⟨w.heap.node_allocate _,fits⟩,w.push_preserves _ _⟩,rfl,rfl⟩
  have small : (vs.map some).length ≤ Arrays.maxLength := by rw [List.length_map]; exact fits
  rw [Enumerate.create,Arrays.literal,ite_eq_left small,List.length_map]
  rfl

theorem array_projection (ran : Pass (array r vs i) w a t b) :
    i = w.heap.nodes.length ∧
    t.heap = (w.push (TemporalChain.dense r.host vs) none).heap ∧ b = a := by
  obtain ⟨made,eq⟩ := array_iff.mp ran
  have canonical := (canonical_array.mp (allocate r w a made.2.1.fits)).1
  obtain ⟨id,heap⟩ := Prod.mk.inj (Option.some.inj (made.1.symm.trans canonical.1))
  exact ⟨id,heap,eq⟩

end JsProof.Test262.TemporalDense
