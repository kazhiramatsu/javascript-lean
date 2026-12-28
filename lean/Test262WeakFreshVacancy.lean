import Test262WeakFreshLoop

/-!
The throwing and empty cleanup functions may share a callable
projection only because all cells lists remain empty, including
after any admissible collection. Even a later host cleanup attempt
without an intervening registration has no callback it can select.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakFresh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open ObjectBox (World)
open CompoundAccess (plain)

open Weak (Memory Slot Collections Cleanup HostCall)

def unused (frame : Frame) : Bool :=
  match frame.action with
  | .call .. => false
  | _ => true

def vacant (s : Memory) :=
  ∀ i f xs, s.lookup i = some (.registry f xs) → xs = []

def Silent (s : Memory) :=
  ∀ (call : HostCall) i r t, Cleanup call i s r t → r = .normal .undef ∧ t = s

def Uncalled (s : Memory) : List Frame → Prop
  | [] => ∀ t, Collections s t → Silent t
  | f::fs => ∀ t, Collections s t → Silent t ∧ Uncalled (Weak.run t f.action).2 fs

variable {s t : Memory} {f : Frame} {fs : List Frame}

theorem start_vacant : vacant {} := fun _ _ _ hit => by cases hit

theorem vacant_kept (h : vacant s) (gc : Collections s t) : vacant t := by
  induction gc with
  | none => exact h
  | @more u mask _ _ ih =>
    intro id f xs hit
    change (u.lookup id).map (Slot.sweep mask) = _ at hit
    cases node : u.lookup id with
    | none => rw [node] at hit;cases hit
    | some slot =>
      rw [node] at hit
      cases slot with
      | ref target => cases target <;> cases hit
      | registry cb ys =>
        have empty := ih id cb ys node
        cases empty
        cases hit
        rfl

theorem vacant_write {id q} (h : vacant s)
    (safe : ∀ cb xs, q = Slot.registry cb xs → xs = []) : vacant (Weak.put s id q) := by
  intro i f xs hit
  by_cases eq : i = id
  · subst i
    rw [Weak.put_here] at hit
    exact safe _ _ (Option.some.inj hit)
  · rw [Weak.put_other _ _ eq] at hit
    exact h _ _ _ hit

theorem vacant_step (h : vacant s) (ok : unused f = true) : vacant (Weak.run s f.action).2 := by
  unfold unused at ok
  cases a : f.action <;> rw [a] at ok
  case pure => exact h
  case call => cases ok
  case installRef => exact vacant_write h (fun _ _ hit => by cases hit)
  case installRegistry => exact vacant_write h (fun _ _ hit => by cases hit;rfl)

theorem silent (h : vacant s) : Silent s := by
  intro call i r t cleanup
  refine Weak.no_choice (fun _ _ _ chosen => ?_) cleanup
  obtain ⟨_,a,_,found,_⟩ := Weak.removed_first chosen
  have impossible := h _ _ _ found
  cases a <;> cases impossible

theorem uncalled (h : vacant s) (ok : fs.all unused = true) : Uncalled s fs := by
  induction fs generalizing s with
  | nil => exact fun _ gc => silent (vacant_kept h gc)
  | cons f fs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    intro t gc
    have blank := vacant_kept h gc
    exact ⟨silent blank,ih (vacant_step blank one) more⟩
end JsProof.Test262.WeakFresh
