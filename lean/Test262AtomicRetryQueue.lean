import Test262AtomicRetryGrant

/-!
Interpret every abstract operation under the real notify selection rule. Frame quantifies over caller state and all unrelated locations, including arbitrary existing waiters elsewhere.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

open AtomicNotify (State notify)
variable {S : Type} {base s : State S}

structure Frame (base : State S) (m : Mode) (p : Pool) (s : State S) : Prop where
  active : ∀ y, s.waiting (m.key y) = slot m p y
  other : ∀ k, (∀ y, k ≠ m.key y) → s.waiting k = base.waiting k
  emitted : s.events = base.events ++ log p
  sameExtra : s.extra = base.extra

theorem initial (empty : ∀ y, base.waiting (m.key y) = []) :
    Frame base m .empty base := by
  refine ⟨?_,fun _ _ => rfl,(List.append_nil _).symm,rfl⟩
  intro y
  rw [empty]
  cases m <;> rfl

def register (m : Mode) (x : Agent) (s : State S) : State S :=
  { s with waiting := fun k =>
    if k = m.key x then s.waiting k ++ [held x] else s.waiting k }

theorem Frame.placed (h : Frame base m p s) (ok : p.insert x = some q) :
    Frame base m q (register m x s) := by
  obtain ⟨events,slots⟩ := inserted m ok
  refine ⟨?_,?_,h.emitted.trans (by rw [events]),h.sameExtra⟩
  · intro y
    simp only [register,h.active,← same_iff]
    exact slots y
  · intro k other
    simp only [register,ite_eq_right (other x)]
    exact h.other k other

theorem Frame.gap (h : Frame base m p s) (apart : ∀ y, k ≠ m.key y)
    (vacant : base.waiting k = []) (count : Count) :
    (notify 0 k count s).1 = 0 ∧ Frame base m p (notify 0 k count s).2 := by
  obtain ⟨zero,more,es,queues⟩ :=
    AtomicNotify.vacant 0 k count s ((h.other k apart).trans vacant)
  exact ⟨zero,fun x => (queues _).trans (h.active x),
    fun j distinct => (queues j).trans (h.other j distinct),
    es.trans h.emitted,more.trans h.sameExtra⟩

def ring (m : Mode) (p : Pool) (s : State S) :=
  notify 0 (m.request p).1 (m.request p).2 s

theorem Frame.miss (h : Frame base m p s) (ok : p.grant m = none) :
    (ring m p s).1 = 0 ∧ Frame base m p (ring m p s).2 := by
  have none : s.waiting (m.request p).1 = [] := by
    rw [requested,h.active,missed ok]
  obtain ⟨zero,more,es,queues⟩ := AtomicNotify.vacant 0 _ (m.request p).2 s none
  exact ⟨zero,fun x => (queues _).trans (h.active x),
    fun j distinct => (queues j).trans (h.other j distinct),
    es.trans h.emitted,more.trans h.sameExtra⟩

theorem Frame.wake (h : Frame base m p s) (ok : p.grant m = some (x,q)) :
    (ring m p s).1 = 1 ∧ Frame base m q (ring m p s).2 := by
  obtain ⟨removed,trace,slots⟩ := granted ok
  have selected : AtomicNotify.select (m.request p).2 (s.waiting (m.request p).1) =
      batch m p := by rw [requested,h.active,batch]
  rw [ring,notify,selected]
  dsimp only
  rw [removed]
  refine ⟨rfl,?_,?_,?_,h.sameExtra⟩
  · intro y
    simp only [requested,h.active,← same_iff]
    exact slots y
  · intro k apart
    simp only [requested,ite_eq_right (apart _)]
    exact h.other k apart
  · rw [h.emitted,List.append_assoc,← trace]
    rfl

end JsProof.Test262.AtomicRetry
