import Test262AtomicWatchMarker

/-!
Compose two independent waiter lists. The second worker can already have timed out, be in the other list at notify, or join after notify. Only the first list is selected. Any late indefinite waits stay pending.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWatch
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros Span)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (resume2023 notified timed)
open AtomicBatch (held called)
open AtomicRetry (Ready Weave Joint Clear fresh)
open AtomicCell (Record Serial)
open AtomicImmediate (inspected)
open AtomicTimeout (Trace Interval)
open AtomicBatch (register remain ring)

def During.before : During → List Nat
  | .delayed => []
  | _ => [3]

def During.parkedAt : During → List Nat
  | .parked => [3]
  | _ => []

def During.beforeExpiry : During → List Nat
  | .expired => [3]
  | _ => []

def During.after : During → List Nat
  | .delayed => [3]
  | _ => []

def During.afterExpiry : During → List Nat
  | .expired => []
  | _ => [3]

theorem visits (d : During) :
    d.before ++ d.after = [3] ∧ d.beforeExpiry ++ d.afterExpiry = [3] ∧
    Interval [] d.before d.parkedAt d.beforeExpiry ∧
    Interval d.parkedAt d.after [] d.afterExpiry := by
  cases d with
  | expired => exact ⟨rfl,rfl,Interval.late [3],.idle⟩
  | parked => exact ⟨rfl,rfl,.arrive .idle,Interval.empty [3]⟩
  | delayed => exact ⟨rfl,rfl,.idle,Interval.late [3]⟩

def cut (p : Plan) (u : State S) := register 0 p.early u
def signal (p : Plan) (u : State S) := ring .common p.early u
def waiting (p : Plan) (u : State S) := remain .common p.early p.late u

structure Delivery (key : Nat) (p : Plan) (s u t : State S) : Prop where
  setup : Trace key s p.other.before p.other.beforeExpiry u
  active : (cut p u).waiting 0 = p.early.map held
  waitingB : (cut p u).waiting key = p.other.parkedAt.map held
  notify : AtomicNotify.notify 0 0 .unlimited (cut p u) = signal p u
  count : (signal p u).1 = p.early.length
  kept : (signal p u).2.waiting key = p.other.parkedAt.map held
  resumed : ∀ i ∈ p.early, resume2023 (i+1) ⟨(signal p u).2.waiting 0,notified⟩ true =
    some (notified,[])
  expire : Trace key (waiting p u) p.other.after p.other.afterExpiry t
  pending : t.waiting 0 = p.late.map held
  clear : t.waiting key = []
  events : t.events = s.events ++ p.early.map called
  other : ∀ j, j ≠ 0 → j ≠ key → t.waiting j = s.waiting j
  payload : t.extra = s.extra

theorem start (plan : Valid p) {s : State S} (apart : key ≠ 0)
    (empty : s.waiting 0 = []) (vacant : s.waiting key = []) :
    ∃ u t, Delivery key p s u t := by
  have distinct : 0 ≠ key := fun h => apart h.symm
  obtain ⟨_,_,before,after⟩ := visits p.other
  obtain ⟨u,put,initial⟩ := before.realize (s := s) (key := key) vacant
  have vacantA := (put.frame.1 0 distinct).trans empty
  obtain ⟨queued,frame,_,_⟩ := AtomicBatch.registered 0 p.early u
  rw [vacantA,List.nil_append] at queued
  obtain ⟨count,done,_,kept,_⟩ :=
    AtomicBatch.selected plan.schedule (s := u) vacantA
  obtain ⟨pending,events,other,state⟩ :=
    AtomicBatch.remaining plan.schedule (s := u) vacantA
  have last := (other key apart).trans initial
  obtain ⟨t,cleanup,clear⟩ := after.realize last
  refine ⟨u,t,put,queued,(frame key apart).trans initial,rfl,count,
    (kept key apart).trans initial,?_,cleanup,(cleanup.frame.1 0 distinct).trans pending,
    clear,?_,?_,cleanup.frame.2.2.trans (state.trans put.frame.2.2)⟩
  · intro i _
    change (signal p u).2.waiting 0 = [] at done
    rw [done]
    exact AtomicSuspend.wake (by intro never; cases never)
  · rw [cleanup.frame.2.1,events,put.frame.2.1]
  · intro j x y
    exact (cleanup.frame.1 j y).trans ((other j x).trans (put.frame.1 j y))

end JsProof.Test262.AtomicWatch
