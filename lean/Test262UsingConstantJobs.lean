import Test262UsingConstantArray
import Test262UsingThrowTrial

/-!
Follow the actual FIFO of the rejection assertion. The await-only entry suspends before the helper subscribes. Only on its resumption can ForIn/OfBodyEvaluation look up return and propagate the pending throw to the callback promise. On the ordinary for path the same transition has no iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingConstant
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


open ResourceQueue (resolved subscribe handler settle Drained)
open ResourceEffect.Jobs (listen pop)

abbrev Queue := ResourceQueue.State

def beforeClose (out : Nat) (q : Queue) : Option Queue := do
  let (ix,r) :: tail := q.jobs.queue | none
  guard (handler q.handlers ix = some (.dispose out))
  guard (r = ResourcePromise.success)
  return pop q tail (.dispose out)

def First (out : Nat) (q u : Queue) : Prop :=
  ∃ ix tail, q.jobs.queue = (ix,ResourcePromise.success) :: tail ∧
    handler q.handlers ix = some (.dispose out) ∧ u = pop q tail (.dispose out)

theorem first {out q u} (ok : beforeClose out q = some u) : First out q u := by
  cases xs : q.jobs.queue with
  | nil => rw [beforeClose,xs] at ok;cases ok
  | cons x tail =>
    obtain ⟨ix,r⟩ := x
    rw [beforeClose,xs] at ok
    obtain ⟨_,dispose,rest⟩ := unpack ok
    obtain ⟨_,done,last⟩ := unpack rest
    cases gate.mp done
    cases last
    exact ⟨ix,tail,xs,gate.mp dispose,rfl⟩

def reject (outer e : Nat) (h : World) : Option World := do
  let (i,v) ← resolved {world:=h}
  let s ← subscribe v i (.dispose (outer+1))
  let t ← listen s 20 outer (outer+1)
  let u ← beforeClose (outer+1) t
  let q ← settle u (outer+1) (.rejected (.object e))
  let z ← ResourceQueue.run 5 q
  guard (z.executed = UsingThrow.schedule 20 outer false)
  guard (z.finished = some ResourcePromise.success)
  guard z.jobs.unhandled.isEmpty
  return z.world

def Rejected (b : Bool) (outer e : Nat) (h result : World) : Prop :=
  ∃ i v s t u q z,
    Resources.next (cursor true e) = .wait (resumed e) ∧
    resolved {world:=h} = some (i,v) ∧ subscribe v i (.dispose (outer+1)) = some s ∧
    listen s 20 outer (outer+1) = some t ∧ First (outer+1) t u ∧
    Resources.continueWith 39 (resumed e) (.ok .undef) true u.world = (resumed e,u.world) ∧
    Resources.next (resumed e) = .done (.error (.object e)) ∧
    Close b u ∧ settle u (outer+1) (.rejected (.object e)) = some q ∧ Drained q z ∧
    z.executed = UsingThrow.schedule 20 outer false ∧
    z.finished = some ResourcePromise.success ∧ z.jobs.unhandled = [] ∧ result = z.world

theorem rejected {outer e h result} (ok : reject outer e h = some result) (b : Bool) :
    Rejected b outer e h result := by
  obtain ⟨⟨i,v⟩,assigned,rest⟩ := unpack ok
  obtain ⟨s,async,rest⟩ := unpack rest
  obtain ⟨t,helper,rest⟩ := unpack rest
  obtain ⟨u,one,rest⟩ := unpack rest
  obtain ⟨q,direct,rest⟩ := unpack rest
  obtain ⟨z,ran,rest⟩ := unpack rest
  obtain ⟨_,order,rest⟩ := unpack rest
  obtain ⟨_,success,rest⟩ := unpack rest
  obtain ⟨_,clean,last⟩ := unpack rest
  cases last
  exact ⟨i,v,s,t,u,q,z,(wait_once e).1,assigned,async,helper,first one,rfl,
    (wait_once e).2,closed b u,direct,ResourceQueue.drained ran,
    gate.mp order,gate.mp success,List.isEmpty_iff.mp (guarded clean),rfl⟩

end JsProof.Test262.UsingConstant
