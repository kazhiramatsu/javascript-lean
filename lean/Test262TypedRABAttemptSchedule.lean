import Test262TypedRABAttemptObserve

/-!
Read the typed result from its own destination and use a fresh callback
for the next operation. Only the captured lexical expectations and the
source's live storage persist into the second call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)
open IteratorAttempt (tracking freshBlock Clear Physical phase indexArg)
open IteratorResizeCallback (concrete)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayIndex (converted exactCell Filled)
open TypedSpeciesDefault (fresh fresh_length)
open IteratorAttempt (Ready)
open TypedRABCallback (Creates creates validated)

def Program.first (p : Program) (a : Bool) := p.core.first a
def Program.second (p : Program) (a b : Bool) (z : Trail State) :=
  p.core.second a b (afterCall z)

def Program.schedule (p : Program) (a b : Bool) : Option (Trail State × Trail State) := do
  let env ← (p.first a).writes
  let first ← evaluate (p.first a) p.setup.layout.second a env
  let none := (p.second a b first).writes | none
  let second ← evaluate (p.second a b first) p.setup.layout.second a env
  return (first,second)

structure Success (p : Program) (a b : Bool) (env : Environment) (z w : Trail State) : Prop where
  selected : (p.first a).writes = some env
  shrink : Verified (p.first a) p.setup.layout.second a env z
  inherited : (p.second a b z).writes = none
  grow : Verified (p.second a b z) p.setup.layout.second a env w

variable {p : Program} {a b : Bool} {z w : Trail State}

theorem schedule_iff : p.schedule a b = some (z,w) ↔ ∃ env, Success p a b env z w := by
  constructor
  · intro ok
    obtain ⟨env,selected,ok⟩ := unpack ok
    obtain ⟨first,shrink,ok⟩ := unpack ok
    cases updates : (p.second a b first).writes with
    | some => rw [updates] at ok;cases ok
    | none =>
      rw [updates] at ok
      obtain ⟨_,grow,done⟩ := unpack ok
      cases done
      exact ⟨env,selected,evaluate_iff.mp shrink,updates,evaluate_iff.mp grow⟩
  · rintro ⟨env,yes⟩
    refine repack yes.selected (repack (evaluate_iff.mpr yes.shrink) ?_)
    rw [yes.inherited]
    exact repack (evaluate_iff.mpr yes.grow) rfl

theorem Success.unique {env env' z w z' w'}
    (ok : Success p a b env z w) (other : Success p a b env' z' w') :
    env = env' ∧ z = z' ∧ w = w' := by
  have e := Option.some.inj (ok.selected.symm.trans other.selected)
  subst env'
  have x := ok.shrink.unique other.shrink
  subst z'
  exact ⟨rfl,rfl,ok.grow.unique other.grow⟩

structure Concrete (q : Frame) (e : Element) (limit : Nat)
    (beforeBlock afterBlock : Block) (output : Trail State) : Prop where
  entry : validated (tracking.record e beforeBlock) = .normal (tracking.record e beforeBlock) ∧
    (tracking.record e beforeBlock).length = some q.size
  map : q.method = .map → Creates (tracking.record e beforeBlock) q.size false
  traversal : Traversal (machine q) (before q) (machine q).loop.begin 0 output
  physical : Physical q e limit beforeBlock afterBlock
  reads : ∀ le, ∀ event ∈ output.events,
    ∃ h pos progress, pos < q.size ∧ event = (machine q).event progress ((machine q).index pos)
      ((concrete tracking e le (phase beforeBlock afterBlock (project h))
        ((machine q).index pos)).getD .undef)
  filter : q.method = .filter → Creates (tracking.record e afterBlock)
    output.heap.extra.output.reverse.length false
  stored : ∀ le, BytesRead e le output.heap.extra.output.reverse

theorem concrete_run {q : Frame} {e : Element} {limit beforeBlock afterBlock env}
    (bound : q.size ≤ 3) (num : (format e).big = false)
    (steps : Verified q a b env z) (buffers : Physical q e limit beforeBlock afterBlock) :
    Concrete q e limit beforeBlock afterBlock z := by
  have path := (checked bound steps.path).1
  have entry := buffers.initial.length
  exact ⟨⟨TypedSpeciesDefault.valid_result entry,entry⟩,fun _ => creates _ _ _,
    path,buffers,fun le _ mem => visited buffers num le path mem,
    fun _ => creates _ _ _,bytes num steps.cells⟩

structure Scenario (p : Program) (e : Element) (a b : Bool) (z w : Trail State)
    (env : Environment) (middle last : Block) : Prop where
  outcomes : Success p a b env z w
  receiver : (tracking.view e).offset % e.bytes = 0 ∧ (tracking.view e).Fits (3*e.bytes)
  sample : (p.first a).request.receiver = .object owner ∧
    (p.second a b z).request.receiver = .object owner
  shrink : Concrete (p.first a) e p.setup.capacity (freshBlock e p.setup.capacity) middle z
  grow : Concrete (p.second a b z) e p.setup.capacity middle last w

theorem scenario {e : Element} {env} (ready : Ready p.core)
    (num : (format e).big = false) (ok : Success p a b env z w) :
    ∃ middle last, Scenario p e a b z w env middle last := by
  obtain ⟨middle,shrink⟩ := IteratorAttempt.physical (q:=p.first a)
    (IteratorAttempt.clear e ready.limits.1) (Nat.le_trans ready.limits.2.2.2.1 ready.limits.1)
  obtain ⟨last,grow⟩ := IteratorAttempt.physical (q:=p.second a b z) shrink.finalBlock
    ready.limits.2.2.2.2.2
  exact ⟨middle,last,ok,IteratorResize.construct (Nat.zero_le 3) e,⟨rfl,rfl⟩,
    concrete_run (Nat.le_refl _) num ok.shrink shrink,
    concrete_run (ready.size ..) num ok.grow grow⟩
end JsProof.Test262.TypedRABAttempt
