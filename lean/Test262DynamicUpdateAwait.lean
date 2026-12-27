import Test262DynamicUpdateRead
import Test262DynamicErroredSeries

/-!
Resume the async function only after each requested module has executed. The first observation precedes even the allocation of the nested promise. The consumer invokes the captured closure before its namespace can fulfill the second await. Success requires an actual change of the live binding and all three source assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUpdate
open Values
open DynamicActive (Batch Tasks)
open DynamicAwaitLiteral (Advanced result)
open Objects.Assign (bind_some_iff)
open ModuleLive (member)

-- Split the shared import-and-await transition at the actual host
-- boundary so that the target module can execute between the two.
def request (b : Batch) (path : Text) := (DynamicActive.submit (.literal path) b).2

def reply (b : Batch) (id : Nat) (early : Bool) (v : Async.Outcome) :
    Option (Batch × Async.Outcome) := do
  let t ← DynamicStreams.rendezvous b.tasks id early () v
  let [((),out)] := t.queue | none
  return ({b with tasks := {t with queue := []}},out)

theorem receives {s} (h : DynamicAwaitLiteral.Ready s) (path : Text)
    (early : Bool) (id : Nat) :
    ∃ t, reply (request s path) s.tasks.fresh early (result id) = some (t,result id) ∧
      Advanced s t path (result id) := by
  obtain ⟨t,done,post⟩ := h.next path early (r := result id) rfl
  rw [DynamicAwaitLiteral.wait,DynamicActive.dispatched] at done
  exact ⟨t,done,post⟩

def agrees (expected : Datum) : Option ModuleLive.Completion → Bool
  | some (.value (.scalar d)) => Harness.same d expected
  | _ => false

structure Snapshot where
  first : First
  second : Last
  calls : Batch
  main : Async.Value
  notices : List (List Async.Value)
  listener : Tasks
  deriving Repr

def run (q : Program) (p : Provider) (c : Consumer) (left right : Bool) : Option Snapshot := do
  let (i,a) ← DynamicActive.capability (.literal q.path) ⟨false,false⟩ {}
  let first ← beginProvider p
  let (b,.fulfilled (.object 0)) ← reply a i left (result 0) | none
  guard (agrees q.before (member p.db first.locals p.field (.space p.name)))
  let (j,d) ← enter p first b
  let second ← consume first c
  let (e,.fulfilled (.object 1)) ← reply d j right (result 1) | none
  guard (agrees q.after (member p.db second.first p.field (.space p.name)))
  guard (agrees q.result (member c.db second.second "default" (.space c.name)))
  let (notices,listener) ← DynamicErrored.notify
  return ⟨first,second,e,.scalar .undef,notices,listener⟩

structure Accepted (q : Program) (p : Provider) (c : Consumer) (s : First) (u : Last) : Prop where
  setup : beginProvider p = some s
  call : consume s c = some u
  old : Harness.same p.initial q.before = true
  current : Harness.same c.argument q.after = true
  value : Harness.same c.exported q.result = true
  changed : p.initial ≠ c.argument

structure Sequence (q : Program) (p : Provider) (c : Consumer)
    (l r : Bool) (out : Snapshot) : Prop where
  source : Accepted q p c out.first out.second
  deferred : ∃ b, reply (request {} q.path) 0 l (result 0) = some (b,result 0) ∧
    Advanced {} b q.path (result 0) ∧ b.requests = [⟨0,.literal q.path,q.path,[]⟩] ∧
    enter p out.first b = some (1,request b p.path) ∧
    (request b p.path).tasks.lookup 1 = some (.pending []) ∧
    reply (request b p.path) 1 r (result 1) = some (out.calls,result 1) ∧
    Advanced b out.calls p.path (result 1)
  resultValue : out.main = .scalar .undef
  notices : out.notices = [[]]
  quiet : out.listener.queue = [] ∧ out.listener.unhandled = [] ∧
    out.listener.lookup 1 = some (.settled ModuleDynamic.returned)

theorem Accepted.completed {q p c s u} (h : Accepted q p c s u) (l r : Bool) :
    ∃ out, run q p c l r = some out ∧ Sequence q p c l r out := by
  have ready := begun h.setup
  have applied := applied ready h.call
  obtain ⟨b,first,one⟩ := receives DynamicAwaitLiteral.start q.path l 0
  obtain ⟨e,second,two⟩ := receives one.quiet p.path r 1
  have count : b.tasks.fresh = 1 := one.count
  have call := ready.called b
  change enter p s b = some (b.tasks.fresh, request b p.path) at call
  rw [count] at call second
  let listeners := (DynamicErrored.notify.getD ([],{})).2
  refine ⟨⟨s,u,e,.scalar .undef,[[]],listeners⟩,?_,h,
    ⟨b,first,one,one.request,call,?_,second,two⟩,rfl,rfl,⟨rfl,rfl,rfl⟩⟩
  · unfold run
    refine bind_some_iff.mpr ⟨_,DynamicActive.dispatched _ _ _,?_⟩
    refine bind_some_iff.mpr ⟨_,h.setup,?_⟩
    refine bind_some_iff.mpr ⟨_,first,?_⟩
    rw [ready.access,agrees,h.old]
    refine bind_some_iff.mpr ⟨(),rfl,?_⟩
    refine bind_some_iff.mpr ⟨_,call,?_⟩
    refine bind_some_iff.mpr ⟨_,h.call,?_⟩
    refine bind_some_iff.mpr ⟨_,second,?_⟩
    rw [applied.current,applied.result,agrees,agrees,h.current,h.value]
    rfl
  · rw [← count]
    exact b.tasks.allocated

end JsProof.Test262.DynamicUpdate
