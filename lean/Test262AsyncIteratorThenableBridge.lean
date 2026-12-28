import Test262AsyncIteratorThenableAssimilateLaws

/-!
Only the Async-from-Sync path calls IteratorClose on failure of a
wrapped value. That close takes place in the adapter reaction, before
the public next capability rejects. Its completion retains exactly
the wrapped reason even if the close operation itself were abrupt.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

open AsyncIteratorCopy (request)

def submit (s : World) (subject : Nat) (a : Active) (x : V) : Option World := do
  guard s.active.isNone
  let (id,t) := allocate s
  let t := {t with active:=some id,log:=s.log ++ [.submit id request,
    .operation (.call request),.operation .readDone,.operation .readValue]}
  let (src,t) ← wrap t a x
  let t ← waitOn t src id (.step .unwrap)
  waitOn t id subject (.step .next)

def launch (s : World) (subject : Nat) (r : Request) : Option World := do
  let initial ← setup r
  let (x,a) ← first initial
  let t := store s a
  match a.route with
  | .element _ =>
    let (src,u) ← wrap t a x
    waitOn u src subject (.step .element)
  | _ => submit t subject a x

def generatorEnd := AsyncFromSync.Method.object (.values true (.plain .undef))

def closeGenerator (s : World) (a : Active) (state : GeneratorControl.State) :
    Option World := do
  let .object fn ← Indexed.read a.heap source returnKey | none
  guard (decide (fn = returnMethod))
  let t ← Producer.finish state
  let u := store s {a with heap:={a.heap with nodes:=t.memory.heap.nodes},route:=.generated t}
  return replace u {u.extra.state with closed:=s.extra.state.closed+1}

def close (s : World) : Option (AsyncFromSync.Method × World) := do
  let a ← s.extra.state.current
  match a.route with
  | .element _ => none
  | .iterator i _ =>
    let .primitive .undef ← Indexed.read a.heap i returnKey | none
    return (.absent,s)
  | .generated state => return (generatorEnd,← closeGenerator s a state)

def failure (m : AsyncFromSync.Method) (reason : Payload) :=
  AsyncFromSync.onFailure {next:=.absent,leave:=m} .next false reason

def reject (s : World) (id : Nat) (reason : Payload) : Option World := do
  let (m,t) ← close s
  let step := failure m reason
  AsyncFromSync.drive id step.result t step.events

def unwrap (s : World) (id : Nat) (o : Async.Outcome) : Option World := do
  guard (s.active = some id)
  match o with
  | .fulfilled (.object 0) => AsyncFromSync.drive id (.item .saved false) s []
  | .rejected (.testError 0) => reject s id .testError
  | .rejected (.scalar .undef) => reject s id .undef
  | _ => none

theorem keeps_error (m : AsyncFromSync.Method) (reason : Payload) :
    failure m reason = ⟨(AsyncFromSync.cleanup m).1,.reject reason⟩ :=
  AsyncFromSync.onFailure_exact (i:={next:=.absent,leave:=m}) (op:=.next) (d:=false) (e:=reason)

theorem no_result_read (reason : Payload) :
    failure generatorEnd reason =
      ⟨[.close,.get .leave,.call ⟨.leave,none⟩],.reject reason⟩ := rfl

theorem call_once {s t a gen} (ok : closeGenerator s a gen = some t) :
    Indexed.read a.heap source returnKey = some (.object returnMethod) ∧
    t.extra.state.closed = s.extra.state.closed+1 ∧
    ∃ u o i v, GeneratorControl.Invoked gen Producer.leave (o,u) ∧
      o.output = .answer i v true ∧
      t.extra.state.current = some {a with heap:={a.heap with nodes:=u.memory.heap.nodes},route:=.generated u} := by
  obtain ⟨f,read,ok⟩ := unpack ok
  cases f with
  | object fn =>
    obtain ⟨_,test,rest⟩ := unpack ok
    obtain ⟨u,run,rest⟩ := unpack rest
    cases rest
    have eq := of_decide_eq_true (guarded test)
    subst fn
    obtain ⟨o,i,v,call,done⟩ := Producer.closed run
    exact ⟨read,rfl,u,o,i,v,call,done,rfl⟩
  | _ => cases ok
end JsProof.Test262.AsyncIteratorThenable
