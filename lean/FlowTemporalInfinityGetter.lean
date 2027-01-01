import FlowTemporalInfinityInstall

/-!
The instrumented conversion has three operations. Check the exotic
hook, read valueOf with the receiver, and call the function returned
by that getter with the same receiver and no arguments. The getter
produces a fresh function. Its local log is carried to the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open NumberHook (ops listen events)
open Objects.Conversion (valueOfKey)
variable {q : Hook} {log : Log}

def noExotic (q : Hook) (fn : ObjectId) (log : Log) : Code S Unit :=
  .action (fun w => do
    let (.normal .undef,_) ← (ops q fn).get (listen w log) q.receiver (.symbol q.symbol) | none
    return ((),w)) "expected an absent @@toPrimitive"

def getter (q : Hook) (fn : ObjectId) (log : Log) : Code S (V × Log) :=
  .action (fun w => do
    let (.normal method,heap) ← (ops q fn).get (listen w log) q.receiver valueOfKey | none
    return ((method,heap.extra),w.push {} none)) "valueOf getter did not return normally"

def callNumber (q : Hook) (fn : ObjectId) (method : V) (log : Log) : Code S (Number × Log) :=
  .action (fun w => do
    let h := listen w log
    let op := ops q fn
    if op.callable h method then
      let (.normal (.primitive (.number n)),after) ← op.call h method (.object q.receiver) [] | none
      return ((n,after.extra),w)
    else none) "valueOf must return a number"

theorem missing (live : NumberHook.Ready q w) (log : Log) :
    Runs sys (noExotic q w.heap.nodes.length log) w () w := by
  rw [noExotic,Runs.action_iff]
  dsimp only [ops]
  rw [get_iff.mp (NumberHook.exoticMissing live log)]
  rfl

theorem accessed (live : NumberHook.Ready q w) (log : Log) :
    Runs sys (getter q w.heap.nodes.length log) w
      (.object w.heap.nodes.length,log ++ [.read q.label]) (w.push {} none) := by
  rw [getter,Runs.action_iff]
  dsimp only [ops]
  rw [get_iff.mp (NumberHook.accessed live log)]
  rfl

theorem called (q : Hook) (w : World S) (log : Log) :
    Runs sys (callNumber q w.heap.nodes.length (.object w.heap.nodes.length) (log ++ [.read q.label]))
      (w.push {} none) (q.result,log ++ events q) (w.push {} none) := by
  rw [callNumber,Runs.action_iff]
  dsimp only [ops]
  rw [ite_eq_left (decide_eq_true (show (Objects.Value.object w.heap.nodes.length) = .object w.heap.nodes.length from rfl)),
    ite_eq_left ⟨rfl,rfl,rfl⟩]
  change some ((q.result,(log ++ [.read q.label]) ++ [.call q.label]),_) = _
  rw [List.append_assoc]
  rfl

def observe (q : Hook) (log : Log) : Code S (Number × Log) :=
  .read fun w =>
    seq (noExotic q w.heap.nodes.length log) <|
      (getter q w.heap.nodes.length log).bind fun result =>
        callNumber q w.heap.nodes.length result.1 result.2

theorem observed (live : NumberHook.Ready q w) (log : Log) :
    Runs sys (observe q log) w (q.result,log ++ events q) (w.push {} none) :=
  .read (seq_iff.mpr ⟨_,missing live log,Runs.bind (accessed live log) (called q w log)⟩)

theorem observe_iff {n : Number} {after : Log} (live : NumberHook.Ready q w) :
    Trace (observe q log) w (n,after) t ↔
      n = q.result ∧ t = w.push {} none ∧ NumberHook.Observed q w log t after := by
  constructor
  · intro ran
    obtain ⟨eq,rfl⟩ := TemporalWorld.deterministic (trace_iff.mp ran) (observed live log)
    cases eq
    exact ⟨rfl,rfl,NumberHook.observed live log⟩
  · rintro ⟨rfl,rfl,h⟩
    rw [(NumberHook.exactLog live h).1]
    exact trace_iff.mpr (observed live log)

end JsProof.Test262.TemporalInfinityComposition
