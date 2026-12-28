import Test262AsyncIteratorThenableWrite

/-!
For the array comparison the single component is compared by
identity. For finally a successful assertion preserves the previously
thrown undefined. asyncTest then forwards that rejection to $DONE
with one undefined argument, distinguishable from a successful
zero-argument completion even though both print the success marker.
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

def approved (s : World) := replace s {s.extra.state with compared:=true}

def observe (s : World) (dst : Nat) (check : Check) (out : Async.Outcome) :
    Option World := do
  guard (out = delivered)
  let a ← s.extra.state.current
  let .primitive (.number n) ← Indexed.read a.heap a.target lengthKey | none
  guard (n = Number.ofNat 1)
  let .object obj ← Indexed.read a.heap a.target (indexKey 0) | none
  guard (obj = expectedObject)
  match check with
  | .count k => guard (s.extra.state.counter = k)
  | .identity => pure ()
  | _ => none
  (approved s).settle dst unit

def cleanup (s : World) (dst n : Nat) (out : Async.Outcome) : Option World := do
  guard (decide (out = emptyThrow))
  let a ← s.extra.state.current
  let .generated gen := a.route | none
  guard (decide (Producer.count gen = some (ArrayFrom.index n)))
  (approved s).settle dst out

def notify (s : World) (dst : Nat) (out : Async.Outcome) : Option World := do
  let .rejected e := out | none
  let t := {s with extra:={s.extra with reports:=s.extra.reports ++ [[e]]}}
  t.settle dst unit

def step (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    Option World := do
  match event with
  | .assimilate body =>
    guard (out = unit)
    invoke s dst src (.object actor) (pair dst) body
  | .unwrap => unwrap s dst out
  | .next => resumeNext s src dst out
  | .element => resumeValue s dst false out
  | .mapped => resumeValue s dst true out
  | .finish => resumeDone s src dst out
  | .compare check => observe s dst check out
  | .cleanup n => cleanup s dst n out
  | .notify => notify s dst out

def model : AsyncIteratorReject.Assertion.Model Request Event Trace := ⟨{},launch,step,some⟩

def engine := AsyncFromSync.engine (AsyncIteratorReject.Assertion.handle model)

def Program.start (p : Program) : Option World := do
  if let .rejects ctor place := p.check then
    return ← AsyncIteratorReject.Assertion.start model [⟨p.request,ctor,place⟩]
  let (main,s) := allocate (α:=Request) (β:=Event) (σ:=Trace) {extra:={state:={}}}
  let (subject,s) := allocate s
  let t ← launch s subject p.request
  match p.check with
  | .cleanup n =>
    let u ← waitOn t subject main (.step (.cleanup n))
    attach u main (.step .notify)
  | _ =>
    let u ← waitOn t subject main (.step (.compare p.check))
    attach u main .report

variable {s t : World} {dst n : Nat} {out : Async.Outcome}

theorem cleanup_returns_throw (ok : cleanup s dst n out = some t) :
    out = emptyThrow ∧ (approved s).settle dst emptyThrow = some t ∧
      ∃ a gen, s.extra.state.current = some a ∧ a.route = .generated gen ∧
        Producer.count gen = some (ArrayFrom.index n) := by
  obtain ⟨_,test,ok⟩ := unpack ok
  obtain ⟨a,found,ok⟩ := unpack ok
  have eq := of_decide_eq_true (guarded test)
  cases eq
  cases kind : a.route with
  | generated gen =>
    rw [kind] at ok
    obtain ⟨_,check,ok⟩ := unpack ok
    exact ⟨rfl,ok,a,gen,found,kind,of_decide_eq_true (guarded check)⟩
  | _ => rw [kind] at ok;cases ok

theorem one_argument {e} (ok : notify s dst (.rejected e) = some t) :
    t.extra.reports = s.extra.reports ++ [[e]] := by
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok;rfl
end JsProof.Test262.AsyncIteratorThenable
