import Test262IteratorStreamCalls

/-!
The callback registry associates each allocation with its own frame
parameters and assertion body. A reduce seed is evaluated only when
present. A call can capture a fresh helper, consume an iterator
immediately, or throw before the first step.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

open Iteration.Guard (Need Limit Prepared Entered)
open IteratorTrace (required expose)

structure Inputs where
  env : Env
  heap : Memory
  arg : V
  seed : Option V := none

def argument (env : Env) (h : Memory) : Argument → Option Inputs
  | .none => some ⟨env,h,.undef,none⟩
  | .limit n => some ⟨env,h,.primitive (.number n),none⟩
  | .callback f seed => do
    let (id,t) := h.allocate {}
    let captured := {env with callbacks := (id,f)::env.callbacks}
    let init ← match seed with
      | none => some none
      | some x => (value t [] x).map some
    return ⟨captured,t,.object id,init⟩

def eager (env : Env) (h : Memory) (r : Record) (op : Iteration.Eager.Op) : Option Response :=
  (Iteration.Eager.drive (ops env) r h ⟨op,0⟩ 24).map expose

theorem eager_iff {env h r op out} :
    eager env h r op = some out ↔
    ∃ n z, n ≤ 24 ∧ Iteration.Eager.Reaches (ops env) r h ⟨op,0⟩ n z ∧ out = expose z := by
  constructor
  · intro ok
    unfold eager at ok
    cases got : Iteration.Eager.drive (ops env) r h ⟨op,0⟩ 24 with
    | none => rw [got] at ok; cases ok
    | some z =>
      rw [got] at ok
      cases ok
      obtain ⟨n,le,trace⟩ := Iteration.Eager.drive_iff.mp got
      exact ⟨n,z,le,trace,rfl⟩
  · rintro ⟨_,_,le,trace,rfl⟩
    rw [eager,trace.run le]
    rfl

def start (args : Inputs) (h : Memory) (r : Record) (m : Method) (k : Option Limit) :
    Option Response := do
  if m.suspends then
    IteratorTrace.start h r args.seed m args.arg k
  else
    let op ← match m,args.arg with
      | .every,.object fn => some (Iteration.Eager.Op.every fn)
      | .some,.object fn => some (.someTrue fn)
      | .find,.object fn => some (.find fn)
      | .forEach,.object fn => some (.forEach fn)
      | .reduce,.object fn => some (.reduce fn args.seed)
      | .toArray,_ => some (.collect [])
      | _,_ => none
    eager args.env h r op

def after (args : Inputs) (m : Method) : Prepared Cell → Option Response
  | (.normal (k,r),t) => start args t r m k
  | (.typeError,t) => some (.typeError,t)
  | (.throwValue e,t) => some (.throwValue e,t)

abbrev Reply := Env × Response

def invoke (env : Env) (h : Memory) (i : ObjectId) (m : Method) (a : Argument) :
    Option Reply := do
  guard (decide (staticRead h i (key m.label) = some (.object m.id)))
  let args ← argument env h a
  let ready ← Iteration.Guard.enter (context args.env) .fixed (required m)
    args.heap args.arg (.object i)
  return (args.env,← after args m ready)

def Invoked (env : Env) (h : Memory) (i : ObjectId) (m : Method) (a : Argument) (out : Reply) :=
  Get (call env) h i (key m.label) (.object i) h.nodes.length (.normal (.object m.id),h) ∧
  ∃ args ready, argument env h a = some args ∧ out.1 = args.env ∧
    Entered (context args.env) .fixed (required m) args.heap args.arg (.object i) ready ∧
    after args m ready = some out.2

theorem invoked {env h i m a out} (ok : invoke env h i m a = some out) :
    Invoked env h i m a out := by
  obtain ⟨_,test,rest⟩ := unpack ok
  obtain ⟨args,hit,rest⟩ := unpack rest
  obtain ⟨ready,entered,rest⟩ := unpack rest
  obtain ⟨z,finished,eq⟩ := unpack rest
  cases eq
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded test)) (call env),
    args,ready,hit,rfl,Iteration.Guard.enter_iff.mp entered,finished⟩

def applyCall (env : Env) (h : Memory) (i : ObjectId) : Call → Option Reply
  | .request q => do return (env,← access env h i (IteratorTrace.property q))
  | .invoke m a => invoke env h i m a
end JsProof.Test262.IteratorStream
