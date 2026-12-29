import Test262IteratorInputsArgs

/-! Method entry is shared by bound calls, .call and ordinary
method calls. The eager driver returns no result on fuel exhaustion.
In particular, an invalid callback cannot be accepted just because
the driver ran out of steps. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInputs
open Objects
open GeneratorMeta (V)
open Iteration (Record)
open Iteration.Guard (Limit Prepared Context Entered)
open Iteration.Eager (Op Reaches drive drive_iff)
open IteratorPlan (Method)
open IteratorTrace (Memory Cell Response required expose)
open Assignment.Closing (Hooks)

def operation (seed : Option V) : Method → V → Option Iteration.Eager.Op
  | .every,.object fn => some (.every fn)
  | .some,.object fn => some (.someTrue fn)
  | .find,.object fn => some (.find fn)
  | .forEach,.object fn => some (.forEach fn)
  | .reduce,.object fn => some (.reduce fn seed)
  | .toArray,_ => some (.collect [])
  | _,_ => none

def eager (ops : Hooks Cell) (h : Memory) (r : Record) (op : Iteration.Eager.Op) (fuel : Nat) : Option Response :=
  (drive ops r h ⟨op,0⟩ fuel).map expose

theorem eager_iff {ops h r op fuel out} :
    eager ops h r op fuel = some out ↔
    ∃ n z, n ≤ fuel ∧ Reaches ops r h ⟨op,0⟩ n z ∧ out = expose z := by
  constructor
  · intro ok
    obtain ⟨z,got,rfl⟩ := Assign.map_some ok
    obtain ⟨n,le,trace⟩ := drive_iff.mp got
    exact ⟨n,z,le,trace,rfl⟩
  · rintro ⟨_,_,le,trace,rfl⟩
    rw [eager,trace.run le]
    rfl

def resume (ops : Hooks Cell) (m : Method) (arg : V) (seed : Option V) (fuel : Nat) :
    Prepared Cell → Option Response
  | (.normal (k,r),t) => do
    if m.suspends then
      IteratorTrace.start t r seed m arg k
    else
      let op ← operation seed m arg
      eager ops t r op fuel
  | (.typeError,t) => some (.typeError,t)
  | (.throwValue e,t) => some (.throwValue e,t)

inductive Resumed (ops : Hooks Cell) (m : Method) (arg : V) (seed : Option V) (fuel : Nat) :
    Prepared Cell → Response → Prop where
  | deferred : m.suspends = true → IteratorTrace.start t r seed m arg k = some out →
      Resumed ops m arg seed fuel (.normal (k,r),t) out
  | consumed : m.suspends = false → operation seed m arg = some op → n ≤ fuel →
      Reaches ops r t ⟨op,0⟩ n z → Resumed ops m arg seed fuel (.normal (k,r),t) (expose z)
  | failed : Resumed ops m arg seed fuel (.typeError,t) (.typeError,t)
  | thrown : Resumed ops m arg seed fuel (.throwValue e,t) (.throwValue e,t)

theorem resumed {ops m arg seed fuel ready out}
    (ok : resume ops m arg seed fuel ready = some out) : Resumed ops m arg seed fuel ready out := by
  obtain ⟨tag,t⟩ := ready
  cases tag with
  | normal p =>
    obtain ⟨k,r⟩ := p
    rw [resume] at ok
    split at ok
    · exact .deferred (by assumption) ok
    · obtain ⟨op,selected,drove⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,_,le,trace,rfl⟩ := eager_iff.mp drove
      exact .consumed (by exact Bool.eq_false_iff.mpr (by assumption)) selected le trace
  | typeError => cases ok; exact .failed
  | throwValue => cases ok; exact .thrown

def dispatch (c : Context Cell) (fuel : Nat) (m : Method)
    (h : Memory) (self arg : V) (seed : Option V) : Option Response := do
  let ready ← Iteration.Guard.enter c .fixed (required m) h arg self
  resume c.hooks m arg seed fuel ready

def Dispatched (c : Context Cell) (fuel : Nat) (m : Method)
    (h : Memory) (self arg : V) (seed : Option V) (out : Response) : Prop :=
  ∃ ready, Entered c .fixed (required m) h arg self ready ∧ Resumed c.hooks m arg seed fuel ready out

theorem dispatched {c fuel m h self arg seed out}
    (ok : dispatch c fuel m h self arg seed = some out) : Dispatched c fuel m h self arg seed out := by
  obtain ⟨ready,entered,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨ready,Iteration.Guard.enter_iff.mp entered,resumed done⟩

end JsProof.Test262.IteratorInputs
