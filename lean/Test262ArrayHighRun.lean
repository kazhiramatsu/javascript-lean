import Test262ArrayHighCheck

/-!
Method failures in the throw assertions must arise in preparation,
with zero endpoint or copy actions. Successful calls use the complete
unbounded execution relation for the captured sparse work schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHigh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open ArrayReserve (Size)
set_option exponentiation.threshold 4096
open ArrayReserve (Memory Locals src target ctor proto handler trap numeric)
open Iteration

def capture (s : State) (h : Memory) (v : V) : Capture → State
  | .discard => {s with heap := h}
  | .result => {s with heap := h, result := some v}
  | .value => {s with heap := h, value := some v}

def blocked (h : Memory) (vs : List V) : Operation → Option Memory
  | .update m => do
    let (.typeError,t) ← ArrayUpdate.prepare edit h ⟨m,.object src,vs⟩ | none
    return t
  | .copied => none

def Failed (h : Memory) (args : List V) (t : Memory) : Operation → Prop
  | .update m =>
    ArrayUpdate.prepare edit h ⟨m,.object src,args⟩ = some (.typeError,t) ∧
    ArrayUpdate.Executes edit h ⟨m,.object src,args⟩ (.typeError,t) 0
  | .copied => False

theorem failed {h t : Memory} {args : List V} {op : Operation}
    (ok : blocked h args op = some t) : Failed h args t op := by
  cases op with
  | copied => cases ok
  | update =>
    obtain ⟨⟨status,_⟩,done,e⟩ := unpack ok
    cases status <;> cases e
    exact ⟨done,.typeError done⟩

def step (s : State) : Command → Option State
  | .assign a => do
    guard (decide (s.heap.extra.form = .data))
    let v ← a.eval
    let h ← write s.heap src lengthKey v
    return {s with heap := h}
  | .invoke op args k => do
    let vs ← values args
    let (.normal v,t) ← op.run s.heap vs | none
    return capture s t v k
  | .throws op args => do
    let vs ← values args
    let h ← blocked s.heap vs op
    return {s with heap := h}
  | .check p a => do
    let v ← check s p
    let x ← a.eval
    guard (decide (v = x))
    return s
  | .compare xs => do
    let vs ← values xs
    guard (compareResult s vs)
    return s

inductive Step (s : State) : Command → State → Prop where
  | write : s.heap.extra.form = .data → Denotes a v → Written s.heap src lengthKey v h →
      Step s (.assign a) {s with heap := h}
  | normal : Many args vs → op.Executed s.heap vs (.normal v,t) →
      Step s (.invoke op args k) (capture s t v k)
  | error : Many args vs → Failed s.heap vs t op →
      Step s (.throws op args) {s with heap := t}
  | same : Observed s p v → Denotes a v → Step s (.check p a) s
  | all : Many xs vs → Compared s vs → Step s (.compare xs) s

theorem stepped {s t : State} {c : Command} (ok : step s c = some t) : Step s c t := by
  cases c with
  | assign =>
    obtain ⟨_,safe,rest⟩ := unpack ok
    obtain ⟨_,v,rest⟩ := unpack rest
    obtain ⟨_,put,e⟩ := unpack rest
    cases e
    exact .write (of_decide_eq_true (guarded safe)) (denotes v) (written put)
  | invoke =>
    obtain ⟨_,eval,rest⟩ := unpack ok
    obtain ⟨⟨status,_⟩,done,e⟩ := unpack rest
    cases status <;> cases e
    exact .normal (many eval) (Operation.run_iff.mp done)
  | throws =>
    obtain ⟨_,eval,rest⟩ := unpack ok
    obtain ⟨_,fail,e⟩ := unpack rest
    cases e
    exact .error (many eval) (failed fail)
  | check =>
    obtain ⟨_,hit,rest⟩ := unpack ok
    obtain ⟨_,literal,rest⟩ := unpack rest
    obtain ⟨_,equal,e⟩ := unpack rest
    cases e
    cases of_decide_eq_true (guarded equal)
    exact .same (observed hit) (denotes literal)
  | compare =>
    obtain ⟨_,eval,rest⟩ := unpack ok
    obtain ⟨_,matchesArray,e⟩ := unpack rest
    cases e
    exact .all (many eval) (compared (guarded matchesArray))

def run (s : State) : List Command → Option State
  | [] => some s
  | c::cs => do run (← step s c) cs

inductive Steps : State → List Command → State → Prop where
  | done : Steps s [] s
  | next : Step s c t → Steps t tail z → Steps s (c::tail) z

theorem executed {s t : State} {cs : List Command} (ok : run s cs = some t) : Steps s cs t := by
  induction cs generalizing s with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := unpack ok
    exact .next (stepped first) (ih rest)
end JsProof.Test262.ArrayHigh
