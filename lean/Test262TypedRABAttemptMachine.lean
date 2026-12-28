import Test262TypedRABAttemptRead
import Test262TypedRABCallbackTarget

/-!
A direct typed loop never skips an invalid index. Use the shared Frame
for the first-call test, conversion to a byte length and the resulting
tracking view. The private sink retains map or filter inputs in order.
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

structure State where
  indices : List Datum := []
  output : List Datum := []

abbrev Memory := Heap State

def project (h : Memory) : IteratorResizeCallback.Memory :=
  ⟨h.nodes,⟨!h.extra.indices.isEmpty,h.extra.indices⟩⟩

-- Reserve a private sink distinct from both the callback and the receiver.
def before (q : Frame) : Memory := ⟨q.before.nodes ++ [({} : Object)],{}⟩

def afterCall (z : Trail State) : Trail IteratorResizeCallback.State :=
  ⟨z.result,project z.heap,z.events⟩

def invoke (q : Frame) (h : Memory) (arg : Invocation) : Option (Outcome State V) := do
  let (ans,u) ← q.invoke (project h) arg
  return (ans,⟨u.nodes,⟨u.extra.logRev,h.extra.output⟩⟩)

def collect (h : Memory) (i : Nat) (v : V) : Option (Outcome State Unit) := do
  guard (decide (i = h.extra.output.length))
  let .primitive d := v | none
  return (.normal (),{h with extra:={h.extra with output:=d::h.extra.output}})

def read (q : Frame) (h : Memory) (i : Nat) : Option V :=
  some ((q.plan.read false (project h) i).getD .undef)

def machine (q : Frame) : Plan State :=
  ⟨⟨read q,invoke q,collect⟩,q.method,owner,q.input.nodes.length,
    q.request.extra,q.size,q.before.nodes.length⟩

def run (q : Frame) := (machine q).run (before q)

variable {q : Frame} {h t : Memory} {z : Trail State} {e : Element} {bound : Nat}
    {b u : Block}

theorem recorded {i v out} (ok : collect h i v = some out) :
    i = h.extra.output.length ∧ ∃ d, v = .primitive d ∧
      out = (.normal (),{h with extra:={h.extra with output:=d::h.extra.output}}) := by
  obtain ⟨_,yes,rest⟩ := unpack ok
  refine ⟨of_decide_eq_true (guarded yes),?_⟩
  cases v with
  | primitive d => cases rest; exact ⟨d,rfl,rfl⟩
  | _ => cases rest

theorem invoked {arg v} (ok : invoke q h arg = some (v,t)) :
    ∃ idx, arg.callback = q.callback ∧ indexArg q.method.folds arg.args = some idx ∧
      v = .normal (q.attempt.answer.value idx) ∧ t.extra.indices = idx::h.extra.indices ∧
      t.extra.output = h.extra.output := by
  obtain ⟨⟨ret,s⟩,ran,eq⟩ := unpack ok
  obtain ⟨i,cb,args,equal⟩ := IteratorAttempt.invoked (q:=q) ran
  cases equal
  cases eq
  exact ⟨i,cb,args,rfl,rfl,rfl⟩

theorem transition (both : Physical q e bound b u) {arg v}
    (ok : invoke q h arg = some (v,t)) :
    phase b u (project t) = u ∧
    (if h.extra.indices = [] then
      Resizable.Resize 0 (phase b u (project h)) (q.attempt.size * e.bytes)
        q.allowed (q.allowed,phase b u (project t))
     else phase b u (project t) = phase b u (project h)) := by
  obtain ⟨i,_,_,_,next,_⟩ := invoked ok
  have used : phase b u (project t) = u := by
    rw [phase,project]
    dsimp only
    rw [next]
    rfl
  refine ⟨used,?_⟩
  rw [used]
  cases seen : h.extra.indices with
  | nil =>
    rw [ite_eq_left rfl,phase,project]
    dsimp only
    rw [seen]
    exact both.attempt
  | cons x xs =>
    rw [ite_eq_right (by intro bad;cases bad),phase,project]
    dsimp only
    rw [seen]
    rfl

theorem checked (bound : q.size ≤ 3) (ok : run q = some z) :
    Traversal (machine q) (before q) (machine q).loop.begin 0 z ∧ z.events.length ≤ q.size :=
  TypedArrays.Callback.checked (q:=machine q) (Nat.le_trans bound (by decide)) ok

theorem read_slot (both : Physical q e bound b u) (num : (format e).big = false)
    (le : Bool) (h : Memory) (i : Nat) :
    (machine q).hooks.get h i =
      some ((concrete tracking e le (phase b u (project h)) i).getD .undef) := by
  rw [both.read num]
  rfl

theorem visited (both : Physical q e bound b u) (num : (format e).big = false)
    (le : Bool) {event : ArrayCallback.Event}
    (ok : Traversal (machine q) (before q) (machine q).loop.begin 0 z) (mem : event ∈ z.events) :
    ∃ h pos progress, pos < q.size ∧ event = (machine q).event progress ((machine q).index pos)
      ((concrete tracking e le (phase b u (project h)) ((machine q).index pos)).getD .undef) := by
  obtain ⟨h,i,s,x,small,get,record⟩ := TypedArrays.Callback.visited ok mem
  rw [read_slot both num le] at get
  cases get
  exact ⟨h,i,s,small,record⟩
end JsProof.Test262.TypedRABAttempt
