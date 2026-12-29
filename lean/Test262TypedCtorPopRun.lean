import Test262TypedCtorPopRealm

/-!
The user function computes done before pop and performs pop even
for the final done=true. Its value and done fields are ordinary,
fresh data properties. All reads are against the captured array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedCtorObject (State Memory Event emit answer unsupported small)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open IteratorPlan (staticRead static_get)

def advanced (h : Memory) : Option (Outcome State V) := do
  let .primitive (.number n) ← staticRead h values lengthKey | none
  let done := n.strictEqual (.ofNat 0)
  let .object method ← staticRead h values (key "pop") | none
  guard (decide (method = popFn))
  let (v,t) ← pop h
  if done then
    guard (decide (v = .undef))
    return answer t none
  return answer t (some v)

theorem last_pop {h x} (empty : staticRead h values lengthKey = some (number 0))
    (ok : advanced h = some x) : ∃ t, pop h = some (.undef,t) ∧ x = answer t none := by
  rw [advanced,empty] at ok
  obtain ⟨_,eq,rest⟩ := unpack ok
  cases eq
  obtain ⟨v,slot,rest⟩ := unpack rest
  cases v with
  | object id =>
    obtain ⟨_,_,rest⟩ := unpack rest
    obtain ⟨⟨value,t⟩,step,done⟩ := unpack rest
    have yes : (Number.ofNat 0).strictEqual (.ofNat 0) = true := rfl
    dsimp only [number] at done
    rw [ite_eq_left yes] at done
    obtain ⟨_,check,finish⟩ := unpack done
    rw [of_decide_eq_true (guarded check)] at step
    cases finish
    exact ⟨t,step,rfl⟩
  | _ => cases rest

def call : Calls State := fun f self args h =>
  if f = openIt ∧ self = .object src ∧ args = [] then
    (.normal (.object iter),emit h .opened)
  else if f = replacement ∧ self = .object iter ∧ args = [] then
    (advanced h).getD (unsupported h)
  else unsupported h

def ops : TypedArrays.ObjectInput.Ops State :=
  {TypedCtorObject.ops (.arrayLike 0 0) with
    hooks:=⟨call,fun _ i => decide (i = openIt ∨ i = replacement)⟩
    length:=fun _ _ => none}

theorem width (e : Element) : Compatible ops .int8 e := fun _ _ _ => rfl
def invoke (p : Program) := evaluate ops .int8 request 52 (initial p)

def writes : Nat → List Nat → List Event
  | _,[] => []
  | i,x::xs => .write i (number x) :: writes (i+1) xs

def order (p : Program) :=
  let xs := p.values.reverse
  let last := Event.item none :: Event.allocated xs.length :: writes 0 xs
  Event.opened :: xs.foldr (fun n tail => Event.item (some (number n)) :: tail) last

def raw (p : Program) := p.values.reverse.map small
def expected (p : Program) := p.expected.map small

abbrev Completed (p : Program) (z : End State) (a : Place) :=
  z.phase = .result ∧ z.status = .normal (.object a.target) ∧
  z.heap.extra.bad = false ∧ z.heap.extra.events.reverse = order p ∧
  z.heap.extra.raw = raw p ∧ a.count = p.length ∧ (raw p).length = p.length ∧
  p.values.length = p.length ∧ p.length ≤ 5 ∧
  z.heap.node values = some (arrayObj []) ∧ z.heap.node src = some (arrayObj [p.arg]) ∧
  z.heap.node holder = some (holderObj replacement) ∧
  a.target = (initial p).nodes.length ∧ TypedCtorObject.Shape z.heap a.target
end JsProof.Test262.TypedCtorPop
