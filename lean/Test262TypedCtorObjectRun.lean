import Test262TypedCtorObjectCall

/-!
The argument, result, buffer and iterator have separate identities.
Conversion runs even if a later assertion ignores a cell. Store the
primitives with the captured position. The shared operation model
can then be transported to every element width in this family.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End Phase)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open Iteration
open GeneratorControl (Flow)

def install (s : State) (w : Witness) : Option State := do
  guard s.place.isNone
  let some n := w.view.fixed | none
  return {s with place:=some ⟨w.id,w.view.buffer,n⟩,events:=.allocated n :: s.events}

def storeValue (h : Memory) (i : Nat) (v : V) (d : Datum) :=
  emit {h with extra:={h.extra with raw:=h.extra.raw.concat d}} (.write i v)

def put (s : Source) (h : Memory) (target i : Nat) (v : V) :
    Option (Outcome State Unit) := do
  let a ← h.extra.place
  guard (decide (target = a.target ∧ i = h.extra.raw.length ∧ i < a.count))
  let (.normal (.primitive d),g) ← Conversion.Exotic.run (methods s)
    Symbols.Constant.toPrimitive.id h (some .number) v | none
  let .normal _ ← TypedArrayWrite.scalar s.big d | none
  return (.normal (),storeValue g i v d)

def ops (s : Source) : TypedArrays.ObjectInput.Ops State where
  hooks := ⟨call s,callable⟩
  length := size s
  put := put s
  attach := install

def invoke (s : Source) := evaluate (ops s) .int8 request 40 (initial s)

theorem width (s : Source) (e : Element) : Compatible (ops s) .int8 e :=
  fun _ _ _ => rfl

structure Positioned (s : Source) (h : Memory) (target i : Nat) (v : V)
    (r : Objects.Completion Unit) (t : Memory) : Prop where
  location : ∃ a, h.extra.place = some a ∧ target = a.target ∧ i = h.extra.raw.length ∧ i < a.count
  coercion : ∃ d g x, Conversion.Exotic.Converts (methods s) Symbols.Constant.toPrimitive.id h
    (some .number) v (.normal (.primitive d),g) ∧
    TypedArrayWrite.scalar s.big d = some (.normal x) ∧ t = storeValue g i v d
  done : r = .normal ()

theorem positioned {s h target i v r t} (ok : put s h target i v = some (r,t)) :
    Positioned s h target i v r t := by
  obtain ⟨a,place,rest⟩ := unpack ok
  obtain ⟨_,inside,rest⟩ := unpack rest
  obtain ⟨⟨phase,g⟩,raw,rest⟩ := unpack rest
  cases phase with
  | normal value =>
    cases value with
    | primitive d =>
      obtain ⟨rc,cast,last⟩ := unpack rest
      cases rc with
      | normal x =>
        cases last
        exact ⟨⟨a,place,of_decide_eq_true (guarded inside)⟩,
          ⟨d,g,x,Conversion.Exotic.run_iff.mp raw,cast,rfl⟩,rfl⟩
      | _ => cases last
    | _ => cases rest
  | _ => cases rest

def Source.raw : Source → Column
  | .cut p => [small p.left,small p.middle,small p.right]
  | .arrayLike a b => [small a,small b]
  | .generator _ a b => [a,b]
  | .sparse n s => [.null,.undef,small n,.text s,.number .nan]

def Source.order : Source → List Event
  | .cut p =>
    [.opened,.item (some (number p.left)),.item (some (.object TypedFromTruncate.box)),
     .item (some (number p.right)),.item none,.allocated 3,
     .write 0 (number p.left),.cut p.truncate,.write 1 (.object TypedFromTruncate.box),
     .write 2 (number p.right)]
  | .generator _ a b =>
    [.opened,.item (some (.primitive a)),.item (some (.primitive b)),.item none,
     .allocated 2,.write 0 (.primitive a),.write 1 (.primitive b)]
  | .arrayLike a b =>
    [.length 2,.allocated 2,.write 0 (number a),.write 1 (number b)]
  | .sparse x s =>
    [.length 5,.allocated 5,.write 0 (.primitive .null),.write 1 .undef,
     .write 2 (number x),.write 3 (.primitive (.text s)),.write 4 (.primitive (.number .nan))]
end JsProof.Test262.TypedCtorObject
