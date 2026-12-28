import Test262ArrayOffsetRealm

/-!
An assignment to f.length is evaluated, even though a subsequent
call passes a different object. The assignment and the receiver
construction are sequenced and neither accesses the other length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value elements)
open IteratorCells.Id (root source control expected arrayProto arrayCtor repeated global)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayThis.Read (bool returned)
open ArrayPrepare (functionProto callId)
open ArrayPrepare.Read (small functionBody assertTrue)
open IteratorMutate (setValue assigned)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName)
open ArrayZero (Width arrayText joinId intrinsic ownNumber ownText inheritedNumber)

def auxiliary (h : Memory) : Width → Option (V × Memory)
  | .primitive d => some (.primitive d,h)
  | .textObject _ =>
    let (f,u) := h.allocate ArrayHost.freshFn
    let (i,t) := u.allocate (plain.put Conversion.toStringKey (.fresh (.object f)))
    some (.object i,t)
  | _ => none

def Aux.globals (w : Size) := variableSlot w.globals savedKey .undef

def Aux.setup (a : Aux) (w : Size) : Option Pair := do
  let parent ← Arrays.construct (some arrayProto) (a.args.map Value.primitive)
  let h := w.realm parent (Aux.globals w)
  guard (checkedField h arrayCtor (key "prototype") (.object arrayProto))
  let (i,t) ← ArrayInherited.child h
  let (x,u) ← auxiliary t a.length
  let z ← setValue u i lengthKey x
  let _ ← z.node i
  return z.allocate (table w [])

def setup (w : Size) : Receiver → Option Pair
  | .table _ xs => some (source,record w xs)
  | .position => do return (source,← regexp w)
  | .saved (some a) => a.setup w
  | .saved none => some (source,w.realm (table w []) (Aux.globals w))

def choose (r : Receiver) (base : ObjectId) (h : Memory) (q : Trial) : Option Pair :=
  match r with
  | .position => direct h q.items
  | _ => some (base,h)

variable {a : Aux} {w : Size} {i : ObjectId} {h : Memory}

theorem distinct_receiver (ok : a.setup w = some (i,h)) :
    ∃ parent j t x u z, Arrays.Constructs (some arrayProto)
        (a.args.map Value.primitive) (some parent) ∧
      ArrayInherited.child (w.realm parent (Aux.globals w)) = some (j,t) ∧
      auxiliary t a.length = some (x,u) ∧
      Set IteratorCells.invoke u j lengthKey x (.object j) u.nodes.length (.normal true,z) ∧
      z.node i = none ∧ i ≠ j ∧ h.node i = some (table w []) ∧ h.node j = z.node j := by
  obtain ⟨_,made,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,child,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,got,rest⟩ := unpack rest
  obtain ⟨z,write,rest⟩ := unpack rest
  obtain ⟨_,live,done⟩ := unpack rest
  cases done
  have absent := z.allocate_fresh (table w [])
  refine ⟨_,_,_,_,_,_,Arrays.construct_iff.mp made,child,got,assigned write,absent,?_,
    z.node_allocate (table w []),(Heap.allocate_preserves live (table w [])).trans live.symm⟩
  intro eq
  change z.node z.nodes.length = none at absent
  rw [eq,live] at absent
  cases absent

theorem length_literal (ok : a.setup w = some (i,h)) :
    ∃ o, h.node i = some o ∧ o.own lengthKey = some (.fresh w.raw) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hit,_⟩ := distinct_receiver ok
  exact ⟨_,hit,Object.own_put ..⟩
end JsProof.Test262.ArrayOffset
