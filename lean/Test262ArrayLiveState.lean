import Test262ArrayLiveFreeze

/-!
Initialize the projected global bindings. In the prototype example
the original parent length is saved before its update. The array
literal receives its own length after the parent assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayDelete.Read (location cbHeader)
open ArrayOrder (Monitor)

def wrapperId := 25
def savedKey := key "storeProtoLength"
def valKey := key "val"

def globals (a : Action) : Object :=
  match a with
  | .mark c =>
    let g := variableSlot plain (key c.name) (flag c.initial)
    if c.answer.isSome then variableSlot g valKey .undef else g
  | .freeze true => variableSlot plain (key "foo") (.object wrapperId)
  | .size .. => variableSlot plain savedKey .undef
  | .track n _ =>
    let g := variableSlot plain (key "toIndex") (.object control)
    variableSlot g ArrayOrder.calledKey (num n)
  | _ => plain

def Program.base (p : Program) :=
  let h := installed p.method plain (literal []) (globals p.action)
  (h.setNode methodId (callable p.method)).allocate {prototype:=some functionProto}
    |>.2

def resize (h : Memory) (n : Nat) : Option Memory := do
  guard (decide (n ≤ Arrays.maxLength))
  let v ← Indexed.read h arrayProto lengthKey
  let saved ← setValue h global savedKey v
  let o ← saved.node arrayProto
  let (old,true) ← Arrays.lengthOf o | none
  let (true,z) := Arrays.resize o old n | none
  return saved.setNode arrayProto z

def prepare (p : Program) : Option Memory := do
  match p.action with
  | .freeze true =>
    guard (checkedField p.base global (key "foo") (.object wrapperId))
    return p.base
  | .size n _ =>
    guard (checkedField p.base arrayCtor (key "prototype") (.object arrayProto))
    resize p.base n
  | _ => return p.base

def Program.setup (p : Program) : Option Memory := do
  let h ← prepare p
  let _ ← h.node source
  return h.setNode source (literal p.items)

variable {p : Program} {h t : Memory} {n : Nat}

theorem method_ready (p : Program) : p.base.node methodId = some (callable p.method) ∧
    p.base.node wrapperId = some {prototype:=some functionProto} := ⟨rfl,rfl⟩

theorem initial_array (ok : p.setup = some h) :
    h.node source = some (literal p.items) ∧
    ∃ before, prepare p = some before ∧ h.node arrayProto = before.node arrayProto := by
  obtain ⟨before,run,rest⟩ := unpack ok
  obtain ⟨_,existsAt,done⟩ := unpack rest
  cases done
  exact ⟨Heap.node_setNode existsAt _,before,run,
    Heap.node_setNode_other before (by decide) _⟩

theorem resized (ok : resize h n = some t) :
    ∃ v u z,
      Get IteratorCells.invoke h arrayProto lengthKey (.object arrayProto) h.nodes.length
        (.normal v,h) ∧
      Set IteratorCells.invoke h global savedKey v (.object global) h.nodes.length
        (.normal true,u) ∧
      t.node arrayProto = some z ∧ Arrays.lengthOf z = some (n,true) ∧
      t.node global = u.node global := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨v,read,rest⟩ := unpack rest
  obtain ⟨u,set,rest⟩ := unpack rest
  obtain ⟨o,hit,rest⟩ := unpack rest
  obtain ⟨⟨old,w⟩,_,done⟩ := unpack rest
  cases w with
  | false => cases done
  | true =>
    dsimp only at done
    cases z : Arrays.resize o old n with
    | mk yes after =>
      cases yes <;> rw [z] at done <;> cases done
      exact ⟨v,u,after,Indexed.get_data read _,assigned set,Heap.node_setNode hit _,
        Arrays.resize_length (of_decide_eq_true (guarded valid)) z,
        Heap.node_setNode_other u (by decide) _⟩

theorem wrapped_entry (ok : prepare p = some t) (wrap : p.action = .freeze true) :
    Get IteratorCells.invoke p.base global (key "foo") (.object global)
      p.base.nodes.length (.normal (.object wrapperId),t) := by
  rw [prepare,wrap] at ok
  obtain ⟨_,found,done⟩ := unpack ok
  cases done
  exact checked_get (guarded found)
end JsProof.Test262.ArrayLive
