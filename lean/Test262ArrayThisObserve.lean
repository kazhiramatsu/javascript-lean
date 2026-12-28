import Test262ArrayThisBindings

/-!
Observe the selected assertion after the complete iteration.
For constructor cases perform the write to this.retVal, complete
the construction and read retVal from the returned receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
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

def checkedField (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  decide (Indexed.read h i k = some v)

theorem checked_get {h i k v} (ok : checkedField h i k v = true) :
    Get IteratorCells.invoke h i k (.object i) h.nodes.length (.normal v,h) :=
  Indexed.get_data (of_decide_eq_true ok) _

def observedValue (m : Method) (h : Memory) (v : V) : Option V := do
  match m with
  | .forEach => Indexed.read h control resultKey
  | .someOf => return v
  | .map | .filter =>
    let .object i := v | none
    Indexed.read h i (if m = .filter then lengthKey else indexKey 0)
  | _ => none

def finishInstance (h : Memory) (b : Bool) : Option Memory := do
  let t ← IteratorMutate.setValue h expected returnedKey (flag b)
  guard (checkedField t expected returnedKey (flag true))
  return t

theorem instance_access {h t b} (ok : finishInstance h b = some t) :
    Set IteratorCells.invoke h expected returnedKey (flag b) (.object expected)
      h.nodes.length (.normal true,t) ∧
    Get IteratorCells.invoke t expected returnedKey (.object expected)
      t.nodes.length (.normal (flag true),t) := by
  obtain ⟨_,w,rest⟩ := unpack ok
  obtain ⟨_,r,done⟩ := unpack rest
  cases done
  exact ⟨IteratorMutate.assigned w,checked_get (guarded r)⟩

def assertion (h : Memory) (v : V) (p : Program) : Option Memory := do
  match p.form with
  | .strict .. =>
    guard (checkedField h global correctKey (flag true))
    return h
  | .compareGlobal want =>
    guard (v = flag want)
    return h
  | .explicit _ _ _ want =>
    guard (checkedField h global resultKey (flag want))
    return h
  | .empty =>
    let .object i := v | none
    let brand : Arrays.Brands State :=
      ⟨fun h j => h.extra.destinations.contains j,fun _ _ => .ordinary⟩
    let .normal true ← Arrays.classify brand h v h.nodes.length | none
    guard (i ≠ source)
    return h
  | .shadow scope _ _ _ want =>
    let answer ← observedValue p.method h v
    match scope with
    | .iife _ =>
      guard (answer = .primitive want)
      return h
    | .custom =>
      let pass := if p.method = .forEach ∨ p.method = .someOf
        then !GeneratorMeta.truth answer else GeneratorMeta.strict answer (.primitive want)
      finishInstance h pass

def singleEvent : List ArrayCallback.Event → Bool
  | [ev] => ev.call.isSome
  | _ => false

def accept (p : Program) (tr : Trail State) : Option Memory := do
  guard (!tr.heap.extra.bad && singleEvent tr.events)
  let .normal v := tr.result | none
  assertion tr.heap v p

def Accepted (p : Program) (tr : Trail State) (t : Memory) :=
  tr.heap.extra.bad = false ∧ singleEvent tr.events = true ∧
    ∃ v, tr.result = .normal v ∧ assertion tr.heap v p = some t

theorem accepted_iff {p tr t} : accept p tr = some t ↔ Accepted p tr t := by
  constructor
  · intro ok
    obtain ⟨_,guard',rest⟩ := unpack ok
    have ⟨good,ev⟩ := Bool.and_eq_true_iff.mp (guarded guard')
    rw [Bool.not_eq_true'] at good
    refine ⟨good,ev,?_⟩
    cases found : tr.result <;> rw [found] at rest
    · exact ⟨_,rfl,rest⟩
    all_goals cases rest
  · rintro ⟨good,ev,v,found,done⟩
    rw [accept,good,ev,found]
    exact done

theorem Accepted.called {p tr t} (valid : Accepted p tr t) :
    ∃ ev fn, tr.events = [ev] ∧ ev.call = some fn := by
  obtain ⟨_,ok,_⟩ := valid
  cases seq : tr.events with
  | nil => rw [seq] at ok;cases ok
  | cons first tail =>
    rw [seq] at ok
    cases tail with
    | nil =>
      cases hit : first.call with
      | none => rw [singleEvent,hit] at ok;cases ok
      | some fn => exact ⟨_,_,rfl,hit⟩
    | cons => cases ok
end JsProof.Test262.ArrayThis
