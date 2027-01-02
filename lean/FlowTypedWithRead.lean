import FlowTypedStorageIndexed
import FlowTypedCtorNewData
import Test262TypedWithLoop

/-! Probe an integer-indexed access without a prototype budget.
A successful primitive result can only come from a numeric route.
It is then independent of every host getter, heap and budget. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStorage
open TypedArrayIndex (Snapshot route locate fetch select)
open Values (Datum)
open Objects.Assign (indexKey)
open Flow.Linear (Code effect isolate isolate_eq)
open DataViewFlow (Trace)
variable {a : Snapshot} {i : Nat} {x : Datum} {xs : ByteConversions.Column}

def inert : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)
def empty : Objects.Heap Unit := ⟨[],()⟩

def probe (a : Snapshot) (i : Nat) : Code Unit Datum :=
  (isolate empty (read inert a (indexKey i) (.object a.record.id) 0)).bind fun
    | (.normal (.primitive d),_) => .done d
    | _ => .blocked "expected a primitive typed element"

theorem numeric_read {n : Values.Number} (key : route (indexKey i) = some (.numeric n)) :
    ∃ v, ∀ (S : Type) (call : Objects.Calls S) (h : Objects.Heap S) (fuel : Nat),
      fetch call a h (indexKey i) (.object a.record.id) fuel = some (.normal v,h) := by
  cases pos : locate a.record n with
  | hit j =>
    refine ⟨a.value j,?_⟩
    intro S call h fuel
    rw [fetch,select,key]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Snapshot.descriptor,pos]
    rfl
  | _ =>
    refine ⟨.undef,?_⟩
    intro S call h fuel
    rw [fetch,select,key]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Snapshot.descriptor,pos]
    rfl

theorem probe_iff : Trace (probe a i) () x () ↔ TypedWith.fetches a i x := by
  rw [Trace,Flow.Linear.trace_iff,probe,Flow.Linear.sequence,isolate_eq,read_effect]
  constructor
  · intro hit
    cases branch : route (indexKey i) with
    | none => rw [fetch,select,branch] at hit; cases hit
    | some kind =>
      cases kind with
      | ordinary => rw [fetch,select,branch] at hit; cases hit
      | numeric n =>
        obtain ⟨v,all⟩ := numeric_read (a:=a) branch
        rw [all] at hit
        cases v with
        | primitive d => cases hit; exact all
        | _ => cases hit
  · intro get
    rw [get]
    rfl

def Image (a : Snapshot) (xs : ByteConversions.Column) :=
  a.record.length = some xs.length ∧ Indexed a.record a.little a.bytes xs

theorem image_iff : Image a xs ↔ TypedWith.Image a xs := by
  rw [Image,indexed_iff]
  exact ⟨fun ⟨size,memory⟩ => ⟨size,memory⟩,fun old => ⟨old.size,old.cells⟩⟩

end JsProof.Test262.TypedStorage
