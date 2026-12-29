import Test262IteratorRealmResultFrom

/-! Iterator.prototype.toArray keeps the receiver's next method
and allocates the output in the realm of the executing built-in.
The instanceof check resolves each Array constructor separately. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRealmResult
open Objects Values
open IteratorRealms
open GeneratorMeta (V key guarded)
open IteratorTrace (Cell Memory data arrayProto)
open IteratorInputs (context)
open IteratorPlan (staticRead static_get)
open Iteration.Eager (drive Reaches)
open Iteration.Guard (enter Entered)
open IteratorRealmError (method MethodRead read_method)

def output (h : Memory) (r : Side) (xs : List V) : Option (ObjectId × Memory) := do
  let o ← Arrays.literal (some (r.atId arrayProto)) (xs.map some)
  return h.allocate o

def Output (h : Memory) (r : Side) (xs : List V) (id : ObjectId) (t : Memory) :=
  ∃ o, Arrays.literal (some (r.atId arrayProto)) (xs.map some) = some o ∧
    h.node id = none ∧ t.node id = some o ∧ Arrays.lengthOf o = some (xs.length,true) ∧
    o.prototype = some (r.atId arrayProto)

theorem allocated {h r xs id t} (ok : output h r xs = some (id,t)) : Output h r xs id t := by
  obtain ⟨o,built,eq⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨length,proto⟩ := Arrays.literal_length built
  rw [List.length_map] at length
  cases eq
  exact ⟨o,built,h.allocate_fresh o,h.node_allocate o,length,proto⟩

def collect (r : Side) (h : Memory) (i : ObjectId) (input : List Datum) :
    Option (ObjectId × Memory) := do
  guard (method h i .toArray r)
  let (.normal (_,record),t) ← enter context .fixed .none h .undef (.object i) | none
  let (.normal (.items xs),z) ← drive context.hooks record t ⟨.collect [],0⟩ (input.length+1)
    | none
  guard (!(data z).invalid)
  guard (decide (xs = input.map Objects.Value.primitive))
  output z (owner (r.method .toArray)) xs

def Collected (r : Side) (h : Memory) (i : ObjectId) (xs : List Datum)
    (a : ObjectId) (t : Memory) :=
  MethodRead h i .toArray r ∧ ∃ limit record u n z,
    Entered context .fixed .none h .undef (.object i) (.normal (limit,record),u) ∧
    n ≤ xs.length + 1 ∧ Reaches context.hooks record u ⟨.collect [],0⟩ n
      (.normal (.items (xs.map Objects.Value.primitive)),z) ∧ (data z).invalid = false ∧
    Output z r (xs.map Objects.Value.primitive) a t

theorem collected {r h i xs a t} (ok : collect r h i xs = some (a,t)) :
    Collected r h i xs a t := by
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,u⟩,entered,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal pair =>
    obtain ⟨limit,record⟩ := pair
    obtain ⟨⟨status,z⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    cases status with
    | normal result =>
      cases result with
      | items values =>
        obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨_,same,made⟩ := Assign.bind_some_iff.mp rest
        cases of_decide_eq_true (guarded same)
        rw [method_home] at made
        obtain ⟨n,enough,reached⟩ := Iteration.Eager.drive_iff.mp ran
        exact ⟨read_method (guarded found),limit,record,u,n,z,Iteration.Guard.enter_iff.mp entered,
          enough,reached,IteratorTrace.false_of_guard valid,allocated made⟩
      | value => cases rest
    | _ => cases rest
  | _ => cases rest

def instanceCheck (h : Memory) (i : ObjectId) (r : Side) (want : Bool) :=
  globalRead h r "Array" (r.atId arrayId) &&
    decide (staticRead h (r.atId arrayId) (key "prototype") = some (.object (r.atId arrayProto))) &&
    decide (Lineage.contains h i (r.atId arrayProto) = some want)

def Instance (h : Memory) (i : ObjectId) (r : Side) (want : Bool) :=
  GlobalRead h r "Array" (r.atId arrayId) ∧
    (∀ op : Calls Cell, Get op h (r.atId arrayId) (key "prototype") (.object (r.atId arrayId))
      h.nodes.length (.normal (.object (r.atId arrayProto)),h)) ∧
    (want = true ↔ Reach h i (r.atId arrayProto))

theorem instance_checked {h i r want} (ok : instanceCheck h i r want = true) :
    Instance h i r want := by
  obtain ⟨prior,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨found,proto⟩ := Bool.and_eq_true_iff.mp prior
  exact ⟨global_read found,static_get (of_decide_eq_true proto),
    Lineage.contains_iff (of_decide_eq_true hit)⟩

end JsProof.Test262.IteratorRealmResult
