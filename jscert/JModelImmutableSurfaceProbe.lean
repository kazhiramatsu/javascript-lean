import JModelImmutableMachine
import Test262BufferSurface

/-!
A descriptor probe reads the exact descriptor and value at its receiver,
runs the helper's reversible write trial, then optionally deletes the
property. The resulting heap is passed to the next probe.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableSurfaceProbe
open Test262 Objects Objects.Buffers Objects.Buffers.Lock
open Test262.BufferSurface
open BufferBrand (proto callee initial)
open GeneratorMeta (Store V key num poisonCall writeCheck deleteCheck)
open AsyncMachine (Ends)
open ImmutableMachine (ask put query update action)
open Flow.Linear (Code)

variable {s t : Store} {i : ObjectId} {k : Key} {v : V} {write erase : Bool}
  {fuel n : Nat} {r : Objects.Completion V} {name : Values.Text}

def read (i : ObjectId) (k : Key) (fuel : Nat) : Code Store (Objects.Completion V) :=
  .action (fun h => Objects.get poisonCall h i k (.object i) fuel) "read property"

theorem read_iff :
    Ends (read i k fuel) s r t ↔ Get poisonCall s i k (.object i) fuel (r,t) :=
  action.trans get_iff.symm

def finish (i : ObjectId) (k : Key) : Bool → Code Store Unit
  | false => .done ()
  | true => put fun h => deleteCheck h i k true

theorem finish_iff : Ends (finish i k erase) s () t ↔ Final i k s erase t := by
  cases erase with
  | true =>
    exact ⟨fun h => .erase (update.mp h),fun h => by cases h; apply update.mpr; assumption⟩
  | false =>
    constructor
    · intro h
      obtain ⟨_,rfl⟩ := AsyncMachine.unique h (AsyncMachine.relation.mpr .done)
      exact .keep
    · intro h
      cases h
      exact AsyncMachine.relation.mpr .done

def Probe (s : Store) (i : ObjectId) (k : Key) (v : V) (write erase : Bool) (t : Store) :=
  ∃ obj a b,
    Ends (ask fun h => h.node i) s obj s ∧ obj.own k = some (.data v write false true) ∧
    Ends (read i k 1) s (.normal v) a ∧
    Ends (put fun h => writeCheck h i k v write) a () b ∧ Ends (finish i k erase) b () t

theorem probe_iff : Probe s i k v write erase t ↔ Probed s i k v write erase t := by
  constructor
  · rintro ⟨obj,a,b,node,own,value,trial,deletion⟩
    exact ⟨obj,a,b,(query.mp node).1,own,read_iff.mp value,update.mp trial,finish_iff.mp deletion⟩
  · rintro ⟨obj,a,b,node,own,value,trial,deletion⟩
    exact ⟨obj,a,b,query.mpr ⟨node,rfl⟩,own,read_iff.mpr value,update.mpr trial,finish_iff.mpr deletion⟩

def Metadata (s : Store) (id : ObjectId) (name : Values.Text) (n : Nat) (erase : Bool)
    (t : Store) : Prop :=
  ∃ u, Probe s id (key "name") (.primitive (.text name)) false erase u ∧
    Probe u id (key "length") (num n) false erase t

theorem metadata_iff : Metadata s i name n erase t ↔ Names s i name n erase t :=
  exists_congr fun _ => and_congr probe_iff probe_iff

theorem deletes (h : Probe s i k v write true t) :
    ¬ Properties.Enumerates s i k ∧ ∃ o, t.node i = some o ∧ o.own k = none :=
  ⟨(probe_iff.mp h).hidden,(probe_iff.mp h).deleted⟩

end JsProof.JSCert.Registered.ImmutableSurfaceProbe
