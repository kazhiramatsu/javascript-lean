import FlowClassRegExpAliasDeclaration
import FlowClassInspect

/-! Read the current script variable. The object check and method lookup
    happen separately from the initial resolution of its binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}

open Flow.Linear.Query (Reads)

def load (k : String) : Plan V :=
  .read fun m => fetch (m.heap.node globalId) fun o => fetch (o.own (key k)) fun
    | .data v true true false => .done v
    | _ => .blocked "not a var property"

theorem reads (m k) : Reads m (load k) (current m k) := by
  rw [load,current]
  apply Reads.fetch
  intro o
  apply Reads.fetch
  rintro (_|⟨_,_,_,_⟩)
  · rename_i v w e c
    cases w <;> cases e <;> cases c <;> rfl
  rfl

theorem load_iff {k v} : Runs machine (load k) m v t ↔ current m k = some v ∧ t = m :=
  Flow.VM.execution_iff.symm.trans (reads m k).trace

theorem current_iff {k v} : current m k = some v ↔ Current m k v := by
  refine ⟨located,?_⟩
  rintro ⟨_,node,slot⟩
  rw [current,node];dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [slot]
  rfl

theorem move (eq : Same m n) {k v} (hit : Current m k v) : Current n k v := by
  rw [Current,eq.heap] at hit
  exact hit

def objectBinding (k : String) : Plan ObjectId :=
  (load k).bind fun
  | .object i => .done i
  | _ => .blocked "not a matcher identity"

theorem object_iff {k i} :
    Runs machine (objectBinding k) m i t ↔ Current m k (.object i) ∧ t = m := by
  rw [objectBinding,Runs.bind_iff]
  constructor
  · rintro ⟨(_|_),_,first,last⟩ <;> cases last
    obtain ⟨hit,rfl⟩ := load_iff.mp first
    exact ⟨located hit,rfl⟩
  rintro ⟨hit,rfl⟩
  exact ⟨.object _,_,load_iff.mpr ⟨current_iff.mpr hit,rfl⟩,.done⟩

def follow (k : String) : Plan ObjectId :=
  (objectBinding k).bind fun i =>
    (RegExpRecompile.ChangeFlow.read (RegExpBirth.lookup k i)).bind fun _ => .done i

theorem follow_iff {k i} :
    Runs machine (follow k) m i t ↔ Read m k i ∧ t = m := by
  rw [follow,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,last⟩
    obtain ⟨slot,eq⟩ := object_iff.mp first
    subst u
    obtain ⟨_,_,hit,done⟩ := Runs.bind_iff.mp last
    cases done
    obtain ⟨seen,rfl⟩ := RegExpRecompile.ChangeFlow.read_iff.mp hit
    exact ⟨⟨slot,seen⟩,rfl⟩
  rintro ⟨⟨slot,seen⟩,rfl⟩
  exact ⟨_,_,object_iff.mpr ⟨slot,rfl⟩,.bind
    (RegExpRecompile.ChangeFlow.read_iff.mpr ⟨seen,rfl⟩) .done⟩

theorem reference_iff {k i} : reference m k = some i ↔ Read m k i := by
  refine ⟨read,?_⟩
  rintro ⟨hit,seen⟩
  rw [reference,current_iff.mpr hit]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  exact ite_eq_left (checked.mpr seen)

theorem read_again (eq : Same m n) {k i} (hit : Read m k i) :
    Runs machine (follow k) n i n :=
  follow_iff.mpr ⟨⟨move eq hit.1,eq.heap ▸ hit.2⟩,rfl⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
