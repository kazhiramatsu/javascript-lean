import FlowClassOrdinarySet
import ObjectGlobalVar
import FlowLinear

/-! Script var introduction needs a fresh extensible target. Reconstruct
    the exact updated object from the environment record at either strictness. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ScriptCell
open Objects
open Objects.TopLevel (varProperty globalWrite declare_script own_operations)
open Linear (Code effect fetch insist machine)
variable {S : Type} {i : ObjectId} {h t : Heap S} {k : Key} {v : Objects.Value}

def reserve (i : ObjectId) (k : Key) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    insist ((o.own k).isNone && o.extensible)
      (.write (h.setNode i (o.put k (varProperty .undef))) (.done ()))

theorem reserve_iff : Runs machine (reserve i k) h () t ↔
    GlobalVar.introduce i h k = some t := by
  rw [Linear.runs_iff,reserve,effect,Linear.lookup,GlobalVar.introduce]
  cases h.node i with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [Linear.test]
    cases (o.own k).isNone && o.extensible
    · exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
    exact ⟨fun eq => (by cases eq; rfl),fun eq => (by cases eq; rfl)⟩

theorem introduced (strict : Bool) : Runs machine (reserve i k) h () t ↔
    GlobalVar.Introduced i strict h k t := by
  rw [reserve_iff]
  refine ⟨fun ok => GlobalVar.introduced ok strict,?_⟩
  rintro ⟨o,next,node,empty,ext,bind,out,_⟩
  have canonical := declare_script (env := GlobalVar.env o) rfl empty ext strict
  cases Option.some.inj (canonical.symm.trans bind)
  rw [GlobalVar.introduce,node,out]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [empty,ext]
  rfl

theorem other_node (ran : Runs machine (reserve i k) h () t) (ne : j ≠ i) :
    t.node j = h.node j := by
  obtain ⟨o,_,tail⟩ := Assign.bind_some_iff.mp (reserve_iff.mp ran)
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  exact Heap.node_setNode_other _ ne _

end JsProof.Flow.ScriptCell
