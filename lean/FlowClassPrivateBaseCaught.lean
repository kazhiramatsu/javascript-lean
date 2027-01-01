import FlowClassPrivateBaseThrow
import Test262ClassPrivateBaseRun

/-! Test the materialized TypeError against its constructor prototype,
    then evaluate the harness throw in that very heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateBase.BaseFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {p : Program} {q : Query} {a : Address}

def caught : ProgramStep Unit :=
  .read fun stopped =>
  (ClassPrivateFields.FieldFlow.allocate {prototype := some 1}).bind fun _ =>
  (witness fun u => search u 0 Classes.prototypeKey u.nodes.length = some (some found)).bind fun _ =>
  (witness fun u => Lineage.contains u stopped.nodes.length 1 = some true).bind fun _ =>
  recognize

theorem caught_iff : Flow.Runs machine caught h () t ↔ Caught h ∧ Raised h t := by
  rw [caught,Flow.Runs.read_iff,ClassPrivateFields.FieldFlow.allocate,allocate_step,
    claim_bind (witness_iff _),claim_bind (witness_iff _)]
  exact (and_congr_right fun _ => and_congr_right fun _ => recognize_iff).trans and_assoc.symm

structure Counter where
  count : Nat
  serial : Nat

def state (h : World) (b : Counter) : State := ⟨h,b.count,b.serial⟩

variable {b b' : Counter}

def finish (q : Query) (serial second : Nat) : ProgramStep Counter :=
  (increment second).bind fun third =>
  caught.bind fun _ =>
  (expect third q.count).bind fun _ => .done ⟨third,serial+1⟩

theorem finish_iff {serial second} :
    Flow.Runs machine (finish q serial second) h b' t ↔
      Increments second b'.count ∧ Caught h ∧ Raised h t ∧
        b'.count = q.count ∧ b'.serial = serial+1 := by
  rw [finish,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,inc,more⟩
    obtain ⟨increased,rfl⟩ := increment_iff.mp inc
    obtain ⟨⟨⟩,_,observed,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨⟨⟩,_,checked,last⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨eq,rfl⟩ := expect_iff.mp checked
    cases last
    obtain ⟨seen,raised⟩ := caught_iff.mp observed
    exact ⟨increased,seen,raised,eq,rfl⟩
  · rintro ⟨increased,seen,raised,eq,next⟩
    exact ⟨_,_,increment_iff.mpr ⟨increased,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨(),_,caught_iff.mpr ⟨seen,raised⟩,Flow.Runs.bind_iff.mpr
        ⟨(),_,expect_iff.mpr ⟨eq,rfl⟩,Flow.Runs.done_iff.mpr
          ⟨by rw [← next],rfl⟩⟩⟩⟩

end JsProof.Test262.ClassPrivateBase.BaseFlow
