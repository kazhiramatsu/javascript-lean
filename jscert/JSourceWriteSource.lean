import JSourceWriteRead

/-! Compare both stages on the same heap, including every original
    assertion. The old profile's syntactic gate is a sufficient
    condition. The exact criterion does not require the gate. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {old : Descriptor} {i : Nat}

variable {str word : Text} {p : Setup} {a : Assertion} {x : Datum}
  {program : StringExotic.Program} {helpers : Bool} {l : E .t_object_loc}


def StringWrite.Earlier (cfg : Input) (cx : E .t_execution_ctx) (mode helpers : Bool)
    (program : StringExotic.Program) : Prop :=
  StringAdd.Verified cfg cx mode helpers program ∧
  ∃ st l, ∃ f : StringAdd.Frame cfg cx mode program.setup st l,
    StringWrite.SameStart f ∧
    (∀ k x, program.setup.write = some (k,x) → StringAdd.Writes f k x) ∧
    ∀ (i : Nat) a, program.tests[i]? = some a →
      StringGet.Paired cfg st cx l program.setup a

def StringWrite.Aligned (program : StringExotic.Program) : Prop :=
  StringWrite.start program.setup = program.setup.write.map (fun _ => true) ∧
  StringWrite.reads program = List.replicate program.tests.length true

theorem StringWrite.aligned_iff (seen : StringAdd.Comparison cfg cx mode helpers program) :
    StringWrite.Aligned program ↔ StringWrite.Earlier cfg cx mode helpers program := by
  obtain ⟨checked,s,ptr,f,writes,lines⟩ := seen
  constructor
  · rintro ⟨setup,all⟩
    exact ⟨checked,s,ptr,f,(StringWrite.start_iff f).mp setup,writes,
      (StringWrite.every f lines).mp all⟩
  · rintro ⟨_,st,l,g,setup,_,both⟩
    exact ⟨(StringWrite.start_iff g).mpr setup,
      (StringWrite.every g (fun i a h => by
        obtain ⟨k,valid,d,x,r,_⟩ := both i a h
        exact ⟨k,valid,d,x,r⟩)).mpr both⟩

theorem StringWrite.covered (seen : StringAdd.Comparison cfg cx mode helpers program)
    (gate : StringReplay.gate program = true) : StringWrite.Aligned program := by
  obtain ⟨_,s,ptr,f,_,lines⟩ := seen
  obtain ⟨⟨_,initial⟩,all⟩ := show (_ ∧ _) ∧ _ from by
    simpa only [StringReplay.gate,Bool.and_eq_true] using gate
  constructor
  · rw [StringReplay.setupGate] at initial
    rw [StringWrite.start]
    cases w : program.setup.write with
    | none => rfl
    | some pair =>
      obtain ⟨k,x⟩ := pair
      rw [w] at initial
      apply congrArg some
      exact (StringWrite.stable_iff f.size).mpr
        (StringGet.covered _ ((Bool.and_eq_true ..).mp initial).1)
  · apply (StringWrite.every f lines).mpr
    intro i a h
    exact StringGet.paired (StringDefine.to_read (StringAdd.frame_iff.mp f)) (lines i a h)
      (List.all_eq_true.mp all _ (List.mem_of_getElem? h))

theorem StringWrite.paired (seen : StringAdd.Comparison cfg cx mode helpers program)
    (gate : StringReplay.gate program = true) : StringWrite.Earlier cfg cx mode helpers program :=
  (StringWrite.aligned_iff seen).mp (StringWrite.covered seen gate)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.aligned_iff
#print axioms JsProof.JSCert.Source.StringWrite.covered
#print axioms JsProof.JSCert.Source.StringWrite.paired
