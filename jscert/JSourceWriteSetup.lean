import JSourceWriteCompare
import JSourceWriteNext

/-! Examine the optional write on the allocated wrapper, before any
    reads. A missing write has no comparison bit. The ordinary table
    used for this query does not yet contain the proposed name. -/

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


def StringWrite.start (p : Setup) : Option Bool :=
  p.write.map fun pair =>
    StringWrite.stable (StringIndex.base (some 70) p.text) p.text pair.1

def StringWrite.job (f : StringAdd.Frame cfg cx mode p post l)
    (write : p.write = some (word,x)) : StringWrite :=
  ⟨p.text,word,x,f.valid,f.size,
    (StringDefine.to_read (StringAdd.frame_iff.mp f)).valid word x write,
    StringDefine.available (f.changed word x write).2.1⟩

theorem StringWrite.begin_write (f : StringAdd.Frame cfg cx mode p post l)
    (write : p.write = some (word,x)) :
    let j := StringWrite.job f write
    j.ptr = l ∧ j.commit = post ∧ j.world true = p.after ∧
      j.Run cfg cx mode true (F.out_void_1 post) := by
  intro j
  obtain ⟨obj,_,name,step⟩ := f.changed word x write
  have raw : p = j.setup true := by
    change p = ⟨true,p.text,some (word,x)⟩
    rw [←obj,←write]
  refine ⟨f.pointer.symm,?_,congrArg Setup.after raw.symm,?_⟩
  · obtain ⟨_,_,same⟩ := StringDefine.update (StringAdd.frame_iff.mp f) write
    exact same.symm
  · simp only [f.pointer] at step
    exact step

theorem StringWrite.reach {j : StringWrite} (run : j.Run cfg cx mode true (F.out_void_1 post)) :
    (∃ enabled, j.Run cfg cx mode enabled out) ↔ out = F.out_void_1 post := by
  have accepted := j.run_iff.mp run
  constructor
  · rintro ⟨enabled,got⟩
    obtain ⟨eq,answer⟩ := j.run_iff.mp got
    rw [eq.trans accepted.1.symm] at answer
    exact answer.trans accepted.2.symm
  · rintro rfl
    exact ⟨_,run⟩

def StringWrite.SameStart (f : StringAdd.Frame cfg cx mode p post l) : Prop :=
  ∀ k x, ∀ write : p.write = some (k,x),
    ∀ out, (StringWrite.job f write).Original cfg cx mode out ↔ out = F.out_void_1 post

theorem StringWrite.start_iff (f : StringAdd.Frame cfg cx mode p post l) :
    StringWrite.start p = p.write.map (fun _ => true) ↔ StringWrite.SameStart f := by
  unfold StringWrite.start
  constructor
  · intro same k x write out
    rw [write] at same
    have ok : (StringWrite.job f write).Unchanged cfg cx mode :=
      (StringWrite.job f write).put_iff.mp (Option.some.inj same)
    exact (ok out).trans (StringWrite.reach (StringWrite.begin_write f write).2.2.2)
  intro same
  cases write : p.write with
  | none => rfl
  | some pair =>
    obtain ⟨k,x⟩ := pair
    let j := StringWrite.job f write
    apply congrArg some
    apply (j.put_iff (cfg:=cfg) (cx:=cx) (mode:=mode)).mpr
    exact fun out => (same k x write out).trans
      (StringWrite.reach (StringWrite.begin_write f write).2.2.2).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.begin_write
#print axioms JsProof.JSCert.Source.StringWrite.reach
#print axioms JsProof.JSCert.Source.StringWrite.start_iff
