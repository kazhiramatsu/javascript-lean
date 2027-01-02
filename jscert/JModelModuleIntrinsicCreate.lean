import JModelModuleIntrinsicHeap

/-!
Branch on the constructor identity. Selecting the replaced global
raises the declared string before any capability. Selecting the
intrinsic allocates an object with the actual prototype and issues
a request with the next task index, even with an existing batch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IntrinsicCreate
open Test262 Test262.DynamicIntrinsic
open IntrinsicHeap (Code load allocate)
open DynamicActive (Batch submit)
open Flow (Runs)
open Flow.Linear (machine effect)
variable {p : DynamicIntrinsic.Program} {h t : Heap} {b c : Batch}

def choose (p : DynamicIntrinsic.Program) : Nat → Code (Objects.Completion (Nat × Nat))
  | 15 => .done (.throwValue (.primitive (.text p.body)))
  | 4 =>
    (load 4 "prototype").bind fun proto =>
      (allocate {prototype := some proto}).bind fun obj =>
        (DynamicActiveComposition.capability (.literal p.path) tail.options).bind fun id =>
          .done (.normal (obj,id))
  | _ => .blocked "unsupported Promise constructor"

theorem intrinsic (p : DynamicIntrinsic.Program) (b : Batch) :
    Runs machine (choose p 4) (swapped,b)
      (.normal (16,(submit (.literal p.path) b).1)) (issued,(submit (.literal p.path) b).2) := by
  rw [choose,Runs.bind_iff]
  refine ⟨1,(swapped,b),IntrinsicHeap.load_iff.mpr ⟨Objects.get_iff.mpr rfl,rfl⟩,?_⟩
  refine Runs.bind_iff.mpr ⟨16,(issued,b),IntrinsicHeap.allocate_iff.mpr ⟨rfl,rfl⟩,?_⟩
  rw [Flow.Linear.runs_iff,Flow.Linear.sequence,DynamicActiveComposition.capability_eq]
  rfl

def globalChoice (p : DynamicIntrinsic.Program) : Code (Objects.Completion (Nat × Nat)) :=
  (load 11 "Promise").bind (choose p)

theorem alternative (p : DynamicIntrinsic.Program) (b : Batch) :
    Runs machine (globalChoice p) (swapped,b)
      (.throwValue (.primitive (.text p.body))) (swapped,b) ∧
    invokeGlobal p = some (.throwValue (.primitive (.text p.body)),swapped) :=
  ⟨Runs.bind_iff.mpr ⟨15,_,IntrinsicHeap.changed b,Flow.Linear.runs_iff.mpr rfl⟩,wrong_target p⟩

theorem exclusive {out : Objects.Completion (Nat × Nat)}
    (fromGlobal : Runs machine (globalChoice p) (swapped,b) out (h,c)) :
    ¬ ∃ t d, Runs machine (choose p 4) (swapped,b) out (t,d) := by
  rintro ⟨t,d,fromIntrinsic⟩
  have g := (Flow.Linear.runs_iff.mp fromGlobal).symm.trans
    (Flow.Linear.runs_iff.mp (alternative p b).1)
  have i := (Flow.Linear.runs_iff.mp fromIntrinsic).symm.trans
    (Flow.Linear.runs_iff.mp (intrinsic p b))
  cases g
  cases i

def beginImport (p : DynamicIntrinsic.Program) : Code (Nat × Nat × Nat) :=
  IntrinsicHeap.replace.bind fun saved =>
    (choose p 4).bind fun
    | .normal (obj,id) => .done (saved,obj,id)
    | _ => .blocked "new promise capability failed"

theorem opened (p : DynamicIntrinsic.Program) :
    Runs machine (beginImport p) (start,{}) (4,16,0) (issued,pending p) := by
  refine Runs.bind_iff.mpr ⟨_,_,IntrinsicHeap.replacement {},?_⟩
  exact Runs.bind_iff.mpr ⟨_,_,intrinsic p {},Flow.Linear.runs_iff.mpr rfl⟩

theorem opened_iff {saved obj id : Nat} :
    Runs machine (beginImport p) (start,{}) (saved,obj,id) (h,b) ↔
      evaluate p = some (saved,obj,id,b,h) := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff.mp (opened p),
    (DynamicIntrinsic.intrinsic p).1]
  exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

end JsProof.JSCert.Registered.IntrinsicCreate
