import FlowObjectEffect
import ObjectIntegrityOps

/-! A compositional Flow interface for all internal methods used by
    SetIntegrityLevel and TestIntegrityLevel. An implementation may
    include arbitrary user code at any of these five calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Integrity
open Objects (Heap ObjectId Key Descriptor)
open Objects.Properties (Fields)
open Objects.Integrity (Ops Task)
open ObjectEffect (next Code lift chain atomic)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  prevent : ObjectId → Code S Q R Bool
  extensible : ObjectId → Code S Q R Bool
  keys : ObjectId → Code S Q R (List Key)
  own : ObjectId → Key → Code S Q R (Option Descriptor)
  define : ObjectId → Key → Fields → Code S Q R Bool

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  prevent : ∀ i, Implements sys (m.prevent i) (fun h => ops.prevent h i)
  extensible : ∀ i, Implements sys (m.extensible i) (fun h => ops.extensible h i)
  keys : ∀ i, Implements sys (m.keys i) (fun h => ops.keys h i)
  own : ∀ i k, Implements sys (m.own i k) (fun h => ops.own h i k)
  define : ∀ i k fields, Implements sys (m.define i k fields) (fun h => ops.define h i k fields)

def methods (ops : Ops S) : Methods S Q R where
  prevent i := lift (fun h => ops.prevent h i)
  extensible i := lift (fun h => ops.extensible h i)
  keys i := lift (fun h => ops.keys h i)
  own i k := lift (fun h => ops.own h i k)
  define i k fields := lift (fun h => ops.define h i k fields)

theorem models (sys : System (Heap S) Q R) (ops : Ops S) :
    Models sys (methods ops) ops :=
  ⟨fun _ => atomic _,fun _ => atomic _,fun _ => atomic _,
    fun _ _ => atomic _,fun _ _ _ => atomic _⟩

variable {m : Methods S Q R} {ops : Ops S}

def start (m : Methods S Q R) (i : ObjectId) : Task → Code S Q R Bool
  | .set _ => m.prevent i
  | .check _ =>
    (m.extensible i).bind fun status => .done (status.map Bool.not)

theorem start_iff (ok : Models sys m ops) (i task) :
    Implements sys (start m i task) (fun h => Objects.Integrity.beginTask ops h i task) := by
  cases task with
  | set _ => exact ok.prevent i
  | check _ =>
    intro h out t
    rw [start,Runs.bind_iff]
    change _ ↔ (ops.extensible h i).map (Objects.Outcome.map Bool.not) = some (out,t)
    constructor
    · rintro ⟨_,_,first,last⟩
      cases last
      have ran := (ok.extensible i).mp first
      dsimp only at ran
      rw [ran]
      rfl
    · intro ran
      cases avail : ops.extensible h i with
      | none => rw [avail] at ran; cases ran
      | some result =>
        rcases result with ⟨status,u⟩
        rw [avail] at ran
        cases ran
        exact ⟨_,_,(ok.extensible i).mpr avail,.done⟩

def changeKey (m : Methods S Q R) (i : ObjectId) (k : Key) (fields : Fields) :
    Code S Q R Bool :=
  next (m.define i k fields) fun success =>
    .done (if success then .normal true else .typeError)

theorem change_iff (ok : Models sys m ops) (i k fields) :
    Implements sys (changeKey m i k fields)
      (fun h => Objects.Integrity.changeKey ops h i k fields) := by
  unfold changeKey Objects.Integrity.changeKey Objects.Integrity.after
  apply chain (ok.define i k fields)
  intro b
  cases b <;> exact Implements.done _

end JsProof.Flow.Integrity
