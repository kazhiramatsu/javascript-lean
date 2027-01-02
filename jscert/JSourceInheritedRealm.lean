import JSourceGetOnlyResult
import JSourceReadRun

/-! The preallocated String.prototype and Object.prototype tables are
      real heap objects. Their method slots and links can be computed,
      even for keys which the pinned string-exotic profile excludes. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}

def Inherited.base (i : Nat) : T := getObj initial (loc i)

def Inherited.table (i : Nat) : Object :=
  match (Inherited.base i).atN 0 with
  | .obj obj => obj
  | _ => {}

def Inherited.own (i : Nat) (word : Text) :=
  (Inherited.table i).own (.string word)

theorem Inherited.string_layer (heap : StringGet.Heap st l o str) (word : Text) :
    Inherited.Layer st (addressOf 70) word (Inherited.own 70 word) (some 61) := by
  have ready : HeapReplay.Ready st (addressOf 70) (Inherited.table 70)
      ((Inherited.base 70).atN 1) ((Inherited.base 70).atN 2) :=
    ⟨heap.layout.ready.state,heap.layout.ready.atHeap,by simp [addressOf,loc,T.ok],
      heap.builtin (i:=70) (by decide),object_55.clean⟩
  have audit := StringGet.stringProto
  simp only [StringGet.audit,Bool.and_eq_true,T.beq_iff] at audit
  exact .ordinary ready audit.1.1.1 audit.1.1.2

theorem Inherited.object_layer (heap : StringGet.Heap st l o str) (word : Text) :
    Inherited.Layer st (addressOf 61) word (Inherited.own 61 word) none := by
  have ready : HeapReplay.Ready st (addressOf 61) (Inherited.table 61)
      ((Inherited.base 61).atN 1) ((Inherited.base 61).atN 2) :=
    ⟨heap.layout.ready.state,heap.layout.ready.atHeap,by simp [addressOf,loc,T.ok],
      heap.builtin (i:=61) (by decide),object_45.clean⟩
  exact .ordinary ready rfl rfl

def Inherited.builtin (word : Text) :=
  (Inherited.own 70 word).orElse fun _ => Inherited.own 61 word

theorem Inherited.builtins (heap : StringGet.Heap st l o str) (word : Text) :
    Inherited.Path st word (addressOf 70) (Inherited.builtin word) := by
  have first := Inherited.string_layer heap word
  unfold Inherited.builtin
  cases h : Inherited.own 70 word with
  | some d => rw [h] at first; exact .hit first
  | none =>
    rw [h] at first
    apply Inherited.Path.next first
    change Inherited.Path _ _ _ (Inherited.own 61 word)
    have last := Inherited.object_layer heap word
    cases x : Inherited.own 61 word with
    | some d => rw [x] at last; exact .hit last
    | none => rw [x] at last; exact .root last

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.string_layer
#print axioms JsProof.JSCert.Source.Inherited.object_layer
#print axioms JsProof.JSCert.Source.Inherited.builtins
