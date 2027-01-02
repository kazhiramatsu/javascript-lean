import JSourceInheritedEdit

/-! End-to-end controls for shadowing in the actual initial realm.
      Every control uses arbitrary string contents, input and context. -/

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

def Inherited.name (s : String) : Text := s.toList.map Char.toNat

def Inherited.Reads (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (word : Text) (v : Objects.Value) : Prop :=
  ∃ valid : Text.Valid word,
    let key := HeapReplay.key valid
    let request := F.spec_object_get_2 l key
    let out := StringGet.done st v
    DataGet.Both cfg (.expr st cx request out) ∧
      StringGet.Call cfg (.expr st cx request out) ∧
      out.val = normalOut st.val (.val v)

theorem Inherited.observed (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (both : Inherited.Shared cfg st cx l (HeapReplay.key valid))
    (seen : StringGet.Observes cfg st cx l word v) :
    Inherited.Reads cfg st cx l word v := by
  have yields := (Inherited.observes heap valid).mp seen
  obtain ⟨out,both,call⟩ := both
  have normal := (Inherited.iff heap valid yields).mp call
  have same : out = StringGet.done st v :=
    Subtype.ext (normal.trans (StringGet.completed heap v).symm)
  subst out
  exact ⟨valid,both,call,normal⟩

theorem Inherited.named (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (absent : o.own (.string word) = none)
    (ordinary : StringIndex.index (.string word) = none)
    (different : word ≠ Restore.decimalUnits)
    (yields : UniqueGet.Yields (Inherited.builtin word) v)
    (cfg : Input) (cx : E .t_execution_ctx) :
    Inherited.Reads cfg st cx l word v := by
  have miss : StringIndex.property str (.string word) = none := by
    rw [StringIndex.property,ordinary];rfl
  apply Inherited.observed heap valid
  · apply (Inherited.agreement heap valid cfg cx).mpr
    exact fun _ => ⟨different,fun i lt eq =>
      False.elim (((StringIndex.absent heap.layout.bound).mp miss i lt) (congrArg Objects.Key.string eq))⟩
  · apply (Inherited.observes heap valid).mpr
    rw [Inherited.descriptor,StringIndex.own,absent]
    change UniqueGet.Yields (Inherited.lookup word (StringIndex.property str (.string word))) _
    rw [miss]
    exact yields

theorem Inherited.nearest (good : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (cfg : Input) (cx : E .t_execution_ctx) :
    let word := Inherited.name "toString"
    StringGet.pick (Inherited.own 61 word) = some (.object 65) ∧
    Inherited.Reads cfg (StringBox.final good) cx (StringBox.pointer good) word (.object 71) := by
  intro word
  refine ⟨rfl,Inherited.named (StringGet.allocate good size) ?_ ?_ ?_ ?_ ?_ cfg cx⟩
  · simp [word,Inherited.name,Text.Valid]
  · rfl
  · decide +kernel
  · decide +kernel
  · exact StringGet.pick_iff.mp rfl

theorem Inherited.deep (good : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (cfg : Input) (cx : E .t_execution_ctx) :
    Inherited.Reads cfg (StringBox.final good) cx (StringBox.pointer good)
      (Inherited.name "hasOwnProperty") (.object 62) := by
  refine Inherited.named (StringGet.allocate good size) ?_ ?_ ?_ ?_ ?_ cfg cx
  · simp [Inherited.name,Text.Valid]
  · rfl
  · decide +kernel
  · decide +kernel
  · exact StringGet.pick_iff.mp rfl

theorem Inherited.fallthrough (good : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (cfg : Input) (cx : E .t_execution_ctx) :
    Inherited.Reads cfg (StringBox.final good) cx (StringBox.pointer good)
      (Inherited.name "missingName") .undef := by
  refine Inherited.named (StringGet.allocate good size) ?_ ?_ ?_ ?_ ?_ cfg cx
  · simp [Inherited.name,Text.Valid]
  · rfl
  · decide +kernel
  · decide +kernel
  · exact StringGet.pick_iff.mp rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.observed
#print axioms JsProof.JSCert.Source.Inherited.named
#print axioms JsProof.JSCert.Source.Inherited.nearest
#print axioms JsProof.JSCert.Source.Inherited.deep
#print axioms JsProof.JSCert.Source.Inherited.fallthrough
