import JSourceReadObserved

/-! Each value assertion runs the corrected Get. A descriptor assertion
    needs a real own descriptor with its four fields, not just a read. -/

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

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

variable {q : Subscript} {u : Nat}

def StringGet.Probe (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (word : Text) (u : Nat) : Prop :=
  ∃ (valid : Text.Valid word) (r : Getter),
    StringOwn.Derives cfg st cx l (HeapReplay.key valid) r ∧
    r.val = answer st.val (.attr (StringIndex.data u))

def StringGet.Test (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (p : Setup) : Assertion → Prop
  | .same q x => ∃ k, StringExotic.Resolves q k ∧ StringGet.Observes cfg st cx l k (.primitive x)
  | .verify k w e c => p.construct = true ∧ p.write = none ∧ w = false ∧ e = true ∧ c = false ∧
      ∃ u, StringGet.Probe cfg st cx l k u

theorem StringGet.probe_iff (f : StringGet.Frame cfg cx p st l) (plain : p.write = none) :
    StringGet.Probe cfg st cx l word u ↔ StringExotic.Probed p.text word u := by
  have base : StringGet.table p = StringIndex.base (some 70) p.text := by
    rw [StringGet.table,plain]
    rfl
  constructor
  · rintro ⟨valid,r,runs,eq⟩
    have hit := (StringOwn.total f.heap.layout valid cfg cx (some (StringIndex.data u))).mp
      ⟨r,runs,eq⟩
    rw [base,StringIndex.own] at hit
    change (match (if Key.string word = Assign.lengthKey then some (StringBox.length p.text) else none) with
      | some d => some d
      | none => StringIndex.property p.text (.string word)) = _ at hit
    by_cases eq : Key.string word = Assign.lengthKey
    · rw [ite_eq_left eq] at hit
      cases hit
    · rw [ite_eq_right eq] at hit
      exact StringExotic.probe f.made hit
  · intro probed
    obtain ⟨i,_,key,_⟩ := probed.inRange
    have valid : Text.Valid word := (Key.string.inj key).symm ▸ NumberInput.valid i
    refine ⟨valid,(StringOwn.total f.heap.layout valid cfg cx (some (StringIndex.data u))).mpr ?_⟩
    rw [← StringGet.modern f.made,StringGet.node,plain]
    exact probed.found

theorem StringGet.observation_iff (f : StringGet.Frame cfg cx p st l) :
    StringGet.Test cfg st cx l p a ↔ a.Observed p := by
  cases a with
  | same q x =>
    constructor
    · rintro ⟨k,resolved,seen⟩
      exact ⟨k,resolved,fun call =>
        (StringGet.fidelity f.made f.heap (StringGet.resolved resolved)
          (fun _ => resolved.1) call _).mp seen⟩
    · rintro ⟨k,resolved,seen⟩
      exact ⟨k,resolved,
        (StringGet.fidelity f.made f.heap (StringGet.resolved resolved)
          (fun _ => resolved.1) _ _).mpr (seen (fun _ _ _ world => (.normal .undef,world)))⟩
  | verify k w e c =>
    constructor
    · rintro ⟨obj,plain,w,e,c,u,proof⟩
      exact ⟨obj,(StringGet.unedited f.made f.stored).mpr plain,w,e,c,u,
        (StringGet.probe_iff f plain).mp proof⟩
    · rintro ⟨obj,initial,w,e,c,u,proof⟩
      have plain := (StringGet.unedited f.made f.stored).mp initial
      exact ⟨obj,plain,w,e,c,u,(StringGet.probe_iff f plain).mpr proof⟩

theorem StringGet.test_iff (f : StringGet.Frame cfg cx p st l) :
    StringGet.Test cfg st cx l p a ↔ a.check p = true :=
  (StringGet.observation_iff f).trans (StringGet.observed_iff f.made f.stored).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.probe_iff
#print axioms JsProof.JSCert.Source.StringGet.observation_iff
#print axioms JsProof.JSCert.Source.StringGet.test_iff
