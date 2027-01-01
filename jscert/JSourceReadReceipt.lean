import JSourceReadCompare

/-! An indexable receipt for each checked assertion binds the key,
    descriptor, exact value, final state and every possible Get result.
    Both comparisons include the prior child when it applies. -/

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

variable {u : Nat}

structure StringGet.Receipt (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (p : Setup) (a : Assertion) (word : Text)
    (valid : Text.Valid word) (d : Option Descriptor) (x : Datum) : Prop where
  key : StringReplay.resolved a = some word
  value : StringReplay.value p a = some x
  found : ∃ obj, p.after.node freshId = some obj ∧ obj.own (.string word) = d
  test : StringGet.Test cfg st cx l p a
  modern : ∀ call : Calls BoxedBrand.State, ∀ receiver outcome,
    Get call p.after freshId (.string word) receiver 3 outcome ↔
      outcome = (.normal (.primitive x),p.after)
  own : ∀ r, StringOwn.Derives cfg st cx l (HeapReplay.key valid) r ↔
    r.val = answer st.val (readDescriptor d)
  returned : ∀ out, StringGet.Call cfg (.expr st cx
    (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
    out.val = normalOut st.val (.val (.primitive x))
  prior : StringGet.Unchanged cfg st cx l valid ↔
    ((StringGet.table p).own (.string word) = none → word ≠ Restore.decimalUnits ∧
      ∀ i, i < p.text.length → word = ByteIndex.digits i → i < 2147483648)

theorem StringGet.receipt (f : StringGet.Frame cfg cx p st l)
    (ok : StringGet.Test cfg st cx l p a)
    (valid : Text.Valid word)
    (name : StringReplay.resolved a = some word)
    (value : StringReplay.value p a = some x)
    (found : StringIndex.own p.text (StringGet.table p) (.string word) = d)
    (yields : UniqueGet.Yields d (.primitive x))
    (license : d = none → StringExotic.available word = true) :
    StringGet.Receipt cfg st cx l p a word valid d x := by
  have licensed : StringIndex.own p.text (StringGet.table p) (.string word) = none →
      StringExotic.available word = true := by rw [found]; exact license
  have source := (StringGet.read_eq f.made licensed).trans
    (StringGet.pick_iff.mpr (found.symm ▸ yields))
  refine ⟨name,value,⟨_,StringGet.location f.made,(StringGet.modern f.made _).trans found⟩,
    ok,?_,?_,fun _ => StringGet.iff f.heap valid found license yields,StringGet.unchanged_iff f.heap valid⟩
  · intro call receiver outcome
    have read := StringExotic.reads source call receiver
    exact ⟨fun got => Option.some.inj ((Objects.get_iff.mp got).symm.trans
      (Objects.get_iff.mp read)),fun eq => eq.symm ▸ read⟩
  · intro r
    rw [StringOwn.iff f.heap.layout valid,found]

def StringGet.Certified (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (p : Setup) (a : Assertion) :=
  ∃ word, ∃ valid : Text.Valid word, ∃ d x, StringGet.Receipt cfg st cx l p a word valid d x

theorem StringGet.certified (f : StringGet.Frame cfg cx p st l)
    (ok : StringGet.Test cfg st cx l p a) : StringGet.Certified cfg st cx l p a := by
  cases a with
  | same q x =>
    obtain ⟨k,resolved,seen⟩ := ok
    have valid := StringGet.resolved resolved
    have yields := (StringGet.observes f.heap valid (fun _ => resolved.1)).mp seen
    exact ⟨k,valid,_,x,StringGet.receipt (a := .same q x) f ⟨k,resolved,seen⟩ valid
      (StringReplay.key_iff.mpr resolved) rfl rfl yields (fun _ => resolved.1)⟩
  | verify k w e c =>
    obtain ⟨obj,plain,nw,yes,nc,u,proof⟩ := ok
    have test : StringGet.Test cfg st cx l p (.verify k w e c) :=
      ⟨obj,plain,nw,yes,nc,u,proof⟩
    have probed := (StringGet.probe_iff f plain).mp proof
    obtain ⟨valid,r,run,eq⟩ := proof
    have value : StringReplay.value p (.verify k w e c) = some (.text [u]) := by
      rw [StringReplay.value,StringExotic.probeUnit,(StringGet.probed f.made).mp probed]
      rfl
    have hit := (StringOwn.total f.heap.layout valid cfg cx (some (StringIndex.data u))).mp
      ⟨r,run,eq⟩
    exact ⟨k,valid,_,_,StringGet.receipt f test valid rfl value hit .data (fun eq => nomatch eq)⟩

theorem StringGet.at_index (checked : StringGet.Verified cfg cx helpers program) :
    ∃ st l, StringGet.Frame cfg cx program.setup st l ∧
    ∀ (i : Nat) a, program.tests[i]? = some a → StringGet.Certified cfg st cx l program.setup a := by
  obtain ⟨_,_,st,l,f,_,tested⟩ := checked
  refine ⟨st,l,f,?_⟩
  generalize program.tests = tests at tested ⊢
  induction tested with
  | nil => intro i a h; simp at h
  | cons head _ ih =>
    intro i a h
    cases i with
    | zero => cases h; exact StringGet.certified f head
    | succ i => exact ih i a h

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.receipt
#print axioms JsProof.JSCert.Source.StringGet.certified
#print axioms JsProof.JSCert.Source.StringGet.at_index
