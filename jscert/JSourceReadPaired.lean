import JSourceReadReceipt

/-! On the older test adapter's smaller domain the prior and corrected
    operations give exactly the same full results at every assertion.
    The strict extension is established separately. -/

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

theorem StringGet.covered (str : Text) (ok : StringReplay.covered word = true) :
    UniqueGet.answerAt o str word = some (StringIndex.own str o (.string word)) := by
  have eq : IndexReport.answer str word = some (StringIndex.property str (.string word)) := by
    have bound := ((Bool.and_eq_true ..).mp ok).2
    cases ix : StringIndex.index (.string word) with
    | none =>
      rw [ix] at bound
      rw [IndexReport.answer,ite_eq_left bound,StringIndex.property,ix]
      rfl
    | some i =>
      rw [ix] at bound
      have small := (NumberInput.arithmetic i).mp ((StringReplay.canonical_iff i).mp bound)
      have name : word = ByteIndex.digits i := Key.string.inj (StringIndex.index_iff.mp ix).2
      rw [name]
      exact IndexReport.within _ small
  rw [UniqueGet.answerAt,StringIndex.own]
  cases o.own (.string word) with
  | none => exact eq
  | some => rfl

def StringGet.Paired (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (p : Setup) (a : Assertion) : Prop :=
  ∃ word, ∃ valid : Text.Valid word, ∃ d x,
    StringGet.Receipt cfg st cx l p a word valid d x ∧
    (∀ r, Execution.Derives cfg (.spec st cx
      (F.spec_object_get_own_prop_2 l (HeapReplay.key valid)) r) ↔
      r.val = answer st.val (readDescriptor d)) ∧
    ∀ out, Execution.Derives cfg (.expr st cx
      (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
      out.val = normalOut st.val (.val (.primitive x))

theorem StringGet.paired (f : StringGet.Frame cfg cx p st l)
    (receipt : StringGet.Certified cfg st cx l p a)
    (gate : StringReplay.lineGate p a = true) :
    StringGet.Paired cfg st cx l p a := by
  obtain ⟨k,valid,d,x,checked⟩ := receipt
  rw [StringReplay.lineGate,checked.key] at gate
  obtain ⟨obj,lookup,seen⟩ := checked.found
  have object : obj = StringGet.node p := Option.some.inj
    (lookup.symm.trans (StringGet.location f.made))
  subst obj
  have found := (StringGet.modern f.made (.string k)).symm.trans seen
  have agreement := StringGet.covered (o := StringGet.table p) (word := k)
    p.text ((Bool.and_eq_true ..).mp gate).1
  exact ⟨k,valid,d,x,checked,fun _ => StringGet.prior_own f.heap valid (agreement.trans
    (congrArg some found)), fun out => (StringGet.matching f.heap valid agreement out).trans
    (checked.returned out)⟩

def StringGet.Comparison (cfg : Input) (cx : E .t_execution_ctx)
    (helpers : Bool) (program : StringExotic.Program) :=
  StringGet.Verified cfg cx helpers program ∧
  ∃ st l, StringGet.Frame cfg cx program.setup st l ∧
  ∀ (i : Nat) a, program.tests[i]? = some a → StringGet.Paired cfg st cx l program.setup a

theorem StringGet.comparison (checked : StringGet.Verified cfg cx helpers program)
    (gate : StringReplay.gate program = true) : StringGet.Comparison cfg cx helpers program := by
  obtain ⟨st,l,f,each⟩ := StringGet.at_index checked
  refine ⟨checked,st,l,f,?_⟩
  intro i a h
  have all := ((Bool.and_eq_true ..).mp gate).2
  exact StringGet.paired f (each i a h) (List.all_eq_true.mp all _ (List.mem_of_getElem? h))

theorem StringGet.compared (cfg : Input) (cx : E .t_execution_ctx)
    {a b body : String} {ts : Lex.Tokens}
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts)
    (parsed : StringExotic.parse ts = some program)
    (ok : StringExotic.check helpers program = true)
    (gate : StringReplay.gate program = true) : StringGet.Comparison cfg cx helpers program :=
  StringGet.comparison ((StringGet.program_iff cfg cx tokens parsed).mpr ok) gate

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.covered
#print axioms JsProof.JSCert.Source.StringGet.paired
#print axioms JsProof.JSCert.Source.StringGet.comparison
#print axioms JsProof.JSCert.Source.StringGet.compared
