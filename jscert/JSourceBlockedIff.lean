import JSourceBlockedStart

/-! A complete decision for the outermost own-property request.
There is no output at the exceptional spelling. Everywhere else the
computed descriptor is the unique possible output of Execution. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

variable {q : GetRequest} {r : Getter}

theorem Forced.decision {s out : T} (result : Forced.Result s str word out) :
    ∃ d, IndexReport.answer str word = some d ∧ out = answer s (readDescriptor d) := by
  unfold Forced.Result at result
  by_cases changed : StringReplay.different word = true
  · rw [ite_eq_left changed] at result
    exact ⟨none, by rw [IndexReport.answer,ite_eq_left changed], result⟩
  rw [ite_eq_right changed] at result
  obtain ⟨x,bound,rfl⟩ := (NumberInput.unchanged word).mp (Bool.eq_false_iff.mpr changed)
  have small : x < 2147483648 := by
    apply Nat.lt_of_le_of_ne bound
    intro eq
    exact (Int.not_lt_of_ge result.1.1) ((NumberInput.hazard x).mpr eq).2
  refine ⟨_,IndexReport.within _ small,?_⟩
  have cast : StringReplay.signed (ByteIndex.digits x) = x := ((NumberInput.arithmetic x).mpr small).1
  rw [result.2,cast,ByteIndex.reply,ByteIndex.standard str (Nat.lt_trans small (by decide))]
  rfl

theorem Forced.classify (box : Forced.Record st.val locn str word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop" [locn,units word]) :
    ∃ d, IndexReport.answer str word = some d ∧ r.val = answer st.val (readDescriptor d) :=
  Forced.decision (Forced.request box run code)

theorem Forced.deterministic (box : Forced.Record st.val locn str word)
    (code : q.val = .node "spec_object_get_own_prop" [locn,units word])
    {cfg' : Input} {cx' : E .t_execution_ctx} {r' : Getter}
    (one : Execution.Derives cfg (.spec st cx q r))
    (two : Execution.Derives cfg' (.spec st cx' q r')) : r = r' := by
  obtain ⟨d,hd,a⟩ := Forced.classify box one code
  obtain ⟨e,he,b⟩ := Forced.classify box two code
  cases Option.some.inj (hd.symm.trans he)
  exact Subtype.ext (a.trans b.symm)

def Forced.ask (str word : Text) (good : Text.Valid str) (valid : Text.Valid word)
    (cx : E .t_execution_ctx) (out : Getter) : Judgment :=
  .spec (ByteIndex.state str good) cx
    (F.spec_object_get_own_prop_2 (ByteIndex.location str good) (ByteIndex.asString word valid)) out

theorem Forced.iff (good : Text.Valid str) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) (out : Getter) :
    Execution.Derives cfg (Forced.ask str word good valid cx out) ↔
      ∃ d, IndexReport.answer str word = some d ∧
        out.val = answer (ByteIndex.store str) (readDescriptor d) := by
  constructor
  · intro run
    unfold Forced.ask at run
    apply Forced.classify (Forced.record str word) run
    exact node_eq r832 (both_ok (by simp [ByteIndex.location,loc,T.ok]) (text_clean _))
  · rintro ⟨d,report,eq⟩
    have found := IndexReport.lookup good valid report
    obtain ⟨key,other,same,_,proof,descriptor⟩ := found.paired cfg cx
    have keyEq : key = ByteIndex.asString word valid := Subtype.ext same
    have outEq : other = out := Subtype.ext (descriptor.trans eq.symm)
    rw [keyEq,outEq] at proof
    exact proof

theorem Forced.blocked (good : Text.Valid str) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    (¬ ∃ out, Execution.Derives cfg (Forced.ask str word good valid cx out)) ↔
      word = decimalUnits := by
  constructor
  · intro no
    apply (IndexReport.excluded str word).mp
    cases h : IndexReport.answer str word with
    | none => rfl
    | some d =>
      obtain ⟨_,out,_,_,_,eq⟩ := (IndexReport.lookup good valid h).paired cfg cx
      exact False.elim (no ⟨out,(Forced.iff good valid cfg cx _).mpr ⟨d,h,eq⟩⟩)
  · rintro eq ⟨out,run⟩
    obtain ⟨d,h,_⟩ := (Forced.iff good valid cfg cx out).mp run
    rw [(IndexReport.excluded _ _).mpr eq] at h
    contradiction

theorem Forced.exact (good : Text.Valid str) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) (d : Option Descriptor) :
    (∃ out, Execution.Derives cfg (Forced.ask str word good valid cx out) ∧
      out.val = answer (ByteIndex.store str) (readDescriptor d)) ↔
    IndexReport.answer str word = some d := by
  constructor
  · rintro ⟨out,run,eq⟩
    obtain ⟨e,known,seen⟩ := (Forced.iff good valid cfg cx out).mp run
    have same := (pair_args (T.node.inj (seen.symm.trans eq)).2).2
    have dd : e = d := by
      cases e <;> cases d <;> cases same <;> rfl
    exact dd ▸ known
  · intro known
    obtain ⟨_,out,_,_,_,eq⟩ := (IndexReport.lookup good valid known).paired cfg cx
    exact ⟨out,(Forced.iff good valid cfg cx _).mpr ⟨d,known,eq⟩,eq⟩

theorem Forced.modern (good : Text.Valid str) (valid : Text.Valid word)
    (size : str.length ≤ Arrays.maxLength) (cfg : Input) (cx : E .t_execution_ctx) :
    (∃ out, Execution.Derives cfg (Forced.ask str word good valid cx out) ∧
      out.val = answer (ByteIndex.store str)
        (readDescriptor (StringIndex.property str (.string word)))) ↔
    word ≠ decimalUnits ∧ ∀ i, i < str.length → word = ByteIndex.digits i → i < 2147483648 :=
  (Forced.exact good valid cfg cx _).trans (IndexReport.agreement str word size)
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Forced.decision
#print axioms JsProof.JSCert.Source.Forced.classify
#print axioms JsProof.JSCert.Source.Forced.deterministic
#print axioms JsProof.JSCert.Source.Forced.iff
#print axioms JsProof.JSCert.Source.Forced.blocked
#print axioms JsProof.JSCert.Source.Forced.exact
#print axioms JsProof.JSCert.Source.Forced.modern
