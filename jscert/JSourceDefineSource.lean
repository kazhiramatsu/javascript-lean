import JSourceDefineResult

/-! All setup and assertion steps on one state. Only source decoding,
    the assertion language, the helper flag and the list of host power
    requests are shared with the pinned profile. -/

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

variable {mode : Bool} {post : E .t_state}


def StringDefine.Verified (cfg : Input) (cx : E .t_execution_ctx) (mode helpers : Bool)
    (program : StringExotic.Program) : Prop :=
  program.tests.any StringExotic.helper = helpers ∧ program.tests.isEmpty = false ∧
  ∃ st l, StringDefine.Frame cfg cx mode program.setup st l ∧
    BigIntMethod.Visits (StringGet.Test cfg st cx l program.setup) program.tests

theorem StringDefine.verified_iff :
    StringDefine.Verified cfg cx mode helpers program ↔
    StringGet.Verified cfg cx helpers program := by
  constructor
  · rintro ⟨inc,present,st,l,f,checked⟩
    exact ⟨inc,present,st,l,StringDefine.to_read f,f.invoked,checked⟩
  · rintro ⟨inc,present,st,l,f,_,checked⟩
    exact ⟨inc,present,st,l,StringDefine.of_read mode f,checked⟩

theorem StringDefine.check_iff (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    StringGet.check helpers program = true ↔ StringDefine.Verified cfg cx mode helpers program :=
  (StringGet.check_iff cfg cx).trans StringDefine.verified_iff.symm

theorem StringDefine.at_index (checked : StringDefine.Verified cfg cx mode helpers program) :
    ∃ st l, StringDefine.Frame cfg cx mode program.setup st l ∧
      ∀ (i : Nat) a, program.tests[i]? = some a →
        StringGet.Certified cfg st cx l program.setup a := by
  obtain ⟨s,p,f,indexed⟩ := StringGet.at_index (StringDefine.verified_iff.mp checked)
  exact ⟨s,p,StringDefine.of_read mode f,indexed⟩

def StringDefine.Pass (cfg : Input) (cx : E .t_execution_ctx) (helpers : Bool)
    (powers : List (Nat × Nat)) (mode : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) mode effective ts ∧
    StringExotic.parse ts = some p ∧ StringExotic.operands p = powers ∧
    StringDefine.Verified cfg cx mode helpers p

theorem StringDefine.pass_iff {powers : List (Nat × Nat)} {effective : String}
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringDefine.Pass cfg cx helpers powers mode effective ↔
      StringExotic.Pass helpers powers mode effective := by
  rw [← StringGet.pass_iff cfg cx]
  simp only [StringDefine.Pass,StringGet.Pass,StringDefine.verified_iff]

theorem StringDefine.actual {ts : Lex.Tokens} {a b effective : String}
    (cfg : Input) (cx : E .t_execution_ctx)
    (lex : LexedWith (DataViewNumericScan.lexCut a b) mode effective ts)
    (parsed : StringExotic.parse ts = some program) :
    StringDefine.Verified cfg cx mode helpers program ↔ StringExotic.Verified helpers program :=
  StringDefine.verified_iff.trans (StringGet.source_iff cfg cx lex parsed)

theorem StringDefine.compare {powers : List (Nat × Nat)} {effective : String}
    (cfg : Input) (cx : E .t_execution_ctx)
    (seen : StringExotic.Pass helpers powers mode effective) :
    ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) mode effective ts ∧
      StringExotic.parse ts = some p ∧ StringExotic.operands p = powers ∧
      ∃ st l, StringDefine.Frame cfg cx mode p.setup st l ∧
        (∀ word x, p.setup.write = some (word,x) →
          ∀ call : Calls BoxedBrand.State, ∀ outcome,
          Objects.Set call (StringExotic.heap p.setup.text) freshId (.string word)
            (.primitive x) (.object freshId) 3 outcome ↔ outcome = (.normal true,p.setup.after)) ∧
        ∀ (i : Nat) a, p.tests[i]? = some a → StringGet.Certified cfg st cx l p.setup a := by
  obtain ⟨a,b,ts,p,lex,parsed,params,ok⟩ := seen
  obtain ⟨s,ptr,f,checked⟩ := StringDefine.at_index
    ((StringDefine.actual cfg cx lex parsed).mpr ok)
  exact ⟨a,b,ts,p,lex,parsed,params,s,ptr,f,fun _ _ h call => (StringDefine.set_all f h call).1,
    checked⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringDefine.verified_iff
#print axioms JsProof.JSCert.Source.StringDefine.check_iff
#print axioms JsProof.JSCert.Source.StringDefine.at_index
#print axioms JsProof.JSCert.Source.StringDefine.pass_iff
#print axioms JsProof.JSCert.Source.StringDefine.actual
#print axioms JsProof.JSCert.Source.StringDefine.compare
