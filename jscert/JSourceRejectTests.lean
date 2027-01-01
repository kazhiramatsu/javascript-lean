import JSourceRejectSource

/-! Synthetic source controls. A successful parse does not promise
    that this restricted Test262 profile can verify the setup. The
    mode-specific result is obtained from the attempted definition. -/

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


def StringReject.overwrite := "\nv['0']='x';assert.sameValue(v[0],'x');"

def StringReject.replaceLength := "\nv.length='x';assert.sameValue(v.length,'x');"

def StringReject.check (word : Text) (key : Datum) : StringExotic.Program :=
  ⟨⟨true,[97,98],some (word,.text [120])⟩,[.same (.literal key) (.text [120])]⟩

def StringReject.first := StringReject.check [48] (.number (Number.ofNat 0))
def StringReject.len := StringReject.check StringBox.name (.text StringBox.name)

theorem StringReject.examples :
    StringGet.parseCut ByteIndex.box StringReject.overwrite = some StringReject.first ∧
    StringGet.parseCut ByteIndex.box StringReject.replaceLength = some StringReject.len := by
  constructor <;> rfl'

theorem StringReject.ab : Text.Valid [97,98] := (StringReplay.valid_iff _).mp (by decide)

theorem StringReject.control (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool)
    {body : String} {key : Datum} {old : Descriptor}
    (parsed : StringGet.parseCut ByteIndex.box body = some (StringReject.check word key))
    (hit : StringIndex.own [97,98] (StringIndex.base (some 70) [97,98]) (.string word)
      = some old) :
    let program := StringReject.check word key
    let out := StringReject.ending (StringGet.allocate StringReject.ab (by decide)) mode
    (∀ helpers, ¬ StringExotic.Verified helpers program) ∧
      StringReject.Attempt cfg cx mode program.setup word (.text [120]) out ∧
      (∀ call, StringReject.observed mode call [97,98] word (.primitive (.text [120]))
        out.val (StringBox.final StringReject.ab)) ∧
      (∀ other, StringReject.Attempt cfg cx mode program.setup word (.text [120]) other →
        other = out) := by
  intro program result
  have size : [97,98].length ≤ Arrays.maxLength := by decide
  obtain ⟨outside,actual,step,same,one⟩ := StringReject.cut cfg cx mode parsed rfl
    (word:=word) (x:=.text [120]) rfl StringReject.ab size hit
  have exactResult : actual = result :=
    (StringReject.define (cfg:=cfg) (cx:=cx) (v:=.primitive (.text [120])) (mode:=mode)
      (StringGet.allocate StringReject.ab size) rfl step.name
      (StringReject.fixed (StringReject.created StringReject.ab size) hit).1 hit).mp step.defined
  subst actual
  exact ⟨outside,step,same,one⟩

theorem StringReject.both (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let out := StringReject.ending (StringGet.allocate StringReject.ab (by decide)) mode
    StringReject.Attempt cfg cx mode StringReject.first.setup [48] (.text [120]) out ∧
    StringReject.Attempt cfg cx mode StringReject.len.setup StringBox.name (.text [120]) out := by
  have zero := StringDefine.index (str:=[97,98]) (i:=0) (by decide) (by decide)
  exact ⟨(StringReject.control (word:=[48]) (key:=.number (Number.ofNat 0))
    cfg cx mode StringReject.examples.1 zero).2.1,
    (StringReject.control (word:=StringBox.name) (key:=.text StringBox.name)
      (old:=StringBox.length [97,98]) cfg cx mode StringReject.examples.2 rfl).2.1⟩

theorem StringReject.wrong_success (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    ¬ StringReject.Attempt cfg cx mode StringReject.first.setup [48] (.text [120])
      (F.out_ter_2 (StringBox.final StringReject.ab) F.true_0) := by
  have zero := StringDefine.index (str:=[97,98]) (i:=0) (by decide) (by decide)
  have ctl := StringReject.control (word:=[48]) (key:=.number (Number.ofNat 0))
    cfg cx mode StringReject.examples.1 zero
  have heap := StringGet.allocate StringReject.ab (by decide)
  exact fun act => StringReject.distinct heap heap.layout.ready.state (ctl.2.2.2 _ act)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.examples
#print axioms JsProof.JSCert.Source.StringReject.ab
#print axioms JsProof.JSCert.Source.StringReject.control
#print axioms JsProof.JSCert.Source.StringReject.both
#print axioms JsProof.JSCert.Source.StringReject.wrong_success
