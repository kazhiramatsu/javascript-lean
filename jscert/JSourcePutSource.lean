import JSourcePutCompare
import JSourceRejectSource

/-! Obtain the real Put continuation on any successful parse touching
    a read-only field. The setup receipt gives independent traces of
    the internal CanPut, Put and attempted fresh definition. -/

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

variable {old : Descriptor} {i : Nat}


theorem StringPut.continuation (hit : StringIndex.own p.text
      (StringIndex.base (some 70) p.text) (.string word) = some old)
    {definition : E .t_out}
    (attempt : StringReject.Attempt cfg cx mode p word x definition) :
    let v := Objects.Value.primitive x
    let st := StringBox.final attempt.valid
    let l := StringBox.pointer attempt.valid
    let key := HeapReplay.key attempt.name
    let heap := StringGet.allocate attempt.valid attempt.size
    let out := StringPut.result heap mode
    (∀ can, PutAttempt.Can cfg st cx l key (StringOwn.Derives cfg st cx l key) can ↔
      can = F.out_ter_2 st F.false_0) ∧
    (∀ other, StringPut.Run cfg st cx l key v mode other ↔ other = out) ∧
    (∀ call, StringPut.matches mode call p.text word v out.val st) ∧
    (mode = true → out = definition) ∧
    (mode = false → out.val = normalOut st.val emptyRV ∧ definition.val = normalOut st.val no) := by
  intro v st l key heap final
  have exactDefinition : definition = StringReject.ending heap mode :=
    (StringReject.define (cfg:=cfg) (cx:=cx) (mode:=mode) (v:=v) heap rfl attempt.name
      (StringReject.fixed (StringReject.created attempt.valid attempt.size) hit).1 hit).mp attempt.defined
  refine ⟨fun _ => StringPut.query attempt.valid attempt.size attempt.name hit,
    fun _ => StringPut.closed attempt.valid attempt.size attempt.name hit,
    fun call => (StringPut.output attempt.valid attempt.size hit call).mpr rfl,?_,?_⟩
  · intro strict
    rw [exactDefinition]
    unfold final StringPut.result
    subst mode
    rfl
  · intro sloppy
    rw [exactDefinition]
    unfold final StringPut.result
    subst mode
    exact ⟨void_result heap.state,StringReject.sloppy heap⟩

theorem StringPut.script {ts : Lex.Tokens} {a b effective : String}
    (cfg : Input) (cx : E .t_execution_ctx)
    (lex : LexedWith (DataViewNumericScan.lexCut a b) mode effective ts)
    (read : StringExotic.parse ts = some program)
    (construct : program.setup.construct = true)
    (assignment : program.setup.write = some (word,x))
    (valid : Text.Valid program.setup.text) (size : program.setup.text.length ≤ Arrays.maxLength)
    (hit : StringIndex.own program.setup.text (StringIndex.base (some 70) program.setup.text)
      (.string word) = some old) :
    ∃ definition, ∃ attempt : StringReject.Attempt cfg cx mode program.setup word x definition,
      let st := StringBox.final valid
      let l := StringBox.pointer valid
      let key := HeapReplay.key attempt.name
      let out := StringPut.result (StringGet.allocate valid size) mode
      (∀ actual, StringPut.Run cfg st cx l key (.primitive x) mode actual ↔ actual = out) ∧
      (∀ call, StringPut.matches mode call program.setup.text word (.primitive x) out.val st) ∧
      (mode = true → out = definition) ∧
      (mode = false → out.val = normalOut st.val emptyRV ∧ definition.val = normalOut st.val no) := by
  obtain ⟨_,definition,attempt,_⟩ :=
    StringReject.script cfg cx lex read construct assignment valid size hit
  exact ⟨definition,attempt,(StringPut.continuation hit attempt).2⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringPut.continuation
#print axioms JsProof.JSCert.Source.StringPut.script
