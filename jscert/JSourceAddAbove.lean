import JSourceAddHistory
import JSourcePutCompare

/-! On a real in-bounds unit above the signed cut, the old full
    Put adds an ordinary shadow. That return differs in both modes
    from the read-only result. Subsequent lookup finds the shadow. -/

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

open Typed.Invariant.Script.AddSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}

variable {a : T} {mode w enum conf : Bool} {base : Objects.Value}
  {b : E .t_bool} {val : E .t_value} {own : Getter → Prop}

open JsProof.Test262
variable {prior : E .t_out} {item : E .t_value}


variable {x : Datum} {i : Nat}

theorem StringAdd.changed (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (absent : o.own (.string word) = none)
    (x : Datum) (mode : Bool) :
    F.out_void_1 (heap.layout.ready.put valid (.fresh (.primitive x))) ≠
      StringPut.result heap mode := by
  intro same
  cases mode with
  | false => exact StringAdd.post_changed heap valid absent (StringAdd.void_post heap.state same)
  | true =>
    have safe : StateOK (heap.layout.ready.put valid (.fresh (.primitive x))).val :=
      (heap.put valid x true true true).state
    have clash := (void_result safe).symm.trans
      ((congrArg Subtype.val same).trans (StringReject.strict heap))
    have tag := congrArg (fun t => ((t.atN 1).atN 0).tag) clash
    change ("restype_normal" : String) = "restype_throw" at tag
    contradiction

theorem StringAdd.after (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (x : Datum) (cfg : Input) (cx : E .t_execution_ctx) :
    let post := heap.layout.ready.put valid (.fresh (.primitive x))
    let key := HeapReplay.key valid
    (∀ out, Execution.Derives cfg (.expr post cx (F.spec_object_get_2 l key) out) ↔
      out.val = normalOut post.val (T.val (.primitive x))) ∧
    (∀ out, StringGet.Call cfg (.expr post cx (F.spec_object_get_2 l key) out) ↔
      out.val = normalOut post.val (T.val (.primitive x))) := by
  intro post key
  have next := heap.put valid x true true true
  have hit : (o.put (.string word) (.fresh (.primitive x))).own (.string word) =
      some (.fresh (.primitive x)) := Object.own_put _ _ _
  have seen : StringIndex.own str (o.put (.string word) (.fresh (.primitive x))) (.string word) =
      some (.fresh (.primitive x)) := by rw [StringIndex.own,hit]
  have unchanged : StringGet.Unchanged cfg post cx l valid := by
    apply StringGet.matching next valid
    change UniqueGet.answerAt (o.put (.string word) (.fresh (.primitive x))) str word = _
    rw [UniqueGet.answerAt,hit]
    exact (congrArg some seen).symm
  have checked := fun out => StringGet.iff (cfg:=cfg) (cx:=cx) (out:=out)
    next valid seen (fun h => nomatch h) .data
  exact ⟨fun out => (unchanged out).trans (checked out),checked⟩

theorem StringAdd.above (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (above : 2147483648 < i) (inside : i < str.length)
    (x : Datum) (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let heap := StringGet.allocate valid size
    let name := NumberInput.valid i
    let key := HeapReplay.key name
    let st := StringBox.final valid
    let l := StringBox.pointer valid
    let next := heap.layout.ready.put name (.fresh (.primitive x))
    let old := F.out_void_1 next
    let corrected := StringPut.result heap mode
    (∀ out, StringPut.Original cfg st cx l key (.primitive x) mode out ↔ out = old) ∧
    (∀ out, StringPut.Run cfg st cx l key (.primitive x) mode out ↔ out = corrected) ∧
    old ≠ corrected ∧
    (∀ out, Execution.Derives cfg (.expr next cx (F.spec_object_get_2 l key) out) ↔
      out.val = normalOut next.val (.val (.primitive x))) ∧
    (∀ call, StringPut.matches mode call str (ByteIndex.digits i) (.primitive x)
      corrected.val st) := by
  intro heap name key st l next old corrected
  have miss := StringIndex.base_separate size (some 70) i inside
  have prior : UniqueGet.answerAt (StringIndex.base (some 70) str) str (ByteIndex.digits i) =
      some none := by
    rw [UniqueGet.answerAt]
    change (match (StringIndex.base (some 70) str).own (Assign.indexKey i) with
      | some d => some (some d)
      | none => IndexReport.answer str (ByteIndex.digits i)) = _
    rw [miss]
    exact IndexReport.beyond str above
  have seen := StringDefine.index size inside
  exact ⟨fun _ => StringAdd.original heap rfl name (StringAdd.decimal i) prior,
    fun _ => StringPut.closed valid size name seen,
    StringAdd.changed heap name miss x mode,(StringAdd.after heap name x cfg cx).1,
    fun call => (StringPut.output valid size seen call).mpr rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.changed
#print axioms JsProof.JSCert.Source.StringAdd.after
#print axioms JsProof.JSCert.Source.StringAdd.above
