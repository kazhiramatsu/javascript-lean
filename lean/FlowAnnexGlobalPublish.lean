import FlowAnnexGlobalProbe
import FlowAnnexPropertyPublish
import Test262AnnexGlobalPublish

/-!
Allocate the lexical function exactly once. Both the variable write
and the independent ordinary Set start in the post-allocation state.
The independent check never re-applies the write to the committed
state. Its node list, global receiver and helper status must match.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexGlobalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexProperty (Initial self view expectation afterProbe)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u z out : State} {v : V} {strict flag undo : Bool}
  {d : Flags} {b : Block} {k : Initial}


open AnnexEvalComposition (choose choose_eq enter enter_eq write write_eq)
open AnnexPropertyComposition (assignment assignment_iff gate)
open DescriptorScripts (Store)

def agree (h : Store) : Code State Unit :=
  .read fun s =>
    insist (decide (h.nodes = (view s).nodes)) <|
    insist (decide (h.node globalId = some s.globals)) <|
    insist (decide (h.extra.invalid = false)) (.done ())

theorem agree_iff {h : Store} : Trace (agree h) s () t ↔
    h.nodes = (view s).nodes ∧ h.node globalId = some s.globals ∧
    h.extra.invalid = false ∧ s = t := by
  rw [agree,read_iff,test_iff,test_iff,test_iff,done_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun a => a.2,fun e => ⟨rfl,e⟩⟩

def confirm (source : Store) (fn : V) : Code State Unit :=
  (isolate source (assignment fn source.nodes.length)).bind fun
    | (.normal true,q) => agree q
    | _ => .blocked "ordinary Set did not report success"

theorem confirm_iff {source : Store} : Trace (confirm source v) s () t ↔
    ∃ h, Objects.Set DescriptorScripts.invoke source globalId (key "f") v self
      source.nodes.length (.normal true,h) ∧ h.nodes = (view s).nodes ∧
      h.node globalId = some s.globals ∧ h.extra.invalid = false ∧ s = t := by
  rw [confirm,bind_iff]
  constructor
  · rintro ⟨⟨result,h⟩,u,op,rest⟩
    obtain ⟨set,rfl⟩ := isolate_trace.mp op
    cases result with
    | normal b =>
      cases b with
      | true => exact ⟨h,assignment_iff.mp set,agree_iff.mp rest⟩
      | false => cases Flow.VM.execution_iff.mp rest
    | _ => cases Flow.VM.execution_iff.mp rest
  · rintro ⟨h,op,rest⟩
    exact ⟨(.normal true,h),_,isolate_trace.mpr ⟨assignment_iff.mpr op,rfl⟩,agree_iff.mpr rest⟩

def publish (b : Block) : Code State Unit :=
  (choose b.form.control).bind fun
    | .f => (enter b.result).bind fun f => .read fun prior =>
      (write .global .f f).bind fun _ => confirm (view prior) f
    | .alternate => .blocked "unselected function"

theorem publish_iff : Trace (publish b) s () t ↔ AnnexGlobal.Published b s t := by
  have yes : effect (choose b.form.control) s = some (.f,s) := by
    rw [choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  rw [Trace,store_trace,publish,store_continue yes]
  dsimp only
  rw [store_continue (enter_eq ..),store_read,← store_trace]
  constructor
  · intro done
    obtain ⟨_,first,rest⟩ := then_iff.mp done
    obtain ⟨_,ran,nodes,node,status,rfl⟩ := confirm_iff.mp rest
    have copy := AnnexEvalComposition.write_iff.mp first
    exact ⟨AnnexEval.selects _,AnnexEval.publish_iff.mp copy,_,ran,nodes,node,status⟩
  · intro done
    obtain ⟨_,ran,nodes,node,status⟩ := done.set
    exact then_iff.mpr ⟨_,AnnexEvalComposition.write_iff.mpr done.copied.frame,
      confirm_iff.mpr ⟨_,ran,nodes,node,status,rfl⟩⟩

end JsProof.Test262.AnnexGlobalComposition
