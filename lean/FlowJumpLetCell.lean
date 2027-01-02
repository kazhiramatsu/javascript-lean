import FlowJumpRouteLoop
import FlowLexicalMemoryCell
import FlowIfChoiceConditional
import Test262JumpLet

/-!
A live let write updates the current slot. A copy during the loop
update archives that slot and allocates a fresh address. The counter
is kept separately from the cell's binary64 view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLet (Simple Nested Body initial shadow ticks innerResult output)
abbrev World := JumpLet.Frame
abbrev Script := JumpLet.Program
variable {s t : World} {p : Script} {r : TryFlow.Result V} {n fuel : Nat}
  {x : Block World V} {a : JumpLet.Action}

def bump (width : Nat) : Code World Unit :=
  .read fun s =>
    (isolate s.cell (LexicalMemory.write (ForOf.Lexical.num (s.index+1)))).bind fun (_,next) =>
      .write ⟨next.history,s.index+1,s.total⟩
        (.read fun t => .write {t with total := t.total+width} (.done ()))

def copy : Code World Unit :=
  .read fun s => (isolate s.cell LexicalMemory.copy).bind fun (_,next) =>
    .write {s with history := next.history} (.done ())

theorem bump_eq (width s) : effect (bump width) s = some ((),s.bump width) := by
  rw [bump,effect,sequence,isolate_eq,store_effect,LexicalMemory.write_eq,
    (JumpLet.written s width).1]
  rfl

theorem copy_eq (s) : effect copy s = some ((),s.copy) := by
  rw [copy,effect,sequence,isolate_eq,store_effect,LexicalMemory.copy_eq,← (JumpLet.copied s).1]
  rfl

theorem update (width : Nat) (s : World) :
    Trace ((bump width).bind fun _ => copy) s () (s.next width) ∧
    Trace (LexicalMemory.write (ForOf.Lexical.num (s.index+1))) s.cell () (s.bump width).cell ∧
    Trace LexicalMemory.copy (s.bump width).cell () (s.next width).cell ∧
    s.cell.address ≠ (s.next width).cell.address := by
  refine ⟨then_iff.mpr ⟨_,trace_iff.mpr (bump_eq width s),
    trace_iff.mpr (copy_eq (s.bump width))⟩,LexicalMemory.written.mpr (JumpLet.written s width).1,
    LexicalMemory.copied.mpr (JumpLet.copied (s.bump width)).1.symm,?_⟩
  rw [← (JumpLet.written s width).2.1]
  exact (JumpLet.copied (s.bump width)).2.1

theorem archived (width n : Nat) (s : World) :
    let h := (JumpLet.advance width (n+1) s).cell.memory
    Trace (LexicalMemory.invoke s.cell.capture) h (.normal (ForOf.Lexical.num (s.index+1))) h :=
  LexicalMemory.invoke_iff.mpr ⟨JumpLet.retained width n s,rfl⟩

def loop (limit : Nat) (labels : List String) (body : Block World V) : Actions World V where
  test := .read fun s => .done ((Number.ofNat s.index).lt (Number.ofNat limit))
  body := JumpRoute.adapt labels body
  update := copy

theorem model (ok : Implements x a) (limit labels) :
    Models (loop limit labels x) (JumpLet.machine limit labels a) :=
  ⟨fun _ => rfl,JumpRoute.adapt_eq ok labels,fun s => by
    change store copy s = some s.copy
    rw [store,copy_eq];rfl⟩

end JsProof.Test262.JumpLetComposition
