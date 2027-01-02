import FlowTypedRABChange
import FlowLinearAsk
import Test262IteratorStableTape

/-! The stable-view profiles share resize and fill statements. A fill
checks each index anew before committing one logical cell. The byte
store, tracked separately, establishes that every access is valid. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSequence
open Flow.Linear (Code machine effect ask require isolate)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorStable (Engine Action Mutation Rule setCell Steps)
open TypedResizeComposition (snapshot snapshot_iff)
open DataViewFlow (Trace)
variable {A D : Type} {e : Element} {le : Bool} {s t : Buffer} {b d : Block}
  {i n x : Nat} {rule : Rule} {m : Mutation} {eng : Engine A}
  {q : A} {xs ys : List (Action A)}

def fill (rule : Rule) : Nat → Nat → Code Buffer Unit
  | _,0 => .done ()
  | i,n+1 => .read fun s =>
    require (i < s.size) <| .write (setCell s i (rule.value i)) (fill rule (i+1) n)

theorem fills (ran : ResizeAccess.Fill e le rule i n s b d) :
    Runs machine (fill rule i n) s () (rule.write i n s) := by
  induction n generalizing i s b with
  | zero => exact .done
  | succ n ih =>
    obtain ⟨_,first,rest⟩ := ran
    have valid : i < s.size := (TypedStorage.cell_iff.mp first).index
    exact .read (Flow.Linear.require_iff.mpr ⟨valid,.write (ih rest)⟩)

def mutate : Mutation → Code Buffer Unit
  | .resize n => require (n ≤ 8) <| .read fun s => .write (s.after n) (.done ())
  | .fill w => .read fun s => fill w.rule w.start (w.size s)

theorem mutates (image : Image e le s b) (ran : ResizeAccess.Changed e le s b m d) :
    Runs machine (mutate m) s () (m.apply s) := by
  cases m with
  | resize n =>
    have room : n * e.bytes ≤ b.maximum := by
      cases TypedResizeComposition.adjust_iff.mp ran with
      | transferred valid => exact valid
    rw [image.max] at room
    exact Flow.Linear.require_iff.mpr
      ⟨Nat.le_of_mul_le_mul_right room e.positive,.read (.write .done)⟩
  | fill w => exact .read (fills ran)

end JsProof.Test262.ResizeSequence
