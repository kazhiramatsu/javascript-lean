import FlowLexicalShadowLoop
import FlowIfChoiceConditional
import Test262LexicalShadowBlocks

/-!
Sibling blocks share the old parent. The second declaration receives
a fresh address. Its active name and the closure retained from the first
block can be read independently in the same poststate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalShadowComposition
open Flow.Linear
open GeneratorMeta (V key num)
open AnnexEvalComposition (Trace)
open ClassicForCells (Cell)
open ForOf.Lexical (Atom Answer)
open LexicalShadow (accepted visit entry saved updated global)
variable {plan : LexicalShadow.Plan} {c : Cell} {v : Atom}
open LexicalShadow (Blocks Lane)
variable {b : Blocks} {p : LexicalShadow.Program}


def branch (b : Blocks) : Code Cell (TryFlow.Result Atom) :=
  (modify fun old => LexicalShadow.reenter old b.fixed b.second).bind fun _ =>
  .read fun fresh => (LexicalMemory.current fresh).bind fun actual =>
    .done (if accepted (some actual) b.checks.second then .normal (some .undef)
      else .thrown (.object 0))

def choose (b : Blocks) : Code Cell (TryFlow.Result Atom) :=
  IfChoiceComposition.select .undef Objects.Properties.truthy
    (.done (.ok (.primitive (.flag true)))) (branch b) (.done (.normal none))

theorem branch_eq (b : Blocks) (old : Cell) :
    effect (branch b) old = LexicalShadow.branch b old := by
  rw [branch,sequence,store_effect,modify_eq]
  dsimp only [Bind.bind,Option.map,Option.bind]
  rw [effect,sequence,LexicalMemory.current_eq,LexicalShadow.branch]
  dsimp only
  rw [LexicalShadow.current]; rfl

theorem choose_iff {old fresh : Cell} {out : TryFlow.Result Atom} :
    Trace (choose b) old out fresh ↔
      TryFlow.Conditional .undef Objects.Properties.truthy LexicalShadow.positive
        (LexicalShadow.branch b) TryFlow.empty old (out,fresh) :=
  IfChoiceComposition.select_iff (fun _ => rfl) (branch_eq b) (fun _ => rfl)

structure BlocksDone (b : Blocks) : Prop where
  extra : ∀ l v, b.extra = some (l,v) → Leaves (l.enter b.fixed) v
  before : Leaves b.old b.checks.first
  fresh : b.newCell.address ≠ b.old.address
  inside : Reads b.newCell b.checks.second
  executed : Trace (choose b) b.old (.normal (some .undef)) b.newCell
  restoredOuter : Leaves b.newCell b.main.outer
  archived : Trace (LexicalMemory.invoke b.old.capture) b.newCell.memory
    (.normal b.main.inner) b.newCell.memory

theorem blocks_iff : BlocksDone b ↔ LexicalShadow.BlocksDone b := by
  constructor
  · intro h
    exact ⟨fun l v seen => leaves_iff.mp (h.extra l v seen),
      leaves_iff.mp h.before,h.fresh,reads_iff.mp h.inside,choose_iff.mp h.executed,
      leaves_iff.mp h.restoredOuter,(LexicalMemory.invoke_iff.mp h.archived).1⟩
  · intro h
    exact ⟨fun l v seen => leaves_iff.mpr (h.extra l v seen),
      leaves_iff.mpr h.before,h.fresh,reads_iff.mpr h.inside,choose_iff.mpr h.executed,
      leaves_iff.mpr h.restoredOuter,LexicalMemory.invoke_iff.mpr ⟨h.archived,rfl⟩⟩

end JsProof.Test262.LexicalShadowComposition
