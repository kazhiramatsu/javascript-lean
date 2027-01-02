import FlowClassicForSimulation
import FlowLexicalMemoryCell
import Test262ClassicForCountPrecision

/-!
The loop reads the captured x before each addition. Its arithmetic uses
the small integer representation only after checking the live value.
The state projection is a simulation on cells retaining this operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForCountComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Execution execution_iff finishAt finish_iff Simulation)
open ForOf (Exit Fault Scalar)
open ForOf.Lexical (Answer num)
open ClassicForCells (Cell)
open ClassicForCount (current result total)
variable {x z n k limit : Nat} {fixed : Bool} {labels : List String}


abbrev World := ClassicForCount.State

def clone {S : Type} (view : S → Cell) (set : S → Cell → S) : Code S (Except Fault Unit) :=
  .read fun s =>
    (isolate (view s) LexicalMemory.copy).bind fun d =>
      .write (set s d.2) (.done (.ok ()))

theorem clone_eq {S : Type} (view : S → Cell) (set : S → Cell → S) (s : S) :
    effect (clone view set) s = some (.ok (),set s (view s).copy) := by
  rw [clone,effect,sequence,isolate_eq,store_effect,LexicalMemory.copy_eq]
  rfl

def checked {S : Type} (c : Cell) (x : Nat) (next : Code S Exit) : Code S Exit :=
  (LexicalMemory.current c).bind fun v =>
    if v = .normal (num x) then next else .blocked "unexpected cell value"

theorem checked_eq {S : Type} (c : Cell) (hit : c.value = num x) (next : Code S Exit) (s : S) :
    effect (checked c x next) s = effect next s := by
  rw [checked,sequence,LexicalMemory.current_eq,hit]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_left rfl]

def machine (x limit : Nat) : Actions World where
  init := .done (.ok ())
  copy := clone ClassicForCount.State.binding (fun s b => {s with binding := b})
  test := .read fun s => .done (.ok (.primitive (.flag (decide (s.index < limit)))))
  body := .read fun s => checked s.binding x (
    let v := s.sum + (x + s.index)
    .write {s with sum := v} (.done (.normal (some (.num v)))))
  increment := .read fun s => .write {s with index := s.index+1} (.done (.ok ()))

def Live (x : Nat) := { s : World // s.binding.value = num x }

def project (x : Nat) (v : Live x) := v.val

def guarded (x limit : Nat) : Actions (Live x) where
  init := .done (.ok ())
  copy := .read fun s => .write
    ⟨ClassicForCount.next s.val,(ClassicForCount.copied _).2.1.trans s.property⟩ (.done (.ok ()))
  test := .read fun s => .done (.ok (ClassicForCount.testing limit s.val))
  body := .read fun s =>
    let pair := ClassicForCount.add x s.val
    .write ⟨pair.2,s.property⟩ (.done pair.1)
  increment := .read fun s =>
    .write ⟨{s.val with index := s.val.index+1},s.property⟩ (.done (.ok ()))

theorem concrete (x limit : Nat) :
    Simulation (project x) (project x) (guarded x limit) (machine x limit) := by
  constructor
  · exact fun _ => rfl
  · intro s;dsimp only [machine];rw [clone_eq];rfl
  · exact fun _ => rfl
  · intro s
    dsimp only [machine,effect,project]
    rw [checked_eq _ s.property];rfl
  · exact fun _ => rfl

theorem original (x limit : Nat) :
    Simulation (project x) (project x) (guarded x limit)
      (ClassicForComposition.actions (ClassicForCount.loop x limit)) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem launched {s : World} {r : ClassicFor.Final World} (live : s.binding.value = num x) :
    Execution (machine x limit) labels k s r ↔
      ClassicFor.Execution (ClassicForCount.loop x limit) labels k s r := by
  let v : Live x := ⟨s,live⟩
  exact ((concrete x limit).execution (s := v)).trans
    ((original x limit).execution.symm.trans (execution_iff (ClassicForComposition.models _)))

end JsProof.Test262.ClassicForCountComposition
