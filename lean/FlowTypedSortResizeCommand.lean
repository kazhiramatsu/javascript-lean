import FlowTypedSortResizePopulate
import FlowTypedRABLogical
import FlowTypedRABChange
import Test262TypedSortResize

/-! Interpret commands against the current view, retaining both the
byte transitions and the logical heap effects. Repack only after all
suboperations have finished. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortResizeComposition
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Number Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open TypedSortResize
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V} {how : TypedSortResize.Order} {c : Context}
  {xs ys : List Nat} {caught twice : Bool}
open IteratorResizeEdit (Memory memory Packet pack unpackCells)
open TypedResizeComposition (snapshot snapshot_iff)
variable {a : Command} {u w : Packet}

def instruction (c : Context) (e : Element) (derived : Bool) : Command → Code Memory Unit
  | .resize n => require (n ≤ 8) <| .read fun h => .write {h with extra := h.extra.after n} (.done ())
  | .seed => .read fun h => populate e c.twice derived 0 h.extra.size
  | .sort x how caught => executeSort c (c.setup.views.get x) e how caught
  | .check xs => ResizeAccess.check full e xs

def Action (c : Context) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (t : Buffer) (d : Block) : Command → Prop
  | .resize n => ResizeAccess.Changed e le s b (.resize n) d ∧ t = s.after n
  | .seed => Initialized c.twice e le 0 s b t d
  | .sort x how caught => Called c (c.setup.views.get x) s e le b how caught t d
  | .check xs => Trace (ResizeAccess.compare full e le xs) b () d ∧ t = s

theorem action_iff : Action c s e le b t d a ↔ a.Runs c s e le b t d := by
  cases a with
  | resize => exact and_congr ResizeAccess.changed_iff Iff.rfl
  | seed => exact initialized_iff
  | sort => exact called_iff
  | check =>
    rw [Action,ResizeAccess.compare_iff,Command.Runs]
    exact ⟨fun ⟨⟨ok,eq⟩,same⟩ => ⟨ok,same,eq.symm⟩,fun ⟨ok,same,eq⟩ => ⟨⟨ok,eq.symm⟩,same⟩⟩

theorem executes (derived : Bool) (image : Image e le s b) (one : Action c s e le b t d a) :
    Runs machine (instruction c e derived a) (memory s) () (memory t) := by
  cases a with
  | resize n =>
    have room : n * e.bytes ≤ b.maximum := by
      cases TypedResizeComposition.adjust_iff.mp one.1 with
      | transferred ok => exact ok
    rw [image.max] at room
    rw [one.2,instruction,Flow.Linear.require_iff]
    exact ⟨Nat.le_of_mul_le_mul_right room e.positive,.read (.write .done)⟩
  | seed => exact .read (populated derived image one (Nat.zero_add _))
  | sort => exact executes_sort image one
  | check => exact (ResizeAccess.check_iff image).mpr ⟨(ResizeAccess.compare_iff.mp one.1).1,one.2⟩

def tick (c : Context) (e : Element) (derived : Bool) (a : Command) : Code Packet Unit :=
  .read fun packet =>
    (isolate (memory (unpackCells packet)) (instruction c e derived a)).bind fun result =>
      .write (pack result.2.extra) (.done ())

def Moved (c : Context) (e : Element) (le : Bool) (u : Packet) (a : Command) (b : Block)
    (w : Packet) (d : Block) :=
  (∃ raw, Action c (unpackCells u) e le b raw d a ∧ w = pack raw) ∧
    Trace (snapshot e le (unpackCells w) d) () () ()

theorem moved_iff : Moved c e le u a b w d ↔ Transition c e le u a b w d := by
  rw [Moved,snapshot_iff]
  exact ⟨fun ⟨⟨t,ran,out⟩,valid⟩ => ⟨⟨t,action_iff.mp ran,out⟩,valid⟩,
    fun ⟨⟨t,ran,out⟩,valid⟩ => ⟨⟨t,action_iff.mpr ran,out⟩,valid⟩⟩

theorem tick_runs (derived : Bool) (image : Image e le (unpackCells u) b)
    (one : Moved c e le u a b w d) : Runs machine (tick c e derived a) u () w := by
  obtain ⟨⟨_,action,rfl⟩,_⟩ := one
  exact .read (Runs.bind_iff.mpr ⟨_,_,Flow.Linear.isolate_iff.mpr
    ⟨executes derived image action,rfl⟩,.write .done⟩)

end JsProof.Test262.TypedSortResizeComposition
