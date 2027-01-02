import FlowTypedSortResizeCommand
import FlowLinearPaired

/-! A private byte store supports each execution, while the command
sequence runs uninterrupted on the exposed packed cells. -/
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

open IteratorResizeEdit (Packet pack unpackCells)
open TypedResizeComposition (snapshot snapshot_iff)
open Flow.Linear.Paired (Path)
variable {u w : Packet} {derived : Bool} {cmds : List Command}

def plan (c : Context) (e : Element) (le derived : Bool) : Flow.Linear.Paired.Program Packet Block Command where
  valid packet block := Trace (snapshot e le (unpackCells packet) block) () () ()
  step packet block a next final := Moved c e le packet a block next final
  code := tick c e derived
  projects ok moved := tick_runs derived (snapshot_iff.mp ok) moved

def Route (c : Context) (e : Element) (le derived : Bool) (u : Packet) (b : Block)
    (cmds : List Command) (w : Packet) (d : Block) :=
  Path (plan c e le derived) u b cmds w d

theorem route_iff (image : Image e le (unpackCells u) b) :
    (∃ w d, Route c e le derived u b cmds w d) ↔ Steps c e le u b cmds := by
  induction cmds generalizing u b with
  | nil =>
    exact ⟨fun _ => .done image,fun _ => ⟨u,b,snapshot_iff.mpr image,rfl,rfl⟩⟩
  | cons a rest ih =>
    constructor
    · rintro ⟨_,_,_,mid,q,one,tail⟩
      have first := moved_iff.mp one
      exact .more first ((ih first.stored).mp ⟨_,_,tail⟩)
    · intro run
      cases run with
      | more first rest =>
        obtain ⟨last,final,ran⟩ := (ih first.stored).mpr rest
        exact ⟨last,final,snapshot_iff.mpr image,_,_,moved_iff.mpr first,ran⟩

def execute (c : Context) (e : Element) (derived : Bool) (cmds : List Command) :=
  Flow.Series.compile (tick c e derived) cmds

theorem trace (ok : Route c e le derived u b cmds w d) :
    Trace (execute c e derived cmds) u () w :=
  Flow.Linear.Paired.trace ok

theorem append {left right : List Command} :
    Route c e le derived u b (left ++ right) w d ↔
      ∃ mid q, Route c e le derived u b left mid q ∧ Route c e le derived mid q right w d :=
  Flow.Linear.Paired.append

theorem unique {other : Packet} {final : Block} {le' : Bool}
    (first : Route c e le derived u b cmds w d)
    (second : Route c e le' derived u b cmds other final) : w = other := by
  have a := Flow.Linear.trace_iff.mp (trace first)
  have b := Flow.Linear.trace_iff.mp (trace second)
  exact (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2

end JsProof.Test262.TypedSortResizeComposition
