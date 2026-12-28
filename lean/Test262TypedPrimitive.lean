import Test262TypedArrayWriteState
import ObjectExoticPrimitive

/-!
An ordinary heap callback may return, throw or report a built-in
TypeError during ToPrimitive. The backing store is not reachable
in this adapter. The resulting primitive feeds the existing numeric
or BigInt conversion after all ordinary heap effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPrimitive
open Values Objects

abbrev V := Objects.Value
open TypedArrayWrite (Layout scalar isBig)
variable {S : Type}

def datum (out : Outcome S V) : Option (Outcome S Datum) :=
  match out with
  | (.normal (.primitive x),h) => some (.normal x,h)
  | (.normal (.symbol _),h) | (.typeError,h) => some (.typeError,h)
  | (.throwValue e,h) => some (.throwValue e,h)
  | _ => none

def raw (ops : Conversion.Operations S) (sym : SymbolId) (h : Heap S) (v : V) :=
  (Conversion.Exotic.run ops sym h (some .number) v).bind datum

def hook (ops : Conversion.Operations S) (sym : SymbolId) : TypedArrayWrite.Primitive S :=
  fun i s => do
    let (answer,h) ← raw ops sym s.heap (.object i)
    return (answer,{s with heap:=h})

variable {ops : Conversion.Operations S} {sym : SymbolId}
  {h t : Heap S} {v : V} {answer : Objects.Completion Datum}

theorem raw_iff :
    raw ops sym h v = some (answer,t) ↔
    ∃ out, Conversion.Exotic.Converts ops sym h (some .number) v out ∧
      datum out = some (answer,t) := by
  rw [raw,Assign.bind_some_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,Conversion.Exotic.run_iff.mp b,c⟩,
    fun ⟨a,b,c⟩ => ⟨a,Conversion.Exotic.run_iff.mpr b,c⟩⟩

theorem raw_step (ok : raw ops sym h v = some (answer,t)) (capacity bytes) :
    TypedArrayWrite.raw (hook ops sym) ⟨capacity,bytes,h⟩ v =
    some (answer,⟨capacity,bytes,t⟩) := by
  cases v with
  | primitive => cases ok;rfl
  | symbol => cases ok;rfl
  | object i =>
    unfold TypedArrayWrite.raw hook
    exact Assign.bind_some_iff.mpr ⟨_,ok,rfl⟩

theorem normal (layout : Layout) (cap bytes) {d : Datum}
    (ok : raw ops sym h v = some (.normal d,t))
    (converted : scalar (isBig layout.view.element) d = some answer) :
    TypedArrayWrite.Converted (hook ops sym) layout ⟨cap,bytes,h⟩ v
      (answer,⟨cap,bytes,t⟩) :=
  .scalar (raw_step ok cap bytes) converted

theorem thrown (layout : Layout) (cap bytes) {e : V}
    (ok : raw ops sym h v = some (.throwValue e,t)) :
    TypedArrayWrite.Converted (hook ops sym) layout ⟨cap,bytes,h⟩ v
      (.throwValue e,⟨cap,bytes,t⟩) :=
  .thrown (raw_step ok cap bytes)

theorem wrong (layout : Layout) (cap bytes)
    (ok : raw ops sym h v = some (.typeError,t)) :
    TypedArrayWrite.Converted (hook ops sym) layout ⟨cap,bytes,h⟩ v
      (.typeError,⟨cap,bytes,t⟩) :=
  .typeError (raw_step ok cap bytes)
end JsProof.Test262.TypedPrimitive
