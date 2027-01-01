import FlowTypedSearchAllocate
import Test262TypedColumn

/-!
Build one entry of the write history from the actual scalar conversion
and element codec. A variable NaN is recorded symbolically until the
construction is replayed with an admissible choice of payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedColumnPlans
open Values Objects Flow.Linear
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory)
open TypedArrayResize (format)
open TypedArrayIndex (converted)
open ByteConversions (Column)
open TypedColumn (update Writes Built input witness image)
open DataViewFlow (Trace)
open DataViews (History Encoding Admits)
variable {i : Nat} {w : Witness} {le : Bool} {x y : Datum} {s t : History}
  {xs ys zs : Column} {e : Element} {f : Factory}


def lane (w : Witness) (le : Bool) (i : Nat) (x : Datum) : Code History Datum :=
  fetch (TypedArrayWrite.scalar (TypedArrayWrite.isBig w.view.element) x) fun
    | .normal d =>
      fetch ((format w.view.element).encode (converted w.view.element d)) fun pair =>
        match (format w.view.element).decode pair.1 with
        | .primitive result =>
          .read fun h => .write (update w le i pair.1 pair.2 :: h) (.done result)
        | _ => .blocked "non-primitive lane"
    | _ => .blocked "failed scalar conversion"

theorem lane_iff :
    Trace (lane w le i x) s y t ↔
      ∃ d n flag,
        TypedArrayWrite.scalar (TypedArrayWrite.isBig w.view.element) x = some (.normal d) ∧
        (format w.view.element).encode (converted w.view.element d) = some (n,flag) ∧
        (format w.view.element).decode n = .primitive y ∧
        t = update w le i n flag :: s := by
  rw [Trace,trace_iff,lane]
  constructor
  · intro run
    rw [Flow.Linear.lookup] at run
    obtain ⟨c,scalar,run⟩ := Assign.bind_some_iff.mp run
    cases c with
    | normal d =>
      dsimp only at run
      rw [Flow.Linear.lookup] at run
      obtain ⟨⟨n,flag⟩,enc,run⟩ := Assign.bind_some_iff.mp run
      dsimp only at run
      cases dec : (format w.view.element).decode n with
      | primitive v =>
        rw [dec] at run
        change some (v,update w le i n flag :: s) = some (y,t) at run
        cases run
        exact ⟨d,n,flag,scalar,enc,dec,rfl⟩
      | _ => rw [dec] at run; cases run
    | _ => cases run
  · rintro ⟨d,n,flag,scalar,enc,dec,rfl⟩
    rw [scalar,fetch]
    dsimp only
    rw [enc,fetch]
    dsimp only
    rw [dec]
    rfl

end JsProof.Test262.TypedColumnPlans
