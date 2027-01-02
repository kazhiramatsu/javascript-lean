import FlowResizeEditHooks

/-! A physical trace is an ordered list of codec writes. Concatenate
the witnesses at each transitivity step of the original relation.
Each write checks its range, encoding, and typed read back. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open IteratorResizeEdit (Stores)
open ForOf.Resize (conversion scalar)
open IteratorStable (setCell)

abbrev Write := Nat × Nat

inductive Path (r : Region) (e : Element) (le : Bool) :
    Buffer → Block → List Write → Buffer → Block → Prop where
  | nil {s : Buffer} {b : Block} : Path r e le s b [] s b
  | step {s t : Buffer} {b d : Block} {k n : Nat} {data : Objects.DataViews.Bytes} {xs : List Write} : k < cells r s → n < 21 →
      TypedStorage.Cell (span e s.size) (format e) le (r.offset+k) (conversion e n)
        (.primitive (scalar e n)) b.data data →
      Path r e le (setCell s (r.offset+k) n) (extent e s.size data) xs t d →
      Path r e le s b ((k,n)::xs) t d

variable {xs ys : List Write}

theorem append (a : Path r e le s b xs t d) (c : Path r e le t d ys u z) :
    Path r e le s b (xs ++ ys) u z := by
  induction a with
  | nil => exact c
  | step i n store _ ih => exact .step i n store (ih c)

theorem stores (a : Path r e le s b xs t d) : Stores r e le s b t d := by
  induction a with
  | nil => exact .stay
  | step i n store _ ih => exact .thenDo (.cell i n (TypedStorage.cell_iff.mp store)) ih

def Written (r : Region) (e : Element) (le : Bool) (s : Buffer) (b : Block) (t : Buffer) (d : Block) :=
  ∃ xs, Path r e le s b xs t d

theorem written_iff : Written r e le s b t d ↔ Stores r e le s b t d := by
  refine ⟨fun x => x.elim (fun _ p => stores p), ?_⟩
  intro changed
  induction changed with
  | stay => exact ⟨_,.nil⟩
  | cell k n write => exact ⟨_,.step k n (TypedStorage.cell_iff.mpr write) .nil⟩
  | thenDo _ _ ih it =>
    obtain ⟨xs,a⟩ := ih
    obtain ⟨ys,c⟩ := it
    exact ⟨_,append a c⟩

end JsProof.Test262.ResizeEdit
