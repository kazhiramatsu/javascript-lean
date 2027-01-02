import FlowResizeEditPull

/-! Project the physical value iterator to a logical program. It
checks one expected Number per yield and demands exhaustion at the
end. The plan has no resize trigger. -/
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
open IteratorResize (Row Level Final)
open IteratorResizeEdit (plan numbers)
open Values (Datum)
open Flow.Linear (require require_iff)
variable {x : IteratorResize.State} {u0 : Level} {ans : Final}
  {pre xs : List Datum} {rows : List Row} {n : Nat}

def scan : Nat → List Datum → Code Buffer Unit
  | i,[] => .read fun s => require (s.size ≤ i) (.done ())
  | i,v::xs => .read fun s => require (i < s.size) <|
      require (v = .number (.ofNat (s.cell i))) (scan (i+1) xs)

theorem snoc (seen : numbers rows = some pre) (n : Nat) :
    numbers (rows ++ [.item n]) = some (pre ++ [.number (.ofNat n)]) := by
  induction rows generalizing pre with
  | nil => cases seen; rfl
  | cons row rest ih =>
    cases row with
    | pair => cases seen
    | item k =>
      rw [numbers] at seen
      cases done : numbers rest with
      | none => rw [done] at seen; cases seen
      | some ys =>
        rw [done] at seen
        cases seen
        rw [List.cons_append,numbers,ih done]
        rfl

theorem project (image : Image e le s b)
    (tr : IteratorResize.Trace e le (plan s.size) x b u0 ans d)
    (complete : ans.1 = .complete)
    (seen : numbers x.rev.reverse = some pre) :
    ∃ ys, Runs machine (scan x.index ys) s () s ∧
      numbers ans.2.rev.reverse = some (pre ++ ys) := by
  induction tr generalizing pre with
  | failed => cases complete
  | ended cursor done =>
    refine ⟨[],?_,by rw [List.append_nil];exact seen⟩
    rw [scan,Runs.read_iff,require_iff]
    exact ⟨ended image cursor done,.done⟩
  | @next cursor b0 row out t0 c0 z0 last x0 atIndex read body _ ih =>
    obtain ⟨live,m,rfl,value⟩ := emitted_item image atIndex read
    cases body with
    | change due => cases due
    | keep =>
      have added := snoc seen m
      rw [value] at added
      have start : numbers (x0.push (.item m)).rev.reverse =
          some (pre ++ [.number (.ofNat (s.cell x0.index))]) := by
        rw [IteratorResize.State.push,List.reverse_cons]
        exact added
      obtain ⟨ys,remaining,equal⟩ := ih image complete start
      rw [List.append_assoc] at equal
      refine ⟨.number (.ofNat (s.cell x0.index))::ys,?_,equal⟩
      rw [scan,Runs.read_iff,require_iff]
      exact ⟨live,require_iff.mpr ⟨rfl,remaining⟩⟩

end JsProof.Test262.ResizeEdit
