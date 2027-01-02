import FlowResizeEditBorrowed
import FlowResizeIterationOpen
import Test262IteratorResizeEdit

/-! Recover the reader's scalar from its actual result object. A
different existential input heap for Created cannot replace the
value at the same final address. Compare binary64 values directly,
without requiring natural-to-number conversion to be injective. -/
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
open IteratorResize (Produced Row Answer Level here layout pull request)
open IteratorResizeEdit (fixed)
open Objects.Iteration
open Objects.IteratorResult (object)
variable {x : Row} {n i : Nat} {cursor : Level} {a a' : Answer}

theorem same_value {x y : V} (eq : object layout.object x false = object layout.object y false) :
    x = y := by
  have same := congrArg (fun obj => obj.own Objects.IteratorResult.valueKey) eq
  change some (Objects.Descriptor.fresh x) = some (Objects.Descriptor.fresh y) at same
  exact (Objects.Descriptor.data.inj (Option.some.inj same)).1

theorem same_item (one : Produced r e le b cursor (.item n) a)
    (two : Produced r e le b cursor x a') :
    ∃ m, x = .item m ∧ Values.Number.ofNat m = .ofNat n := by
  have eq : a = a' := Objects.Completion.normal.inj (Option.some.inj (one.step.symm.trans two.step))
  subst a'
  obtain ⟨_,v,created,decoded⟩ := one.fields
  obtain ⟨_,y,second,read⟩ := two.fields
  have same := same_value (Option.some.inj (created.2.1.symm.trans second.2.1))
  subst y
  cases decoded with
  | scalar first =>
    cases read with
    | scalar later => exact ⟨_,rfl,Option.some.inj (later.symm.trans first)⟩
    | array => cases first

theorem distinct (ok : Produced r e le b cursor x a)
    (done : request r e le b cursor =
      some (.normal (Indexed.finish layout (Indexed.stopped cursor)))) : False := by
  have eq := Objects.Completion.normal.inj (Option.some.inj (ok.step.symm.trans done))
  have pos := ok.position
  subst a
  have tgt := congrArg (fun w : Level => w.cursor.source) pos
  cases tgt

theorem fixed_length (n : Nat) : (fixed n).length n = some n := by
  rw [IteratorResize.Region.length]
  have le : (fixed n).endPos ≤ n := by
    change 0+n ≤ n
    rw [Nat.zero_add]; exact Nat.le_refl _
  rw [ite_eq_left le]
  rfl

end JsProof.Test262.ResizeEdit
