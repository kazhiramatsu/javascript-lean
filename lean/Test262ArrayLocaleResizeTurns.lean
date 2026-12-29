import Test262ArrayLocaleResizeCheck
import Test262TypedLocaleResizeTurns

/-!
The override loop begins with a live four-cell view. Transport the
shared override trace to the borrowed method, retaining the very same
constructor occurrence, buffer, strict receiver mode and fresh functions.
Every invocation records the borrowed result in addition to the independently
established internal typed-array action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedLocaleResize (Cell Expected Hook Command)
open Resizable (Block)
open ArrayJoin (Picks render)
open TypedLocaleResize (Locale Agrees Plan frame value advance small written plain result
  checkCells expected ExpectedResult get_at text_at joined)
open IteratorResizeCallback (emitted)

open TypedLocaleResize (Restored area blank)

theorem transfer {h : Hook} {fixed : Bool} (ok : h.ok fixed = true) :
    check (h.plan fixed) (some h.result) = true := by
  have live : (h.plan fixed).region.length (h.plan fixed).initial.size = some 4 := by
    cases fixed <;> rfl
  have direct := (Bool.and_eq_true_iff.mp ok).2
  unfold TypedLocaleResize.check at direct
  rw [live] at direct
  change (decide (4 = h.result.length ∧ 4 ≤ 8) && _) = true at direct
  rw [Bool.and_eq_true,decide_eq_true_eq] at direct
  rw [check,live,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨direct.1.1,Nat.le_trans (Nat.le_of_eq direct.1.1.symm) direct.1.2⟩,direct.2⟩

def All (locale : Locale) (args : List V) (fixed : Bool) (h : Hook)
    (le : Bool) (es : List Element) :=
  TypedArrayFamily.Visits (fun e =>
    Observed (h.plan fixed) e le (blank e) locale args (some h.result)) es

theorem all {h : Hook} {fixed : Bool} {locale : Locale} (ok : h.ok fixed = true)
    (agrees : Agrees locale) (args : List V) (le : Bool) (es : List Element) :
    All locale args fixed h le es := by
  apply TypedArrayFamily.visits_iff.mpr
  intro e _
  have ready : (h.plan fixed).ready := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  exact run (IteratorStable.empty_image e le (show 4 ≤ 8 by decide)) ready agrees (transfer ok) args

structure Both (strict : Bool) (locale : Locale) (args : List V)
    (a b : Hook) (le : Bool) (es : List Element) : Prop where
  history : Restored strict locale args a b le es
  fixed : All locale args true a le es
  tracking : All locale args false b le es
end JsProof.Test262.ArrayLocaleResize
