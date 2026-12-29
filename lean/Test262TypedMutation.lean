import Test262TypedWithLoop
import Test262TypedSetStoreWrites

/-!
Bridge a successful in-bounds source edit to the actual indexed reads
in a later change-by-copy operation. Quantify both the byte order and
all admissible byte choices over the same history. The earlier reads
refer to the prefix of that history.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedMutation
open Objects Values
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
open DataViews (History Encoding Admits Update replay)
open TypedColumn (Writes)
open TypedSetStore (Applied Readable Edit Edits image)
open TypedWith (Image)

variable {w : Witness} {le : Bool} {log : History}
  {xs : Column} {pick : Encoding} {a : Edit} {es : Edits}

theorem snapshot (ok : Readable w le xs log) (valid : Admits pick log) :
    Image ⟨w,le,replay pick log⟩ xs :=
  ⟨ok.size,TypedSpan.indexed ok.size ok.small (ok.all pick valid)⟩

structure Changed (w : Witness) (le : Bool) (xs : Column) (es : Edits) (a : Edit)
    (prior log : History) : Prop where
  before : Applied w le xs es prior
  write : Writes w le a.index [a.scalar] [a.value] prior log
  in_bounds : a.index < (image xs es).length
  after : Applied w le xs (a::es) log
  feasible : Admits Update.word log
  reads : ∀ pick, Admits pick log →
    Image ⟨w,le,replay pick prior⟩ (image xs es) ∧
    Image ⟨w,le,replay pick log⟩ (image xs (a::es))

theorem change (ok : Applied w le xs (a::es) log) :
    ∃ prior, Changed w le xs es a prior log := by
  obtain ⟨prior,old,write,valid⟩ := ok.before
  refine ⟨prior,old,write,?_,ok,ok.readable.canonical,
    fun _ used => ⟨snapshot old.readable (valid _ used),snapshot ok.readable used⟩⟩
  rw [TypedSetStore.size]
  cases ok with
  | write _ fits _ _ => exact fits
end JsProof.Test262.TypedMutation
