import Test262AtomicViewsRealize

/-!
Every atomic instruction corresponds to one sequentially consistent event.
Replay is deterministic. All locations disjoint from the two live views keep
their earlier contents, including bytes in the shared block outside the view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

theorem Accessed.record (ok : Accessed e little h (.shared i step claim) k) :
    ∃ r, i < 20 ∧ r.call = ⟨step,.discard⟩ ∧
      Serial (format e) (span e little i) [r] h k ∧
      claim.Observed e little k r.reply.result ∧
      (step.atomic = true → (r.event (format e) (span e little i)).order = .seqCst ∧
        (r.event (format e) (span e little i)).noTear = true) := by
  cases ok with
  | @shared _ _ r _ valid transfer seen =>
    let a := span e little i
    let entry := memory h a step r
    refine ⟨entry,valid,rfl,.cons rfl ⟨transfer,rfl⟩ .nil,seen,?_⟩
    exact entry.sequential

theorem Accessed.control (ok : Accessed e little h (.sample x) k) :
    ∃ r, r.call = ⟨.write false x,.discard⟩ ∧ Serial (format e) (comparison e little) [r] h k := by
  cases ok with
  | @sample _ r transfer =>
    exact ⟨memory h (comparison e little) (.write false x) r,rfl,.cons rfl ⟨transfer,rfl⟩ .nil⟩

theorem Accessed.framed (ok : Accessed e little h op k)
    (far : ∀ i, i < 20 → (span e little i).Apart slot)
    (other : (comparison e little).Apart slot) : slot.read k = slot.read h := by
  cases op with
  | sample =>
    obtain ⟨_,_,bytes⟩ := ok.control
    exact bytes.frame other
  | shared =>
    obtain ⟨_,inside,_,bytes,_⟩ := ok.record
    exact bytes.frame (far _ inside)

theorem History.framed (ok : History e little h ops k)
    (far : ∀ i, i < 20 → (span e little i).Apart slot)
    (other : (comparison e little).Apart slot) : slot.read k = slot.read h := by
  induction ok with
  | nil => rfl
  | cons one _ ih => exact ih.trans (one.framed far other)

theorem Accessed.unique (first : Accessed e little h op k)
    (second : Accessed e little h op t) : k = t := by
  cases first with
  | sample old =>
    cases second with
    | sample now =>
      have same := Option.some.inj
        ((AtomicCell.transfer_iff.mpr old).symm.trans (AtomicCell.transfer_iff.mpr now))
      cases same
      rfl
  | shared _ old _ =>
    cases second with
    | shared _ now _ =>
      have same := Option.some.inj
        ((AtomicCell.transfer_iff.mpr old).symm.trans (AtomicCell.transfer_iff.mpr now))
      cases same
      rfl

theorem History.unique (first : History e little h ops k)
    (second : History e little h ops t) : k = t := by
  induction first with
  | nil => cases second; rfl
  | cons one _ ih =>
    cases second with
    | cons two rest =>
      cases one.unique two
      exact ih rest

theorem History.append (left : History e little h xs k)
    (right : History e little k ys t) : History e little h (xs ++ ys) t := by
  induction left with
  | nil => exact right
  | cons one _ ih => exact .cons one (ih right)

end JsProof.Test262.AtomicViews
