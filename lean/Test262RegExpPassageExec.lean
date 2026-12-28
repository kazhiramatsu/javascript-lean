import Test262RegExpPassageAllocate

/-! A single exec call resolves the actual method, passes the
string primitive and performs the live lastIndex access. Success
creates a fresh array with the correct entries for every capture.
Failure writes positive zero and returns null. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects
open Values (Text)
open StringScripts (World)
open RegExpCore (Code Hit array)
open RegExpSweep (Live)
open RegExpSteps (ops)
open RegExpCursor (Invoked argument)

variable {s : Text} {h t : World} {p : Code} {a : Hit} {i n : Nat}

def Called (p : Code) (i : ObjectId) (s : Text) (h : World) (r : Option ObjectId) (t : World) :=
  Invoked ⟨i,p⟩ .exec h (argument s) (.normal (RegExpUnit.external r),t)

theorem Eligible.state (ok : Eligible p) : p.stateful = true := by
  rw [Code.stateful,ok.global];rfl

theorem called (good : Eligible p) (valid : Strings.allowed s = true) (old : Live h i n)
    (ok : p.Selected s (.ofNat n) a')
    (effect : RegExpCore.Committed ops p s i a' h (.normal r,t)) :
    Called p i s h r t := by
  have small : RegExpCore.supported p s = true := by
    have sizes : s.length ≤ ArraySearch.limit ∧ p.captures < Arrays.maxLength :=
      ⟨(Strings.allowed_iff.mp valid).2,good.slots⟩
    rw [RegExpCore.supported,decide_eq_true sizes,good.exact];rfl
  have read : RegExpCore.Executed ops p h i s (.normal r,t) :=
    ⟨small,.normal old.cursor (.normal (Strings.coerce_iff.mp
      (show Strings.toNumber ops.strings h (.primitive (.number (.ofNat n))) =
        some (.normal (.ofNat n),h) from rfl)) ⟨a',ok,effect⟩)⟩
  exact ⟨old.method,.primitive (.text s),h,rfl,Outcome.Follows.normal
    (Outcome.Follows.normal (Strings.coerce_iff.mp (Strings.MatchCreation.primitive valid _ h)) read) rfl⟩

theorem success (good : Eligible p) (valid : Strings.allowed s = true) (old : Live h i n)
    (ok : p.Selected s (.ofNat n) (some a)) :
    ∃ j t u, Called p i s h (some j) u ∧ Live u i a.stop.index ∧
      RegExpCore.Written ops i a.stop.index h (.normal true,t) ∧ t.node j = none ∧
      u.node j = some (array ops.arrayPrototype s p.captures a) ∧
      RegExpCore.Entries (array ops.arrayPrototype s p.captures a) s p.captures a := by
  obtain ⟨t,write,next⟩ := old.update a.stop.index
  let o := array ops.arrayPrototype s p.captures a
  have slots := RegExpCore.entries good.slots ops.arrayPrototype s a
  refine ⟨t.nodes.length,t,(t.allocate o).2,called good valid old ok ?_,next.extend o,write,
    t.allocate_fresh o,t.node_allocate o,slots⟩
  rw [RegExpCore.Committed,ite_eq_left good.state]
  exact Outcome.Follows.normal write (RegExpCore.Materialized.found rfl
    (t.allocate_fresh o) (t.node_allocate o) slots)

theorem failure (good : Eligible p) (valid : Strings.allowed s = true) (old : Live h i n)
    (ok : p.Selected s (.ofNat n) none) :
    ∃ t, Called p i s h none t ∧ RegExpCore.Written ops i 0 h (.normal true,t) ∧ Live t i 0 := by
  obtain ⟨t,write,next⟩ := old.update 0
  exact ⟨t,called good valid old ok (RegExpCore.reset good.state write _),write,next⟩

end JsProof.Test262.RegExpPassage
