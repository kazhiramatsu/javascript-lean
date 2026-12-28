import Test262RegExpSweepState

/-! Transfer the single-unit search to the general parsed execution
rule. A successful global call advances the cursor and allocates its
array. Failure restores positive zero on the same receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSweep
open Objects
open Values (Text Number)
open Objects.RegExpSweep (code count)
open RegExpSteps (ops)
open RegExpCore (Class Hit array)
open StringScripts (World)
open RegExpContext (Invoked)
open Objects.RegExpContext (Rule)

variable {c : Class} {g : Bool} {s : Text} {n i : Nat} {h : World} {a : Hit}

theorem selected (ok : (code c g).Selected s v r) :
    (literal c g).rule.Selected s v r := by
  apply Objects.RegExpContext.search_iff.mp
  change (if (code c g).start v ≤ s.length then
    Objects.RegExpContext.walk (RegExpCore.compile (code c g).fold (code c g).pattern) (code c g).sticky
      ((code c g).start v) (s.drop ((code c g).start v)) else none) = _
  rw [Objects.RegExpContext.standard (code c g)]
  exact RegExpCore.seek_iff.mpr ok

theorem entered (old : Live h i n) (valid : Strings.allowed s = true)
    (ok : (code c g).Selected s (.ofNat n) a')
    (effect : RegExpCore.Committed ops (literal c g).rule.header s i a' h out) :
    Invoked (literal c g).rule i .exec (.text s) h out := by
  have small : RegExpCore.supported (literal c g).rule.header s = true := by
    have sizes : s.length ≤ ArraySearch.limit ∧ 0 < Arrays.maxLength :=
      ⟨(Strings.allowed_iff.mp valid).2,by decide⟩
    change (decide (s.length ≤ ArraySearch.limit ∧ 0 < Arrays.maxLength) &&
      (true || _)) = true
    rw [decide_eq_true sizes];rfl
  exact ⟨old.method,s,h,Strings.coerce_iff.mp (Strings.MatchCreation.primitive valid _ _),
    trivial,small,.normal old.cursor (.normal (Strings.coerce_iff.mp
      (show Strings.toNumber ops.strings h (.primitive (.number (.ofNat n))) =
        some (.normal (.ofNat n),h) from rfl)) ⟨a',selected ok,effect⟩)⟩

theorem success (old : Live h i n) (valid : Strings.allowed s = true)
    (ok : (code c true).Selected s (.ofNat n) (some a)) :
    ∃ j t u, Invoked (literal c true).rule i .exec (.text s) h (.normal (some j),u) ∧
      Live u i a.stop.index ∧ RegExpCore.Written ops i a.stop.index h (.normal true,t) ∧
      t.node j = none ∧ u.node j = some (array ops.arrayPrototype s 0 a) ∧
      RegExpCore.Entries (array ops.arrayPrototype s 0 a) s 0 a := by
  obtain ⟨t,write,next⟩ := old.update a.stop.index
  let o := array ops.arrayPrototype s 0 a
  have slots := RegExpCore.entries (n:=0) (by decide) ops.arrayPrototype s a
  refine ⟨t.nodes.length,t,(t.allocate o).2,entered old valid ok ?_,next.extend o,write,
    t.allocate_fresh o,t.node_allocate o,slots⟩
  exact Outcome.Follows.normal write (RegExpCore.Materialized.found rfl
    (t.allocate_fresh o) (t.node_allocate o) slots)

theorem failure (old : Live h i n) (valid : Strings.allowed s = true)
    (ok : (code c true).Selected s (.ofNat n) none) :
    ∃ t, Invoked (literal c true).rule i .exec (.text s) h (.normal none,t) ∧
      RegExpCore.Written ops i 0 h (.normal true,t) ∧ Live t i 0 := by
  obtain ⟨t,write,next⟩ := old.update 0
  exact ⟨t,entered old valid ok (RegExpCore.reset rfl write _),write,next⟩

theorem plain_null (old : Live h i n) (valid : Strings.allowed s = true)
    (empty : count c s = 0) :
    Invoked (literal c false).rule i .exec (.text s) h (.normal none,h) :=
  entered old valid (Objects.RegExpSweep.zero.mp empty) RegExpCore.Materialized.absent

end JsProof.Test262.RegExpSweep
