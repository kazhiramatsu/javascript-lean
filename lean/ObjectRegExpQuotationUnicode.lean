import ObjectRegExpQuotationExec
import ObjectRegExpUnicode

/-! The same equivalence transfers to code-point search and to the
restored UTF-16 match range. This covers either index policy while
keeping the public assertion on the 2025 edition. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpQuotation
open Values (Text Number)
open RegExpCore (Code)
open RegExpUnicode (Edition search allowed publish run)

variable {p q : Code} {S : Type}

theorem Same.unicode_search (a : Same p q) (book : Edition) (s : Text) (v : Number) :
    RegExpUnicode.search book p s v = RegExpUnicode.search book q s v := by
  have pos : p.start v = q.start v := by
    rw [Code.start,Code.start,Code.stateful,Code.stateful,a.global,a.sticky]
  rw [RegExpUnicode.search,RegExpUnicode.search,pos]
  dsimp only
  rw [a.scan]

theorem Same.publish (a : Same p q) (book : Edition) (ops : RegExpUnit.Ops S) (s i v h) :
    RegExpUnicode.publish book ops p s i v h = RegExpUnicode.publish book ops q s i v h := by
  unfold RegExpUnicode.publish
  dsimp only
  rw [a.unicode_search,a.commit]

theorem Same.unicode_execute (a : Same p q) (book : Edition) (ops : RegExpUnit.Ops S) (h i s) :
    run book ops p h i s = run book ops q h i s := by
  have capacity : allowed p s = allowed q s := by
    rw [allowed,allowed,a.captures,a.fold]
  rw [run,run,capacity]
  split
  · apply bind_congr
    intro v t
    exact bind_congr _ fun _ _ => a.publish _ _ _ _ _ _
  · rfl

end JsProof.Objects.RegExpQuotation
