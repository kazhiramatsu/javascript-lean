import ObjectRegExpDollarSuffix

/-! Render a single result with observable extraction effects. No claim
about agreement of the matched text with any subject slice is required. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
variable {S : Type} {s : Text} {m : Material} {ops : RegExpExec.Ops S}
  {h t : Heap S}

theorem rendered_suffix (read : Extracted ops budget s.length i h (.normal m,t))
    (plain : m.groups = .undef) (box : Boxer S) :
    render ops box budget (.template apostrophe) s i [] h = some (.normal (m.painted s),t) := by
  have sub : Replaced ops box s m t (.template apostrophe) (.normal (m.suffix s),t) := by
    unfold Replaced
    rw [plain]
    exact .normal (a := none) (groups_iff.mp rfl)
      (substitute_iff.mp (replaces_suffix ops m s none t))
  apply render_iff.mpr
  rw [Rendered,← insert_suffix]
  exact .normal (.normal read (.normal sub rfl)) rfl

theorem rendered_past (read : Extracted ops budget s.length i h (.normal m,t))
    (plain : m.groups = .undef) (box : Boxer S)
    (past : s.length ≤ m.position + m.matched.length) :
    render ops box budget (.template apostrophe) s i [] h = some (.normal (s.take m.position),t) := by
  rw [rendered_suffix read plain,outside_painted past]

end JsProof.Objects.RegExpReplace
