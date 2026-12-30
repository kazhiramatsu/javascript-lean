import ObjectRegExpRender

/-! GetSubstitution's dollar-apostrophe reference uses the original
subject and the length reported by exec, even if that overruns it. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
variable {S : Type}

def apostrophe : Text := [36,39]

def Material.suffix (m : Material) (s : Text) :=
  s.drop (m.position + m.matched.length)

theorem picks_suffix (m : Material) (s : Text) (g : Option ObjectId) (tail : Text) :
    pick s m g 36 (39::tail) = (.fixed (m.suffix s),tail) := rfl

theorem replaces_suffix (ops : RegExpExec.Ops S) (m : Material) (s : Text)
    (g : Option ObjectId) (h : Heap S) :
    substitute ops s m g apostrophe h = some (.normal (m.suffix s),h) := by
  change some (Completion.normal ((m.suffix s) ++ []),h) = _
  rw [List.append_nil]

theorem outside_suffix {m : Material} {s : Text}
    (past : s.length ≤ m.position + m.matched.length) : m.suffix s = [] :=
  List.drop_eq_nil_of_le past

def Material.painted (m : Material) (s : Text) :=
  (s.take m.position ++ m.suffix s) ++ m.suffix s

theorem insert_suffix (m : Material) (s : Text) :
    (({} : Current).insert s m (m.suffix s)).result s = m.painted s := by
  rw [Current.insert,ite_eq_left (Nat.zero_le _),Current.result]
  change ((s.take (m.position - 0)) ++ m.suffix s) ++ m.suffix s = _
  rw [Nat.sub_zero];rfl

theorem outside_painted {m : Material} {s : Text}
    (past : s.length ≤ m.position + m.matched.length) : m.painted s = s.take m.position := by
  rw [Material.painted,outside_suffix past,List.append_nil,List.append_nil]

end JsProof.Objects.RegExpReplace
