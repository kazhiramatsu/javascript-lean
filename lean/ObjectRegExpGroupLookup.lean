import ObjectRegExpReplacement
import ObjectStringMatchAllNull

/-! ECMA-262 (2025) §§22.1.3.19.1 and 22.2.6.11. GetSubstitution
reads through the prototype chain of a user-supplied groups object.
A present undefined field shadows any ancestor. Built-in groups have
null prototype and cannot fall back to Object.prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLookup
open Values (Text)
open RegExpReplace (Material Boxer Piece pick closing Evaluated Expands Replaced)

def reference (name : Text) : Text := 36 :: 60 :: name ++ [62]

theorem closes (valid : 62 ∉ name) : closing (name ++ [62]) = some (name,[]) := by
  induction name with
  | nil => rfl
  | cons c cs ih =>
    have ne : c ≠ 62 := fun eq => by subst c;exact valid (.head _)
    have tail : 62 ∉ cs := fun hit => valid (.tail c hit)
    rw [List.cons_append,closing,ite_eq_right ne,ih tail]
    rfl

theorem field (valid : 62 ∉ name) (s : Text) (m : Material) (i : ObjectId) :
    pick s m (some i) 36 (60 :: (name ++ [62])) = (.field i name,[]) := by
  change (match some i,closing (name ++ [62]) with
    | some j,some (key,rest) => (Piece.field j key,rest)
    | _,_ => (.fixed [36,60],name ++ [62])) = _
  rw [closes valid]

variable {S : Type} {ops : RegExpExec.Ops S} {h : Heap S} {box : Boxer S}
  {m : Material} {s name v : Text} {i j : ObjectId}

theorem single (slot : m.groups = .object i) (valid : 62 ∉ name)
    (got : Evaluated ops h (.field i name) (.normal v,h)) :
    Replaced ops box s m h (.template (reference name)) (.normal v,h) := by
  have expanded : Expands ops s m (some i) (reference name) h (.normal v,h) := by
    have step := Expands.step (field valid s m i) got (Expands.done (base := h))
    change Expands _ _ _ _ _ _ (.normal (v ++ []),h) at step
    rw [List.append_nil] at step
    exact step
  exact .normal (a := some i) (by rw [slot];exact .object) expanded

theorem undefined (slot : m.groups = .object i) (valid : 62 ∉ name)
    (read : RegExpExec.Read ops h i (.string name) (.normal .undef,h)) :
    Replaced ops box s m h (.template (reference name)) (.normal [],h) :=
  single slot valid (.normal read (.normal (a := none) (t := h) rfl rfl))

theorem absent (slot : m.groups = .object i) (valid : 62 ∉ name)
    (node : h.node i = some o) (free : o.own (.string name) = none)
    (root : o.prototype = none) (room : ops.fuel = n+1) :
    Replaced ops box s m h (.template (reference name)) (.normal [],h) := by
  refine undefined slot valid ?_
  rw [RegExpExec.Read,room]
  exact ⟨_,.missing node free root,.absent⟩

theorem shadowed (slot : m.groups = .object i) (valid : 62 ∉ name)
    (node : h.node i = some o) (data : o.own (.string name) = some (.fresh .undef))
    (room : ops.fuel = n+1) :
    Replaced ops box s m h (.template (reference name)) (.normal [],h) := by
  refine undefined slot valid ?_
  rw [RegExpExec.Read,room]
  exact ⟨_,.own node data,.data⟩

theorem inherited (slot : m.groups = .object i) (valid : 62 ∉ name)
    (node : h.node i = some o) (free : o.own (.string name) = none)
    (parent : o.prototype = some j) (found : h.node j = some p)
    (data : p.own (.string name) = some (.fresh (.primitive (.text v))))
    (text : Strings.allowed v = true) (room : ops.fuel = n+2) :
    Replaced ops box s m h (.template (reference name)) (.normal v,h) := by
  have read : RegExpExec.Read ops h i (.string name) (.normal (.primitive (.text v)),h) := by
    rw [RegExpExec.Read,room]
    exact ⟨_,.parent node free parent (.own found data),.data⟩
  refine single slot valid (.normal read (.normal (a := some v) (t := h) ?_ rfl))
  rw [RegExpReplace.Converted,ite_eq_right (by intro bad;cases bad)]
  exact .normal (Strings.coerce_iff.mp (Strings.MatchCreation.primitive text ops.strings h)) rfl

end JsProof.Objects.RegExpLookup
