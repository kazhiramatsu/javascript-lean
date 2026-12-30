import ObjectRegExpShortInputRule

/-! A required slash still consumes input when a regexp's printed
delimiters become pattern characters. Quantify over arbitrary following
terms. Top-level alternatives or quantification of the leading slash
must be handled separately and are not silently accepted. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2400000
namespace JsProof.Objects.RegExpShortInput
open Values (Text Number)
open RegExpCore (Matcher Continue Cursor Repeat Pattern initial)
open RegExpContext (Rule Term Modes compile Tried)

def unit (c : Nat) : Term := .basic (.one ⟨[.atom (.literal c)],false⟩)

theorem unitConsumes (c : Nat) (s : Text) (m : Modes) :
    Consumes (compile s m (unit c)) :=
  character (RegExpCore.Class.accepts ⟨[.atom (.literal c)],false⟩ m.fold)

theorem dotConsumes (s : Text) (m : Modes) : Consumes (compile s m .dot) :=
  character (RegExpUnit.Atom.dot m.allLines).accept

theorem leadingUnit {p : Rule} (shape : p.body = .seq (unit c) rest)
    (v : Number) : p.Selected [] v none := by
  unfold Rule.Selected
  dsimp only
  split
  · rw [shape,List.drop_nil]
    exact .final rfl
  · rfl

def frame (body : Term) : Term := .seq (unit 47) (.seq body (unit 47))

theorem framed {p : Rule} (shape : p.body = frame middle) (v : Number) :
    p.search [] v = none :=
  RegExpContext.search_iff.mpr (leadingUnit shape v)

theorem unchanged {S : Type} {h : Heap S} {ops : RegExpUnit.Ops S}
    {p : Rule} {s : Text} {i : ObjectId} {raw : Value} {n : Number}
    (ok : RegExpCore.supported p.header s = true)
    (stationary : p.header.stateful = false)
    (read : Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel (.normal raw,h))
    (number : Strings.toNumber ops.strings h raw = some (.normal n,h))
    (miss : p.Selected s n none) :
    RegExpContext.Executed ops p h i s (.normal none,h) := by
  have frozen : RegExpCore.Committed ops p.header s i none h (.normal none,h) := by
    rw [RegExpCore.Committed,ite_eq_right (by rw [stationary];decide)]
    exact .absent
  exact ⟨ok,.normal read (.normal (Strings.coerce_iff.mp number) ⟨none,miss,frozen⟩)⟩

end JsProof.Objects.RegExpShortInput
