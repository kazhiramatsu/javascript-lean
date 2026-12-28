import ObjectRegExpContextExec

/-! A noncapturing group without modifier edits preserves every
context matcher's behavior. The compile result is identical even
before search, for any subject and continuation. Cursor and slot
semantics are preserved as well. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open Values (Text Number)

def Rule.grouped (p : Rule) : Rule := {p with body := .modify {} {} p.body}

structure Equivalent (p q : Rule) : Prop where
  header : p.header = q.header
  groups : p.body.slots = q.body.slots
  sticky : p.sticky = q.sticky
  matcher : ∀ s, compile s p.modes p.body = compile s q.modes q.body

theorem Equivalent.refl (p : Rule) : Equivalent p p := ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem neutral (p : Rule) : Equivalent p p.grouped := by
  refine ⟨?_,?_,rfl,?_⟩
  · rw [Rule.grouped,Rule.header,Rule.header]
    rfl
  · rw [Rule.grouped,Term.slots]
  · intro s
    rw [Rule.grouped,compile,Modes.untouched]

theorem Equivalent.search (ok : Equivalent p q) (s : Text) (n : Number) :
    p.search s n = q.search s n := by
  unfold Rule.search
  rw [ok.header,ok.sticky,ok.matcher]

theorem Equivalent.selected (ok : Equivalent p q) :
    p.Selected s n out ↔ q.Selected s n out := by
  rw [← search_iff,← search_iff,ok.search]

theorem Equivalent.run {S : Type} (ok : Equivalent p q) (ops : RegExpUnit.Ops S)
    (h : Heap S) (i : ObjectId) (s : Text) :
    RegExpContext.run ops p h i s = RegExpContext.run ops q h i s := by
  rw [RegExpContext.run,RegExpContext.run,ok.header]
  -- Split the actual completions to avoid function extensionality.
  split
  · unfold Outcome.after
    cases get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel with
    | none => rfl
    | some t =>
      obtain ⟨v,u⟩ := t
      cases v with
      | typeError | throwValue => rfl
      | normal a =>
        dsimp only [Bind.bind,Option.bind,Outcome.bind]
        cases Strings.toNumber ops.strings u a with
        | none => rfl
        | some z =>
          obtain ⟨k,b⟩ := z
          cases k with
          | typeError | throwValue => rfl
          | normal n =>
            dsimp only [Bind.bind,Option.bind,Outcome.bind]
            rw [ok.search]
  · rfl

end JsProof.Objects.RegExpContext
