import Test262RegExpControl
import Test262RegExpLegacyPattern

/-! Absence of g and y makes each successful exec append at most
one match array. The original receiver retains lastIndex +0, and
the next invocation uses that same receiver. The small checker may
thus observe null versus array without constructing an entire heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpInvalidControl
open Objects
open Values (Text)
open StringScripts (World)
open StringFlags (Realm)
open RegExpGlyph (Frame)
open RegExpContext (Literal Invoked)
open Objects.RegExpContext (Rule)
open RegExpSteps (ops)
open RegExpCore (AnswerId)

def answer (p : Rule) (s : Text) := p.search s .posZero

def invoke (p : Rule) (s : Text) : Option Bool :=
  if Strings.allowed s && RegExpCore.supported p.header s && !p.header.stateful then
    some (answer p s).isSome
  else none

structure Ran (p : Rule) (i : ObjectId) (s : Text) (h : World) (a : AnswerId)
    (t : World) : Prop where
  call : Invoked p i .exec (.text s) h (.normal a,t)
  replay : RegExpContext.invoke p i .exec (.text s) h = some (.normal a,t)
  selected : p.Selected s .posZero (answer p s)
  materialized : RegExpCore.Materialized ops.arrayPrototype s p.count h (answer p s) (.normal a,t)
  fresh : t.node i = some StringFlags.literal
  frame : Frame t
  observe : a.isSome = (answer p s).isSome

theorem ran (old : Frame h) (fresh : h.node i = some StringFlags.literal)
    (ok : invoke p s = some b) : ∃ a t, Ran p i s h a t ∧ a.isSome = b := by
  unfold invoke at ok
  split at ok
  next yes =>
    cases ok
    obtain ⟨both,plain⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨input,supported⟩ := Bool.and_eq_true_iff.mp both
    have small : p.count < Arrays.maxLength :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp supported).1).2
    obtain ⟨a,t,mat,visible,more,same⟩ : ∃ a t,
        RegExpCore.materialize ops.arrayPrototype s p.count (answer p s) h =
          (Objects.Completion.normal a,t) ∧ a.isSome = (answer p s).isSome ∧
        Frame t ∧ t.node i = some StringFlags.literal := by
      cases answer p s with
      | none => exact ⟨none,h,rfl,rfl,old,fresh⟩
      | some hit =>
        let x := RegExpCore.array ops.arrayPrototype s p.count hit
        exact ⟨some (h.allocate x).1,_,rfl,rfl,old.grow x,Heap.allocate_preserves fresh x⟩
    have made := (RegExpCore.materialize_iff small).mp mat
    have chosen : p.Selected s .posZero (answer p s) := Objects.RegExpContext.search_iff.mp rfl
    have entered := RegExpGlyph.method old fresh
    have text := Strings.MatchCreation.primitive input ops.strings h
    have exec : Objects.RegExpContext.Executed ops p h i s (.normal a,t) := by
      refine ⟨supported,.normal (a := .primitive (.number .posZero)) (t := h) ?_ ?_⟩
      · exact ⟨_,.own fresh (d := .data (.primitive (.number .posZero)) true false false) rfl,
          .data⟩
      · refine .normal (Strings.coerce_iff.mp (show Strings.toNumber ops.strings h
          (.primitive (.number .posZero)) = some (.normal .posZero,h) from rfl))
          ⟨_,chosen,?_⟩
        have no : p.header.stateful = false := by
          cases eq : p.header.stateful <;> first | rfl | (rw [eq] at plain; cases plain)
        rw [RegExpCore.Committed,no]
        exact made
    have replay : RegExpContext.invoke p i .exec (.text s) h = some (.normal a,t) := by
      rw [RegExpContext.invoke,ite_eq_left (RegExpGlyph.lookup entered),text]
      exact Objects.RegExpContext.run_iff.mpr exec
    exact ⟨_,_,⟨⟨entered,s,h,Strings.coerce_iff.mp text,trivial,exec⟩,replay,chosen,made,
      same,more,visible⟩,visible⟩
  next => cases ok

end JsProof.Test262.RegExpInvalidControl
