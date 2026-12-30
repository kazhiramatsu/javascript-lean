import Test262RegExpCursorStore
import Test262RegExpReplaceCounter

/-! Global literal with one consuming atom followed by a greedy optional
dot capture. The quantifier uses RepeatMatcher with the capture's slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpGroupArgument
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame library)
open RegExpCursorStore (declare declared)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open RegExpConstructor (raw ready Initialized)
open StringFlags (prototype)

structure Program where
  expected : String
  actual : String
  subject : Text
  source : Text
  want : Option Text
  deriving Lean.ToExpr

def dot : RegExpCore.Pattern := .one ⟨[.atom (.dot false)],false⟩

def compile : Text → Option RegExpNames.Program
  | [c,40,46,41,63] => do
    let left ← RegExpLabel.single c
    return ⟨.seq left (.times 0 (some 1) true (.group 1 dot)),[none],true,false⟩
  | _ => none

theorem compiled (ok : compile s = some p) :
    ∃ c left, s = [c,40,46,41,63] ∧ RegExpLabel.single c = some left ∧
      p.body = .seq left (.times 0 (some 1) true (.group 1 dot)) ∧
      p.names = [none] ∧ p.code.captures = 1 ∧ p.code.global = true ∧ p.unicode = false := by
  unfold compile at ok
  split at ok
  next c =>
    obtain ⟨left,done,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact ⟨c,left,rfl,done,rfl,rfl,rfl,rfl,rfl⟩
  next => cases ok

def factory : RegExpConstructor.Ops State :=
  {RegExpTemplate.factory with accepts := fun s f => (compile s).isSome && decide (f = [103])}

def create (s : Text) (h : World) : Option (Frame × World) := do
  guard (resolve h (RegExpTemplate.path true) && Strings.allowed s)
  let pattern ← compile s
  let (i,t) := h.allocate StringFlags.literal
  return (⟨i,s,[103],pattern⟩,t)

structure Created (s : Text) (h : World) (x : Frame) (t : World) : Prop where
  path : Resolved h (RegExpTemplate.path true)
  source : x.source = s ∧ x.flags = [103] ∧ compile s = some x.pattern
  fresh : h.node x.id = none
  object : t.node x.id = some StringFlags.literal
  newTarget : h.allocate StringFlags.literal = (x.id,t)
  initialized : Initialized factory (h.allocate (raw prototype)).2 x.id (text s) [103]
    (.normal (ready x.id s [103]),t)

theorem created (ok : create s h = some (x,t)) : Created s h x t := by
  obtain ⟨_,pass,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨seen,valid⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded pass)
  obtain ⟨p,done,eq⟩ := Assign.bind_some_iff.mp tail
  cases eq
  refine ⟨resolved seen,⟨rfl,rfl,done⟩,h.allocate_fresh StringFlags.literal,
    h.node_allocate StringFlags.literal,rfl,?_⟩
  have accepted : factory.accepts s [103] = true := by
    change ((compile s).isSome && _) = true
    rw [done];rfl
  have first := Strings.coerce_iff.mp
    (Strings.MatchCreation.primitive valid factory.strings (h.allocate (raw prototype)).2)
  have second := Strings.coerce_iff.mp
    (Strings.MatchCreation.primitive (s := [103]) rfl factory.strings (h.allocate (raw prototype)).2)
  exact .normal (a := s) first (.normal second
    ⟨accepted,.normal (RegExpConstructor.set_zero h prototype StringScripts.getter 2) rfl⟩)

end JsProof.Test262.RegExpGroupArgument
