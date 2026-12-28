import Test262RegExpInvalidControlCtor

/-! The filtering guard reads the inherited @@match method.
Its pristine getter for flags returns the empty string on the fresh
matcher. The non-global branch delegates to exec exactly once. -/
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
open StringFlags (matcher accessor prototype getter original)
open Strings.Protocol (Input Executed flags)
open RegExpFlags (Flag)

def input (i : ObjectId) (s : Text) : Input :=
  ⟨.matching,.primitive (.text s),.object i,.undef⟩

def dispatch (scope : StringFlags.Scope) (p : Rule) (i : ObjectId)
    (h : World) (f self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome StringScripts.State Objects.Value) := do
  if f = .object matcher ∧ self = .object i then
    let [.primitive (.text s)] := args | none
    let (.normal text,t) ← Strings.toText RegExpSteps.ops.strings h (.primitive (.text s))
      | none
    let (.normal (.primitive (.text code)),u) ← StringFlags.read scope t i flags | none
    guard (!code.contains 103)
    let out ← RegExpContext.invoke p i .exec (.text text) u
    return out.map RegExpUnit.external
  else none

def ops (scope : StringFlags.Scope) (p : Rule) (i : ObjectId) :
    Strings.Protocol.Ops StringScripts.State :=
  {StringFlags.ops scope with strings.conversion.call := dispatch scope p i}

theorem symbol (old : Frame h) (fresh : h.node i = some StringFlags.literal)
    (scope : StringFlags.Scope) :
    StringFlags.read scope h i StringScripts.matchKey = some (.normal (.object matcher),h) := by
  have node := old prototype ((RegExpModifier.initial.heap.node prototype).getD {}) rfl
  apply RegExpFlags.access_iff.mpr
  refine ⟨_,.parent fresh rfl rfl (.own node (d := BoxedBrand.link matcher) rfl),?_⟩
  exact Read.data

theorem flags_read (old : Frame h) (fresh : h.node i = some StringFlags.literal)
    (brand : original scope i = some []) :
    StringFlags.read scope h i flags = some (.normal (.primitive (.text [])),h) := by
  have node := old prototype ((RegExpModifier.initial.heap.node prototype).getD {}) rfl
  refine StringFlags.flags brand (.parent fresh rfl rfl (.own node rfl)) ?_
  intro f
  cases f <;> exact .parent fresh rfl rfl (.own node rfl)

theorem reflected (a : RegExpCore.AnswerId) :
    Objects.Properties.truthy (RegExpUnit.external a) = a.isSome := by cases a <;> rfl

def Filter (pattern : Text) (p : Literal) (s : Text) (r : Realm) (b : Bool) (u : Realm) :=
  ∃ i t a, Constructed true pattern p r i t ∧
    Executed .es2025 (ops t.scope p.rule i) (input i s) t.heap
      (.normal (some (RegExpUnit.external a)),u.heap) ∧
    Ran p.rule i s t.heap a u.heap ∧ b = Objects.Properties.truthy (RegExpUnit.external a) ∧
    u.scope = t.scope

theorem filter_call {r : Realm} (old : Frame r.heap) (compiled : compile pattern = some p)
    (ok : invoke p.rule s = some b) :
    ∃ u, Filter pattern p s r b u ∧ Frame u.heap := by
  let i := (StringFlags.create r []).1
  let t := (StringFlags.create r []).2
  have enter : Constructed true pattern p r i t := constructed old compiled true
  obtain ⟨a,h,step,visible⟩ := ran enter.frame enter.receiver ok
  have valid : Strings.allowed s = true := by
    unfold invoke at ok
    split at ok
    next yes => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1
    next => cases ok
  have delivered : dispatch t.scope p.rule i t.heap (.object matcher) (.object i)
      [.primitive (.text s)] = some (.normal (RegExpUnit.external a),h) := by
    rw [dispatch,ite_eq_left ⟨rfl,rfl⟩]
    rw [Strings.MatchCreation.primitive valid RegExpSteps.ops.strings]
    dsimp only [Bind.bind,Option.bind]
    rw [flags_read enter.frame enter.receiver enter.flags]
    change (RegExpContext.invoke p.rule i .exec (.text s) t.heap).bind _ = _
    rw [step.replay]
    rfl
  have fetched : Strings.Protocol.Fetched (ops t.scope p.rule i) (input i s) t.heap
      (.normal (some (RegExpUnit.external a)),h) :=
    .normal (symbol enter.frame enter.receiver t.scope) (.called (out := (.normal (RegExpUnit.external a),h)) rfl rfl delivered)
  exact ⟨⟨h,t.scope⟩,⟨i,t,a,enter,fetched,step,visible.symm.trans (reflected a).symm,rfl⟩,
    step.frame⟩

end JsProof.Test262.RegExpInvalidControl
