import Test262RegExpSplitInheritedClone

/-! Require the lookup to reach the copied accessor or replacement
data property on the root. Record both the flags getter result and
the distinct clone used by the scan. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitInherited
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpModifier (createRx Entered entered Decoded)
open RegExpItems (objId)
open RegExpGroupView (checkArray ComparedTo compared)
open TopLevel (Env)
open RegExpLexicalMatch (Local localValue local_iff Initialized stored)
open StringMatchIterator (ctor builtinExec)
open RegExpFlags (access Accessed access_iff)

theorem cast_text {ops : Strings.Ops State} (ok : Text.Representable s) :
    Strings.Coerced ops h (text s) .string ops.codec.asText (.normal s,h) :=
  Strings.coerce_iff.mp (Strings.Composition.as_text ok ops h)

def invoke (c : Context) (h : World) (s : Text) : Option (ObjectId × World) := do
  let a := ops c
  let r := a.realm
  let (.normal k,t) ← SpeciesConstructor.run r.species h c.rx | none
  if search t c.rx slot r.species.fuel = some (some ⟨0,expected c.first⟩) then
    let (.normal (.primitive (.text fs)),u) ←
      access r.species.getter r.flagsGetter r.species.fuel t c.rx slot | none
    if fs = observed c.first then
      let (.normal m,v) ← r.construct u k c.rx (RegExpSplit.sticky fs) | none
      if Strings.allowed s && Strings.allowed fs &&
          decide (m.id ≠ c.rx ∧ m.pattern = some c.pattern ∧ m.flags = some (options c)) then
        let (.normal (.object j),w) ← RegExpSplit.collect a s fs .undef m v | none
        if (w.node j).isSome then return (j,w) else none
      else none
    else none
  else none

structure Invocation (c : Context) (h : World) (s : Text) (j : ObjectId) (w : World) : Prop where
  ran : RegExpSplit.Applied (ops c) h (.object c.rx) (text s) .undef (.normal (.object j),w)
  array : RegExpArrayResult.Classified 1 j w
  order : ∃ t u m v, SpeciesConstructor.Selected (ops c).realm.species h c.rx (.normal ctor,t) ∧
    Search t c.rx slot 3 (some ⟨0,expected c.first⟩) ∧
    Accessed (ops c).realm.species.getter (ops c).realm.flagsGetter 3 t c.rx slot
      (.normal (text (observed c.first)),u) ∧
    RegExpConstructor.Built (intrinsic c) u c.rx (options c) (.normal m,v) ∧
    m.id ≠ c.rx ∧ slots c m m.id = some c.literal.rule ∧
    RegExpSplit.Collected (ops c) s (observed c.first) .undef m v (.normal (.object j),w)

theorem invoked (ok : invoke c h s = some (j,w)) : Invocation c h s j w := by
  unfold invoke at ok
  obtain ⟨_,chosen,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  rename_i k t
  split at ok
  case isFalse => cases ok
  rename_i ownerFound
  obtain ⟨_,hit,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  rename_i fs u
  split at ok
  case isFalse => cases ok
  rename_i equal
  subst fs
  obtain ⟨_,clone,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  rename_i m v
  split at ok
  case isFalse => cases ok
  rename_i valid
  obtain ⟨_,finish,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  split at ok
  next present =>
    cases ok
    obtain ⟨small,same⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨subject,allowed⟩ := Bool.and_eq_true_iff.mp small
    obtain ⟨apart,pair⟩ := of_decide_eq_true same
    obtain ⟨yes,_,createdEq⟩ := built (c := c) clone
    subst k
    have pick := SpeciesConstructor.run_iff.mp chosen
    have flags := access_iff.mp hit
    have done := RegExpSplit.collect_iff.mp finish
    have step : RegExpSplit.Applied (ops c) h (.object c.rx) (text s) .undef
        (.normal (.object j),w) :=
      .normal (cast_text (Strings.allowed_iff.mp subject)) (.normal pick (.normal flags
        (.normal (cast_text (Strings.allowed_iff.mp allowed)) (.normal clone done))))
    refine ⟨step,?_,t,u,m,v,pick,search_iff.mpr ownerFound,flags,createdEq,apart,
      ite_eq_left ⟨rfl,pair⟩,done⟩
    cases node : w.node j with
    | none => rw [node] at present;cases present
    | some => exact RegExpSplit.classified step node
  next => cases ok

end JsProof.Test262.RegExpSplitInherited
