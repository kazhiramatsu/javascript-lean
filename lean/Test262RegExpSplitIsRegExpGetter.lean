import Test262RegExpSplitIsRegExpSetup

/-! ES2025 §§7.2.6 and 10.1.8. An ordinary accessor call has the
original object as this and no actual arguments. Assignment takes
effect before the implicit undefined return. Only then does IsRegExp
consult the internal slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitIsRegExp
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
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpFlagSwap (descriptor hooks)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)

def getter (x : Site) : Calls State := fun f this args h =>
  if f = x.getterId then
    if this = .object x.id ∧ args = [] then
      match place h x.program.flag (bit x.program.write) with
      | some t => (.normal .undef,t)
      | none => (.typeError,h)
    else (.typeError,h)
  else StringFlags.getter x.scope f this args h

def isRx (x : Site) (h : World) : Objects.Value → Option (Outcome State Bool)
  | .object i => Outcome.after (Objects.get (getter x) h i matchKey (.object i) 3) fun v t =>
    let answer := if v = .undef then (StringFlags.original x.scope i).isSome
      else Properties.truthy v
    some (.normal answer,t)
  | _ => some (.normal false,h)

def entry (x : Site) : Found := ⟨x.id,.accessor (some x.getterId) none false false⟩

def query (x : Site) (h : World) : Option World :=
  if search h x.id matchKey 3 = some (some (entry x)) ∧
      (StringFlags.original x.scope x.id).isSome = true
  then place h x.program.flag (bit x.program.write) else none

structure Visited (x : Site) (h t : World) : Prop where
  reached : Search h x.id matchKey 3 (some (entry x))
  assignment : Placed h x.program.flag (bit x.program.write) t
  invoked : getter x x.getterId (.object x.id) [] h = (.normal .undef,t)
  lookup : Get (getter x) h x.id matchKey (.object x.id) 3 (.normal .undef,t)
  branded : (StringFlags.original x.scope x.id).isSome = true
  result : isRx x h (.object x.id) = some (.normal true,t)

theorem visited (ok : query x h = some t) : Visited x h t := by
  unfold query at ok
  split at ok
  next known =>
    have call : getter x x.getterId (.object x.id) [] h = (.normal .undef,t) := by
      rw [getter,ite_eq_left rfl,ite_eq_left (And.intro rfl rfl),ok]
    have read : Get (getter x) h x.id matchKey (.object x.id) 3 (.normal .undef,t) :=
      ⟨_,search_iff.mpr known.1,Objects.read_iff.mpr call⟩
    refine ⟨search_iff.mpr known.1,placed ok,call,read,known.2,?_⟩
    rw [isRx,get_iff.mp read,known.2]
    rfl
  next => cases ok

end JsProof.Test262.RegExpSplitIsRegExp
