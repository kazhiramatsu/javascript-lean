import Test262RegExpFlagSwapWrite

/-! A short, ordered walk of the eight ECMAScript flag accessors.
The overridden property updates the prototype before the first
RegExpExec. The flags string derives from the actual getter values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagSwap
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Receiver fnObject)
open RegExpActions (Prototype prototype prototype_read)
open RegExpExec (execKey)
open RegExpFlags (Flag)
open RegExpMatchReject (put written)

def read (c : Context) (f : Flag) (h : World) : Option (Objects.Value × World) := do
  if f = c.getter.flag then
    if search h c.receiver.id f.key 3 = some (some c.getter.found) then
      return (.undef,← assign c h)
    else none
  else
    let (.normal v,t) ← Objects.get (getter c) h c.receiver.id f.key (.object c.receiver.id) 3
      | none
    return (v,t)

structure Read (c : Context) (f : Flag) (h : World) (v : Objects.Value) (t : World) : Prop where
  access : Get (getter c) h c.receiver.id f.key (.object c.receiver.id) 3 (.normal v,t)
  effect : f = c.getter.flag → v = .undef ∧ Assigned c h t

theorem read_flag (ok : read c f h = some (v,t)) : Read c f h v t := by
  unfold read at ok
  split at ok
  next target =>
    split at ok
    next found =>
      obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
      cases tail
      refine ⟨?_,fun _ => ⟨rfl,assigned hit⟩⟩
      apply get_iff.mpr
      rw [Objects.get,found]
      exact congrArg some (replaced hit)
    next => cases ok
  next other =>
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next => cases tail; exact ⟨get_iff.mpr hit,fun eq => False.elim (other eq)⟩
    next => cases tail

def sequenceOf (c : Context) : List Flag → World → Option (Text × World)
  | [],h => some ([],h)
  | f::fs,h => do
    let (v,u) ← read c f h
    let (s,t) ← sequenceOf c fs u
    return (RegExpFlags.prepend f (Objects.Properties.truthy v) s,t)

inductive Track (c : Context) : List Flag → World → World → Prop where
  | done : Track c [] h h
  | next : Read c f h v u → Track c fs u t → Track c (f :: fs) h t

theorem walked (ok : sequenceOf c fs h = some (s,t)) :
    RegExpFlags.Steps (getter c) c.receiver.id 3 fs h (.normal s,t) ∧ Track c fs h t := by
  induction fs generalizing s h with
  | nil => cases ok; exact ⟨.done,.done⟩
  | cons f fs ih =>
    rw [sequenceOf] at ok
    obtain ⟨⟨v,u⟩,head,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨r,w⟩,rest,done⟩ := Assign.bind_some_iff.mp tail
    cases done
    obtain ⟨later,trace⟩ := ih rest
    have first := read_flag head
    exact ⟨.next first.access later,.next first trace⟩

theorem swapped (walk : Track c fs h t) (member : c.getter.flag ∈ fs) :
    ∃ a b, Assigned c a b := by
  induction walk with
  | done => cases member
  | next hit _ ih =>
    cases member with
    | head => exact ⟨_,_,(hit.effect rfl).2⟩
    | tail _ mem => exact ih mem

def holder : Found :=
  ⟨StringFlags.prototype,.accessor (some StringFlags.accessor) none false true⟩

def flags (c : Context) (h : World) : Option (Text × World) :=
  if search h c.receiver.id Strings.Protocol.flags 3 = some (some holder) then
    sequenceOf c RegExpFlags.order h
  else none

structure ReadFlags (c : Context) (h : World) (s : Text) (t : World) : Prop where
  access : RegExpFlags.Accessed (getter c) StringFlags.accessor 3 h c.receiver.id
    Strings.Protocol.flags (.normal (text s),t)
  trace : Track c RegExpFlags.order h t
  updated : ∃ a b, Assigned c a b

theorem read_flags (ok : flags c h = some (s,t)) : ReadFlags c h s t := by
  unfold flags at ok
  split at ok
  next found =>
    obtain ⟨steps,track⟩ := walked ok
    refine ⟨?_,track,swapped track (RegExpFlags.covers _)⟩
    apply RegExpFlags.access_iff.mp
    rw [RegExpFlags.inherited (search_iff.mpr found),RegExpFlags.run,RegExpFlags.collect_iff.mpr steps]
    rfl
  next => cases ok

end JsProof.Test262.RegExpFlagSwap
