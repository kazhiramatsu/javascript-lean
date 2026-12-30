import Test262RegExpDuckCreate

/-! The class getters read the wrapper's data property first. An
unavailable path is not a catchable TypeError in an admitted script.
The flags getter on the inner RegExp performs all eight flag reads. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuck
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)

def holder (x : Instance) : Lookup := ⟨x.id,holderKey,.object x.pair.j⟩

def forwarding (fn : ObjectId) : Option Key :=
  if fn = globalFn then some (key "global")
  else if fn = stickyFn then some (key "sticky")
  else if fn = flagsFn then some Strings.Protocol.flags
  else if fn = searchFn+9 then some (key "ignoreCase")
  else if fn = searchFn+10 then some (key "multiline")
  else if fn = searchFn+11 then some (key "unicode")
  else none

def property (x : Instance) (h : World) (receiver : Objects.Value)
    (args : List Objects.Value) (k : Key) :=
  if x.duck = true ∧ receiver = .object x.id ∧ args = [] ∧ (holder x).check h = true then
    StringFlags.read x.pair.final.scope h x.pair.j k
  else none

def Property (x : Instance) (h : World) (receiver : Objects.Value)
    (args : List Objects.Value) (k : Key) (out : Outcome State Objects.Value) :=
  x.duck = true ∧ receiver = .object x.id ∧ args = [] ∧ (holder x).Read h ∧
  RegExpFlags.Accessed (StringFlags.getter x.pair.final.scope) StringFlags.accessor 3
    h x.pair.j k out

theorem property_read (ok : property x h receiver args k = some out) :
    Property x h receiver args k out := by
  unfold property at ok
  split at ok
  next yes =>
    obtain ⟨duck,recv,empty,read⟩ := yes
    exact ⟨duck,recv,empty,Lookup.read read,RegExpFlags.access_iff.mp ok⟩
  next => cases ok

def getter (x : Instance) : Calls State := fun fn r args h =>
  match forwarding fn with
  | some k => (property x h r args k).getD (.throwValue .undef,h)
  | none =>
    if fn = searchFn+8 then (.throwValue .undef,h)
    else StringFlags.getter x.pair.final.scope fn r args h

theorem forwarded {x : Instance} (found : forwarding fn = some k)
    (yes : getter x fn recv args h = (.normal v,t)) : Property x h recv args k (.normal v,t) := by
  rw [getter,found] at yes
  change (property x h recv args k).getD (.throwValue .undef,h) = (.normal v,t) at yes
  cases e : property x h recv args k with
  | none => rw [e] at yes; cases yes
  | some out => rw [e] at yes; cases yes; exact property_read e

def flag (x : Instance) (h : World) (f : RegExpFlags.Flag) : Option (Bool × World) := do
  let (.normal (.primitive (.flag b)),t) ← Objects.get (getter x) h x.id f.key (.object x.id) 3 | none
  return (b,t)

def FlagRead (x : Instance) (h : World) (f : RegExpFlags.Flag) (b : Bool) (t : World) :=
  Get (getter x) h x.id f.key (.object x.id) 3 (.normal (.primitive (.flag b)),t)

theorem flag_read (ok : flag x h f = some (b,t)) : FlagRead x h f b t := by
  obtain ⟨_,yes,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next => cases rest; exact get_iff.mpr yes
  next => cases rest

def advances (x : Instance) (h : World) : Option (Bool × World) := do
  let (b,u) ← flag x h .global
  if b then return (true,u) else flag x u .sticky

inductive Advances (x : Instance) (h : World) : Bool → World → Prop where
  | global : FlagRead x h .global true t → Advances x h true t
  | sticky : FlagRead x h .global false t → FlagRead x t .sticky b u → Advances x h b u

theorem advances_read (ok : advances x h = some (b,u)) : Advances x h b u := by
  obtain ⟨⟨g,t⟩,yes,rest⟩ := Assign.bind_some_iff.mp ok
  cases g with
  | true => cases rest; exact .global (flag_read yes)
  | false => exact .sticky (flag_read yes) (flag_read rest)

end JsProof.Test262.RegExpDuck
