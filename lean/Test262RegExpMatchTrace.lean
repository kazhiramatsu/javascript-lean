import Test262RegExpMatchLog

/-! Logging belongs to the selected getter or conversion function.
Prototype accessors still run through the ordinary getter dispatch.
A return with no expression gives undefined, hence the subject becomes
the string "undefined". The flags object is allocated on its own read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchOrder
open Objects
open Values (Text)
open StringScripts (State World matchKey)
open RegExpMatch (operations nativeOps Construct)
open StringMatchIterator (ctor)

abbrev Reply := Outcome State Objects.Value

def matching (c : Context) (x : Actions) (h : World) : Reply :=
  match record c.log h x.matchLabel with
  | some t => (.normal (.primitive (.flag x.matching)),t)
  | none => (.typeError,h)

def flags (c : Context) (x : Actions) (h : World) : Reply :=
  match record c.log h x.flagsLabel with
  | none => (.typeError,h)
  | some t =>
    match convertObject t (.text x.flags) with
    | none => (.typeError,t)
    | some (a,u) => (.normal (.object a),u)

def getter (c : Context) (x : Actions) : Calls State := fun fn v args h =>
  if fn = c.matching then matching c x h
  else if fn = c.flags then flags c x h
  else StringMatchIterator.native c.scope fn v args h

def read (c : Context) (x : Actions) := RegExpFlags.access (getter c x) StringFlags.accessor 3

def label (c : Context) (x : Actions) (v : Objects.Value) :=
  if v = .object c.argument then x.argLabel else x.textLabel

def call (c : Context) (x : Actions) (h : World) (fn v : Objects.Value)
    (args : List Objects.Value) : Option Reply := do
  let .object j := fn | none
  if (StringScripts.user h j).isSome then
    let t ← record c.log h (label c x v)
    StringScripts.call t fn v args
  else StringScripts.call h fn v args

def isRegExp (c : Context) (x : Actions) (h : World) : Objects.Value → Option (Outcome State Bool)
  | .object i => do
    let answer ← read c x h i matchKey
    answer.bind fun v t =>
      let b := if v = .undef then (StringFlags.original c.scope i).isSome
        else Objects.Properties.truthy v
      some (.normal b,t)
  | _ => some (.normal false,h)

def strings (c : Context) (x : Actions) : Strings.Ops State :=
  let conversion := {StringScripts.conversion with
    get := read c x,callable := StringFlags.callable,call := call c x}
  {StringScripts.operations with conversion,isRegExp := isRegExp c x}

def constructorOps (c : Context) (x : Actions) :=
  {nativeOps c.scope c.receiver none with strings := strings c x,getter := getter c x}

def build (c : Context) (x : Actions) : Construct := fun h k i f =>
  if k = ctor then RegExpConstructor.run (constructorOps c x) h i f else none

def ops (c : Context) (x : Actions) : RegExpMatchAll.Ops State :=
  let base := operations c.scope none (build c x)
  {base with species.getter := getter c x,strings := strings c x}

theorem matching_effect (ok : matching c x h = (.normal v,t)) :
    Recorded c.log h x.matchLabel t ∧ v = .primitive (.flag x.matching) := by
  unfold matching at ok
  split at ok
  next yes => cases ok;exact ⟨recorded yes,rfl⟩
  next => cases ok

theorem flags_effect (ok : flags c x h = (.normal v,t)) :
    ∃ u a, Recorded c.log h x.flagsLabel u ∧
      convertObject u (.text x.flags) = some (a,t) ∧ v = .object a := by
  unfold flags at ok
  split at ok
  next => cases ok
  next yes =>
    split at ok
    next => cases ok
    next hit => cases ok;exact ⟨_,_,recorded yes,hit,rfl⟩

theorem called (user : StringScripts.user h j = some body)
    (ok : call c x h (.object j) v args = some out) :
    ∃ t, Recorded c.log h (label c x v) t ∧
      StringScripts.call t (.object j) v args = some out := by
  simp only [call,user,Option.isSome_some,ite_true] at ok
  obtain ⟨t,hit,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨t,recorded hit,rest⟩

theorem match_read (resolved : RegExpFlags.Accessed (getter c x) StringFlags.accessor 3
    h i matchKey (.normal (.primitive (.flag b)),t)) :
    isRegExp c x h (.object i) = some (.normal b,t) := by
  rw [isRegExp,read,RegExpFlags.access_iff.mpr resolved]
  rfl

theorem constructed (ok : (ops c x).construct h k i f = some out) :
    k = ctor ∧ RegExpConstructor.Built (constructorOps c x) h i f out := by
  change build c x h k i f = some out at ok
  rw [build] at ok
  split at ok
  next eq => exact ⟨eq,RegExpConstructor.run_iff.mp ok⟩
  next => cases ok

end JsProof.Test262.RegExpMatchOrder
