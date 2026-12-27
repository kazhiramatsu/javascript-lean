import Test262StringFlagsRealm

/-! Check the actual @@match property before any flags access. A
built-in flags getter can read inherited individual flag getters on
the original literal. Throwing and counting overrides execute with
the state of the preceding read. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringFlags
open Objects
open Values (Text)
open StringScripts (State World matchKey)
open RegExpFlags (Flag)

def tick (h : World) : World := {h with extra.ticks := "called" :: h.extra.ticks}

def respond (scope : Scope) (h : World) : Getter → Outcome State Objects.Value
  | .error => StringScripts.raiseError h
  | .fixed d => (.normal (.primitive d),h)
  | .counted d => (.normal (.primitive d),tick h)
  | .captured => (.normal (.primitive scope.captured),tick h)

def getter (scope : Scope) : Calls State := fun fn v _ h =>
  match builtin fn with
  | some f => (RegExpFlags.has prototype (original scope) f v,h)
  | none =>
    match scope.callbacks.find? (fun p => p.1 == fn) with
    | some (_,body) => respond scope h body
    | none => StringScripts.getter fn v [] h

def read (scope : Scope) := RegExpFlags.access (getter scope) accessor 3

def isRegExp (scope : Scope) (h : World) :
    Objects.Value → Option (Outcome State Bool)
  | .object i => do
    let first ← read scope h i matchKey
    first.bind fun v t =>
      let answer := if v = .undef then (original scope i).isSome else Objects.Properties.truthy v
      some (.normal answer,t)
  | _ => some (.normal false,h)

def callable (h : World) (v : Objects.Value) :=
  match v with
  | .object i => (decide (matcher ≤ i ∧ i ≤ 35)) || StringScripts.callable h v
  | _ => false

def ops (scope : Scope) : Strings.Protocol.Ops State :=
  let coerce := {StringScripts.conversion with get := read scope,callable := callable}
  ⟨{StringScripts.operations with conversion := coerce,isRegExp := isRegExp scope},
    StringEdition.symbol,fun _ _ _ => none⟩

theorem match_throw (ok : RegExpFlags.Accessed (getter scope) accessor 3 h i matchKey
    (.throwValue e,t)) :
    isRegExp scope h (.object i) = some (.throwValue e,t) := by
  rw [isRegExp,read,RegExpFlags.access_iff.mpr ok]
  rfl

theorem match_value (ok : RegExpFlags.Accessed (getter scope) accessor 3 h i matchKey
    (.normal v,t)) (given : v ≠ .undef) :
    isRegExp scope h (.object i) = some (.normal (Objects.Properties.truthy v),t) := by
  rw [isRegExp,read,RegExpFlags.access_iff.mpr ok]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [ite_eq_right given]

theorem match_slot (ok : RegExpFlags.Accessed (getter scope) accessor 3 h i matchKey
    (.normal .undef,t)) :
    isRegExp scope h (.object i) = some (.normal (original scope i).isSome,t) := by
  rw [isRegExp,read,RegExpFlags.access_iff.mpr ok]
  rfl

theorem ticked (h : World) :
    (tick h).extra.count "called" = h.extra.count "called" + 1 := rfl

theorem flag {scope : Scope} {h : World} {codes : Text}
    (brand : original scope i = some codes) (f : Flag)
    (prop : Search h i f.key 3
      (some ⟨prototype,.accessor (some (reading f)) none false true⟩)) :
    Get (getter scope) h i f.key (.object i) 3
      (.normal (.primitive (.flag (codes.contains f.unit))),h) := by
  refine ⟨_,prop,?_⟩
  apply read_iff.mpr
  change getter scope (reading f) (.object i) [] h = _
  rw [getter,found]
  dsimp only
  rw [RegExpFlags.has_slot (slot:=original scope) brand]

theorem flags {scope : Scope} {h : World} {codes : Text}
    (brand : original scope i = some codes)
    (main : Search h i Strings.Protocol.flags 3
      (some ⟨prototype,.accessor (some accessor) none false true⟩))
    (all : ∀ f : Flag, Search h i f.key 3
      (some ⟨prototype,.accessor (some (reading f)) none false true⟩)) :
    read scope h i Strings.Protocol.flags = some
      (.normal (.primitive (.text (RegExpFlags.canonical codes RegExpFlags.order))),h) := by
  rw [read,RegExpFlags.inherited main]
  exact RegExpFlags.canonical_read fun f => flag brand f (all f)

end JsProof.Test262.StringFlags
