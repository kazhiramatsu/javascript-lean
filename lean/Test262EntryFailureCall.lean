import Test262EntryFailureRealm

/-! Getter, conversion and close effects are distinct. A thrown
return callback still increments the call count. Duplicate invocation
reaches the explicit Test262Error guard in the script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryFailure
open Objects
open Assignments (ascii)

def stepValue (h : Store) : Next → Reply
  | .nullish => unsupported h
  | .raises => raise h customProto
  | .primitive v => (.normal v.value,h)
  | .badDone => allocate h (empty.put Keyed.Constructor.doneKey (accessor doneGet))
  | .badValue =>
    let o := empty.put Keyed.Constructor.doneKey (.fresh (.primitive (.flag false)))
    allocate h (o.put Keyed.Constructor.valueKey (accessor valueGet))
  | .pair e => entry h e

def advance (c : Code) (h : Store) : Reply :=
  let t := log h .advance
  if c.guarded && t.extra.advanced then raise t testProto
  else stepValue {t with extra := { t.extra with advanced := c.guarded }} c.next

def close (c : Code) (h : Store) : Reply :=
  let seen := log h .close
  let t := {seen with extra := {seen.extra with calls := seen.extra.calls + 1}}
  match c.onReturn with
  | .raises => raise t testProto
  | .mark =>
    if t.extra.returned then raise t testProto
    else (.normal .undef,{t with extra := {t.extra with returned := true}})

theorem counted (c : Code) (h : Store) : (close c h).2.extra.calls = h.extra.calls + 1 := by
  unfold close
  cases c.onReturn with
  | raises => rfl
  | mark =>
    dsimp only
    split <;> rfl

def invoke (c : Code) : Calls State := fun f _ args h =>
  if !args.isEmpty then unsupported h
  else if f == makeIterator then make (log h .openIt) c.next
  else if f == nextCall then advance c h
  else if f == closeCall then close c h
  else if f == doneGet then raise (log h .done) customProto
  else if f == valueGet then raise (log h .value) customProto
  else if f == firstGet then
    match c.next with
    | .pair (.secondThrows key) => (.normal (.primitive (.text key)),log h .first)
    | .pair .firstThrows => raise (log h .first) customProto
    | _ => unsupported h
  else if f == secondGet then raise (log h .second) customProto
  else if f == stringCall then raise (log h .convert) customProto
  else unsupported h

theorem call_close (c : Code) (h : Store) (receiver : Objects.Value) :
    invoke c closeCall receiver [] h = close c h := rfl

def conversion (c : Code) : Conversion.Operations State where
  get h i k := get (invoke c) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object fn => callable h fn
    | _ => false
  call h fn receiver args := match fn with
    | .object f => some (invoke c f receiver args h)
    | _ => none

def asKey (h : Store) : Objects.Value → Outcome State Key
  | .symbol s => (.normal (.symbol s),h)
  | .primitive (.text name) => (.normal (.string name),h)
  | .primitive .undef => (.normal (.string (ascii "undefined")),h)
  | .primitive .null => (.normal (.string (ascii "null")),h)
  | _ => (.typeError,(unsupported h).2)

def propertyKey (c : Code) (h : Store) : Objects.Value → Outcome State Key
  | .object i =>
    match Conversion.ordinary (conversion c) h i .string with
    | some (.normal v,t) => asKey t v
    | some (.typeError,t) => (.typeError,t)
    | some (.throwValue e,t) => (.throwValue e,t)
    | none => (.typeError,(unsupported h).2)
  | v => asKey h v

theorem throwing_key (ok : Conversion.Ordinary (conversion c) h i .string (.throwValue e,t)) :
    propertyKey c h (.object i) = (.throwValue e,t) := by
  rw [propertyKey,Conversion.ordinary_iff.mpr ok]

def policy (c : Code) : FromEntries.Policy State :=
  ⟨⟨invoke c,callable⟩,root,iteratorSymbol,propertyKey c⟩

end JsProof.Test262.EntryFailure
