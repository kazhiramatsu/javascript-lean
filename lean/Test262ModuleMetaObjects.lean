import Test262ModuleMetaSyntax

/-!
An ordinary import.meta starts empty with a null prototype. This projection
refuses absent reads and writes that would require inherited lookup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open ModuleLive

open Objects Values

def same : Objects.Value → Objects.Value → Bool
  | .primitive a, .primitive b => Harness.same a b
  | .object i, .object j => decide (i = j)
  | .symbol i, .symbol j => decide (i = j)
  | _,_ => false

def inspect (o : Object) : Inspect → Objects.Value
  | .extensible => .primitive (.flag o.extensible)
  | .sealedProp => .primitive (.flag (Integrity.test .sealed o))
  | .frozen => .primitive (.flag (Integrity.test .frozen o))
  | .prototype => match o.prototype with
    | some id => .object id
    | none => .primitive .null

def putData (o : Object) (key : Text) (value : Datum) : Option Object :=
  match o.own (.string key) with
  | some (.data _ true e c) =>
    some (o.put (.string key) (.data (.primitive value) true e c))
  | none =>
    if o.extensible && o.prototype.isNone then
      some (o.put (.string key) (.fresh (.primitive value)))
    else none
  | _ => none

def readData (o : Object) (key : Text) : Option Objects.Value :=
  match o.own (.string key) with
  | some (.data v ..) => some v
  | none => if o.prototype.isNone then some .undef else none
  | _ => none

def remove (o : Object) (key : Text) : Option Object :=
  match o.own (.string key) with
  | none => some o
  | some d => if d.configurable then some (o.erase (.string key)) else none

theorem fresh_write {o : Object} {k : Text} (empty : o.own (.string k) = none)
    (root : o.prototype = none) (allowed : o.extensible = true) (v : Datum) :
    ∃ written, putData o k v = some written ∧
      readData written k = some (.primitive v) ∧
      remove written k = some (written.erase (.string k)) ∧
      (written.erase (.string k)).own (.string k) = none := by
  refine ⟨o.put (.string k) (.fresh (.primitive v)),?_,?_,?_,Object.own_erase ..⟩
  · rw [putData,empty,root,allowed]; rfl
  · rw [readData,Object.own_put]; rfl
  · rw [remove,Object.own_put]; rfl

theorem closed {o : Object} {k : Text} (empty : o.own (.string k) = none)
    (blocked : o.extensible = false) (v : Datum) : putData o k v = none := by
  rw [putData,empty,blocked]
  rfl

theorem frozen (o : Object) :
    inspect (Integrity.protect .frozen o) .frozen = .primitive (.flag true) := by
  rw [inspect,Integrity.test_after]

theorem sealed_result (o : Object) :
    inspect (Integrity.protect .sealed o) .sealedProp = .primitive (.flag true) := by
  rw [inspect,Integrity.test_after]

end JsProof.Test262.ModuleMeta
