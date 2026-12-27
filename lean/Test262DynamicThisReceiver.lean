import Test262DynamicActiveRealm

/-!
Function.prototype.call, OrdinaryCallBindThis and conversion of a string receiver into a dynamic specifier. Only the keys used in the prototype lookups are represented. The dense string-index descriptors cannot match a symbol or these non-index names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicThis
open Values
open Objects (Heap Outcome)
open Objects.Conversion (Operations toStringKey valueOfKey)
open DynamicActive.Intrinsic (key)

-- 0 is the async function, then its prototype, Function.prototype and
-- Object.prototype. Slot 4 is Function.prototype.call. Slots 5 to 7 are
-- String.prototype and its methods. If present, slot 8 is the one
-- wrapper allocated in this call. The extra field carries [[StringData]].
abbrev Realm := Heap (Option Text)

def realm : Realm := ⟨[
  {prototype := some 1},
  {prototype := some 2},
  {prototype := some 3,properties := [(key "call",.data (.object 4) true false true)]},
  {},{prototype := some 2},
  {prototype := some 3,properties := [
    (toStringKey,.data (.object 6) true false true),
    (valueOfKey,.data (.object 7) true false true)]},
  {prototype := some 2},{prototype := some 2}],none⟩

def noGetter : Objects.Calls (Option Text) := fun _ _ _ h => (.typeError,h)
def lookup (h : Realm) (id : Nat) (k : Objects.Key) :=
  Objects.get noGetter h id k (.object id) 4

def wrap (h : Realm) (text : Text) : Realm :=
  ⟨h.nodes ++ [{prototype := some 5}],some text⟩

def enter (strict : Bool) (h : Realm) (text : Text) : Objects.Value × Realm :=
  if strict then (.primitive (.text text),h)
  else (.object h.nodes.length,wrap h text)

-- Function.prototype.call forwards the unconverted first argument.
-- This projection has just one callable target with no parameters.
def forward : Objects.Value → Objects.Value → List Objects.Value → Option Text
  | .object 4,.object 0,[.primitive (.text path)] => some path
  | _,_,_ => none

def invoke (strict : Bool) (path : Text) : Option (Objects.Value × Realm) := do
  let (.normal builtin,h) ← lookup realm 0 (key "call") | none
  let raw ← forward builtin (.object 0) [.primitive (.text path)]
  pure (enter strict h raw)

def thisString (h : Realm) : Objects.Value → Option Text
  | .primitive (.text s) => some s
  | .object 8 => h.extra
  | .object 5 => some []
  | _ => none

def stringMethod (h : Realm) (method receiver : Objects.Value) (args : List Objects.Value) :
    Option (Outcome (Option Text) Objects.Value) := do
  guard (args = [] ∧ (method = .object 6 ∨ method = .object 7))
  match thisString h receiver with
  | none => some (.typeError,h)
  | some text => some (.normal (.primitive (.text text)),h)

def ops : Operations (Option Text) :=
  ⟨lookup,fun _ x => decide (x = .object 6 ∨ x = .object 7),stringMethod⟩

def specifier (h : Realm) (v : Objects.Value) : Option Text := do
  let (.normal (.primitive (.text s)),_) ←
    Objects.Conversion.Exotic.run ops 0 h (some .string) v | none
  pure s

theorem method : Objects.Get noGetter realm 0 (key "call") (.object 0) 4
    (.normal (.object 4),realm) := Objects.get_iff.mpr rfl

theorem bound (strict : Bool) (path : Text) :
    invoke strict path = some (enter strict realm path) := rfl

theorem strict_value (path : Text) :
    invoke true path = some (.primitive (.text path),realm) ∧
    realm.node 8 = none := ⟨rfl,rfl⟩

theorem sloppy_value (path : Text) :
    invoke false path = some (.object 8,wrap realm path) ∧
    (wrap realm path).node 8 = some {prototype := some 5} ∧
    thisString (wrap realm path) (.object 8) = some path := ⟨rfl,rfl,rfl⟩

theorem distinct (path : Text) : (enter true realm path).1 ≠ (enter false realm path).1 := by
  intro h
  cases h

structure Projected (h : Realm) (v : Objects.Value) (path : Text) : Prop where
  conversion : Objects.Conversion.Exotic.Converts ops 0 h (some .string) v
    (.normal (.primitive (.text path)),h)
  value : specifier h v = some path

theorem converted (strict : Bool) (path : Text) :
    Projected (enter strict realm path).2 (enter strict realm path).1 path := by
  cases strict <;> exact ⟨Objects.Conversion.Exotic.run_iff.mp rfl,rfl⟩

theorem unboxed (path : Text) :
    let h := wrap realm path
    lookup h 8 (.symbol 0) = some (.normal .undef,h) ∧
    lookup h 8 toStringKey = some (.normal (.object 6),h) ∧
    stringMethod h (.object 6) (.object 8) [] =
      some (.normal (.primitive (.text path)),h) :=
  ⟨rfl,rfl,rfl⟩

theorem incompatible :
    stringMethod realm (.object 6) (.object 0) [] = some (.typeError,realm) := rfl

end JsProof.Test262.DynamicThis
