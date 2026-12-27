import Test262DynamicActiveSyntax
import ObjectExoticPrimitive

/-!
The projected realm contains a representative promise, its prototype, Object.prototype, then, Promise, Object.prototype.toString, an empty object, Function.prototype and Object. Symbol ids 0, 1 and 2 represent toPrimitive, toStringTag and unscopables. Each native promise uses this same prototype projection, while promise identities in the task store remain distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive.Intrinsic
open Objects (Heap Object Key Outcome)
open Values (Text)

def ascii (s : String) : Text := (bytes s).map Char.toNat
def key (s : String) : Key := .string (ascii s)

def plain : Object := {prototype := some 2}
def native : Object := {prototype := some 7}

def realm : Heap Unit :=
  ⟨[{prototype := some 1},
    {prototype := some 2,properties := [
      (key "then",.data (.object 3) true false true),
      (key "constructor",.data (.object 4) true false true),
      (.symbol 1,.data (.primitive (.text (ascii "Promise"))) false false true)]},
    {properties := [(key "toString",.data (.object 5) true false true),
      (key "constructor",.data (.object 8) true false true)]},
    native,
    {prototype := some 7,properties := [(key "prototype",.data (.object 1) false false false)]},
    native,plain,plain,native],()⟩

def noGetter : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)
def read (h : Heap Unit) (id : Nat) (k : Key) :=
  Objects.get noGetter h id k (.object id) 4

def primitiveCall (h : Heap Unit) (method receiver : Objects.Value) (args : List Objects.Value) :
    Option (Outcome Unit Objects.Value) := do
  guard (method = .object 5 ∧ args = [])
  let .object id := receiver | none
  let (.normal (.primitive (.text tag)),t) ← read h id (.symbol 1) | none
  return (.normal (.primitive (.text (ascii "[object " ++ tag ++ ascii "]"))),t)

def conversion : Objects.Conversion.Operations Unit :=
  ⟨read,fun _ v => decide (v = .object 5),primitiveCall⟩

def promiseText := ascii "[object Promise]"

def convert :=
  Objects.Conversion.Exotic.run conversion 0 realm (some .string) (.object 0)

theorem tag : Objects.Get noGetter realm 0 (.symbol 1) (.object 0) 4
    (.normal (.primitive (.text (ascii "Promise"))),realm) := Objects.get_iff.mpr rfl

theorem converted : convert = some (.normal (.primitive (.text promiseText)),realm) := rfl

theorem conversion_steps :
    Objects.Conversion.Exotic.Converts conversion 0 realm (some .string) (.object 0)
      (.normal (.primitive (.text promiseText)),realm) :=
  Objects.Conversion.Exotic.run_iff.mp converted

def options : Bool → Option (List (Text × Text))
  | false => some []
  | true => do
    let (.normal (.primitive .undef),_) ← read realm 6 (key "with") | none
    return []

theorem no_attributes (provided : Bool) : options provided = some [] := by
  cases provided <;> rfl

theorem options_get :
    Objects.Get noGetter realm 6 (key "with") (.object 6) 4 (.normal Objects.Value.undef,realm) :=
  Objects.get_iff.mpr rfl

end JsProof.Test262.DynamicActive.Intrinsic
