import ObjectIntlLocaleKind
import ObjectIntlTag
import ObjectIntlOptionMethods

/-!
GetOption in Intl.Locale uses the string hint. The valueOf-only
literal has no @@toPrimitive and inherits Object.prototype.toString,
so valueOf is never selected. The ordinary prototype is projected once
for the bag's absent option names and once for the consulted string
method. No option name can shadow either projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOptions
open Values (Text)
open Options (ascii)
abbrev Store := Heap Unit

def tagOps : Tagging.Operations Unit :=
  Label.ops ⟨1,fun _ => none,fun _ _ _ => ()⟩ Options.Coercion.reject

def parent : Object := {properties:=[(Conversion.toStringKey,.data (.object 2) true false true)]}
def custom : Object := {prototype:=some 1,properties:=[(Conversion.valueOfKey,.fresh (.object 4))]}

def home (o : Object) : Store := ⟨[{},parent,{},custom,{},o],()⟩

def objectText := ascii "[object Object]"

def conversion : Conversion.Operations Unit where
  get h i k := Objects.get Options.Coercion.reject h i k (.object i) 2
  callable _ fn := decide (fn = .object 2 ∨ fn = .object 4)
  call h fn self args :=
    if self = .object 3 ∧ args = [] then
      if fn = .object 2 then Tagging.run tagOps h self
      else if fn = .object 4 then some (.normal (.primitive (.flag false)),h)
      else none
    else none

def ops (c : Strings.Codec) : Strings.Ops Unit :=
  ⟨c,conversion,11,fun _ _ => none⟩

structure StringFirst (o : Object) : Prop where
  noHook : Get Options.Coercion.reject (home o) 3 (.symbol 11) (.object 3) 2 (.normal .undef,home o)
  inherited : Get Options.Coercion.reject (home o) 3 Conversion.toStringKey (.object 3) 2
    (.normal (.object 2),home o)
  tag : Tagging.Describes tagOps (home o) (.object 3) (.normal (.primitive (.text objectText)),home o)
  wouldBeFalse : conversion.call (home o) (.object 4) (.object 3) [] =
    some (.normal (.primitive (.flag false)),home o)
  first : Conversion.Exotic.FromObject conversion 11 (home o) 3 (some .string)
    (.normal (.primitive (.text objectText)),home o)

theorem object_string (o : Object) : StringFirst o :=
  ⟨get_iff.mpr (by rfl),get_iff.mpr (by rfl),Tagging.sound (by rfl),rfl,
    Conversion.Exotic.fromObject_iff.mp (by rfl)⟩

def simple (c : Strings.Codec) : Value → Option (Completion Text)
  | .object 3 => some (.normal objectText)
  | .primitive .undef => none
  | v => c.asText v

theorem decoded {c : Strings.Codec} {v : Value} {t : Text} (ok : simple c v = some (.normal t)) (o : Object) :
    v ≠ .undef ∧ Strings.Coerced (ops c) (home o) v .string c.asText (.normal t,home o) := by
  cases v with
  | primitive d =>
    cases d with
    | undef => cases ok
    | _ => exact ⟨(by intro bad; cases bad),.value (x:=.primitive _) rfl ok⟩
  | symbol => cases ok
  | object i =>
    by_cases hit : i = 3
    · subst i
      cases ok
      exact ⟨(by intro bad;cases bad),
        .value (x:=.primitive (.text objectText)) (object_string o).first rfl⟩
    · unfold simple at ok
      split at ok
      · next eq => exact False.elim (hit (Value.object.inj eq))
      all_goals contradiction

end JsProof.Objects.Intl.LocaleOptions
