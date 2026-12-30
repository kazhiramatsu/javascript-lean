import ObjectIntlLocaleOperand
import ObjectIntlRecord
import ObjectToDescriptor

/-!
Case and hour choices use the string hint. A custom toString receives
the literal as this and no arguments. Its primitive false result is then
stringified. GetOption's boolean branch does not perform this conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Preference
open Values (Text)
open Options (field ascii)
open Options.Record (Bag initial fetched)
open Properties (truthy)

inductive Word where
  | text (s : Text)
  | no
  | customNo
  | customHour
  deriving Repr, DecidableEq, Lean.ToExpr

def flag (b : Bool) := Value.primitive (.flag b)
def str (s : Text) := Value.primitive (.text s)

def Word.value : Word → Value
  | .text t => str t
  | .no => flag false
  | .customNo | .customHour => .object 2

def Word.label : Word → Text
  | .text t => t
  | .no | .customNo => ascii "false"
  | .customHour => ascii "h24"

def literal : Object :=
  {prototype:=some 0,properties:=[(Conversion.toStringKey,.fresh (.object 1))]}
def base : Heap Unit := ⟨[{},{},literal],()⟩

def Word.result : Word → Value
  | .customHour => str (ascii "h24")
  | _ => flag false

def Word.conversion (x : Word) : Conversion.Operations Unit where
  get h i k := get Options.Coercion.reject h i k (.object i) 2
  callable _ v := decide (v = .object 1)
  call h method self args :=
    if method = .object 1 ∧ self = .object 2 ∧ args = []
      then some (.normal x.result,h) else none

def Word.ops (x : Word) (c : Strings.Codec) : Strings.Ops Unit :=
  ⟨c,x.conversion,11,fun _ _ => none⟩

def Word.Coerced (x : Word) :=
  ∀ c, Strings.Coerced (x.ops c) base x.value .string c.asText (.normal x.label,base)

theorem Word.coerced {x : Word} (fits : Strings.allowed x.label = true) : x.Coerced := by
  intro c
  cases x with
  | text s =>
    refine .value (x:=str s) rfl ?_
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    rw [ite_eq_left (show Strings.allowed s = true from fits)]
    rfl
  | _ => exact Strings.coerce_iff.mp rfl

theorem Word.no_valueOf {x : Word} (custom : x.value = .object 2) :
    Conversion.Exotic.FromObject x.conversion 11 base 2 (some .string)
      (.normal x.result,base) := by
  cases x <;> cases custom
  all_goals exact Conversion.Exotic.fromObject_iff.mp rfl

def bag (name : String) (v : Value) : Bag := [(name,v)]
structure Retrieved (name : String) (v : Value) : Prop where
  value : ∀ call, Get call (initial (bag name v)) 1 (field name) (.object 1) 2
    (.normal v,initial (bag name v))
  absent : ∀ key call, field key ≠ field name →
    Get call (initial (bag name v)) 1 (field key) (.object 1) 2
      (.normal .undef,initial (bag name v))

theorem retrieved (name : String) (v : Value) : Retrieved name v := by
  constructor
  · intro call
    have got := fetched (bag name v) name call
    rw [Options.Record.read,bag,Options.Record.lookup,ite_eq_left rfl] at got
    exact got
  · intro key call other
    have got := fetched (bag name v) key call
    rw [Options.Record.read,bag,Options.Record.lookup,ite_eq_right other] at got
    exact got

def numeric (v : Value) : Option Bool :=
  if v = .undef then none else some (truthy v)

theorem object_numeric (i : ObjectId) : numeric (.object i) = some true := rfl

theorem onlyValue :
    LocaleOptions.StringFirst {} ∧ numeric (.object 3) = some true :=
  ⟨LocaleOptions.object_string _, object_numeric _⟩

end JsProof.Objects.Intl.Preference
