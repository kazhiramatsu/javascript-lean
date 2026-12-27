import Test262DynamicOptionEnumerate

/-!
The capability exists at entry. Conversion precedes options lookup, which precedes entry enumeration. Type errors for non-string values are checked only after successful enumeration. Unsupported key policies, unknown thrown objects and omitted operations fail closed. The host accepts an empty list or a single type=json entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption
open Values
open Objects.Assign (bind_some_iff)

inductive Reason where
  | original
  | optionsType
  | withType
  | entryType
  deriving Repr, DecidableEq

inductive Action where
  | reject (why : Reason)
  | request (name : Text) (attributes : List (Text × Text))
  deriving Repr, DecidableEq

abbrev Outcome := Action × Log

def refused (err : Objects.Value) (h : Heap) : Option Outcome := do
  guard (err = thrown)
  return (.reject .original,h.extra)

def attributes (name : Text) (h : Heap) : List Entry → Option Outcome
  | [] => some (.request name [],h.extra)
  | [(k,.primitive (.text v))] => do
    guard (k = ascii "type" ∧ v = ascii "json")
    return (.request name [(k,v)],h.extra)
  | [_] => some (.reject .entryType,h.extra)
  | _ => none

def finishEntries (name : Text) (trace : Objects.Enumerate.Trace Log) : Option Outcome :=
  match trace.result with
  | .throwValue e => refused e trace.heap
  | .normal id => do attributes name trace.heap (← unpack trace.heap id)
  | .typeError => none

def afterGet (o : Options) (name : Text) (readWith : Objects.Outcome Log Objects.Value) :
    Option Outcome :=
  match readWith with
  | (.throwValue e,h) => refused e h
  | (.typeError,_) => none
  | (.normal (.primitive .undef),h) => some (.request name [],h.extra)
  | (.normal (.object id),h) => do finishEntries name (← entries o h id)
  | (.normal _,h) => some (.reject .withType,h.extra)

def options (o : Options) (name : Text) (h : Heap) : Option Outcome :=
  match o.eval with
  | .primitive .undef => some (.request name [],h.extra)
  | .object i => do afterGet o name (← read h i withKey)
  | _ => some (.reject .optionsType,h.extra)

def dispatch (o : Options) (first : Objects.Outcome Log Objects.Value) : Option Outcome :=
  match first with
  | (.throwValue e,h) => refused e h
  | (.normal (.primitive (.text t)),h) => options o t h
  | _ => none

def Call.evaluate (c : Call) : Option Outcome := do
  dispatch c.options (← convert c)

structure Applied (c : Call) (out : Outcome) : Prop where
  conversion : ∃ x, Objects.Conversion.Exotic.Converts methods 1 (realm c.options)
    (some .string) c.specifier.eval x ∧ dispatch c.options x = some out

theorem evaluated {c out} : Call.evaluate c = some out ↔ Applied c out := by
  constructor
  · intro ok
    obtain ⟨x,step,final⟩ := bind_some_iff.mp ok
    exact ⟨x,Objects.Conversion.Exotic.run_iff.mp step,final⟩
  · intro h
    obtain ⟨x,step,final⟩ := h.conversion
    exact bind_some_iff.mpr ⟨x,Objects.Conversion.Exotic.run_iff.mpr step,final⟩

theorem Applied.unique {c left right} (a : Applied c left) (b : Applied c right) :
    left = right := Option.some.inj ((evaluated.mpr a).symm.trans (evaluated.mpr b))

theorem options_get {o name h id out} (isObject : o.eval = .object id)
    (ok : options o name h = some out) :
    ∃ observed, Objects.Get getter h id withKey (.object id) 2 observed ∧
      afterGet o name observed = some out := by
  unfold options at ok
  rw [isObject] at ok
  obtain ⟨observed,step,result⟩ := bind_some_iff.mp ok
  exact ⟨observed,Objects.get_iff.mpr step,result⟩

theorem with_object {o name h id out} (ok :
    afterGet o name (.normal (.object id),h) = some out) :
    ∃ trace, Objects.Enumerate.Enumerates (ops o) h (.enumerable .entries) (.object id) trace ∧
      finishEntries name trace = some out := by
  rw [afterGet] at ok
  obtain ⟨trace,step,final⟩ := bind_some_iff.mp ok
  exact ⟨trace,enumerated step,final⟩

theorem conversion_first (o : Options) :
    Call.evaluate ⟨.throwing,o⟩ = some (.reject .original,[.toString]) :=
  evaluated.mpr ⟨_,captured o,rfl⟩

theorem with_raised (text : Text) :
    Call.evaluate ⟨.text text,.withGetter⟩ = some (.reject .original,[.withGetter]) := rfl

theorem ownkeys_raised (text : Text) :
    Call.evaluate ⟨.text text,.proxy .abrupt⟩ = some (.reject .original,[.keys]) := rfl

theorem data_wrong {v : Objects.Value} (notString : ∀ t, v ≠ .primitive (.text t))
    (name : Text) (h : Heap) (key : Text) :
    attributes name h [(key,v)] = some (.reject .entryType,h.extra) := by
  cases v with
  | object | symbol => rfl
  | primitive d =>
    cases d with
    | text t => exact False.elim (notString t rfl)
    | _ => rfl

end JsProof.Test262.DynamicOption
