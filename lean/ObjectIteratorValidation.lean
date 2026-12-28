import ObjectIteratorLimit
import ObjectStringConversion

/-!
ES2025 §§27.1.4.2–12. Validate before GetIteratorDirect.
Numeric conversion and ordinary Call/Get use the same hooks. Callback
arguments are checked by IsCallable without any conversion. The error
constructor is abstracted by a fresh RangeError allocation operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Guard
open Assignment.Closing (Hooks)
open ArraySearch (Offset truncate)
set_option exponentiation.threshold 4096


variable {S : Type}

inductive Need where
  | none | function | limit
  deriving Repr, DecidableEq, Lean.ToExpr

structure Context (S : Type) where
  hooks : Hooks S
  symbol : SymbolId
  parse : Text → Option Number
  rangeError : Heap S → Value × Heap S

def Context.callable (c : Context S) (h : Heap S) : Value → Bool
  | .object i => c.hooks.callable h i
  | _ => false

def Context.conversion (c : Context S) : Conversion.Operations S where
  get h i k := get c.hooks.call h i k (.object i) h.nodes.length
  callable := c.callable
  call h fn self args :=
    match fn with
    | .object f => some (c.hooks.call f self args h)
    | _ => none

def Context.numeric (c : Context S) : Strings.Ops S where
  conversion := c.conversion
  codec := ⟨fun _ => none,fun _ => none,c.parse⟩
  toPrimitive := c.symbol
  isRegExp := fun _ _ => none

abbrev Check (S : Type) := Outcome S (Option Limit)
abbrev Prepared (S : Type) := Outcome S (Option Limit × Record)

def decideCount (c : Context S) (ed : Edition) : Outcome S Number → Check S
  | (.normal n,h) =>
    match count ed n with
    | some k => (.normal (some k),h)
    | none =>
      let (e,t) := c.rangeError h
      (.throwValue e,t)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue e,h) => (.throwValue e,h)

def validate (c : Context S) (ed : Edition) (h : Heap S) (arg : Value) :
    Need → Option (Check S)
  | .none => some (.normal none,h)
  | .function => some (if c.callable h arg then (.normal none,h) else (.typeError,h))
  | .limit => (Strings.toNumber c.numeric h arg).map (decideCount c ed)

inductive Validated (c : Context S) (ed : Edition) (h : Heap S) (arg : Value) :
    Need → Check S → Prop where
  | noArgument : Validated c ed h arg .none (.normal none,h)
  | callable (yes : c.callable h arg = true) : Validated c ed h arg .function (.normal none,h)
  | invalid (no : c.callable h arg = false) : Validated c ed h arg .function (.typeError,h)
  | converted (read : Strings.Coerced c.numeric h arg .number c.numeric.codec.asNumber got) :
      Validated c ed h arg .limit (decideCount c ed got)

variable {c : Context S} {ed : Edition} {h : Heap S} {arg : Value} {need : Need}
  {checked : Check S}

theorem validate_iff :
    validate c ed h arg need = some checked ↔ Validated c ed h arg need checked := by
  constructor
  · intro ok
    cases need with
    | none => cases ok; exact .noArgument
    | function =>
      rw [validate] at ok
      split at ok
      next yes => cases ok; exact .callable yes
      next no => cases ok; exact .invalid (Bool.eq_false_iff.mpr no)
    | limit =>
      obtain ⟨_,got,rfl⟩ := Assign.map_some ok
      exact .converted (Strings.coerce_iff.mp got)
  · intro ok
    cases ok with
    | noArgument => rfl
    | callable yes => rw [validate,yes]; rfl
    | invalid no => rw [validate,no]; rfl
    | converted read =>
      rw [validate,Strings.toNumber,Strings.coerce_iff.mpr read]
      rfl

theorem callback_property_irrelevant (ed : Edition) (h : Heap S) (arg : Value)
    (missing : c.callable h arg = false) :
    Validated c ed h arg .function (.typeError,h) := .invalid missing

theorem conversion_throw {e t} (read : Strings.Coerced c.numeric h arg .number
    c.numeric.codec.asNumber (.throwValue e,t)) :
    Validated c ed h arg .limit (.throwValue e,t) :=
  .converted read

theorem count_accepted {n k t} (read : Strings.Coerced c.numeric h arg .number
    c.numeric.codec.asNumber (.normal n,t)) (yes : count ed n = some k) :
    Validated c ed h arg .limit (.normal (some k),t) := by
  have accepted : Validated c ed h arg .limit _ := .converted read
  rw [decideCount,yes] at accepted
  exact accepted

theorem count_rejected {n e t u} (read : Strings.Coerced c.numeric h arg .number
    c.numeric.codec.asNumber (.normal n,t)) (no : count ed n = none) (alloc : c.rangeError t = (e,u)) :
    Validated c ed h arg .limit (.throwValue e,u) := by
  have bad : Validated c ed h arg .limit _ := .converted read
  rw [decideCount,no] at bad
  change Validated c ed h arg .limit (.throwValue (c.rangeError t).1,(c.rangeError t).2) at bad
  rw [alloc] at bad
  exact bad

end Guard

end JsProof.Objects.Iteration
