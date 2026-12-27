import Test262DynamicCoerceLive

/-!
Each namespace has a separate local heap projection. ID zero is the null-prototype namespace, IDs one and two represent its callable exports, symbol zero denotes @@toPrimitive. Only the three looked-up keys are supported. Preserve the order and receiver of every lookup and call. The ordinary [[Get]] fallback is never used for the string-keyed exports.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCoerce
open Values
open Objects.Conversion (Operations Hint toStringKey valueOfKey)
open Objects.Conversion.Exotic (Converts run_iff)

inductive Event where
  | get (key : Objects.Key)
  | call (fn receiver : Nat)
  deriving Repr, DecidableEq

abbrev Trace := List Event
abbrev Heap := Objects.Heap Trace

def heap (log : Trace) : Heap :=
  ⟨[{extensible := false},{},{}],log⟩

theorem null_prototype (log : Trace) :
    ((heap log).node 0).map Objects.Object.prototype = some none := rfl

def methodName : Hint → String
  | .number => "valueOf"
  | .string => "toString"

def address : Hint → Nat
  | .number => 2
  | .string => 1

def other : Hint → Hint
  | .number => .string
  | .string => .number

def View.slot (v : View) : Hint → Option Slot
  | .number => v.val
  | .string => v.str

def property (v : View) (hint : Hint) : Objects.Value :=
  match v.slot hint with
  | some _ => .object (address hint)
  | none => .undef

def get (v : View) (h : Heap) (receiver : Nat) (k : Objects.Key) :
    Option (Objects.Outcome Trace Objects.Value) := do
  guard (receiver = 0)
  let out ← if k = .symbol 0 then some Objects.Value.undef
    else if k = toStringKey then some (property v .string)
    else if k = valueOfKey then some (property v .number)
    else none
  return (.normal out,{h with extra := h.extra ++ [.get k]})

def callable (_ : Heap) : Objects.Value → Bool
  | .object 1 | .object 2 => true
  | _ => false

def call (v : View) (h : Heap) (fn receiver : Objects.Value) (args : List Objects.Value) :
    Option (Objects.Outcome Trace Objects.Value) := do
  let .object id := fn | none
  let .object 0 := receiver | none
  let [] := args | none
  let slot ← match id with
    | 1 => v.str
    | 2 => v.val
    | _ => none
  let (.value (.scalar d),_) ← ModuleLive.invoke v.live.slots slot.site
    (.ordinary (.basic slot.result)) .apply | none
  return (.normal (.primitive d),{h with extra := h.extra ++ [.call id 0]})

def ops (v : View) : Operations Trace := ⟨get v,callable,call v⟩

def trace (hint : Hint) (first : Bool) : Trace :=
  [.get (.symbol 0),.get hint.first] ++
    (if first then [.call (address hint) 0]
     else [.get hint.second,.call (address (other hint)) 0])

def absentTrace (hint : Hint) : Trace :=
  [.get (.symbol 0),.get hint.first,.get hint.second]

def full (v : View) (hint : Hint) :=
  Objects.Conversion.Exotic.run (ops v) 0 (heap []) (some hint) (.object 0)

def expected (v : View) (hint : Hint) : Objects.Outcome Trace Objects.Value :=
  match v.slot hint with
  | some s => (.normal (.primitive s.result),heap (trace hint true))
  | none => match v.slot (other hint) with
    | some s => (.normal (.primitive s.result),heap (trace hint false))
    | none => (.typeError,heap (absentTrace hint))

theorem converts (v : View) (hint : Hint) :
    Converts (ops v) 0 (heap []) (some hint) (.object 0) (expected v hint) := by
  apply run_iff.mp
  obtain ⟨m,s,n⟩ := v
  cases hint <;> cases s <;> cases n <;> rfl

theorem observed (v : View) (hint : Hint) : full v hint = some (expected v hint) :=
  run_iff.mpr (converts v hint)

theorem first {v : View} {hint s} (present : v.slot hint = some s) :
    full v hint = some (.normal (.primitive s.result),heap (trace hint true)) := by
  rw [observed,expected,present]

theorem fallback {v : View} {hint s} (missing : v.slot hint = none)
    (present : v.slot (other hint) = some s) :
    full v hint = some (.normal (.primitive s.result),heap (trace hint false)) := by
  rw [observed,expected,missing,present]

theorem absent {v : View} {hint} (one : v.slot hint = none)
    (two : v.slot (other hint) = none) :
    full v hint = some (.typeError,heap (absentTrace hint)) := by
  rw [observed,expected,one,two]

theorem Loaded.method {root file v} (h : Loaded root file v) (hint : Hint) :
    v.live.read (methodName hint) = some (.value (value (v.slot hint))) := by
  cases hint with
  | number => exact h.numbers
  | string => exact h.strings

theorem Loaded.fallback {root file v hint s} (h : Loaded root file v)
    (missing : v.slot hint = none) (present : v.slot (other hint) = some s) :
    v.live.read (methodName hint) = some (.value ModuleLive.undef) ∧
    v.live.read (methodName (other hint)) = some (.value s.method) ∧
    ModuleLive.invoke v.live.slots s.site (.ordinary (.basic s.result)) .apply =
      some (.value (.scalar s.result),v.live.slots) ∧
    full v hint = some (.normal (.primitive s.result),heap (trace hint false)) := by
  refine ⟨?_,?_,s.executed _,DynamicCoerce.fallback missing present⟩
  · rw [h.method,missing]; rfl
  · rw [h.method,present]; rfl

end JsProof.Test262.DynamicCoerce
