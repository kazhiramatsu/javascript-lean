import ObjectStringSegment
import ObjectExoticPrimitive

/-! Shared string-method coercions, ECMA-262 (2025) §§7.1.1, 7.1.4,
7.1.5, 7.1.17 and 7.2.1. Primitive codecs are explicit parameters.
An unsupported codec response has no execution. Abrupt completion
always preserves the heap left by the user conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Datum Text Number)

structure Codec where
  number : Number → Option Text
  big : Int → Option Text
  parse : Text → Option Number

structure Ops (S : Type) where
  codec : Codec
  conversion : Conversion.Operations S
  toPrimitive : SymbolId
  isRegExp : Heap S → Value → Option (Outcome S Bool)

def allowed (s : Text) := s.all (fun u => decide (u < 65536)) && decide (s.length ≤ 9007199254740991)

theorem allowed_iff {s : Text} : allowed s = true ↔ Text.Representable s := by
  rw [allowed,Bool.and_eq_true,decide_eq_true_eq]
  have all : s.all (fun u => decide (u < 65536)) = true ↔ Text.Valid s := by
    induction s with
    | nil => exact ⟨fun _ _ bad => (by cases bad),fun _ => rfl⟩
    | cons u us ih =>
      rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,ih]
      exact Text.valid_append (s:=[u]) (t:=us) |>.trans
        (and_congr Text.valid_singleton Iff.rfl) |>.symm
  exact and_congr all Iff.rfl

def Codec.render (c : Codec) : Datum → Option Text
  | .text s => some s
  | .undef => some [117,110,100,101,102,105,110,101,100]
  | .null => some [110,117,108,108]
  | .flag true => some [116,114,117,101]
  | .flag false => some [102,97,108,115,101]
  | .number n => c.number n
  | .big n => c.big n

def Codec.asText (c : Codec) : Value → Option (Completion Text)
  | .primitive d => do
    let s ← c.render d
    if allowed s then return .normal s else none
  | .symbol _ => some .typeError
  | .object _ => none

def Codec.asNumber (c : Codec) : Value → Option (Completion Number)
  | .primitive .undef => some (.normal .nan)
  | .primitive .null | .primitive (.flag false) => some (.normal .posZero)
  | .primitive (.flag true) => some (.normal (.ofNat 1))
  | .primitive (.number n) => some (.normal n)
  | .primitive (.text units) => (c.parse units).map Completion.normal
  | .primitive (.big _) | .symbol _ => some .typeError
  | .object _ => none

def nullish : Value → Bool
  | .primitive .null | .primitive .undef => true
  | _ => false

variable {S A : Type} {ops : Ops S} {h : Heap S} {v : Value} {hint : Conversion.Hint}
  {step : Value → Option (Completion A)} {out : Outcome S A}

def coerce (ops : Ops S) (h : Heap S) (v : Value) (hint : Conversion.Hint)
    (step : Value → Option (Completion A)) : Option (Outcome S A) := do
  let first ← Conversion.Exotic.run ops.conversion ops.toPrimitive h (some hint) v
  first.bind fun primitive next => (step primitive).map fun result => (result,next)

inductive Coerced (ops : Ops S) (h : Heap S) (v : Value) (hint : Conversion.Hint)
    (step : Value → Option (Completion A)) : Outcome S A → Prop where
  | typeError : Conversion.Exotic.Converts ops.conversion ops.toPrimitive h (some hint) v
      (.typeError,t) → Coerced ops h v hint step (.typeError,t)
  | thrown : Conversion.Exotic.Converts ops.conversion ops.toPrimitive h (some hint) v
      (.throwValue e,t) → Coerced ops h v hint step (.throwValue e,t)
  | value : Conversion.Exotic.Converts ops.conversion ops.toPrimitive h (some hint) v
      (.normal x,t) → step x = some result → Coerced ops h v hint step (result,t)

theorem coerce_iff : coerce ops h v hint step = some out ↔ Coerced ops h v hint step out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    have converted := Conversion.Exotic.run_iff.mp hit
    cases c with
    | typeError => cases rest;exact .typeError converted
    | throwValue => cases rest;exact .thrown converted
    | normal x =>
      obtain ⟨r,ran,rfl⟩ := Assign.map_some rest
      exact .value converted ran
  · intro converted
    cases converted with
    | typeError failed | thrown failed => rw [coerce,Conversion.Exotic.run_iff.mpr failed];rfl
    | value first done =>
      rw [coerce,Conversion.Exotic.run_iff.mpr first]
      dsimp only [Bind.bind,Option.bind,Outcome.bind]
      rw [done];rfl

def toText (ops : Ops S) (h : Heap S) (v : Value) :=
  coerce ops h v .string ops.codec.asText

def toNumber (ops : Ops S) (h : Heap S) (v : Value) :=
  coerce ops h v .number ops.codec.asNumber

theorem rendered {codec : Codec} {s : Text} (ok : codec.asText v = some (.normal s)) :
    Text.Representable s := by
  cases v with
  | primitive d =>
    obtain ⟨x,_,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => cases rest;exact allowed_iff.mp yes
    next => cases rest
  | _ => cases ok

theorem representable (ok : toText ops h v = some (.normal s,t)) : Text.Representable s := by
  cases coerce_iff.mp ok with | value _ done => exact rendered done

theorem symbol_errors (ops : Ops S) (h : Heap S) (id : SymbolId) :
    toText ops h (.symbol id) = some (.typeError,h) ∧
    toNumber ops h (.symbol id) = some (.typeError,h) := ⟨rfl,rfl⟩

theorem big_position (ops : Ops S) (h : Heap S) (z : Int) :
    toNumber ops h (.primitive (.big z)) = some (.typeError,h) := rfl

theorem undefined_number (ops : Ops S) (h : Heap S) :
    toNumber ops h .undef = some (.normal .nan,h) := rfl

end JsProof.Objects.Strings
