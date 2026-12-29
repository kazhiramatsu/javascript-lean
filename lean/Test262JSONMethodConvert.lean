import Test262JSONMethodCall

/-! A marked Number or String box receives the correct conversion
hint at each site. An inherited first method is the intact intrinsic.
A missing fallback after a custom object result is unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONMethodConvert
open Objects
open Values (Datum Text)
open GeneratorMeta (V)
open JSONMethodState (State Info asPlain)
open JSONMethodCall (conversion)
open Objects.Assign (bind_some_iff)
open Objects.Conversion (Hint)
open Reviver (thenDo)
open ModuleJSON (acceptedGuard)

def defaultPrimitive (hint : Hint) (d : Datum) : Option V := do
  match hint with
  | .number => return .primitive d
  | .string => return .primitive (.text (← JSONDirect.stringify d))

def convert (s : State) (i : ObjectId) (d : Datum) (hint : Hint) : Option (Outcome Info V) := do
  let o ← s.node i
  if (o.own hint.first).isSome then Conversion.ordinary conversion s i hint
  else return (.normal (← defaultPrimitive hint d),s)

def Converted (s : State) (i : ObjectId) (d : Datum) (hint : Hint) (out : Outcome Info V) :=
  ∃ o, s.node i = some o ∧
    if (o.own hint.first).isSome then Conversion.Ordinary conversion s i hint out
    else ∃ v, defaultPrimitive hint d = some v ∧ out = (.normal v,s)

theorem converted {s i d hint out} (ok : convert s i d hint = some out) :
    Converted s i d hint out := by
  unfold convert at ok
  obtain ⟨o,atNode,ok⟩ := bind_some_iff.mp ok
  refine ⟨o,atNode,?_⟩
  cases own : (o.own hint.first).isSome with
  | true => rw [own] at ok; exact Conversion.ordinary_iff.mp ok
  | false =>
    rw [own] at ok
    obtain ⟨v,plain,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact ⟨v,plain,rfl⟩

def text (s : State) (i : ObjectId) (d : Datum) : Option (Outcome Info Text) :=
  thenDo (convert s i d .string) fun v t => (do
    let .primitive value := v | none
    return (.normal (← JSONDirect.stringify value),t) : Option (Outcome Info Text))

def numeric : Datum → Option Values.Number
  | .number n => some n
  | .flag b => some (.ofNat (if b then 1 else 0))
  | .undef => some .nan
  | .null => some .posZero
  | .text xs => NumericText.toNumber xs
  | .big _ => none

def number (s : State) (i : ObjectId) (d : Datum) : Option (Outcome Info V) :=
  thenDo (convert s i d .number) fun v t => (do
    let .primitive value := v | none
    return (.normal (.primitive (.number (← numeric value))),t) : Option (Outcome Info V))

def key (s : State) (i : ObjectId) : Option (Outcome Info (Option Text)) :=
  match JSONStringRealm.wrapped (asPlain s) i with
  | some (.number n) => (text s i (.number n)).map (Outcome.map some)
  | some (.text t) => (text s i (.text t)).map (Outcome.map some)
  | _ => some (.normal none,s)

def primitive (s : State) (i : ObjectId) : Option (Outcome Info V) :=
  match JSONStringRealm.wrapped (asPlain s) i with
  | some (.number n) => number s i (.number n)
  | some (.text t) => (text s i (.text t)).map (Outcome.map (fun xs => .primitive (.text xs)))
  | _ => some (.normal (.object i),s)

def unbox (s : State) (i : ObjectId) : Option (Outcome Info JSONWrite.Prepared) :=
  match JSONStringRealm.wrapped (asPlain s) i with
  | some (.flag b) => some (.normal (.value (.primitive (.flag b))),s)
  | some (.big n) => some (.normal (.value (.primitive (.big n))),s)
  | _ => (primitive s i).map (Outcome.map JSONWrite.Prepared.value)

theorem number_key {s i n} (box : JSONStringRealm.wrapped (asPlain s) i = some (.number n)) :
    key s i = (text s i (.number n)).map (Outcome.map some) ∧
    primitive s i = number s i (.number n) := by
  rw [key,primitive,box]
  exact ⟨rfl,rfl⟩

theorem as_text {s i d xs t} (ok : text s i d = some (.normal xs,t)) :
    ∃ p, Converted s i d .string (.normal (.primitive p),t) ∧ JSONDirect.AsText p xs := by
  unfold text Reviver.thenDo at ok
  obtain ⟨⟨result,u⟩,first,ok⟩ := bind_some_iff.mp ok
  cases result with
  | typeError | throwValue => cases ok
  | normal v =>
    cases v with
    | symbol | object => cases ok
    | primitive p =>
      obtain ⟨out,printed,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact ⟨p,converted first,JSONDirect.as_text printed⟩

theorem as_number {s i d v t} (ok : number s i d = some (.normal v,t)) :
    ∃ p n, Converted s i d .number (.normal (.primitive p),t) ∧
      numeric p = some n ∧ v = .primitive (.number n) := by
  unfold number Reviver.thenDo at ok
  obtain ⟨⟨result,u⟩,first,ok⟩ := bind_some_iff.mp ok
  cases result with
  | typeError | throwValue => cases ok
  | normal value =>
    cases value with
    | symbol | object => cases ok
    | primitive p =>
      obtain ⟨n,read,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact ⟨p,n,converted first,read,rfl⟩

theorem key_abrupt {s i d err t} (error : convert s i d .string = some (.throwValue err,t)) :
    text s i d = some (.throwValue err,t) := by rw [text,error]; rfl

theorem number_abrupt {s i d err t} (error : convert s i d .number = some (.throwValue err,t)) :
    number s i d = some (.throwValue err,t) := by rw [number,error]; rfl

end JsProof.Test262.JSONMethodConvert
