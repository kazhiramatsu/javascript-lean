import Test262JSONGrammar
import Test262ModuleJSONData

/-! ParseJSON separates the ECMA-404 grammar from evaluation. Exhausting
a computation budget or restricting the domain of decimal conversion
cannot establish invalid syntax. For containers use the independent
existing heap reader on a round-tripped ASCII representation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGrammar
open Values
open Objects.Assign (bind_some_iff)
open GeneratorMeta (V Store)
open ModuleJSON (acceptedGuard)
open ModuleJSON.Data (initial)

def Scalar.eval : Scalar → Option Datum
  | .text units => some (.text units)
  | .number p => (Decimal.ofParts p.negative p.coefficient p.exponent).map Datum.number
  | .null => some .null
  | .flag b => some (.flag b)

inductive Evaluated : Scalar → Datum → Prop where
  | text : Evaluated (.text units) (.text units)
  | null : Evaluated .null .null
  | flag : Evaluated (.flag b) (.flag b)
  | number {p : ModuleJSON.Data.DecimalParts}
      (rounded : Decimal.Rounded p.negative
        (Decimal.parts p.coefficient p.exponent).1
        (Decimal.parts p.coefficient p.exponent).2 n) : Evaluated (.number p) (.number n)

theorem evaluated {a : Scalar} {d} (ok : a.eval = some d) : Evaluated a d := by
  cases a with
  | text => cases ok; exact .text
  | null => cases ok; exact .null
  | flag => cases ok; exact .flag
  | number p =>
    rw [Scalar.eval] at ok
    cases read : Decimal.ofParts p.negative p.coefficient p.exponent with
    | none => rw [read] at ok; cases ok
    | some n =>
      rw [read] at ok
      cases ok
      exact .number ((Decimal.ofParts_iff _ _ _ _).mp read).2.2

def container (xs : Text) : Option (V × Store) := do
  guard (xs.all (fun u => u < 128))
  let source := String.ofList (xs.map Char.ofNat)
  guard (decide (GeneratorMeta.ascii source = xs))
  ModuleJSON.Data.parse initial source

def Constructed (xs : Text) (v : V) (h : Store) : Prop :=
  ∃ source tail, GeneratorMeta.ascii source = xs ∧
    ModuleJSON.Data.read (source.utf8ByteSize+1) initial (bytes source) = some (v,h,tail) ∧
    ModuleJSON.Data.trim tail = []

theorem constructed {xs v h} (ok : container xs = some (v,h)) : Constructed xs v h := by
  unfold container at ok
  obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,exactText,body⟩ := bind_some_iff.mp ok
  obtain ⟨tail,read,done⟩ := ModuleJSON.Data.consumed body
  exact ⟨_,tail,of_decide_eq_true (acceptedGuard exactText),read,done⟩

def interpret (xs : Text) : Option (V × Store) := do
  let (t,left) ← token (trim xs)
  match t with
  | .brace | .square => container xs
  | .scalar a =>
    guard (decide (trim left = []))
    return (.primitive (← a.eval),initial)
  | _ => none

inductive Meaning (xs : Text) : V → Store → Prop where
  | atom (read : token (trim xs) = some (.scalar a,left))
      (endOfText : trim left = []) (value : Evaluated a d) :
      Meaning xs (.primitive d) initial
  | container (heap : Constructed xs v h) : Meaning xs v h

theorem interpreted {xs v h} (ok : interpret xs = some (v,h)) : Meaning xs v h := by
  unfold interpret at ok
  obtain ⟨⟨t,rest⟩,read,body⟩ := bind_some_iff.mp ok
  cases t with
  | brace | square => exact .container (constructed body)
  | braceEnd | squareEnd | colon | comma => cases body
  | scalar a =>
    obtain ⟨_,endOfText,body⟩ := bind_some_iff.mp body
    obtain ⟨d,result,eq⟩ := bind_some_iff.mp body
    cases eq
    exact .atom read (of_decide_eq_true (acceptedGuard endOfText)) (evaluated result)

inductive Result where
  | normal (v : V) (h : Store)
  | syntaxError
  | typeError

def parseText (xs : Text) : Option Result := do
  if ← valid xs then
    let (v,h) ← interpret xs
    return .normal v h
  else return .syntaxError

inductive Parsed (xs : Text) : Result → Prop where
  | normal (grammar : Valid xs) (value : Meaning xs v h) : Parsed xs (.normal v h)
  | invalid (grammar : ¬ Valid xs) : Parsed xs .syntaxError

theorem parsed_text {xs out} (ok : parseText xs = some out) : Parsed xs out := by
  unfold parseText at ok
  obtain ⟨b,syntaxCheck,answer⟩ := bind_some_iff.mp ok
  cases b with
  | false => cases answer; exact .invalid (syntax_error syntaxCheck)
  | true =>
    obtain ⟨⟨v,h⟩,value,eq⟩ := bind_some_iff.mp answer
    cases eq
    exact .normal (syntax_valid syntaxCheck) (interpreted value)

end JsProof.Test262.JSONGrammar
