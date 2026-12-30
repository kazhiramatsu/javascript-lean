import ObjectIntlDigitsSequence
import ObjectIntlLocaleList
import ObjectStringConversion

/-!
ECMA-402 §16.1.2 and ECMA-262 §7.1.1. Model the two option getters
and the object supplied by an input row independently. Conversion
observations use explicit receiver and argument checks. Calls to a
method for the diagnostic expression remain distinguishable from the
earlier conversion inside the constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Operand
open Values (Number Text)
open Options (ascii field)
open Locales (text)
open ArrayCallback (indexValue)
open ArrayCallback.Dense (buffer)

inductive Mode where
  | increment | trailing
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.first : Mode → String
  | .increment => "notation"
  | .trailing => "roundingIncrement"

def Mode.last : Mode → String
  | .increment => "roundingIncrement"
  | .trailing => "trailingZeroDisplay"

inductive Source where
  | missing | amount (n : Nat) | yes | two | byNumber | auto | strip | byText
  deriving Repr, DecidableEq, Lean.ToExpr

def label : Bool → Value
  | false => text (ascii "auto")
  | true => text (ascii "stripIfInteger")

def Source.input : Source → Value
  | .missing => .undef
  | .amount n => indexValue n
  | .yes => .primitive (.flag true)
  | .two => text [50]
  | .auto => label false
  | .strip => label true
  | .byNumber | .byText => .object 2

def Source.primitive : Source → Value
  | .byNumber => indexValue 5
  | .byText => label true
  | x => x.input

def Source.step : Source → Nat
  | .amount n => n
  | .two => 2
  | .byNumber => 5
  | _ => 1

def Source.result (m : Mode) (x : Source) : Value :=
  match m with
  | .increment => indexValue x.step
  | .trailing => label (decide (x = .strip ∨ x = .byText))

def Source.user : Source → Bool
  | .byNumber | .byText => true
  | _ => false

def Source.code (m : Mode) (x : Source) : Input :=
  match m with
  | .increment => {low:=some (.ofNat 3),increment:=
      if x = .missing then none else some (.ofNat x.step)}
  | .trailing => {increment:=some (.ofNat 1)}

def Mode.front : Mode → Value
  | .increment => text (ascii "standard")
  | .trailing => indexValue 1

def replies (m : Mode) (x : Source) (k : String) : Value :=
  if k = m.first then m.front else if k = m.last then x.input
  else if m = .increment ∧ k = "minimumFractionDigits" then indexValue 3 else .undef

inductive Event where
  | getter (key : String)
  | primitive
  | inherited
  deriving Repr, DecidableEq

structure Log where
  names : List Text := []
  events : List Event := []
  deriving Repr, DecidableEq

abbrev Store := Heap Log

def root := (({} : Object).put Conversion.valueOfKey (.data (.object 6) true false true)).put
  Conversion.toStringKey (.data (.object 7) true false true)

def empty : Object := {prototype:=some 0}
def operand : Source → Object
  | .byText => empty.put Conversion.toStringKey (.fresh (.object 5))
  | .byNumber => empty.put Conversion.valueOfKey (.fresh (.object 5))
  | _ => empty

def options (m : Mode) :=
  let o := (empty.put (field m.first) (.accessor (some 3) none true true)).put (field m.last)
    (.accessor (some 4) none true true)
  if m = .increment then o.put (field "minimumFractionDigits") (.fresh (indexValue 3)) else o

def start (m : Mode) (x : Source) : Store :=
  ⟨[root,options m,operand x,{},{},{},{},{},buffer (some 0) []],{}⟩

def emit (h : Store) (e : Event) := {h with extra:={h.extra with events:=h.extra.events ++ [e]}}

def write (h : Store) (k : String) : Store :=
  let xs := h.extra.names ++ [ascii k]
  {(h.setNode 8 (buffer (some 0) (xs.map text))) with extra:={names:=xs,events:=h.extra.events ++ [.getter k]}}

def call (m : Mode) (x : Source) : Calls Log := fun f self args h =>
  match f,self,args with
  | 3,.object 1,[] => (.normal m.front,write h m.first)
  | 4,.object 1,[] => (.normal x.input,write h m.last)
  | _,_,_ => (.typeError,h)

def convert (m : Mode) (x : Source) : Conversion.Operations Log where
  get h i k := get (call m x) h i k (.object i) 2
  callable _ fn := decide (fn = .object 5 ∨ fn = .object 6 ∨ fn = .object 7)
  call h fn self args := do
    guard (self = .object 2 ∧ args = [])
    match fn with
    | .object 5 => return (.normal x.primitive,emit h .primitive)
    | .object 6 => return (.normal self,emit h .inherited)
    | .object 7 => return (.normal (text (ascii "[object Object]")),emit h .inherited)
    | _ => none

def ops (c : Strings.Codec) (sym : SymbolId) (m : Mode) (x : Source) : Strings.Ops Log :=
  ⟨c,convert m x,sym,fun _ _ => none⟩

end JsProof.Objects.Intl.Digits.Operand
