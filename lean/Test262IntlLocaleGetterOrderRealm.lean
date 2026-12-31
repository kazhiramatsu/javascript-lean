import ObjectIntlCanonicalList
import ObjectIntlLocaleGetterOrder
import Test262IntlConstructionRealm
import Test262SymbolIdentity
import Test262Reflexivity

/-!
Observable state for handleGet and each freshly returned method. The log is the dense list of strings appended to the private order array. The callback verifies the exact receiver, active function and arguments. The declaration order of the getters is separate from the read schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleGetterOrder
open Values Objects


open Intl.LocaleGetterOrder (Slot order)
open Intl.Options (ascii field)
open IntlConstruction (proto ctor)
open Conversion (toStringKey)
abbrev V := Objects.Value

def declarations : List Slot := [.field .calendar,.field .casing,.field .collation,
  .field .cycle,.field .language,.field .numbering,.numeric,.field .region,.field .script,.field .variants]

def answer : Slot → String
  | .field .calendar => "gregory"
  | .field .casing => "upper"
  | .field .collation => "zhuyin"
  | .field .cycle => "h24"
  | .field .language => "de"
  | .field .numbering => "latn"
  | .field .region => "DE"
  | .field .script => "Latn"
  | .field .variants => "fonipa-1996"
  | _ => ""

structure Closure where
  which : Slot
  fn : ObjectId
  wrapper : ObjectId
  deriving Repr, DecidableEq

structure State where
  entries : List Text := []
  active : Option Closure := none
  deriving Repr, DecidableEq

abbrev Memory := Heap State
def tag := 11
def bag := 12
def tagMethod := 13
def startGetters := 14
def defaults : Object := { prototype:=some 0 }

def fields (ks : List Slot) (n : Nat) : List (Key × Descriptor) :=
  match ks with
  | [] => []
  | x::xs => (field x.name,.accessor (some n) none true true) :: fields xs (n+1)

def withMethod (fn : ObjectId) := defaults.put toStringKey (.fresh (.object fn))
def literal : Object := {defaults with properties:=fields declarations startGetters}

def initial : Memory :=
  ⟨(IntlConstruction.initial .locale).nodes ++ ([withMethod tagMethod,literal,{}] : List Object) ++
    List.replicate declarations.length ({} : Object),{}⟩

def props : ConstructorRealm.Ops State := ⟨fun _ _ _ h => (.typeError,h),fun _ => none,2⟩
def fallback : ConstructorRealm.Default := fun _ => proto
def allocated := (initial.allocate (ConstructorRealm.instanceObject proto)).2

def record (h : Memory) (s : String) (active : Option Closure := none) : Memory :=
  { h with extra := ⟨h.extra.entries ++ [ascii s],active⟩ }

def handle (k : Slot) (h : Memory) : Outcome State V :=
  let read := "get " ++ k.name
  match k with
  | .numeric => (.normal (.primitive (.flag false)),record h read)
  | .field _ =>
    let (f,t) := h.allocate {}
    let (i,u) := t.allocate (withMethod f)
    (.normal (.object i),record u read (some ⟨k,f,i⟩))

def select : List Slot → Nat → Option Slot
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => select xs n

def getter : Calls State := fun fn self args h =>
  if startGetters ≤ fn ∧ self = .object bag ∧ args = [] ∧ h.extra.active = none then
    match select declarations (fn-startGetters) with
    | some k => handle k h
    | none => (.typeError,h)
  else (.typeError,h)

def methodCall (h : Memory) (fn self : V) (args : List V) : Option (Outcome State V) := do
  guard (args = [])
  match h.extra.active with
  | none =>
    guard (fn = .object tagMethod ∧ self = .object tag)
    return (.normal (.primitive (.text (ascii "en"))),record h "tag toString")
  | some a =>
    guard (fn = .object a.fn ∧ self = .object a.wrapper)
    return (.normal (.primitive (.text (ascii (answer a.which)))),record h ("toString " ++ a.which.name))

def convert : Conversion.Operations State where
  get h i k := Objects.get getter h i k (.object i) 2
  callable h fn := match h.extra.active with
    | none => decide (fn = .object tagMethod)
    | some a => decide (fn = .object a.fn)
  call := methodCall

def strings : Strings.Ops State :=
  ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,convert,Symbols.Constant.toPrimitive.id,
    fun _ _ => none⟩

def start := record allocated "tag toString"

theorem begins (A : Type) (k : Intl.LocaleConvert.Next State A) :
    Intl.LocaleConvert.construct props fallback ctor strings (fun _ => none)
    tag [.object bag] initial k = k initial.nodes.length (ascii "en") [.object bag] start :=
  Intl.LocaleConvert.success (t:=allocated) (by kernel_rfl) rfl (by kernel_rfl) _ _

theorem tag_is_valid : Intl.Canonical.collect [] [ascii "en"] = some [ascii "en"] := by
  kernel_rfl

theorem records_get (k : Slot) (h : Memory) :
    (handle k h).2.extra.entries = h.extra.entries ++ [ascii ("get " ++ k.name)] := by
  cases k <;> rfl

end JsProof.Test262.IntlLocaleGetterOrder
