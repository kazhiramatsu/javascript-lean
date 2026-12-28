import Test262FunctionReturnWorld
import Test262ArraySyntax

/-!
Receiver writes and global var writes are distinct. Extra indexed arguments have no alias to the first two formals. Decimal literal conversion uses the binary64 rounding proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)

namespace Globals

open FunctionNew
open ArrayScripts (tenths)

def initialBindings : Object :=
  {properties := ["color","bottom","left"].map (fun n => (key n,.data .undef true true false))}

def realm := setup "__FACTORY" 2 {globals := initialBindings}

def store (h : World) (name : String) (x : V) : Option World := do
  let k := key name
  let d ← h.extra.globals.replacement k x
  pure {h with extra := {h.extra with globals := h.extra.globals.put k d}}

def inspect (h : World) (name : String) := h.extra.globals.own (key name)

def body (strict : Bool) (volume color a b c d : V) : Base.Body State := fun i h => do
  let f := enter strict ["arg1","arg2"] [a,b,c,d]
  let h ← putAt h i "volume" volume
  let h ← store h "color" color
  let h ← putAt h i "id" (← f.get "arg1")
  let h ← store h "bottom" (← f.get "arg2")
  let h ← putAt h i "top" (f.argument 2)
  let h ← store h "left" (f.argument 3)
  pure (.normal .undef,h)

def changed (volume color a b c d : V) : World :=
  let h := dataAt (dataAt (dataAt (initial realm) 6 "volume" volume true)
    6 "id" a true) 6 "top" c true
  let g := ((initialBindings.put (key "color") (.data color true true false)).put
    (key "bottom") (.data b true true false)).put (key "left") (.data d true true false)
  {h with extra := {h.extra with globals := g}}

def readings (h : World) (i : ObjectId) : Option (List V) := do
  pure [← readAt h i "color",← readAt h i "volume",← readAt h i "bottom",
        ← readAt h i "id",← readAt h i "left",← readAt h i "top"]

theorem separate (strict volume color a b c d) :
    let h := changed volume color a b c d
    Base.Constructed reject (body strict volume color a b c d) 0 5 1 realm (.normal (.object 6),h) ∧
    readings h 6 = some [.undef,volume,.undef,a,.undef,c] ∧
    inspect h "color" = some (.data color true true false) ∧
    inspect h "bottom" = some (.data b true true false) ∧
    inspect h "left" = some (.data d true true false) := by
  cases strict <;> exact ⟨Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl⟩

/-- The parser supplies one digit after the decimal point. The decimal
model rounds the full ratio, including non-integral binary64 inputs. -/
structure Tenth where
  whole : Nat
  digit : Nat
  deriving Lean.ToExpr

def Tenth.number (t : Tenth) := tenths false t.whole t.digit
def Tenth.value (t : Tenth) : V := .primitive (.number t.number)

theorem Tenth.exact (t : Tenth) :
    Decimal.Rounded false (t.whole*10+t.digit) 10 t.number :=
  ArrayScripts.tenths_rounded false t.whole t.digit

structure Input where
  volume : Nat
  color : Text
  id : Nat
  bottom : Tenth
  top : Tenth
  left : Tenth
  deriving Lean.ToExpr

def Input.fields (t : Input) (strict : Bool) :=
  body strict (num t.volume) (.primitive (.text t.color)) (num t.id)
    t.bottom.value t.top.value t.left.value

def Input.outputs (t : Input) : List V :=
  [.undef,num t.volume,.undef,num t.id,.undef,t.top.value]

def observe (strict : Bool) (t : Input) : Option (List V) := do
  let (.normal (.object i),h) ← create realm (t.fields strict) | none
  readings h i

theorem result (strict t) : observe strict t = some t.outputs := by
  cases strict <;> rfl

end Globals

end JsProof.Test262.FunctionReturn
