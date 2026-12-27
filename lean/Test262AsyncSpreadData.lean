import Test262AsyncGeneratorForm
import Test262AsyncEdgeComplete

/-!
Only dense arrays and own enumerable data properties are observable. Identity zero belongs to arr, identity one is the fresh spread receiver. The input literals use two through four. Iterator result wrappers use a disjoint range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
open Values (Datum)

abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll

inductive Key where
  | x | y
  deriving Lean.ToExpr, DecidableEq, Repr

structure Field where
  key : Key
  value : Datum
  deriving Lean.ToExpr, DecidableEq, Repr

structure Fields where
  x : Option Datum := none
  y : Option Datum := none
  order : List Key := []
  deriving Repr, DecidableEq

inductive Content where
  | array (items : List Datum)
  | record (properties : Fields)
  deriving Repr, DecidableEq

inductive Item where
  | scalar (value : Datum)
  | reference (id : Nat) (content : Content)
  deriving Repr, DecidableEq

def Item.value : Item → Async.Value
  | .scalar v => .scalar v
  | .reference id _ => .object id

def undef := Item.scalar .undef

inductive Part where
  | spread (nested : Nat)
  | put (field : Field)
  deriving Repr

structure Literal where
  base : Content
  parts : List Part

inductive Frame where
  | suspended (built : Content) (deeper : Nat) (rest : List Part)
  | yielded
  deriving Repr

structure Pause where
  frame : Frame
  value : Item
  deriving Repr

inductive Scene where
  | single (arr : List Datum)
  | multiple (arr supplied : List Datum)
  | record (middle initial skipped final : Field)
  deriving Lean.ToExpr, DecidableEq, Repr

def Scene.literal : Scene → Literal
  | .single .. => ⟨.array [],[.spread 0]⟩
  | .multiple .. => ⟨.array [],[.spread 1]⟩
  | .record field .. => ⟨.record {},[.spread 0,.put field,.spread 1]⟩

def Scene.arr : Scene → Option (List Datum)
  | .single xs | .multiple xs _ => some xs
  | .record .. => none

def Scene.bridge : Scene → Bool
  | .multiple .. => true
  | _ => false

inductive Test where
  | distinct
  | array
  | compare
  | length (n : Nat)
  | atIndex (i : Nat) (expected : Datum)
  | own (key : Key) (expected : Datum)
  | keys (n : Nat)
  | done (flag : Bool)
  deriving Lean.ToExpr, DecidableEq, Repr

structure Program where
  form : AsyncDelegate.Form
  scene : Scene
  tests : List Test
  count : Nat
  deriving Lean.ToExpr

end JsProof.Test262.AsyncSpread
