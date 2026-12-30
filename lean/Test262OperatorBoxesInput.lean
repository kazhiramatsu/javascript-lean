import Test262OperatorBoxesArray

/-!
The non-standard method name is installed as a regular property. Only subsequent ordinary lookup determines which of the three candidate methods runs. Each named literal is bound before the expression reads it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxes
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key flag str num)
open BinaryScript (State World record Step Closure Delivery)
open GeneratorMeta (ascii)

inductive Constructor where
  | number | boolean
  deriving Repr, Lean.ToExpr

def Constructor.kind : Constructor → BinaryScript.Builtin
  | .number => .number
  | .boolean => .boolean

def functionField (k : Key) (d : Delivery) : Key × BinaryScript.FieldValue :=
  (k,.method ⟨false,d,none,none⟩)

structure Methods where
  upper : Bool
  unused : Delivery
  text : Option Delivery
  value : Option Delivery
  deriving Repr, Lean.ToExpr

def Methods.fields (m : Methods) : BinaryScript.Fields :=
  [functionField (key (if m.upper then "ToNumber" else "toNumber")) m.unused] ++
    (match m.text with
      | some d => [functionField Conversion.toStringKey d]
      | none => []) ++
    (match m.value with
      | some d => [functionField Conversion.valueOfKey d]
      | none => [])

inductive Input where
  | wrapper (kind : Constructor) (arg : Option V)
  | array (args : List V)
  | localObject (name : String) (methods : Methods)
  deriving Repr, Lean.ToExpr

def normal : Step → Option (V × World)
  | some (.ok v,h) => some (v,h)
  | _ => none

theorem normal_iff {s : Step} {v t} :
    normal s = some (v,t) ↔ s = some (.ok v,t) := by
  cases s with
  | none => exact ⟨nofun,nofun⟩
  | some out =>
    obtain ⟨x,h⟩ := out
    cases x with
    | error => exact ⟨nofun,nofun⟩
    | ok => constructor <;> intro e <;> cases e <;> rfl

def init (h : World) : Input → Option (V × World)
  | .wrapper k x => normal (BinaryScript.invoke true k.kind x h)
  | .array xs => makeArray h xs
  | .localObject name m => do
    let (value,t) ← normal (BinaryScript.literal h m.fields)
    let after := BinaryScript.put t name value
    pure (← BinaryScript.lookup after name,after)

def empty : Object := { prototype := some ObjectBox.Brand.ordinary.prototype }

inductive Introduced (h : World) : Input → V → World → Prop where
  | wrapper {k : Constructor} : BinaryScript.invoke true k.kind x h = some (.ok v,t) →
      Introduced h (.wrapper k x) v t
  | array : Distributed h xs v t → Introduced h (.array xs) v t
  | declared {m : Methods} :
      BinaryScript.Initialized h.nodes.length m.fields (h.allocate empty).2 t →
      BinaryScript.lookup (BinaryScript.put t name (.object h.nodes.length)) name =
        some (.object h.nodes.length) →
      Introduced h (.localObject name m) (.object h.nodes.length)
        (BinaryScript.put t name (.object h.nodes.length))

theorem init_iff {h a v t} : init h a = some (v,t) ↔ Introduced h a v t := by
  constructor
  · intro ok
    cases a with
    | wrapper => exact .wrapper (normal_iff.mp ok)
    | array => exact .array (made_iff.mp ok)
    | localObject name m =>
      rw [init] at ok
      obtain ⟨⟨x,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
      have init := normal_iff.mp made
      change BinaryScript.fill h.nodes.length m.fields (h.allocate empty).2 = some (.ok x,u) at init
      obtain ⟨rfl,steps⟩ := BinaryScript.initialized_iff.mp init
      dsimp only at rest
      rw [BinaryScript.reads_back] at rest
      cases rest
      exact .declared steps (BinaryScript.reads_back ..)
  · intro pr
    cases pr with
    | wrapper hit => exact normal_iff.mpr hit
    | array hit => exact made_iff.mpr hit
    | declared hit seen =>
      rw [init]
      have built := normal_iff.mpr hit.run
      refine Assign.bind_some_iff.mpr ⟨_,built,?_⟩
      exact Assign.bind_some_iff.mpr ⟨_,seen,rfl⟩

end JsProof.Test262.OperatorBoxes
