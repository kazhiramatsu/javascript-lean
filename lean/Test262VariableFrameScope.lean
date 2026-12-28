import Test262AsyncNamedScopeCell
import Test262VariableHoistReadback

/-!
FunctionDeclarationInstantiation and identifier resolution for a mutable variable. Each immediately invoked nested function either creates a fresh local var slot or contributes an empty frame. Entering and leaving a function does not roll back a captured write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableFrame
open AsyncNamedScope (Cell Environment get assign)
open GeneratorMeta (unpack repack)
open Values (Text)

abbrev Chain := Environment Objects.Value
abbrev V := Objects.Value

def mutable (v : V) : Option (Cell V) := some ⟨v,true,false⟩

def enter (declares : Bool) (e : Chain) : Chain :=
  (if declares then mutable .undef else none)::e

def update (strict : Bool) (v : V) (e : Chain) : Option Chain := do
  let (.changed,u) ← assign strict v e | none
  pure u

def nested (strict declares : Bool) (v : V) (e : Chain) : Option Chain := do
  let _::t ← update strict v (enter declares e) | none
  pure t

theorem fresh (strict v e) : nested strict true v e = some e := rfl

theorem outward {strict v e t} (ok : update strict v e = some t) :
    nested strict false v e = some t := by
  obtain ⟨⟨a,t⟩,effect,ok⟩ := unpack ok
  cases a <;> cases ok
  unfold nested update
  rw [enter,ite_eq_right Bool.false_ne_true,assign,effect]
  rfl

def level (strict declares : Bool) (first shared hidden : V) (e : Chain) :
    Option (V × Chain) := do
  let u ← update strict first (enter declares e)
  let t ← nested strict false shared u
  let w ← nested strict true hidden t
  let seen ← get w
  let _::after := w | none
  pure (seen,after)

theorem local_level (strict first shared hidden e) :
    level strict true first shared hidden e = some (shared,e) := rfl

theorem captured_level (strict first shared hidden initial tail) :
    level strict false first shared hidden (mutable initial::tail) =
      some (shared,mutable shared::tail) := rfl

structure Round where
  first : Text
  shared : Text
  hidden : Text
  seen : Text
  outside : Text
  deriving Lean.ToExpr

structure Pair where
  initial : Text
  first : Round
  second : Round
  deriving Lean.ToExpr

def stringValue (s : Text) : V := .primitive (.text s)
def runLevel (strict declares : Bool) (g : Round) :=
  level strict declares (stringValue g.first) (stringValue g.shared) (stringValue g.hidden)

def observeLevels (strict : Bool) (p : Pair) : Option (List V × V) := do
  let (x,t) ← runLevel strict true p.first [mutable (stringValue p.initial)]
  let y ← get t
  let (z,w) ← runLevel strict false p.second t
  let q ← get w
  pure ([x,y,z,q],q)

theorem level_trace (strict p) : observeLevels strict p =
    some ([stringValue p.first.shared,stringValue p.initial,stringValue p.second.shared,
           stringValue p.second.shared],stringValue p.second.shared) := rfl

end JsProof.Test262.VariableFrame
