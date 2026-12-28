import Test262WithEvalReference
import ObjectArrayCreate

/-!
Project the global object and the with binding object into slots 0 and 1. Distinct heap identities back the literal objects, dense arrays and constant-returning functions. The command writes to the owner selected before its RHS, including delete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithEval
open Objects
open Values (Text)
open GeneratorMeta (key ascii flag num unpack repack)

inductive Atom where
  | undef | text (s : Text) | number (n : Nat) | boolean (b : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Atom.value : Atom → Objects.Value
  | .undef => .undef
  | .text s => .primitive (.text s)
  | .number n => num n
  | .boolean b => flag b

inductive Item where
  | atom (a : Atom)
  | record (name : String) (v : Text)
  | triple (a b c : Nat)
  | constant (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Update where
  | set (rhs : Item)
  | remove
  deriving Repr, DecidableEq, Lean.ToExpr

def Update.deleting : Update → Bool
  | .set _ => false
  | .remove => true

abbrev Code := List (Nat × Nat)
abbrev Store := Heap Code

def functionObject : Object := { properties := GeneratorMeta.metadata "p1" 0 }

def Item.value (id : Nat) : Item → Objects.Value
  | .atom a => a.value
  | _ => .object id

def Item.node : Item → Object
  | .atom _ => {}
  | .record label value => { properties := [(key label,.fresh (.primitive (.text value)))] }
  | .triple a b c => Arrays.build none 3 [some (num a),some (num b),some (num c)]
  | .constant _ => functionObject

def Item.code (id : Nat) : Item → Code
  | .constant n => [(id,n)]
  | _ => []

def allocate (i : Item) (s : Store) : Objects.Value × Store :=
  match i with
  | .atom a => (a.value,s)
  | _ =>
    let (id,t) := s.allocate i.node
    (.object id,{t with extra := i.code id ++ t.extra})

theorem allocated (i : Item) (s : Store) :
    (allocate i s).1 = i.value s.nodes.length ∧
    (allocate i s).2.extra = i.code s.nodes.length ++ s.extra := by
  cases i <;> exact ⟨rfl,rfl⟩

def holder (old : Objects.Value) (deleting : Bool) : Object :=
  { properties := (key "p1",.fresh old) ::
      (if deleting then [(key "del",.fresh (flag false))] else []) }

def global (outside : Atom) (caught : Bool) : Object :=
  { properties := [(key "myObj",.data (.object 1) true true false)] ++
      (if caught then [(key "x",.data .undef true true false)] else []) ++
      [(key "p1",.fresh outside.value)] }

def initial (outside : Atom) (old : Item) (deleting caught : Bool) : Store :=
  let g := global outside caught
  let (v,t) := allocate old ⟨[g,{}],[]⟩
  t.setNode 1 (holder v deleting)

theorem initial_objects (outside old removing caught) :
    (initial outside old removing caught).node 0 = some (global outside caught) ∧
    (initial outside old removing caught).node 1 = some (holder (old.value 2) removing) := by
  cases old <;> exact ⟨rfl,rfl⟩

def scope (x : String) := context Code x

def enter (h : Store) : Option Store := do
  let (.object 1,t) ← fetch (scope "myObj") [globalScope] globalScope h | none
  pure t

def removeProperty : RHS Code := fun h => do
  let t ← claim (scope "p1") [environment,globalScope] environment h
  let (.normal deleted,u) ← Test262.Properties.delete t 1 (key "p1") | none
  pure (flag deleted,u)

def Update.name : Update → String
  | .set _ => "p1"
  | .remove => "del"

def Update.rhs : Update → RHS Code
  | .set i => fun h => some (allocate i h)
  | .remove => removeProperty

def execute (op : Update) (h : Store) : Option (Objects.Value × Store) := do
  let t ← enter h
  assign (scope op.name) [environment,globalScope] environment op.rhs t

def Executed (op : Update) (h : Store) (v : Objects.Value) (u : Store) :=
  ∃ t, fetch (scope "myObj") [globalScope] globalScope h = some (.object 1,t) ∧
    Assigned (scope op.name) [environment,globalScope] environment op.rhs t v u

theorem execute_iff {op h v u} : execute op h = some (v,u) ↔ Executed op h v u := by
  constructor
  · intro ok
    obtain ⟨t,entered,ran⟩ := unpack ok
    obtain ⟨⟨obj,g⟩,found,entered⟩ := unpack entered
    cases obj with
    | object i =>
      cases i with
      | zero => cases entered
      | succ j =>
        cases j with
        | zero => cases entered;exact ⟨_,found,assign_iff.mp ran⟩
        | succ => cases entered
    | _ => cases entered
  · rintro ⟨_,read,ran⟩
    exact repack (repack read rfl) (assign_iff.mpr ran)

end JsProof.Test262.WithEval
