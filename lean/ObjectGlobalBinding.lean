import ObjectPrototypeAPI
import ObjectRules

/-!
ECMA-262 §§9.1.1.4.16, 9.1.1.5, 16.1.7 and 16.2.1.7.3.
Fresh top-level declarations in a Script or an independent source text
module. The global object is ordinary. The local chain contains the most
recent versions of this program's bindings, including uninitialized ones.
An absent or unsupported transition is not a successful completion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.TopLevel

inductive Goal where
  | script (strict : Bool)
  | module
  deriving Repr, DecidableEq, Lean.ToExpr

def Goal.thisValue (globalId : ObjectId) : Goal → Value
  | .script _ => .object globalId
  | .module => .undef

inductive Kind where
  | variable
  | mutable
  | constant
  deriving Repr, DecidableEq, Lean.ToExpr

structure Cell where
  value : Option Value
  writable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.initial : Kind → Cell
  | .variable => ⟨some .undef,true⟩
  | .mutable => ⟨none,true⟩
  | .constant => ⟨none,false⟩

abbrev Versions := List (Key × Cell)

def find (key : Key) : Versions → Option Cell
  | [] => none
  | (k,c)::tail => if k = key then some c else find key tail

structure Env where
  target : Object
  locals : Versions := []
  deriving Repr, DecidableEq, Lean.ToExpr

def varProperty (value : Value) : Descriptor := .data value true true false

def Env.push (env : Env) (key : Key) (cell : Cell) : Env :=
  { env with locals := (key, cell) :: env.locals }

-- A lexical binding, including a module var, takes precedence over all
-- object properties. A Script var needs a new *own* global property even
-- if the prototype has an accessor of the same name. Existing properties
-- and duplicate declarations are outside this fresh-binding fragment.
def Env.declare (env : Env) (goal : Goal) (key : Key) (kind : Kind) : Option Env :=
  if (find key env.locals).isSome then none
  else match goal, kind with
  | .script _, .variable =>
    if (env.target.own key).isNone && env.target.extensible then
      some { env with target := env.target.put key (varProperty .undef) }
    else none
  | _, _ => some (env.push key kind.initial)

def Env.read (env : Env) (goal : Goal) (key : Key) : Option Value :=
  match find key env.locals with
  | some c => c.value
  | none =>
    match goal, env.target.own key with
    | .script _, some (.data v true true false) => some v
    | _, _ => none

def Env.initialize (env : Env) (key : Key) (v : Value) : Option Env := do
  let some ⟨none,w⟩ := find key env.locals | none
  return env.push key ⟨some v,w⟩

def Env.assign (env : Env) (goal : Goal) (key : Key) (v : Value) : Option Env :=
  match find key env.locals with
  | some ⟨some _,true⟩ => some (env.push key ⟨some v,true⟩)
  | none =>
    match goal, env.target.own key with
    | .script _, some (.data _ true true false) =>
      some { env with target := env.target.put key (varProperty v) }
    | _, _ => none
  | _ => none

theorem find_head (xs : Versions) (k : Key) (c : Cell) :
    find k ((k,c)::xs) = some c := by
  rw [find,ite_eq_left rfl]

theorem find_other (xs : Versions) {k q : Key} (ne : k ≠ q) (c : Cell) :
    find q ((k,c)::xs) = find q xs := by
  rw [find,ite_eq_right ne]

theorem read_head (env : Env) (goal : Goal) (k : Key) (c : Cell) :
    (env.push k c).read goal k = c.value := by
  simp only [Env.read,Env.push,find_head]

theorem read_other (env : Env) (goal : Goal) {k q : Key} (ne : k ≠ q) (c : Cell) :
    (env.push k c).read goal q = env.read goal q := by
  simp only [Env.read,Env.push,find_other _ ne]

theorem initialize_head (env : Env) (key : Key) (v : Value) (w : Bool) :
    (env.push key ⟨none,w⟩).initialize key v =
      some ((env.push key ⟨none,w⟩).push key ⟨some v,w⟩) := by
  simp only [Env.initialize,Env.push,find_head]
  rfl

theorem assign_head (env : Env) (key : Key) (goal : Goal) (old v : Value) :
    (env.push key ⟨some old,true⟩).assign goal key v =
      some ((env.push key ⟨some old,true⟩).push key ⟨some v,true⟩) := by
  simp only [Env.assign,Env.push,find_head]

theorem immutable (env : Env) (key : Key) (goal : Goal) (old v : Value) :
    (env.push key ⟨some old,false⟩).assign goal key v = none := by
  simp only [Env.assign,Env.push,find_head]

theorem uninitialized (env : Env) (key : Key) (goal : Goal) (w : Bool) (v : Value) :
    (env.push key ⟨none,w⟩).read goal key = none ∧
    (env.push key ⟨none,w⟩).assign goal key v = none := by
  exact ⟨read_head ..,by simp only [Env.assign,Env.push,find_head]⟩

end JsProof.Objects.TopLevel
