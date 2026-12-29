import Test262ReferenceFieldsState

/-!
The complete statement list controls hoisting, object allocation, prototype reads, writes and checks. An ordinary function's single parameter receives the original object identity. A declaration leaves the previous StatementList value in place.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceFields
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)

inductive Definition where
  | empty | age
  deriving Lean.ToExpr, DecidableEq

inductive Root where
  | name (x : String) | proto
  deriving Lean.ToExpr, DecidableEq

inductive Init where
  | object (fields : List (Label × V))
  | alias (x : String)
  | plain | instance
  deriving Lean.ToExpr, DecidableEq

inductive Check where
  | member (x : String) (k : Label) (expected : V) (same : Bool)
  | typeName (x : String) (tag : Text)
  deriving Lean.ToExpr, DecidableEq

inductive Command where
  | functionDecl (d : Definition)
  | variableDecl (x : String) (rhs : Init)
  | member (base : Root) (k : Label) (v : V)
  | test (check : Check)
  | call (arg : String)
  deriving Lean.ToExpr, DecidableEq

abbrev Program := List Command

def functions : Program → List Definition
  | [] => []
  | .functionDecl d::rest => d::functions rest
  | _::rest => functions rest

def declarations : Program → List String
  | [] => []
  | .variableDecl x _::rest => x::declarations rest
  | _::rest => declarations rest

def initial (p : Program) : Option World := do
  let h ← match functions p with
    | [] => some (start [])
    | [.empty] => some (ReferenceVoid.install (start []) "FooObj" 0)
    | [.age] => some (ReferenceVoid.install (start []) "populateAge" 1)
    | _ => none
  let g ← h.node 0
  pure (h.setNode 0 (VariableHoist.populate false g ((declarations p).map key)))

def literal : Object → List (Label × V) → Object
  | o,[] => o
  | o,(k,v)::xs => literal (o.put k.key (.fresh v)) xs

def Init.right (strict : Bool) : Init → Objects.Assignment.Env.Right Unit
  | .object fields => fun h _ =>
    let (i,t) := h.allocate (literal ordinary fields)
    some (.normal (.object i),t)
  | .alias x => ReferenceDelete.fetch strict x
  | .plain => ReferenceDelete.construct
  | .instance => construct strict

def location (strict : Bool) (h : World) : Root → Option (ObjectId × World)
  | .name x => do
    let (.object i,t) ← read x strict h | none
    pure (i,t)
  | .proto => do
    let (.object 5,t) ← read "FooObj" strict h | none
    let (.object i,u) ← get t 5 (key "prototype") | none
    pure (i,u)

def view (strict : Bool) (h : World) (x : String) (k : Label) : Option (V × World) := do
  let (i,t) ← location strict h (.name x)
  get t i k.key

def classify (strict : Bool) (h : World) (x : String) : Option (Text × World) := do
  let (i,t) ← location strict h (.name x)
  let o ← t.node i
  guard (o.prototype = some 1)
  pure (ascii "object",t)

def call (strict : Bool) (h : World) (arg : String) : Option World := do
  let (.object 5,t) ← read "populateAge" strict h | none
  let (v,u) ← read arg strict t
  let frame := FunctionReturn.enter strict ["person"] [v]
  let .object i ← frame.get "person" | none
  write u i (key "age") (num 50)

def passes (strict : Bool) (h : World) : Check → Option World
  | .member x k expected same => do
    let (v,t) ← view strict h x k
    guard (if same then Properties.same v expected else GeneratorMeta.strict v expected)
    pure t
  | .typeName x tag => do
    let (actual,t) ← classify strict h x
    guard (actual = tag)
    pure t

abbrev State := Option V × World

def step (strict : Bool) (s : State) : Command → Option State
  | .functionDecl _ => some s
  | .variableDecl x rhs => do
    pure (s.1,← put x (rhs.right strict) s.2 strict)
  | .member base k v => do
    let (i,t) ← location strict s.2 base
    pure (some v,← write t i k.key v)
  | .test check => do pure (some .undef,← passes strict s.2 check)
  | .call x => do pure (some .undef,← call strict s.2 x)

def steps (strict : Bool) : Program → State → Option State
  | [],s => some s
  | c::cs,s => do steps strict cs (← step strict s c)

def run (strict : Bool) (p : Program) : Option (V × World) := do
  let h ← initial p
  let (slot,t) ← steps strict p (StaticArrow.directive strict,h)
  pure (slot.getD .undef,t)

def check (p : Program) := (run false p).isSome && (run true p).isSome

end JsProof.Test262.ReferenceFields
