import Test262ResourceTargetRealm
import Test262ResourceTurnRead

/-! A restricted resource Script. Bodies have no free host hooks. They can capture mutable variables, write to their receiver or argument, append observed identities, and throw fresh or captured errors. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := ResourceStack.lexAll

inductive Atom where
  | variableRef (name : String)
  | self | parameter
  | literal (v : V)
  deriving Repr, Lean.ToExpr

inductive Body where
  | result (v : V)
  | mark (field : Option Atom)
  | increment (name : String)
  | push (item : Atom) (second : Option String)
  | fail (error : Option String)
  deriving Repr, Lean.ToExpr

structure Code where
  async : Bool
  body : Body
  deriving Repr, Lean.ToExpr

inductive Access where
  | none | count | log (label : Values.Text)
  deriving Repr, Lean.ToExpr

structure Getter where
  access : Access
  result : Option Code
  deriving Repr, Lean.ToExpr

inductive Hook where
  | method (which : Family) (code : Code)
  | getter (which : Family) (get : Getter)
  deriving Repr, Lean.ToExpr

structure Literal where
  field : Option (String × V)
  hooks : List Hook
  deriving Repr, Lean.ToExpr

inductive ValueExpr where
  | literal (v : V)
  | name (s : String)
  | fresh (r : Literal)
  | closure (c : Code)
  deriving Repr, Lean.ToExpr

inductive Source where
  | constant (v : V)
  | read (name : String) (keys : List Key)
  deriving Repr, Lean.ToExpr

inductive Decl where
  | stack (k : Family)
  | array | exception | snapshot
  | init (x : ValueExpr)
  | cell (s : Source)
  | move (fromName : String)
  deriving Repr, Lean.ToExpr

inductive Op where
  | variableDef (x : String) (value : Decl)
  | functionDef (x : String) (f : Code)
  | errorClass
  | add (stack : String) (member : String) (args : List ValueExpr)
  | move (x : String)
  | close (x : String) (expectUndefined : Bool)
  | both
  | expectError
  | suppressed (outer middle inner : String)
  | same (left right : Source)
  | compare (deep : Bool) (name : String) (expected : List Source)
  deriving Repr, Lean.ToExpr

def Op.names : Op → List String
  | .variableDef x _ | .functionDef x _ => [x]
  | .both => ["p1","p2"]
  | _ => []

def Op.deep : Op → Bool
  | .compare d .. => d
  | _ => false

def Op.observation : Op → Bool
  | .same .. | .compare .. | .expectError | .suppressed .. | .close _ true => true
  | _ => false

structure Program where
  family : Family
  awaited : Bool
  ops : List Op
  deriving Repr, Lean.ToExpr

def Program.names (p : Program) := p.ops.flatMap Op.names

def Program.deep (p : Program) : Bool := p.ops.any Op.deep

def Program.valid (p : Program) : Bool :=
  (!p.awaited || p.family == .async) &&
    (p.ops.any Op.observation) && (p.ops.any (fun op => match op with
      | .variableDef _ (.stack _) => true | _ => false)) &&
    p.ops.all (fun op => match op with
      | .variableDef _ (.stack f) => f == p.family
      | .errorClass => !p.deep
      | .expectError | .suppressed .. => !p.deep && ((p.family == .async) == p.awaited)
      | .close .. => (p.family == .async) == p.awaited
      | .both => p.awaited
      | _ => true) &&
    decide p.names.Nodup

namespace Parse
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def names := ["stack","stack1","stack2","disposed","resource","order","resource1","resource2",
  "resource3","resource4","dispose1","dispose2","dispose3","dispose4","dispose5","dispose6",
  "wasDisposed","isDisposed","countAfterUse","countAfterDispose","deferCount","adoptCount",
  "useCount","error1","error2","error3"]

def name : Reader String := fun ts => do
  let (n,t) ← word ts
  guard (names.contains n)
  return (n,t)

def constant : Reader V
  | ⟨.number n,_⟩ :: t => do guard (n < 256); return (num n,t)
  | ⟨.word "true",_⟩ :: t => some (flag true,t)
  | ⟨.word "false",_⟩ :: t => some (flag false,t)
  | ⟨.word "undefined",_⟩ :: t => some (.undef,t)
  | ⟨.str s,_⟩ :: t => some (.primitive (.text s),t)
  | _ => none

def finish (ts : Tokens) : Option Tokens :=
  take [.semi,.rc] ts <|> take [.rc] ts

def asyncPrefix (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "async"] ts then
    ProxyOrigin.Read.sameLine t
    return (true,t)
  return (false,ts)

end Parse

end JsProof.Test262.ResourceEffect
