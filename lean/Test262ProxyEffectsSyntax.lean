import Test262ProxyOriginRead
import Test262ProxyOriginSetup
import Test262WriteSyntax
import ObjectToDescriptor

/-!
Direct Proxy operations with observable writes before validation. Trap return,
internal completion and the outer syntactic operation are separate stages.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProxyOrigin.Tokens
def lexAll := ProxyOrigin.lexAll
abbrev Modes := Destructuring.Write.Modes
abbrev Fields := Properties.Fields
abbrev Target := ProxyOrigin.Target
abbrev Change := ProxyOrigin.Change
abbrev Method := ProxyOrigin.Method

inductive Register where
  | unused
  | counter (x : String)
  | symbol (x : String)
  | flag (x : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def Register.binding : Register → Option String
  | .unused => none
  | .counter x | .symbol x | .flag x => some x

inductive Before where
  | quiet
  | mark
  | defineCount (fields : Fields)
  | preventCount
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Reply where
  | scalar (v : V)
  | keys (values : List V)
  | descriptor (d : Fields)
  | localOwn (target : Target) (changes : List Change) (fixedKey : Option Key)
  | currentOwn
  | extensible (asNumber : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Trap where
  method : Method
  before : Before
  reply : Reply
  deriving Repr, DecidableEq, Lean.ToExpr

structure Plan where
  register : Register
  target : Target
  binding : Option String
  initial : List Change
  other : Option String
  trap : Trap
  proxy : String
  declarations : List (Option String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operation where
  | get (k : Key)
  | set (k : Key) (v : V) (reflect : Bool)
  | erase (k : Key) (reflect : Bool)
  | has (k : Key)
  | define (k : Key) (d : Fields)
  | own (k : Key)
  | keys (enumerable : Bool)
  | extensible
  | prevent
  deriving Repr, DecidableEq, Lean.ToExpr

def Operation.method : Operation → Method
  | .get _ => .get
  | .set .. => .set
  | .erase .. => .deleteProperty
  | .has _ => .has
  | .define .. => .defineProperty
  | .own _ => .getOwnPropertyDescriptor
  | .keys _ => .ownKeys
  | .extensible => .isExtensible
  | .prevent => .preventExtensions

def Operation.key? : Operation → Option Key
  | .get k | .set k .. | .erase k _ | .has k | .define k _ | .own k => some k
  | _ => none

inductive Field where
  | named (name : String)
  | index (i : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expr where
  | invoke (op : Operation)
  | tracked
  | member (slot : String) (field : Field)
  | ownTarget (k : Key)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expect where
  | same (value : V)
  | truth
  | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Command where
  | update (changes : List Change)
  | preventOther
  | save (name : String) (op : Operation)
  | observe (expr : Expr) (test : Expect)
  deriving Repr, DecidableEq, Lean.ToExpr

def Command.observes : Command → Bool
  | .observe .. => true
  | _ => false

structure Program where
  plan : Plan
  commands : List Command
  deriving Repr, DecidableEq, Lean.ToExpr
end JsProof.Test262.ProxyEffects
