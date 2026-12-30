import Test262SmStrictArraySetup

/-!
Method references preserve a direct array receiver or the first argument to Function.prototype.call. A semicolon separates the var declaration from the next expression. An optional result array cannot reach its second element after an abrupt method call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictArray
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

inductive Method where
  | sort | splice | unshift | pop | reverse | shift
  deriving Repr,Lean.ToExpr,DecidableEq

def Method.name : Method → String
  | .sort => "sort"
  | .splice => "splice"
  | .unshift => "unshift"
  | .pop => "pop"
  | .reverse => "reverse"
  | .shift => "shift"

def readMethod : String → Option Method
  | "sort" => some .sort
  | "splice" => some .splice
  | "unshift" => some .unshift
  | "pop" => some .pop
  | "reverse" => some .reverse
  | "shift" => some .shift
  | _ => none

theorem methodRoundTrip (m : Method) : readMethod m.name = some m := by cases m <;> rfl

structure Invocation where
  strict : Bool
  seed : Seed
  method : Method
  args : List Nat
  packet : Bool
  deriving Repr, Lean.ToExpr

def arguments (m : Method) (t : Tokens) : Option (List Nat × Tokens) :=
  match m,t with
  | .splice,⟨.number 0,_⟩::⟨.comma,_⟩::⟨.number 1,_⟩::⟨.rp,_⟩::t => some ([0,1],t)
  | .unshift,⟨.number x,_⟩::⟨.rp,_⟩::t => some ([x],t)
  | .unshift,⟨.number x,_⟩::⟨.comma,_⟩::⟨.number y,_⟩::⟨.rp,_⟩::t => some ([x,y],t)
  | .pop,⟨.rp,_⟩::t | .shift,⟨.rp,_⟩::t | .sort,⟨.rp,_⟩::t
  | .reverse,⟨.rp,_⟩::t => some ([],t)
  | _,_ => none

def more (m : Method) : Bool :=
  match m with | .splice | .unshift => true | _ => false

def callee (array : Bool) (id : Lexeme) (t : Tokens) :
    Option (Method × List Nat × Tokens) := do
  let holder := if array then [id,.dot] else [.word "Array",.dot,.word "prototype",.dot]
  let ⟨.word name,_⟩::t ← take holder t | none
  let method ← readMethod name
  let start := if array then [Lexeme.lp]
    else [.dot,.word "call",.lp,id] ++ (if more method then [.comma] else [])
  let (args,t) ← arguments method (← take start t)
  pure (method,args,t)

def shape (e : Env) : SmStrictSyntax.Shape Invocation := fun strict ts => do
  let ⟨.word id,_⟩::⟨.eq,_⟩::⟨.word name,_⟩::t ← take [.word "var"] ts | none
  let s ← lookup name e
  guard (id == (if s.array then "a" else "o"))
  let t ← take [.lp,.rp,.semi] t
  let (packet,t) := match t with
    | ⟨.lb,_⟩::tail => (true,tail)
    | _ => (false,t)
  let (m,args,t) ← callee s.array (.word id) t
  let t ← take (if packet then [.comma,.word id,.rb] else []) t
  let [] ← finish t | none
  pure ⟨strict,s,m,args,packet⟩

def decoded (e : Env) (s : Text) := SmStrictSyntax.analyze (shape e) s

end JsProof.Test262.SmStrictArray
