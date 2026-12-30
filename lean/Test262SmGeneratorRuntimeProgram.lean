import Test262SmGeneratorRuntimeRead

/-!
The constructor call list is parsed completely. Distinguish new from direct calls and capture both expected source strings, all four property names and both typeof expectations. The reader requires all five helper calls in order and no trailing statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRuntime
open Objects
open Values (Text Number)
open GeneratorMeta (V key num str flag ascii unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight finish textToken numberToken)
open SmGeneratorSyntax (directive rescan Recovered recovered)

def instanceChecks (v ctor : String) (expected : Bool) :=
  same [.word v,.word "instanceof",.word ctor] [.word (if expected then "true" else "false")]

def sameBegin := take [.word "assert",.dot,.word "sameValue",.lp]
def endCall := stmt [.rp]

def constructor (ts : Tokens) : Option (Text × Tokens) := do
  let t ← fnStart "TestGeneratorFunction" ts
  let t ← same base (member "GeneratorFunction" "prototype") t
  let t ← instanceChecks "g" "GeneratorFunction" true t
  let t ← same [.word "Function"] (proto cls) t
  let t ← instanceChecks "g" "Function" true t
  let (s,t) ← textToken (← sameBegin t)
  let t ← stmt [.comma,.word "g",.dot,.word "toString",.lp,.rp,.rp] t
  let t ← instanceChecks "f" "Function" true t
  pure (s,← instanceChecks "f" "GeneratorFunction" false t)

def query (ts : Tokens) : Option (Event × Tokens) := do
  if let some t := take [.word "assertSyntaxError",.lp] ts then
    let (s,t) ← textToken t
    return (.raises s,← endCall t)
  let t ← sameBegin ts
  let (newTarget,t) := match take [.lp,.word "new"] t with
    | none => (false,t)
    | some t => (true,t)
  let (args,t) ← arguments (← take cls t)
  let t ← if newTarget then take [.rp] t else some t
  if let some t := take [.dot,.word "toString",.lp,.rp,.comma] t then
    guard (!newTarget)
    let (s,t) ← textToken t
    return (.showText args s,← endCall t)
  let (b,t) ← AsyncFromSync.booleanToken (← take [.word "instanceof",.word "GeneratorFunction",.comma] t)
  pure (.create newTarget args b,← endCall t)

def queries : Nat → Tokens → Option (List Event × Tokens)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (e,t) ← query ts
    let (es,t) ← queries n t
    pure (e::es,t)

def perFunction (ts : Tokens) : Option (Text × Text) := do
  let t ← fnStart "TestPerGeneratorPrototype" ts
  let own := [Lexeme.lp] ++ anonymous ++ [.rp,.dot,.word "prototype"]
  let g := member "g" "prototype"
  let t ← different own g (← different own own t)
  let t ← take [.word "typeof",.word "GeneratorFunctionPrototype",.comma] (← sameBegin t)
  let (common,t) ← textToken t
  let t ← same (g ++ [.dot,.word "__proto__",.dot,.word "constructor"])
    (base ++ [.comma,.str (ascii "object")]) (← endCall t)
  let t ← same (proto g) commonObject t
  let t ← same (g ++ [.word "instanceof",.word "Function"]) [.word "false"] t
  let t ← take [.word "typeof",.lp,.word "g",.dot,.word "prototype",.rp,.comma] (← sameBegin t)
  let (obj,t) ← textToken t
  let t ← arrays (props g) [.lb,.rb] (← endCall t)
  let [] ← fnEnd "TestPerGeneratorPrototype" t | none
  pure (common,obj)

structure Program where
  expectedNames : List Text
  declaration : Text
  events : List Event
  sharedType : Text
  localType : Text
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let t ← readPrototype (← readInstance (← prelude ts))
  let (ns,t) ← readShared t
  let (s,t) ← constructor t
  let (actions,t) ← queries 11 t
  let (a,b) ← perFunction (← fnEnd "TestGeneratorFunction" t)
  pure ⟨ns,s,actions,a,b⟩

def exercised (p : Program) :=
  p.events.any (fun | .create true .. => true | _ => false) &&
  p.events.any (fun | .create false .. => true | _ => false) &&
  p.events.any (fun | .showText .. => true | _ => false) &&
  decide (errors p.events = 2)

end JsProof.Test262.SmGeneratorRuntime
