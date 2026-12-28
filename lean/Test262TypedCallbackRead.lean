import Test262TypedCallbackSyntax

/-!
Constrain local names and callback forms. Read every assertion in
its lexical scope. Access to the argument object is limited to length
and ordinary unmodified indexed parameters. The actual supplied argument
count distinguishes a missing reduction seed from explicit undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)


namespace Read

def index : Reader Nat := fun t => do
  let (i,t) ← nat (← take [.lb] t)
  return (i,← take [.rb] t)

def value (t : Tokens) : Option (Datum × Tokens) := datum t

def test (x : Query) (d : Datum) : Check := ⟨x,.primitive d⟩

def expect (q : Query) : Reader Check := fun t => do
  let (d,t) ← value (← take [.comma] t)
  return (test q d,← finish t)

def result (name : String) (q : Query) : Reader Check := fun t => do
  expect q (← take (same ++ [.word name]) t)

def traceExpr (self : Bool) (log : String) : Reader Query := fun t => do
  if !self then
    if let some t := take [.word "thisArg",.dot,.word "length"] t then
      return (.thisLength,t)
  let t ← take [.word log] t
  if let some t := take [.dot,.word "length"] t then return (.logLength,t)
  let (i,t) ← index t
  if self then return (.receiver i,t)
  if let some t := take [.dot,.word "length"] t then return (.argLength i,t)
  let (j,t) ← index t
  return (.arg i j,t)

def expected (self object : Bool) : Reader Val := fun t => do
  if self then
    if let some t := take [.word "expected"] t then return (.implicitThis,t)
    if object then
      if let some t := take [.word "thisArg"] t then return (.explicitThis,t)
  else
    if let some t := take [.word "sample"] t then return (.sample,t)
  let (d,t) ← datum t
  return (.primitive d,t)

def logTest (self object : Bool) (log : String) : Reader Check := fun t => do
  let (q,t) ← traceExpr self log (← take same t)
  let (want,t) ← expected self object (← take [.comma] t)
  return (⟨q,want⟩,← finish t)

def itemTest (sample : String) : Reader Check := fun t => do
  let (i,t) ← index (← take (same ++ [.word sample]) t)
  expect (.item i) t

def checks (read : Reader Check) : Nat → Reader (List Check)
  | 0,_ => none
  | n+1,t => do
    let (chk,t) ← read t
    if (take same t).isSome then
      let (tail,t) ← checks read n t
      return (chk::tail,t)
    return ([chk],t)

def logInit (log : String) := take (binding log ++ [.lb,.rb,.semi])

def named (f : Family) (x : String) : Reader Column := fun t => do
  let (xs,t) ← create f (← take (binding x) t)
  return (xs,← take [.semi] t)

def argList : Parts :=
  binding "thisArg" ++ [.lb,.str (ascii "test262"),.comma,.decimal 0,.comma,
    .str (ascii "ecma262"),.comma,.decimal 0,.rb,.semi]

def recorded (self outer : Bool) (log : String) : Reader Call := fun t => do
  let t ← logInit log t
  let arg := take argList t
  let object := outer || arg.isSome
  guard (!self || !arg.isSome)
  let (op,t) ← method (← take [.word "sample"] (arg.getD t))
  let accumulator := take [.word "function",.lp,.word "accumulator",.rp,.lc] t
  guard (!accumulator.isSome || (!self && op.folds))
  let t ← accumulator <|> take simple t
  let tag := if self then "this" else "arguments"
  let (answer,t) ← ret accumulator.isSome (← take [.word log,.dot,.word "push",
    .lp,.word tag,.rp,.semi] t)
  let (extra,t) ← close object t
  let (tests,t) ← checks (logTest self object log) 24 t
  let width := arg.map fun _ => 4
  return (⟨op,extra,width,if self then .saveThis else .saveArgs,answer,.normal,tests⟩,t)

def implicitBody : Parts :=
  binding "expected" ++ [.lp,.word "function",.lp,.rp,.lc,.word "return",.word "this",
    .semi,.rc,.rp,.lp,.rp,.semi]

def bindings : Reader Program := fun t => do
  let t ← take implicitBody t
  if let some t := take (binding "thisArg" ++ [.lc,.rc,.semi]) t then
    let (f,t) ← family t
    let (cells,t) ← named f "sample" t
    let (first,t) ← recorded true true "results1" t
    let (second,t) ← recorded true true "results2" t
    return (⟨f,cells,[first,second]⟩,t)
  let (f,t) ← family t
  let (cells,t) ← named f "sample" t
  let (call,t) ← recorded true false "results" t
  return (⟨f,cells,[call]⟩,t)

def unchanged (sample : String) : Reader Call := fun t => do
  let (op,t) ← method (← take [.word sample] t)
  let (answer,t) ← ret false (← take simple t)
  let (arg,t) ← close false t
  let (tests,t) ← checks (itemTest sample) 16 t
  return (⟨op,arg,none,.empty,answer,.normal,tests⟩,t)

def count : Reader Call := fun t => do
  let (op,t) ← method t
  let t ← increment "called" (← take simple t)
  let (answer,t) ← ret false t
  let (arg,t) ← close false t
  let (test,t) ← result "called" .count t
  return (⟨op,arg,none,.count,answer,.normal,[test]⟩,t)

def emptyError : Reader Call := fun t => do
  let (op,t) ← method (← take (raises "TypeError" ++ [.word "ta"]) t)
  guard op.folds
  let t ← increment "called" (← take simple t)
  let t ← finish (← take [.rc,.rp,.semi,.rc] t)
  let (test,t) ← result "called" .count t
  return (⟨op,none,none,.count,.give .undef,.typeError,[test]⟩,t)

def markBody := simple ++ [.word "called",.eq,.word "true",.semi]

def marked (predicate flip : Bool) (answer : Option Answer) : Reader Call := fun t => do
  let (op,t) ← method t
  let part := if predicate then do
      let ret ← answer
      return (ret,← take [.word "predicate"] t)
    else do ret false (← take markBody t)
  let (ret,t) ← part
  let (arg,t) ← close false t
  let (a,t) ← (if flip then result "result" .result else result "called" .marked) t
  let (b,t) ← (if flip then result "called" .marked else result "result" .result) t
  return (⟨op,arg,none,.mark,ret,.normal,[a,b]⟩,t)

def predicate : Reader Call := fun t => do
  let t ← take (binding "called" ++ [.word "false",.semi]) t
  if let some t := take (binding "predicate" ++ markBody) t then
    let (ans,t) ← ret false t
    marked true false (some ans) (← take ([.semi] ++ binding "result" ++ [.word "sample"]) t)
  else
    marked false false none (← take (binding "result" ++ [.word "sample"]) t)

def thrown (named : Bool) : Reader Call := fun t => do
  let (op,t) ← method (← take (raises "Test262Error" ++ [.word "sample"]) t)
  if named then
    let t ← finish (← take [.word "predicate",.rp,.semi,.rc] t)
    return (⟨op,none,none,.empty,.throwTest,.testError,[]⟩,t)
  let (answer,t) ← ret false (← take simple t)
  let (arg,t) ← close false t
  let t ← finish (← take [.rc] t)
  return (⟨op,arg,none,.empty,answer,.testError,[]⟩,t)

def poison : Parts := binding "predicate" ++ simple ++
  [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.semi]

def calls : Reader (List Call) := fun t => do
  if let some t := take poison t then
    let (trap,t) ← thrown true t
    return ([trap],t)
  if let some (one,t) := thrown false t then
    if let some (two,t) := thrown false t then return ([one,two],t)
    return ([one],t)
  let (call,t) ← (recorded false false "results" t <|> predicate t <|> unchanged "sample" t)
  return ([call],t)

def single : Reader Program := fun t => do
  if let some t := take poison t then
    let (f,t) ← family t
    let (cells,t) ← named f "sample" t
    let (call,t) ← thrown true t
    return (⟨f,cells,[call]⟩,t)
  let (f,t) ← family t
  if let some t := take (binding "called" ++ [.decimal 0,.semi]) t then
    if let some (cells,t) := named f "ta" t then
      let (call,t) ← emptyError t
      return (⟨f,cells,[call]⟩,t)
    let (cells,t) ← create f t
    let (call,t) ← count t
    return (⟨f,cells,[call]⟩,t)
  if let some t := take (binding "called" ++ [.word "false",.semi] ++ binding "result") t then
    let (cells,t) ← create f t
    let (call,t) ← marked false true none t
    return (⟨f,cells,[call]⟩,t)
  if let some (cells,t) := named f "sample1" t then
    let (call,t) ← unchanged "sample1" t
    return (⟨f,cells,[call]⟩,t)
  let (cells,t) ← named f "sample" t
  let (todo,t) ← calls t
  return (⟨f,cells,todo⟩,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,t) ← Read.bindings t <|> Read.single t
  let [] ← take [.rc,.rp,.semi] t | none
  return p
end JsProof.Test262.TypedCallback
