import Test262IteratorEagerLex

/-! Parse closed array iterators, reducers, predicates and a private
push-only log. A logged predicate records the converted input before
its remainder operation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorEager
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open IteratorPlan (Method)

def arrayItems : Nat → Reader (List Nat)
  | _,.rb :: rest => some ([],rest)
  | fuel+1,.number n :: .comma :: tail => do
    let (xs,rest) ← arrayItems fuel tail
    return (n :: xs,rest)
  | _+1,.number n :: .rb :: tail => some ([n],tail)
  | _,_ => none

def literal (ts : Input) : Option (List Nat × Input) := do
  let (xs,t) ← arrayItems 12 (← consume [.lb] ts)
  return (xs,← consume [.dot,.word "values",.lp,.rp] t)

def remainder (x : String) (save : Bool) : Reader FunctionBody
  | .word a :: .word "%" :: .number n :: .word "==" :: .number k :: rest
  | .word a :: .word "%" :: .number n :: .same :: .number k :: rest => do
    guard (x == a)
    return (.modulo n k save,rest)
  | _ => none

def single (log : Option String) (x : String) (ts : Input) : Option (FunctionBody × Input) := do
  guard (BoundInvocation.identifier x)
  match ts with
  | .lc :: t =>
    let some name := log | none
    guard (x != name)
    let more ← consume [.word name,.dot,.word "push",.lp,.word x,.dot,
      .word "toString",.lp,.rp,.rp,.semi,.word "return"] t
    let (body,.semi :: .rc :: tail) ← remainder x true more | none
    return (body,tail)
  | .word name :: .dot :: more =>
    guard (some name == log && x != name)
    return (.push,← consume [.word "push",.lp,.word x,.rp] more)
  | _ =>
    if let some p := remainder x false ts then return p
    return (.identity,← consume [.word x] ts)

def binary (x y : String) : Reader FunctionBody
  | .word "`(+)" :: .word a :: .word b :: rest => do
    guard (a == x && b == y)
    return (.wrap,rest)
  | .word a :: .plus :: .word b :: rest => do
    guard (a == x && b == y)
    return (.add,rest)
  | .word a :: rest => do
    guard (a == x)
    return (.keep,rest)
  | _ => none

def lambda (log : Option String) : Reader FunctionBody
  | .lp :: .word x :: .comma :: .word y :: .rp :: .arrow :: tail => do
    guard (distinct [x,y])
    binary x y tail
  | .lp :: .word x :: .rp :: .arrow :: tail
  | .word x :: .arrow :: tail => single log x tail
  | _ => none

def FunctionBody.records : FunctionBody → Bool
  | .push | .modulo _ _ true => true
  | _ => false

def FunctionBody.supports : FunctionBody → IteratorPlan.Method → Bool
  | .add,.reduce | .keep,.reduce | .wrap,.reduce => true
  | .push,.forEach => true
  | .identity,.some | .identity,.every | .identity,.find => true
  | .modulo ..,.some | .modulo ..,.every | .modulo ..,.find => true
  | _,_ => false

structure Bindings where
  iter : Option (String × List Nat) := none
  fn : Option (String × FunctionBody) := none
  log : Option String := none

def bind (s : Bindings) (x : String) : Reader Bindings
  | .lb :: .rb :: .semi :: tail => do
    guard s.log.isNone
    return ({s with log := some x},tail)
  | .lb :: ts => do
    guard s.iter.isNone
    let (xs,.semi :: tail) ← literal (.lb :: ts) | none
    return ({s with iter := some (x,xs)},tail)
  | ts => do
    guard s.fn.isNone
    let (f,.semi :: tail) ← lambda s.log ts | none
    return ({s with fn := some (x,f)},tail)

def declarations : Nat → Bindings → Input → Option (Bindings × Input)
  | n+1,s,.word "const" :: .word x :: .eq :: ts => do
    let (next,tail) ← bind s x ts
    declarations n next tail
  | _,s,ts => some (s,ts)

end JsProof.Test262.IteratorEager
