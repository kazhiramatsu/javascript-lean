import Test262StringFactoryRun

/-! A declaration is either before the first use or at the end of the
Script. Reject free variables in methods, shadowed intrinsics and
unrecognized members. A constructor has at most one parameter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.StringFactory.Parser
open TypedArrayBrands (Reader Tokens)
open StringCalls (Method)
open PrimitiveHome (key)
open BigIntMethod.Parser (blockEnd)
open StringScripts.Parser (Scope)
open Values (Datum)

def convert : Reader Expr
  | .word "return" :: .word "this" :: .dot :: .word "value" :: .sign false ::
      .text [] :: xs => do return (.dynamic .valueText,← blockEnd xs)
  | .word "return" :: .word "new" :: .word "Number" :: xs => do
    return (.dynamic .numberObject,← blockEnd xs)
  | xs => do
    let (body,rest) ← StringSplitOrder.Parser.result xs
    return (.simple (.action body),rest)

def field (parameter : Option String) : Reader Assignment
  | .dot :: .word prop :: .gt :: .word "String" :: .dot :: .word "prototype" ::
      .dot :: .word fn :: xs => do
    let m ← Method.resolve fn
    guard (prop = m.name ∧ prop = fn)
    return (⟨m.key,.simple (.intrinsic m)⟩,xs)
  | .dot :: .word prop :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (prop = "valueOf" ∨ prop = "toString")
    let (action,tail) ← convert xs
    return (⟨key prop,action⟩,tail)
  | .dot :: .word "value" :: .gt :: .word source :: xs => do
    guard (parameter = some source)
    return (⟨valueKey,.parameter⟩,xs)
  | _ => none

def body (parameter : Option String) : Nat → Reader (List Assignment)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc :: xs := ts then return ([],xs)
    let .word "this" :: xs := ts | none
    let (a,tail) ← field parameter xs
    match tail with
    | .rc :: rest => return ([a],rest)
    | .semi :: xs =>
      let (as,rest) ← body parameter n xs
      return (a :: as,rest)
    | .comma :: .word "this" :: xs =>
      let (as,rest) ← body parameter n (.word "this" :: xs)
      return (a :: as,rest)
    | _ => none

def optionalSemi : Tokens → Tokens
  | .semi :: xs => xs
  | xs => xs

def declaration : Reader (String × List Assignment)
  | .word "function" :: .word name :: .lp :: xs => do
    guard (Realm.scriptIdentifier name)
    let (parameter,tail) ← match xs with
      | .word p :: .rp :: .lc :: tail => do
        guard (Realm.scriptIdentifier p)
        some (some p,tail)
      | .rp :: .lc :: tail => some (none,tail)
      | _ => none
    let (actions,rest) ← body parameter 6 tail
    return ((name,actions),optionalSemi rest)
  | _ => none

def beforeDecl : Tokens → Tokens × Tokens
  | .word "function" :: .word name :: tail => ([],.word "function" :: .word name :: tail)
  | head :: tail =>
    let (xs,ys) := beforeDecl tail
    (head :: xs,ys)
  | [] => ([],[])

def arguments : Reader Datum
  | .semi :: xs | .lp :: .rp :: .semi :: xs
  | .lp :: .word "void" :: .decimal 0 :: .rp :: .semi :: xs => some (.undef,xs)
  | .lp :: xs => do
    let (arg,.rp :: .semi :: tail) ← BoxedMethod.Parser.literal xs | none
    return (arg,tail)
  | _ => none

def start (ts : Tokens) : Option (Build × Scope × Tokens) := do
  let (early,xs) ← match ts with
    | .word "function" :: _ => do
      let (d,rest) ← declaration ts
      pure (some d,rest)
    | _ => pure (none,ts)
  let ((ds,env),.word fn :: .dot :: .word "prototype" :: tail) ←
    StringCoercion.Parser.declarations {} (xs.length+1) xs | none
  guard (env.safe fn)
  let (loan,.semi :: .word "var" :: .word name :: .gt :: .word "new" :: .word constructor ::
      xs) ← field none tail | none
  guard (env.safe name && name != fn && constructor == fn)
  let (arg,tail) ← arguments xs
  let ((id,actions),rest) ← match early with
    | some d => pure (d,tail)
    | none => do
      let (test,late) := beforeDecl tail
      let (d,[]) ← declaration late | none
      let main := match test.reverse with
        | .semi :: .rc :: rest => (.rc :: rest).reverse
        | _ => test
      pure (d,main)
  guard (id = fn)
  return (⟨fn,name,ds,loan,arg,actions⟩,env.bind name false,rest)

end JsProof.Test262.StringFactory.Parser
