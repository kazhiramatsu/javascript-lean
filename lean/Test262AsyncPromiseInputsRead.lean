import Test262AsyncPromiseInputsLaunch

/-!
The whole input of a known iterator failure is read, including nested syntax rendered unreachable by a non-callable iterator method. Dense arrays use isolated initializers and positional escaping resolvers. Calls before registration are kept separate from those after it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (Scope Statement take variableId sameLine)

abbrev Tokens := PromiseMethod.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
def lexAll := PromiseMethod.lexAll

structure Input where
  scope : Scope
  setup : List Statement
  named : Option (String × Source) := none

def exception (ts : Tokens) : Option Tokens := do
  let tail ← take [.word "throw"] ts
  guard (sameLine tail)
  let (.errorObject,rest) ← PromiseMethod.expr {} tail | none
  take [.semi] rest

def nestedGetter : Reader Bad := fun ts => do
  let tail ← take [.word "return"] ts
  guard (sameLine tail)
  let ⟨.str key,_⟩::tail ← take [.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,
    .word "var",.word "v",.eq,.lc,.rc,.semi,.word "Object",.dot,
    .word "defineProperty",.lp,.word "v",.comma] tail | none
  let tail ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] tail
  let tail ← take [.rc,.rc,.rp,.semi,.word "return"] (← exception tail)
  guard (sameLine tail)
  return (.getterObject key,← take [.word "v",.semi,.rc,.rc,.semi] tail)

def getter : Reader Bad := fun ts => do
  let tail ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "iterThrows",.comma,
    .word "Symbol",.dot,.word "iterator",.comma,.lc,.word "get",.colon,.word "function",
    .lp,.rp,.lc] ts
  let (bad,tail) ← if let some rest := exception tail then some (.getterThrows,rest)
                   else nestedGetter tail
  return (bad,← take [.rc,.rc,.rp,.semi] tail)

def saved : Reader Bad := fun ts => do
  let tail ← take [.word "var",.word "error",.eq,.word "new",.word "Test262Error",.lp,.rp,
    .semi,.word "iterThrows",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,
    .word "function",.lp,.rp,.lc,.word "return"] ts
  guard (sameLine tail)
  let rest ← take [.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,.word "throw"] tail
  guard (sameLine rest)
  return (.nextThrows,← take [.word "error",.semi,.rc,.rc,.semi,.rc,.semi] rest)

def special : Reader Input := fun ts => do
  let tail ← take [.word "var"] ts
  if let some rest := take [.word "arg",.eq,.lb,.rb,.semi] tail then
    return (⟨{globals := ["arg"]},[.reserve "arg",.init "arg" .newObject],
      some ("arg",.namedArray)⟩,rest)
  if let some (⟨.number n,_⟩::rest) := take [.word "nonIterable",.eq] tail then
    let code := [Statement.reserve "nonIterable",
      .init "nonIterable" (.literal (.number (Values.Number.ofNat n)))]
    return (⟨{globals := ["nonIterable"]},code,some ("nonIterable",.broken (.number n))⟩,
      ← take [.semi] rest)
  let tail ← take [.word "iterThrows",.eq,.lc,.rc,.semi] tail
  let code := [Statement.reserve "iterThrows",.init "iterThrows" .newObject]
  if let some (bad,rest) := saved tail then
    return (⟨{globals := ["error","iterThrows"]},code ++ [.reserve "error",.init "error" .testError],
      some ("iterThrows",.broken bad)⟩,rest)
  let (bad,rest) ← getter tail
  return (⟨{globals := ["iterThrows"]},code,some ("iterThrows",.broken bad)⟩,rest)

def plain (code : List Statement) : PromiseMethod.Expr → Bool
  | .literal _ | .newObject | .errorObject | .testError => true
  | .read n => code.any fun op => match op with
    | .init x .newObject => x == n
    | _ => false
  | _ => false

def initializerOK (prior : List Statement) : Statement → Bool
  | .reserve _ | .init _ .newObject => true
  | .chain (.immediate _ x) [] (some _) => plain prior x
  | .chain (.construct [.invoke _ x]) [] (some _) => plain prior x
  | .chain (.construct [.save n _]) [] (some _) =>
    prior.any fun op => match op with
    | .reserve x => x == n
    | _ => false
  | _ => false

def validBlock (prior : List Statement) : List Statement → Bool
  | [] => true
  | stmt::rest => initializerOK prior stmt && validBlock (stmt::prior) rest

def ordinary : Nat → Scope → List Statement → Reader Input
  | 0,_,_,_ => none
  | n+1,s,code,ts => do
    if let some tail := take [.word "const"] ts then
      let ((t,ops),rest) ← PromiseMethod.declarations 2 s tail
      let [.reserve _,.init _ .newObject] := ops | none
      ordinary n t (code ++ ops) rest
    else if let some tail := take [.word "var"] ts then
      if let some ((t,ops),rest) := PromiseMethod.declarations 16 s tail then
        guard (validBlock code ops)
        ordinary n t (code ++ ops) rest
      else return (⟨s,code,none⟩,ts)
    else return (⟨s,code,none⟩,ts)

def commands : Nat → Input → Reader (List Statement)
  | 0,_,_ => none
  | n+1,a,ts => do
    let some (name,⟨.lp,_⟩::rest) := variableId ts | return ([],ts)
    guard (a.setup.any fun stmt => match stmt with
      | .chain (.construct [.save x _]) [] (some _) => x == name
      | _ => false)
    let (x,tail) ← PromiseMethod.argument a.scope rest
    guard (plain a.setup x)
    let (ops,tail) ← commands n a (← take [.semi] tail)
    return (.invoke name x::ops,tail)

def values : Nat → Scope → Reader (List PromiseMethod.Expr)
  | 0,_,_ => none
  | _+1,_,⟨.rb,_⟩::rest => some ([],rest)
  | n+1,s,ts => do
    let (x,tail) ← PromiseMethod.expr s ts
    if let some rest := take [.rb] tail then return ([x],rest)
    let (more,rest) ← values n s (← take [.comma] tail)
    return (x::more,rest)

def argument (a : Input) : Reader Source := fun ts => do
  if let some (x,source) := a.named then
    if let some rest := take [.word x] ts then return (source,rest)
    let .namedArray := source | none
    return (.dense [],← take [.lb,.rb] ts)
  if let some rest := take [.lb] ts then
    let (xs,tail) ← values 32 a.scope rest
    return (.dense xs,tail)
  let (.errorObject,tail) ← PromiseMethod.expr a.scope ts | none
  return (.broken .errorObject,tail)

structure Target where
  input : Input
  op : AsyncPromiseIter.Op
  source : Source
  save : Option String
  scope : Scope

def readTarget : Reader Target := fun ts => do
  let (a,tail) ← special ts <|> ordinary 24 {} [] ts
  let (prior,tail) ← commands 16 a tail
  let input := {a with setup := a.setup ++ prior}
  let (save,tail) ← if let some rest := take [.word "var"] tail then do
      let (x,rest) ← variableId rest
      guard (!a.scope.globals.contains x)
      pure (some x,← take [.eq] rest)
    else some (none,tail)
  let (op,tail) ← AsyncPromiseIter.operation (← take [.word "Promise",.dot] tail)
  let (source,tail) ← argument a (← take [.lp] tail)
  let tail ← take [.rp] tail
  if let some x := save then
    let scope := {a.scope with globals := x :: a.scope.globals}
    return (⟨input,op,source,save,scope⟩,← take [.semi,.word x] tail)
  return (⟨input,op,source,save,a.scope⟩,tail)

end JsProof.Test262.AsyncPromiseInputs
