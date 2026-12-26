
import Test262AsyncRead
import Test262AsyncHost

/-! Source-facing async proof profile. A closed lexical pass validates
all bindings before any execution is interpreted. The trusted judgement
uses a finite derivation of quiescence independent of the checking bound. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async

private def formal (s : Scope) : Reader Scope
  | ⟨.rp,_,_⟩ :: rest => some (s,rest)
  | ⟨.word x,_,_⟩ :: ⟨.rp,_,_⟩ :: rest => do
    guard (s.fresh x)
    return ({ s with arg := some x },rest)
  | _ => none

private def callback (s : Scope) (ts : Tokens) : Option (Handler × Tokens) := do
  let (b,rest) ← body s false ts
  return (.callback b,rest)

def handler (s : Scope) : Reader Handler
  | ⟨.word "$DONE",_,_⟩ :: tail => some (.done,tail)
  | ⟨.word "function",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (scope,rest) ← formal s ts
    callback scope rest
  | ⟨.lp,_,_⟩ :: ts => do
    let (scope,⟨.question,_,false⟩ :: rest) ← formal s ts | none
    callback scope rest
  | ⟨.word x,_,_⟩ :: ⟨.question,_,false⟩ :: rest => do
    guard (s.fresh x)
    callback { s with arg := some x } rest
  | ts => do
    let (.lit _,tail) ← expr s ts | none
    return (.absent,tail)

private def handlers (s : Scope) : Reader Pair
  | ⟨.rp,_,_⟩ :: rest => some (⟨.absent,.absent⟩,rest)
  | ts => do
    let (ok,tail) ← handler s ts
    match tail with
    | ⟨.comma,_,_⟩ :: more =>
      let (err,rest) ← handler s more
      return (⟨ok,err⟩,← closes rest)
    | _ => return (⟨ok,.absent⟩,← closes tail)

def links (s : Scope) : Nat → Reader (List Pair)
  | 0, _ => none
  | n+1, ⟨.dot,_,_⟩ :: ⟨.word "then",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (pair,tail) ← handlers s ts
    let (pairs,rest) ← links s n tail
    return (pair :: pairs,rest)
  | n+1, ⟨.dot,_,_⟩ :: ⟨.word "catch",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (err,tail) ← handler s ts
    let (pairs,rest) ← links s n (← closes tail)
    return (⟨.absent,err⟩ :: pairs,rest)
  | _+1, ts => do return ([],← terminator ts)

private def head (s : Scope) (ts : Tokens) : Option (Head × Tokens) := do
  if let some (input,tail) := promise s ts then return (.start input,tail)
  let ⟨.word name,_,_⟩ :: tail := ts | none
  match tail with
  | ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ :: rest =>
    let (_,b) ← s.functions.find? (fun p => p.1 == name)
    return (.asyncCall b,rest)
  | ⟨.dot,_,_⟩ :: _ =>
    guard (s.vars.contains name)
    return (.start (.existing name),tail)
  | _ => none

private def call (s : Scope) (save : Option String) (ts : Tokens) :
    Option (Statement × Tokens) := do
  let (input,tail) ← head s ts
  let (pairs,rest) ← links s (tail.length+1) tail
  return (.chain input pairs save,rest)

def statement (s : Scope) : Reader Statement
  | ⟨.word "throw",_,_⟩ :: ts => do
    guard (sameLine ts)
    let (x,rest) ← expr s ts
    return (.raise x,← terminator rest)
  | ts => do
    if let some (op,rest) := effect s ts then return (.effect op,rest)
    call s none ts

private def definition (s : Scope) : Reader (String × Body)
  | ⟨.word "async",_,_⟩ :: ⟨.word "function",_,false⟩ :: ⟨.word name,_,_⟩ ::
      ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ :: ts => do
    guard (s.fresh name)
    let (b,rest) ← body s true ts
    return ((name,b),rest)
  | ⟨.word "var",_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: ⟨.word "async",_,_⟩ ::
      ⟨.word "function",_,false⟩ :: ⟨.lp,_,_⟩ :: ⟨.rp,_,_⟩ :: ts
  | ⟨.word "var",_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: ⟨.word "async",_,_⟩ ::
      ⟨.lp,_,false⟩ :: ⟨.rp,_,_⟩ :: ⟨.question,_,false⟩ :: ts => do
    guard (s.fresh name)
    let (b,rest) ← body s true ts
    return ((name,b),← terminator rest)
  | _ => none

private def declaration (s : Scope) (name : String) (ts : Tokens) :
    Option (Statement × Tokens) := do
  guard (s.fresh name)
  if let some pair := call s (some name) ts then return pair
  let (x,tail) ← expr s ts
  return (.init name x,← terminator tail)

def statements (s : Scope) : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    if let some (fn,rest) := definition s ts then
      return ← statements { s with functions := fn :: s.functions } n rest
    if let ⟨.word "var",_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: tail := ts then
      let (op,rest) ← declaration s name tail
      return op :: (← statements { s with vars := name :: s.vars } n rest)
    let (op,rest) ← statement s ts
    return op :: (← statements s n rest)

def parse (ts : Tokens) : Option Program :=
  (statements {} (ts.length+1) ts).map Program.mk

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,parsed,Program.checked checked⟩

end JsProof.Test262.Async
