import Test262TlaSyntax

/-!
A closed UnaryExpression and assertion grammar. The restricted names
prevent local shadowing of the three intrinsic or harness bindings.
The await prefix is right-associative and may repeat.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Values

namespace Read

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def eat (expected : String) : Tokens → Option Tokens
  | .sym s :: ts => if s = expected then some ts else none
  | _ => none

def take : List String → Tokens → Option Tokens
  | [], ts => some ts
  | s :: ss, ts => do take ss (← eat s ts)

def name : Reader String
  | .sym x :: ts => do
    guard (identifier x && x != "undefined" && x != "Promise" && x != "assert")
    return (x,ts)
  | _ => none

def literal : Reader Datum
  | .sym "true" :: ts => some (.flag true,ts)
  | .sym "false" :: ts => some (.flag false,ts)
  | .sym "null" :: ts => some (.null,ts)
  | .sym "undefined" :: ts => some (.undef,ts)
  | .number n :: ts => some (.number (.ofNat n),ts)
  | .text s :: ts => some (.text s,ts)
  | _ => none

-- One immediate call of a resolving function in a strict executor.
-- Resolve and reject must be distinct, unshadowed parameters. Only a
-- primitive can be passed, so assimilation has no user-visible effects.
def constructor (ts : Tokens) : Option (Operand × Tokens) := do
  let (ok,ts) ← name (← take ["Promise","(","function","("] ts)
  let (err,ts) ← name (← eat "," ts)
  guard (ok != err)
  let (call,ts) ← name (← take [")","{"] ts)
  guard (call == ok || call == err)
  let (v,ts) ← literal (← eat "(" ts)
  return (.promise (call == err) v,← take [")",";","}",")"] ts)

def operand (ts : Tokens) : Option (Operand × Tokens) := do
  if let some (v,tail) := literal ts then return (.constant v,tail)
  match ts with
  | .sym "this" :: tail => return (.receiver,tail)
  | .sym "[" :: tail => return (.allocate .array,← eat "]" tail)
  | .sym "function" :: tail => return (.allocate .function,← take ["(",")","{","}"] tail)
  | .sym "{" :: .sym "}" :: tail => return (.allocate .plain,tail)
  | .sym "{" :: .sym key :: tail =>
    guard (key != "then" && (bytes key).head?.any idStart)
    return (.allocate (.method key),← take ["(",")","{","}","}"] tail)
  | .regexp d :: tail => return (.allocate (.regexp d),tail)
  | .sym "new" :: tail => constructor tail
  | .sym "Promise" :: .sym "." :: .sym method :: tail =>
    guard (method == "resolve" || method == "reject")
    let (v,tail) ← literal (← eat "(" tail)
    return (.promise (method == "reject") v,← eat ")" tail)
  | _ =>
    let (x,tail) ← name ts
    return (.name x,tail)

private def count (n : Nat) : Tokens → Nat × Tokens
  | .sym "await" :: ts => count (n+1) ts
  | ts => (n,ts)

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  let (depth,tail) := count 0 ts
  let (v,rest) ← operand tail
  return (⟨depth,v⟩,rest)

def assertion (ts : Tokens) : Option (Code × Tokens) := do
  let .sym "." :: .sym method :: .sym "(" :: tail := ts | none
  guard (method == "sameValue" || method == "notSameValue")
  let (a,tail) ← expr tail
  let (b,tail) ← expr (← eat "," tail)
  return (.observe (method == "sameValue") a b,← take [")",";"] tail)

def ordinary (ts : Tokens) : Option (Code × Tokens) := do
  match ts with
  | .sym ";" :: tail => return (.empty,tail)
  | .sym "assert" :: tail => assertion tail
  | .sym "throw" :: tail =>
    let (e,tail) ← expr tail
    return (.raise e,← eat ";" tail)
  | _ =>
    let (op,tail) := match ts with
      | .sym "typeof" :: rest => (Prefix.typeOf,rest)
      | .sym "void" :: rest => (Prefix.discard,rest)
      | _ => (Prefix.ignore,ts)
    let (e,tail) ← expr tail
    guard e.awaits
    return (.eval op e,← eat ";" tail)

end Read

end JsProof.Test262.ModuleAwait
