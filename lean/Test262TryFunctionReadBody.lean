import Test262TryFunctionCaller
import Test262TryLoopRead

/-!
The declaration, counters, result slot and call target share one index. Unqualified someValue denotes a guaranteed missing global. Return and throw check their restricted productions. A missing semicolon is accepted at an actual line terminator before a new statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFunction
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight finish)
open TryLoop (Reader)

abbrev lex := TryLoop.lex

def cname (n : Nat) := "c" ++ toString n
def xname (n : Nat) := "x" ++ toString n
def fnName (n : Nat) := "myFunction" ++ toString n

def write (i : Nat) : Reader TryLoop.Simple := fun ts => do
  let (n,ts) ← TryLoop.integer (← take [.word (cname i),.eq] ts)
  pure (.update (.c i) .assign n,← finish ts)

def instruction (id : Nat) : Reader Instruction := fun ts => do
  if let some ts := take [.word "return"] ts then
    let ts ← tight ts
    if let some tail := take [.word "someValue"] ts then
      pure (.act .unbound,← finish tail)
    else
      let (v,ts) ← TryLoop.literal ts
      pure (.give v,← finish ts)
  else if let some tail := ForInGuard.testError [] ts then
    pure (.act .fail,tail)
  else if let some ts := take [.word "throw"] ts then
    let (v,ts) ← TryLoop.literal (← tight ts)
    pure (.act (.raise (.literal v)),← finish ts)
  else
    let (a,ts) ← write id ts
    pure (.act a,ts)

def instructions (id : Nat) : Nat → Reader (List Instruction)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some tail := take [.rc] ts then pure ([],tail)
    else
      let (a,ts) ← instruction id ts
      let (as,ts) ← instructions id n ts
      pure (a :: as,ts)

def definition (id : Nat) : Reader Body := fun ts => do
  let ts ← take [.word "function",.word (fnName id),.lp,.rp,.lc,.word "try",.lc] ts
  let (attempt,ts) ← instructions id 8 ts
  let (handler,ts) ←
    if let some tail := take [.word "catch",.lp,.word "err",.rp,.lc] ts then do
      let (rescue,tail) ← instructions id 8 tail
      pure (some rescue,tail)
    else pure (none,ts)
  let (cleanup,ts) ←
    if let some tail := take [.word "finally",.lc] ts then do
      let (f,tail) ← instructions id 8 tail
      pure (some f,tail)
    else pure (none,ts)
  guard (handler.isSome || cleanup.isSome)
  let ts ← tight (← take [.word "return"] ts)
  let (v,ts) ← TryLoop.literal ts
  let param := if handler.isSome then some TryLoop.Parameter.err else none
  pure (⟨attempt,param,handler.getD [],cleanup,v⟩,← take [.semi,.rc] ts)

def empty := TryLoop.Stmt.simple .empty

def reference (id : Nat) : Reader (String × TryLoop.Ref) := fun ts => do
  let (name,ts) ← TryLoop.name ts
  if name = cname id then pure ((name,.global (.c id)),ts)
  else if name = xname id then pure ((name,.global (.x id)),ts)
  else pure ((name,.localName (← TryLoop.localParameter name)),ts)

def guardError (id : Nat) : Reader TryLoop.Stmt := fun ts => do
  let ts ← take [.word "if",.lp] ts
  let ((name,r),ts) ← reference id ts
  let (op,ts) ← TryLoop.relation ts
  let (v,ts) ← TryLoop.literal ts
  let ts ← take [.rp] ts
  let braces := take [.lc] ts
  let ts := braces.getD ts
  let (failure,ts) ← if let some tail := ForInGuard.testError [] ts then
      pure (TryLoop.Simple.fail,tail)
    else do
      let tail ← ForInGuard.testError [.plus,.word name] ts
      pure (TryLoop.Simple.message r,tail)
  let ts ← if braces.isSome then take [.rc] ts else pure ts
  pure (.branch r op v (.simple failure),ts)

def guards (id : Nat) : Nat → Reader TryLoop.Stmt
  | 0 => fun ts => some (empty,ts)
  | n+1 => fun ts => do
    if let some (a,tail) := guardError id ts then
      let (b,tail) ← guards id n tail
      pure (.sequence a b,tail)
    else pure (empty,ts)

end JsProof.Test262.TryFunction
