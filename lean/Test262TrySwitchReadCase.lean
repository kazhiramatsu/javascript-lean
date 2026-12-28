import Test262TrySwitchCheck
import Test262TryLoopLex

/-!
Only numeric case tests and a single optional default are admitted. The restricted productions for throw and return use the line-terminator bit. The c2 assignment is allowed only when the fixed wrapper has already initialized that binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TrySwitch
open JsProof.Test262.Runtime (Tokens)
open TryLoop (Stmt Reader integer literal)
open AsyncFromSync (take start)
open ForInGuard (ne testError)

def amount (ts : Tokens) : Option (Stmt × Tokens) := do
  let (n,ts) ← integer (← take [.word "result",.addEq] ts)
  pure (.simple (.update result .add n),← take [.semi] ts)

def stop (ts : Tokens) : Option (Stmt × Tokens) := do
  pure (.simple .stop,← take [.word "break",.semi] ts)

def raised (ts : Tokens) : Option (Stmt × Tokens) := do
  let ts ← start "throw" ts
  if let some tail := take [.word "result",.semi] ts then
    pure (.simple (.raise (.read (.global result))),tail)
  else
    let (v,tail) ← literal ts
    pure (.simple (.raise (.literal v)),← take [.semi] tail)

def effect (ts : Tokens) : Option (Stmt × Tokens) := do
  let (a,ts) ← amount ts
  if let some (b,ts) := raised ts then
    if let some (c,ts) := stop ts then pure (.sequence a (.sequence b c),ts)
    else pure (.sequence a b,ts)
  else
    let (b,ts) ← stop ts
    pure (.sequence a b,ts)

def cleanup (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some p := stop ts then pure p
  else
    let (n,ts) ← integer (← take [.word "c2",.eq] ts)
    pure (.simple (.update flag .assign n),← take [.semi] ts)

def piece (allowCleanup : Bool) (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some tail := take [.word "try",.lc] ts then
    guard allowCleanup
    let (a,tail) ← effect tail
    let (b,tail) ← cleanup (← take [.rc,.word "finally",.lc] tail)
    pure (.protect a .absent (.simple .empty) true b,← take [.rc] tail)
  else effect ts

def casesOf (allowCleanup : Bool) : Nat → Bool → Reader (List Clause)
  | 0,_,_ => none
  | fuel+1,hasDefault,ts => do
    if let some tail := take [.rc] ts then pure ([],tail)
    else
      let (tag,ts) ← if let some tail := take [.word "default"] ts then do
          guard (!hasDefault)
          pure (none,tail)
        else do
          let (n,tail) ← integer (← take [.word "case"] ts)
          pure (some n,tail)
      let (b,ts) ← piece allowCleanup (← take [.colon] ts)
      let (more,ts) ← casesOf allowCleanup fuel (hasDefault || tag.isNone) ts
      pure ((tag,b)::more,ts)

def catchGuard (ts : Tokens) : Option (Guard × Tokens) := do
  let (n,ts) ← integer (← take [.word "if",.lp,.lp,.word "value",.same] ts)
  let (v,ts) ← literal (← take [.rp,.both,.lp,.word "e",ne] ts)
  pure (⟨n,v⟩,← testError [.plus,.word "e"] (← take [.rp,.rp] ts))

def giveResult (ts : Tokens) := do
  take [.word "result",.semi] (← start "return" ts)

def function (name : String) (protectedByCatch : Bool) (ts : Tokens) :
    Option (Function × Tokens) := do
  let bundle ← take [.word "function",.word name,.lp,.word "value",.rp,.lc,
    .word "var",.word "result",.eq] ts
  let (init,ts) ← integer bundle
  let ts ← take [.semi] ts
  let ts ← if protectedByCatch then take [.word "try",.lc] ts else pure ts
  let (cs,ts) ← casesOf (!protectedByCatch) 9 false
    (← take [.word "switch",.lp,.word "value",.rp,.lc] ts)
  guard (!cs.isEmpty)
  let ts ← giveResult ts
  if protectedByCatch then
    let (a,ts) ← catchGuard (← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] ts)
    let (b,ts) ← catchGuard ts
    let ts ← giveResult (← take [.rc,.word "finally",.lc] ts)
    pure (⟨init,cs,some (a,b)⟩,← take [.rc,.rc] ts)
  else pure (⟨init,cs,none⟩,← take [.rc] ts)

end JsProof.Test262.TrySwitch
