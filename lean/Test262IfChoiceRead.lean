import Test262IfChoiceLex

/-!
Consume the entire nested statement before testing the caller's else. The block reader must consume its own brace. An EOF terminates only a Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IfChoice
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take)
open TryLoop (Reader)

def series (read : Bool → Reader Stmt) (catching inBlock : Bool) : Nat → Reader Stmt
  | 0,_ => none
  | _+1,[] => if inBlock then none else some (.simple .empty,[])
  | _+1,⟨.rc,_⟩::ts => if inBlock then some (.simple .empty,ts) else none
  | n+1,ts => do
    let (a,tail) ← read catching ts
    let (b,tail) ← series read catching inBlock n tail
    pure (.seq a b,tail)

def single : Nat → Bool → Reader Stmt
  | 0,_,_ => none
  | n+1,catching,ts => do
    if let some tail := take [.word "if",.lp] ts then
      let (e,tail) ← test catching tail
      let (yes,tail) ← single n catching (← take [.rp] tail)
      if let some tail := take [.word "else"] tail then
        let (no,tail) ← single n catching tail
        pure (.branch e yes no,tail)
      else pure (.branch e yes (.simple .empty),tail)
    else if let some tail := take [.lc] ts then
      series (single n) catching true 12 tail
    else if let some tail := take [.word "try",.lc] ts then
      let (a,tail) ← series (single n) catching true 12 tail
      let tail ← take [.word "catch",.lp,.word "e",.rp,.lc] tail
      let (b,tail) ← series (single n) true true 12 tail
      pure (.attempt a b,tail)
    else
      let (a,tail) ← leaf catching ts
      pure (.simple a,tail)

def parse (ts : Tokens) : Option Program := do
  let (program,[]) ← series (single 9) false false 44 ts | none
  pure program

end JsProof.Test262.IfChoice
