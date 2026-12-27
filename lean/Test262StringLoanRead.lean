import Test262StringLoanChecks
import Test262StringCoercionInput

/-! Check both the reachable calls and every expression inside each
diagnostic. A final var without an initializer enters the scope before
the script starts. No forward reference to the initialized names is
accepted. The selected key must agree with the optional transfer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.StringLoan.Parser
open StringScripts.Parser (Scope)
open StringCoercion (Call)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

def withHoist (ts : Tokens) : Option (Option String × Scope × Tokens) := do
  match ts.reverse with
  | .semi :: .word name :: .word "var" :: rest =>
    guard (Realm.scriptIdentifier name)
    return (some name,{values := [name]},rest.reverse)
  | _ => return (none,{},ts)

def declarations (env : Scope) : Reader (List StringCoercion.Decl × Scope)
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "Number" ::
    .lp :: .rp :: .semi :: xs => do
    guard (env.safe name)
    let ((tail,final),rest) ← StringCoercion.Parser.declarations (env.bind name false)
      (xs.length+1) xs
    let zero := StringCalls.Input.plain (.simple (.boxed (.datum (.number .posZero))))
    return ((.bind name zero :: tail,final),rest)
  | xs => StringCoercion.Parser.declarations env (xs.length+1) xs

def scope (key : String) (ts : Tokens) : Option (Setup × Scope × Tokens) := do
  let (late,env,tail) ← withHoist ts
  let ((ds,names),rest) ← declarations env tail
  let (loan,xs) ← StringCoercion.Parser.transfer names rest
  guard (loan.all fun pair => pair.2 == key)
  return (⟨late,ds,loan.map Prod.fst⟩,names,xs)

def call (env : Scope) (key : String) : Reader Call := fun ts => do
  let (base,.dot :: .word method :: .lp :: xs) ← StringCalls.Parser.receiver env ts | none
  guard (method = key)
  match base with
  | .plain (.simple _) | .plain (.name _) | .string _ (.simple _) | .list _
  | .immediate (some (.text _)) => pure ()
  | _ => none
  let (args,rest) ← StringCoercion.Parser.arguments env (xs.length+1) xs
  return (⟨base,args⟩,rest)

def diagnostic (env : Scope) (key : String) : Tokens → Option Tokens
  | .text _ :: .sign false :: .lp :: xs => do
    let (_,.rp :: .rp :: tail) ← call env key xs | none
    blockEnd tail
  | .text _ :: .sign false :: xs => do
    let (_,.rp :: tail) ← call env key xs | none
    blockEnd tail
  | .text _ :: .rp :: tail => blockEnd tail
  | _ => none

def observation (env : Scope) (key : String) : Reader Guard
  | .word "if" :: .lp :: xs => do
    let (test,.equal true true :: rest) ← call env key xs | none
    let (value,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: msg) ← BoxedMethod.Parser.literal rest | none
    let rest ← diagnostic env key msg
    let tail := match rest with | .semi :: tail => tail | _ => rest
    return (⟨test,value⟩,tail)
  | _ => none

def remaining (env : Scope) (key : String) : Nat → Tokens → Option (List Guard)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (g,tail) ← observation env key xs
    return g :: (← remaining env key n tail)

def program (key : String) (ts : Lex.Tokens) : Option Program := do
  let (setup,env,ts) ← scope key (StringCalls.Parser.kinds false ts)
  let (g,tail) ← observation env key ts
  return ⟨setup,g,← remaining env key tail.length tail⟩

end JsProof.Test262.StringLoan.Parser
