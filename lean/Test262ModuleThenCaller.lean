import Test262ModuleThenFrames

/-!
One-shot Script wrappers and two self-importing Module forms. An
export declaration is recognized by the static live-binding reader. The
dynamic request and its continuation stay outside that declaration list.
The branch and loop conditions remain explicit until checked for reachability.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

namespace Read

open ModuleAsync.Read (take name)
open ModuleDynamic.Read (boolean)

def block (pre : Prefix) (scope : Surround) (ts : Tokens) : Option (Program × Tokens) := do
  let (p,t) ← direct pre scope (← take [.lc] ts)
  return (p,← take [.rc] t)

def scope (pre : Prefix) : Reader Program
  | ⟨.word "function",_⟩ :: t => ordinary pre false t
  | ⟨.word "const",_⟩ :: t => asyncArrow pre t
  | ⟨.word "let",_⟩ :: t => ordinary pre true t <|> localCount pre t
  | ⟨.word "async",_⟩ :: t => asyncFunction pre t
  | ⟨.word "if",_⟩ :: ⟨.lp,_⟩ :: t => do
    let (test,t) ← boolean t
    let t ← take [.rp] t
    match t with
    | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ⟨.word "else",_⟩ :: t => block pre (.branch test false) t
    | _ => block pre (.branch test true) t <|> direct pre (.branch test true) t
  | ⟨.word "do",_⟩ :: t => do
    let (p,t) ← block pre .immediate t
    let (test,t) ← boolean (← take [.word "while",.lp] t)
    return ({p with frame := .direct (.repeatOnce test)},← take [.rp,.semi] t)
  | ts@(⟨.lc,_⟩ :: _) => block pre (.block none) ts
  | ts@(⟨.word _,_⟩ :: ⟨.colon,_⟩ :: _) => do
    let (x,t) ← name ts
    block pre (.block (some x)) (← take [.colon] t)
  | t => direct pre .immediate t

def script (goal : Goal) (ts : Tokens) : Option Program := do
  let (pre,t) ← before goal ts
  let (p,t) ← scope pre t
  match t with
  | [] | [⟨.semi,_⟩] => return p
  | _ => none

-- Self-import in a function observes the same mutable cells as its
-- enclosing module. None of the local declarations can shadow the other.
def live (ts : Tokens) : Option (ModuleLive.Code × Program) := do
  let (code,t) ← ModuleLive.Parse.item ts
  let [.declaration x (.lexical false (.literal _))] := code | none
  guard (Realm.available x)
  let (published,t) ← ModuleLive.Parse.namedExports (← take [.word "export",.lc] t)
  let ⟨.word "function",false⟩ :: t ← take [.word "async"] t | none
  let (f,t) ← name t
  let (arg,t) ← name (← take [.lp,.rp,.lc,.word "var"] t)
  guard (x != f && x != arg && f != arg)
  let (request,t) ← chain {} (← take [.eq,.word "await"] t)
  let (items,t) ← body arg (some x) none (← take [.semi] t)
  let [] ← take [.semi] (← finish (← ModuleDynamic.Read.caller f false t)) | none
  return (code ++ published,⟨request,.asyncBody,items⟩)

def primary (ts : Tokens) : Option (ModuleLive.Code × Program) := do
  let (code,t) ← ModuleLive.Parse.primary (← take [.word "export",.word "default"] ts)
  let [.declaration x (.definition _ _ _),.publish _ _] := code | none
  guard (x == "*default*" || Realm.available x)
  let (p,[]) ← direct {} .immediate t | none
  return (code,p)

end Read

end JsProof.Test262.ModuleThen
