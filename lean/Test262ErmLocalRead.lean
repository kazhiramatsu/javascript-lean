import Test262ErmLocalScope

/-!
Anonymous invocation syntax is restricted to named IIFEs and direct assertions. Check each declaration against the exact identifier called. Parse move, flag and callback arguments separately from the expected observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLocal
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

inductive HookData where
  | number (n : Nat)
  | undef | null
  deriving Repr, Lean.ToExpr

inductive Attempt where
  | adopt (n callback : Nat)
  | defer (callback : Nat)
  | use (n : Nat)
  | hook (n : Nat) (v : HookData)
  deriving Repr, Lean.ToExpr

structure Trial where
  name : String
  act : Attempt
  message : Text
  deriving Repr, Lean.ToExpr

structure Getter where
  resource : Resource
  close : Bool
  expected : Bool
  message : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | errors (trials : List Trial)
  | transfer (older newer : Resource)
  | empty
  | getters (a b : Getter)
  | reenter (pushed expected : Nat)
  deriving Repr, Lean.ToExpr

namespace Decode

def hookData : Input HookData
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ts => do
    let (n,t) ← nat ts
    some (.number n,t)

def invalidArg (ts : Tokens) : Option (Attempt × Tokens) := do
  let ts ← tokens [.word "stack",.dot] ts
  let (m,t) ← word ts
  let (n,t) ← nat (← tokens [.lp] t)
  let (term,t) ← (match m with
    | "adopt" => do
      let (fn,t) ← nat (← tokens [.comma] t)
      some (Attempt.adopt n fn,t)
    | "defer" => some (Attempt.defer n,t)
    | "use" => some (Attempt.use n,t)
    | _ => none)
  some (term,← tokens [.rp,.semi] t)

def invalidHook (ts : Tokens) : Option (Attempt × Tokens) := do
  let t ← tokens [.word "const",.word "disposable",.eq,.lc,.word "value",.colon] ts
  let (n,t) ← nat t
  let (d,t) ← hookData (← tokens ([.comma] ++ member .async ++ [.colon]) t)
  let t ← use "disposable" (← tokens [.comma,.rc,.semi] t)
  some (.hook n d,t)

def test (ts : Tokens) : Option (Trial × Tokens) := do
  let (f,t) ← takeName (← tokens [.word "function"] ts)
  let t ← beginStack .async (← tokens [.lp,.rp,.lc] t)
  let (act,t) ← invalidArg t <|> invalidHook t
  let (msg,t) ← guardedCall "throws" "TypeError" f (← tokens [.rc,.semi] t)
  some (⟨f,act,msg⟩,t)

def trials : Nat → List String → Tokens → Option (List Trial)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,seen,t => do
    let (x,t) ← test t
    guard (!seen.contains x.name)
    some (x :: (← trials n (x.name::seen) t))

def transfer (ts : Tokens) : Option Program := do
  let t ← namedIife .async ts
  let (a,t) ← literal .async "firstDisposable" t
  let (b,t) ← literal .async "secondDisposable" t
  let t ← use "secondDisposable" (← use "firstDisposable" t)
  let t ← tokens [.word "let",.word "newStack",.eq,.word "stack",.dot,.word "move",.lp,
    .rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,.word "stack",.comma,
    .word "newStack",.rp,.semi] t
  let [] ← selfCall t | none
  some (.transfer a b)

def emptyStack (ts : Tokens) : Option Program := do
  let t ← namedIife .sync ts
  let t ← tokens [.word "assert",.dot,.word "sameValue",.lp,.word "stack",.dot,
    .word "dispose",.lp,.rp,.comma,.word "undefined",.rp,.semi] t
  let [] ← selfCall t | none
  some .empty

def getter (ts : Tokens) : Option (Getter × Tokens) := do
  let t ← namedIife .sync ts
  let (a,t) ← literal .sync "disposable" t
  let t ← use "disposable" t
  let closing := dispose t
  let t ← tokens [.word "assert",.dot,.word "sameValue",.lp,.word "stack",.dot,
    .word "disposed",.comma] (closing.getD t)
  let (expected,t) ← boolean t
  let (msg,t) ← message (← tokens [.comma] t)
  let t ← selfCall (← tokens [.rp,.semi] t)
  some (⟨a,closing.isSome,expected,msg⟩,t)

def pair (ts : Tokens) : Option Program := do
  let (a,ts) ← getter ts
  let (b,[]) ← getter ts | none
  some (.getters a b)

def reenter (ts : Tokens) : Option Program := do
  let t ← namedIife .sync (← tokens [.word "let",.word "values",.eq,.lb,.rb,.semi] ts)
  let t ← tokens ([.word "stack",.dot,.word "use",.lp,.lc] ++ member .sync ++
    [.lp,.rp,.lc,.word "values",.dot,.word "push",.lp]) t
  let (n,t) ← nat t
  let t ← dispose (← tokens [.rp,.semi] t)
  let t ← dispose (← tokens [.rc,.rc,.rp,.semi] t)
  let t ← selfCall t
  let t ← tokens [.word "assert",.dot,.word "compareArray",.lp,
    .word "values",.comma,.lb] t
  let (expected,t) ← nat t
  let [] ← tokens [.rb,.rp,.semi] t | none
  some (.reenter n expected)

end Decode

def parse : Tokens → Option Program
  | [] => none
  | ⟨.word "function",b⟩ :: rest =>
    (Decode.trials 10 [] (⟨.word "function",b⟩ :: rest)).map Program.errors
  | ⟨.word "let",b⟩ :: rest => Decode.reenter (⟨.word "let",b⟩ :: rest)
  | ts => Decode.transfer ts <|> Decode.emptyStack ts <|> Decode.pair ts

end JsProof.Test262.ErmLocal
