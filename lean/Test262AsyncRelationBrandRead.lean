import Test262RelationBrand

/-!
One static async method, two calls and a complete chain. Line terminators after async and either return are disallowed. Receiver expressions and the expected Boolean literals are independent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRelationBrand
open RelationBrand (Tokens)
open RelationBrand.Read (take introC afterReturn hidden result same)

def lex := RelationBrand.lex

structure Program where
  first : Bool
  second : Bool
  firstExpected : Bool
  secondExpected : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def declaration (ts : Tokens) : Option Tokens := do
  let t ← introC ts
  let .basic ⟨.word "isNameIn",false⟩::t ← take [.word "static",.word "async"] t | none
  let t ← take [.lp,.word "value",.rp,.lc] t
  let t ← hidden "field" (← afterReturn t)
  take [.word "in",.word "await",.lp,.word "value",.rp,.semi,.rc,.rc] t

def call (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "C",.dot,.word "isNameIn",.lp] ts
  match t with
  | .basic ⟨.lc,_⟩::t => pure (false,← take [.rc,.rp] t)
  | _ => pure (true,← take [.word "new",.word "C",.lp,.rp,.rp] t)

def compare (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.dot,.word "then",.lp,.word "function",.lp,.word "result",.rp,.lc] ts
  result (← take [.word "result"] (← same t))

def chain (ts : Tokens) : Option (Program × Tokens) := do
  let (first,t) ← call ts
  let (a,t) ← compare t
  let (second,t) ← call (← afterReturn t)
  let (b,t) ← compare (← take [.semi,.rc,.rp] t)
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (⟨first,second,a,b⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.chain (← Read.declaration ts) | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔
    ∃ tail, Read.declaration ts = some tail ∧ Read.chain tail = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨t,decl,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨q,r⟩,chain,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases r <;> cases ok
    exact ⟨t,decl,chain⟩
  · rintro ⟨t,decl,chain⟩
    simp only [parse,decl,chain,Option.bind_eq_bind,Option.bind_some]
    rfl

end JsProof.Test262.AsyncRelationBrand
