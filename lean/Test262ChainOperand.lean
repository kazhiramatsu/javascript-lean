import Test262ChainOperandScript

/-!
Two disjoint syntactic paths through the optional-access punctuator. The selector proposal preserves the full token stream, including the offset-aware decimals. Every expression, expected value and assertion delimiter is consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainOperand
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open Objects.Iteration

namespace Read
open ChainFlow.Read (head)

def callHead (name : String) (ts : Tokens) : Option Tokens := do
  take [.word name,Optional.link,.lp] (← head ts)

def message : Reader Text := fun ts => do
  let (s,t) ← textToken (← take [.comma] ts)
  pure (s,← take [.rp,.semi] t)

def script : Reader Call.Test := fun ts => do
  let t ← take [.word "function",.word "fn",.lp,.word "arg1",.comma,.word "arg2",
    .comma,.word "arg3",.eq] ts
  let (fallback,t) ← numberToken t
  let t ← AsyncFromSync.start "return" (← take [.rp,.lc] t)
  let t ← take [.word "arg1",.plus,.word "arg2",.plus,.word "arg3",.semi,.rc] t
  let (a,t) ← numberToken (← callHead "fn" t)
  let (b,t) ← numberToken (← take [.comma] t)
  let (value,t) ← numberToken (← take [.rp,.comma] t)
  let (regular,t) ← message t
  let (n,t) ← numberToken (← callHead "String" t)
  let (text,t) ← textToken (← take [.rp,.comma] t)
  let (builtin,t) ← message t
  let t ← take [.word "...",.lb] (← callHead "fn" t)
  let (x,t) ← numberToken t
  let (y,t) ← numberToken (← take [.comma] t)
  let (z,t) ← numberToken (← take [.comma] t)
  let (total,t) ← numberToken (← take [.rb,.rp,.comma] t)
  let (spread,t) ← message t
  pure (⟨fallback,a,b,value,regular,n,text,builtin,x,y,z,total,spread⟩,t)

end Read

inductive Program where
  | call (p : Call.Test)
  | conditional (p : Point.Choice)
  deriving Lean.ToExpr

def parse : Stream → Option Program
  | .call ts => do
    let (p,[]) ← Read.script ts | none
    pure (.call p)
  | .conditional ts => (Point.parse ts).map .conditional

theorem parse_call_iff {ts p} :
    parse (.call ts) = some (.call p) ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

theorem parse_point_iff {ts p} :
    parse (.conditional ts) = some (.conditional p) ↔ Point.parse ts = some p := by
  constructor
  · intro ok
    obtain ⟨_,got,eq⟩ := Objects.Assign.map_some ok
    cases eq
    exact got
  · intro ok
    rw [parse,ok]
    rfl

def check : Program → Bool
  | .call p => Call.check p
  | .conditional p => Point.check p

def Effects (_strict : Bool) : Program → Prop
  | .call p => Call.Valid p
  | .conditional p => Point.Valid p

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  cases p with
  | call => exact Call.check_iff
  | conditional => exact Point.check_iff

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff caller p).mpr ok⟩

end JsProof.Test262.ChainOperand
