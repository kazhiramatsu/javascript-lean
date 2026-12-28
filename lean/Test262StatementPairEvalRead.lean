import Test262StatementPair

/-!
The outer Script carries its own eval argument and original assertion list. Decoded text must pass the ASCII round trip and be completely consumed by the inner reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPairEval
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)
open StatementPair (Frame Place Ran)
open ArrowBindings (property)
open EvalResult (Site Engine perform)

inductive Left where
  | result | invoke | proto | length | item (index : Nat)
  deriving Lean.ToExpr

inductive Right where
  | number (n : Nat) | undef | expected | arrayProto
  deriving Lean.ToExpr

structure Probe where
  lhs : Left
  rhs : Right
  message : Option Text
  deriving Lean.ToExpr

structure Program where
  code : Text
  expected : Option Nat
  probes : List Probe
  deriving Lean.ToExpr

abbrev lex := StatementPair.lex

namespace Read

def left : Reader Left
  | ⟨.word "result",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.invoke,t)
  | ⟨.word "result",_⟩::⟨.dot,_⟩::⟨.word "length",_⟩::t => some (.length,t)
  | ⟨.word "result",_⟩::⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::t => do
    guard (n < Objects.Arrays.maxLength)
    pure (.item n,t)
  | ⟨.word "result",_⟩::t => some (.result,t)
  | t => do
    pure (.proto,← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "result",.rp] t)

def right : Reader Right
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "expected",_⟩::t => some (.expected,t)
  | t => do pure (.arrayProto,← take [.word "Array",.dot,.word "prototype"] t)

def extra : Reader (Option Text)
  | ⟨.comma,_⟩::⟨.str s,_⟩::t => some (some s,t)
  | t => some (none,t)

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let (x,t) ← left (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (y,t) ← right (← take [.comma] t)
  let (msg,t) ← extra t
  pure (⟨x,y,msg⟩,← take [.rp,.semi] t)

def more : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t => do
    let (p,t) ← probe t
    pure (p :: (← more n t))

def expected : Reader (Option Nat)
  | ⟨.word "var",_⟩::t => do
    let (n,t) ← numberToken (← take [.word "expected",.eq] t)
    pure (some n,← take [.semi] t)
  | t => some (none,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (code,t) ← textToken (← take [.word "var",.word "result",.eq,.word "eval",.lp] ts)
  let (exp,t) ← Read.expected (← take [.rp,.semi] t)
  pure ⟨code,exp,← Read.more t.length t⟩

def recover (code : Text) : Option StatementPair.Program := do
  StatementPair.parse (← AnnexConflict.rescan code)

theorem recovered {code p} (ok : recover code = some p) :
    ∃ ts, AnnexConflict.Recovered code ts ∧ StatementPair.parse ts = some p := by
  obtain ⟨_,scan,parsed⟩ := unpack ok
  exact ⟨_,AnnexConflict.rescan_sound scan,parsed⟩

end JsProof.Test262.StatementPairEval
