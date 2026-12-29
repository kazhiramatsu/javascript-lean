import Test262AnnexParameterRun

/-!
Exact Script forms with pre- and post-reads, default parameters, literal arguments or a direct lexical binding. Calls after the wrapper must observe precisely the two snapshot variables. Every command and comparison is parsed, including the callback body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexParameter
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take numberToken)
open AnnexEval (Reader)

abbrev lex := AsyncFromSync.lexAll

def assignment (lhs rhs : String) := take [.word lhs,.eq,.word rhs,.semi]

def initializeLet : Reader Nat := fun ts => do
  let (n,t) ← numberToken (← take [.word "let",.word "f",.eq] ts)
  pure (n,← take [.semi] t)

def compare (name : String) : Reader Literal := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts
  let (v,t) ← AnnexEval.literal t
  pure (v,← take [.rp,.semi] (AnnexEval.message t))

def global (ts : Tokens) : Option Program := do
  let (n,t) ← initializeLet ts
  let (a,t) ← compare "f" t
  let (b,t) ← AnnexEval.branch t
  let (v,t) ← compare "f" t
  guard t.isEmpty
  pure ⟨.scriptLet n,b,a,v⟩

def start (name : String) :=
  take [.word "var",.word "init",.comma,.word name,.semi,.lp,.word "function",.lp]

def writable (ts : Tokens) : Option Program := do
  let t ← assignment "init" "f" (← take [.rp,.lc] (← start "changed" ts))
  let (n,t) ← numberToken (← take [.word "f",.eq] t)
  let t ← assignment "changed" "f" (← take [.semi] t)
  let (b,t) ← AnnexEval.branch t
  let (a,t) ← compare "init" (← take [.rc,.lp,.rp,.rp,.semi] t)
  let (v,t) ← compare "changed" t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma] t
  let t ← take [.word "function",.lp,.rp,.lc,.word "f",.semi,.rc] t
  guard (← take [.rp,.semi] (AnnexEval.message t)).isEmpty
  pure ⟨.writable n,b,a,v⟩

inductive Head where
  | letName (n : Nat)
  | param (fallback : Option Nat)

def head : Reader Head
  | ⟨.rp,_⟩::⟨.lc,_⟩::ts => do
    let (n,t) ← initializeLet ts
    pure (.letName n,t)
  | ⟨.word "f",_⟩::⟨.eq,_⟩::ts => do
    let (n,t) ← numberToken ts
    pure (.param (some n),← take [.rp,.lc] t)
  | ⟨.word "f",_⟩::ts => do
    pure (.param none,← take [.rp,.lc] ts)
  | _ => none

def invocation : Reader (Option Nat)
  | ⟨.rp,_⟩::ts => some (none,ts)
  | ts => do
    let (n,t) ← numberToken ts
    pure (some n,← take [.rp] t)

def Head.resolve (h : Head) (actual : Option Nat) : Option Origin :=
  match h,actual with
  | .letName n,none => some (.localLet n)
  | .letName _,some _ => none
  | .param none,_ => some (.formal actual)
  | .param (some fallback),_ => some (.optional fallback actual)

def wrapper (ts : Tokens) : Option Program := do
  let (binder,t) ← head (← start "after" ts)
  let (b,t) ← AnnexEval.branch (← assignment "init" "f" t)
  let (actual,t) ← invocation (← take [.rc,.lp] (← assignment "after" "f" t))
  let (a,t) ← compare "init" (← take [.rp,.semi] t)
  let (v,t) ← compare "after" t
  guard t.isEmpty
  pure ⟨← binder.resolve actual,b,a,v⟩

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "let",_⟩::_ => global ts
  | _::_::_::⟨.word "changed",_⟩::_ => writable ts
  | _ => wrapper ts

end JsProof.Test262.AnnexParameter
