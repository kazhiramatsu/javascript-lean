import Test262AtomicNotifyRun

/-!
The NaNs helper binding is available only inside the fixed callback, with
no alternative binding or trailing source. All labels are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicNotify
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open Objects.ArraySearch (truncate)

open AsyncFromSync (take tight)

abbrev lex := AtomicAccess.lex

def Argument.label : Argument → String
  | .missing => ""
  | .undefined => ", undefined"
  | .infinity => ", Number.POSITIVE_INFINITY"
  | .negative => ", -3"
  | .digits => ", '33'"
  | .masked => ", {valueOf: 8}"
  | .nan => ", nan"

def argument : Read Argument
  | ⟨.word "undefined",_⟩::t => some (.undefined,t)
  | ⟨.word "Number",_⟩::t => do pure (.infinity,← take [.dot,.word "POSITIVE_INFINITY"] t)
  | ⟨.minus,_⟩::⟨.number 3,_⟩::t => some (.negative,t)
  | ⟨.str s,_⟩::t => if s = ascii "33" then some (.digits,t) else none
  | ⟨.lc,_⟩::t => do pure (.masked,← take [.word "valueOf",.colon,.number 8,.rc] t)
  | _ => none

def readProbe (nan : Bool) : Read Probe := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  let t ← take [.word "Atomics",.dot,.word "notify",.lp,.word "i32a",.comma,.number 0] t
  let (arg,t) ← if nan then do
      pure (Argument.nan,← take [.comma,.word "nan"] t)
    else match t with
      | ⟨.comma,_⟩::more => argument more
      | _ => some (Argument.missing,t)
  let t ← take [.rp,.comma] t
  let ⟨.number value,_⟩::t := t | none
  guard (value ≤ 1024)
  let msg := ascii ("Atomics.notify(i32a, 0" ++ arg.label ++ ") returns " ++ toString value)
  pure (⟨arg,value⟩,← take [.comma,.str msg,.rp,.semi] t)

def readBoundary : Nat → Read (List Probe)
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← readProbe false t
    match t with
    | [] => pure ([p],[])
    | _ =>
      let (ps,t) ← readBoundary n t
      pure (p::ps,t)

def readProgram : Read Program := fun t => do
  let (l,t) ← AtomicWaitGate.readLayout t
  guard (!l.big && l.shared && l.count == 4)
  match t with
  | ⟨.word "NaNs",_⟩::t =>
    let t ← take [.dot,.word "forEach",.lp,.word "nan"] t
    let t ← take [.arrow,.lc] (← tight t)
    let (p,t) ← readProbe true t
    pure (.helper p,← take [.rc,.rp,.semi] t)
  | _ =>
    let (ps,t) ← readBoundary (t.length+1) t
    pure (.boundary ps,t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicNotify
