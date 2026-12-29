import Test262AtomicLockFreeLex

/-!
Separate grammar for the complete hide helper, constructor-width callback and the saved values with local four-byte binding. The loop and all probes contribute to the generated code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicLockFree
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element)
open Objects.ArraySearch (Offset truncate)

open AsyncFromSync (take textToken)

def helper (ts : Tokens) := do
  let t ← take [.word "function",.word "hide",.lp,.word "k",.comma,.word "x",.rp,.lc] ts
  let t ← take [.word "if",.lp,.word "k",.rp,.lc] t
  let t ← take [.word "hide",.lp,.word "k",.minus,.number 3,.comma] (← returning t)
  let t ← take [.word "x",.rp,.plus,.word "x",.semi,.rc] t
  take [.number 0,.semi,.rc] (← returning t)

def width (ts : Tokens) := do
  take [.word "TA",.dot,.word "BYTES_PER_ELEMENT",.rp] (← start ts)

def big : Read Program := fun ts => do
  let t ← take [.word "testWithBigIntTypedArrayConstructors",.lp,.word "function"] ts
  let t ← take [.lp,.word "TA",.rp,.lc,.word "var",.word "observed",.eq] t
  let t ← take [.semi] (← width t)
  let t ← take [.comma,.word "observed"] (← width (← same t))
  let (msg,t) ← message t
  let t ← take [.rc,.comma,.word "null",.comma,.lb] t
  let t ← take [.str (ascii "passthrough"),.rb,.rp,.semi] t
  pure (⟨.big,bigCode msg⟩,t)

def previous : String → Option Slot
  | "isLockFree1" => some .one
  | "isLockFree2" => some .two
  | "isLockFree8" => some .eight
  | _ => none

def expected (saved : Bool) : Read Expr := fun t => do
  match t with
  | ⟨.word "true",_⟩::rest => pure (.flag true,rest)
  | ⟨.word "false",_⟩::rest => pure (.flag false,rest)
  | ⟨.word name,_⟩::rest =>
    if saved then pure (.saved (← previous name),rest)
    else operand t
  | _ => none

def instruction (saved : Bool) : Read Command := fun ts => do
  let t ← same ts
  let (x,t) ← if saved then do
      let ⟨.number n,_⟩::t ← start t | none
      pure (Expr.query (numeric n),← take [.rp] t)
    else operand t
  let (y,t) ← expected saved (← take [.comma] t)
  let (msg,t) ← message t
  pure (.compare x y msg,t)

def many (saved : Bool) : Nat → Read (List Command)
  | 0,_ => none
  | fuel+1,t => do
    match t with
    | ⟨.word "assert",_⟩::_ =>
      let (entry,t) ← instruction saved t
      let (rest,t) ← many saved fuel t
      pure (entry::rest,t)
    | _ => pure ([],t)

def corners : Read Program := fun ts => do
  let (code,t) ← many false (ts.length+1) ts
  guard (!code.isEmpty)
  pure (⟨.corners,code⟩,← helper t)

def capture (name : String) (slot : Slot) : Read (List Command) := fun ts => do
  let t ← take [.lc] ts
  let t ← if slot = .four then take [.word "let"] t else some t
  let ⟨.number n,_⟩::t ← start (← take [.word name,.eq] t) | none
  let t ← same (← take [.rp,.semi] t)
  let (kind,t) ← textToken (← take [.word "typeof",.word name,.comma] t)
  let (label,t) ← message t
  let code := [Command.assign slot (numeric n), .compare (.typeOf slot) (.text kind) label]
  let (tail,t) ← if slot = .four then do
      let t ← take [.word name,.comma,.word "true"] (← same t)
      let (msg,t) ← message t
      pure ([Command.compare (.saved slot) (.flag true) msg,.discard slot],t)
    else do
      let (op,t) ← instruction true t
      pure ([op],t)
  pure (code ++ tail,← take [.rc,.semi] t)

def loop : Read (List Command) := fun ts => do
  let t ← take [.lc,.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi] ts
  let t ← take [.word "i",.word "<",.number 12,.semi,.word "i"] t
  let t ← take [.increment,.rp,.lc,.word "if",.lp,.bang,.lb] (← noBreak t)
  let t ← take [.number 1,.comma,.number 2,.comma,.number 4,.comma,.number 8,.rb] t
  let t ← take [.dot,.word "includes",.lp,.word "i",.rp,.rp,.lc] t
  let t ← take [.word "i",.rp,.comma,.word "false"] (← start (← same t))
  let (msg,t) ← message t
  pure (iteration msg,← take [.rc,.rc,.rc,.semi] t)

def stable : Read Program := fun ts => do
  let t ← take [.word "var",.word "isLockFree1",.semi,.word "var",.word "isLockFree2",.semi] ts
  let t ← take [.word "var",.word "isLockFree8",.semi] t
  let (a,t) ← capture "isLockFree1" .one t
  let (b,t) ← capture "isLockFree2" .two t
  let (c,t) ← capture "isLockFree4" .four t
  let (d,t) ← capture "isLockFree8" .eight t
  let (iter,t) ← loop t
  let (tail,t) ← many true (t.length+1) t
  guard (!tail.isEmpty)
  pure (⟨.stable,a ++ b ++ c ++ d ++ iter ++ tail⟩,t)

def readProgram : Read Program := fun ts =>
  match ts with
  | ⟨.word "var",_⟩::_ => stable ts
  | ⟨.word "assert",_⟩::_ => corners ts
  | _ => big ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicLockFree
