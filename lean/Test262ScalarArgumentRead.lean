import Test262ScalarArgumentRun
import Test262BufferSlotsRead

/-!
Complete Script decoder for nonempty lists of checks. Only an empty Function constructor and the literal direct eval of var x reach the dynamic code gate. Unsigned decimal magnitudes are bounded to exact binary64 integers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarArgument
open JsProof.Values JsProof.Objects
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take finish)

abbrev lex := BufferSlots.lex
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def predicate (s : String) : Option Predicate :=
  if s = "isFinite" then some .finite
  else if s = "isInteger" then some .integer
  else if s = "isNaN" then some .nan
  else if s = "isSafeInteger" then some .safe else none

theorem predicate_key (ok : predicate name = some p) : p.key = name := by
  unfold predicate at ok
  split at ok
  · rename_i hit
    cases ok
    exact hit.symm
  split at ok
  · rename_i hit
    cases ok
    exact hit.symm
  split at ok
  · rename_i hit
    cases ok
    exact hit.symm
  split at ok
  · rename_i hit
    cases ok
    exact hit.symm
  · cases ok

def number : Reader Number
  | ⟨.word "NaN",_⟩::ts => some (.nan,ts)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word k,_⟩::ts => do
    let c ← match k with
      | "NaN" => some NumberSurface.Constant.nan
      | "POSITIVE_INFINITY" => some .positive
      | "NEGATIVE_INFINITY" => some .negative
      | _ => none
    pure (c.value,ts)
  | ⟨.number n,_⟩::ts => if n ≤ 65535 then some (.ofNat n,ts) else none
  | ⟨.minus,_⟩::⟨.number n,_⟩::ts =>
    if n ≤ 65535 then some ((Number.ofNat n).negate,ts) else none
  | _ => none

def bool : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def literal (ts : Tokens) : Option (Datum × Tokens) := do
  match ts with
  | ⟨.str x,_⟩::ts => pure (.text x,ts)
  | ⟨.word "null",_⟩::ts => pure (.null,ts)
  | _ =>
    if let some (b,rest) := bool ts then return (.flag b,rest)
    let (n,rest) ← number ts
    pure (.number n,rest)

def textArg : Reader (Option Text)
  | ⟨.rp,_⟩::ts => some (none,ts)
  | ⟨.str x,_⟩::⟨.rp,_⟩::ts => some (some x,ts)
  | _ => none

def fresh : String → Reader Shape
  | "Object",⟨.rp,_⟩::ts => some (.plain,ts)
  | "Array",⟨.rp,_⟩::ts => some (.array,ts)
  | "Function",⟨.rp,_⟩::ts => some (.function,ts)
  | "Date",⟨.rp,_⟩::ts => some (.now,ts)
  | "Date",⟨.number 0,_⟩::⟨.rp,_⟩::ts => some (.epoch,ts)
  | "String",ts => do
    let (x,ts) ← textArg ts
    pure (.text x,ts)
  | "Boolean",⟨.rp,_⟩::ts => some (.bool none,ts)
  | "Boolean",ts => do
    let (b,ts) ← bool ts
    pure (.bool (some b),← take [.rp] ts)
  | "Number",⟨.rp,_⟩::ts => some (.number none,ts)
  | "Number",ts => do
    let (x,ts) ← number ts
    pure (.number (some x),← take [.rp] ts)
  | _,_ => none

def argument : Reader Arg
  | ⟨.rp,_⟩::ts => some (.missing,ts)
  | ⟨.word "undefined",_⟩::⟨.rp,_⟩::ts => some (.undefined,ts)
  | ⟨.word "x",_⟩::⟨.rp,_⟩::ts => some (.x,ts)
  | ⟨.word "sym",_⟩::⟨.rp,_⟩::ts => some (.sym,ts)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::ts => do
    let (x,ts) ← textArg ts
    pure (.symbol x,← take [.rp] ts)
  | ⟨.word "void",_⟩::ts => do pure (.discard,← take [.number 0,.rp] ts)
  | ⟨.word "function",_⟩::ts => do
    pure (.immediate,← take [.lp,.rp,.lc,.rc,.lp,.rp,.rp] ts)
  | ⟨.word "eval",_⟩::⟨.lp,_⟩::⟨.str src,_⟩::ts => do
    guard (src = code)
    pure (.script src,← take [.rp,.rp] ts)
  | ⟨.word "new",_⟩::⟨.word name,_⟩::⟨.lp,_⟩::ts => do
    let (k,ts) ← fresh name ts
    pure (.make k,← take [.rp] ts)
  | ⟨.lb,_⟩::ts => do
    let (n,ts) ← number ts
    pure (.make (.singleton n),← take [.rb,.rp] ts)
  | ts => do
    let (x,ts) ← literal ts
    pure (.primitive x,← take [.rp] ts)

def call : Reader (Call × Arg)
  | ⟨.word "typeof",_⟩::ts => do
    let (arg,ts) ← argument (← take [.word "Boolean",.lp] ts)
    pure ((.tag,arg),ts)
  | ⟨.word "Boolean",_⟩::⟨.lp,_⟩::ts => do
    let (arg,ts) ← argument ts
    if let some rest := take [.dot,.word "valueOf",.lp,.rp] ts then
      return ((.valueOf,arg),rest)
    pure ((.boolean,arg),ts)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word name,_⟩::⟨.lp,_⟩::ts => do
    let p ← predicate name
    let (arg,ts) ← argument ts
    pure ((.number p,arg),ts)
  | _ => none

def check (ts : Tokens) : Option (Check × Tokens) := do
  let ((fn,a),ts) ← call (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (expected,ts) ← literal (← take [.comma] ts)
  pure (⟨fn,a,expected⟩,← finish ts)

def rest : Nat → Reader (List Check)
  | 0,_ => none
  | fuel+1,ts => do
    if let some (q,r) := check ts then
      let (qs,tail) ← rest fuel r
      pure (q::qs,tail)
    else pure ([],ts)

def parse (ts : Tokens) : Option Program := do
  let symbol := take [.word "var",.word "sym",.eq,.word "Symbol",.lp,.rp,.semi] ts
  let (first,ts) ← check (symbol.getD ts)
  let (qs,ts) ← rest 64 ts
  match symbol,ts with
  | none,[] => pure ⟨.empty,first::qs⟩
  | some _,[] => pure ⟨.symbol,first::qs⟩
  | none,[⟨.word "var",_⟩,⟨.word "x",_⟩,⟨.semi,_⟩] => pure ⟨.hoist,first::qs⟩
  | _,_ => none

end JsProof.Test262.ScalarArgument
