import Test262IntlOptionsRead
import ObjectIntlOptionSeries

/-!
The grammar fixes the four attempts and the corresponding expected
constructor. The bound property is compared at every assignment or
inline literal. Only literal assertion messages are permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConversion
open Values Objects


abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll
open Objects.Intl (Service)
abbrev Probe := Objects.Intl.Options.Coercion.Kind

structure Program where
  service : Service
  omitted : Bool
  name : String
  inline : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.field (p : Program) : Intl.Options.Getter :=
  ⟨Intl.Options.field p.name,false,p.inline⟩

namespace Read
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message)
open IntlConstruction.Read (ascii)
open IntlOptions.Read (assertion throwing)

def value (k : Probe) (ts : Tokens) : Option Tokens := do
  match k with
  | .symbol => take [.word "Symbol",.lp,.rp] ts
  | _ =>
    let method : List Lexeme := match k with
      | .string => [.word "toString"]
      | .value => [.word "toString",.colon,.word "undefined",.comma,.word "valueOf"]
      | .hook => [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb]
      | .symbol => []
    take [.rc] (← throwing "Test262Error" (← take (.lc :: method) ts))

def expected : Probe → String
  | .symbol => "TypeError"
  | _ => "Test262Error"

def start (kind : Probe) (ts : Tokens) : Option (Service × Bool × Tokens) := do
  let (s,ts) ← assertion (expected kind) ts
  let arg::t ← take [.lp] ts | none
  guard (arg.lexeme = .word "undefined" ∨ arg.lexeme = .str (ascii "en"))
  return (s,arg.lexeme == .word "undefined",← take [.comma] t)

def close (ts : Tokens) : Option Tokens := do
  message (← take [.rp,.semi,.rc] ts)

def fresh (k : Probe) (ts : Tokens) : Option (Program × Tokens) := do
  let (s,omitted,t) ← start k ts
  let ⟨.word name,_⟩::⟨.colon,_⟩::t ← take [.lc,.word "type",.colon,
    .str (ascii "language"),.comma] t | none
  let t ← close (← take [.rc] (← value k t))
  return (⟨s,omitted,name,true⟩,t)

def same (k : Probe) (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "options",.dot] ts
  let ⟨.word name,_⟩::⟨.eq,_⟩::t := t | none
  let (s,omitted,t) ← start k (← take [.semi] (← value k t))
  let t ← close (← take [.word "options"] t)
  return (⟨s,omitted,name,false⟩,t)

def beginShared (ts : Tokens) : Option (Program × Tokens) := do
  let ⟨.word decl,_⟩::t := ts | none
  guard (decl = "const" ∨ decl = "var")
  let ⟨.word name,_⟩::⟨.colon,_⟩::t ← take [.word "options",.eq,.lc] t | none
  let (s,omitted,t) ← start .string (← take [.rc,.semi] (← value .string t))
  let t ← close (← take [.word "options"] t)
  return (⟨s,omitted,name,false⟩,t)
end Read
end JsProof.Test262.IntlConversion
