import Test262TemporalDayEdgeNumbers

/-!
Read each assignment before its assertion and resolve only the currently bound receiver and options. A saved constant flows through two names before construction. The newline restriction on zero-parameter arrows applies even across comments.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)

inductive Action where
  | hours
  | start (same : Bool)
  | setTime (arg : Option Text)
  | round
  deriving Lean.ToExpr

structure Row where
  ns : Expr
  zone : Text
  action : Action
  deriving Lean.ToExpr

def Row.receiver (r : Row) : Receiver := ⟨r.ns.value,r.zone⟩

inductive Binding where
  | repeated
  | constant
  | saved
  deriving Lean.ToExpr

structure Program where
  binding : Binding
  options : Option Bag
  rows : List Row
  deriving Lean.ToExpr

namespace Read

def options : Reader Bag := fun ts => do
  let t ← take [.word "var",.word "roundTo",.eq,.lc] ts
  let (xs,t) ← TemporalPrecision.Read.entries [] 9 t
  return (.literal xs,← take [.semi] t)

def argument : Reader (Option Text) := fun ts => do
  if let some t := take [.rp] ts then return (none,t)
  let (s,t) ← string ts
  let [_,_,58,_,_] := s | none
  return (some s,← take [.rp] t)

def operation (opts : Option Bag) : Reader Action := fun ts => do
  let (op,t) ← word ts
  match op with
  | "startOfDay" => return (.start false,← take [.lp,.rp] t)
  | "hoursInDay" => return (.hours,t)
  | "round" =>
    guard opts.isSome
    return (.round,← take [.lp,.word "roundTo",.rp] t)
  | "withPlainTime" =>
    let (x,t) ← argument (← take [.lp] t)
    return (.setTime x,t)
  | _ => none

def assertion (name : String) (opts : Option Bag) : Reader Action := fun ts => do
  let t ← take [.word "assert"] ts
  if let some t := take [.lp] t then
    return (.start true,← take [.word name,.dot,.word "startOfDay",.lp,.rp,.dot,
      .word "equals",.lp,.word name,.rp,.rp,.semi] t)
  let u ← arrow (← take [.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t)
  let (action,u) ← operation opts (← take [.word name,.dot] u)
  if let some v := take [.comma] u then
    let (_,v) ← string v
    return (action,← take [.rp,.semi] v)
  return (action,← take [.rp,.semi] u)

def row (name : String) (alias : Option Expr) (opts : Option Bag) : Reader (Row × Option Bag) := fun ts => do
  let t ← take [.word name,.eq,.word "new",.word "Temporal",.dot,.word "ZonedDateTime",.lp] ts
  let (e,t) ← match alias with
    | none => expression t
    | some n => do pure (n,← take [.word "epochNs"] t)
  let (zone,t) ← string (← take [.comma] t)
  let t ← take [.rp,.semi] t
  let (opts,t) ← if alias.isSome then do
      let (b,t) ← options t
      pure (some b,t)
    else pure (opts,t)
  let (act,t) ← assertion name opts t
  return ((⟨e,zone,act⟩,opts),t)

def list (opts : Option Bag) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let ((r,_),t) ← row "zdt" none opts t
    return r :: (← list opts fuel t)

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "const"] ts then
    let ((x,_),[]) ← Read.row "z" none none t | none
    return ⟨.constant,none,[x]⟩
  if let some t := take [.word "var",.word "nsMaxInstant",.eq] ts then
    let (x,t) ← expression t
    let t ← take [.semi,.word "var",.word "epochNs",.eq,.word "nsMaxInstant",.semi,.word "var"] t
    let ((r,opts),[]) ← Read.row "zdt" (some x) none t | none
    return ⟨.saved,opts,[r]⟩
  let (opts,t) := match Read.options ts with
    | none => (none,ts)
    | some (b,t) => (some b,t)
  let t ← take [.word "var",.word "zdt",.semi] t
  return ⟨.repeated,opts,← Read.list opts 32 t⟩

end JsProof.Test262.TemporalDayEdge
