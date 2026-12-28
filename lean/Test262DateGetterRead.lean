import Test262DateExpr

/-!
Keep the declaration order and every assertion. Date constructor
arguments can omit trailing calendar fields. Preserve the sign of zero
in the expected result for SameValue.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateGetter
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open TemporalLex (take word endTest string Tokens Reader)

inductive Argument where
  | now
  | invalid
  | millis (e : DateExpr.Expr)
  | fields (p : Parts)
  deriving Lean.ToExpr

inductive Expect where
  | numeric (e : Epoch)
  | negativeZero
  | typeName (s : Values.Text)
  deriving Lean.ToExpr

structure Row where
  arg : Argument
  method : Method
  expected : Expect
  deriving Lean.ToExpr

structure Program where
  decls : List DateExpr.Decl
  first : Row
  rest : List Row
  deriving Lean.ToExpr

namespace Parser
open DateExpr.Parser (signed expr variables)

def parts : List Int → Option Parts
  | [y,m] => some { year := y, month := m }
  | [y,m,d] => some { year := y, month := m, day := d }
  | [y,m,d,h] => some { year := y, month := m, day := d, hour := h }
  | [y,m,d,h,t] => some { year := y, month := m, day := d, hour := h, minute := t }
  | [y,m,d,h,t,s] => some { year := y, month := m, day := d, hour := h, minute := t, second := s }
  | [y,m,d,h,t,s,n] => some ⟨y,m,d,h,t,s,n⟩
  | _ => none

def fields : Nat → Reader (List Int)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (v,t) ← signed ts
    if let some s := take [.rp] t then return ([v],s)
    let (vs,s) ← fields n (← take [.comma] t)
    return (v::vs,s)

def argument (ts : Tokens) : Option (Argument × Tokens) := do
  let ts ← take [.word "new",.word "Date",.lp] ts
  if let some t := take [.rp] ts then return (.now,t)
  if let some t := take [.word "NaN",.rp] ts then return (.invalid,t)
  if let some (xs,t) := fields 7 ts then
    if let some p := parts xs then return (.fields p,t)
  let (e,t) ← expr ts
  return (.millis e,← take [.rp] t)

def expected (kind : Bool) (t : Tokens) : Option (Expect × Tokens) := do
  if kind then
    let (s,t) ← string t
    return (.typeName s,t)
  if let some t := take [.word "NaN"] t then return (.numeric .invalid,t)
  if let some t := take [.minus,.number 0] t then return (.negativeZero,t)
  let (n,t) ← signed t
  return (.numeric (.finite n),t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let kind := take [.word "typeof"] t
  let (arg,t) ← argument (kind.getD t)
  let (name,t) ← word (← take [.dot] t)
  let m ← Method.read name
  let (want,t) ← expected kind.isSome (← take [.lp,.rp,.comma] t)
  return (⟨arg,m,want⟩,← endTest t)

def rows : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (r,t) ← row ts
    return r::(← rows n t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (decls,t) ← DateExpr.Parser.variables ts.length ts
  let (r,t) ← Parser.row t
  return ⟨decls,r,← Parser.rows t.length t⟩

end JsProof.Test262.DateGetter
