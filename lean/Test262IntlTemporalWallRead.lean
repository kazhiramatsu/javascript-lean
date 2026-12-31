import Test262IntlTemporalWallSyntax

/-!
Retain both substring operands and every part selector. The extra
third string argument on the last single text assertion is present
only there. Its evaluation produces a primitive ignored by assert.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWall
open Values (Text Number)
open Objects


open Intl.TemporalWall
open Intl.Options (ascii)
open IntlTemporalEra (Form)
open IntlDateFraction (take Reader arrow immediate)
open JsProof.Test262.Runtime (Lexeme)

inductive Assertion where
  | contains (yes no : Text)
  | field (key : Text) (source : Option Text) (x : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def scriptMessage (c : City) :=
  ascii (match c with
    | .apia => "day is calculated correctly, ignoring the Pacific/Apia timezone"
    | .la => "hour is calculated correctly with the America/Los_Angeles timezone")

def message (s : Site) := take [.comma,.str (scriptMessage s.city),.rp,.semi]

def query (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str t,_⟩::rest := ts | none
  return (t,rest)

def parts (m : Form) (s : Site) (ts : Tokens) : Option (Assertion × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "find_part",.lp] ts
  let t ← call m s t
  let (key,t) ← query (← take [.comma] t)
  let (source,t) ← if m.range then do
    let (side,t) ← query (← take [.comma] t)
    pure (some side,t)
    else pure (none,t)
  let (answer,t) ← query (← take [.rp,.comma] t)
  return (.field key source answer,← message s t)

def includes (key : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (x,t) ← query (← take [.word key,.dot,.word "includes",.lp] ts)
  return (x,← take [.rp] t)

def whole (m : Form) (s : Site) (ts : Tokens) : Option (Assertion × Tokens) := do
  let key := id s.kind s.city ++ "_result"
  let t ← call m s (← take [.word "const",.word key,.eq] ts)
  let (yes,t) ← includes key (← take [.semi,.word "assert",.lp] t)
  let (no,t) ← includes key (← take [.both,.bang] t)
  let t ← if !m.range && s == .time then take [.comma,.str (ascii "2:00 AM")] t else some t
  return (.contains yes no,← message s t)

def statements (m : Form) : List Site → Tokens → Option (List Assertion)
  | [],[] => some []
  | [],_ => none
  | s::rest,ts => do
    let (x,t) ← if m.parts then parts m s ts else whole m s ts
    return x::(← statements m rest t)

structure Program where
  form : Form
  assertions : List Assertion
  deriving Lean.ToExpr, Repr, DecidableEq

def parse (ts : Tokens) : Option Program := do
  let t ← initial ts
  if t.head?.any (fun x => decide (x.lexeme = .word "function")) then
    let (range,t) ← (helper false t).map (false,·) <|> (helper true t).map (true,·)
    return ⟨⟨range,true⟩,← statements ⟨range,true⟩ calls t⟩
  let (range,tests) ← (statements ⟨false,false⟩ calls t).map (false,·) <|>
    (statements ⟨true,false⟩ calls t).map (true,·)
  return ⟨⟨range,false⟩,tests⟩

def expected (m : Form) (s : Site) : Assertion :=
  if m.parts then .field s.city.field (if m.range then some s.city.side.name else none) s.desired
  else .contains s.seek s.avoid

def verify (p : Program) := decide (p.assertions = calls.map (expected p.form))

end JsProof.Test262.IntlTemporalWall
