import Test262NumericGuardsRun

/-!
The reader accepts a nonempty sequence of strict comparison guards and
an optional final sameValue assertion. Calls in unreachable branches
must still parse in full. Arbitrary interpolated failure code is refused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericGuards
open JsProof.Values JsProof.Objects
open NumericPrefix (Call Probe Policy Expected Invoked)

def lex := NumericPrefix.lex

namespace Read
open NumericPrefix.Read (invoke expected row Parser)

-- This is the entire body of the alternate path. The shared scanner
-- enforces the no-LineTerminator rule after throw.
def failure (first : Call) : Tokens → Option Tokens
  | .raw .rp::.raw .lc::.raw (.word "throw")::.raw (.word "new")::
    .raw (.word "Test262Error")::.raw .lp::.raw (.str _)::.raw .plus::.raw .lp::ts => do
    let (again,.raw .rp::.raw .rp::.raw .semi::.raw .rc::t) ← invoke .floating ts | none
    guard (again = first)
    return t
  | _ => none

def branch : Parser Probe
  | .raw (.word "if")::.raw .lp::ts => do
    let (first,.different::t) ← invoke .floating ts | none
    let (rhs,u) ← expected .floating t
    return (⟨first,rhs⟩,← failure first u)
  | _ => none

def list : Nat → Tokens → Option Program
  | _,[] => some ⟨[],none⟩
  | 0,_ => none
  | n+1,ts => do
    if let .raw (.word "assert")::_ := ts then
      let (q,[]) ← row .floating ts | none
      return ⟨[],some q⟩
    let (q,t) ← branch ts
    let a ← list n t
    return ⟨q::a.guards,a.last⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let .raw (.word "if")::_ := ts | none
  Read.list ts.length ts

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Correct p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

theorem Pass.trace (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      ∀ policy steps result, Executes policy p.guards p.last steps result ↔
        steps = itinerary p.guards p.last ∧ result = .undef := by
  obtain ⟨ts,p,spelling,read,_,proved⟩ := ok
  refine ⟨ts,p,spelling,read,fun pol _ _ => ⟨Executes.exact,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact proved pol

end JsProof.Test262.NumericGuards
