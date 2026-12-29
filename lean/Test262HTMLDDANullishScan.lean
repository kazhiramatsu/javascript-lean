import Test262HTMLDDANullishRun
import Test262PrototypeGuardsTerms
import Test262PrototypeGlobalsTerms

/-! Lexical cuts only occur between complete statements. Continuations
start at a line separator, so no identifier, number, comment or punctuator
can continue across a cut. The supported template only occurs on
an assertion failure. Its two substitutions are fixed local identifiers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDANullish
open JsProof.Test262.Runtime (Tokens Token)

def read (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '?', '?' :: tail => do
    guard (!tail.head?.any (· == '='))
    return (.symbol (.word "??"),tail)
  | '?', '.' :: tail => do
    guard (!tail.head?.any (fun c => '0' ≤ c && c ≤ '9'))
    return (.symbol (.word "?."),tail)
  | '1', 'e' :: d :: tail => do
    guard ('0' ≤ d && d ≤ '5' && tail.head? == some ';')
    return (.symbol (.number (10^(d.toNat-48))),tail)
  | '`', _ => do
    let contents := bytes "expected ${expected} but got ${actual}`"
    guard (cs.take contents.length == contents)
    return (.symbol (.word "<diagnostic>"),cs.drop contents.length)
  | '|', _ | '&', _ | '^', _ | '=', _ | '!', _ | '<', _ | '>', _
  | '*', _ | '/', _ | '%', _ => BinaryScript.Lex.read line c cs
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Tokens → Option Tokens
  | _,_,[],rev => some rev.reverse
  | 0,_,_::_,_ => none
  | fuel+1,line,c::cs,rev => do
    let (p,tail) ← read line c cs
    scan fuel p.after tail (p.emit line rev)

inductive Scanned : Bool → List Char → Tokens → Tokens → Prop where
  | stop : Scanned line [] rev rev.reverse
  | more : read line c cs = some (p,tail) →
      Scanned p.after tail (p.emit line rev) ts → Scanned line (c::cs) rev ts

theorem scanned {fuel line input rev ts} (ok : scan fuel line input rev = some ts) :
    Scanned line input rev ts := by
  induction fuel generalizing line input rev with
  | zero =>
    cases input with
    | nil => cases ok; exact .stop
    | cons => cases ok
  | succ fuel ih =>
    cases input with
    | nil => cases ok; exact .stop
    | cons c cs =>
      rw [scan] at ok
      obtain ⟨⟨p,tail⟩,step,rest⟩ := Objects.Assign.bind_some_iff.mp ok
      exact .more step (ih rest)

def lexAll (s : String) := scan (bytes s).length true (bytes s) []
def terminal (ts : Tokens) : Bool :=
  match ts.reverse with
  | ⟨.semi,_⟩::_ | ⟨.rc,_⟩::_ => true
  | _ => false

def arrowLines : Tokens → Bool
  | ⟨.arrow,true⟩::_ => false
  | _::xs => arrowLines xs
  | [] => true

def safe (ts : Tokens) := terminal ts && arrowLines ts && PrototypeGuards.lines ts

theorem shortCircuitTokens (line : Bool) :
    read line '?' ['?','='] = none ∧ read line '?' ['.','1'] = none ∧
    read line '?' ['?'] = some (.symbol (.word "??"),[]) ∧
    read line '?' ['.'] = some (.symbol (.word "?."),[]) := ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.HTMLDDANullish
