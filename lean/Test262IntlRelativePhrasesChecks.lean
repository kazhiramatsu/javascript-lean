import Test262IntlRelativePhrasesAuto

/-!
The accepted substitution grammar has one active variable or
read-only data field per template. Computed exception lookups are
bound only in the appropriate auto scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values Objects


open Intl.Phrase
open Intl.Options (ascii)
open PromiseMethod (Reader take)
namespace Read

def sample : Reader Sample
  | ⟨.word "#fraction",_⟩::t => some (.fraction,t)
  | ⟨.number 0,_⟩::t => some (.zero,t)
  | ⟨.number 1,_⟩::t => some (.one,t)
  | ⟨.number 2,_⟩::t => some (.two,t)
  | ⟨.number 10,_⟩::t => some (.ten,t)
  | ⟨.number 1000,_⟩::t => some (.thousand,t)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::t => some (.minusZero,t)
  | ⟨.minus,_⟩::⟨.number 1,_⟩::t => some (.minusOne,t)
  | ⟨.minus,_⟩::⟨.number 2,_⟩::t => some (.minusTwo,t)
  | ⟨.minus,_⟩::⟨.number 10,_⟩::t => some (.minusTen,t)
  | ⟨.minus,_⟩::⟨.number 1000,_⟩::t => some (.minusThousand,t)
  | _ => none

def spelling : Sample → String
  | .fraction => "123456.78"
  | .thousand => "1000"
  | .ten => "10"
  | .two => "2"
  | .one => "1"
  | .zero => "0"
  | .minusZero => "-0"
  | .minusOne => "-1"
  | .minusTwo => "-2"
  | .minusTen => "-10"
  | .minusThousand => "-1000"

def argument (k : Table) := if k = .longEN then "unit" else "unitArgument"

def field (k : Table) (array : Bool) (x : Text) : Option (Option Form) := do
  if k = .longEN then
    guard (x = ascii "unit")
    return none
  if k = .shortEN then
    if x = ascii "singular" then return some .one
    guard (x = ascii "plural")
    return some .other
  if x = ascii "expected.one" then return some .one
  if x = ascii "expected.few" then return some .few
  if x = ascii "expected.many" then return some .many
  guard (array ∧ x = ascii "expected.other")
  return some .other

def expression (k : Table) (array : Bool) (x : Text) : Option PhraseExpr := do
  let skip := fun c : Nat => decide (c ≠ 36)
  let a := x.takeWhile skip
  let 36::123::xs := x.dropWhile skip | none
  let name := fun c : Nat => decide (c ≠ 125)
  let 125::b := xs.dropWhile name | none
  guard (b.all skip)
  let f ← field k array (xs.takeWhile name)
  return .template a f b

def value (k : Table) (array auto : Bool) : Reader PhraseExpr
  | ⟨.str s,_⟩::t => some (.fixed s,t)
  | ⟨.word "#template",_⟩::⟨.str s,_⟩::t => do
    return (← expression k array s,t)
  | ⟨.word "expected",_⟩::⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::t => do
    guard (auto ∧ ¬array ∧ n < 4)
    return (.access n,t)
  | _ => none

def record (k : Table) : Reader Field := fun ts => do
  let (ty,t) ← label "type" (← take [.lc] ts)
  let (v,t) ← value k true false (← take [.comma,literal "value",.colon] t)
  if let ⟨.rc,_⟩::u := t then return (⟨ty,v,false⟩,u)
  let t ← take [.comma,literal "unit",.colon,.word (argument k),.rc] t
  return (⟨ty,v,true⟩,t)

def conditional (auto : Bool) : Reader (Option Text) := fun ts => do
  if let ⟨.word "expected",_⟩::t := ts then
    guard auto
    let (key,t) ← string (← take [.lp] t)
    guard (key = [48] ∨ key = [49] ∨ key = [45,49])
    return (some key,← take [.comma,.word "unit",.comma] t)
  return (none,ts)

def expected (k : Table) (array auto : Bool) (q : Sample) : Reader Assertion := fun ts => do
  if array then
    let (key,t) ← conditional auto ts
    let (xs,t) ← elements .rb (record k) (ts.length+1) (← take [.lb] t)
    let t ← if key.isSome then take [.rp] t else some t
    let label := "formatToParts(" ++ spelling q ++ ", ${" ++ argument k ++ "})"
    return (.parts key xs,← take [.comma,.word "#template",literal label,.rp,.semi] t)
  let (x,t) ← value k false auto ts
  return (.string x,← take [.rp,.semi] t)

def check (k : Table) (array auto : Bool) : Reader Check := fun ts => do
  let intro : Words := if array then [.word "verifyFormatParts"]
    else [.word "assert",.dot,.word "sameValue"]
  let t ← take (intro ++ [.lp,.word "rtf",.dot,.word (method array),.lp]) ts
  let (q,t) ← sample t
  let t ← take [.comma,.word (argument k),.rp,.comma] t
  let (x,t) ← expected k array auto q t
  return (⟨q,x⟩,t)

end Read
end JsProof.Test262.IntlRelativePhrases
