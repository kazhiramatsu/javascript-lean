import Test262TemporalNowFields

/-!
An assertion is about the object just returned by the selected method.
Keep the expected constructor and value from the source independent of
the kind that will actually be allocated. A stored zone names a separate
constant from the two results of the explicit and implicit calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

inductive Claim where
  | instanceOf (f : Family)
  | literal (a : Field) (expected : Values.Text)
  | current
  | saved
  deriving Lean.ToExpr

inductive Program where
  | extensible (method : Option Now.Kind)
  | zoneType (expected : Values.Text)
  | display (expected : Values.Text)
  | proto (k : Now.Kind) (f : Family)
  | distinct
  | once (x : String) (k : Now.Kind) (tests : List Claim)
  | twice (saveZone : Bool) (k : Now.Kind) (first second : List Claim)
  deriving Lean.ToExpr

def Claim.check (k : Now.Kind) (saved : Bool) : Claim → Bool
  | .instanceOf f => decide (f = k.family)
  | .literal a s => a.enabled k && decide (a.result = .primitive (.text s))
  | .current => Field.zone.enabled k
  | .saved => saved && Field.zone.enabled k

def checks (k : Now.Kind) (saved : Bool) (xs : List Claim) :=
  !xs.isEmpty && xs.all (Claim.check k saved)

def check : Program → Bool
  | .extensible _ | .distinct => true
  | .display s => decide (TemporalBuiltin.Target.now.display = .primitive (.text s))
  | .zoneType s => decide (str "string" = .primitive (.text s))
  | .proto k f => decide (f = k.family)
  | .once _ k cs => checks k false cs
  | .twice saved k l r =>
    decide (k ≠ .instant) && checks k saved l && checks k saved r

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalLex.lexAll
namespace Read
open TemporalLex (Reader take word string endTest family)

def now : List Runtime.Lexeme := [.word "Temporal",.dot,.word "Now",.dot]
def zone := now ++ [.word "timeZoneId",.lp,.rp]
def same : List Runtime.Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def method : Reader Now.Kind := fun ts => do
  let (n,t) ← word (← take now ts)
  let some k := [Now.Kind.instant,.plainDate,.plainTime,.plainDateTime,.zonedDateTime].find?
    (fun k => k.name == n) | none
  return (k,t)

def call (explicit : Bool) (ts : Tokens) : Option (Now.Kind × Tokens) := do
  let (k,t) ← method ts
  return (k,← take (if explicit then [.lp,.word "undefined",.rp] else [.lp,.rp]) t)

def claim (x : String) (ts : Tokens) : Option (Claim × Tokens) := do
  if let some t := take [.word "assert",.lp,.word x,.word "instanceof"] ts then
    let (f,t) ← family t
    return (.instanceOf f,← endTest t)
  let (a,t) ← word (← take (same ++ [.word x,.dot]) ts)
  let t ← take [.comma] t
  if a == "timeZoneId" then
    if let some t := take zone t then return (.current,← endTest t)
    if let some t := take [.word "systemTimeZone"] t then return (.saved,← endTest t)
  let (s,t) ← string t
  guard (a == "calendarId" || a == "timeZoneId")
  return (.literal (if a == "calendarId" then .calendar else .zone) s,← endTest t)

def claims (x : String) (ts : Tokens) : Option (List Claim × Tokens) := do
  let (a,t) ← claim x ts
  let some (b,t) := claim x t | return ([a],t)
  let some (c,t) := claim x t | return ([a,b],t)
  return ([a,b,c],t)

def twice (saved : Bool) (ts : Tokens) : Option Program := do
  let first := "resultExplicit"
  let last := "resultImplicit"
  let (k,t) ← call true (← take [.word "const",.word first,.eq] ts)
  let (a,t) ← claims first (← take [.semi] t)
  let (q,t) ← call false (← take [.word "const",.word last,.eq] t)
  guard (k = q)
  let (b,[]) ← claims last (← take [.semi] t) | none
  return .twice saved k a b

def once (ts : Tokens) : Option Program := do
  let (x,t) ← word (← take [.word "const"] ts)
  guard (["d","t","instant","result","zdt","sample"].contains x)
  let (k,t) ← call false (← take [.eq] t)
  let (cs,[]) ← claims x (← take [.semi] t) | none
  return .once x k cs

def different (ts : Tokens) : Option Program := do
  let decl (x : String) : List Runtime.Lexeme :=
    [.word "var",.word x,.eq] ++ now ++ [.word "instant",.lp,.rp,.semi]
  let t ← take (decl "instant1" ++ decl "instant2" ++ [.word "assert",.dot,.word "notSameValue",
    .lp,.word "instant1",.comma,.word "instant2"]) ts
  let [] ← endTest t | none
  return .distinct

def single (ts : Tokens) : Option Program := do
  if let some t := take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp] ts then
    if let some t := take (now ++ [.word "timeZoneId",.rp]) t then
      let [] ← endTest t | none
      return .extensible none
    let (k,t) ← method t
    let [] ← endTest (← take [.rp] t) | none
    return .extensible (some k)
  let t ← take same ts
  if let some t := take ([.word "typeof"] ++ zone ++ [.comma]) t then
    let (s,t) ← string t
    let [] ← endTest t | none
    return .zoneType s
  if let some t := take [.word "String",.lp,.word "Temporal",.dot,.word "Now",.rp,.comma] t then
    let (s,t) ← string t
    let [] ← endTest t | none
    return .display s
  let (k,t) ← call false (← take [.word "Object",.dot,.word "getPrototypeOf",.lp] t)
  let (f,t) ← family (← take [.rp,.comma] t)
  let [] ← endTest (← take [.dot,.word "prototype"] t) | none
  return .proto k f
end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := TemporalLex.take
      ([.word "const",.word "systemTimeZone",.eq] ++ Read.zone ++ [.semi]) ts then
    return ← Read.twice true t
  Read.single ts <|> Read.once ts <|> Read.twice false ts <|> Read.different ts


end JsProof.Test262.TemporalNow
