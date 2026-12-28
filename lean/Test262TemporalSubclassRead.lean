import Test262TemporalSubclassRuns

/-!
Parse the helper shape, constructor arguments, operation, data-only
options and callback in one pass. Preserve BigInt literals and enforce
the arrow's line restriction. The source controls all expected values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Parser
open TemporalLex (take string word family name arrow Reader)
open TemporalConstruct (literal)

def init : Nat → Reader (List Literal)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (a,t) ← literal ts
    if let some t := take [.rb] t then return ([a],t)
    let (xs,t) ← init n (← take [.comma] t)
    return (a::xs,t)

def properties : Nat → Reader (List (String × Literal))
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (k,t) ← word ts
    let (v,t) ← literal (← take [.colon] t)
    if let some t := take [.rc] t then return ([(k,v)],t)
    let (xs,t) ← properties n (← take [.comma] t)
    return ((k,v)::xs,t)

def argument (ts : Tokens) : Option (Argument × Tokens) := do
  let t ← take [.lb] ts
  if let some t := take [.rb] t then return (.empty,t)
  if let some t := take [.lc] t then
    let (xs,t) ← properties 2 t
    return (.bag xs,← take [.rb] t)
  let (x,t) ← literal t
  return (.scalar x,← take [.rb] t)

def inputs (method : String) (ts : Tokens) : Option (Option (List Literal) × Tokens) := do
  if method = "checkSubclassingIgnoredStatic" then return (none,ts)
  guard (method = "checkSubclassingIgnored")
  let (xs,t) ← init 11 (← take [.lb] ts)
  return (some xs,← take [.comma] t)

def request (ts : Tokens) : Option (Request × Tokens) := do
  let (helper,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let (f,t) ← family (← take [.lp] t)
  let (a,t) ← inputs helper (← take [.comma] t)
  let (m,t) ← name t
  let (arg,t) ← argument (← take [.comma] t)
  let t ← arrow (← take [.comma,.lp,.word "result",.rp] t)
  return (⟨f,a,m,arg⟩,t)

/-- SameValue distinguishes +0 and -0. Numeric fields here are
    canonical positive zeros when their mathematical value is zero. -/
def expected : Reader Literal
  | ⟨.js .minus,_⟩::⟨.js (.number 0),_⟩::_ => none
  | ts => literal ts

def many : Nat → Reader (List Literal)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    let (x,t) ← expected (← take [.comma] ts)
    let (xs,t) ← many n t
    return (x::xs,t)

def helper (ts : Tokens) : Option (Expect × Tokens) := do
  let (k,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List TemporalHelpers.Helper := [.duration,.date,.dateTime,.time,.monthDay,.yearMonth]
  let fn ← methods.find? (fun h => h.name == k)
  let (xs,t) ← many fn.arity (← take [.lp,.word "result"] t)
  return (.helper fn xs,← take [.rp] t)

def field (k : String) (ts : Tokens) : Option (Literal × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,.word k,.comma] ts
  let (x,t) ← expected t
  let (_,t) ← string (← take [.comma] t)
  return (x,← take [.rp] t)

def integer (k : String) (ts : Tokens) : Option (Int × Tokens) := do
  let (.integer n,t) ← field k ts | none
  guard (decide (n.natAbs ≤ 2^53))
  return (n,← take [.semi] t)

def natural (k : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← integer k ts
  guard (0 ≤ n)
  return (n.toNat,t)

def civil (ns : Int) (t : Tokens) : Option (Expect × Tokens) := do
  let (year,t) ← integer "year" t
  let (month,t) ← natural "month" t
  let (day,t) ← natural "day" t
  let (hour,t) ← natural "hour" t
  let (minute,t) ← natural "minute" t
  let (second,t) ← natural "second" t
  let (millisecond,t) ← natural "millisecond" t
  let (microsecond,t) ← natural "microsecond" t
  let (nanosecond,t) ← natural "nanosecond" t
  let d : Date := ⟨year,month,day⟩
  let time : Time := ⟨hour,minute,second,millisecond,microsecond,nanosecond⟩
  if let some t := take [.rc] t then return (.civil ns d time none,t)
  let (.text s,t) ← field "calendarId" t | none
  return (.civil ns d time (some s),← take [.semi,.rc] t)

def callback (ts : Tokens) : Option (Expect × Tokens) := do
  if let some t := take [.lc] ts then
    if let some (.helper fn fields,t) := helper t then
      let t ← take [.semi] t
      if let some t := take [.rc] t then return (.helper fn fields,t)
      let (.text cal,t) ← field "calendarId" t | none
      return (.dated fn fields cal,← take [.semi,.rc] t)
    let (.big n,t) ← field "epochNanoseconds" t | none
    let t ← take [.semi] t
    if let some t := take [.rc] t then return (.epoch n,t)
    return ← civil n t
  if let some (.big n,t) := field "epochNanoseconds" ts then return (.epoch n,t)
  helper ts

end Parser

def read (ts : Tokens) : Option Program := do
  let (q,t) ← Parser.request ts
  let (e,t) ← Parser.callback t
  let [] ← TemporalLex.take [.comma,.rp,.semi] t | none
  return ⟨q,e⟩

def parse (ts : Tokens) : Option Program :=
  match read ts with
  | none => none
  | some p =>
    if key "prototype" ≠ key p.request.method ∧ key p.request.method ≠ key "constructor"
    then some p else none

theorem separate {ts p} (ok : parse ts = some p) : Separate p.request := by
  unfold parse at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
      assumption
    · cases ok

end JsProof.Test262.TemporalSubclass
