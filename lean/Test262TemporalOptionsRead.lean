import Test262TemporalOptionsSyntax

/-!
Identify the variable in the diagnostic separately from the value
in the call. A named loop, an inline list and a direct string argument
have distinct syntax. The receiver and other operand must refer to
the original declarations in the order present in the call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOptions
open Objects Objects.Temporal
open Objects.Temporal.Options (Field Kind Step Group First Decision)
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Values (Text)

open TemporalLex (Reader take word string)
open TemporalConstruct (construct)

def fields : List Options.Field :=
  [.smallestUnit,.largestUnit,.unit,.roundingMode,.calendarName,.fractionalSecondDigits,
   .offset,.timeZoneName,.overflow,.disambiguation]

def field (s : String) := fields.find? (fun f => f.name == s)

def scope (key : Options.Field) := fields.idxOf key + 1

def message : Nat → Nat → List Char → Option (Nat × List Char)
  | _,_,[] | 0,_,_ => none
  | _+1,n,'`'::cs => some (n,cs)
  | fuel+1,n,'$'::'{'::cs => do
    let name := String.ofList (cs.takeWhile idPart)
    let '}'::tail := cs.dropWhile idPart | none
    let f ← field name
    guard (n = 0 ∨ n = scope f)
    message fuel (scope f) tail
  | fuel+1,n,c::cs =>
    if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127
    then message fuel n cs else none

def lexAll (s : String) : Result Tokens :=
  let fuel := s.utf8ByteSize+1
  match TemporalInvalid.scanWith (message fuel 0) fuel false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported option test token"

namespace Read

def binding (ts : Tokens) : Option (Fixture × Tokens) := do
  let (x,t) ← word (← take [.word "const"] ts)
  guard (["earlier","later","duration","time","datetime","instant","yearmonth","date","monthday"].contains x)
  let (inp,t) ← construct (← take [.eq] t)
  return (⟨x,inp⟩,← take [.semi] t)

def strings : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← string ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← strings n (← take [.comma] t)
    return (x::xs,t)

def loop (ts : Tokens) : Option (Options.Field × List Text × Tokens) := do
  let (xs,t) ← if let some t := take [.word "const"] ts then do
      let (label,t) ← word t
      guard (["badValues","invalidValues"].contains label)
      let (xs,t) ← strings 40 (← take [.eq,.lb] t)
      pure (some (label,xs),← take [.semi] t)
    else pure (none,ts)
  let (name,t) ← word (← take [.word "for",.lp,.word "const"] t)
  let key ← field name
  let t ← take [.word "of"] t
  let (args,t) ← match xs with
    | some (label,items) => do pure (items,← take [.word label] t)
    | none => do strings 40 (← take [.lb] t)
  return (key,args,← take [.rp,.lc] t)

def operation (name : String) : Option TemporalInvalid.Op :=
  match name with
  | "since" => some .since
  | "until" => some .until
  | "round" => some .round
  | "total" => some .total
  | "toString" => some .stringify
  | _ => none

def target (a : Fixture) (b : Option Fixture) (ts : Tokens) : Option (Bool × TemporalInvalid.Op × Tokens) := do
  let (name,t) ← word ts
  let (key,t) ← word (← take [.dot] t)
  let op ← operation key
  let t ← take [.lp] t
  let first := name == a.name
  if let some b := b then
    guard (a.name ≠ b.name ∧ (first = true ∨ name = b.name))
    guard (op = .since ∨ op = .until)
    return (first,op,← take [.word (if first then b.name else a.name),.comma] t)
  guard first
  return (first,op,t)

def arg (k : Options.Field) (ts : Tokens) : Option (Request × Tokens) := do
  if let some t := take [.word k.name] ts then return (⟨k,.shorthand⟩,t)
  let t ← take [.lc] ts
  let small := take [.word "smallestUnit",.colon,.str (Options.ascii "microsecond"),.comma] t
  let t ← take [.word k.name,.rc] (small.getD t)
  return (⟨k,if small.isSome then .microseconds else .literal⟩,t)

def finish (k : Options.Field) (ts : Tokens) : Option Tokens := do
  let t ← take [.rp] ts
  if let some t := take [.comma] t then
    let t ← take [.word (TemporalInvalid.tag (scope k))] t <|> TemporalInvalid.message 0 t
    return ← take [.rp,.semi,.rc] t
  take [.rp,.semi,.rc] t

end Read

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← Read.binding ts
  let next := Read.binding t
  let b := next.map Prod.fst
  let t := (next.map Prod.snd).getD t
  let loop := Read.loop t
  let args := match loop with | none => t | some (_,_,t) => t
  let (false,t) ← TemporalInvalid.Read.beginAssert args | none
  let (first,op,t) ← Read.target a b t
  if let some (k,xs,_) := loop then
    let (r,t) ← Read.arg k t
    let [] ← Read.finish k t | none
    return ⟨a,b,first,op,r,.array xs⟩
  let (name,t) ← word (← take [.lc] t)
  let k ← field name
  let (x,t) ← string (← take [.colon] t)
  let [] ← take [.rc,.rp,.rp,.semi] t | none
  return ⟨a,b,first,op,⟨k,.literal⟩,.once x⟩

end JsProof.Test262.TemporalOptions
