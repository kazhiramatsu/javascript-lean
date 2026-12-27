import Test262AsyncElementsRich

/-!
Use the private name and string readers for the whole Script. A single
arrow must occur in code, on the same line as its preceding parameter.
Both halves retain all other tokens and their line terminator flags.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Classes

structure Input where
  before : PrivateGenerator.Tokens
  after : PrivateGenerator.Tokens
  deriving Repr, DecidableEq, Lean.ToExpr

private def punctuation : Char → Option Fields.Kind
  | '[' => some .lb
  | ']' => some .rb
  | '{' => some .lc
  | '}' => some .rc
  | '(' => some .lp
  | ')' => some .rp
  | ',' => some .comma
  | ';' => some .semi
  | '.' => some .dot
  | '=' => some .assign
  | '*' => some .star
  | '!' => some .bang
  | ':' => some .colon
  | _ => none

private def digits (n : Nat) : List Char → Nat × List Char
  | [] => (n,[])
  | c :: cs => if digit c then digits (n*10+(c.toNat-48)) cs else (n,c :: cs)

private def one (fuel : Nat) (line : Bool) (c : Char) (cs : List Char) :
    Option (PrivateGenerator.Token × List Char) := do
  if c = '#' then
    let (name,_,rest) ← PrivateGenerator.identifier fuel cs
    return (.hidden name line,rest)
  if c = '"' ∨ c = '\'' then
    let (s,rest) ← Text.quoted c cs
    return (.visible ⟨.text s,line⟩,rest)
  if digit c then
    if c = '0' then guard (!cs.head?.any digit)
    let (value,rest) := digits (c.toNat-48) cs
    guard (value ≤ 9007199254740991)
    guard (!rest.head?.any (fun x => idPart x || x == '.' || x == '\\' || x.toNat ≥ 128))
    return (.visible ⟨.natural value,line⟩,rest)
  if let some k := punctuation c then return (.visible ⟨k,line⟩,cs)
  let (name,escaped,rest) ← PrivateGenerator.identifier fuel (c :: cs)
  return (.visible ⟨if escaped then .escaped name else .word name,line⟩,rest)
private def lineComment : List Char → Option (List Char)
  | [] => some []
  | c :: cs =>
    if Elements.lineEnd c then some (c :: cs)
    else if c.toNat < 128 then lineComment cs else none

private def scan (line : Bool) (left : Option PrivateGenerator.Tokens) (rev : PrivateGenerator.Tokens) :
    Nat → List Char → Result Input
  | _, [] => do
    let some first := left | reject "unsupported-token" "expected an observer arrow"
    return ⟨first,rev.reverse⟩
  | 0, _ => reject "parser-limit" "class observer token limit"
  | n+1, '/' :: '*' :: cs => do
    let some (changed,rest) := Elements.block cs | reject "unsupported-comment" "block"
    scan (line || changed) left rev n rest
  | n+1, '/' :: '/' :: cs => do
    let some rest := lineComment cs | reject "unsupported-comment" "line"
    scan line left rev n rest
  | n+1, '=' :: '>' :: cs => do
    if left.isSome || line then reject "unsupported-token" "observer arrow boundary"
    else scan false (some rev.reverse) [] n cs
  | n+1, c :: cs => do
    if whitespace c then scan (line || Elements.lineEnd c) left rev n cs
    else
      let some (token,rest) := one n line c cs | reject "unsupported-token" "async class list"
      scan false left (token :: rev) n rest

def lexAll (body : String) : Result Input := scan false none [] body.utf8ByteSize (bytes body)

end JsProof.Test262.AsyncClassAll

/-!
All public forwarders agree on whether they are async functions or
getters returning private async generator functions. Class bodies may
also contain synchronous fields and ordinary or generator methods.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Classes

inductive Flavor where
  | method       -- return await this.#method(value)
  | generator    -- this.#method is obtained through a getter, then next
  deriving Repr, DecidableEq, Lean.ToExpr

structure Layout where
  flavor : Option Flavor := none
  members : PrivateGenerator.Members := {}
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  name : String
  argument : Datum
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Client where
  | direct (checks : List Fields.Check)
  | nested (entry : AsyncElements.Entry) (expected : Datum)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  kind : Flavor
  subject : PrivateGenerator.Subject
  observer : Client
  requests : List Call
  expected : List Datum
  deriving Repr, DecidableEq, Lean.ToExpr

def Layout.select (layout : Layout) (kind : Flavor) : Option Layout := do
  guard (layout.flavor.all (· == kind))
  return {layout with flavor := some kind}

def Layout.addForwarder (layout : Layout) (kind : Flavor) (getter : PrivateGenerator.Getter) :
    Option Layout := do
  let layout ← layout.select kind
  let k ← nameKey getter.name
  guard (Fields.ordinary k && !["m","m2","foo","bar"].contains getter.name)
  return {layout with members := {layout.members with getters := getter::layout.members.getters}}

def noBreak : PrivateGenerator.Tokens → Option PrivateGenerator.Tokens
  | .visible ⟨k,false⟩ :: rest => some (.visible ⟨k,false⟩ :: rest)
  | .hidden name false :: rest => some (.hidden name false :: rest)
  | _ => none

def takePrivate : List Fields.Kind → PrivateGenerator.Tokens → Option PrivateGenerator.Tokens
  | [], ts => some ts
  | k :: ks, ts => PrivateGenerator.eat k ts >>= takePrivate ks

def awaitBody (param : String) (gen : Bool) (ts : PrivateGenerator.Tokens) :
    Option PrivateGenerator.Tokens := do
  let ts ← noBreak (← PrivateGenerator.eat (.word (if gen then "yield" else "return")) ts)
  let ts ← if gen then PrivateGenerator.eat .star ts else some ts
  PrivateGenerator.close (← takePrivate [.word "await",.word param] ts)

def procedure (layout : Layout) (ts : PrivateGenerator.Tokens) :
    Option (Layout × PrivateGenerator.Tokens) := do
  let ts ← noBreak (← takePrivate [.word "static",.word "async"] ts)
  let star := PrivateGenerator.eat .star ts
  let kind := if star.isSome then Flavor.generator else .method
  if let .hidden label _ :: tail := star.getD ts then
    guard (label != "constructor")
    let .visible ⟨.word param,_⟩ :: tail ← PrivateGenerator.eat .lp tail | none
    guard (param == "value")
    let rest ← awaitBody param star.isSome (← takePrivate [.rp,.lc] tail)
    let next ← layout.select kind
    let methods := (⟨label,param⟩ : PrivateGenerator.Method) :: next.members.methods
    return ({next with members := {next.members with methods}},rest)
  guard star.isNone
  let .visible nameToken :: tail := ts | none
  let (name,[]) ← Fields.identName [nameToken] | none
  let tail ← noBreak (← takePrivate [.lp,.word "value",.rp,.lc,.word "return"] tail)
  let .hidden label _ :: rest ← takePrivate [.word "await",.word "this",.dot] tail | none
  let rest ← PrivateGenerator.close (← takePrivate [.lp,.word "value",.rp] rest)
  return (← layout.addForwarder .method ⟨name,label⟩,rest)

def members (layout : Layout) : Nat → PrivateGenerator.Tokens →
    Option (Flavor × PrivateGenerator.Members × Fields.Tokens)
  | _, .visible ⟨.rc,_⟩ :: rest => do
    let tag ← layout.flavor
    let m := layout.members.finish
    guard m.valid
    return (tag,m,← PrivateGenerator.visible rest)
  | 0, _ => none
  | n+1, .visible ⟨.semi,_⟩ :: ts => members layout n ts
  | n+1, ts => do
    if let some (next,rest) := procedure layout ts then return ← members next n rest
    if let some (getter,rest) := PrivateGenerator.getter ts then
      return ← members (← layout.addForwarder .generator getter) n rest
    let (m,rest) ← PrivateGenerator.ordinary layout.members ts
    members {layout with members := m} n rest

end JsProof.Test262.AsyncClassAll

/-!
Parse every argument, observation and continuation. Each array element
has one corresponding SameValue assertion, with its exact source index.
The handler of a detached inner chain is the local $DONE, whereas the
trailing outer handler must be the host binding.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Classes

def take : List Fields.Kind → Fields.Tokens → Option Fields.Tokens
  | [], ts => some ts
  | k::ks, ts => Fields.eat k ts >>= take ks

def literal (ts : Fields.Tokens) : Option (Datum × Fields.Tokens) := do
  let (v,ts) ← Fields.scalar ts
  return (← v.datum,ts)

def request (gen : Bool) (ts : Fields.Tokens) : Option (Call × Fields.Tokens) := do
  let (name,ts) ← Fields.identName (← take [.word "C",.dot] ts)
  let ts ← take (if gen then [.lp,.lb] else [.lp]) ts
  let (v,ts) ← literal ts
  let ts ← take (if gen then [.rb,.rp,.dot,.word "next",.lp,.rp] else [.rp]) ts
  return (⟨name,v⟩,ts)

def requests (gen : Bool) : Nat → Fields.Tokens → Option (List Call)
  | _, ⟨.rb,_⟩::ts => do
    let [] ← take [.rp,.dot,.word "then",.lp,.word "results"] ts | none
    return []
  | 0, _ => none
  | n+1, ts => do
    let (req,rest) ← request gen ts
    let tail ← if let some after := Fields.eat .comma rest then some after else do
      guard (rest.head?.any (fun t => t.kind == .rb))
      pure rest
    return req :: (← requests gen n tail)

def comparisons (gen : Bool) (idx : Nat) :
    List Call → Fields.Tokens → Option (List Datum × Fields.Tokens)
  | [], ts => some ([],ts)
  | _ :: rs, ts => do
    let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "results",
      .lb,.natural idx,.rb] ts
    let ts ← take (if gen then [.dot,.word "value",.comma] else [.comma]) ts
    let (x,ts) ← literal ts
    let (xs,rest) ← comparisons gen (idx+1) rs (← take [.rp,.semi] ts)
    return (x::xs,rest)

def close (nested : Bool) (ts : Fields.Tokens) : Option Unit := do
  let rest ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts
  if nested then AsyncElements.finish (← rest.mapM AsyncElements.wrapperToken)
  else guard rest.isEmpty

def initial (ts : PrivateGenerator.Tokens) :
    Option (Option AsyncElements.Entry × Bool × PrivateGenerator.Tokens) := do
  if let some ([],expr,e,rest) := AsyncElements.classPrefix ts then
    return (some e,expr,rest)
  if let some rest := takePrivate [.word "class",.word "C",.lc] ts then
    return (none,false,rest)
  let rest ← takePrivate [.word "var",.word "C",.assign,.word "class",.lc] ts
  return (none,true,rest)

def prelude (rev : List Fields.Check) : Nat → Fields.Tokens →
    Option (List Fields.Check × Fields.Tokens)
  | 0, _ => none
  | n+1, ts => do
    if let some (check,rest) := Fields.check ts then
      return ← prelude (check :: rev) n rest
    guard (rev.any Fields.Check.descriptor)
    return (rev.reverse,ts)

def observer (e : Option AsyncElements.Entry) (ts : Fields.Tokens) :
    Option (Client × Fields.Tokens) := do
  match e with
  | none =>
    let rest ← take [.word "var",.word "c",.assign,.word "new",.word "C",.lp,.rp,.semi] ts
    let (checks,tail) ← prelude [] 64 rest
    return (.direct checks,tail)
  | some entry =>
    let (head,tail) ← AsyncElements.collect true [] ts
    let (expected,[]) ← AsyncElements.callback entry (← AsyncElements.beforeCall entry head) | none
    return (.nested entry expected,tail)

def parse (input : Input) : Option Program := do
  let (entry,expr,ts) ← initial input.before
  let start : Layout := { members := { publicMethods := entry.toList.map AsyncElements.Entry.member } }
  let (kind,ms,tail) ← members start 64 ts
  if entry.isSome then guard (ms.fields.isEmpty && ms.publicMethods.length == 1)
  let rest ← if expr then Fields.statementEnd tail else some ((Fields.eat .semi tail).getD tail)
  let (client,rest) ← observer entry rest
  let ts ← take [.word "Promise",.dot,.word "all",.lp,.lb] rest
  let gen := kind == .generator
  let reqs ← requests gen 24 ts
  guard (!reqs.isEmpty)
  let ts ← Fields.eat .lc (← PrivateGenerator.visible input.after)
  let (values,tail) ← comparisons gen 0 reqs ts
  close entry.isSome tail
  return ⟨kind,⟨"C",expr,ms,"c"⟩,client,reqs,values⟩

end JsProof.Test262.AsyncClassAll
