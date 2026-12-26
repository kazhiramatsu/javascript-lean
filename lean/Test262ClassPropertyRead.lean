import Test262ClassProbe
import Test262ClassParse

/- This profile requires the pinned propertyHelper.js include. Plain
   class scripts remain under Classes.parse. Constructor and host special
   keys are outside the extended public-property fragment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithProperties
open Values

structure Reference where
  target : Target
  name : String
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Right where
  | literal (x : Datum)
  | read (r : Reference)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Step where
  | standard (s : Statement)
  | same (left : Reference) (right : Right)
  | write (left : Reference) (v : Datum)
  | probe (r : Request)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Script where
  classes : List ClassDecl
  statements : List Step
  deriving Repr, DecidableEq, Lean.ToExpr

private def ordinary (key : Text) : Bool :=
  !["name","length","prototype","constructor","caller","arguments"].any
    (fun name => (bytes name).map Char.toNat == key)

private def target (ts : Tokens) : Option (Target × Tokens) := do
  let (name,ts) ← word ts
  if let some ts := methodName "prototype" ts then
    guard (className name)
    return (⟨name,true⟩,ts)
  guard (className name || localName name)
  return (⟨name,false⟩,ts)

private def reference (ts : Tokens) : Option (Reference × Tokens) := do
  let (t,ts) ← target ts
  let (name,ts) ← word (← eat .dot ts)
  let some (.string k) := nameKey name | none
  guard (ordinary k)
  return (⟨t,name⟩,ts)

private def sameRead (ts : Tokens) : Option (Step × Tokens) := do
  let ts ← eat .lp (← methodName "sameValue" ts)
  let (left,ts) ← reference ts
  let ts ← eat .comma ts
  if let some (x,rest) := literal ts then return (.same left (.literal x),rest)
  let (right,ts) ← reference ts
  return (.same left (.read right),ts)

private def ownRead (ts : Tokens) : Option (Step × Tokens) := do
  let ts ← eat .bang (← eat .lp ts)
  let ts ← methodName "prototype" (← eat (.word "Object") ts)
  let ts ← methodName "call" (← methodName "hasOwnProperty" ts)
  let (t,ts) ← target (← eat .lp ts)
  let (key,ts) ← ownKey (← eat .comma ts)
  guard (ordinary key)
  return (.standard (.own t.name t.prototype key false),ts)

private def assertStep (ts : Tokens) : Option (Step × Tokens) := do
  if let some (s,rest) := assertion none ts then return (.standard s,rest)
  if let some out := sameRead ts then return out
  ownRead ts

private def label (name : String) (ts : Tokens) : Option Tokens := do
  eat .colon (← eat (.word name) ts)

private def booleanField (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (value,ts) ← word (← label name ts)
  guard (value == "true" || value == "false")
  return (value == "true",ts)

private def expected : Read (Option Datum)
  | ⟨.word "value",_⟩::ts => do
    let (v,ts) ← literal (← eat .colon ts)
    return (some v,← eat .comma ts)
  | ts => some (none,ts)

private def probeStep (ts : Tokens) : Option (Request × Tokens) := do
  let (t,ts) ← target (← eat .lp ts)
  let ⟨.text key,_⟩::ts ← eat .comma ts | none
  guard (ordinary key)
  let ts ← eat .lc (← eat .comma ts)
  let (value,ts) ← expected ts
  let (e,ts) ← booleanField "enumerable" ts
  let (c,ts) ← booleanField "configurable" (← eat .comma ts)
  let (w,ts) ← booleanField "writable" (← eat .comma ts)
  guard (c && w)
  let ts := (eat .comma ts).getD ts
  return (⟨t,key,value,e⟩,← eat .rp (← eat .rc ts))

private def steps (names : List String) (rev : List Step)
    (checked : Bool) : Nat → Tokens → Option (List Step)
  | _, [] => if checked then some rev.reverse else none
  | 0, _ => none
  | n+1, ⟨.semi,_⟩::ts => steps names rev checked n ts
  | n+1, ⟨.word "verifyProperty",_⟩::ts => do
    let (r,ts) ← probeStep ts
    steps names (.probe r::rev) true n (← terminate ts)
  | n+1, ⟨.word "assert",_⟩::ts => do
    let (s,ts) ← assertStep ts
    steps names (s::rev) checked n (← terminate (← assertionEnd ts))
  | n+1, ts => do
    if let some ((name,cls),ts) := newBinding ts then
      guard (!names.contains name)
      return ← steps (name::names) (.standard (.make name cls)::rev) checked n (← terminate ts)
    if let some ((name,i),ts) := iteratorBinding ts then
      guard (!names.contains name)
      return ← steps (name::names) (.standard (.iterator name i)::rev) checked n (← terminate ts)
    if let some (it,ts) := iteration ts then
      return ← steps names (.standard (.next it)::rev) checked n (← terminate ts)
    if let some (left,rest) := reference ts then
      if let some rest := eat .assign rest then
        let (v,rest) ← literal rest
        return ← steps names (.write left v::rev) checked n (← terminate rest)
    let (i,ts) ← readInvocation ts
    steps names (.standard (.effect i)::rev) checked n (← terminate ts)

private def program (rev : List ClassDecl) : Nat → Tokens → Option Script
  | 0, _ => none
  | n+1, ⟨.semi,_⟩::ts => program rev n ts
  | n+1, ts => do
    if let some (d,rest) := declaration none rev ts then
      return ← program (d::rev) n rest
    guard (!rev.isEmpty)
    let body ← steps [] [] false (ts.length+1) ts
    return ⟨rev.reverse,body⟩

def parse (ts : Tokens) : Option Script := program [] (ts.length+1) ts

end JsProof.Test262.Classes.WithProperties
