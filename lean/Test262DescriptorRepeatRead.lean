import Test262DescriptorRepeatRun
import Test262EnumerateOwnFlagRead

/-! The restricted return production preserves line terminators in
comments. Loose equality is a single contiguous token. The comparator
parameters are local and may shadow the outer snapshot names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DescriptorRepeat
open Values
open EnumerateOwnFlag (localName text endAssert)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ProtoRealm.Read (take name Reader)

def step (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '=', '=' :: '=' :: _ => Runtime.Lex.read false line c cs
  | '=', '=' :: tail => some (.symbol (.word "=="),tail)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    let (part,tail) ← step line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported descriptor comparison token"

def pair (a b k : String) (op : Lexeme) :=
  [.word a,.dot,.word k,op,.word b,.dot,.word k]

def comparator (ts : Tokens) : Option (String × Bool × Tokens) := do
  let (f,t) ← localName (← take [.word "function"] ts)
  let (a,t) ← name (← take [.lp] t)
  let (b,t) ← name (← take [.comma] t)
  guard (a != b)
  let ⟨.lp,false⟩::t ← take [.rp,.lc,.word "return"] t | none
  let (accessor,op,t) ←
    match take (pair a b "value" .same) t with
    | some t => some (false,Lexeme.same,t)
    | none => do
      let t ← take (pair a b "get" (.word "==")) t
      pure (true,Lexeme.word "==",t)
  let t ← take (.both::pair a b "enumerable" op) t
  let t ← if accessor then some t else take (.both::pair a b "writable" op) t
  let t ← take (.both::pair a b "configurable" op) t
  return (f,accessor,← take [.rp,.semi,.rc] t)

def small : Reader Nat
  | ⟨.number n,_⟩::t => do
    guard (n < 9007199254740992)
    return (n,t)
  | _ => none

def flag : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def bag (first : Option Nat) (ts : Tokens) : Option (String × Setup × Tokens) := do
  let (d,t) ← localName (← take [.word "var"] ts)
  let t ← take [.eq,.lc] t
  let (n,t) ←
    match first with
    | some _ => do small (← take [.word "value",.colon] t)
    | none => do
      let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc,.rc] t
      pure (0,t)
  let (e,t) ← flag (← take [.comma,.word "enumerable",.colon] t)
  let (w,t) ← if first.isSome then do
    flag (← take [.comma,.word "writable",.colon] t) else pure (false,t)
  let (c,t) ← flag (← take [.comma,.word "configurable",.colon] t)
  let action := match first with
    | none => Setup.getter e c
    | some v => Setup.assigned v n e w c
  return (d,action,← take [.rc,.semi] t)

def defineCall (o d : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (k,t) ← text (← take [.word "Object",.dot,.word "defineProperty",.lp,.word o,.comma] ts)
  return (k,← take [.comma,.word d,.rp,.semi] t)

def snapshot (o : String) (k : Text) (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← localName (← take [.word "var"] ts)
  return (x,← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word o,.comma,.str k,.rp,.semi] t)

def prepareRead (o : String) (accessor : Bool) (t : Tokens) :
    Option (Text × Setup × String × String × Tokens) := do
  if accessor then
    let (d,init,t) ← bag none t
    let (k,t) ← defineCall o d t
    let (a,t) ← snapshot o k t
    return (k,init,d,a,t)
  else
    let (k,t) ← text (← take [.word o,.lb] t)
    guard (k != Assignments.ascii "__proto__")
    let (n,t) ← small (← take [.rb,.eq] t)
    let (a,t) ← snapshot o k (← take [.semi] t)
    let (d,init,t) ← bag (some n) t
    return (k,init,d,a,t)

def parse (ts : Tokens) : Option Program := do
  let (f,accessor,t) ← comparator ts
  let (o,t) ← localName (← take [.word "var"] t)
  let (k,init,d,a,t) ← prepareRead o accessor (← take [.eq,.lc,.rc,.semi] t)
  let (k',t) ← defineCall o d t
  guard (k = k')
  let (b,t) ← snapshot o k t
  guard ([o,f,d,a,b].Nodup)
  let (expected,t) ← flag (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word f,.lp,.word a,.comma,.word b,.rp,.comma] t)
  let [] ← endAssert t | none
  return ⟨k,init,expected⟩

end JsProof.Test262.DescriptorRepeat
