import Test262DateSetGridRun
import Test262DateAppearanceRead

/-!
Only two nested counted loops or a direct counted loop. Require the
actual array receiver in slice, apply, the overwrite and both messages.
Bindings are pairwise fresh. Do not insert semicolons or merge postfix
increments separated from their names by a line terminator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DateSetGrid
open Objects.Dates Objects.Dates.NonFinite
open JsProof.Test262.Runtime (Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text)
open ArrayLengthRestore (natural itemsAfter same)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '<','='::_ | '<','<'::_ | '<','!'::_ => none
  | '<',cs => some (.symbol (.word "<"),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lexAll (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "dateSetGrid" "unsupported Date loop token"

def binding (used : List String) : Reader String := fun ts => do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (x != "NaN" && x != "Infinity" && x != "Date" && !used.contains x)
  pure (x,← take [.eq] t)

def value : Reader Bad
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.positive,t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.negative,t)
  | _ => none

def values : Nat → Reader (List Bad)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← value t
    match t with
    | ⟨.rb,_⟩::t => pure ([x],t)
    | ⟨.comma,_⟩::t =>
      let (xs,t) ← values n t
      pure (x::xs,t)
    | _ => none

def forLoop (array : String) (used : List String) : Reader String := fun t => do
  let (x,t) ← binding used (← take [.word "for",.lp] t)
  let ⟨.increment,false⟩::t ← take [.number 0,.semi,.word x,.word "<",.word array,
    .dot,.word "length",.semi,.word x] t | none
  pure (x,← take [.rp,.lc] t)

def target (name : String) : Reader Method := fun ts => do
  let (s,t) ← word (← take [.word name,.dot] ts)
  let m ← Method.read s
  guard (m.name == s && m.setter && m.listed)
  pure (m,t)

def message (array : String) (direct : Option String) : Reader Message := fun ts => do
  let (n,t) ← match ts with
    | ⟨.word "NaN",_⟩::t => some (Values.Number.nan,t)
    | t => do
      let (n,t) ← natural t
      pure (Values.Number.ofNat n,t)
  let (left,t) ← text (← take [.comma] t)
  let t ← take [.plus,.word array] t
  let (delim,t) ← match direct with
    | some x => do pure ([],← take [.lb,.word x,.rb] t)
    | none => do
      let (d,t) ← text (← take [.dot,.word "join",.lp] t)
      pure (d,← take [.rp] t)
  let (right,t) ← text (← take [.plus] t)
  pure (⟨n,left,delim,right⟩,← take [.rp,.semi] t)

def finish (array date result : String) (direct : Option String) : Reader (Message × Message) :=
  fun ts => do
    let (out,t) ← message array direct (← take [.word result,.comma] (← same ts))
    let (slot,t) ← message array direct (← take [.word date,.dot,.word "getTime",.lp,.rp,
      .comma] (← same t))
    pure ((out,slot),t)

def makeDate (used : List String) (ts : Tokens) : Option (String × Input × Tokens) := do
  let (x,t) ← binding used ts
  let (p,t) ← DateAppearance.instanceOf DateAppearance.calendar t
  pure (x,p,← take [.semi] t)

def parseDirect (array : String) (ts : Tokens) : Option Program := do
  let (bad,t) ← values 4 ts
  let (j,t) ← forLoop array [array] (← take [.semi] t)
  let (date,p,t) ← makeDate [j,array] t
  let (result,t) ← binding [date,j,array] t
  let (m,t) ← target date t
  let t ← take [.lp,.word array,.lb,.word j,.rb,.rp,.semi] t
  let ((out,slot),t) ← finish array date result (some j) t
  let [] ← take [.rc] t | none
  return ⟨none,bad,p,m,out,slot⟩

def parseGrid (source : String) (ts : Tokens) : Option Program := do
  let (xs,t) ← itemsAfter 4 ts
  let (array,t) ← binding [source] (← take [.semi] t)
  let (bad,t) ← values 4 (← take [.lb] t)
  let (i,t) ← forLoop source [source,array] (← take [.semi] t)
  let (j,t) ← forLoop array [i,source,array] t
  let (date,p,t) ← makeDate [i,j,source,array] t
  let (slice,t) ← binding [date,i,j,source,array] t
  let t ← take [.word source,.dot,.word "slice",.lp,.number 0,.comma,.word i,.plus,.number 1,
    .rp,.semi,.word slice,.lb,.word i,.rb,.eq,.word array,.lb,.word j,.rb,.semi] t
  let (result,t) ← binding [slice,date,i,j,source,array] t
  let (m,t) ← target date t
  let t ← take [.dot,.word "apply",.lp,.word date,.comma,.word slice,.rp,.semi] t
  let ((out,slot),t) ← finish slice date result none t
  let [] ← take [.rc,.rc] t | none
  return ⟨some xs,bad,p,m,out,slot⟩

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← binding [] ts
  let t ← take [.lb] t
  match t with
  | ⟨.number _,_⟩::_ => parseGrid first t
  | _ => parseDirect first t

end JsProof.Test262.DateSetGrid
