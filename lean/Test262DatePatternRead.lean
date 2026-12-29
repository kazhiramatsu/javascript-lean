import Test262DatePatternRun

/-! The RegExp literal must end with a semicolon or an ASI boundary.
Flags and aliases of the two local bindings are outside the grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePattern
open Objects.Dates.Display (Style)
open RegExpSyntax (Literal)
open Lex (Tokens)

def lexAll (s : String) : JsProof.Result Tokens :=
  match RegExpScan.first s with
  | some t => .ok t
  | none => reject "syntax" "unsupported Date pattern token"

def name (x : String) :=
  Realm.scriptIdentifier x && !["Date","assert","RegExp","arguments","eval","undefined",
    "Infinity","NaN"].contains x

def header : Tokens → Option (String × String × Literal × List Lex.Kind)
  | ⟨.word "let",_,_⟩::⟨.word rx,_,_⟩::⟨.gt,_,_⟩::⟨.word source,_,_⟩::ts => do
    let tail ← match ts with
      | ⟨.semi,_,_⟩::rest => some rest
      | ⟨_,_,true⟩::_ => some ts
      | _ => none
    let ⟨.word "let",_,_⟩::⟨.word out,_,_⟩::rest := tail | none
    guard (name rx && name out && rx != out)
    let p ← RegExpSyntax.literal source
    guard p.flags.isEmpty
    return (rx,out,p,rest.map Lex.Token.kind)
  | _ => none

def input : List Lex.Kind → Option (Source × List Lex.Kind)
  | .decimal 0::rest => some (.zero,rest)
  | .text s::rest => some (.text s,rest)
  | _ => none

def expression (allowed : Style → Bool) : List Lex.Kind → Option (Source × Style × List Lex.Kind)
  | .word "new"::.word "Date"::.lp::ts => do
    let (s,.rp::.dot::.word methodName::.lp::.rp::tail) ← input ts | none
    let m ← DateDisplayRealm.style methodName
    guard (allowed m)
    return (s,m,tail)
  | _ => none

def call (allowed : Style → Bool) (rx out : String) : List Lex.Kind → Option (Row × List Lex.Kind)
  | .gt::.word receiver::.dot::.word "exec"::.lp::ts => do
    guard (receiver == rx)
    let (s,m,.rp::.semi::.word "assert"::.dot::.word compare::.lp::
      .word "null"::.comma::.word target::.rp::.semi::tail) ← expression allowed ts | none
    guard (target == out && (compare == "sameValue" || compare == "notSameValue"))
    return (⟨s,m,.matchResult (compare == "notSameValue")⟩,tail)
  | _ => none

def rest (allowed : Style → Bool) (rx out : String) : Nat → List Lex.Kind → Option (List Row)
  | _,[] => some []
  | k+1,.word "assert"::.dot::.word "sameValue"::.lp::.text expected::.comma::ts => do
    let (s,m,.rp::.semi::tail) ← expression allowed ts | none
    return ⟨s,m,.text expected⟩::(← rest allowed rx out k tail)
  | k+1,.word x::ts => do
    guard (x == out)
    let (a,t) ← call allowed rx out ts
    return a::(← rest allowed rx out k t)
  | _,_ => none

def read (allowed : Style → Bool) (ts : Tokens) : Option Program := do
  let (rx,out,p,ts) ← header ts
  let (first,ts) ← call allowed rx out ts
  return ⟨p,first::(← rest allowed rx out 4 ts)⟩

def parse := read independent

end JsProof.Test262.DatePattern
