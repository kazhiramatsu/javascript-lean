import Test262ClassFreshSyntax

/-!
Private receivers, method parameters and an explicitly captured outer
receiver have different syntax. A method body has at most one action.
The setter forms preserve both the assigned value and a possible write
to a public backing property.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

namespace Read

def take : List Kind → Tokens → Option Tokens
  | [], ts => some ts
  | k :: ks, ts => do take ks (← eat k ts)

def noLine (ts : Tokens) : Option Tokens := do
  let t :: _ := ts | none
  guard (!t.line)
  return ts

def idOK (x : String) : Bool :=
  Realm.available x || className x || ["C1","C2","Outer","Inner"].contains x

def variableName (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (idOK x)
  return (x,rest)

def keyOK (x : String) : Bool :=
  !Realm.names.contains x && !["constructor","prototype","call","apply","bind",
    "length","name","caller","arguments","static","get","set"].contains x

def publicName (ts : Tokens) : Option (String × Tokens) := do
  let (key,rest) ← word ts
  guard (keyOK key)
  return (key,rest)

def param (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (Realm.available x)
  return (x,rest)

def parameters (ts : Tokens) : Option (List String × Tokens) := do
  let ts ← eat .lp ts
  if let some rest := eat .rp ts then return ([],rest)
  let (a,ts) ← param ts
  if let some rest := eat .rp ts then return ([a],rest)
  let (b,ts) ← param (← eat .comma ts)
  guard (a != b)
  if let some rest := eat .rp ts then return ([a,b],rest)
  let (c,ts) ← param (← eat .comma ts)
  guard (c != a && c != b)
  return ([a,b,c],← eat .rp ts)

def index (key : String) : List String → Option Nat
  | [] => none
  | a :: rest => if a == key then some 0 else (index key rest).map (·+1)

def rhs (params : List String) (ts : Tokens) : Option (RHS × Tokens) := do
  if let some (d,rest) := literal ts then return (.value d,rest)
  let (x,rest) ← word ts
  return (.parameter (← index x params),rest)

def target (params : List String) (capture : Option String) (s : String) : Option Target := do
  if s == "this" then return .receiver
  if let some i := index s params then return .argument i
  guard (capture == some s)
  return .captured

def operation (params : List String) (ts : Tokens) : Option (Operation × Tokens) := do
  if let some tail := take [.lp,.rp] ts then return (.invoke none,tail)
  if let some tail := take [.dot,.word "call",.lp] ts then
    let (x,tail) ← word tail
    return (.invoke (some (← index x params)),← eat .rp tail)
  if let some tail := eat .assign ts then
    let (r,tail) ← rhs params tail
    return (.write r,tail)
  return (.read,ts)

def action (params : List String) (capture : Option String) (returns : Bool)
    (ts : Tokens) : Option (Body × Tokens) := do
  let (name,ts) ← word ts
  let ⟨.hidden key,_⟩::ts ← eat .dot ts | none
  let source ← target params capture name
  let (op,rest) ← operation params ts
  return (.access ⟨source,key,op,returns⟩,rest)

def simpleBody (role : Role) (isHidden : Bool) (params : List String)
    (capture : Option String) (ts : Tokens) : Option (Body × Tokens) := do
  if let some ts := eat (.word "throw") ts then
    let rest ← take [.word "new",.word "Test262Error",.lp,.rp] (← noLine ts)
    return (.harness,rest)
  let opt := eat (.word "return") ts
  let ts ← if let some xs := opt then noLine xs else some ts
  if opt.isSome then
    if let some (d,tail) := literal ts then return (.constant d,tail)
    if let some (x,tail) := word ts then
      if params == [x] && (eat .dot tail).isNone then return (.argument,tail)
  if !isHidden then return ← action params capture opt.isSome ts
  if opt.isSome then
    if let some tail := take [.word "super",.dot] ts then
      let (key,tail) ← publicName tail
      return (.parent key,← take [.lp,.rp] tail)
    let (key,tail) ← publicName (← take [.word "this",.dot] ts)
    return (.data key,tail)
  guard (role == .setter)
  let [arg] := params | none
  let (key,tail) ← publicName (← take [.word "this",.dot] ts)
  let tail ← eat .assign tail
  if let some xs := eat (.word arg) tail then return (.save key,xs)
  let (other,tail) ← publicName (← take [.word "super",.dot] tail)
  return (.saveParent key other,← take [.lp,.word arg,.rp] tail)

def methodBody (role : Role) (hidden : Bool) (args : List String)
    (capture : Option String) (ts : Tokens) : Option (Body × Tokens) := do
  let ts ← eat .lc ts
  if let some rest := eat .rc ts then return (.constant .undef,rest)
  let (body,rest) ← simpleBody role hidden args capture ts
  return (body,← eat .rc (← terminate rest))

def head (ts : Tokens) : Option ((String × Bool × Role) × Tokens) :=
  match ts with
  | ⟨.word "get",_⟩::⟨.hidden key,_⟩::rest => some ((key,true,.getter),rest)
  | ⟨.word "set",_⟩::⟨.hidden key,_⟩::rest => some ((key,true,.setter),rest)
  | ⟨.hidden key,_⟩::rest => some ((key,true,.method),rest)
  | ⟨.word name,_⟩::rest =>
    if keyOK name then some ((name,false,.method),rest) else none
  | _ => none

def item (capture : Option String) (ts : Tokens) : Option (Item × Tokens) := do
  let mark := eat (.word "static") ts
  let ((key,hidden,role),ts) ← head (mark.getD ts)
  guard (key != "constructor")
  if (eat .lp ts).isSome then
    let (params,ts) ← parameters ts
    guard ((role != .getter || params.isEmpty) && (role != .setter || params.length == 1))
    let (body,rest) ← methodBody role hidden params capture ts
    return (⟨key,mark.isSome,hidden,role,params.length,body⟩,rest)
  guard (hidden && role == .method)
  let (d,ts) ← if let some tail := eat .assign ts then literal tail else some (.undef,ts)
  return (⟨key,mark.isSome,true,.field,0,.constant d⟩,← terminate ts)

def simpleItems (capture : Option String) (rev : List Item) : Nat → Read (List Item)
  | _, ⟨.rc,_⟩::rest => some (rev.reverse,rest)
  | 0, _ => none
  | n+1, ⟨.semi,_⟩::rest => simpleItems capture rev n rest
  | n+1, ts => do
    let (i,rest) ← item capture ts
    simpleItems capture (i::rev) n rest

def plain (capture : Option String) (ts : Tokens) : Option (List Item × Tokens) := do
  let rest ← eat .lc ts
  simpleItems capture [] (rest.length+1) rest

end Read
end JsProof.Test262.Classes.Fresh
