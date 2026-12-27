import Test262ClassStampSyntax

/-!
The reader distinguishes explicit super forwarding, returning an object
argument, reading an initialized public field in a constructor, and a
public call from a base constructor. The only handler body appends the
requested key to its closed-over list and returns target[key].
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

namespace Read

def take : List Kind → Tokens → Option Tokens
  | [], ts => some ts
  | k :: ks, ts => do take ks (← eat k ts)

def lineOK (ts : Tokens) : Option Tokens := do
  let t :: _ := ts | none
  guard (!t.line)
  return ts

def emptyArgs := take [.lp,.rp]

def localId (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (Realm.available x && x != "arrayContains")
  return (x,rest)

def classId (x : String) : Bool :=
  className x || ["Base","ProxyBase","Test","Derived","Parent","Child"].contains x

def keyOK (x : String) : Bool :=
  !Realm.names.contains x && !["constructor","prototype","call","apply","bind","length",
    "name","caller","arguments","static","get","set"].contains x

def preface (ts : Tokens) : Option (Setup × Tokens) := do
  if let some xs := eat (.word "function") ts then
    let (err,xs) ← localId xs
    let xs ← lineOK (← take [.lp,.rp,.lc,.word "throw"] xs)
    let rest ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] xs
    if let some tail := eat (.word "let") rest then
      let (cell,tail) ← localId tail
      let tail ← take [.assign,.word "false",.semi,.word "function"] tail
      let (mutate,tail) ← localId tail
      let tail ← take [.lp,.rp,.lc,.word cell,.assign,.word "true",.semi,.rc] tail
      return ({throwing := some err,cell := some cell,writing := some mutate},tail)
    return ({throwing := some err},rest)
  if let ⟨.word "var",_⟩::⟨.word x,_⟩::⟨.semi,_⟩::rest := ts then
    guard (Realm.available x)
    return ({cell := some x},rest)
  if let some xs := eat (.word "let") ts then
    let (history,rest) ← localId xs
    return ({history := some history},← take [.assign,.bang,.times,.semi] rest)
  return ({},ts)

def proxy (setup : Setup) (ts : Tokens) : Option Tokens := do
  let some log := setup.history | none
  let ts ← take [.word "new",.word "Proxy",.lp,.word "this",.comma,.lc,
    .word "get",.colon,.word "function",.lp] ts
  let (target,ts) ← localId ts
  let (key,ts) ← localId (← eat .comma ts)
  guard (distinct [target,key,log])
  let ts ← take [.rp,.lc,.word log,.dot,.word "push",.lp,.word key,.rp,.semi,.word "return"] ts
  take [.word target,.bang,.word key,.times,.semi,.rc,.rc,.rp] (← lineOK ts)

def param : Read (Option String)
  | ⟨.rp,_⟩::rest => some (none,rest)
  | ts => do
    let (x,rest) ← localId ts
    return (some x,← eat .rp rest)

def ctorAction (setup : Setup) (derived : Bool) (arg : Option String)
    (ts : Tokens) : Option (Ctor × Tokens) := do
  if derived then
    let ts ← take [.word "super",.lp] ts
    if let some rest := eat .rp ts then return (.forward false,rest)
    let some x := arg | none
    return (.forward true,← take [.word x,.rp] ts)
  if let some rest := eat (.word "return") ts then
    let rest ← lineOK rest
    if let some x := arg then return (.returnsArgument,← eat (.word x) rest)
    return (.logProxy,← proxy setup rest)
  guard (arg.isNone)
  if let some rest := take [.word "this",.dot] ts then
    let (name,rest) ← word rest
    guard (keyOK name)
    return (.beforeReturn name,← emptyArgs rest)
  let some cell := setup.cell | none
  let (key,rest) ← word (← take [.word cell,.assign,.word "this",.dot] ts)
  guard (keyOK key)
  return (.capture key,rest)

def ctor (setup : Setup) (derived : Bool) (ts : Tokens) : Option (Ctor × Tokens) := do
  let (arg,ts) ← param (← eat .lp ts)
  let ts ← eat .lc ts
  if let some rest := eat .rc ts then
    guard (!derived)
    return (.implicit,rest)
  let (act,rest) ← ctorAction setup derived arg ts
  return (act,← eat .rc (← terminate rest))

def action (setup : Setup) : Read Action
  | ⟨.word "this",_⟩::⟨.dot,_⟩::⟨.hidden key,_⟩::ts => do
    if let some rest := emptyArgs ts then return (.call .self key (.literal .undef),rest)
    if let some rest := eat .assign ts then
      let (v,rest) ← literal rest
      return (.write .self key (.literal v),rest)
    return (.read .self key,ts)
  | ⟨.word x,_⟩::⟨.lp,_⟩::⟨.rp,_⟩::rest => do
    if setup.throwing == some x then return (.raiseHarness [],rest)
    guard (setup.writing == some x)
    return (.capture (.literal (.flag true)),rest)
  | ts => do
    let (v,rest) ← literal ts
    return (.value (.literal v),rest)

def methodBody (kind : MethodKind) (ts : Tokens) : Option (Body × Tokens) := do
  let (arg,ts) ← param (← eat .lp ts)
  guard ((kind != .getter || arg.isNone) && (kind != .setter || arg.isSome))
  let ts ← eat .lc ts
  if let some rest := eat .rc ts then return ({},rest)
  let ret := eat (.word "return") ts
  let ts ← if ret.isSome then lineOK (ret.getD ts) else some ts
  let (act,rest) ← action {} ts
  let rest ← eat .rc (← terminate rest)
  if ret.isSome then return ({result := act},rest)
  return ({effect := some act},rest)

def field (setup : Setup) (name : String) (hidden : Bool) (ts : Tokens) :
    Option (Member × Tokens) := do
  if let some rest := eat .assign ts then
    let (v,rest) ← action setup rest
    return (.field ⟨name,hidden,v⟩,← terminate rest)
  return (.field ⟨name,hidden,.value (.literal .undef)⟩,← terminate ts)

def ordinary (setup : Setup) (name : String) (hidden : Bool) (ts : Tokens) :
    Option (Member × Tokens) := do
  guard (if hidden then name != "constructor" else keyOK name)
  if (eat .lp ts).isSome then
    let kind := if hidden then MethodKind.hidden else .ordinary
    let (body,rest) ← methodBody kind ts
    return (.method name kind body,rest)
  field setup name hidden ts

def member (setup : Setup) : Read Member
  | ⟨.word k,_⟩::⟨.hidden x,_⟩::ts => do
    guard ((k == "get" || k == "set") && x != "constructor")
    let kind := if k == "get" then MethodKind.getter else .setter
    let (body,rest) ← methodBody kind ts
    return (.method x kind body,rest)
  | ⟨.word x,_⟩::ts => ordinary setup x false ts
  | ⟨.hidden x,_⟩::ts => ordinary setup x true ts
  | _ => none

def elements (setup : Setup) (derived : Bool) (init : Option Ctor) (rev : List Element) :
    Nat → Read (Ctor × List Element)
  | _, ⟨.rc,_⟩::rest => some ((init.getD .implicit,rev.reverse),rest)
  | 0, _ => none
  | n+1, ⟨.semi,_⟩::rest => elements setup derived init rev n rest
  | n+1, ⟨.word "constructor",_⟩::ts => do
    guard init.isNone
    let (c,rest) ← ctor setup derived ts
    elements setup derived (some c) rev n rest
  | n+1, ts => do
    let mark := eat (.word "static") ts
    let (m,rest) ← member setup (mark.getD ts)
    elements setup derived init (⟨mark.isSome,m⟩::rev) n rest

def declaration (setup : Setup) (ts : Tokens) : Option (Decl × Tokens) := do
  let (name,expr,ts) ←
    if let some tail := eat (.word "var") ts then do
      let (name,tail) ← word tail
      pure (name,true,← take [.assign,.word "class"] tail)
    else do
      let (name,tail) ← word (← eat (.word "class") ts)
      pure (name,false,tail)
  guard (classId name)
  let (parent,ts) ←
    if let some tail := eat (.word "extends") ts then do
      let (parent,tail) ← word tail
      guard (classId parent && parent != name)
      pure (some parent,tail)
    else some (none,ts)
  let ((init,entries),rest) ← elements setup parent.isSome none [] (ts.length+1) (← eat .lc ts)
  let cls : ClassDecl := ⟨name,parent,entries⟩
  guard cls.checked
  return (⟨cls,init⟩,← if expr then terminate rest else some rest)

def declarations (setup : Setup) (rev : List Decl) : Nat → Read (List Decl)
  | 0, _ => none
  | n+1, ts => do
    if let some (d,rest) := declaration setup ts then
      if let some parent := d.spec.parent then
        guard (rev.any fun base => base.spec.name == parent && base.spec.parent.isNone)
      return ← declarations setup (d::rev) n rest
    return (rev.reverse,ts)

end Read
end JsProof.Test262.Classes.Stamp
