import Test262ClassFactorySyntax

/-!
The host syntax exposes two freshly created realms, either as
handles or through their global objects. Evaluation in another realm is
always indirect. Selection of the intrinsic comes from the parsed
alias, independently of the expected error constructor.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

namespace Read

abbrev take := Fresh.Read.take
abbrev localId := Fresh.Read.param
abbrev noLine := Fresh.Read.noLine

def empty := take [.lp,.rp]

def letName (ts : Ts) : Option (String × Ts) := do
  let (x,tail) ← localId (← eat (.word "let") ts)
  return (x,← eat .assign tail)

def letObject (ts : Ts) : Option (String × Ts) := do
  let (x,tail) ← word (← eat (.word "let") ts)
  guard (Fresh.Read.idOK x || x == "Class")
  return (x,← eat .assign tail)

def returnStart (ts : Ts) : Option Ts := do noLine (← eat (.word "return") ts)

def allocation (ts : Ts) : Option (String × Bool × Ts) := do
  let (r,tail) ← letName ts
  let tail ← take [.word "$262",.dot,.word "createRealm",.lp,.rp] tail
  let global := take [.dot,.word "global"] tail
  return (r,global.isSome,← terminate (global.getD tail))

structure Remote where
  global : Bool
  one : String
  two : String
  evalOne : String
  evalTwo : String
  deriving Repr

def Remote.names (r : Remote) := [r.one,r.two,r.evalOne,r.evalTwo]

def accessor (global : Bool) (label prop : String) (ts : Ts) : Option Ts := do
  let fields := if global then [] else [Kind.word "global",.dot]
  take ([.word label,.dot] ++ fields ++ [.word prop]) ts

def aliasDecl (isGlobal : Bool) (label : String) (ts : Ts) : Option (String × Ts) := do
  let (f,tail) ← letName ts
  return (f,← terminate (← accessor isGlobal label "eval" tail))

def remote (ts : Ts) : Option (Remote × Ts) := do
  let (one,g,ts) ← allocation ts
  let (two,g',ts) ← allocation ts
  guard (g == g')
  let (f,ts) ← aliasDecl g one ts
  let (h,ts) ← aliasDecl g two ts
  let r : Remote := ⟨g,one,two,f,h⟩
  guard (Fresh.distinct r.names)
  return (r,ts)

def bindings (ts : Ts) : Option (Option Remote × String) := do
  let (links,tail) := match remote ts with
    | none => (none,ts)
    | some (r,tail) => (some r,tail)
  let (x,[]) ← letName tail | none
  return (links,x)

def hostNames : Option Remote → List String
  | none => []
  | some r => r.names

def asDomain (links : Option Remote) (key : String) : Option Domain := do
  if key == "eval" then return .main
  let some r := links | none
  if key == r.evalOne then return .first
  guard (key == r.evalTwo)
  return .second

def useOf (links : Option Remote) (f : Builder) (fresh : Domain) (ts : Ts) :
    Option (Use × Ts) := do
  let (key,tail) ← letObject ts
  let tail ← take [.word f.name,.lp] tail
  if f.origin == .alias then
    let (intrinsic,rest) ← word tail
    let domain ← asDomain links intrinsic
    return (⟨key,domain⟩,← terminate (← eat .rp rest))
  let domain := if f.origin == .foreignFunction then fresh else .main
  return (⟨key,domain⟩,← terminate (← eat .rp tail))

def expected (links : Option Remote) (ts : Ts) : Option (Expected × Ts) := do
  if let some rest := eat (.word "TypeError") ts then return (.realm .main,rest)
  if let some r := links then
    if let some rest := accessor r.global r.one "TypeError" ts then return (.realm .first,rest)
    if let some rest := accessor r.global r.two "TypeError" ts then return (.realm .second,rest)
  let (name,tail) ← Fresh.Read.variableName ts
  let tail ← take [.dot,.word "realm",.dot,.word "global",.dot,.word "TypeError"] tail
  return (.member name,tail)

-- Class syntax here may not import a binding from the surrounding caller.
def classBody (ts : Ts) : Option (List Fresh.Item × Ts) := do
  let rest ← eat (.word "class") ts
  let rest := match Fresh.Read.variableName rest with
    | some (_,tail) => tail
    | none => rest
  let (items,tail) ← Fresh.Read.plain none rest
  guard (closed items)
  return (items,tail)

def script (ts : Ts) : Option (List Fresh.Item) := do
  let (items,rest) ← classBody (← eat .lp ts)
  let [] ← terminate (← eat .rp rest) | none
  return items

def functionBody (ts : Ts) : Option (List Fresh.Item) := do
  let (items,rest) ← classBody (← returnStart ts)
  let [] ← terminate rest | none
  return items

end Read
end JsProof.Test262.Classes.Factory
