import Test262Runtime

/-!
A closed Module grammar and its static import/export tables. The host
supplies same-directory files only. The reader decodes specifiers and
attribute keys before comparison. Ordinary and JSON imports use distinct
request kinds. Deferred namespace requests are loaded eagerly.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules

open JsProof.Test262.Runtime

inductive Format where
  | javascript | json
  deriving Repr, DecidableEq

structure File where
  name : String
  source : String
  deriving Repr, DecidableEq

structure Request where
  name : String
  format : Format := .javascript
  deferred : Bool := false
  deriving Repr, DecidableEq

inductive ImportKind where
  | effect
  | namespaceObject (localName : String)
  | named (external localName : String)
  deriving Repr, DecidableEq

inductive Target where
  | own (localName : String)
  | forward (request : Request) (external : String)
  deriving Repr, DecidableEq

structure Export where
  name : String
  target : Target
  deriving Repr, DecidableEq

-- An unsupported action can be recognized for purposes of linking. It
-- is never assumed to complete if control actually reaches it.
inductive Action where
  | pure
  | unsupported
  | raise (error : Error)
  | read (x : String)
  | rejected (x : String) (error : Error)
  | awaitLocal (x : String)
  | awaitValue
  | awaitFailure (error : Error)
  | awaitReaction (error : Error)
  | awaitImport (request : Request)
  deriving Repr, DecidableEq

inductive Item where
  | effect (action : Action)
  | declaration (x : String) (action : Action)
  | request (fromModule : Request) (kind : ImportKind)
  | publish (x localName : String)
  | forward (x : String) (fromModule : Request) (imported : String)
  | star (fromModule : Request)
  deriving Repr, DecidableEq

structure Demand where
  request : Request
  name : String
  deriving Repr, DecidableEq

structure Record where
  requests : List Request := []
  imported : List String := []
  locals : List String := []
  exports : List Export := []
  stars : List Request := []
  demands : List Demand := []
  code : List Action := []
  deriving Repr, DecidableEq

def incorporate (item : Item) (m : Record) : Record :=
  match item with
  | .effect action => { m with code := action :: m.code }
  | .declaration x a => { m with locals := x :: m.locals, code := a :: m.code }
  | .request r kind =>
    let updated := { m with requests := r :: m.requests }
    match kind with
    | .effect => updated
    | .namespaceObject localName => { updated with imported := localName :: m.imported }
    | .named key localName =>
      { updated with imported := localName :: m.imported, demands := ⟨r,key⟩ :: m.demands }
  | .publish x localName => { m with exports := ⟨x,.own localName⟩ :: m.exports }
  | .forward x r key =>
    { m with requests := r :: m.requests, exports := ⟨x,.forward r key⟩ :: m.exports }
  | .star r => { m with requests := r :: m.requests, stars := r :: m.stars }

def record (items : List Item) : Record := items.foldr incorporate {}

def distinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinct xs

def admissible (m : Record) : Bool :=
  distinct (m.imported ++ m.locals) &&
  distinct (m.exports.map Export.name) &&
  m.exports.all (fun e => match e.target with
    | .own name => m.locals.contains name
    | .forward _ _ => true)

def relative (s : String) : Bool :=
  match bytes s with
  | '.' :: '/' :: c :: cs =>
    idStart c && cs.all (fun x => idPart x || x == '-' || x == '.')
  | _ => false

def fileFormat (name : String) : Option Format :=
  if !relative name then none
  else match (bytes name).reverse with
    | 's' :: 'j' :: '.' :: _
    | 's' :: 'j' :: 'm' :: '.' :: _ => some .javascript
    | 'n' :: 'o' :: 's' :: 'j' :: '.' :: _ => some .json
    | _ => none

namespace Parse
abbrev Reader (α : Type) := Runtime.Parse.Reader α

def ascii (text : Values.Text) : Option String := do
  guard (text.all (· < 128))
  return String.ofList (text.map Char.ofNat)

def key : Reader String
  | ⟨.word x, _⟩ :: ts => some (x, ts)
  | ⟨.str units, _⟩ :: ts => do return (← ascii units, ts)
  | _ => none

abbrev Attributes := List (String × String)

def fields : Nat → Attributes → Reader Attributes
  | 0, _, _ => none
  | _+1, acc, ⟨.rc, _⟩ :: ts => some (acc, ts)
  | n+1, acc, ts => do
    let (name, ⟨.colon, _⟩ :: ⟨.str text, _⟩ :: rest) ← key ts | none
    guard (!acc.any (fun a => a.1 == name))
    let next := (name, ← ascii text) :: acc
    match rest with
    | ⟨.rc, _⟩ :: more => return (next, more)
    | ⟨.comma, _⟩ :: more => fields n next more
    | _ => none

def attributes : Reader Attributes
  | ⟨.word "with", _⟩ :: ⟨.lc, _⟩ :: ts => fields (ts.length + 1) [] ts
  | ts => some ([], ts)

-- The Test262 host treats ordinary, non-type attributes as inert in
-- this fragment. The only supported explicit type is JSON.
def request (deferred : Bool) : Reader Request
  | ⟨.str units, _⟩ :: ts => do
    let specifier ← ascii units
    let fmt ← fileFormat specifier
    let (attrs, ⟨.semi, _⟩ :: rest) ← attributes ts | none
    let typ := (attrs.find? (fun a => a.1 == "type")).map Prod.snd
    match fmt with
    | .javascript => guard typ.isNone
    | .json => guard (typ = some "json" && !deferred)
    return (⟨specifier, fmt, deferred⟩, rest)
  | _ => none

def fromRequest (deferred : Bool := false) : Reader Request
  | ⟨.word "from", _⟩ :: ts => request deferred ts
  | _ => none

def singleName : Reader (String × String)
  | ⟨.word name, _⟩ :: ⟨.word "as", _⟩ :: ⟨.word alias, _⟩ :: ⟨.rc, _⟩ :: ts =>
    some ((name, alias), ts)
  | ⟨.word name, _⟩ :: ⟨.rc, _⟩ :: ts => some ((name, name), ts)
  | _ => none

def namespaceImport (deferred : Bool) : Reader (List Item)
  | ⟨.star, _⟩ :: ⟨.word "as", _⟩ :: ⟨.word name, _⟩ :: ts => do
    guard (identifier name)
    let (r, rest) ← fromRequest deferred ts
    return ([.request r (.namespaceObject name)], rest)
  | _ => none

def imports : Reader (List Item)
  | t@⟨.str _, _⟩ :: ts => do
    let (r, rest) ← request false (t :: ts)
    return ([.request r .effect], rest)
  | ⟨.word "defer", _⟩ :: t@⟨.star, _⟩ :: ts => namespaceImport true (t :: ts)
  | t@⟨.star, _⟩ :: ts => namespaceImport false (t :: ts)
  | ⟨.lc, _⟩ :: ⟨.rc, _⟩ :: ts => do
    let (r, rest) ← fromRequest false ts
    return ([.request r .effect], rest)
  | ⟨.lc, _⟩ :: ts => do
    let ((key, localName), tail) ← singleName ts
    guard (identifier localName)
    let (r, rest) ← fromRequest false tail
    return ([.request r (.named key localName)], rest)
  | ⟨.word localName, _⟩ :: ts => do
    guard (identifier localName)
    let (r, rest) ← fromRequest false ts
    return ([.request r (.named "default" localName)], rest)
  | _ => none

end Parse
end JsProof.Test262.Modules
