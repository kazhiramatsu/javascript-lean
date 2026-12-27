import Test262ModuleNamesSyntax

/-!
ECMA-262 §§16.2.2 and 16.2.3. External names need not be identifiers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

open ModuleNamespace (units)
open ModuleLive.Parse (specifier fromClause)

-- The external key has a checked Unicode spelling. A local binding
-- can be supplied only by an unquoted identifier of a permitted name.
structure Label where
  external : String
  localId : Option String

def label : Reader Label
  | ⟨.word x,_⟩ :: ts => do return (⟨← key (units x),some x⟩,ts)
  | ⟨.str text,_⟩ :: ts => do return (⟨← key text,none⟩,ts)
  | _ => none

def localBinding (x : Label) : Option String := do
  let id ← x.localId
  guard (bindingOK id)
  return id

def names : Nat → Reader (List (Label × Label))
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: ts => some ([],ts)
  | n+1,ts => do
    let (a,more) ← label ts
    let (b,rest) ← match more with
      | ⟨.word "as",_⟩ :: after => label after
      | _ => some (a,more)
    match rest with
    | ⟨.comma,_⟩ :: after =>
      let (others,tail) ← names n after
      return ((a,b)::others,tail)
    | ⟨.rc,_⟩ :: tail => return ([(a,b)],tail)
    | _ => none

def requests (r : Request) (entries : List (Label × Label)) : Option Code := do
  if entries.isEmpty then return [.request r .effect]
  entries.mapM fun (external,localName) => do
    return .request r (.named external.external (← localBinding localName))

def imports : Reader Code
  | ⟨.lc,_⟩ :: ts => do
    let (items,rest) ← names (ts.length+1) ts
    let (r,tail) ← fromClause rest
    return (← requests r items,tail)
  | ⟨.star,_⟩ :: ⟨.word "as",_⟩ :: ts => do
    let (x,more) ← binding ts
    let (r,tail) ← fromClause more
    return ([.request r (.namespaceObject x)],tail)
  | t@⟨.word _,_⟩ :: ts => do
    let (x,more) ← binding (t::ts)
    let (r,tail) ← fromClause more
    return ([.request r (.named "default" x)],tail)
  | ts => do
    let (r,tail) ← specifier ts
    return ([.request r .effect],tail)

def exportList (ts : Tokens) : Option (Code × Tokens) := do
  let (items,more) ← names (ts.length+1) ts
  if let ⟨.word "from",_⟩ :: after := more then
    let (r,tail) ← specifier after
    if items.isEmpty then return ([.request r .effect],tail)
    return (items.map (fun (a,b) => .forward b.external r a.external),tail)
  let values ← items.mapM fun (a,b) => do return Cmd.publish (← localBinding a) b.external
  return (values,← terminate more)

def publish : Cmd → Option Cmd
  | .publish x name => do return .publish x (← key (units name))
  | cmd => some cmd

def exports : Reader Code
  | ⟨.lc,_⟩ :: ts => exportList ts
  | ⟨.star,_⟩ :: ⟨.word "as",_⟩ :: ts => do
    let (x,more) ← label ts
    let (r,tail) ← fromClause more
    return ([.forward x.external r namespaceKey],tail)
  | ⟨.star,_⟩ :: ts => do
    let (r,tail) ← fromClause ts
    return ([.star r],tail)
  | ⟨.word "default",_⟩ :: ts => ModuleLive.Parse.primary ts
  | ts => do
    let (items,tail) ← ModuleLive.Parse.declaration .named ts
    return (← items.mapM publish,tail)

end Parse

end JsProof.Test262.ModuleNames
