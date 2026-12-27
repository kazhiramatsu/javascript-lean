import Test262LiveTerms

/-!
IdentifierName is more permissive than BindingIdentifier. Check the
local side of each pair, including shorthand and trailing commas.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive
open Values
open JsProof.Test262.Runtime hiding Datum

namespace Parse

abbrev Pair := String × String

def specifier : Reader Request
  | ⟨.str units,_⟩ :: ts => do
    let spec ← Modules.Parse.ascii units
    guard (Modules.fileFormat spec == some .javascript)
    let rest := match ts with
      | ⟨.word "with",_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: more => more
      | _ => ts
    let tail ← terminate rest
    return (⟨spec,.javascript,false⟩,tail)
  | _ => none

def fromClause : Reader Request
  | ⟨.word "from",_⟩ :: ts => specifier ts
  | _ => none

def aliasName : Reader Pair
  | ⟨.word x,_⟩ :: ⟨.word "as",_⟩ :: ⟨.word y,_⟩ :: ts => some ((x,y),ts)
  | ⟨.word x,_⟩ :: ts => some ((x,x),ts)
  | _ => none

def names : Nat → Reader (List Pair)
  | 0, _ => none
  | _+1, ⟨.rc,_⟩ :: ts => some ([],ts)
  | n+1, ts => do
    let (entry,rest) ← aliasName ts
    match rest with
    | ⟨.comma,_⟩ :: after =>
      let (more,tail) ← names n after
      return (entry::more,tail)
    | ⟨.rc,_⟩ :: tail => return ([entry],tail)
    | _ => none

def others : Reader (List Modules.ImportKind)
  | ⟨.star,_⟩ :: ⟨.word "as",_⟩ :: ts => do
    let (x,tail) ← binding ts
    return ([.namespaceObject x],tail)
  | ⟨.lc,_⟩ :: ts => do
    let (entries,more) ← names (ts.length + 1) ts
    guard (entries.all (fun p => allowed p.2))
    return (entries.map (fun p => .named p.1 p.2),more)
  | _ => none

def imported : Reader (List Modules.ImportKind)
  | ⟨.word x,_⟩ :: ⟨.comma,_⟩ :: ts => do
    guard (allowed x)
    let (more,tail) ← others ts
    return (.named "default" x :: more,tail)
  | ⟨.word x,_⟩ :: ts => do
    guard (allowed x)
    return ([.named "default" x],ts)
  | ts => others ts

def imports : Reader Code
  | t@⟨.str _,_⟩ :: ts => do
    let (r,tail) ← specifier (t::ts)
    return ([.request r .effect],tail)
  | ts => do
    let (entries,more) ← imported ts
    let (request,tail) ← fromClause more
    if entries.isEmpty then return ([.request request .effect],tail)
    return (entries.map (.request request ·),tail)

def stars : Reader Code
  | ⟨.word "as",_⟩ :: ⟨.word key,_⟩ :: ts => do
    let (r,tail) ← fromClause ts
    return ([.forward key r namespaceKey],tail)
  | ts => do
    let (r,tail) ← fromClause ts
    return ([.star r],tail)

def namedExports (ts : Tokens) : Option (Code × Tokens) := do
  let (entries,more) ← names (ts.length + 1) ts
  if let ⟨.word "from",_⟩ :: start := more then
    let (r,tail) ← specifier start
    if entries.isEmpty then return ([.request r .effect],tail)
    return (entries.map (fun p => .forward p.2 r p.1),tail)
  guard (entries.all (fun p => allowed p.1))
  return (entries.map (fun p => .publish p.1 p.2),← terminate more)

end Parse

end JsProof.Test262.ModuleLive
