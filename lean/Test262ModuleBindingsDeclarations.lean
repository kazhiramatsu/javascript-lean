import Test262ModuleBindingsRead

/-!
Single-file declaration programs. An empty loop can still contribute
a name at instantiation. An own-key membership expression uses the
object model. A default function may be used by its local name before
any consumer requests the export.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive
namespace Read
open ModuleAsync.Read (take sameLine)
open ModuleLive.Parse (binding literal)

-- VarDeclaredNames can repeat. Require a statically false first
-- condition and empty body for the loop form.
def oneVar : Reader String
  | ⟨.word "var",_⟩ :: ts => do
    let (x,t) ← binding ts
    return (x,← take [.semi] t)
  | ⟨.word "for",_⟩ :: ts => do
    let (x,t) ← binding (← take [.lp,.word "var"] ts)
    return (x,← take [.semi,.word "false",.semi,.rp,.lc,.rc] t)
  | _ => none

def more (name : String) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let (x,t) ← oneVar ts
    guard (x == name)
    return .again x :: (← more name n t)

def redundant (ts : Tokens) : Option (List Action) := do
  let (x,t) ← oneVar ts
  let rest ← more x t.length t
  guard (!rest.isEmpty)
  return .core (.declaration x (.variable none)) :: rest

def member (ts : Tokens) : Option (List Action) := do
  let (x,t) ← ModuleThen.Read.literalObject ts
  let [ .request r (.named "default" n), .observe eq (.name y) (.literal v) ] ←
    ModuleLive.Parse.read t.length t | none
  guard (n == y && n != x.name)
  return [.ownKey x,.core (.publish "*default*" "default"),
    .core (.request r (.named "default" n)),.core (.observe eq (.name n) (.literal v))]

-- The callable name must be visible outside its own body. Consume a
-- declaration, never a parenthesized expression or anonymous export.
def function (ts : Tokens) : Option (List Action) := do
  let t ← take [.word "export",.word "default"] ts
  let (a,t) ← match t with
    | ⟨.word "async",_⟩ :: t => do
      guard (sameLine t)
      pure (true,t)
    | _ => pure (false,t)
  let t ← take [.word "function"] t
  let (g,t) := match t with
    | ⟨.star,_⟩ :: rest => (true,rest)
    | _ => (false,t)
  let (x,t) ← binding t
  let ⟨.word key,_⟩ :: ⟨.eq,_⟩ :: t ← take [.lp,.rp,.lc,.rc,.word x,.dot] t | none
  guard (Realm.available key && !["prototype","length","name","caller","arguments","apply","bind","call"].contains key)
  let (d,[⟨.semi,_⟩]) ← literal t | none
  return [.callable x ⟨a,g⟩,.core (.publish x "default"),.field x key d]

def standalone (ts : Tokens) := redundant ts <|> member ts <|> function ts

end Read

end JsProof.Test262.ModuleBindings
