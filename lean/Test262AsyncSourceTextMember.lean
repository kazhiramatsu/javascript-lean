import Test262AsyncSourceTextRead

/-!
Public methods, getters and setters. Class elements and the reads that expose them are checked separately. External static is not part of the method's syntax production. Reading a descriptor field never invokes the getter or setter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSourceText
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)

def simpleName (name : String) : Bool :=
  name == "f" || name == "g" || name == "h"

def simpleKey (name : Text) : Bool :=
  name == units "f" || name == units "g" || name == units "h"

/-- The nested computed name converts the pristine inner method by
the string hint before the enclosing method can be fetched by key. -/
def computed : Tokens → Option (Text × Tokens)
  | ⟨.lc,_,_,_⟩ :: ts => do
    let after ← take [.word "a",.lp,.rp,.lc,.rc] ts
    let source ← capture ts after
    let key ← stringify (.literal source)
    let ts ← take [.rc,.dot,.word "a",.rb] after
    pure (key,ts)
  | _ => none

def property (x : Option Text) : Tokens → Option (Text × Tokens)
  | ⟨.word n,_,_,_⟩ :: ts =>
    if simpleName n then some (units n,ts) else none
  | ⟨.lb,_,_,_⟩ :: ⟨.str s,_,_,_⟩ :: ⟨.rb,_,_,_⟩ :: ts =>
    if simpleKey s then some (s,ts) else none
  | ⟨.lb,_,_,_⟩ :: ⟨.word "x",_,_,_⟩ :: ⟨.rb,_,_,_⟩ :: ts => do
    let key ← x
    guard (simpleKey key)
    pure (key,ts)
  | ⟨.lb,_,_,_⟩ :: ts => computed ts
  | _ => none

structure Installed where
  own : Address
  source : Text

def modifier : Tokens → Option (Slot × Tokens)
  | ⟨.word "get",_,_,_⟩ :: ts => some (.getter,ts)
  | ⟨.word "set",_,_,_⟩ :: ts => some (.setter,ts)
  | ts => do
    let (_,ts) ← asyncStart ts
    let rest := match ts with
      | ⟨.star,_,_,_⟩ :: us => us
      | _ => ts
    pure (.value,rest)

def install (x : Option Text) (home : Place) (input : Tokens) :
    Option (Installed × Tokens) := do
  let (slot,ts) ← modifier input
  let (key,ts) ← property x ts
  let params := if slot = .setter then [Lexeme.word "a"] else []
  let ts ← take [.lp] ts
  let after ← take (params ++ [.rp,.lc,.rc]) ts
  let source ← capture input after
  let ts ← take [.rc] after
  return (⟨⟨home,key,slot⟩,source⟩,ts)

def classHome : Tokens → Place × Tokens
  | ⟨.word "static",_,_,_⟩ :: ts => (.classObject,ts)
  | ts => (.prototype,ts)

def classBody (x : Option Text) (ts : Tokens) : Option (Installed × Tokens) := do
  let (place,ts) := classHome ts
  install x place ts

def declared (x : Text) (name : String) (ts : Tokens) : Option (Installed × Tokens) := do
  classBody (some x) (← take [.word "class",.word name,.lc] ts)

def inlineObject (x : Option Text) : Tokens → Option (Installed × Tokens)
  | ⟨.lc,_,_,_⟩ :: ts => install x .object ts
  | ⟨.word "class",_,_,_⟩ :: ⟨.lc,_,_,_⟩ :: ts => classBody x ts
  | _ => none

def descriptorStart : Tokens → Bool × Tokens
  | ⟨.word "Object",_,_,_⟩ :: ⟨.dot,_,_,_⟩ ::
    ⟨.word "getOwnPropertyDescriptor",_,_,_⟩ :: ⟨.lp,_,_,_⟩ :: ts => (true,ts)
  | ts => (false,ts)

def receiver (object : Bool) (ts : Tokens) : Place × Tokens :=
  if object then (.object,ts) else
    match ts with
    | ⟨.dot,_,_,_⟩ :: ⟨.word "prototype",_,_,_⟩ :: rest => (.prototype,rest)
    | _ => (.classObject,ts)

def descriptorEnd (home : Place) (ts : Tokens) : Option (Address × Tokens) := do
  let (name,ts) ← literal (← take [.comma] ts)
  let ⟨.word slot,_,_,_⟩ :: ts ← take [.rp,.dot] ts | none
  let field ← match slot with
    | "get" => some Slot.getter
    | "set" => some Slot.setter
    | _ => none
  return (⟨home,name,field⟩,ts)

def select (home : Place) : Tokens → Option (Address × Tokens)
  | ⟨.dot,_,_,_⟩ :: ⟨.word n,_,_,_⟩ :: ts =>
    if simpleName n then some (⟨home,units n,.value⟩,ts) else none
  | ⟨.lb,_,_,_⟩ :: ⟨.str s,_,_,_⟩ :: ⟨.rb,_,_,_⟩ :: ts =>
    some (⟨home,s,.value⟩,ts)
  | _ => none

def access (name : String) (origin : Tokens → Option (Installed × Tokens))
    (ts : Tokens) : Option (Binding × Tokens) := do
  let ts ← take [.word "let",.word name,.eq] ts
  let (helper,ts) := descriptorStart ts
  let (entry,ts) ← origin ts
  let (home,ts) := receiver (entry.own.home == .object) ts
  let (address,ts) ← if helper then descriptorEnd home ts else select home ts
  let ts ← take [.semi] ts
  return (⟨name,.method entry.own address entry.source⟩,ts)

def boundClass (name : String) (entry : Installed) (ts : Tokens) :
    Option (Installed × Tokens) := do
  let rest ← take [.word name] ts
  return (entry,rest)

def classMembers (x : Text) (ts : Tokens) : Option Program := do
  let (left,ts) ← declared x "F" ts
  let (mid,ts) ← declared x "G" ts
  let (right,ts) ← declared x "H" ts
  let (f,ts) ← access "f" (boundClass "F" left) ts
  let (g,ts) ← access "g" (boundClass "G" mid) ts
  let (h,ts) ← access "h" (boundClass "H" right) ts
  finish [f,g,h] ts

def inlineMembers (x : Text) (ts : Tokens) : Option Program := do
  let origin := inlineObject (some x)
  let (f,ts) ← access "f" origin ts
  let (g,ts) ← access "g" origin ts
  let (h,ts) ← access "h" origin ts
  finish [f,g,h] ts

def members (ts : Tokens) : Option Program := do
  let (x,ts) ← literal (← take [.word "let",.word "x",.eq] ts)
  let ts ← take [.semi] ts
  classMembers x ts <|> inlineMembers x ts

def computedMembers (ts : Tokens) : Option Program := do
  let (f,ts) ← access "f" (inlineObject none) ts
  match ts with
  | ⟨.word "let",_,_,_⟩ :: _ =>
    let (g,ts) ← access "g" (inlineObject none) ts
    finish [f,g] ts
  | _ => finish [f] ts

end JsProof.Test262.AsyncSourceText
