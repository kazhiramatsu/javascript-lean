import Test262ComputedAccessSyntax

/-!
Every assignment receives an independent RHS. Every setter group has its own source reset, at least one write and a final SameValue assertion. A class expression in a probe constructs a fresh receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAccess
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open JsProof.Test262.Runtime (Tokens Lexeme)

namespace Read

def prologue (ts : Tokens) : Option (Bool × Bool × Tokens) := do
  let (setter,t) ← match ts with
    | ⟨.word "var",_⟩::⟨.word "calls",_⟩::t => do
      pure (true,← take [.eq,.number 0,.semi] t)
    | _ => some (false,ts)
  let (symbol,t) ← match t with
    | ⟨.word "var",_⟩::⟨.word "s",_⟩::t => do
      pure (true,← take [.eq,.word "Symbol",.lp,.rp,.semi] t)
    | _ => some (false,t)
  pure (setter,symbol,t)

def code (setter symbol : Bool) : Tokens → Option (Code × Tokens)
  | ⟨.word "throw",_⟩::⟨.word "new",false⟩::t => do
    let (msg,t) ← text (← take [.word "Test262Error",.lp] t)
    pure (.unreachable msg,← take [.rp,.semi,.rc] t)
  | ⟨.word "calls",_⟩::⟨.increment,false⟩::t => do
    guard setter
    pure (.touch,← take [.semi,.rc] t <|> take [.rc] t)
  | ⟨.word "return",_⟩::t => do
    guard (!setter && noLine t)
    let (x,t) ← atom symbol t
    pure (.read x,← take [.semi,.rc] t)
  | _ => none

def entry (setter symbol : Bool) (ts : Tokens) : Option (Entry × Tokens) := do
  let t ← take [.word (if setter then "set" else "get")] ts
  let (x,t) ← property symbol t
  let t ← if setter then take [.lp,.word "_",.rp,.lc] t else take [.lp,.rp,.lc] t
  let (body,t) ← code setter symbol t
  pure (⟨x,body⟩,t)

/-- A comma is mandatory between object entries and forbidden between class members. -/
def entries (setter symbol cls : Bool) : Nat → Tokens → Option (List Entry × Tokens)
  | _,⟨.rc,_⟩::t => do
    let rest ← if cls then some t else take [.semi] t
    pure ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← entry setter symbol ts
    let t ← match cls,t with
      | true,_ => some t
      | false,⟨.comma,_⟩::u => some u
      | false,⟨.rc,_⟩::_ => some t
      | _,_ => none
    let (xs,t) ← entries setter symbol cls n t
    pure (x::xs,t)

def binding : Tokens → Option (Bool × String × Tokens)
  | ⟨.word "class",_⟩::t => do
    let (id,t) ← word t
    guard (["C","C2","C3","C4"].contains id)
    pure (true,id,← take [.lc] t)
  | ⟨.word "var",_⟩::t => do
    let (id,t) ← word t
    guard (["A","B","C","D"].contains id)
    pure (false,id,← take [.eq,.lc] t)
  | _ => none

def receiver (cls symbol : Bool) (name : String) (ts : Tokens) :
    Option (Atom × Tokens) := do
  let t ← if cls then take [.word "new",.word name,.lp,.rp] ts else take [.word name] ts
  access symbol t

def reads (cls symbol : Bool) (name : String) :
    Nat → Tokens → Option (List Operation × Tokens)
  | 0,_ => none
  | n+1,⟨.word "assert",_⟩::t => do
    let t ← take [.dot,.word "sameValue",.lp] t
    let (k,t) ← receiver cls symbol name t
    let (v,t) ← atom symbol (← take [.comma] t)
    let (xs,t) ← reads cls symbol name n (← finish t)
    pure (.get k v::xs,t)
  | _+1,ts => some ([],ts)

def writes (cls symbol : Bool) (name : String) :
    Nat → Tokens → Option (List Operation × Tokens)
  | 0,_ => none
  | _+1,⟨.word "assert",_⟩::t => do
    let t ← take [.dot,.word "sameValue",.lp,.word "calls",.comma] t
    let (v,t) ← number t
    pure ([.count v],← finish t)
  | n+1,ts => do
    let (k,t) ← receiver cls symbol name ts
    let (v,t) ← atom symbol (← take [.eq] t)
    let (xs,t) ← writes cls symbol name n (← take [.semi] t)
    pure (.set k v::xs,t)

def groups (setter symbol : Bool) (names : List String) :
    Nat → Tokens → Option (List Group)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let t ← if setter && !names.isEmpty then take [.word "calls",.eq,.number 0,.semi] ts else some ts
    let (cls,id,t) ← binding t
    guard (!names.contains id)
    let (es,t) ← entries setter symbol cls t.length t
    guard (!es.isEmpty)
    let (ops,t) ← if setter then writes cls symbol id (t.length+1) t
                  else reads cls symbol id (t.length+1) t
    guard (!ops.isEmpty && (!setter || ops.length > 1))
    pure (⟨cls,id,es,ops⟩::(← groups setter symbol (id::names) n t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (setter,symbol,t) ← Read.prologue ts
  let groups ← Read.groups setter symbol [] t.length t
  guard (!groups.isEmpty)
  pure ⟨setter,symbol,groups⟩

end JsProof.Test262.ComputedAccess
