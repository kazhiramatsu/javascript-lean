import Test262DynamicArgumentScan

/-!
Identifiers cannot shadow asyncTest or any pinned realm binding. The script-only await binding is referenced only by a non-async import thunk. A sloppy yield identifier cannot occur in strict code. Initializers have no typed holes or implicit property aliases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument.Read
open Values
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync.Read (take sameLine)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def legal (strict : Bool) (x : String) := name x || (x == "yield" && !strict)

def ident (strict : Bool) : Reader String
  | ⟨.word x,_⟩ :: rest => do guard (legal strict x); return (x,rest)
  | _ => none

def ref (strict : Bool) : Reader Ref
  | ⟨.str text,_⟩ :: rest => some (.literal text,rest)
  | ts => do
    let (x,t) ← ident strict ts
    return (.binding x,t)

def field (x : String) : Bool := identifier x && x != "__proto__"

def fields : Nat → Reader (List (String × Datum))
  | 0,_ => none
  | n+1,⟨.word x,_⟩ :: ⟨.colon,_⟩ :: ts => do
    guard (field x)
    let (v,t) ← ModuleLive.Parse.literal ts
    match t with
    | ⟨.rc,_⟩ :: rest => return ([(x,v)],rest)
    | ⟨.comma,_⟩ :: rest =>
      let (more,last) ← fields n rest
      guard (!(more.map Prod.fst).contains x)
      return ((x,v) :: more,last)
    | _ => none
  | _+1,_ => none

def record (ts : Tokens) : Option (Value × Tokens) := do
  let (kvs,rest) ← fields ts.length ts
  return (.record (ordinary kvs),rest)

def product : Reader Value
  | ⟨.lp,_⟩ :: ⟨.lc,_⟩ :: t => do
    let (v,tail) ← record t
    return (v,← take [.rp] tail)
  | ⟨.lb,_⟩ :: ⟨.str a,_⟩ :: ⟨.comma,_⟩ :: ⟨.str b,_⟩ :: ⟨.rb,_⟩ :: t =>
    some (.pair a b,t)
  | ⟨.str a,_⟩ :: t => some (.scalar (.text a),t)
  | _ => none

def arrow : Tokens → Option Tokens
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: tail => some tail
  | _ => none

def init : Reader Value
  | ⟨.lc,_⟩ :: t => record t
  | ts => do
    if let some t := arrow ts then
      if let some rest := take [.word "import",.lp,.word "await",.rp] t then
        return (.importer "await",rest)
      if let some inner := arrow t then
        let (v,tail) ← product inner
        return (.thunk (.thunk v),tail)
      let (v,tail) ← product t
      return (.thunk v,tail)
    let (v,tail) ← ModuleLive.Parse.literal ts
    return (.scalar v,tail)

def declaration (strict mutable_ : Bool) : Reader Intro
  | ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: t => do
    guard (legal strict x || x == "await")
    let (v,tail) ← init t
    return (.declare mutable_ x v,← ModuleDynamic.Read.endDecl tail)
  | _ => none

def overrideOf (strict : Bool) : Reader Override
  | ⟨.word owner,_⟩ :: ts => do
    let kind ← match owner with
      | "Array" => some Prototype.array
      | "Object" => some Prototype.base
      | "Function" => some Prototype.function
      | _ => none
    let t ← take [.dot,.word "prototype",.dot,.word "toString",.eq] ts
    let (body,tail) ← ref strict (← arrow t)
    return (⟨kind,body⟩,← take [.semi] tail)
  | _ => none

def freeze (ts : Tokens) : Option (Intro × Tokens) := do
  let (x,t) ← ident true (← take [.word "Object",.dot,.word "freeze",.lp] ts)
  return (.freeze x,← take [.rp,.semi] t)

end JsProof.Test262.DynamicArgument.Read
