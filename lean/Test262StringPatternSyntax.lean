import Test262StringPatternFrame
import Test262RegExpArrayRead

/-! Source names and the two sites at which a RegExp can be allocated.
Discard token positions only after rejecting a line break after throw or
return. Keep declarations distinct from the global bindings used here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.StringPattern.Parser
open TypedArrayBrands (Tokens Reader)
open Values (Text Datum)

def restricted : Lex.Tokens → Bool
  | [] => true
  | t::ts =>
    let stop := match t.kind with
      | .word "throw" | .word "return" => true
      | _ => false
    !(stop && ts.head?.any (fun x => x.line)) && restricted ts

def safe (id : String) :=
  Realm.scriptIdentifier id &&
    !["assert","Test262Error","arguments","eval","String","RegExp","Number","undefined",
      "Infinity","NaN","__proto__"].contains id

def subject : Reader (Text × Subject)
  | .text s::t => some ((s,.literal),t)
  | .word "String"::.lp::.text s::.rp::t => some ((s,.stringCall),t)
  | .word "new"::.word "String"::.lp::.text s::.rp::t => some ((s,.boxed),t)
  | _ => none

structure Scope where
  name : Option String := none
  stored : Option String := none
  hoist : Option String := none

def Scope.bound (s : Scope) (name : String) :=
  s.name == some name || s.stored == some name || s.hoist == some name

def useName (id : String) : Tokens → Option Tokens
  | .word x::xs => if id = x then some xs else none
  | _ => none

def base (s : Scope) (t : Tokens) : Option Tokens := do
  match s.name with
  | some x => useName x t
  | none => return (← subject t).2

def literal (name : String) : Option RegExpSyntax.Literal := do
  guard ((bytes name).head? == some '/')
  RegExpSyntax.literal name

def primitive : Reader Datum
  | .text s::xs => some (.text s,xs)
  | .word "undefined"::xs => some (.undef,xs)
  | .word "null"::xs => some (.null,xs)
  | .word "true"::xs => some (.flag true,xs)
  | .word "false"::xs => some (.flag false,xs)
  | .decimal n::xs => if n ≤ 65535 then some (.number (.ofNat n),xs) else none
  | _ => none

def pattern (s : Scope) (ts : Tokens) : Option (Pattern × Tokens) := do
  if let some (d,t) := primitive ts then return (.primitive d,t)
  let .word id::t := ts | none
  if s.stored == some id then return (.localVar,t)
  if s.hoist == some id then return (.declared id,t)
  return (.literal (← literal id),t)

def invoked (m : Method) (s : Scope) (ts : Tokens) : Option (Pattern × Tokens) := do
  let .dot::.word n::.lp::t ← base s ts | none
  guard (n = m.name)
  match t with
  | .rp::xs => return (.primitive .undef,xs)
  | _ =>
    let (p,.rp::xs) ← pattern s t | none
    return (p,xs)

def declarations (hoist : Option String) (ts : Tokens) :
    Option ((Scope × Setup) × Tokens) := do
  let scope : Scope := {hoist}
  let .word "var"::.word id::.gt::t := ts | none
  guard (safe id && !scope.bound id)
  let ((s,k),.semi::t) ← subject t | none
  let env := {scope with name := some id}
  match t with
  | .word "var"::.word saved::.gt::.word name::.semi::xs =>
    guard (safe saved && !env.bound saved)
    return (({env with stored := some saved},⟨s,k,some (← literal name)⟩),xs)
  | _ => return ((env,⟨s,k,none⟩),t)

def hoisted (ts : Tokens) : Option (Option String × Tokens) :=
  match ts.reverse with
  | .semi::.word id::.word "var"::rest =>
    if safe id then some (some id,rest.reverse) else none
  | _ => some (none,ts)

end JsProof.Test262.StringPattern.Parser
