import Test262StringPatternObjectRun
import Test262StringPatternFields

/-! Bind a pattern object before the receiver. The only accepted
missing semicolon is the one between the outer object literal and
the next line. Retain line information for return and throw too. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternObject.Parser
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe primitive)
open Values (Text)
open StringPattern (Method)
open StringPatternMethods (Exit)

def afterObject : Lex.Tokens → Bool
  | [] => true
  | x::y::xs =>
    if let .rc := x.kind then
      match y.kind with
      | .word "var" | .word "if" | .word "try" => y.line
      | _ => afterObject (y::xs)
    else afterObject (y::xs)
  | _ => true

def exit : Reader Exit
  | .word "return"::.lc::.rc::.semi::.rc::t => some (.empty,t)
  | .word "return"::t => do
    let (d,.semi::.rc::t) ← primitive t | none
    return (.primitive d,t)
  | .word "throw"::t => do
    let (d,.semi::.rc::t) ← primitive t | none
    return (.thrown d,t)
  | _ => none

def body : Reader Exit
  | .colon::.word "function"::.lp::.rp::.lc::t => exit t
  | _ => none

def fields : Reader Argument
  | .lc::.word "toString"::t => do
    let (x,t) ← body t
    match t with
    | .rc::t => return (.ordinary ⟨x,none⟩,t)
    | .comma::.word "valueOf"::t =>
      let (y,.rc::t) ← body t | none
      return (.ordinary ⟨x,some y⟩,t)
    | _ => none
  | _ => none

def binding : Reader Argument
  | .word "new"::.word "RegExp"::.lp::.text s::.rp::.semi::t => some (.constructed s,t)
  | t => do
    let (a,u) ← fields t
    return (a,match u with | .semi::ys => ys | _ => u)

structure Scope where
  obj : String
  name : Option String
  text : Text

def Scope.fresh (n : Scope) (id : String) := safe id && id != n.obj && n.name != some id

def subject (obj : String) : Reader (Scope × Bool)
  | .word "var"::.word id::.gt::.text s::.semi::t => do
    guard (safe id && id != obj)
    return ((⟨obj,some id,s⟩,false),t)
  | .word "var"::.word id::.gt::.word "new"::.word "String"::.lp::.text s::.rp::.semi::t => do
    guard (safe id && id != obj)
    return ((⟨obj,some id,s⟩,true),t)
  | .word "if"::.lp::.text s::t => some ((⟨obj,none,s⟩,false),.word "if"::.lp::.text s::t)
  | _ => none

def base (n : Scope) : Tokens → Option Tokens
  | .word id::t => if n.name == some id then some t else none
  | .text s::t => if n.name.isNone && s == n.text then some t else none
  | _ => none

def invocation (n : Scope) : Reader Method := fun ts => do
  let .dot::.word fn::.lp::.word id::.rp::t ← base n ts | none
  guard (id == n.obj)
  match fn with
  | "match" => return (.matching,t)
  | "search" => return (.search,t)
  | _ => none

def projection (n : Scope) : Reader (Method × Projection) := fun ts => do
  let (m,t) ← invocation n ts
  match m with
  | .search => return ((m,.result),t)
  | .matching =>
    let (k,t) ← StringPatternFields.field none t
    return ((m,.field k),t)

end JsProof.Test262.StringPatternObject.Parser
