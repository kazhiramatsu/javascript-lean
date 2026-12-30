import Test262ErrorIdentityLex

/-!
Standard-family cases follow the actual named classes or realm. Conditional AggregateError and SuppressedError checks run in the edition where both constructors exist. No arbitrary foreign function body or regexp is permitted. Only the foreign non-error script receives the empty-function profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean message start)

def realm : List Lexeme :=
  [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global",.semi]

def classDecl (k : Kind) : List Lexeme :=
  [.word "class",.word ("My" ++ k.name),.word "extends",.word k.name,.lc,.rc]

def access (t : Target) (k : Kind) : List Lexeme :=
  match t with
  | .here => [.word k.name]
  | .other => [.word "other",.dot,.word k.name]
  | .child => [.word ("My" ++ k.name)]

def creation (r : Target) (k : Kind) : List Lexeme :=
  [.word "new"] ++ access r k ++ [.lp] ++
    (if k = .aggregate then [.lb,.rb] else []) ++ [.rp]

def guarded (r : Target) (build : Bool) (k : Kind) : List Lexeme :=
  [.word "if",.lp,.word "typeof"] ++ access (if build then .here else r) k ++
    [.word "!==",.str (ascii "undefined"),.rp,.lc] ++
    (if r = .child then classDecl k else [])

def familyChecks (r : Target) (build : Bool) : List Kind → Tokens → Option (List Check)
  | [],[] => some []
  | [],_::_ => none
  | k::ks,ts => do
    let optional := k = .aggregate ∨ k = .suppressed
    let t ← if optional then take (guarded r build k) ts else some ts
    let arg := if build then creation r k else access r k
    let (answer,u) ← ending (← take (beginCall ++ arg) t)
    let v ← if optional then take [.rc] u else some u
    let request := if build then Subject.instanceOf r k else .constructor r k
    return ⟨request,answer⟩ :: (← familyChecks r build ks v)

def constructed (r : Target) (ts : Tokens) : Option Program := do
  let t ← if r = .child then take (standard.flatMap classDecl) ts else some ts
  let calls ← familyChecks r true kinds t
  return .checks (if r = .other then .cross else .base) calls

def plainLiteral : Ordinary → List Lexeme
  | .object => [.lc,.rc]
  | .array => [.lb,.rb]
  | .function => [.word "function",.lp,.rp,.lc,.rc]
  | .regexp => [.word "/a/g!"]

def newOther : Ordinary → List Lexeme
  | .object => [.word "Object",.lp,.rp]
  | .array => [.word "Array",.lp,.rp]
  | .function => [.word "Function",.lp,.str [],.rp]
  | .regexp => [.word "RegExp",.lp,.str (ascii "a"),.rp]

def nonErrors (r : Target) : List Ordinary → Tokens → Option (List Check)
  | [],ts => familyChecks r false kinds ts
  | tag::tags,ts => do
    let source := if r = .other then [.word "new",.word "other",.dot] ++ newOther tag
      else plainLiteral tag
    let (b,t) ← ending (← take (beginCall ++ source) ts)
    return ⟨.plain r tag,b⟩ :: (← nonErrors r tags t)

def objects (r : Target) (ts : Tokens) : Option Program := do
  let calls ← nonErrors r [.object,.array,.function,.regexp] ts
  return .checks (if r = .other then .dynamic else .base) calls

def parse : Tokens → Option Program
  | [] => none
  | ts@(⟨.word "class",_⟩::_) => constructed .child ts
  | ts@(⟨.word "var",_⟩::⟨.word "other",_⟩::_) => do
    let tail ← take realm ts
    constructed .other tail <|> objects .other tail
  | ts@(⟨.word "var",_⟩::_) => fake ts
  | ts => do
    if let some p := ctor ts then return p
    if let some p := named ts then return p
    let first ← take beginCall ts
    match first with
    | ⟨.word "new",_⟩::_ => constructed .here ts
    | ⟨.lc,_⟩::_ => objects .here ts
    | _ => return .checks .base (← primitiveChecks ts.length ts)

end JsProof.Test262.ErrorIdentity
