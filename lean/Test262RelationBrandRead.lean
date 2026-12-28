import Test262RelationBrandSyntax

/-!
Child is initialized by the enclosing static method. The two private declarations use the same spelling. The counter statements and all the expected answers are read independently. A hidden identifier after a line break following return cannot be the operand of this return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
open Values (Text Datum Number)
open Objects
open Classes (Address Slot Store)
open Classes.PrivateScope (Scope Binding Resolves resolve)

namespace Read

def take : List Tag → Tokens → Option Tokens
  | [],t => some t
  | k::ks,.basic tok::t => if tok.lexeme = k then take ks t else none
  | _,_ => none

def bool : Tokens → Option (Bool × Tokens)
  | .basic ⟨.word "true",_⟩::t => some (true,t)
  | .basic ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def afterReturn : Tokens → Option Tokens
  | .basic ⟨.word "return",_⟩::.hidden name false::t => some (.hidden name false::t)
  | .basic ⟨.word "return",_⟩::.basic ⟨k,false⟩::t => some (.basic ⟨k,false⟩::t)
  | _ => none

def hidden (name : String) : Tokens → Option Tokens
  | .hidden label _::t => if label = name then some t else none
  | _ => none

def field (t : Tokens) := do take [.semi] (← hidden "field" t)

def increment (counter : Counter) :=
  take [.lp,.rp,.lc,.word counter.name,.addEq,.number 1,.semi,.rc]

def member (counter : Counter) : Tokens → Option (Kind × Tokens)
  | .basic ⟨.word "get",_⟩::t => do
    pure (.accessor,← increment counter (← hidden "accessor" t))
  | .hidden "method" _::t => do pure (.method,← increment counter t)
  | t => do pure (.field,← field t)

def staticMethod (k : Kind) (t : Tokens) : Option Tokens := do
  let t ← take [.word "static",.word "isNameIn",.lp,.word "value",.rp,.lc] t
  take [.word "in",.word "value",.semi,.rc,.rc] (← hidden k.label (← afterReturn t))

def zero (counter : Counter) := take [.word "let",.word counter.name,.eq,.number 0,.semi]

def direct (t : Tokens) : Option (Form × Tokens) := do
  let (counted,t) := match zero .single t with
    | some t => (true,t)
    | none => (false,t)
  let (k,t) ← member .single (← take [.word "class",.word "Class",.lc] t)
  guard (counted = !(k == .field))
  pure (.direct k false,← staticMethod k t)

def child (t : Tokens) : Option (Form × Tokens) := do
  let t ← take [.word "let",.word "Child",.semi] t
  let (counted,t) ← match zero .parent t with
    | some t => do pure (true,← zero .child t)
    | none => some (false,t)
  let (k,t) ← member .parent (← take [.word "class",.word "Parent",.lc] t)
  guard (counted = !(k == .field))
  let t ← take [.word "static",.word "init",.lp,.rp,.lc,
    .word "Child",.eq,.word "class",.lc] t
  let (inner,t) ← member .child t
  guard (inner = k)
  let t ← staticMethod inner t
  let t ← take [.semi,.rc,.rc,.word "Parent",.dot,.word "init",.lp,.rp,.semi] t
  pure (.direct inner true,t)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def result (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← bool (← take [.comma] t)
  pure (b,← take [.rp,.semi] t)

def literal : Tokens → Option (Source × Tokens)
  | .basic ⟨.lc,_⟩::.basic ⟨.rc,_⟩::t => some (.literal false,t)
  | t => do pure (.literal true,← take [.lc,.str [],.colon,.number 0,.rc] t)

def instanceOf (allowed : List String) (ts : Tokens) : Option (Source × Tokens) := do
  let .basic ⟨.word id,_⟩::t ← take [.word "new"] ts | none
  guard (allowed.contains id)
  pure (.instance id,← take [.lp,.rp] t)

def counter (nested : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let .basic ⟨.word name,_⟩::.basic ⟨.comma,_⟩::.basic ⟨.number n,_⟩::t := ts | none
  let which ← match nested,name with
    | false,"count" => some Counter.single
    | true,"parentCount" => some Counter.parent
    | true,"childCount" => some Counter.child
    | _,_ => none
  guard (n ≤ 1)
  let t ← match t with
    | .basic ⟨.comma,_⟩::.basic ⟨.str _,_⟩::t => some t
    | _ => some t
  pure (.counter which n,← take [.rp,.semi] t)

def answer (nested : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let name := if nested then "Child" else "Class"
  let t ← take [.word name,.dot,.word "isNameIn",.lp] ts
  let (arg,t) ← literal t <|> instanceOf (if nested then ["Parent","Child"] else ["Class"]) t
  let (expected,t) ← result (← take [.rp] t)
  pure (.answer arg expected,t)

def probes (nested hasCounter : Bool) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let t ← same ts
    let (q,t) ← answer nested t <|> (if hasCounter then counter nested t else none)
    pure (q::(← probes nested hasCounter n t))

def present (ts : Tokens) : Option Program := do
  let (.direct k nested,t) ← direct ts <|> child ts | none
  let calls ← probes nested (!(k == .field)) 8 t
  guard (calls.any fun q => match q with
    | .answer .. => true
    | _ => false)
  pure ⟨.direct k nested,calls⟩

end Read

end JsProof.Test262.RelationBrand
