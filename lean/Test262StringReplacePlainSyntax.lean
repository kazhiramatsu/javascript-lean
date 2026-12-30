import Test262StringReplacePlainRun

/-! Guard every identifier and bind the parameter positions before
reading a callback expression. Undefined can originate in a primitive
argument, a normal empty body or a later var declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
namespace JsProof.Test262.StringReplacePlain.Parser
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (primitive safe)

inductive Binding where
  | none
  | object (id : String) (m : StringPatternPair.Method)
  | boolean (id : String)

def Binding.fresh (b : Binding) (id : String) :=
  safe id && match b with
  | .none => true
  | .object x _ | .boolean x => id != x

def binding : Reader Binding
  | .word "var"::.word id::.gt::.word "new"::.word "Boolean"::.semi::
      .word owner::.dot::.word "replace"::.gt::.word "String"::.dot::
      .word "prototype"::.dot::.word "replace"::.semi::t => do
    guard (safe id && id == owner)
    return (.boolean id,t)
  | t => do
    let (b,t) ← StringPatternPair.Parser.init t
    return (match b with | none => .none | some x => .object x.id x.method,t)

def value : Reader Values.Datum
  | .word "void"::.decimal 0::t => some (.undef,t)
  | t => primitive t

def converted (b : Binding) (boxed : Bool) : Reader Subject
  | .word "String"::.lp::ts => do
    match b,ts with
    | .object x m,.word id::.rp::t =>
      guard (x = id)
      return (.ordinary m boxed,t)
    | .none,t =>
      let (d,.rp::u) ← value t | none
      return (.convert d boxed,u)
    | _,_ => none
  | _ => none

def subject : Binding → Reader Subject
  | .boolean x,.word id::t => if id = x then some (.borrowed,t) else none
  | .none,.text s::t => some (.literal s,t)
  | .none,.word "function"::.lp::.rp::.lc::.word "return"::.text s::t => do
    return (.returned s,← StringPatternDirect.Parser.immediate t)
  | b,.word "new"::t => converted b true t
  | b,t => converted b false t

def first : Reader Query
  | .word "function"::.lp::.rp::.lc::.rc::.lp::.rp::t => some (.returned .undef,t)
  | .word "function"::.lp::.rp::.lc::.word "return"::t => do
    let (d,t) ← value t
    return (.returned d,← StringPatternDirect.Parser.immediate t)
  | t => do
    let (d,t) ← value t
    return (.value d,t)

def endBody : Tokens → Option Tokens
  | .rc::t | .semi::.rc::t => some t
  | _ => none

def callback : Reader Body
  | .lp::.word a::.comma::.word b::.comma::.word c::.rp::.lc::.word "return"::
      .word x::.sign false::t => do
    guard (safe a && safe b && safe c && a != b && b != c && a != c)
    match t with
    | .text suffix::u => do
      guard (x = b)
      return (.offset suffix,← endBody u)
    | .word y::.sign false::.word z::u => do
      guard (x = a ∧ y = b ∧ z = c)
      return (.joined,← endBody u)
    | _ => none
  | _ => none

inductive Ref where
  | immediate (r : Replacement)
  | localName (name : String)

def second (env : Binding) : Reader Ref
  | .word "function"::t => do
    let (b,t) ← callback t
    return (.immediate (.inline b),t)
  | ts => do
    if let some (d,t) := value ts then return (.immediate (.datum d),t)
    let .word id::t := ts | none
    guard (env.fresh id)
    return (.localName id,t)

def expression (env : Binding) (ts : Tokens) : Option (Subject × Query × Ref × Tokens) := do
  let (base,.dot::.word "replace"::.lp::t) ← subject env ts | none
  let (q,.comma::t) ← first t | none
  let (r,.rp::t) ← second env t | none
  return (base,q,r,t)

end JsProof.Test262.StringReplacePlain.Parser
