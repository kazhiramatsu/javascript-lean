import Test262TypedArrayRead

/-! Complete isConstructor and new assertions for the inherited
%TypedArray% methods. Preserve both paths, the receiver initializer,
the supplied arguments and the asserted Boolean. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.TypedArrayConstructors
open Objects TypedArrays Values

abbrev lexAll := Arrow.lexAll
abbrev Tokens := List Source.Kind
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

inductive KeyName where
  | word (name : String)
  | iterator
  deriving Repr, Lean.ToExpr

structure Member where
  root : String
  prototype : Bool
  key : KeyName
  deriving Repr, Lean.ToExpr

structure Seed where
  name : String
  element : Element
  count : Nat
  deriving Repr, Lean.ToExpr

inductive Argument where
  | actual (arg : Constructors.Argument)
  | single (literal : Literal)
  deriving Repr, Lean.ToExpr

structure Program where
  tested : Member
  expected : Bool
  binding : Option Seed
  constructed : Member
  args : List Argument
  deriving Repr, Lean.ToExpr

def elements : List Element :=
  [.int8,.uint8,.clamped,.int16,.uint16,.int32,.uint32,
   .float16,.float32,.float64,.bigInt64,.bigUint64]

private def locate (name : String) : List Element → Option Element
  | [] => none
  | e :: rest => if e.name = name then some e else locate name rest

def concrete (name : String) := locate name elements

private theorem locate_name {name : String} {kind : Element} {xs : List Element}
    (hit : locate name xs = some kind) : kind.name = name := by
  induction xs with
  | nil => cases hit
  | cons x xs ih =>
    rw [locate] at hit
    split at hit
    · rename_i same
      cases hit;exact same
    · exact ih hit

theorem concrete_name {name : String} {kind : Element} (hit : concrete name = some kind) :
    kind.name = name := locate_name hit

theorem concrete_exact (kind : Element) : concrete kind.name = some kind := by
  cases kind <;> rfl

namespace Parser

def key : Reader KeyName
  | .lb :: .word "Symbol" :: .dot :: .word "iterator" :: .rb :: rest =>
    some (.iterator,rest)
  | .dot :: .word name :: rest =>
    if identifier name || name == "with" then some (.word name,rest) else none
  | _ => none

def member : Reader Member
  | .word root :: .dot :: .word "prototype" :: rest => do
    guard (identifier root)
    let (k,tail) ← key rest
    return (⟨root,true,k⟩,tail)
  | .word root :: rest => do
    guard (identifier root)
    let (k,tail) ← key rest
    return (⟨root,false,k⟩,tail)
  | _ => none

def literal : Reader Literal
  | .decimal n :: rest => if n ≤ 2^53 then some (.number false n,rest) else none
  | .bigint n :: rest => some (.big n,rest)
  | .text s :: rest => some (.text s,rest)
  | .word "true" :: rest => some (.flag true,rest)
  | .word "false" :: rest => some (.flag false,rest)
  | .word "null" :: rest => some (.null,rest)
  | .word "undefined" :: rest => some (.undef,rest)
  | _ => none

def argument : Reader Argument
  | .lb :: .rb :: rest => some (.actual .array,rest)
  | .lb :: ts => do
    let (x,.rb :: rest) ← literal ts | none
    return (.single x,rest)
  | .lc :: .rc :: rest => some (.actual .object,rest)
  | .lp :: .rp :: .question :: .lc :: .rc :: rest => some (.actual .arrow,rest)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: rest => some (.actual .function,rest)
  | ts => do
    let (x,rest) ← literal ts
    return (.actual (.literal x),rest)

def arguments : Nat → Reader (List Argument)
  | _,.rp :: rest => some ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (arg,rest) ← argument ts
    match rest with
    | .rp :: tail => return ([arg],tail)
    | .comma :: tail =>
      let (more,tail) ← arguments n tail
      return (arg :: more,tail)
    | _ => none

def binding : Reader (Option Seed)
  | .word "let" :: .word name :: .gt :: .word "new" :: .word ctor :: .lp ::
      .decimal count :: .rp :: .semi :: tail => do
    guard (TypedArrayBrands.bindingName name && name != "isConstructor" && count ≤ 4096)
    return (some ⟨name,← concrete ctor,count⟩,tail)
  | ts => some (none,ts)

def endCall : Tokens → Option Tokens
  | .rp :: .semi :: rest | .comma :: .text _ :: .rp :: .semi :: rest => some rest
  | _ => none

def assertion : Reader (Member × Bool)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "isConstructor" :: .lp :: ts => do
    let (m,.rp :: .comma :: .word answer :: rest) ← member ts | none
    guard (answer == "true" || answer == "false")
    return ((m,answer == "true"),← endCall rest)
  | _ => none

def block : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
    .comma :: .lp :: .rp :: .question :: .lc :: rest => some rest
  | _ => none

def program (ts : Tokens) : Option Program := do
  let ((tested,expected),tail) ← assertion ts
  let (seed,.word "new" :: rest) ← binding (← block tail) | none
  let (candidate,.lp :: rest) ← member rest | none
  let (args,.semi :: .rc :: tail) ← arguments 8 rest | none
  let [] ← endCall tail | none
  return ⟨tested,expected,seed,candidate,args⟩

end Parser

def parse (ts : Arrow.Tokens) : Option Program := Parser.program (ts.map Source.Token.kind)

end JsProof.Test262.TypedArrayConstructors
