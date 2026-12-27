import Test262TypedArraySetup
import Test262DataViewScan

/-! Script forms with an unshadowed constructor helper and exactly
one detach of the view's own buffer. Each invocation binds the same
fresh local roles. A pair of global flags must be reset every time. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.TypedArrayDetach
open TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArraySetup TypedArrayInstances

abbrev lexAll := DataViewScan.lexAll

inductive Expected where
  | numeric (value : Nat)
  | negativeZero | name | buffer | sample
  deriving Repr, Lean.ToExpr

inductive ErrorName where
  | typeError | rangeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Trap where
  | callback | valueOf | toString
  deriving Repr, Lean.ToExpr

inductive Arguments where
  | empty | zero | bigZero
  | poison (trap : Trap)
  | twice
  | flagged (start stop : Nat)
  deriving Repr, Lean.ToExpr

inductive Probe where
  | same (getter : Getter) (expected : Expected)
  | raises (name : String) (args : Arguments) (expected : ErrorName)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  request : Request
  probe : Probe
  deriving Repr, Lean.ToExpr

namespace Parser

structure Flag where
  flag : String
  object : String
  value : Nat

inductive Globals where
  | empty
  | poison (name : String) (trap : Trap)
  | effects (first second : Flag)

structure Locals where
  ctor : String
  maker : Option String
  buffer : Option String
  sample : String

def safe (s : String) : Bool :=
  bindingName s && s != "$262" && s != "$DETACHBUFFER" && s != "isPrimitive"

def distinct : List String → Bool
  | [] => true
  | x :: xs => safe x && !xs.contains x && distinct xs

def fresh (g : Globals) (l : Locals) : Bool :=
  let names := match g with
    | .empty => []
    | .poison n _ => [n]
    | .effects a b => [a.flag,b.flag,a.object,b.object]
  distinct (l.ctor :: l.sample :: (l.maker.toList ++ l.buffer.toList ++ names))

def declaration : Reader String
  | .word kind :: .word name :: .gt :: xs =>
    if kind = "var" ∨ kind = "let" ∨ kind = "const" then some (name,xs) else none
  | _ => none

def flag (flagName : String) (ts : Tokens) : Option (Flag × Tokens) := do
  let (name, .lc :: .word "valueOf" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word actual :: .gt :: .word "true" :: .semi :: .word "return" :: .decimal n ::
    .semi :: .rc :: .rc :: .semi :: rest) ← declaration ts | none
  guard (actual = flagName ∧ n ≤ 4096)
  return (⟨flagName,name,n⟩,rest)

def hook : Reader Trap
  | .word "function" :: rest => some (.callback,rest)
  | .lc :: .word "valueOf" :: .colon :: .word "function" :: rest => some (.valueOf,rest)
  | .lc :: .word "toString" :: rest => some (.toString,rest)
  | _ => none

def globals : Reader Globals
  | .word "var" :: .word first :: .comma :: .word second :: .semi :: xs => do
    let (a,xs) ← flag first xs
    let (b,xs) ← flag second xs
    return (.effects a b,xs)
  | ts => do
    let some (name,xs) := declaration ts | return (.empty,ts)
    let (trap,.lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .rp :: .semi :: .rc :: rest) ← hook xs | none
    let tail ← match trap,rest with
      | .callback,xs => some xs
      | _,.rc :: xs => some xs
      | _,_ => none
    let .semi :: rest := tail | none
    return (.poison name trap,rest)

def start : Reader (Family × String × Option String)
  | .word helper :: .lp :: .word "function" :: .lp :: .word ctor :: xs => do
    let group ← TypedArrayInheritance.Parser.family helper
    match xs with
    | .comma :: .word maker :: .rp :: .lc :: rest => return ((group,ctor,some maker),rest)
    | .rp :: .lc :: rest => return ((group,ctor,none),rest)
    | _ => none
  | _ => none

def allocation (ctor : String) (maker : Option String) (ts : Tokens) :
    Option ((Locals × Request) × Tokens) := do
  let (name,xs) ← declaration ts
  match xs with
  | .word "new" :: .word c :: .lp :: .decimal n :: .rp :: .semi :: rest => do
    guard (ctor = c)
    return ((⟨ctor,maker,none,name⟩,.direct n),rest)
  | .word "new" :: .word c :: .lp :: .word m :: .lp :: .decimal n :: .rp :: .rp ::
      .semi :: rest => do
    guard (ctor = c ∧ maker = some m)
    return ((⟨ctor,maker,none,name⟩,.via n),rest)
  | .word m :: .lp :: .decimal n :: .rp :: .semi :: rest => do
    let (sample,.word "new" :: .word c :: .lp :: .word buf :: .comma :: .decimal off ::
      .comma :: .decimal size :: .rp :: .semi :: rest) ← declaration rest | none
    guard (ctor = c ∧ maker = some m ∧ buf = name ∧ off ≤ 32768 ∧ size ≤ 4096)
    return ((⟨ctor,maker,some name,sample⟩,.region n off size),rest)
  | _ => none

def reset (g : Globals) (ts : Tokens) : Option Tokens := do
  let .effects a b := g | return ts
  let .word x :: .gt :: .word "false" :: .semi :: .word y :: .gt :: .word "false" ::
    .semi :: rest := ts | none
  guard (x = a.flag ∧ y = b.flag)
  return rest

end Parser
end JsProof.Test262.TypedArrayDetach
