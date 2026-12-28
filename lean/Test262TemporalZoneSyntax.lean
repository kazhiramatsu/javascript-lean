import ObjectTemporalZoneClock
import Test262TemporalNow
import Test262TemporalOffsetLoop
import Test262TemporalInfinityLoop

/-!
Keep failures distinct from unsupported inputs. The action refers to
the loop's current binding. Only a successful call can initialize a
result variable and subsequently read its timeZoneId.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZone
open Objects Objects.Temporal
open Objects.Temporal.ZoneString (Zone Verdict label stamp Clock)
open GeneratorMeta (V str flag key)
open Values (Text)
open TemporalInvalid (text)

inductive Expected where
  | current
  | literal (name : Text)
  deriving Lean.ToExpr

def Expected.value (input : Text) : Expected → Text
  | .current => input
  | .literal name => name

inductive Action where
  | raises
  | normal
  | observed (binding : String) (expected : Expected)
  deriving Lean.ToExpr

inductive Form where
  | standalone
  | each
  | forOf
  deriving Lean.ToExpr

structure Block where
  form : Form
  xs : List Text
  kind : Now.Kind
  action : Action
  deriving Lean.ToExpr

abbrev Program := List Block
abbrev Tokens := TemporalLex.Tokens

def agrees (k : Now.Kind) (a : Action) (x : Text) : Option Verdict → Bool
  | some (.invalid _) => match a with | .raises => true | _ => false
  | some (.valid v) =>
    match a with
    | .normal => true
    | .observed _ e => decide (k = .zonedDateTime ∧ label v = e.value x)
    | .raises => false
  | none => false

def test (k : Now.Kind) (a : Action) (x : Text) :=
  agrees k a x (ZoneString.parse x)

def Block.check (k : Now.Kind) (b : Block) :=
  decide (k = b.kind ∧ 0 < b.xs.length ∧ b.xs.length ≤ Arrays.maxLength) &&
  b.xs.all (test b.kind b.action)

def check : Program → Bool
  | [] => false
  | b::bs => decide (b.kind ≠ .instant) && (b::bs).all (Block.check b.kind)

def message : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::xs => some (0,xs)
  | '$'::'{'::'t'::'i'::'m'::'e'::'Z'::'o'::'n'::'e'::'}'::xs => message xs
  | c::xs => if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then
      message xs else none

def lexAll (s : String) : Result Tokens :=
  match TemporalInvalid.scanWith message (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported time-zone token"

namespace Read
open TemporalLex (take word string arrow Reader)
def argument (ts : Tokens) : Option (Now.Kind × Tokens) := do
  let (k,t) ← TemporalNow.Read.method ts
  return (k,← take [.lp,.word "timeZone",.rp] t)

def expected (ts : Tokens) : Option (Expected × Tokens) := do
  if let some t := take [.word "timeZone"] ts then return (.current,t)
  let (v,t) ← string ts
  return (.literal v,t)

def body (x : String) (ts : Tokens) : Option (Now.Kind × Action × Tokens) := do
  if let some (block,t) := TemporalInvalid.Read.beginAssert ts then
    let (k,t) ← argument t
    return (k,.raises,← TemporalInvalid.Read.endAssert block 0 t)
  if let some t := take [.word "const",.word x,.eq] ts then
    let (k,t) ← argument t
    let (e,t) ← expected (← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
      .word x,.dot,.word "timeZoneId",.comma] t)
    let t ← TemporalInvalid.message 0 (← take [.comma] t)
    return (k,.observed x e,← take [.rp,.semi] t)
  let (k,t) ← argument ts
  return (k,.normal,← take [.semi] t)

def items : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← string ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← items n (← take [.comma] t)
    return (x::xs,t)

def array (ts : Tokens) : Option (Block × Tokens) := do
  let declare := take [.word "const",.word "invalidStrings",.eq] ts
  let loop := take [.word "for",.lp,.word "const",.word "timeZone",.word "of"] ts
  let (xs,t) ← items 128 (← take [.lb] (declare.getD (loop.getD ts)))
  if loop.isSome then
    let (k,a,t) ← body "result" (← take [.rp,.lc] t)
    return (⟨.forOf,xs,k,a⟩,← take [.rc] t)
  let t ← if declare.isSome then take [.semi,.word "invalidStrings"] t else some t
  let t ← take [.dot,.word "forEach",.lp,.lp,.word "timeZone",.rp] t
  let (k,a,t) ← body "result" (← take [.lc] (← arrow t))
  return (⟨.each,xs,k,a⟩,← take [.rc,.rp,.semi] t)

def named (x : String) (ts : Tokens) : Option (Block × Tokens) := do
  let (v,t) ← string (← take [.word "timeZone",.eq] ts)
  let (k,a,t) ← body x (← take [.semi] t)
  return (⟨.standalone,[v],k,a⟩,t)

def more : List String → Tokens → Option Program
  | _,[] => some []
  | [],_ => none
  | x::xs,ts => do
    let (b,t) ← named x ts
    return b::(← more xs t)

end Read

def parse (ts : Tokens) : Option Program := do
  if let some (x,[]) := Read.array ts then return [x]
  let t := TemporalLex.take [.word "let"] ts
  let (a,u) ← Read.named "result" (← if t.isSome then t else TemporalLex.take [.word "const"] ts)
  if u.isEmpty then return [a]
  guard t.isSome
  if let some (b,v) := Read.array u then
    guard (TemporalLex.take [.lb] u).isSome
    if let some (c,[]) := Read.array v then
      guard (TemporalLex.take [.lb] v).isSome
      return [a,b,c]
    let .raises := a.action | none
    let .raises := b.action | none
    return a::b::(← Read.more ["result1","result2","result3","result4","result5"] v)
  let (b,[]) ← Read.named "result" u | none
  let .raises := b.action | none
  return [a,b]

end JsProof.Test262.TemporalZone
