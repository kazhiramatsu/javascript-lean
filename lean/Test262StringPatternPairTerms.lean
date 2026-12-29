import Test262StringPatternPairRun

/-! Track all var declarations. Reference operands must have a
matching uninitialized var and cannot alias another binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternPair.Parser
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe primitive subject)

structure Local where
  id : String
  method : Method

def init : Reader (Option Local)
  | .word "var"::.word id::.gt::.lc::t => do
    guard (safe id)
    match t with
    | .word "toString"::.colon::.word "function"::.lp::.rp::.lc::.rc::.rc::.semi::u =>
      return (some ⟨id,.toString⟩,u)
    | .word "valueOf"::.colon::.word "function"::.lp::.rp::.lc::.rc::.comma::
        .word "toString"::.colon::.word "void"::.decimal 0::.rc::.semi::u =>
      return (some ⟨id,.valueOf⟩,u)
    | _ => none
  | t => some (none,t)

def input : Option Local → Reader Input
  | none,t => do
    let ((s,mode),t) ← subject t
    return (.text s mode,t)
  | some ref,.word "String"::.lp::.word id::.rp::t =>
    if ref.id = id then some (.object ref.method false,t) else none
  | some ref,.word "new"::.word "String"::.lp::.word id::.rp::t =>
    if ref.id = id then some (.object ref.method true,t) else none
  | _,_ => none

def plain (s : Values.Text) := s.all (fun c =>
  c == 32 || c == 95 || (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122))

def argument : Reader Argument
  | .rp::t => some (.omitted,t)
  | .word "void"::.decimal 0::.rp::t => some (.primitive .undef,t)
  | .word "function"::.lp::.rp::.lc::.rc::.lp::.rp::.rp::t => some (.immediate,t)
  | t => do
    if let some (d,.rp::u) := primitive t then
      if let .text s := d then guard (plain s)
      return (.primitive d,u)
    let .word id::.rp::u := t | none
    guard (safe id)
    return (.declared id,u)

structure Names where
  initial : Option String
  matched : String
  expected : String

def Names.fresh (n : Names) (id : String) :=
  safe id && id != n.matched && id != n.expected && some id != n.initial

def opening (ts : Tokens) : Option (Names × Program × Tokens) := do
  let (binding,.word "var"::.word x::.gt::t) ← init ts | none
  let (subject,.dot::.word "match"::.lp::t) ← input binding t | none
  let (a,.semi::.word "var"::.word y::.gt::.word "RegExp"::.lp::t) ← argument t | none
  let (b,.dot::.word "exec"::.lp::.text s::.rp::.semi::t) ← argument t | none
  let ref := binding.map Local.id
  guard (safe x && safe y && x != y && some x != ref && some y != ref && StringPattern.charRange s && s.length ≤ 192)
  return (⟨ref,x,y⟩,⟨subject,a,b,s⟩,t)

def uses (id : String) : Argument → Bool
  | .declared x => id == x
  | _ => true

def ending (n : Names) (i : String) (p : Program) : Tokens → Bool
  | [] => match p.first,p.second with
    | .declared _,_ | _,.declared _ => false
    | _,_ => true
  | [.word "var",.word x,.semi] => n.fresh x && i != x && uses x p.first && uses x p.second
  | _ => false

end JsProof.Test262.StringPatternPair.Parser
