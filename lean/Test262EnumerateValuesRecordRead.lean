import Test262EnumerateValuesRecordRun

/-! Closed sequences of successful assignments and descriptor
definitions. Only empty and constant getters are allowed. The empty
proxy handler has no aliases, and no expression can access it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateValuesRecord
open Objects DescriptorScripts
open DescriptorScripts.Parser (Tokens Reader)

abbrev lexAll := SearchScripts.lexAll

def allowed : DescriptorScripts.Expr → Bool
  | .literal => true
  | .field prev k (.closure .empty) | .field prev k (.closure (.constant _)) =>
    allowed prev && k == Assignments.ascii "get"
  | .field prev k (.scalar _) =>
    allowed prev && ["value","writable","enumerable","configurable"].any
      (fun name => Assignments.ascii name == k)
  | _ => false

def subject : Reader Bool
  | .lc :: .rc :: .semi :: ts => some (false,ts)
  | .word "new" :: .word "Proxy" :: .lp :: .lc :: .rc :: .comma ::
    .lc :: .rc :: .rp :: .semi :: ts => some (true,ts)
  | _ => none

def change (name : String) (ts : Tokens) : Option (Change × Tokens) := do
  let (s,rest) ← Parser.statement ts
  match s with
  | .act (.write (.name x) (.scalar (.constant (.text k))) (.scalar value)) =>
    guard (x == name && ordinaryName k)
    return (.write (.string k) value,rest)
  | .act (.evaluate (.apply (.define false) (.name x) (.scalar (.constant (.text k))) attrs)) =>
    guard (x == name && ordinaryName k && allowed attrs)
    return (.define (.string k) attrs,rest)
  | _ => none

def collect (name : String) : Nat → Reader (List Change)
  | _,.word "assert" :: rest => some ([],rest)
  | n+1,ts => do
    let (one,tail) ← change name ts
    let (others,rest) ← collect name n tail
    return (one::others,rest)
  | _,_ => none

def expected : Nat → Reader (List DescriptorScripts.Scalar)
  | _,.rb :: rest => some ([],rest)
  | n+1,ts => do
    let (v,tail) ← SearchScripts.Parser.scalar ts
    match tail with
    | .rb :: rest => return ([v],rest)
    | .comma :: xs => do
      let (vs,rest) ← expected n xs
      return (v::vs,rest)
    | _ => none
  | _,_ => none

def sequence (used : List String) : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,.word "var" :: .word name :: .gt :: tail => do
    guard (localName name && !used.contains name)
    let (proxy,ts) ← subject tail
    let (changes,.dot :: .word "compareArray" :: .lp :: .word "Object" :: .dot ::
      .word "values" :: .lp :: .word x :: .rp :: .comma :: .lb :: elems) ←
      collect name 129 ts | none
    guard (x == name && !changes.isEmpty)
    let (items,.rp :: .semi :: rest) ← expected 128 elems | none
    return ⟨proxy,changes,items⟩ :: (← sequence (name::used) n rest)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let commands ← sequence [] 64 (ts.map Lex.Token.kind)
  guard (!commands.isEmpty)
  return commands

end JsProof.Test262.EnumerateValuesRecord
