import Test262BoundInvocationFunction
import Test262Source

/-! A Script performs exactly one bound invocation. A construction
may be followed by several assertions on the same saved object. The
assertion language does not invoke the target a second time. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BoundInvocation
open JsProof.Test262.Runtime (Tokens Lexeme)
open Values (Datum)

def checkHead : Reader Bool
  | .word "assert" :: .lp :: xs => some (false,xs)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => some (true,xs)
  | _ => none

def checkTail (same : Bool) (ts : Input) : Option (Atom × Input) := do
  let (e,xs) ← if same then do
    let .comma :: more := ts | none
    paramOrLiteral more
  else some (.constant (.flag true),ts)
  match xs with
  | [.rp] | [.comma,.str _,.rp] => return (e,[])
  | .rp :: .semi :: rest | .comma :: .str _ :: .rp :: .semi :: rest => return (e,rest)
  | _ => none

def reading : Reader Readout
  | .dot :: .word "hasOwnProperty" :: .lp :: .str name :: .rp :: tail => do
    guard (ordinary name)
    return (.owns name,tail)
  | .dot :: .word "valueOf" :: .lp :: .rp :: tail => some (.unbox,tail)
  | .dot :: .word name :: tail => do
    let k := Assignments.ascii name
    guard (ordinary k)
    return (.field k,tail)
  | tail => some (.self,tail)

def results (id : String) : Nat → Input → Option (List Observation)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (same,.word actual :: xs) ← checkHead ts | none
    guard (actual == id)
    let (r,more) ← reading xs
    let (e,rest) ← checkTail same more
    return ⟨r,e⟩ :: (← results id n rest)

def invocation (wrapper : String) : Input →
    Option (List Datum × Option String × List Observation)
  | .word "var" :: .word id :: .eq :: .word "new" :: .word invoked :: .lp :: xs => do
    guard (invoked == wrapper)
    let (vs,.semi :: rest) ← arguments xs | none
    let checks ← results id 32 rest
    guard (!checks.isEmpty)
    return (vs,some id,checks)
  | ts => do
    let (same,.word invoked :: .lp :: more) ← checkHead ts | none
    guard (invoked == wrapper)
    let (vs,tail) ← arguments more
    let (e,[]) ← checkTail same tail | none
    return (vs,none,[⟨.self,e⟩])

def termNames (names : List String) : Term → Bool
  | .leaf (.binding x) | .leaf (.typeOf x) => names.contains x
  | .leaf _ => true
  | .append x y | .equal x y | .both x y => termNames names x && termNames names y

def namedTerms (names : List String) : Body → Bool
  | .plain t | .boxed t => termNames names t
  | .record _ fields => fields.all (fun f => termNames names f.2)

def localResult : Body → List String
  | .record x _ => [x]
  | _ => []

def wellScoped (p : Program) :=
  let vars := p.outer.toList.map Local.name
  let locals := p.fn.params ++ vars
  distinct ([p.fn.name,p.wrapper] ++ locals ++ localResult p.fn.body ++ p.instanceName.toList) &&
    namedTerms locals p.fn.body &&
    p.observations.all fun q => match q.expected with
      | .constant _ => true
      | .binding x => vars.contains x
      | _ => false

def decode (ts : Input) : Option Program := do
  let (alias,init) ← outer ts
  let (prop,start) ← inheritField init
  let (fn,more) ← target start
  let ((name,receiver,bound),tail) ← wrapper fn alias more
  let (vs,id,checks) ← invocation name tail
  return ⟨alias,prop,fn,name,receiver,bound,vs,id,checks⟩

def parse (ts : Tokens) : Option Program := do
  guard (safeReturn ts)
  let p ← decode (ts.map Runtime.Token.lexeme)
  guard (wellScoped p)
  return p

theorem scope {ts : Tokens} {p : Program} (parsed : parse ts = some p) :
    safeReturn ts = true ∧ wellScoped p = true := by
  obtain ⟨valid,more⟩ := DescriptorScripts.guard_then.mp parsed
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨scopedNames,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨valid,scopedNames⟩

def lexAll (s : String) : Result Tokens := do
  let chars := bytes s
  let some ts := Runtime.Lex.scan false (chars.length + 1) true chars
    | reject "syntax" "unsupported bind script"
  return ts

end JsProof.Test262.BoundInvocation
