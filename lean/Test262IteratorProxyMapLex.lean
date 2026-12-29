import Test262IteratorProxyMapRun

/-! Only a closed pair of callbacks is allowed inside the filtered
trap template. The two free identifiers remain tokens that the reader
must check. Plain log templates allow ASCII labels, numbers and LF. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyMap
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open Assignments (ascii)

def filtered := bytes ".filter(x => typeof x != 'object').map(x => x.toString())}`"

def template (cs : List Char) : Option ((String × String) × List Char) := do
  let (k,':' :: ' ' :: '$' :: '{' :: c :: t) ← IteratorEager.interpolation cs | none
  let (.symbol (.word args),suffix) ← Runtime.Lex.read false false c t | none
  guard (BoundInvocation.identifier args && filtered.isPrefixOf suffix)
  return ((k,args),suffix.drop filtered.length)

def literal : List Char → Option (Values.Text × List Char)
  | [] => none
  | '`' :: cs => some ([],cs)
  | c :: cs => do
    guard (c.isAlpha || c.isDigit || c == ' ' || c == ':' || c == '\n' || c == ',')
    let (xs,rest) ← literal cs
    return (c.toNat :: xs,rest)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '<','=' :: _ | '<','<' :: _ => none
  | '<',cs => some (.symbol (.word "<"),cs)
  | c,cs => IteratorTrap.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'`' :: cs => do
    if let some ((k,x),rest) := template cs then
      return IteratorTrap.marker k x line (← scan n false rest)
    let (s,t) ← literal cs
    return ⟨.str s,line⟩ :: (← scan n false t)
  | n+1,line,c :: cs => do
    let (p,t) ← piece line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported proxy map token"
  return ts

structure Factory where
  name : String
  log : String
  args : String
  key : String
  target : String
  item : String

def factoryHead (ts : Input) : Option (Factory × Input) := do
  let .word name :: .eq :: .word log :: t ← consume [.word "const"] ts | none
  let .word target :: .comma :: .word k :: .comma :: .word receiver :: t ←
    consume [.arrow,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "get",.colon,.lp] t
    | none
  let .word args :: t ← consume [.rp,.arrow,.lp,.word "..."] t | none
  let t ← consume [.rp,.arrow,.lc,.word "const",.word target,.eq,.word args,
    .lb,.number 0,.rb,.semi] t
  let .word item :: t ← consume [.word "const"] t | none
  guard (distinct [name,log,target,k,receiver,args,item])
  let t ← consume [.eq,.word "Reflect",.lb,.word k,.rb,.lp,.word "...",.word args,.rp,.semi,
    .word log,.dot,.word "push",.lp,.word "<trap-template>",.word k,.word args,.rp,.semi] t
  return (⟨name,log,args,k,target,item⟩,t)

def factoryTail (f : Factory) (t : Input) : Option Input := do
  let t ← consume [.word "switch",.lp,.word "typeof",.word f.item,.rp,.lc,
    .word "case",.str (ascii "function"),.colon,.word "return",.word f.item,.dot,.word "bind",
    .lp,.word "new",.word "Proxy",.lp,.word f.target,.comma,.word f.name,.lp,.word f.log,
    .rp,.rp,.rp,.semi] t
  let t ← consume [.word "case",.str (ascii "object"),.colon,.word "return",.word "new",
    .word "Proxy",.lp,.word f.item,.comma,.word f.name,.lp,.word f.log,.rp,.rp,.semi,
    .word "default",.colon,.word "return",.word f.item,.semi,.rc] t
  IteratorTrap.handlerEnd t

def factory (ts : Input) : Option (Factory × Input) := do
  let (f,t) ← factoryHead ts
  return (f,← factoryTail f t)

theorem filter_prefix {cs names rest} (ok : template cs = some (names,rest)) :
    ∃ c t suffix,
      IteratorEager.interpolation cs = some (names.1,':' :: ' ' :: '$' :: '{' :: c :: t) ∧
      Runtime.Lex.read false false c t = some (.symbol (.word names.2),suffix) ∧
      filtered.isPrefixOf suffix = true ∧ rest = suffix.drop filtered.length := by
  obtain ⟨piece,first,more⟩ := Objects.Assign.bind_some_iff.mp ok
  split at more
  next =>
    obtain ⟨part,arg,more⟩ := Objects.Assign.bind_some_iff.mp more
    split at more
    next =>
      obtain ⟨_,guarded,done⟩ := Objects.Assign.bind_some_iff.mp more
      cases done
      exact ⟨_,_,_,first,arg,(Bool.and_eq_true_iff.mp (GeneratorMeta.guarded guarded)).2,rfl⟩
    · cases more
  · cases more

end JsProof.Test262.IteratorProxyMap
