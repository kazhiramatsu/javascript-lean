import Test262IteratorProxyBatchLoop

/-! Recognize the shared forwarding trap and a separate template with
one lexical substitution. Raw tokens cannot create the template marker.
A supplied name is parsed independently of the action's method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProxyBatch
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open IteratorProxyMap (piece template literal factoryHead)
open Values (Text)

def leading : List Char → Option (Text × String × List Char)
  | [] => none
  | '$' :: t => do
    let (k,rest) ← IteratorEager.interpolation ('$' :: t)
    return ([],k,rest)
  | c :: t => do
    guard (c.isAlpha || c.isDigit || c == ' ' || c == ':' || c == ',' || c == '\n')
    let (xs,k,rest) ← leading t
    return (c.toNat :: xs,k,rest)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'`' :: cs => do
    if let some ((k,x),rest) := template cs then
      return IteratorTrap.marker k x line (← scan n false rest)
    let (front,name,cs) ← leading cs
    let (back,t) ← literal cs
    return ⟨.word "<label-template>",line⟩ :: ⟨.str front,false⟩ :: ⟨.word name,false⟩ ::
      ⟨.str back,false⟩ :: (← scan n false t)
  | n+1,line,c :: cs => do
    let (p,t) ← piece line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported proxy batch token"
  return ts

def items (limit : Nat) : Nat → Reader (List Entry)
  | _,.rb :: .semi :: t => some ([],t)
  | n+1,.lb :: t => do
    let (a,.comma :: .str name :: .rb :: u) ← IteratorLazy.actionItem t | none
    guard (admissible limit a)
    let e := Entry.mk a name
    if let .rb :: .semi :: rest := u then return ([e],rest)
    let (es,v) ← items limit n (← consume [.comma] u)
    return (e :: es,v)
  | _,_ => none

def advances (it : String) : Nat → Reader Nat
  | _,.word "assert" :: ts => some (0,.word "assert" :: ts)
  | n+1,ts => do
    let (m,t) ← advances it n (← consume [.word it,.dot,.word "next",.lp,.rp,.semi] ts)
    return (m+1,t)
  | 0,_ => none

def assertion (log name : String) (ts : Input) : Option (Text × Text × Text) := do
  let .str sep :: .rp :: .comma :: .word "<label-template>" :: .str front ::
    .word x :: .str back :: .rp :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,
      .word log,.dot,.word "join",.lp] ts | none
  guard (x == name)
  match t with
  | [.rc] | [.semi,.rc] => return (sep,front,back)
  | _ => none

def decode (ts : Input) : Option Program := do
  let .word "class" :: .word cls :: ts := ts | none
  let .number init :: t ← consume [.word "extends",.word "Iterator",.lc,.word "value",.eq] ts
    | none
  guard (init ≤ 4)
  let (n,.rc :: t) ← IteratorProxyField.nextBody (← consume [.semi,.word "next"] t) | none
  let (f,u) ← factoryHead t
  let t ← consume [.word "return",.word f.item,.semi,.rc,.comma,.rc,.rp,.semi] u
  let .word "const" :: .word name :: .eq :: .lb :: t := t | none
  let (e :: es,t) ← items n 5 t | none
  let (key,t) ← IteratorLazy.outer [cls,f.name] name t
  let .word "const" :: .word log :: .eq :: .lb :: .rb :: .semi :: t := t | none
  let .word "const" :: .word px :: .eq :: t := t | none
  let .word "const" :: .word id :: .eq :: t ← consume [.word "new",.word "Proxy",.lp,
    .word "new",.word cls,.lp,.rp,.comma,.word f.name,.lp,.word log,.rp,.rp,.semi] t | none
  let .word "const" :: .word label :: .eq :: t ← consume [.word key,.lb,.number 0,.rb,
    .lp,.word px,.rp,.semi] t | none
  guard (distinct [cls,f.name,name,key,log,px,id,label])
  let (k,t) ← advances id 5 (← consume [.word key,.lb,.number 1,.rb,.semi] t)
  let u ← consume [.word "assert",.dot,.word "sameValue",.lp,.word id,.dot,.word "next",
    .lp,.rp,.dot,.word "done",.comma,.word "true",.rp,.semi] t
  let (sep,front,back) ← assertion log label u
  return ⟨init,n,e::es,k,sep,front,back⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem restricted {ts p} (ok : parse ts = some p) :
    lines ts = true ∧ IteratorInputs.arrows ts = true := by
  unfold parse at ok
  obtain ⟨_,valid,_⟩ := Objects.Assign.bind_some_iff.mp ok
  exact Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)

end JsProof.Test262.IteratorProxyBatch
