import Test262UpdateSyntax

/-!
Only constant property keys with no possible user conversion. A line
terminator before a postfix operator, including within a block comment,
always prevents fusion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
open Compound.Read (binding)


def direction : Reader Direction
  | ⟨.increment,_⟩::t => some (.inc,t)
  | ⟨.word "--",_⟩::t => some (.dec,t)
  | _ => none

def field : Reader Key
  | ⟨.dot,_⟩::t => do
    let (x,t) ← binding t
    guard (x != "name" && x != "length" && x != "prototype")
    return (key x,t)
  | ⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::t => do
    guard (n < 256)
    return (key (toString n),t)
  | _ => none

def path : Nat → Reader (List Key)
  | 0,_ => none
  | fuel+1,t => do
    if let some (k,t) := field t then
      let (more,t) ← path fuel t
      return (k::more,t)
    return ([],t)

def target : Nat → Reader Target
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.lp] t then
      let (ref,t) ← target fuel t
      return (ref,← take [.rp] t)
    let (x,t) ← binding ((take [.word "this",.dot] t).getD t)
    let (keys,t) ← path 8 t
    return (⟨x,keys⟩,t)

def subject (t : Tokens) : Option (Subject × Tokens) := do
  if let some (dir,t) := direction t then
    let (ref,t) ← target 8 t
    return (.update ⟨dir,.before⟩ ref,t)
  let (ref,t) ← target 8 t
  if let some (dir,rest) := direction t then
    sameLine t
    return (.update ⟨dir,.after⟩ ref,rest)
  return (.read ref,t)

def expr (t : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.word "isNaN",.lp] t then
    let (e,t) ← subject t
    return (⟨true,e⟩,← take [.rp] t)
  let (e,t) ← subject t
  return (⟨false,e⟩,t)

def expected (t : Tokens) : Option (Expected × Tokens) := do
  let (v,t) ← literal t
  if let .primitive (.number a) := v then
    let plus := take [.plus] t
    if let some rest := plus <|> take [.minus] t then
      let (.primitive (.number b),t) ← literal rest | none
      return (.sum plus.isNone a b,t)
  return (.direct v,t)

def leading : Nat → Reader (List V)
  | 0,_ => none
  | fuel+1,t => do
    if let some (v,tail) := literal t then
      if let some rest := take [.comma] tail then
        let (vs,last) ← leading fuel rest
        return (v::vs,last)
    return ([],t)

def nested : Nat → Reader (List Container × V)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.lc] t then
      let (x,t) ← binding t
      let ((parts,v),t) ← nested fuel (← take [.colon] t)
      return ((.field x::parts,v),← take [.rc] t)
    if let some t := take [.lb] t then
      let (vs,t) ← leading 16 t
      let ((parts,v),t) ← nested fuel t
      return ((.items vs::parts,v),← take [.rb] t)
    let (v,t) ← literal t
    return (([],v),t)

def init (t : Tokens) : Option (Init × Tokens) := do
  if let some rest := take [.lc,.rc] t then return (.empty,rest)
  if let some rest := take [.word "new",.word "Object",.lp,.rp] t then
    return (.empty,rest)
  if let some t := take [.word "function",.lp,.rp,.lc,.word "return"] t then
    sameLine t
    let (v,t) ← literal t
    return (.function v,← take [.rc] ((take [.semi] t).getD t))
  if let some t := take [.word "new"] t then
    let (b,t) ← ObjectBox.Read.ctor t
    let (v,t) ← literal (← take [.lp] t)
    return (.wrapper b v,← take [.rp] t)
  if let some ((parts,v),t) := nested 8 t then return (.data parts v,t)
  let (e,t) ← expr t
  return (.evaluate e,t)

theorem postfix_same_line {t : Tokens} {op : Direction} {rest : Tokens} {x : Target}
    {before : Tokens} (noPrefix : direction t = none)
    (read : target 8 t = some (x,before)) (after : direction before = some (op,rest))
    (ok : subject t = some (.update ⟨op,.after⟩ x,rest)) :
    before.head?.any (fun tok => !tok.line) = true := by
  rw [subject,noPrefix] at ok
  dsimp only at ok
  rw [read] at ok
  obtain ⟨⟨_,_⟩,chosen,ok⟩ := unpack ok
  cases chosen
  rw [after] at ok
  obtain ⟨_,same,_⟩ := unpack ok
  exact guarded same

end Read
end JsProof.Test262.Update
