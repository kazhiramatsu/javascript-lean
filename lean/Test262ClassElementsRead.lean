import Test262ClassElementsLex

/-!
An escaped IdentifierName is never a modifier. After an uninitialized
field its successor can begin a new element only at a valid ASI boundary.
An initialized field must have a semicolon or a closing brace.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

abbrev Read (α : Type) := Tokens → Option (α × Tokens)

def eat (kind : Kind) : Tokens → Option Tokens
  | ⟨found,_⟩ :: rest => if kind = found then some rest else none
  | [] => none

theorem escaped_not_modifier (tag name : String) (line : Bool) (rest : Tokens) :
    eat (.word tag) (⟨.escaped name,line⟩ :: rest) = none := rfl

def word : Read String
  | ⟨.word s,_⟩ :: rest => some (s,rest)
  | _ => none

def identifierName : Read String
  | ⟨.word s,_⟩ :: rest | ⟨.escaped s,_⟩ :: rest => some (s,rest)
  | _ => none

def literal : Read Datum
  | ⟨.natural n,_⟩ :: rest => some (.number (.ofNat n),rest)
  | ⟨.text value,_⟩ :: rest => some (.text value,rest)
  | ⟨.word "undefined",_⟩ :: rest => some (.undef,rest)
  | ⟨.word "true",_⟩ :: rest => some (.flag true,rest)
  | ⟨.word "false",_⟩ :: rest => some (.flag false,rest)
  | ⟨.word "null",_⟩ :: rest => some (.null,rest)
  | _ => none

def continuing (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨_,false⟩ :: _ => some ts
  | _ => none

private def publicName : Read String
  | ⟨.word s,_⟩ :: rest => do
    guard (s != "static" && s != "get" && s != "set" && s != "async" && s != "accessor")
    return (s,rest)
  | ⟨.escaped s,_⟩ :: rest => some (s,rest)
  | ⟨.text units,_⟩ :: rest | ⟨.lb,_⟩ :: ⟨.text units,_⟩ :: ⟨.rb,_⟩ :: rest => do
    guard (units.all fun n => n < 128 && idPart (Char.ofNat n))
    return (String.ofList (units.map Char.ofNat),rest)
  | _ => none

private def label : Read (Bool × String)
  | ⟨.hidden name,_⟩ :: rest => some ((true,name),rest)
  | ts => do
    let (name,rest) ← publicName ts
    return ((false,name),rest)

private def fieldStart : Kind → Bool
  | .word _ | .escaped _ | .hidden _ | .lb | .text _ | .star => true
  | _ => false

def fieldEnd (initialized : Bool) : Tokens → Option Tokens
  | [] => none
  | t :: rest =>
    if t.kind = .semi then some rest
    else if t.kind = .rc ∨ (initialized = false ∧ t.line = true ∧ fieldStart t.kind = true)
      then some (t :: rest)
    else none

theorem fieldEnd_source {initialized ts rest} (ok : fieldEnd initialized ts = some rest) :
    (∃ line, ts = ⟨.semi,line⟩ :: rest) ∨
    (ts = rest ∧ ∃ t tail, ts = t :: tail ∧
      (t.kind = .rc ∨ (initialized = false ∧ t.line = true ∧ fieldStart t.kind = true))) := by
  cases ts with
  | nil => cases ok
  | cons t tail =>
    rw [fieldEnd] at ok
    split at ok
    · rename_i semi
      cases ok
      left
      refine ⟨t.line,?_⟩
      rw [← semi]
    split at ok
    · rename_i legal
      cases ok
      exact .inr ⟨rfl,t,tail,rfl,legal⟩
    · cases ok

private def privateRead : Read String
  | ⟨.word "this",_⟩ :: ⟨.dot,_⟩ :: ⟨.hidden name,_⟩ :: ts => some (name,ts)
  | _ => none

private def moreReads : Nat → Tokens → Option (List String × Tokens)
  | _, ⟨.rb,_⟩ :: rest => some ([],rest)
  | n+1, ⟨.comma,_⟩ :: ts => do
    let (name,tail) ← privateRead ts
    let (more,rest) ← moreReads n tail
    return (name :: more,rest)
  | _, _ => none

private def returns (generator : Bool) (ts : Tokens) : Option (Member × Tokens) := do
  let braces ← eat .rp (← eat .lp ts)
  let expr ← continuing (← eat (.word (if generator then "yield" else "return")) (← eat .lc braces))
  if let some tail := eat .lb expr then
    guard (!generator)
    let (first,next) ← privateRead tail
    let (more,rest) ← moreReads 16 next
    return (.vector first more, ← eat .rc (← eat .semi rest))
  let (value,rest) ← literal expr
  return (if generator then .generator value else .constant value,← eat .rc (← eat .semi rest))

def item (ts : Tokens) : Option (Item × Tokens) := do
  let flag := eat (.word "static") ts
  let head := flag.getD ts
  let star := eat .star head
  let ((hidden,name),tail) ← label (star.getD head)
  guard (name != "constructor" && name != "prototype" && name != "name" &&
    name != "length" && name != "arguments" && name != "caller" && name != "__proto__")
  if star.isSome || (eat .lp tail).isSome then
    guard (!hidden)
    let (body,rest) ← returns star.isSome tail
    return (⟨flag.isSome,name,body⟩,rest)
  if let some rhs := eat .assign tail then
    let (value,rest) ← literal rhs
    return (⟨flag.isSome,name,.field hidden value⟩, ← fieldEnd true rest)
  return (⟨flag.isSome,name,.field hidden .undef⟩, ← fieldEnd false tail)

def items : Nat → Tokens → Option (List Item × Tokens)
  | _, ⟨.rc,_⟩ :: rest => some ([],rest)
  | 0, _ => none
  | n+1, ts => do
    let (first,next) ← item ts
    let (others,rest) ← items n next
    return (first :: others,rest)

end JsProof.Test262.Classes.Elements
