import Test262TemporalTargetProgram

/-!
Parse the getter and the actual Reflect arguments, forbidding a line
break after throw. Class declarations must bind the same derived name
throughout the constructor and prototype checks. Restrict identifier
generation to a disjoint prefix and the base family.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTarget
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Target
open GeneratorMeta (key ascii V)
open TemporalHelpers (Matches Helper)
open TemporalBuiltin (ValueSlot PrototypeSlot)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

namespace Read
open TemporalLex (Reader take word family endTest)
open TemporalConstruct (argumentList literal)

def array : Nat → Reader (List Literal)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← literal ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← array n (← take [.comma] t)
    return (x::xs,t)

def poison (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "newTarget",.eq,.word "Object",.dot,.word "defineProperty",.lp,
    .word "function",.lp,.rp,.lc,.rc,.dot,.word "bind",.lp,.rp,.comma,
    .str (ascii "prototype"),.comma,.lc,.word "get",.lp,.rp,.lc,.word "throw"] ts
  let ⟨.js (.word "new"),false⟩::t := t | none
  let t ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi,
    .word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "Reflect",.dot,.word "construct",.lp] t
  let (f,t) ← family t
  let (xs,t) ← array 11 (← take [.comma,.lb] t)
  let t ← take [.comma,.word "newTarget",.rp] t
  let [] ← take [.rc,.rp,.semi] ((take [.semi] t).getD t) | none
  return ⟨⟨f,xs⟩,.throws⟩

def fields : Nat → Reader (List Literal)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    let t ← take [.comma] ts
    let (x,t') ← literal t
    if let .integer 0 := x then guard ((take [.minus] t).isNone)
    let (xs,t) ← fields n t'
    return (x::xs,t)

def observation : Reader Expect := fun ts => do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "instance",
      .dot,.word "epochNanoseconds",.comma] ts then
    let (.big n,t) ← literal t | none
    return (.epoch n,← endTest t)
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.duration,.date,.dateTime,.time,.monthDay,.yearMonth]
  let h ← methods.find? fun k => k.name == name
  let (xs,t) ← fields h.arity (← take [.lp,.word "instance"] t)
  return (.fields h xs,← endTest t)

def subclassed (ts : Tokens) : Option Program := do
  let (id,t) ← word (← take [.word "class"] ts)
  let (f,t) ← family (← take [.word "extends"] t)
  guard (id = "Custom" ++ f.name)
  let t ← take [.lc,.rc,.word "const",.word "instance",.eq,.word "new",.word id,.lp] t
  let (args,t) ← argumentList 11 t
  let (observation,t) ← observation (← take [.semi] t)
  let t ← endTest (← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "instance",.rp,.comma,.word id,.dot,.word "prototype"] t)
  let inst := [.word "assert",.lp,.word "instance",.word "instanceof"]
  let t ← endTest (← take (inst ++ [.word id]) t)
  let [] ← endTest (← take (inst ++ [.word "Temporal",.dot,.word f.name]) t) | none
  return ⟨⟨f,args⟩,observation⟩
end Read

def parse (ts : Tokens) := Read.poison ts <|> Read.subclassed ts

end JsProof.Test262.TemporalTarget
