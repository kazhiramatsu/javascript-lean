import Test262EntrySequenceRun
import Test262SearchEffectsSyntax

/-! The lexer reuses SearchEffects.prepare to distinguish ++ from two
separated unary plus signs. The reserved slot is allowed only as a
prefix update. A line break before it is legal. Raw arrows and raw
unquoted question marks have no spelling in this language. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open Values
open DescriptorScripts.Parser (Tokens Reader)
open EntryArray (closeObject)
open Assignments (ascii)

def lexAll (body : String) : Result Lex.Tokens := do
  let normalized ← SearchEffects.prepare body
  let masked ← Lex.prepare normalized
  let some stripped := Assignments.stripComments masked.1 | reject "syntax" "invalid comment"
  let some rewritten := Arrow.prepare stripped | reject "syntax" "invalid assignment"
  let ts ← Source.lexAll rewritten
  Lex.restore masked.2 ts

theorem lex_stages {body normalized : String} {masked : String × List Lex.Slot}
    {stripped rewritten : String} {plain : Source.Tokens} {ts : Lex.Tokens}
    (inc : SearchEffects.prepare body = .ok normalized)
    (mask : Lex.prepare normalized = .ok masked)
    (clean : Assignments.stripComments masked.1 = some stripped)
    (rewrite : Arrow.prepare stripped = some rewritten)
    (scanned : Source.lexAll rewritten = .ok plain)
    (restored : Lex.restore masked.2 plain = .ok ts) :
    lexAll body = .ok ts := by
  simp only [lexAll,inc,bind,Except.bind,mask,clean,rewrite,scanned,restored]

structure Hooks where
  effects : String
  builder : String
  first : Format
  second : Format
  toKey : Format
  keySuffix : Text
  valueSuffix : Text
  opened : Text

def Hooks.style (layout : Hooks) (tick : Text) : Recording :=
  ⟨layout.first,layout.second,layout.toKey,layout.keySuffix,layout.valueSuffix,
    layout.opened,tick⟩

def push (effects label : String) : Reader Format
  | .word receiver :: .dot :: .word "push" :: .lp :: .text left :: .sign false ::
    .word arg :: .sign false :: .text right :: .rp :: .semi :: rest => do
    guard (effects == receiver && label == arg)
    return (⟨left,right⟩,rest)
  | _ => none

def suffixValue (label : String) : Reader Text
  | .word "return" :: .word arg :: .sign false :: .text right ::
    .semi :: .rc :: more => do
    guard (arg == label)
    return (right,more)
  | _ => none

def access (expected : String) : Tokens → Option Tokens
  | .word "get" :: .text index :: .lp :: .rp :: .lc :: rest => do
    guard (decide (index = ascii expected))
    return rest
  | _ => none

def firstGetter (effects label : String) (ts : Tokens) : Option ((Format × Format × Text) × Tokens) := do
  let body ← access "0" ts
  let (first,.word "return" :: .lc :: .word "toString" :: .colon :: .word "function" ::
    .lp :: .rp :: .lc :: method) ← push effects label body | none
  let (toKey,rest) ← push effects label method
  let (suffix,tail) ← suffixValue label rest
  let .semi :: .rc :: .comma :: more ← closeObject tail | none
  return ((first,toKey,suffix),more)

def setup : Reader (Option Hooks)
  | .word "var" :: .word e :: .gt :: .lb :: .rb :: .semi :: .word "function" ::
    .word make :: .lp :: .word label :: .rp :: .lc :: .word "return" :: .lc :: body => do
    guard (EntryArray.fresh [e,make,label])
    let ((first,toKey,keySuffix),more) ← firstGetter e label body
    let (second,rest) ← push e label (← access "1" more)
    let (valueSuffix,tail) ← suffixValue label rest
    let .semi :: .rc :: endBody ← closeObject tail | none
    return (some ⟨e,make,first,second,toKey,keySuffix,valueSuffix,[]⟩,endBody)
  | ts => some (none,ts)

def opening : Option Hooks → Reader (Option Hooks)
  | none,ts => some (none,ts)
  | some info,.word receiver :: .dot :: .word "push" :: .lp :: .text text ::
    .rp :: .semi :: rest => do
    guard (info.effects == receiver)
    return (some {info with opened := text},rest)
  | _,_ => none

def tick (counter : String) : Option Hooks → Reader (Option Recording)
  | none,ts => some (none,ts)
  | some info,.word receiver :: .dot :: .word "push" :: .lp :: .text head ::
    .sign false :: .word n :: .rp :: .semi :: rest => do
    guard (info.effects == receiver && n == counter)
    return (some (info.style head),rest)
  | _,_ => none

end JsProof.Test262.EntrySequence
