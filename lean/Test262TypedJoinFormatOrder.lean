import Test262TypedJoinFormatText

/-!
The separator is converted twice, after map and after the typed
length snapshot respectively. If a message is present it uses a
third conversion, this time with the default hint for addition.
All three share one object and the same append-only event log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)

def message (row : Row) (h : Memory) : Option (Text × Memory) := do
  if !row.message then return ([],h)
  let d := row.value
  let (.normal v,t) ← Conversion.Exotic.run (convert d) Symbols.Constant.toPrimitive.id
    h none (argument d) | none
  let .normal s ← codec.asText v | none
  return (← ArrayJoin.append (ascii "using: ") s,t)

def normal (d : Separator) (h : Memory) : Option (Text × Memory) := do
  let (.normal s,t) ← divide d h | none
  return (s,t)

structure Steps where
  sep : Text
  expected : Memory
  actual : Memory
  label : Text
  final : Memory

def run (row : Row) : Option Steps := do
  let d := row.value
  guard (supported d)
  let (s,t) ← normal d (initial d)
  guard (decide (s.length ≤ 128))
  let (s',u) ← normal d t
  guard (decide (s = s'))
  let (label,v) ← message row u
  return ⟨s,t,u,label,v⟩

structure Ordered (row : Row) (steps : Steps) : Prop where
  ok : supported row.value = true
  width : steps.sep.length ≤ 128
  expected : divide row.value (initial row.value) =
    some (.normal steps.sep,steps.expected)
  actual : divide row.value steps.expected = some (.normal steps.sep,steps.actual)
  reported : message row steps.actual = some (steps.label,steps.final)

variable {d : Separator} {h t : Memory} {s : Text} {row : Row} {steps : Steps}

theorem from_normal (ok : normal d h = some (s,t)) : divide d h = some (.normal s,t) := by
  obtain ⟨⟨v,w⟩,hit,rest⟩ := unpack ok
  cases v with
  | normal y => cases rest;exact hit
  | _ => cases rest

theorem ordered (ok : run row = some steps) : Ordered row steps := by
  obtain ⟨_,legal,o⟩ := unpack ok
  obtain ⟨⟨x,a⟩,first,o⟩ := unpack o
  obtain ⟨_,width,o⟩ := unpack o
  obtain ⟨⟨y,b⟩,second,o⟩ := unpack o
  obtain ⟨_,same,o⟩ := unpack o
  obtain ⟨⟨m,c⟩,msg,done⟩ := unpack o
  cases done
  have eq : x = y := of_decide_eq_true (guarded same)
  subst y
  exact ⟨guarded legal,of_decide_eq_true (guarded width),
    from_normal first,from_normal second,msg⟩

theorem described (has : row.message = true) (ok : Ordered row steps) :
    ∃ v s, Conversion.Exotic.Converts (convert row.value) Symbols.Constant.toPrimitive.id
       steps.actual none (argument row.value) (.normal v,steps.final) ∧
      codec.asText v = some (.normal s) ∧
      ArrayJoin.append (ascii "using: ") s = some steps.label := by
  have msg := ok.reported
  rw [message,has] at msg
  dsimp only at msg
  obtain ⟨⟨status,last⟩,called,pending⟩ := unpack msg
  cases status with
  | normal v =>
    obtain ⟨value,text,rest⟩ := unpack pending
    cases value with
    | normal s =>
      obtain ⟨answer,append,done⟩ := unpack rest
      cases done
      exact ⟨v,s,Conversion.Exotic.run_iff.mp called,text,append⟩
    | _ => cases rest
  | _ => cases pending
end JsProof.Test262.TypedJoinFormat
