import Test262RegExpExecSliceRead

/-! Direct Unicode calls can also contain two non-nested groups.
A negated ASCII escape is complemented in the point alphabet. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecColumns
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpExecSlice (LocalResult bound)
open RegExpCore (Code Pattern)
open RegExpBorrowedText (alphabet)
open JsProof.RegExp.Property.UCD (item0)
open RegExpExecSlice (full)

def excludedASCII := RegExpTable.character item0.table true
def escaped := [92,80,123] ++ RegExpProperty.spelling "ASCII" ++ [125]

theorem excluded_exact (valid : c < 0x110000) :
    excludedASCII.accepts false c = true ↔ JsProof.RegExp.Property.Atom.accepts
      ⟨item0.table,true⟩ c :=
  RegExpTable.exact_escape (by decide) valid

def atom (s : Text) :=
  if s = escaped then some (Pattern.one excludedASCII)
  else RegExpExecSlice.body true s

def group : Text → Option (Pattern × Text)
  | 40 :: xs => do
    let 41 :: t := xs.dropWhile (· != 41) | none
    return (← atom (xs.takeWhile (· != 41)),t)
  | _ => none

def groups (xs : Text) : Option Pattern := do
  let (a,t) ← group xs
  let (b,[]) ← group t | none
  return .seq (.group 1 a) (.group 2 b)

theorem ordered (ok : groups xs = some p) :
    ∃ a t b, group xs = some (a,t) ∧ group t = some (b,[]) ∧
      p = Pattern.seq (.group 1 a) (.group 2 b) := by
  obtain ⟨⟨a,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,u⟩,second,done⟩ := Assign.bind_some_iff.mp rest
  cases u with
  | nil => cases done; exact ⟨a,t,b,first,second,rfl⟩
  | cons => cases done

def compile (two : Bool) (r : Literal) : Option Code := do
  guard (decide (full r.flags = some true))
  let s := alphabet ⟨false,true⟩ r.raw
  let p ← (if two then groups else atom) s
  return ⟨p,if two then 2 else 0,false,false,false⟩

theorem compiled (ok : compile two r = some c) :
    full r.flags = some true ∧
    (if two then groups else atom) (alphabet ⟨false,true⟩ r.raw) = some c.pattern ∧
    c.captures = (if two then 2 else 0) ∧ c.global = false ∧
    c.sticky = false ∧ c.fold = false := by
  obtain ⟨_,flags,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,hit,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have valid := of_decide_eq_true (GeneratorMeta.guarded flags)
  exact ⟨valid,hit,rfl,rfl,rfl,rfl⟩

theorem identical (two : Bool) (s : Text) :
    compile two ⟨s,[117]⟩ = compile two ⟨s,[118]⟩ := rfl

end JsProof.Test262.RegExpExecColumns
