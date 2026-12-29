import Test262StringPatternPosition
import Test262RegExpMatchGate

/-! lastIndex is a writable own data property. A requested update
requires a successful [[Set]] with the retained RegExp as receiver.
The position calculated via lastIndexOf additionally checks the
inherited method at the instant of that calculation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPatternCursor
open Objects
open Values (Text Number)
open StringScripts (World getter)
open RegExpExec (lastKey)
open StringPatternValues (Read read read_ok)

def indexValue (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

def method (h : World) (s : Text) : Position → Option World
  | .last _ _ => do
    let (.normal (.object i),u) ←
      get getter h StringPattern.stringProto (PrimitiveHome.key "lastIndexOf") (.primitive (.text s)) 3
      | none
    guard (i == lastId)
    return u
  | _ => some h

def put (h : World) (i : ObjectId) (s : Text) : Option Position → Option (Nat × World)
  | none => some (0,h)
  | some pos => do
    let u ← method h s pos
    let n ← eval s pos
    guard (decide (n ≤ 65535))
    let t ← RegExpMatchReject.put u i lastKey (indexValue n)
    return (n,t)

inductive Written (h : World) (i : ObjectId) (s : Text) :
    Option Position → Nat → World → Prop where
  | fresh : Written h i s none 0 h
  | explicit : method h s pos = some u → Evaluated s pos n → Bits n →
      Objects.Set getter u i lastKey (indexValue n) (.object i) 3 (.normal true,t) →
      Written h i s (some pos) n t

theorem written (ok : put h i s p = some (n,t)) : Written h i s p n t := by
  cases p with
  | none => cases ok; exact .fresh
  | some pos =>
    rw [put] at ok
    obtain ⟨u,selectedIn,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨j,value,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,small,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,updated,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have bound : n ≤ 65535 := of_decide_eq_true (GeneratorMeta.guarded small)
    exact .explicit selectedIn (evaluated value)
      (Number.natural_exact (Nat.le_trans bound (by decide))) (RegExpMatchReject.written updated)

def observe (h : World) (i : ObjectId) (n : Nat) : Bool :=
  decide (read h i lastKey = some (indexValue n))

theorem observed (ok : observe h i n = true) : Read h i lastKey (indexValue n) :=
  read_ok (of_decide_eq_true ok)

end JsProof.Test262.StringPatternCursor
