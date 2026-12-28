import Test262RegExpCursor
import Test262StringCallInputs
import ObjectLineage

/-! Ordinary Array instanceof and the Math reads used by RegExp
operands. Math.NaN is an absent property, yielding undefined. Math.PI
uses the intrinsic binary64 value from ECMA-262 (2025) §21.3.1.6.
Uninitialized var reads require a matching declaration in the reader. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOperand
open Objects
open Values (Datum Number Text)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpCursor (Evaluate)
open StringScripts (State World proto)
open PrimitiveHome (key)

def arrayCtor := RegExpCursor.initial.nodes.length
def mathId := arrayCtor + 1
def pi := Datum.number (Number.ofBits 0x400921fb54442d18)

def initial : World :=
  let root := (RegExpCursor.initial.node globalId).getD {}
  let global := (root.put (key "Array") (BoxedBrand.link arrayCtor)).put (key "Math")
    (BoxedBrand.link mathId)
  let h := RegExpCursor.initial.setNode globalId global
  let a := proto functionPrototype [(key "prototype",.data (.object 1) false false false)]
  let b := proto 0 [(key "PI",.data (.primitive pi) false false false)]
  ((h.allocate a).2.allocate b).2

def arrayChain : List Lookup :=
  [⟨globalId,key "Array",.object arrayCtor⟩,⟨arrayCtor,key "prototype",.object 1⟩]

def math (field : String) (v : Datum) : List Lookup :=
  [⟨globalId,key "Math",.object mathId⟩,⟨mathId,key field,.primitive v⟩]

theorem builtins :
    Resolved initial arrayChain ∧ Resolved initial (math "PI" pi) ∧
      Resolved initial (math "NaN" .undef) :=
  ⟨resolved rfl,resolved rfl,resolved rfl⟩

def member (h : World) (i : ObjectId) (answer : Bool) :=
  resolve h arrayChain && decide (Lineage.contains h i 1 = some answer)

theorem instance_checked (ok : member h i answer = true) :
    Resolved h arrayChain ∧ (answer = true ↔ Reach h i 1) := by
  obtain ⟨chain,walk⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨resolved chain,Lineage.contains_iff (of_decide_eq_true walk)⟩

def start : Option String → World
  | none => initial
  | some name => {initial with extra.locals := [⟨name,.undef,false⟩]}

inductive Operand where
  | value (x : StringCalls.Input)
  | absent
  | piMethod
  deriving Lean.ToExpr

def Operand.eval : Operand → Evaluate
  | .value x => x.eval
  | .absent => fun h => if resolve h (math "NaN" .undef) then some (.undef,h) else none
  | .piMethod => fun h =>
    if resolve h (math "PI" pi) then
      StringScripts.evaluate (.object [(Conversion.toStringKey,.method
        ⟨none,.give (.atom (.datum pi))⟩)]) h
    else none

theorem absent (ok : Operand.absent.eval h = some (v,t)) :
    Resolved h (math "NaN" .undef) ∧ v = .undef ∧ h = t := by
  dsimp only [Operand.eval] at ok
  split at ok
  next yes => cases ok;exact ⟨resolved yes,rfl,rfl⟩
  next => cases ok

theorem captured (ok : Operand.piMethod.eval h = some out) :
    Resolved h (math "PI" pi) := by
  dsimp only [Operand.eval] at ok
  split at ok
  next yes => exact resolved yes
  next => cases ok

def update (h : World) (i : ObjectId) : Option Operand → Option World
  | none => some h
  | some x => do
    let (v,t) ← x.eval h
    RegExpMatchReject.put t i RegExpExec.lastKey v

def Updated (h : World) (i : ObjectId) (x : Option Operand) (u : World) :=
  match x with
  | none => h = u
  | some arg => ∃ v t, arg.eval h = some (v,t) ∧ Objects.Set StringScripts.getter t i
      RegExpExec.lastKey v (.object i) 3 (.normal true,u)

theorem updated (ok : update h i x = some u) : Updated h i x u := by
  cases x with
  | none => exact Option.some.inj ok
  | some arg =>
    rw [update] at ok
    obtain ⟨⟨v,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    exact ⟨v,t,made,RegExpMatchReject.written done⟩

end JsProof.Test262.RegExpOperand
