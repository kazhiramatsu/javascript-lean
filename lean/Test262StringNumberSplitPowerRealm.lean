import Test262StringSplitPower
import Test262StringHintArguments
import Test262RoundMV

/-! A projected, unmodified realm with Number and String constructors,
their distinct prototype objects, Array, Math and the pow function.
The numeric receiver is boxed before borrowing the split method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNumberSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitPower (Power)

open BoxedBrand (link)
open RegExpMatch (Lookup)

inductive Inspection where
  | item | all
  deriving Lean.ToExpr

structure Program where
  literal : RoundMV.Literal
  digit : Nat
  limit : Power
  expected : List Text
  inspect : Inspection
  deriving Lean.ToExpr

def operands (p : Program) := [(2,p.limit.exponent)]

def base := StringSplit.initial.nodes.length
def root := base+4

def initial : World :=
  let h := StringSplit.initial
  { h with nodes := h.nodes ++ [
    proto 0 [(key "prototype",link 10)],proto 0 [(key "prototype",link 13)],
    proto 0 [(key "pow",link (base+3))],{},
    proto 0 [(key "Number",link base),(key "String",link (base+1)),
      (key "Math",link (base+2)),(key "Array",link 24)]] }

def number : Lookup := ⟨root,key "Number",.object base⟩
def owners : List Lookup :=
  [number,⟨base,key "prototype",.object 10⟩,
    ⟨root,key "String",.object (base+1)⟩,⟨base+1,key "prototype",.object 13⟩]
def functionReads : List Lookup :=
  [⟨root,key "Math",.object (base+2)⟩,⟨base+2,key "pow",.object (base+3)⟩]

def prepare (n : Number) : Option (ObjectId × World) := do
  let _ ← guard (RegExpMatch.resolve initial [number])
  let (.object i,t) ← StringHint.box initial (.number n) | none
  let _ ← guard (RegExpMatch.resolve t owners)
  let u ← StringSplit.copy t 10
  let (.normal f,v) ← StringSplit.lookup u (.object i) splitKey | none
  if f = splitFn then
    let _ ← guard (RegExpMatch.resolve v functionReads)
    return (i,v)
  else none

def Prepared (n : Number) (i : ObjectId) (v : World) :=
  ∃ t u, RegExpMatch.Resolved initial [number] ∧
    StringHint.Boxed initial (.number n) (.object i) t ∧ RegExpMatch.Resolved t owners ∧
    StringSplit.Copied t 10 u ∧ StringSplit.Lookup u splitKey splitFn (.object i) v ∧
    RegExpMatch.Resolved v functionReads

theorem prepared (ok : prepare n = some (i,v)) : Prepared n i v := by
  unfold prepare at ok
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,box,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next j t =>
    obtain ⟨_,protos,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,borrow,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨call,method,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next f w =>
      split at rest
      next found =>
        subst f
        obtain ⟨_,roots,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        exact ⟨t,u,RegExpMatch.resolved (GeneratorMeta.guarded first),StringHint.boxed box,
          RegExpMatch.resolved (GeneratorMeta.guarded protos),StringSplit.copied borrow,
          StringSplit.looked method,RegExpMatch.resolved (GeneratorMeta.guarded roots)⟩
      next => cases rest
    next => cases rest
  next => cases rest

end JsProof.Test262.StringNumberSplitPower
