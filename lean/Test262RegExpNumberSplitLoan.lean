import Test262RegExpTextSeparatorCall
import Test262LiteralEvalInput
import Test262RoundMV

/-! Borrow the String method by ordinary assignment. Resolve both
prototype paths in evaluation order. The method then comes from the
Number prototype with the original primitive receiver. The optional
direct eval accepts only a closed literal in a string-enabled host. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpNumberSplit
open Objects
open StringScripts (World getter proto)
open Values (Text Number)
open RegExpTextSeparator (methodId)
open StringSplit (splitKey)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpConstructor (protoKey)

def numberId := RegExpTextSeparator.initial.nodes.length
def stringId := numberId + 1
def evalId := numberId + 2
def intrinsic (i : ObjectId) := proto functionPrototype [(protoKey,.data (.object i) false false false)]

def initial : World :=
  let h := RegExpTextSeparator.initial
  let root := (h.node globalId).getD {}
  let bound := ((root.put (key "Number") (BoxedBrand.link numberId)).put
    (key "String") (BoxedBrand.link stringId)).put (key "eval") (BoxedBrand.link evalId)
  let t := h.setNode globalId bound
  {t with nodes := t.nodes ++ [intrinsic 10,intrinsic 13,proto functionPrototype]}

def path : List Lookup :=
  [⟨globalId,key "Number",.object numberId⟩,⟨numberId,protoKey,.object 10⟩,
   ⟨globalId,key "String",.object stringId⟩,⟨stringId,protoKey,.object 13⟩,
   ⟨13,splitKey,.object methodId⟩]

def loan (h : World) : Option World := do
  if resolve h path then
    let (.normal true,t) ← Objects.set getter h 10 splitKey (.object methodId) (.object 10) 3 | none
    return t
  else none

structure Borrowed (h t : World) : Prop where
  targets : Resolved h path
  assigned : Objects.Set getter h 10 splitKey (.object methodId) (.object 10) 3 (.normal true,t)

theorem borrowed (ok : loan h = some t) : Borrowed h t := by
  unfold loan at ok
  split at ok
  next found =>
    obtain ⟨out,write,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next => cases tail;exact ⟨resolved found,set_iff.mpr write⟩
    next => cases tail
  next => cases ok

def receiver (n : Number) := Objects.Value.primitive (.number n)

theorem called (ok : RegExpTextSeparator.lookup h (receiver n) = some t) :
    Get getter h 10 splitKey (receiver n) 3 (.normal (.object methodId),t) := by
  cases RegExpTextSeparator.looked ok with
  | primitive found read =>
    have same : some 10 = _ := found
    cases same
    exact read

def evalName : Lookup := ⟨globalId,key "eval",.object evalId⟩

def limit (h : World) : Option Text → Option Objects.Value
  | none => some .undef
  | some s => if evalName.check h then (LiteralEval.decode s).map Objects.Value.primitive else none

inductive Limit (h : World) : Option Text → Objects.Value → Prop where
  | omitted : Limit h none .undef
  | evaluated : evalName.Read h → LiteralEval.Closed s d →
      (∀ allow, LiteralEval.permitted allow s = some d ↔ allow s = true) →
      Limit h (some s) (.primitive d)

theorem limited (ok : limit h a = some v) : Limit h a v := by
  cases a with
  | none => cases ok;exact .omitted
  | some s =>
    rw [limit] at ok
    split at ok
    next name =>
      cases parsed : LiteralEval.decode s with
      | none => rw [parsed] at ok;cases ok
      | some d =>
        rw [parsed] at ok
        cases ok
        exact .evaluated (Lookup.read name) (LiteralEval.decoded parsed)
          fun allow => by rw [LiteralEval.policy,and_iff_left parsed]
    next => cases ok

end JsProof.Test262.RegExpNumberSplit
