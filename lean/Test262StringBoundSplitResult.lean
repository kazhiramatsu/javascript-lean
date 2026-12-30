import Test262StringBoundSplitTarget
import Test262IntrinsicTypeRules

/-! The result is a fresh non-callable array. Use actual property
lookups for the result binding, inherited constructor and own length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)

def checkType (j : ObjectId) (want : Text) :=
  decide (IntrinsicType.typeOf (fun _ => false) (.object j) = text want)

theorem typed (ok : checkType j want = true) (calls : IntrinsicType.Callability)
    (nonCallable : calls j = false) : IntrinsicType.typeOf calls (.object j) = text want := by
  rw [IntrinsicType.typeOf,nonCallable]
  exact of_decide_eq_true ok

def reads (p : Program) (j : ObjectId) : List Lookup :=
  let ref := binding p.names.result (.object j)
  [ref,ref,⟨j,key "constructor",.object RegExpOperand.arrayCtor⟩,
    binding "Array" (.object RegExpOperand.arrayCtor),ref,
    ⟨j,Assign.lengthKey,number p.expected.size⟩,ref]

def part (s : Text) (o : Observation) :=
  (Strings.Position.span .substring).plan (text s) [number o.lo,number o.hi]

def substring (s : Text) (o : Observation) (h : World) : Bool :=
  match StringSplit.lookup h (text s) (key "substring") with
  | some (.normal f,t) =>
    if f = .object substringFn then
      match (part s o).run StringCalls.ops t with
      | some tr => decide (tr.result = .normal (.text o.value))
      | none => false
    else false
  | _ => false

def Substring (s : Text) (o : Observation) (h : World) :=
  ∃ t u es, StringSplit.Lookup h (key "substring") (.object substringFn) (text s) t ∧
    Strings.Executes StringCalls.ops t (part s o) ⟨.normal (.text o.value),u,es⟩

theorem substring_ok (ok : substring s o h = true) : Substring s o h := by
  unfold substring at ok
  split at ok
  next f t lookup =>
    split at ok
    next found =>
      subst f
      split at ok
      next tr run =>
        obtain ⟨c,u,es⟩ := tr
        have eq : c = .normal (.text o.value) := of_decide_eq_true ok
        subst c
        exact ⟨t,u,es,StringSplit.looked lookup,Strings.run_iff.mp run⟩
      next => cases ok
    next => cases ok
  next => cases ok

end JsProof.Test262.StringBoundSplit
