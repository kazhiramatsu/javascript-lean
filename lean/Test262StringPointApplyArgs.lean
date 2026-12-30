import Test262StringPointApplyRealm
import ObjectDenseApply

/-! Resolve the member before receiver evaluation for an explicit
Function.prototype.call or apply. The application argument is omitted
or a dense zero- or one-element literal. A single number denotes the
element, never the requested length used by the Array constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringPointApply
open Objects
open StringScripts (World State getter Argument)
open PrimitiveHome (key)
open Values (Datum Text)
open FunctionDispatch (Request)

inductive Pack where
  | direct (position : Option Datum)
  | omitted
  | array (element : Option Datum)
  deriving Repr, Lean.ToExpr

def Pack.name : Pack → String
  | .direct _ => "call"
  | .omitted | .array _ => "apply"

def Pack.id : Pack → ObjectId
  | .direct _ => callId
  | .omitted | .array _ => applyId

def values (p : Option Datum) := p.toList.map Objects.Value.primitive

def pack (h : World) : Pack → Option (Request × World)
  | .direct p => some (.call (values p),h)
  | .omitted => some (.apply .undef,h)
  | .array p => do
    let o ← Arrays.literal (some 1) ((values p).map some)
    let (i,t) := h.allocate o
    return (.apply (.object i),t)

inductive Packed (h : World) : Pack → Request → World → Prop where
  | direct : Packed h (.direct p) (.call (values p)) h
  | omitted : Packed h .omitted (.apply .undef) h
  | array : Arrays.literal (some 1) ((values p).map some) = some o →
      Arrays.lengthOf o = some ((values p).length,true) →
      h.node h.nodes.length = none →
      Packed h (.array p) (.apply (.object h.nodes.length)) (h.allocate o).2

theorem packed (ok : pack h a = some (q,t)) : Packed h a q t := by
  cases a with
  | direct => cases ok; exact .direct
  | omitted => cases ok; exact .omitted
  | array p =>
    obtain ⟨o,init,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    have size := (Arrays.literal_length init).1
    rw [List.length_map] at size
    exact .array init size (h.allocate_fresh o)

inductive Call where
  | member (subject : Text) (position : Option Datum)
  | borrowed (receiver : Argument) (params : Pack)
  deriving Repr, Lean.ToExpr

def prepare (h : World) : Call → Option (Objects.Value × Request × World)
  | .member s index => do
    let v := Objects.Value.primitive (.text s)
    let (.normal fn,t) ← StringCalls.lookup h v method | none
    if fn = method.value then some (v,.call (values index),t) else none
  | .borrowed receiver args => do
    let a ← select h
    let b ← StringCodes.ref a method.id (key args.name) args.id
    let (v,u) ← StringScripts.evaluate receiver b
    let (q,w) ← pack u args
    return (v,q,w)

inductive Prepared (h : World) : Call → Objects.Value → Request → World → Prop where
  | member : StringCalls.Lookup h method (.primitive (.text s)) t →
      Prepared h (.member s p) (.primitive (.text s)) (.call (values p)) t
  | borrowed : Selected h a → Get getter a method.id (key args.name) method.value 3
      (.normal (.object args.id),b) → StringScripts.evaluate recv b = some (v,u) →
      Packed u args q w → Prepared h (.borrowed recv args) v q w

theorem prepared (ok : prepare h c = some (v,q,t)) : Prepared h c v q t := by
  cases c with
  | member =>
    obtain ⟨⟨tag,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal fn =>
      dsimp only at rest
      split at rest
      next eq =>
        cases rest
        subst fn
        exact .member (StringCalls.looked read)
      next => cases rest
    | _ => cases rest
  | borrowed =>
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,lookup,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,receiver,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,args,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .borrowed (selected first) (StringCodes.referenced lookup) receiver (packed args)

end JsProof.Test262.StringPointApply
