import Test262RegExpArray

/-! Resolve the global String binding and Math.PI independently of the
subject and the asserted input. The function call on a Number performs
ToString. Check its decimal spelling and round-trip in the shared codec. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrayTail
open Objects
open Values (Datum Text Number)
open StringScripts (World proto getter)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpUnit (indexKey inputKey)
open RegExpMatchReject (put written)
open PrimitiveHome (key)

def ctor := RegExpOperand.initial.nodes.length
def initial : World :=
  let h := RegExpOperand.initial
  let root := (h.node globalId).getD {}
  let t := (h.allocate (proto functionPrototype)).2
  t.setNode globalId (root.put (key "String") (BoxedBrand.link ctor))

def path : List Lookup :=
  ⟨globalId,key "String",.object ctor⟩ :: RegExpOperand.math "PI" RegExpOperand.pi

theorem intrinsic : Resolved initial path := resolved rfl

def pi := Number.ofBits 0x400921fb54442d18

inductive Input where
  | literal (s : Text)
  | stringPi
  deriving Lean.ToExpr

def render (n : Number) : Option Text := do
  let s ← NumberText.render n
  if Strings.allowed s then some s else none

theorem rendered (h : World) (ok : render n = some s) :
    NumberText.spelling n = s ∧ NumericText.toNumber s = some (NumberText.canonical n) ∧
    Strings.Coerced StringCalls.ops h (.primitive (.number n)) .string
      StringCalls.ops.codec.asText (.normal s,h) := by
  obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp ok
  split at done
  next valid =>
    cases done
    obtain ⟨spelling,roundtrip⟩ := NumberText.render_iff.mp hit
    refine ⟨spelling,roundtrip,.value (Conversion.Exotic.run_iff.mp rfl) ?_⟩
    change Option.bind (NumberText.render n) (fun xs =>
      if Strings.allowed xs then some (Objects.Completion.normal xs) else none) = _
    rw [hit]
    dsimp only [Option.bind]
    rw [ite_eq_left valid]
  next => cases done

def evaluate (h : World) : Input → Option Text
  | .literal s => some s
  | .stringPi => if resolve h path then render pi else none

inductive Evaluated (h : World) : Input → Text → Prop where
  | literal : Evaluated h (.literal s) s
  | pi : Resolved h path → NumberText.spelling pi = s →
      NumericText.toNumber s = some (NumberText.canonical pi) →
      Strings.Coerced StringCalls.ops h (.primitive RegExpOperand.pi) .string
        StringCalls.ops.codec.asText (.normal s,h) → Evaluated h .stringPi s

theorem evaluated (ok : evaluate h input = some s) : Evaluated h input s := by
  cases input with
  | literal => cases ok;exact .literal
  | stringPi =>
    rw [evaluate] at ok
    split at ok
    next valid =>
      obtain ⟨spell,parsed,conv⟩ := rendered h ok
      exact .pi (resolved valid) spell parsed conv
    next => cases ok

structure Expected where
  entries : List Datum
  index : Datum
  input : Input
  brand : Option Bool
  deriving Lean.ToExpr

def Expected.items (x : Expected) := x.entries.map (fun d => some (Objects.Value.primitive d))

def make (h : World) (x : Expected) : Option (ObjectId × World) := do
  let arr ← Arrays.literal (some 1) x.items
  let (i,t) := h.allocate arr
  let u ← put t i indexKey (.primitive x.index)
  let s ← evaluate u x.input
  let w ← put u i inputKey (.primitive (.text s))
  return (i,w)

def Made (h : World) (x : Expected) (i : ObjectId) (w : World) :=
  ∃ o t u s, Arrays.literal (some 1) x.items = some o ∧ h.allocate o = (i,t) ∧
    h.node i = none ∧ t.node i = some o ∧
    Arrays.lengthOf o = some (x.entries.length,true) ∧
    (∀ k, k < Arrays.maxLength → o.own (Assign.indexKey k) =
      (Arrays.slot x.items k).map Descriptor.fresh) ∧
    Objects.Set getter t i indexKey (.primitive x.index) (.object i) 3 (.normal true,u) ∧
    Evaluated u x.input s ∧
    Objects.Set getter u i inputKey (.primitive (.text s)) (.object i) 3 (.normal true,w)

theorem made (ok : make h x = some (i,w)) : Made h x i w := by
  obtain ⟨o,lit,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  obtain ⟨u,index,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨s,render,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,input,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have length := (Arrays.literal_length lit).1
  rw [Expected.items,List.length_map] at length
  exact ⟨o,_,u,s,lit,rfl,h.allocate_fresh o,h.node_allocate o,length,
    Arrays.literal_slot lit,written index,evaluated render,written input⟩

end JsProof.Test262.RegExpArrayTail
