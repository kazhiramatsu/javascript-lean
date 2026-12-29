import Test262IteratorMapped
import ObjectCompoundPower
import Test262Reflexivity

/-! A mapper consumes one source item. Each loop body consumes
another item by calling next on that same live source iterator.
The Number exponentiation algorithm is a parameter throughout. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorPower
open Objects Values
open Objects.Compound.Power (Engine)
open GeneratorMeta (V key num)
open IteratorTrace (Cell Memory Response stuck data)
open IteratorMapped (Base)
open IteratorInputs (callback)
open Assignment.Closing (Hooks)
open IteratorPlan (staticRead)
open IteratorResult (valueKey)
open Iteration

structure Input where
  first : Nat
  second : Nat
  third : Nat
  exponent : Nat
  deriving Repr, Lean.ToExpr

def Input.values (p : Input) := [p.first,p.second,p.third]
def fromNumber (x : Number) : V := .primitive (.number x)

def compute (engine : Engine) (exponent : Nat) (h : Memory) :
    V → List V → Option Response
  | .primitive .undef,[.primitive (.number x),.primitive (.number _)] =>
    some (.normal (fromNumber (engine x (.ofNat exponent))),h)
  | _,_ => none

def hooks (engine : Engine) (p : Input) (b : Base) : Hooks Cell :=
  ⟨fun fn self args h =>
    if fn == callback then (compute engine p.exponent h self args).getD (stuck h)
    else (IteratorMapped.sourceCall b h fn self args).getD (stuck h),
   IteratorInputs.hooks.callable⟩

def context (engine : Engine) (p : Input) (b : Base) :=
  {IteratorInputs.context with hooks := hooks engine p b}

def drive (ops : Hooks Cell) (iter : ObjectId) : Hooks Cell :=
  ⟨fun fn self args h =>
    if fn == IteratorTrace.nextFn && self == .object iter && args.isEmpty then
      IteratorStream.completed h (IteratorTrace.dispatch ops h iter .next)
    else if fn == IteratorStream.identityFn && args.isEmpty then (.normal self,h)
    else stuck h,
   fun _ fn => fn == IteratorTrace.nextFn || fn == IteratorStream.identityFn⟩

structure Loop where
  base : Base
  items : ObjectId
  iter : ObjectId
  record : Iteration.Record

def start (engine : Engine) (p : Input) : Option (Loop × Memory) := do
  let (b,h) ← IteratorMapped.prepare IteratorMapped.initial (.plain p.values)
  let (items,t) ← IteratorMapped.literal h []
  let (iter,u) ← IteratorConsumer.beginHelper (context engine p b) .map t b.source (.object callback)
  let d := drive (hooks engine p b) iter
  guard (decide (staticRead u iter IteratorStream.iteratorKey = some (.object IteratorStream.identityFn)))
  let (.normal r,z) ← Iteration.flattenable d u Symbols.Constant.iterator.id (.object iter) | none
  return (⟨b,items,iter,r⟩,z)

def step (engine : Engine) (p : Input) (l : Loop) (h : Memory) : Option (Move × Memory) := do
  let ops := drive (hooks engine p l.base) l.iter
  let (r,t) ← Iteration.step ops true l.record h
  guard (!(data t).invalid)
  return (r,t)

def pair (engine : Engine) (p : Input) (l : Loop) (h : Memory) : Option Memory := do
  let (.item v,t) ← step engine p l h | none
  guard (decide (staticRead t l.base.source (key "next") = some (.object IteratorStream.arrayNext)))
  let (.normal (.object j),u) ← IteratorMapped.advance l.base.source t | none
  guard (decide (staticRead u l.items (key "push") = some (.object IteratorMapped.pushId)))
  let nextValue ← staticRead u j valueKey
  Append.push u l.items [v,nextValue]

def entries (h : Memory) (i : ObjectId) : Option (List V) := do
  let a ← staticRead h i (Assign.indexKey 0)
  let b ← staticRead h i (Assign.indexKey 1)
  let c ← staticRead h i (Assign.indexKey 2)
  let d ← staticRead h i (Assign.indexKey 3)
  return [a,b,c,d]

def observe (engine : Engine) (p : Input) : Option (List V) := do
  let (l,h) ← start engine p
  let t ← pair engine p l h
  let u ← pair engine p l t
  let (.exhausted,z) ← step engine p l u | none
  entries z l.items

def output (engine : Engine) (p : Input) : List V :=
  [fromNumber (engine (.ofNat p.first) (.ofNat p.exponent)),num p.second,
   fromNumber (engine (.ofNat p.third) (.ofNat p.exponent)),.undef]

/-- The two mapped values alone depend on the implementation. The
other next calls observe the second element and eventual completion. -/
theorem progression : observe = fun engine p => some (output engine p) := by kernel_rfl

end JsProof.Test262.IteratorPower
