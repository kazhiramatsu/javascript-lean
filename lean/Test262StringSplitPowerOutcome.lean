import Test262StringSplitPowerLimit
import ObjectIsArray
import Test262RegExpMatchRealm

/-! Resolve the split function before argument evaluation. The only
object literal allowed as a limit allocates its own pure method. Check
the dispatch again in the extended heap. Every later assertion uses the
identity returned by the same Array allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitOrder (Loaded load loaded Applied applied)

structure Row where
  limit : Limit
  array : Bool
  length : Nat
  first : Bool
  deriving Lean.ToExpr

def initial : World :=
  let h := StringSplit.initial
  let t := h.setNode 24 (proto 0 [(key "isArray",BoxedBrand.link h.nodes.length)])
  { t with nodes := t.nodes ++ [{},proto 0 [(key "Array",BoxedBrand.link 24)]] }

def text (s : Text) := Objects.Value.primitive (.text s)
def noneArg := Objects.Value.primitive .undef

def references (i : ObjectId) (s : Text) (r : Row) : List RegExpMatch.Lookup :=
  let fn := StringSplit.initial.nodes.length
  [⟨fn+1,key "Array",arrayFn⟩,⟨24,key "isArray",.object fn⟩,
   ⟨i,Assign.lengthKey,.primitive (.number (.ofNat r.length))⟩] ++
    if r.first then [⟨i,Assign.indexKey 0,text s⟩] else []

def observe (s : Text) (r : Row) (h : World) (xs : List Text) : Option World := do
  let (i,t) ← StringSplit.create h xs
  guard (r.array && RegExpMatch.resolve t (references i s r))
  return t

def Observed (s : Text) (r : Row) (h : World) (xs : List Text) (t : World) :=
  ∃ i, StringSplit.Created h xs i t ∧ RegExpMatch.Resolved t (references i s r) ∧
    ∀ b : Arrays.Brands State, b.array t i = true →
      Arrays.Classifies b t (.object i) (.normal r.array)

theorem observed (ok : observe s r h xs = some t) : Observed s r h xs t := by
  obtain ⟨⟨i,u⟩,alloc,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,finish⟩ := Assign.bind_some_iff.mp rest
  cases finish
  have yes := GeneratorMeta.guarded valid
  rw [Bool.and_eq_true] at yes
  have made := StringSplit.created alloc
  refine ⟨i,made,RegExpMatch.resolved yes.2,?_⟩
  intro b fresh
  obtain ⟨o,existsObj,_⟩ := StringSplit.unchanged made
  rw [yes.1]
  exact .array existsObj fresh

def step (s : Text) (h : World) (r : Row) : Option World := do
  let (.normal f,t) ← StringSplit.lookup h (text s) splitKey | none
  if f = splitFn then
    let arg ← r.limit.source
    let (v,u,ms) ← load t [] arg
    let (log,.normal xs) ← StringSplitOrder.apply ms u (text s) noneArg v | none
    observe s r log.heap xs
  else none

def Step (engine : Engine) (s : Text) (h : World) (r : Row) (final : World) :=
  ∃ t arg v u ms log xs, StringSplit.Lookup h splitKey splitFn (text s) t ∧
    Reduced engine r.limit arg ∧ Loaded t [] arg v u ms ∧
    Applied ms u (text s) noneArg v log (.normal xs) ∧ Observed s r log.heap xs final

theorem stepped (ok : step s h r = some final) (good : Accurate engine r.limit.pairs) :
    Step engine s h r final := by
  obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f t =>
    split at rest
    next found =>
      subst f
      obtain ⟨arg,source,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨v,u,ms⟩,build,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨answer,ran,last⟩ := Assign.bind_some_iff.mp rest
      split at last
      next log xs =>
        exact ⟨t,arg,v,u,ms,log,xs,StringSplit.looked read,reduced source good,
          loaded build,applied ran,observed last⟩
      next => cases last
    next => cases rest
  next => cases rest

end JsProof.Test262.StringSplitPower
