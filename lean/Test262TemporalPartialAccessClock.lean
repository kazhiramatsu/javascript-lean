import Test262TemporalPartialAccessDefine
import ObjectTemporalNow

/-!
A UTC clock can return any valid civil reading at each call. The traversal
uses only the result's brand and freshness, even if the clock rolls back.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalBuiltin (ValueSlot Resolved)

def civil : Now.Kind → Bool
  | .plainDate | .plainTime | .plainDateTime => true
  | _ => false

def sample (k : Now.Kind) (c : Now.Civil) : Now.Sample k :=
  match k with
  | .instant | .zonedDateTime => c.toReading
  | .plainDate | .plainTime | .plainDateTime => c

structure Live (r : Realm) (e : TypeErrorInfo) (w : World S) : Prop where
  host : Home r e .dateTime w
  methods : ∀ k : Now.Kind, civil k = true → ∃ now fn,
    ValueSlot w.heap r.root "Now" now ∧ ValueSlot w.heap now k.name fn ∧ r.calls fn = true

theorem Live.more (h : Live r e w) (ext : w.extendsHeap t) : Live r e t := by
  refine ⟨h.host.more ext,?_⟩
  intro k yes
  obtain ⟨now,fn,a,b,c⟩ := h.methods k yes
  exact ⟨now,fn,TemporalBrand.keeps ext a,TemporalBrand.keeps ext b,c⟩

open TemporalPartial.Initial in
theorem initial : Live (realm .dateTime) err world := by
  refine ⟨live .dateTime rfl,?_⟩
  intro k civilKind
  let fn := match k with
    | .plainDate => 32
    | .plainTime => 33
    | _ => 34
  refine ⟨31,fn,⟨root,rfl,?_⟩,⟨clock,rfl,?_⟩,?_⟩
  all_goals cases k <;> first | rfl | cases civilKind

inductive Source where
  | fromText (family : Family) (arg : Text)
  | now (kind : Now.Kind)
  deriving Lean.ToExpr

def Source.allowed : Source → Bool
  | .fromText g arg => TemporalPartial.usable g (.fromText arg)
  | .now k => civil k

inductive Invocation (strict : Bool) (r : Realm) (w : World S) (c : Now.Civil)
    (i : ObjectId) (t : World S) : Source → Prop
  | fromText {g x} : TemporalPartial.Constructed strict r w g (.fromText x) i t →
      Invocation strict r w c i t (.fromText g x)
  | now {fn k} : civil k = true →
      Resolved strict w.heap r.root fn (.method "Now" false k.name) → r.calls fn = true →
      Now.Obtained w r.prototype k (sample k c) i t → Invocation strict r w c i t (.now k)

def Eligible (r : Realm) (w : World S) (i : ObjectId) :=
  ∃ g, excluded g = true ∧ Ready r w g i

theorem invoke (strict : Bool) (h : Live r e w) (c : Now.Civil) {s : Source}
    (ok : s.allowed = true) : ∃ i t, Invocation strict r w c i t s ∧
      w.heap.node i = none ∧ Eligible r t i ∧ w.extendsHeap t := by
  cases s with
  | fromText g x =>
    obtain ⟨j,u,made,wu⟩ := TemporalPartial.construct strict h.host
      (g := g) (s := .fromText x) ok
    obtain ⟨_,_,_,_,_,_,alloc⟩ := made.reads
    exact ⟨_,_,.fromText made,alloc.2.2.1,⟨g,made.permitted,made.ready⟩,wu⟩
  | now k =>
    obtain ⟨now,fn,a,b,call⟩ := h.methods k ok
    obtain ⟨j,u,made⟩ := Now.allocate w r.prototype k (sample k c)
    have brand : excluded k.family = true := by cases k <;> first | rfl | cases ok
    exact ⟨_,_,.now ok (TemporalBuiltin.resolved strict (.method a b)) call made,
      made.2.2.1,⟨_,brand,_,made.2.2.2.2.1,(Now.facts k _).1,
        (Now.facts k _).2,made.prototype⟩,made.2.2.2.2.2.2.2⟩

end JsProof.Test262.TemporalPartialAccess
