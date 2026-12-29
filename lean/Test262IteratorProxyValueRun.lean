import Test262IteratorProxyValueHooks

/-! Require the precise IteratorValue failure. A throw in next, a
throw while reading done, and a closing callback cannot satisfy this
contract even when the error constructor superficially agrees. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyValue
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Cell Memory data required)
open IteratorPlan (Method staticRead static_get)
open IteratorClosure (prepare Prepared inspect Inspected Test)
open IteratorInputs (operation intrinsicAt callback)
open Iteration (Record)
open Iteration.ProxyResult (protocol Failed transfer)

structure Program where
  spec : Trap
  initial : Bool
  test : IteratorClosure.Test
  seed : Option Datum
  derived : Bool
  deriving Repr, Lean.ToExpr

def Program.ctor (p : Program) := if p.derived then customId else errorId

def Program.fn (p : Program) : V :=
  match p.test.method with
  | .toArray => .undef
  | _ => .object callback

def examine (p : Program) (h : Memory) (i : ObjectId) (r : Record) :
    Option (ObjectId × Memory) :=
  let px := proxy p.spec (layout h)
  match Spread.stepValue (protocol (ops i p.spec) px r) r h with
  | .stop (.abrupt .value (some (.thrown (.object err)))) t => some (err,t)
  | _ => none

theorem examined {p h i r err t} (ok : examine p h i r = some (err,t)) :
    Failed (ops i p.spec) (proxy p.spec (layout h)) r h (.object err) t ∧
    ∀ c, transfer (ops i p.spec) (proxy p.spec (layout h)) r h c =
      some (.stop (.throwValue (.object err)),t) := by
  dsimp only [examine] at ok
  split at ok
  next hit =>
    cases ok
    have failed := Iteration.ProxyResult.failed_iff.mp hit
    exact ⟨failed,Iteration.ProxyResult.propagates failed⟩
  · cases ok

def run (p : Program) (i : ObjectId) (h : Memory) : Option Memory := do
  guard (inspect h i p.test.before)
  guard (intrinsicAt h i p.test.method)
  let (.normal (none,r),s) ← Iteration.Guard.enter (context i p.spec) .fixed
    (required p.test.method) h p.fn (.object i) | none
  let _ ← operation (p.seed.map Objects.Value.primitive) p.test.method p.fn
  let (err,t) ← examine p s i r
  guard (!(data t).invalid)
  guard (decide (staticRead t err (key "constructor") = some (.object p.ctor)))
  guard (inspect t i p.test.after)
  return t

def Observed (p : Program) (i : ObjectId) (h t : Memory) :=
  let call := (ops i p.spec).call
  Inspected call h i p.test.before ∧
  Get call h i (key p.test.method.label) (.object i) h.nodes.length
    (.normal (.object p.test.method.id),h) ∧
  ∃ r s op err, Iteration.Guard.Entered (context i p.spec) .fixed
      (required p.test.method) h p.fn (.object i) (.normal (none,r),s) ∧
    operation (p.seed.map Objects.Value.primitive) p.test.method p.fn = some op ∧
    Failed (ops i p.spec) (proxy p.spec (layout s)) r s (.object err) t ∧
    transfer (ops i p.spec) (proxy p.spec (layout s)) r s ⟨op,0⟩ =
      some (.stop (.throwValue (.object err)),t) ∧
    (data t).invalid = false ∧
    Get call t err (key "constructor") (.object err) t.nodes.length
      (.normal (.object p.ctor),t) ∧ Inspected call t i p.test.after

theorem observed {p i h t} (ok : run p i h = some t) : Observed p i h t := by
  obtain ⟨_,pre,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨tag,s⟩,captured,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal pair =>
    obtain ⟨limit,r⟩ := pair
    cases limit with
    | some => cases rest
    | none =>
      obtain ⟨op,selected,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨err,z⟩,done,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,kind,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,post,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      have clean := guarded valid
      rw [Bool.not_eq_true'] at clean
      obtain ⟨path,forward⟩ := examined done
      exact ⟨IteratorClosure.inspected (guarded pre) _,static_get (of_decide_eq_true (guarded found)) _,
        r,s,op,err,Iteration.Guard.enter_iff.mp captured,selected,path,forward _,clean,
        static_get (of_decide_eq_true (guarded kind)) _,IteratorClosure.inspected (guarded post) _⟩
  | _ => cases rest

-- The unqualified assignment in return is unreachable. The inherited
-- method exists, but the hooks above reject any call to its body.
def field (p : Program) := some (IteratorClosure.Field.mk p.initial true)

def execute (p : Program) : Option Memory := do
  let (i,h) ← prepare home (field p)
  run p i h

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ i h t, Prepared home (field p) i h ∧ Observed p i h t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases done : execute p with
  | none => rw [done] at ok; cases ok
  | some t =>
    rw [execute] at done
    cases made : prepare home (field p) with
    | none => rw [made] at done; cases done
    | some pair =>
      obtain ⟨i,h⟩ := pair
      rw [made] at done
      exact ⟨i,h,t,IteratorClosure.prepared made,observed done⟩

end JsProof.Test262.IteratorProxyValue
