import Test262RegExpDuckSearchRun

/-! One immutable dense record is projected into each fresh lexical
iteration. No reference to a newly constructed receiver escapes. The
poison loop constructs a native RegExp under both outer bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuckSearch
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpDuck (Instance construct Constructed constructed advances Advances advances_read
  Completed completed finished dispatch searchPaths)
open RegExpExecMatrix (setup Prepared prepared)
open RegExpMatchReject (put written)

structure Program where
  first : List Row
  second : List Row
  deriving Lean.ToExpr

def probes (m : Scenario) (r : Row) :=
  accepts false .basic r && accepts true .basic r &&
  accepts false m r && accepts true m r && accepts false .poison r

def check (p : Program) :=
  p.first.all (probes .fixed) && p.second.all (probes .guarded)

inductive Loop (duck : Bool) (m : Scenario) : List Row → Prop where
  | done : Loop duck m []
  | step : Executed duck m r t → Loop duck m rs → Loop duck m (r :: rs)

theorem Loop.join (left : Loop duck m xs) (right : Loop duck m ys) :
    Loop duck m (xs ++ ys) := by
  induction left with
  | done => exact right
  | step hit _ ih => exact .step hit ih

structure Suite (m : Scenario) (xs : List Row) : Prop where
  basic : ∀ duck, Loop duck .basic xs
  fixed : ∀ duck, Loop duck m xs
  poison : Loop false .poison xs

theorem projected (ok : xs.all (probes m) = true) : Suite m xs := by
  induction xs with
  | nil => exact ⟨fun _ => .done,fun _ => .done,.done⟩
  | cons r rs ih =>
    obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp ok
    have prev := ih tail
    obtain ⟨rest,e⟩ := Bool.and_eq_true_iff.mp row
    obtain ⟨rest,d⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨rest,c⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨_,a⟩ := accepted a
    obtain ⟨_,b⟩ := accepted b
    obtain ⟨_,c⟩ := accepted c
    obtain ⟨_,d⟩ := accepted d
    obtain ⟨_,e⟩ := accepted e
    refine ⟨?_,?_,.step e prev.poison⟩
    · intro duck
      cases duck
      · exact .step a (prev.basic false)
      · exact .step b (prev.basic true)
    · intro duck
      cases duck
      · exact .step c (prev.fixed false)
      · exact .step d (prev.fixed true)

structure Verified (p : Program) : Prop where
  basic : ∀ duck, Loop duck .basic (p.first ++ p.second)
  fixed : ∀ duck, Loop duck .fixed p.first
  guarded : ∀ duck, Loop duck .guarded p.second
  poison : ∀ _duck : Bool, Loop false .poison (p.first ++ p.second)

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have f := projected a
  have s := projected b
  exact ⟨fun d => (f.basic d).join (s.basic d),f.fixed,s.fixed,fun _ => f.poison.join s.poison⟩

end JsProof.Test262.RegExpDuckSearch
