import Test262RegExpDuckApplyRun

/-! The methods and constructors are resolved independently of the
case results. Every case runs on a fresh projection. Neither the
receiver nor the mutable local captured by valueOf leaves its block. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3900000
namespace JsProof.Test262.RegExpDuckApply
open Objects
open Values (Text Number)
open StringScripts (World State)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpDuck (Instance construct Constructed constructed dispatch basePaths initial
  reflectId applyId flag FlagRead flag_read advances Advances advances_read
  Completed completed finished)
open RegExpExecMatrix (Row Signed Hook setup Prepared prepared)
open RegExpIterator (globalId)
open RegExpExec (lastKey)
open PrimitiveHome (key)

structure Program where
  rows : List Row
  side : Effect
  deriving Lean.ToExpr

def triple (e : Effect) (m : Method) (d : Bool) (r : Row) :=
  accepts m d .basic r && accepts m d .fixed r && accepts m d (.changing e) r

def probes (e : Effect) (r : Row) :=
  triple e .matching false r && triple e .matching true r &&
  triple e .replacing false r && triple e .replacing true r

def check (p : Program) := p.rows.all (probes p.side)

inductive Loop (m : Method) (duck : Bool) (q : Scenario) : List Row → Prop where
  | done : Loop m duck q []
  | step : Executed m duck q r t → Loop m duck q rs → Loop m duck q (r :: rs)

structure Suite (e : Effect) (m : Method) (duck : Bool) (rs : List Row) : Prop where
  basic : Loop m duck .basic rs
  fixed : Loop m duck .fixed rs
  changing : Loop m duck (.changing e) rs

theorem selected (ok : probes e r = true) (m : Method) (d : Bool) : triple e m d r = true := by
  obtain ⟨rest,z⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rest,y⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨w,x⟩ := Bool.and_eq_true_iff.mp rest
  cases m <;> cases d
  · exact w
  · exact x
  · exact y
  · exact z

theorem each (ok : rs.all (probes e) = true) (m : Method) (d : Bool) : Suite e m d rs := by
  induction rs with
  | nil => exact ⟨.done,.done,.done⟩
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rest,side⟩ := Bool.and_eq_true_iff.mp (selected head m d)
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨_,a⟩ := accepted a
    obtain ⟨_,b⟩ := accepted b
    obtain ⟨_,c⟩ := accepted side
    exact ⟨.step a (ih tail).basic,.step b (ih tail).fixed,.step c (ih tail).changing⟩

def Verified (p : Program) :=
  Resolved (initial true) lookups ∧ ∀ m d, Suite p.side m d p.rows

theorem verified (ok : check p = true) : Verified p := ⟨targets.1,each ok⟩

end JsProof.Test262.RegExpDuckApply
