import Test262StringPaddingLoopLayout

/-! Buffered script phases do not share user-created objects. Only the
loop carries a text accumulator. The prefix theorem quantifies over
every transition through the final failing loop guard. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.StringPaddingLoop
open Objects
open Objects.Strings.Build
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

def Loop.check (l : Loop) :=
  Strings.allowed l.body && Strings.allowed l.filler &&
   decide (0 < l.filler.length ∧ l.base = l.body.length + 1 ∧
     Fits StringBuild.capacity (l.body.length+l.count))

def Loop.Proved (l : Loop) :=
  l.base = l.body.length + 1 ∧
  FillLoop.Prefix StringCalls.ops initial StringBuild.capacity l.count l.body l.filler
    l.count (fragment l.filler l.count) ∧
  (Number.ofNat l.count).lt (Number.ofNat l.count) = false ∧
    (fragment l.filler l.count).length = l.count

theorem loop_proved (ok : Loop.check l = true) : Loop.Proved l := by
  obtain ⟨yes,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨body,filler⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨present,eq,bound⟩ := of_decide_eq_true done
  exact ⟨eq,FillLoop.finishes _ _ (Strings.allowed_iff.mp body)
    (Strings.allowed_iff.mp filler) present bound⟩

def Plan.check (p : Plan) := p.proxy.success && p.direct.all Direct.success &&
  p.loop.check && decide (p.startArity = 1 ∧ p.endArity = 1)

def Plan.Proved (p : Plan) := p.start.BadReceivers ∧ p.finish.BadReceivers ∧
  p.proxy.Passes ∧ (∀ d ∈ p.direct, Direct.Passes d) ∧ p.loop.Proved ∧
  Available .start ∧ Available .finish ∧ p.startArity = 1 ∧ p.endArity = 1

theorem plan_proved (ok : Plan.check p = true) : Plan.Proved p := by
  obtain ⟨yes,lengths⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨casesOk,loopOk⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨proxy,each⟩ := Bool.and_eq_true_iff.mp casesOk
  refine ⟨nullish _,nullish _,proxy_pass proxy,?_,loop_proved loopOk,
    available _,available _,of_decide_eq_true lengths⟩
  suffices ∀ ds : List Direct, ds.all Direct.success = true → ∀ d ∈ ds, d.Passes from this _ each
  intro ds
  induction ds with
  | nil => intro _ d m; cases m
  | cons d ds ih =>
    intro yes _ mem
    obtain ⟨first,others⟩ := Bool.and_eq_true_iff.mp yes
    cases mem with
    | head => exact direct_pass first
    | tail _ m => exact ih others _ m

def check (items : Program) := (organize items).any Plan.check

def Verified (items : Program) := ∃ p, organize items = some p ∧ p.Proved

theorem verified (ok : check items = true) : Verified items := by
  cases eq : organize items with
  | none => rw [check,eq] at ok; cases ok
  | some p =>
    rw [check,eq] at ok
    exact ⟨p,eq,plan_proved ok⟩

def candidate (s : String) : Option Bool := do
  let xs ← chunks s
  let p ← organize (xs.toList.map Prod.snd)
  return p.check

end JsProof.Test262.StringPaddingLoop
