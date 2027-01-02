import FlowTypedDefineBody
import FlowProfileAgreement

/-! Each forEach event names a noncanonical numeric string. Use its
actual key for the four fresh receiver programs in the inner callback.
The intrinsic trace and the body schedule preserve source order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineComposition
open TypedDefine
open Objects (Heap ObjectId Object Key)
open GeneratorMeta (V flag key num)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code effect store fetch require insist machine)
open DataViewFlow (Trace)
variable {p : TypedDefine.Program} {a : EnvironmentView} {h t : Frame}
  {family : Family} {s : Style} {q : Key} {e : Element} {f : Factory}
open Objects.ArrayCallback.Dense (event events ops request)
open Flow.Callback.Profile (execute)
open TypedRangeComposition (sequence_iff)

def Each (k : Family) :=
  ∀ call : Objects.Calls Unit,
    let target := ops call 2 (callback k)
    Flow.VM.Trace (Flow.Callback.Profile.machine target).expand
      (Flow.VM.start (execute target (request 0 2)) ⟨heap,[]⟩)
      (Flow.VM.start (.done (.ok .undef)) ⟨heap,(events 0 2 0 arguments).reverse⟩)

theorem each_iff : Each family ↔ CallsEach family := by
  refine forall_congr' fun call => ?_
  exact Flow.VM.execution_iff.trans
    (@Flow.Callback.Profile.executes_iff Unit (ops call 2 (callback family))
      (request 0 2) heap ⟨.normal .undef,heap,events 0 2 0 arguments⟩)

theorem event_iff {i : Nat} {v : V} {qs : List Key} {pos : Nat} :
    event 0 2 i v ∈ events 0 2 pos (qs.map EnvValue) ↔
      ∃ q ∈ qs, v = EnvValue q ∧
        event 0 2 i (EnvValue q) ∈ events 0 2 pos (qs.map EnvValue) := by
  constructor
  · intro item
    have fromList (ys : List Key) (j : Nat)
        (mem : event 0 2 i v ∈ events 0 2 j (ys.map EnvValue)) :
        ∃ k ∈ ys, v = EnvValue k := by
      induction ys generalizing j with
      | nil => cases mem
      | cons k tail ih =>
        rw [List.map_cons,events,List.mem_cons] at mem
        rcases mem with first | later
        · have val : v = EnvValue k := by
            have arg := congrArg Objects.ArrayCallback.Event.slot first
            exact Option.some.inj (Objects.Completion.normal.inj arg)
          exact ⟨k,.head _,val⟩
        · obtain ⟨other,hit,eq⟩ := ih _ later
          exact ⟨other,.tail _ hit,eq⟩
    obtain ⟨k,hit,eq⟩ := fromList _ _ item
    exact ⟨k,hit,eq,eq ▸ item⟩
  · rintro ⟨k,_,rfl,item⟩; exact item

theorem event_body {i : Nat} {v : V} (ok : Trace (groups family e f) () () ())
    (seen : event 0 2 i v ∈ events 0 2 0 arguments) :
    ∃ q ∈ refs, v = EnvValue q ∧
      Trace (Flow.Series.compile (fresh family e f q) loopStyles) () () () := by
  obtain ⟨k,hit,eq,_⟩ := event_iff.mp seen
  exact ⟨k,hit,eq,TypedArrayVisits.each.mp ok _ hit⟩

def schedule (p : TypedDefine.Program) (e : Element) (f : Factory) :=
  if p.style.loop then groups p.family e f else fresh p.family e f (key "foo") p.style

def Side (p : TypedDefine.Program) (e : Element) (f : Factory) : Prop :=
  if p.style.loop then Each p.family ∧ All p.family e f
  else Checks p.family e f (key "foo") p.style

theorem body_iff : (Trace (schedule p e f) () () () ∧ Side p e f) ↔ Body p e f := by
  rw [schedule,Side,Body]
  cases p.style.loop with
  | false => exact fresh_iff
  | true =>
    change (Trace (groups p.family e f) () () () ∧ Each p.family ∧ All p.family e f) ↔ _
    rw [and_left_comm,each_iff,groups_iff]
    rfl

end JsProof.Test262.TypedDefineComposition
