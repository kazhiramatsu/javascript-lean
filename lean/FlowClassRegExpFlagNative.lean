import FlowClassRegExpFlagPair

/-! A brand failure constructs its error using the active realm. The
    assertion uses the ordinary prototype path from that new object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagRealm.PairFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open RegexpFlagProperty.FlagFlow (Code equal equal_iff)
open PrimitiveHome (key)
open Flow.Linear (fetch Confirms expectTrue)

open Flow.OrdinaryAccess (Dispatcher Dispatches get get_iff)

def reject : Dispatcher Unit Empty Empty := fun _ _ _ => .done .typeError

theorem dispatch : Dispatches machine reject IntrinsicPlans.refuse :=
  fun _ _ _ => Flow.Effect.Implements.done _

def confirm (i : ObjectId) (r : Side) : Code Unit :=
  (get reject i (key "constructor") (.object i) 2).bind fun out =>
    expectTrue (decide (out = .normal (.object (address r .typeError))))

theorem confirm_iff {h i r t} :
    Flow.Runs machine (confirm i r) h () t ↔ Constructor h i r ∧ h = t := by
  rw [confirm,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,u,a,b⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp b
    cases of_decide_eq_true eq
    obtain ⟨d,path,read⟩ := Objects.get_iff.mpr ((get_iff dispatch _ _ _ _).mp a)
    obtain ⟨rfl,all⟩ := IntrinsicPlans.uniform read
    exact ⟨fun call => ⟨d,path,all call⟩,rfl⟩
  rintro ⟨hit,rfl⟩
  exact ⟨_,_,(get_iff dispatch _ _ _ _).mpr (Objects.get_iff.mp (hit _)),
    (Confirms.test _ _).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def createError (active : Side) : Code ObjectId :=
  (equal (address active .typeError) (key "prototype") (.object (address active .errorProto))).bind
    fun _ => .action (fun h => some (h.allocate (exception active))) "allocate native error"

theorem create_iff {p r h i t} (std : Standard p h) :
    Flow.Runs machine (createError r) h i t ↔ Built p h t i r := by
  rw [createError,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,read,allocated⟩
    obtain ⟨_,rfl⟩ := equal_iff.mp read
    have eq := Option.some.inj (Flow.Runs.action_iff.mp allocated)
    have yes := built std r
    rw [eq] at yes
    exact yes
  intro yes
  exact ⟨_,_,equal_iff.mpr ⟨yes.native,rfl⟩,
    Flow.Runs.action_iff.mpr (congrArg some yes.allocation)⟩

end JsProof.Test262.RegexpFlagRealm.PairFlow
