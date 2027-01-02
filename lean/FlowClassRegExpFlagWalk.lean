import FlowClassRegExpFlagErase
import Test262RegexpFlagDescriptor

/-! For-in order need not be fixed. The loop runs for every list
    admitted by the ordinary enumerability condition. The shadowing
    argument establishes the exact counter even with inherited keys. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagDescriptor.DescriptorFlow
open Objects
open Values (Datum Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open StringFlags (prototype origin)
open RegexpFlagProperty (Site nodes)
open RegexpFlagProperty.FlagFlow (Code property property_iff presence presence_iff remove remove_result
  beforeHelper beforeHelper_iff)
open Flow.Linear (Confirms expectTrue)

def countFrom (k : Key) (seen : Nat) : List Key → Code Nat
  | [] => .done seen
  | y :: ys =>
    (Flow.Plan.done (decide (y = k))).bind fun same =>
    countFrom k (if same then seen+1 else seen) ys

theorem countFrom_effect (k seen xs h) :
    effect (countFrom k seen xs) h = some (seen + visits k xs,h) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons y ys ih =>
    rw [countFrom,sequence,effect,visits]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    by_cases same : y = k
    · rw [decide_eq_true same,ite_eq_left same,ite_eq_left rfl,ih,
        Nat.add_assoc,Nat.add_comm 1]
    rw [decide_eq_false same,ite_eq_right same,ite_eq_right (by decide : ¬ (false = true)),ih]

abbrev count (k : Key) := countFrom k 0

theorem count_effect (k xs h) : effect (count k xs) h = some (visits k xs,h) := by
  rw [count,countFrom_effect,Nat.zero_add]

def loop (s : Site) (first visible : Bool) (n : Nat) (xs : List Key) : Code Unit :=
  (presence prototype s.key first).bind fun _ =>
    (property prototype s.key).bind fun
    | some d => (expectTrue (decide (d.enumerable = visible))).bind fun _ =>
        (count s.key xs).bind fun actual => expectTrue (decide (actual = n))
    | none => .blocked "missing descriptor"

theorem loop_iff (s : Site) {first visible n xs t} :
    Runs machine (loop s first visible n xs) s.initial () t ↔
      first = true ∧ visible = false ∧ visits s.key xs = n ∧ t = s.initial := by
  obtain ⟨node,slot,_⟩ := nodes s
  have exactProp (d t) : Runs machine (property prototype s.key) s.initial d t ↔
      d = some s.descriptor ∧ t = s.initial := by
    rw [property_iff]
    constructor
    · rintro ⟨o,here,read,rfl⟩
      cases Option.some.inj (here.symm.trans node)
      exact ⟨read.symm.trans slot,rfl⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨_,node,slot,rfl⟩
  have counter : Runs machine (count s.key xs) s.initial (visits s.key xs) s.initial :=
    Flow.Linear.runs_iff.mpr (count_effect ..)
  rw [loop,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,firstHit,next⟩
    obtain ⟨seen,rfl⟩ := (presence_iff node).mp firstHit
    rw [slot] at seen
    obtain ⟨d,v,hit,last⟩ := Runs.bind_iff.mp next
    obtain ⟨rfl,rfl⟩ := (exactProp d v).mp hit
    dsimp only at last
    obtain ⟨_,w,ok,go⟩ := Runs.bind_iff.mp last
    obtain ⟨a,rfl⟩ := (Confirms.test _ _).run.mp ok
    obtain ⟨b,x,walk,done⟩ := Runs.bind_iff.mp go
    have eq := (Flow.Linear.runs_iff.mp walk).symm.trans (Flow.Linear.runs_iff.mp counter)
    cases eq
    obtain ⟨result,fin⟩ := (Confirms.test _ _).run.mp done
    exact ⟨seen.symm,(of_decide_eq_true a).symm,of_decide_eq_true result,fin⟩
  rintro ⟨rfl,rfl,ok,rfl⟩
  refine ⟨(),_,(presence_iff node).mpr ⟨by rw [slot];rfl,rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,(exactProp _ _).mpr ⟨rfl,rfl⟩,?_⟩⟩
  dsimp only
  exact Runs.bind_iff.mpr ⟨_,_,(Confirms.test _ _).run.mpr ⟨rfl,rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,counter,(Confirms.test _ _).run.mpr ⟨decide_eq_true ok,rfl⟩⟩⟩

end JsProof.Test262.RegexpFlagDescriptor.DescriptorFlow
