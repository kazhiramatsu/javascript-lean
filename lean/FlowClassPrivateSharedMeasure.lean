import FlowClassPrivateSharedCheck
import FlowClassPrivateSharedInvoke
import Test262ClassPrivateSharedObserve

/-! Check identity both before the invocation and on the heap it returns.
    The two field case checks results computed at installation instead. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

variable {inside : Bool} {site : Site} {i : ObjectId} {h t : World}
  {d title : Datum} {obs : Observation}

def named (inside : Bool) (site : Site) (i : ObjectId)
    (op : ProgramStep Unit) (name : Datum) :=
  both (select inside site i) <|
  both op <|
  both (select inside site i)
    (publicRead site.fn (key "name") .read (.primitive name))

theorem named_iff {op run} (action : ∀ {u}, Runs machine op h () u ↔ run u) :
    Runs machine (named inside site i op title) h () t ↔ Named inside site h i run title t := by
  rw [named,both,claim_bind (select_iff ..),both,Runs.bind_iff]
  constructor
  · rintro ⟨first,⟨⟩,_,ran,more⟩
    obtain ⟨last,rfl⟩ := (both_iff (select_iff ..) (public_iff ..)).mp more
    exact ⟨first,action.mp ran,last⟩
  · rintro ⟨first,ran,last⟩
    exact ⟨first,(),_,action.mpr ran,(both_iff (select_iff ..) (public_iff ..)).mpr ⟨last,rfl⟩⟩

def second (inside : Bool) (site : Site) (i : ObjectId) (d : Datum) :=
  if inside then slotValue (site.addr i "b") (.primitive d)
  else getter i (key "bGetter") (.primitive d)

theorem second_iff (inside site i d) :
    Claim (second inside site i d) (fun h => Second inside site h i d) := by
  cases inside
  · exact getter_iff ..
  · exact slot_iff ..

def measure (inside : Bool) (site : Site) (i : ObjectId) (d : Datum) :
    Observation → ProgramStep Unit
  | .ordinary v name => named inside site i (invoke site i d v) name
  | .generator v done name => named inside site i (iteration site i d v done) name
  | .fields a b =>
    both (publicRead i (key "a") .read (.primitive a)) (second inside site i b)

theorem measure_iff :
    Runs machine (measure inside site i d obs) h () t ↔ Measured inside site h i d obs t := by
  cases obs with
  | ordinary => exact named_iff invoke_iff
  | generator => exact named_iff iteration_iff
  | fields =>
    rw [measure,Measured,both,claim_bind (public_iff ..)]
    exact and_congr_right fun _ => second_iff ..


end JsProof.Test262.ClassPrivateShared.SharedFlow
