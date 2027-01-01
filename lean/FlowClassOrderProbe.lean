import FlowClassOrderInspect
import FlowClassPrivateWitness

/-! A read may create a receiver and invoke a method. Length and dense
    array checks observe the filtered key list without allocating one. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedOrder.OrderFlow
open Values Objects Classes.ClassFlow
open Classes (Store)
open Classes.WithComputed (constantBody applyAccess)
open Flow (Runs)

variable {h t : Store} {env : Env} {f : Frame}
open Classes.ComputedFlow (access access_iff)

def probe (env : Env) (f : Frame) : Probe → ProgramStep Answer
  | .read atom invoke _ =>
    (receiver f).bind fun id =>
    choose (atom.convert env) fun k =>
    (access id k (if invoke then .invoke else .get)).bind fun
      | .primitive (.text s) => .done (.text s)
      | _ => .blocked "expected a string"
  | .length q _ => (inspect f q).bind fun keys => .done (.length keys.length)
  | .array q _ => (inspect f q).bind fun keys => .done (.array keys)

theorem probe_iff {p out} :
    Runs machine (probe env f p) h out t ↔ p.actual env f h = some (out,t) := by
  cases p with
  | length | array =>
    rw [probe,Runs.bind_iff,Probe.actual]
    constructor
    · rintro ⟨_,_,seen,last⟩
      obtain ⟨read,rfl⟩ := inspect_iff.mp seen
      cases last
      exact repack read rfl
    · intro ok
      obtain ⟨_,seen,eq⟩ := unpack ok
      cases eq
      exact ⟨_,_,inspect_iff.mpr ⟨seen,rfl⟩,.done ..⟩
  | read atom invoke want =>
    rw [probe,Runs.bind_iff,Probe.actual]
    constructor
    · rintro ⟨_,_,made,more⟩
      obtain ⟨_,name,more⟩ := choose_iff.mp more
      obtain ⟨v,_,read,last⟩ := Runs.bind_iff.mp more
      cases v with
      | primitive d =>
        cases d <;> cases last
        exact repack (receiver_iff.mp made) (repack name (repack (access_iff.mp read) rfl))
      | _ => cases last
    · intro ok
      obtain ⟨⟨_,_⟩,made,more⟩ := unpack ok
      obtain ⟨_,name,more⟩ := unpack more
      obtain ⟨⟨tag,_⟩,read,last⟩ := unpack more
      cases tag with
      | normal v =>
        cases v with
        | primitive d =>
          cases d <;> cases last
          exact ⟨_,_,receiver_iff.mpr made,choose_iff.mpr
            ⟨_,name,Runs.bind_iff.mpr ⟨_,_,access_iff.mpr read,.done ..⟩⟩⟩
        | _ => cases last
      | _ => cases last

def verify (env : Env) (f : Frame) (p : Probe) :=
  (probe env f p).bind fun actual => expect actual p.expected

theorem verify_iff {p} :
    Runs machine (verify env f p) h () t ↔ p.actual env f h = some (p.expected,t) := by
  rw [verify,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    obtain ⟨rfl,rfl⟩ := expect_iff.mp last
    exact probe_iff.mp ran
  · exact fun ok => ⟨_,_,probe_iff.mpr ok,expect_iff.mpr ⟨rfl,rfl⟩⟩

theorem ordered {target q xs}
    (seen : Runs machine (keys target q) h xs t) :
    xs.Pairwise (fun a b => a.rank ≤ b.rank) ∧ h = t := by
  obtain ⟨⟨o,_,rfl⟩,eq⟩ := keys_iff.mp seen
  exact ⟨Query.ordered o q,eq⟩

end JsProof.Test262.ComputedOrder.OrderFlow
