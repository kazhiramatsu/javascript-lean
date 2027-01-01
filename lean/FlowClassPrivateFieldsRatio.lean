import Test262ClassPrivateFieldsRatio
import FlowClassPrivateFieldsReady
import FlowClassPrivateMembersFile

/-! The public property named "#m" receives the exact quotient. Its
    installation does not overwrite the separate private field #m. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}
open ClassPrivateMembers.MemberFlow (checks checks_iff ask ask_iff)

variable {q : Ratio} {value : Datum}

def fill (q : Ratio) (a : Address) : ProgramStep Datum :=
  normal (readSlot 4 a) fun d =>
  choose (Classes.scaled true d q.divisor) fun result =>
  commit (fun h => Classes.define h a.receiver "#m" (.fresh (.primitive result))) result

theorem fill_iff (ready : Ready q.layout a h) :
    Flow.Runs machine (fill q a) h value t ↔ Filled q a h value t := by
  rw [fill,normal_iff]
  constructor
  · rintro ⟨_,_,read,more⟩
    cases Option.some.inj (ready.read.symm.trans ((read_slot (calls 4) a).mp read))
    obtain ⟨_,scaled,last⟩ := choose_iff.mp more
    obtain ⟨_,defined,eq⟩ := GeneratorMeta.unpack ((commit_iff ..).mp last)
    cases eq
    exact ⟨scaled,defined⟩
  · rintro ⟨scaled,defined⟩
    exact ⟨_,_,(read_slot (calls 4) a).mpr ready.read,choose_iff.mpr
      ⟨_,scaled,(commit_iff ..).mpr (GeneratorMeta.repack defined rfl)⟩⟩

theorem public_and_private (ready : Ready q.layout a h)
    (step : Flow.Runs machine (fill q a) h value t) :
    (∃ o, t.node a.receiver = some o ∧
      o.own ClassPrivateMembers.name = some (.fresh (.primitive value))) ∧
    Flow.Runs machine (readSlot 4 a) t (.normal q.initial) t ∧
    ∃ n k, Classes.Whole q.initial n ∧ Classes.Whole value k ∧
      0 < q.divisor ∧ k * q.divisor = n := by
  have filled := (fill_iff ready).mp step
  obtain ⟨_,_,initial,_,quotient,positive,exactly⟩ := filled.exact
  exact ⟨filled.public,(read_slot (calls 4) a).mpr (filled.read ready),
    _,_,initial,quotient,positive,exactly⟩

def ratio (q : Ratio) : ProgramStep Unit :=
  (install q.layout).bind fun a =>
  (fill q a).bind fun _ =>
  (methodOwner a.receiver q.layout.fn).bind fun owner =>
  (expect owner a.owner).bind fun _ =>
  (checks a.receiver q.checks).bind fun _ =>
  (ask (readSlot 4 a) q.expected).bind fun _ =>
  expect q.returned q.result

theorem ratio_iff :
    Flow.Runs machine (ratio q) ClassPrivateBase.standard () t ↔ Divided q t := by
  rw [ratio,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,started,more⟩
    have ready := install_iff.mp started
    obtain ⟨_,_,filled,more⟩ := Flow.Runs.bind_iff.mp more
    have data := (fill_iff ready).mp filled
    obtain ⟨_,_,found,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨_,_,method,code,rfl,rfl⟩ := owner_iff.mp found
    obtain ⟨⟨⟩,_,bound,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨owner,rfl⟩ := expect_iff.mp bound
    obtain ⟨checked,more⟩ := (claim_bind (checks_iff ..)).mp more
    obtain ⟨⟨⟩,_,read,last⟩ := Flow.Runs.bind_iff.mp more
    have same := (public_and_private ready filled).2.1.deterministic (ask_iff.mp read)
    obtain ⟨returned,rfl⟩ := expect_iff.mp last
    cases same.2
    exact ⟨_,_,_,_,_,ready,data,method,code,owner,checked,Completion.normal.inj same.1,returned⟩
  · rintro ⟨_,_,_,_,_,ready,data,method,code,bound,checked,eq,returned⟩
    have read := (read_slot (calls 4) _).mpr (data.read ready)
    rw [eq] at read
    exact ⟨_,_,install_iff.mpr ready,Flow.Runs.bind_iff.mpr
      ⟨_,_,(fill_iff ready).mpr data,Flow.Runs.bind_iff.mpr
        ⟨_,_,owner_iff.mpr ⟨_,_,method,code,bound,rfl⟩,Flow.Runs.bind_iff.mpr
          ⟨(),_,expect_iff.mpr ⟨rfl,rfl⟩,(claim_bind (checks_iff ..)).mpr
            ⟨checked,Flow.Runs.bind_iff.mpr
              ⟨(),_,ask_iff.mpr read,expect_iff.mpr ⟨returned,rfl⟩⟩⟩⟩⟩⟩⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
