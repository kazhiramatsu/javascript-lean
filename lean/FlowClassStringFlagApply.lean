import FlowClassStringFlagExpected

/-! Read @@match, test flags, and only then dispatch the method. This
    profile fixes the ES2025 order and admits only global methods. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (World State Expected)
open StringScripts.StringFlow (Code V)
open Strings.Protocol (Input)

def dispatchPlan (a : Input) (e : Expected) : Plan Unit :=
  .read fun r => heapCell.embed <|
    (Flow.StringProtocol.run .es2025 (builtin r.scope) (ops r.scope) a).bind (expect e)

theorem dispatch_iff {r a e t} :
    Flow.Runs machine (dispatchPlan a e) r () t ↔ Dispatched r a e t := by
  rw [dispatchPlan,Flow.Runs.read_iff]
  constructor
  · intro ran
    obtain ⟨_,invoked,rfl⟩ := heapCell.frame.mp ran
    obtain ⟨c,u,protocol,observed⟩ := Flow.Runs.bind_iff.mp invoked
    obtain ⟨ok,rfl⟩ := expect_iff.mp observed
    exact ⟨StringEdition.listed _,_,(Flow.StringProtocol.executed (builtin_models _)).mp protocol,
      ok,rfl⟩
  rintro ⟨_,⟨c,h⟩,ran,checked,rfl⟩
  exact heapCell.frame.mpr ⟨h,.bind ((Flow.StringProtocol.executed (builtin_models _)).mpr ran)
    (expect_iff.mpr ⟨checked,rfl⟩),rfl⟩

def row (b : Block) : Plan Unit :=
  (expectTrue b.rx.valid).bind fun _ => (expectTrue b.method.global).bind fun _ =>
    (preparePlan b.rx b.update).bind fun i => dispatchPlan (b.input i) b.expected

theorem row_iff {b r t} : Flow.Runs machine (row b) r () t ↔ Step r b t := by
  rw [row,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,next⟩
    obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp first
    obtain ⟨_,_,second,rest⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨global,rfl⟩ := (Confirms.test ..).run.mp second
    obtain ⟨i,u,made,sent⟩ := Flow.Runs.bind_iff.mp rest
    exact ⟨valid,global,i,u,prepared_iff.mp made,dispatch_iff.mp sent⟩
  rintro ⟨valid,global,i,u,made,sent⟩
  exact ⟨_,_,(Confirms.test ..).run.mpr ⟨valid,rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨global,rfl⟩)
      (.bind (prepared_iff.mpr made) (dispatch_iff.mpr sent))⟩

end JsProof.Test262.StringFlags.FlagFlow
