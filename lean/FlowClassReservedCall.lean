import FlowClassReservedTrace
import FlowClassOrderInspect

/-! Test the replacement's identity before allocating its receiver.
    Keep the heap returned by the call even though calls returns a Bool. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedReserved.ReservedFlow
open Values Objects Classes.ClassFlow
open Objects.Properties (define define_iff rejected_iff)
open Classes (Store)
open ComputedOrder (Frame)
open ComputedOrder.OrderFlow (unpack repack)
open Flow (Runs)

variable {h t : Store} {f : Frame}
open Classes.ComputedFlow (access access_iff)
open ComputedOrder.OrderFlow (receiver receiver_iff)

def invoke (f : Frame) (expected : Nat) : ProgramStep Unit :=
  (access f.proto Name.ctor.key .get).bind fun
    | .object other =>
      (witness fun _ => other ≠ f.ctor).bind fun _ =>
      (receiver f).bind fun obj =>
      (access obj Name.ctor.key .invoke).bind fun
        | .primitive (.number actual) => expect actual (Number.ofNat expected)
        | _ => .blocked "replacement returned a non-number"
    | _ => .blocked "missing constructor replacement"

theorem invoke_iff {n} :
    (∃ t, Runs machine (invoke f n) h () t) ↔ calls f h n = some true := by
  rw [invoke,calls]
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨v,_,seen,more⟩ := Runs.bind_iff.mp run
    cases v with
    | object other =>
      obtain ⟨diff,more⟩ := (claim_bind (witness_iff _)).mp more
      obtain ⟨_,_,made,more⟩ := Runs.bind_iff.mp more
      obtain ⟨reply,_,called,last⟩ := Runs.bind_iff.mp more
      refine repack (access_iff.mp seen) (repack (a := ()) (by simp [guard,diff])
        (repack (receiver_iff.mp made) (repack (access_iff.mp called) ?_)))
      cases reply with
      | primitive d =>
        cases d with
        | number x =>
          have eq := (expect_iff.mp last).1
          exact congrArg some (decide_eq_true eq)
        | _ => cases last
      | _ => cases last
    | _ => cases more
  · intro ok
    obtain ⟨⟨tag,_⟩,seen,more⟩ := unpack ok
    cases tag with
    | normal v =>
      cases v with
      | object other =>
        obtain ⟨_,test,more⟩ := unpack more
        have diff : other ≠ f.ctor := by
          intro eq
          simp [guard,eq] at test
        obtain ⟨⟨_,_⟩,made,more⟩ := unpack more
        obtain ⟨⟨reply,_⟩,called,last⟩ := unpack more
        cases reply with
        | normal result =>
          cases result with
          | primitive d =>
            cases d with
            | number x =>
              have eq : x = Number.ofNat n := of_decide_eq_true (Option.some.inj last)
              exact ⟨_,Runs.bind_iff.mpr ⟨_,_,access_iff.mpr seen,
                (claim_bind (witness_iff _)).mpr ⟨diff,Runs.bind_iff.mpr
                  ⟨_,_,receiver_iff.mpr made,Runs.bind_iff.mpr
                    ⟨_,_,access_iff.mpr called,expect_iff.mpr ⟨eq,rfl⟩⟩⟩⟩⟩⟩
            | _ => cases last
          | _ => cases last
        | _ => cases last
      | _ => cases more
    | _ => cases more

def observe (f : Frame) : Test → Exit → ProgramStep Unit
  | .throws,.denied | .declaration,.normal => .done ()
  | .called n,.normal => invoke f n
  | _,_ => .blocked "unexpected class completion"

theorem observe_iff {test e} :
    (∃ t, Runs machine (observe f test e) h () t) ↔ accepted test f (e.report h) = true := by
  cases test with
  | called n =>
    cases e with
    | denied => exact ⟨fun ⟨_,bad⟩ => (by cases bad),fun no => by cases no⟩
    | normal =>
      rw [observe,invoke_iff,Exit.report,accepted]
      cases calls f h n with
      | none => decide
      | some flag => cases flag <;> decide
  | declaration | throws =>
    cases e <;> first
      | exact ⟨fun _ => rfl,fun _ => ⟨_,.done ..⟩⟩
      | exact ⟨fun ⟨_,bad⟩ => (by cases bad),fun no => by cases no⟩

end JsProof.Test262.ComputedReserved.ReservedFlow
