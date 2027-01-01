import FlowTypedSpeciesIdentityInspect
import FlowTypedFillUnits
import Test262TypedSpeciesIdentityStore

/-! A reused destination starts with its existing contents. Writes
begin at index zero and a shorter result can leave an observable
suffix. Keep the post-image tied to these particular writes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesIdentityComposition
open TypedSpeciesIdentity
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Flow.Linear (machine expansion effect require)
variable {w : Witness} {le : Bool} {s t : Bytes} {xs ys : Column}
open TypedSpeciesDefault (fresh)
open TypedSpeciesCount (blank)
open TypedFill (fill filled canonical transport Same)
variable {d : Destination} {k : Element} {mem post : Bytes}

def store (k : Element) (le : Bool) (xs : Column) : Destination → Flow.Linear.Code Bytes Unit
  | .counted _ => fill (fresh k xs.length) le 0 xs
  | .existing prior =>
    let w := fresh k prior.length
    (fill w le 0 prior).bind fun _ => fill w le 0 xs

theorem stores (done : Flow.Runs machine (store k le xs d) (blank mem) () post) :
    Stored k le mem xs d (fresh k (d.length xs.length)) post := by
  cases d with
  | counted => exact .freshData (filled (Flow.VM.execution_iff.mpr done))
  | existing prior =>
    rw [store] at done
    obtain ⟨⟨⟩,_,first,last⟩ := Flow.Runs.bind_iff.mp done
    exact .previous (filled (Flow.VM.execution_iff.mpr first))
      (filled (Flow.VM.execution_iff.mpr last))

theorem replays (ok : Stored k le mem xs d w post) :
    ∃ actual, Flow.Runs machine (store k le xs d) (blank mem) () actual ∧ Same actual post := by
  cases ok with
  | freshData done =>
    obtain ⟨result,ran,same⟩ := canonical done
    exact ⟨result,Flow.VM.execution_iff.mp ran,same⟩
  | previous first rest =>
    obtain ⟨before,init,linked⟩ := canonical first
    obtain ⟨result,ran,same⟩ := transport rest linked
    exact ⟨result,Flow.Runs.bind_iff.mpr
      ⟨(),before,Flow.VM.execution_iff.mp init,Flow.VM.execution_iff.mp ran⟩,same⟩

def verifyData (k : Element) (le : Bool) (d : Destination) (xs ys : Column) :
    Flow.Linear.Code Bytes Unit :=
  (store k le xs d).bind fun _ => inspect (fresh k (d.length xs.length)) le ys

theorem data_iff :
    (∃ last, Flow.Runs machine (verifyData k le d xs ys) (blank mem) () last) ↔
    ∃ post, Stored k le mem xs d (fresh k (d.length xs.length)) post ∧
      Observed (fresh k (d.length xs.length)) le post ys := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨⟨⟩,mid,written,checked⟩ := Flow.Runs.bind_iff.mp ran
    exact ⟨mid,stores written,(inspect_iff.mp checked).1⟩
  · rintro ⟨_,written,checked⟩
    obtain ⟨last,ran,same⟩ := replays written
    exact ⟨last,Flow.Runs.bind_iff.mpr ⟨(),last,ran,inspect_iff.mpr ⟨observed same checked,rfl⟩⟩⟩

end JsProof.Test262.TypedSpeciesIdentityComposition
