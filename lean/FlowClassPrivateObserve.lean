import FlowClassPrivateWitness
import Test262ClassPrivateMembersObserve

/-! Public property observations on an initialized class instance. Resolve
    the object and walk its prototype chain before decoding the test. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateMembers.MemberFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V)
open Flow (Runs)

def publicRead (id : ObjectId) (key : Key) (mode : Observer) (want : V) : ProgramStep Unit :=
  fetch (fun h => h.node id) fun obj =>
  fetch (fun h => Objects.search h id key h.nodes.length) fun hit =>
  choose (decode obj key hit mode) fun value => expect value want

theorem public_iff (id key mode want) :
    Claim (publicRead id key mode want) (fun h => Observed h id key mode want) := by
  intro h t
  rw [publicRead,fetch_iff]
  constructor
  · rintro ⟨_,found,rest⟩
    obtain ⟨_,walk,more⟩ := fetch_iff.mp rest
    obtain ⟨_,computed,last⟩ := choose_iff.mp more
    obtain ⟨rfl,rfl⟩ := expect_iff.mp last
    exact ⟨⟨_,_,found,search_iff.mpr walk,computed⟩,rfl⟩
  · rintro ⟨⟨_,_,found,walk,computed⟩,rfl⟩
    exact ⟨_,found,fetch_iff.mpr ⟨_,walk.run,choose_iff.mpr
      ⟨_,computed,expect_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩

def visible (id : ObjectId) (want : Bool) : ProgramStep Unit :=
  both (publicRead id name .own (.primitive (.flag want)))
    (publicRead id name .has (.primitive (.flag want)))

theorem visible_iff (id want) :
    Claim (visible id want) (fun h =>
      Observed h id name .own (.primitive (.flag want)) ∧
      Observed h id name .has (.primitive (.flag want))) :=
  both_iff (public_iff ..) (public_iff ..)

theorem ordinary_read {id key want h t}
    (ok : Runs machine (publicRead id key .read want) h () t)
    (call : Objects.Calls Classes.Memory) :
    Objects.Get call h id key (.object id) h.nodes.length (.normal want,t) := by
  obtain ⟨seen,rfl⟩ := (public_iff ..).mp ok
  exact seen.get call

end JsProof.Test262.ClassPrivateMembers.MemberFlow
