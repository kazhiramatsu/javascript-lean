import FlowClassPrivateFieldsReady
import Test262ClassPrivateFieldsOptional

/-! The optional chain short-circuits on a nullish argument. Once the
    public field is read, its own nullish value is coerced and fails. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}
open Flow.ObjectEffect (next lift chain atomic)
open ClassPrivateMembers (Observed)

def getC (i : ObjectId) : ProgramStep V :=
  fetch (fun h => h.node i) fun _ =>
  fetch (fun h => search h i (key "c") h.nodes.length) fun hit =>
  choose (ClassPrivateMembers.plain hit) .done

theorem getC_iff {i v} : Flow.Runs machine (getC i) h v t ↔
    Observed h i (key "c") .read v ∧ h = t := by
  rw [getC,fetch_iff]
  constructor
  · rintro ⟨_,found,more⟩
    obtain ⟨_,searched,more⟩ := fetch_iff.mp more
    obtain ⟨_,value,last⟩ := choose_iff.mp more
    cases last
    exact ⟨⟨_,_,found,search_iff.mpr searched,value⟩,rfl⟩
  · rintro ⟨⟨_,_,found,searched,value⟩,rfl⟩
    exact ⟨_,found,fetch_iff.mpr ⟨_,searched.run,choose_iff.mpr ⟨_,value,.done ..⟩⟩⟩

def coerce (v : V) : Operation ObjectId :=
  lift fun h => Lineage.coerce ClassPrivateBase.realm h v

def follow (a : Address) (v : V) : Operation Datum :=
  next (coerce v) fun i => readSlot 4 (address a i)

theorem follow_iff (a v) : Flow.Effect.Implements machine (follow a v)
    (fun h => ClassPrivateFields.follow h a v) :=
  chain (g := fun i h => Classes.privateRead (Classes.applyCode 4) h (address a i))
    (atomic _) (fun i => read_slot (calls 4) (address a i))

def access (a : Address) (nested : Bool) : V → Operation Datum
  | .primitive .undef | .primitive .null => .done (.normal .undef)
  | .object i =>
    if nested then (getC i).bind (follow a) else follow a (.object i)
  | _ => .blocked "unsupported optional base"

theorem access_iff {nested v out} :
    Flow.Runs machine (access a nested v) h out t ↔ Access h a nested v (out,t) := by
  constructor
  · intro step
    cases v with
    | primitive d =>
      cases d <;> cases step
      · exact .stopped (.inl rfl)
      · exact .stopped (.inr rfl)
    | symbol => cases step
    | object i =>
      cases nested with
      | false => exact .direct ((follow_iff a (.object i)).mp step)
      | true =>
        obtain ⟨_,_,first,last⟩ := Flow.Runs.bind_iff.mp step
        obtain ⟨seen,rfl⟩ := getC_iff.mp first
        exact .nested seen ((follow_iff ..).mp last)
  · intro ok
    cases ok with
    | stopped skip => rcases skip with rfl | rfl <;> exact .done ..
    | @direct i _ read => exact (follow_iff a (.object i)).mpr read
    | nested read rest =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,getC_iff.mpr ⟨read,rfl⟩,(follow_iff ..).mpr rest⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
