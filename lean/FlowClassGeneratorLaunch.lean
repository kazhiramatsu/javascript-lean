import FlowClassGeneratorTransfer

/-! The dot-matcher script uses the captured subject and flags.
    No matching callback runs before this point. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIterator.CloneFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode)
open StringFlags (Realm Scope)
open StringMatchIterator (ctor species)
open StringFlags.FlagFlow (handler handles methods methods_models)
open RegExpCoercion.CoerceFlow (native native_iff)
open PrimitiveHome (key)
variable {r : Realm} {g : Bool} {i : ObjectId} {s : Text}

open RegExpActions (Input Created created)
open RegExpWord (generatorId)

def request (c : Capture) : RegExpExec.Request :=
  ⟨c.id,c.subject,c.global,c.unicode⟩

def launch (x : Input) : Plan (ObjectId × RegExpExec.Request) :=
  (generate .dot x.subject x.global).bind fun pair =>
    .done (pair.2,request pair.1)

theorem launch_iff {x : Input} {q t} :
    Runs machine (launch x) initial (i,q) t ↔
      Created x ∧ i = generatorId ∧ q = x.request ∧ t = x.create := by
  rw [launch,Runs.bind_iff]
  constructor
  · rintro ⟨⟨c,j⟩,u,began,done⟩
    obtain ⟨ok,rfl,rfl,rfl⟩ := generate_iff.mp began
    cases done
    exact ⟨created (valid ok),rfl,rfl,rfl⟩
  rintro ⟨ok,rfl,rfl,rfl⟩
  exact ⟨_,_,generate_iff.mpr ⟨ok.clone,rfl,rfl,rfl⟩,.done⟩

theorem created_iff {x : Input} : Created x ↔ Strings.allowed x.subject = true :=
  ⟨fun ok => valid ok.clone,created⟩

end JsProof.Test262.RegExpIterator.CloneFlow
