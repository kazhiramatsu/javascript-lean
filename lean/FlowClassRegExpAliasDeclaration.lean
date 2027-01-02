import FlowClassRecompileScript
import Test262RegExpCompileAlias

/-! Declarations reserve the entire list before executing the first initializer.
    A successful assignment updates only the global object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}

def reserve (name : String) : Plan Unit :=
  storage.embed (Flow.ScriptCell.reserve globalId (key name))

def reserves (names : List String) : Plan Unit := Flow.Series.compile reserve names

theorem reserves_iff {names} :
    Runs machine (reserves names) m () t ↔ declare m names = some t := by
  rw [reserves]
  induction names generalizing m with
  | nil => rw [Flow.Series.empty,declare]; exact ⟨congrArg some,Option.some.inj⟩
  | cons k ks ih =>
    rw [Flow.Series.cons,declare,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,first,tail⟩
      obtain ⟨_,hit,rfl⟩ := storage.frame.mp first
      exact ⟨_,Flow.ScriptCell.reserve_iff.mp hit,ih.mp tail⟩
    rintro ⟨h,hit,tail⟩
    exact ⟨_,storage.frame.mpr ⟨_,Flow.ScriptCell.reserve_iff.mpr hit,rfl⟩,ih.mpr tail⟩

theorem declared_iff {names} :
    Runs machine (reserves names) m () t ↔ Declared m names t := by
  rw [reserves_iff]
  refine ⟨declared,?_⟩
  intro ready
  induction ready with
  | done => rfl
  | next first _ ih =>
    rw [declare,Flow.ScriptCell.reserve_iff.mp ((Flow.ScriptCell.introduced true).mpr (first true))]
    exact ih

def place (k : String) (old : V) (i : ObjectId) : Plan Unit :=
  storage.embed (Flow.ScriptCell.reassign fire globalId (key k) old (.object i))

theorem place_iff {k old i} : Runs machine (place k old i) m () t ↔ put m k old i = some t := by
  rw [place,storage.frame,put,Option.bind_eq_bind,Assign.bind_some_iff]
  exact ⟨fun ⟨h,write,eq⟩ => ⟨h,(Flow.ScriptCell.reassigned fires).mp write,congrArg some eq⟩,
    fun ⟨h,write,eq⟩ => ⟨h,(Flow.ScriptCell.reassigned fires).mpr write,Option.some.inj eq⟩⟩

theorem placed_iff {k old i} : Runs machine (place k old i) m () t ↔ Put m k old i t := by
  refine ⟨fun ran => put_ok (place_iff.mp ran),?_⟩
  rintro ⟨write,slots,_⟩
  exact RegExpRecompile.ChangeFlow.heap_iff.mpr
    ⟨(Flow.ScriptCell.assigned fires true).mpr (write true),slots⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
