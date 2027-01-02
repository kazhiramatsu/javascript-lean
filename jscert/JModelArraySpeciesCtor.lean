import JModelArraySpeciesFrame
import FlowClassSpeciesAllocate
import Test262SpeciesEditProperty

/-! Preserve the initial receiver even when an explicit return
selects a different, freshly allocated array for the descriptor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesProperties (objectPrototype beginCall target Constructs)
variable {h t : Realm} {i n : Nat} {c : Constructor} {out : Objects.Completion ObjectId}

def prototype (i : ObjectId) : Code ObjectId :=
  .read fun h => fetch (h.node i) fun fn =>
    match fn.own SpeciesScripts.prototypeKey with
    | some (.data (.object proto) ..) => .done proto
    | _ => .blocked "missing ordinary function prototype"

theorem prototype_read (h i) : Flow.Linear.Query.Reads h (prototype i) (objectPrototype h i) := by
  rw [prototype,Flow.Linear.Query.Reads,effect,objectPrototype]
  cases h.node i with
  | none => rfl
  | some fn =>
   dsimp only [fetch, Bind.bind, Option.bind]
   cases fn.own SpeciesScripts.prototypeKey with
   | none => rfl
   | some d =>
     cases d with
     | accessor => rfl
     | data val => cases val <;> rfl

def recipient (c : Constructor) (self : ObjectId) : Code ObjectId :=
  match c.returnedArray with
  | none => .done self
  | some _ =>
    fetch (Arrays.construct (some ArrayScripts.arrayProto) [SpeciesScripts.index 0]) fun a =>
    .read fun h =>
      let (i,t) := h.allocate a
      .write (SpeciesScripts.mark t i) (.done i)

theorem recipient_effect (c self h) : effect (recipient c self) h = target c self h := by
  rw [recipient,target]
  cases c.returnedArray with
  | none => rfl
  | some _ => exact Flow.Linear.Query.Reads.visit fun _ => rfl

def construct (c : Constructor) (i n : Nat) : ResultCode ObjectId :=
  (prototype i).bind fun proto =>
  .read fun h =>
    let (self,t) := h.allocate { prototype := some proto }
    .write (SpeciesScripts.note t i (.object self) [SpeciesScripts.index n]) <|
      (recipient c self).bind fun obj =>
      (define c obj).bind fun _ => .done (.normal obj)

theorem construct_effect (c i n h) :
    effect (construct c i n) h = SpeciesProperties.construct c h i n := by
  rw [construct,SpeciesProperties.construct]
  apply (prototype_read h i).then_do
  intro proto
  rw [effect,effect]
  apply Flow.Linear.Gate.receiving (recipient_effect c _ _)
  intro obj u
  dsimp only
  rw [sequence]
  cases go : effect (define c obj) u with
  | some pair =>
    obtain ⟨⟨⟩,after⟩ := pair
    rw [SpeciesProperties.install_iff.mpr (define_iff.mp (Flow.Linear.runs_iff.mpr go))]
    rfl
  | none =>
    cases result : SpeciesProperties.install u obj c with
    | none => rfl
    | some after =>
      have success := Flow.Linear.runs_iff.mp (define_iff.mpr (SpeciesProperties.install_iff.mp result))
      rw [go] at success
      cases success

theorem construct_iff :
    Runs machine (construct c i n) h out t ↔ Constructs c h i n (out,t) := by
  rw [Flow.Linear.runs_iff,construct_effect,SpeciesProperties.construct_iff]

theorem alternate {localName : String} (yes : c.returnedArray = some localName)
    (go : Runs machine (construct c i n) h out t) :
    ∃ proto self entry id allocated array,
      objectPrototype h i = some proto ∧ beginCall h i proto n = (self,entry) ∧
      h.node self = none ∧ entry.node self = some { prototype := some proto } ∧
      entry.extra.calls = (i,.object self,[SpeciesScripts.index n]) :: h.extra.calls ∧
      target c self entry = some (id,allocated) ∧ entry.node id = none ∧ self ≠ id ∧
      allocated.node id = some array ∧ id ∈ allocated.extra.arrays ∧
      Arrays.Constructs (some ArrayScripts.arrayProto) [SpeciesScripts.index 0] (some array) ∧
      Runs machine (define c id) allocated () t ∧ t.extra = allocated.extra ∧
      out = .normal id := by
  obtain ⟨proto,self,entry,id,u,final,found,first,ready,made,eq⟩ := construct_iff.mp go
  cases eq
  have fresh := SpeciesProperties.fresh_receiver h i proto n
  rw [first] at fresh
  obtain ⟨_,_,array,second,missing,live,marked,created⟩ :=
    SpeciesProperties.explicit_array yes self entry
  rw [ready] at second
  cases second
  have apart : self ≠ id := by
    intro same
    rw [← same,fresh.2.1] at missing
    cases missing
  obtain ⟨_,_,_,_,extra⟩ := made.same_nodes
  exact ⟨_,_,_,_,_,_,found,first,fresh.1,fresh.2.1,fresh.2.2,ready,missing,apart,live,marked,
    created,define_iff.mpr made,extra,rfl⟩

end JsProof.JSCert.Registered.SpeciesPropertyVM
