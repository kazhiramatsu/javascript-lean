import FlowTypedArrayConversionSteps

/-! The set path reads the source after preparing the different
destination view. Check the actual source again after the write. Both
views share one byte heap. This covers the private SABs of the helper,
where there are no concurrent accesses. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayConversionComposition
open TypedArrayConversion
open Objects.DataViews (Bytes zeros)
open ByteConversions (Field Row Column atIndex)
open Values (Datum)
open TypedFill (Same identical)
open Flow.Linear (Code machine expansion effect fetch require require_iff)
open Flow (Runs)
variable {d src dst : Device} {f : Field} {le : Bool} {x y : Datum} {s t h k : Bytes}

def checkSource {A : Type} (src : Device) (le : Bool) (v : Datum) (next : Code Bytes A) :
    Code Bytes A :=
  .read fun h => require (src.array.get src.field.format le 0 h = .primitive v) next

theorem source_iff {A : Type} {a : A} {next : Code Bytes A} :
    Runs machine (checkSource src le x next) h a k ↔
      src.array.get src.field.format le 0 h = .primitive x ∧ Runs machine next h a k := by
  rw [checkSource,Runs.read_iff,require_iff]

def transfer (src dst : Device) (le : Bool) (x y : Datum) : Code Bytes Datum :=
  (init src le x).bind fun mid =>
  (seeded dst le y).bind fun _ =>
  (lookup dst "set").bind fun _ =>
  require (src.array.buffer ≠ dst.array.buffer ∧ src.field ≠ dst.field ∧
      src.array.record.length = some 1) <|
    checkSource src le mid <|
      (assign dst le mid).bind fun value =>
        checkSource src le mid (.done value)

theorem transfer_iff :
    (∃ last, Runs machine (transfer src dst le x y) zeros y last) ↔
      Copied le src dst x y := by
  constructor
  · rintro ⟨last,ran⟩
    obtain ⟨mid,_,initA,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨⟨⟩,_,initB,next⟩ := Runs.bind_iff.mp next
    obtain ⟨⟨⟩,_,get,next⟩ := Runs.bind_iff.mp next
    obtain ⟨entry,rfl⟩ := lookup_iff.mp get
    obtain ⟨⟨distinct,types,len⟩,next⟩ := require_iff.mp next
    obtain ⟨before,next⟩ := source_iff.mp next
    obtain ⟨_,_,write,next⟩ := Runs.bind_iff.mp next
    obtain ⟨after,done⟩ := source_iff.mp next
    cases done
    have b := initialized (seeded_iff.mp initB)
    exact ⟨distinct,types,len,entry,mid,_,_,_,initialized initA,b,before,sound b.allocated write,after⟩
  · intro ok
    obtain ⟨mid,_,_,_,put,seededDst,before,change,after⟩ := ok.transfer
    obtain ⟨h,first,sameA⟩ := realize_init put (identical zeros)
    obtain ⟨k,second,sameB⟩ := realize_init seededDst sameA
    obtain ⟨last,wrote,sameC⟩ := realize change sameB
    exact ⟨last,Runs.bind_iff.mpr ⟨mid,h,first,
      Runs.bind_iff.mpr ⟨(),k,seeded_iff.mpr second,
      Runs.bind_iff.mpr ⟨(),k,lookup_iff.mpr ⟨ok.entry,rfl⟩,
      require_iff.mpr ⟨⟨ok.distinct,ok.types,ok.length⟩,
      source_iff.mpr ⟨(same_get sameB src le).trans before,
      Runs.bind_iff.mpr ⟨y,last,wrote,source_iff.mpr
        ⟨(same_get sameC src le).trans after,.done⟩⟩⟩⟩⟩⟩⟩⟩

def call (src : Device) (le : Bool) (x y : Datum) : Code Bytes Datum :=
  .read fun h =>
    require (invoke src le h =
      ⟨.object src.after.next,.undef,[.primitive (seed y),.primitive (.number .posZero),
        .object src.array.id]⟩) (.done x)

def mapOne (src : Device) (le : Bool) (x y : Datum) : Code Bytes Datum :=
  (seeded src le y).bind fun _ =>
  (lookup src "map").bind fun _ =>
    require (src.array.record.length = some 1) <|
      (speciesLookup src).bind fun _ =>
      (alloc (result src)).bind fun _ =>
        require (src.array.buffer ≠ (result src).array.buffer) <|
          (call src le x y).bind fun value =>
          (assign (result src) le value).bind fun stored =>
            checkSource src le (seed y) (.done stored)

theorem map_iff :
    (∃ last, Runs machine (mapOne src le x y) zeros y last) ↔ Mapped le src x y := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨⟨⟩,_,start,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨⟨⟩,_,get,next⟩ := Runs.bind_iff.mp next
    obtain ⟨entry,rfl⟩ := lookup_iff.mp get
    obtain ⟨len,next⟩ := require_iff.mp next
    obtain ⟨⟨⟩,_,resolve,next⟩ := Runs.bind_iff.mp next
    obtain ⟨species,rfl⟩ := species_iff.mp resolve
    obtain ⟨⟨⟩,_,allocate,next⟩ := Runs.bind_iff.mp next
    obtain ⟨live,rfl⟩ := alloc_iff.mp allocate
    obtain ⟨different,next⟩ := require_iff.mp next
    obtain ⟨_,_,applied,next⟩ := Runs.bind_iff.mp next
    obtain ⟨args,done⟩ := require_iff.mp (Runs.read_iff.mp applied)
    cases done
    obtain ⟨_,_,write,next⟩ := Runs.bind_iff.mp next
    obtain ⟨source,done⟩ := source_iff.mp next
    cases done
    exact ⟨entry,species,different,len,_,_,initialized (seeded_iff.mp start),args,
      sound live write,source⟩
  · intro ok
    obtain ⟨_,_,put,args,written,after⟩ := ok.transfer
    obtain ⟨h,start,sameA⟩ := realize_init put (identical zeros)
    obtain ⟨last,wrote,sameB⟩ := realize written sameA
    have callback : Runs machine (call src le x y) h x h := by
      rw [call,Runs.read_iff,require_iff]
      refine ⟨?_,.done⟩
      rw [invoke,same_get sameA]
      exact args
    exact ⟨last,Runs.bind_iff.mpr ⟨(),h,seeded_iff.mpr start,
      Runs.bind_iff.mpr ⟨(),h,lookup_iff.mpr ⟨ok.method,rfl⟩,
      require_iff.mpr ⟨ok.single,Runs.bind_iff.mpr ⟨(),h,species_iff.mpr ⟨ok.species,rfl⟩,
      Runs.bind_iff.mpr ⟨(),h,alloc_iff.mpr ⟨written.allocated,rfl⟩,
      require_iff.mpr ⟨ok.separate,Runs.bind_iff.mpr ⟨x,h,callback,
      Runs.bind_iff.mpr ⟨y,last,wrote,source_iff.mpr
        ⟨(same_get sameB src le).trans after,.done⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end JsProof.Test262.TypedArrayConversionComposition
