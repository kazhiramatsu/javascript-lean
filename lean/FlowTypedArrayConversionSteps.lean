import FlowTypedArrayConversionAlloc
import Test262TypedArrayConversionStep

/-! Allocation is performed once. A replacement executes against the
seeded view, with optional descriptor validation or a method lookup. -/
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
variable {how : Mutation}

def init (d : Device) (le : Bool) (x : Datum) : Code Bytes Datum :=
  (alloc d).bind fun _ => assign d le x

theorem init_iff :
    Runs machine (init d le x) h y k ↔ Live d ∧ Runs machine (assign d le x) h y k := by
  rw [init,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,allocated,run⟩
    obtain ⟨live,rfl⟩ := alloc_iff.mp allocated
    exact ⟨live,run⟩
  · rintro ⟨live,run⟩
    exact ⟨(),_,alloc_iff.mpr ⟨live,rfl⟩,run⟩

theorem initialized (run : Runs machine (init d le x) h y k) : Written d le x y h k :=
  (init_iff.mp run).elim sound

theorem realize_init (ok : Written d le x y h k) (same : Same s h) :
    ∃ t, Runs machine (init d le x) s y t ∧ Same t k := by
  obtain ⟨last,run,next⟩ := realize ok same
  exact ⟨last,init_iff.mpr ⟨ok.allocated,run⟩,next⟩

def seeded (d : Device) (le : Bool) (y : Datum) : Code Bytes Unit :=
  (init d le (seed y)).bind fun v => require (v = seed y) (.done ())

theorem seeded_iff :
    Runs machine (seeded d le y) h () k ↔ Runs machine (init d le (seed y)) h (seed y) k := by
  rw [seeded,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,run,next⟩
    obtain ⟨rfl,done⟩ := require_iff.mp next
    cases done
    exact run
  · exact fun run => ⟨_,_,run,require_iff.mpr ⟨rfl,.done⟩⟩

def prepare (d : Device) (x : Datum) : Mutation → Code Bytes Unit
  | .indexed => .done ()
  | .define => require (accepts {value := some (.primitive x)} = true) (.done ())
  | .fill => (lookup d "fill").bind fun _ => require (d.array.record.length = some 1) (.done ())
  | .set => (lookup d "set").bind fun _ => require (d.array.record.length = some 1) (.done ())

theorem prepare_iff :
    Runs machine (prepare (fresh f) x how) h () k ↔ h = k := by
  have access (name : String) (method : Method (fresh f) name) :
      Runs machine ((lookup (fresh f) name).bind fun _ =>
        require ((fresh f).array.record.length = some 1) (.done ())) h () k ↔ h = k := by
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,step,next⟩
      have complete := (require_iff.mp next).2
      cases complete
      exact (lookup_iff.mp step).2
    · rintro rfl
      exact ⟨(),_,lookup_iff.mpr ⟨method,rfl⟩,
        require_iff.mpr ⟨(fresh f).array.length,.done⟩⟩
  cases how with
  | indexed => exact ⟨fun r => (Runs.done_iff.mp r).2,by rintro rfl; exact .done⟩
  | define =>
    rw [prepare,require_iff,Runs.done_iff]
    exact ⟨fun r => r.2.2,fun eq => ⟨(value_descriptor _).1,rfl,eq⟩⟩
  | fill => exact access _ (methods _).1
  | set => exact access _ (methods _).2.2

def replace (d : Device) (le : Bool) (x y : Datum) (how : Mutation) : Code Bytes Datum :=
  (seeded d le y).bind fun _ =>
  (prepare d x how).bind fun _ => assign d le x

theorem replace_iff :
    (∃ last, Runs machine (replace (fresh f) le x y how) zeros y last) ↔
    ∃ h k, Written (fresh f) le (seed y) (seed y) zeros h ∧ Mutates (fresh f) le x y h k how := by
  constructor
  · rintro ⟨last,run⟩
    obtain ⟨⟨⟩,_,start,next⟩ := Runs.bind_iff.mp run
    obtain ⟨⟨⟩,_,ready,write⟩ := Runs.bind_iff.mp next
    obtain rfl := prepare_iff.mp ready
    have initOk := initialized (seeded_iff.mp start)
    exact ⟨_,_,initOk,mutation _ (sound initOk.allocated write)⟩
  · rintro ⟨prev,post,first,changed⟩
    have write : Written (fresh f) le x y prev post := by cases changed <;> assumption
    obtain ⟨h,start,same⟩ := realize_init first (identical _)
    obtain ⟨last,run,_⟩ := realize write same
    exact ⟨last,Runs.bind_iff.mpr ⟨(),_,seeded_iff.mpr start,Runs.bind_iff.mpr
      ⟨(),_,prepare_iff.mpr rfl,run⟩⟩⟩

end JsProof.Test262.TypedArrayConversionComposition
