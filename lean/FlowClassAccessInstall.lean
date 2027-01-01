import FlowClassAccessFrame
import FlowSeries

/-! Preserve every allocation and descriptor edit when the same
    computed name occurs twice. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedAccess.AccessFlow
open Objects (ObjectId Key Found Descriptor)
open ComputedOrder (Atom)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess

variable {f : Layout} {h t : Store}
open ComputedOrder.OrderFlow (unpack repack)

def install (setter : Bool) (f : Layout) (e : Entry) : Command Unit :=
  (fetch (key e.name)).bind fun k =>
  (fresh {}).bind fun id =>
  .read fun s =>
    let next := {s.extra with closures := (id,e.code)::s.extra.closures}
    .write {s with extra := next}
      (edit (fun u => put u f.owner k (accessor setter f.ctor.isNone id)) ())

theorem installed {setter e} : Runs machine (install setter f e) h () t ↔
    define setter f h e = some t := by
  rw [install,Runs.bind_iff,define]
  constructor
  · rintro ⟨_,_,seen,last⟩
    obtain ⟨name,rfl⟩ := fetched.mp seen
    rw [allocated,Runs.read_iff,Runs.write_iff] at last
    refine repack name ?_
    rw [edit_iff] at last
    obtain ⟨_,done,eq⟩ := unpack last
    cases eq
    exact done
  · intro built
    obtain ⟨_,name,done⟩ := unpack built
    refine ⟨_,_,fetched.mpr ⟨name,rfl⟩,?_⟩
    rw [allocated,Runs.read_iff,Runs.write_iff,edit_iff]
    exact repack done rfl

def entries (setter : Bool) (f : Layout) := Flow.Series.compile (install setter f)

theorem entries_iff {setter xs} : Runs machine (entries setter f xs) h () t ↔
    build setter f h xs = some t := by
  induction xs generalizing h with
  | nil => rw [entries,Flow.Series.empty,build,Option.some.injEq]
  | cons e xs ih =>
    rw [entries,Flow.Series.cons,build]
    constructor
    · rintro ⟨_,first,last⟩
      exact repack (installed.mp first) (ih.mp last)
    · intro built
      obtain ⟨_,first,last⟩ := unpack built
      exact ⟨_,installed.mpr first,ih.mpr last⟩

end JsProof.Test262.ComputedAccess.AccessFlow
