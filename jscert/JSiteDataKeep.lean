import JSiteDataPolicy
import JSiteDataTyped

/-!
Preservation of the strengthened table condition under insertion,
replacement and deletion. Entries at other locations may themselves
contain references to the edited object.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s t l k c m : T} {d : Objects.Descriptor} {o b : Objects.Object}
  {v : Objects.Value} {n : Nat}

theorem ES5Own.same (h : ES5Own s l) (later : Later s t) (unchanged : getObj t l = getObj s l) :
    ES5Own t l := by
  refine ⟨unchanged.symm ▸ h.live,?_⟩
  intro obj x y read key desc hit
  exact (h.read (unchanged.symm.trans read) hit).later later

theorem ES5Own.edited (hs : StateOK t) (write : getObj t l = record b c m)
    (all : ∀ {key d}, b.own key = some d → ES5Descriptor t d) : ES5Own t l := by
  refine ⟨(hs.domain _).mpr (bound_record write),?_⟩
  intro obj x y read key desc hit
  have eq := T.obj.inj (congrArg (fun z : T => z.atN 0) (read.symm.trans write))
  subst obj
  exact all hit

theorem ES5Own.put (h : ES5Own s l) (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (safe : ES5Descriptor s d) :
    let t := store s l (record (o.put (.string name) d) c m)
    StateOK t ∧ Later s t ∧ ES5Own t l := by
  obtain ⟨n,a⟩ := hs.allocation
  obtain ⟨next,later⟩ := hs.put_descriptor read safe.live name
  refine ⟨next,later,ES5Own.edited next (RecordEdit.written a l _) ?_⟩
  intro key desc hit
  by_cases same : key = .string name
  · rw [same,Objects.Object.own_put] at hit
    exact (Option.some.inj hit) ▸ safe.later later
  · rw [Objects.Object.own_put_other _ same] at hit
    exact (h.read read hit).later later

theorem ES5Own.erase (h : ES5Own s l) (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) :
    let t := store s l (record (o.erase (.string name)) c m)
    StateOK t ∧ Later s t ∧ ES5Own t l := by
  obtain ⟨n,a⟩ := hs.allocation
  obtain ⟨next,later⟩ := hs.erase_descriptor read name
  refine ⟨next,later,ES5Own.edited next (RecordEdit.written a l _) ?_⟩
  intro key desc hit
  by_cases same : key = .string name
  · rw [same,Objects.Object.own_erase] at hit
    cases hit
  · rw [Objects.Object.own_erase_other _ same] at hit
    exact (h.read read hit).later later

theorem ES5Own.put_iff (h : ES5Own s l) (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (d : Objects.Descriptor) :
    ES5Own (store s l (record (o.put (.string name) d) c m)) l ↔ ES5Descriptor s d := by
  constructor
  · intro after
    obtain ⟨n,a⟩ := hs.allocation
    have keep := RecordEdit.fixed (b := o.put (.string name) d) a read rfl
    have live := after.read (RecordEdit.written a l _) (Objects.Object.own_put ..)
    exact live.later keep.symm.later
  · exact fun safe => (h.put hs read name safe).2.2

theorem ES5Tables.other (h : ES5Tables s) (a : Allocation s n)
    (x : T) (later : Later s (store s l x)) (own : ES5Own (store s l x) l) :
    ES5Tables (store s l x) := by
  obtain ⟨objs,env,rfl⟩ := a.layout
  intro k bound
  by_cases same : k = l
  · exact same.symm ▸ own
  · have old := (bound_put objs l x k).mp bound
    exact (h k (old.resolve_left same)).same later (getKey_other a.objects.1 same x _)

theorem ES5Tables.put (h : ES5Tables s) (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (safe : ES5Descriptor s d) :
    let t := store s l (record (o.put (.string name) d) c m)
    StateOK t ∧ Later s t ∧ ES5Tables t := by
  obtain ⟨n,a⟩ := hs.allocation
  obtain ⟨ok,later,own⟩ := (h l (bound_record read)).put hs read name safe
  exact ⟨ok,later,h.other a _ later own⟩

theorem ES5Tables.erase (h : ES5Tables s) (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) :
    let t := store s l (record (o.erase (.string name)) c m)
    StateOK t ∧ Later s t ∧ ES5Tables t := by
  obtain ⟨n,a⟩ := hs.allocation
  obtain ⟨ok,later,own⟩ := (h l (bound_record read)).erase hs read name
  exact ⟨ok,later,h.other a _ later own⟩

theorem ES5Tables.fresh (h : ES5Tables s) (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (value : Value s (.val v)) :
    let t := store s l (record (o.put (.string name) (.fresh v)) c m)
    StateOK t ∧ Later s t ∧ ES5Tables t :=
  h.put hs read (d := .fresh v) name value

end JsProof.JSCert.Typed.Invariant
