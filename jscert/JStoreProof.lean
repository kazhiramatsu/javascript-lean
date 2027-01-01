import JValid
namespace JsProof.JSCert.Typed.Total
open Concrete Objects Values
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def IsObj (x : T) : Prop :=
  ∃ (o : Object) (c m : T), x = .node "object" [.obj o,c,m] ∧ c.ok = true ∧ m.ok = true

theorem IsObj.clean {o : T} (h : IsObj o) : o.ok = true := by
  obtain ⟨a,c,m,rfl,hc,hm⟩ := h
  simp [T.ok,hc,hm]

theorem okRemove {m : T} (h : m.ok = true) (k : T) : (removeKey m k).ok = true := by
  simp only [removeKey, ls,T.ok,List.all_eq_true]
  intro x hx
  exact List.all_eq_true.mp (goodArgs h) _ (List.mem_filter.mp hx).1

theorem okPut {m k v : T} (h : m.ok = true) (hk : k.ok = true) (hv : v.ok = true) :
    (putKey m k v).ok = true := by
  simp [putKey,ls,T.ok,pair,hk,hv,goodArgs (okRemove h k)]

theorem IsObj.modified {o : T} (h : IsObj o) (f : Object → Object) : IsObj (modify o f) := by
  obtain ⟨a,c,m,rfl,hc,hm⟩ := h
  exact ⟨f a,c,m,rfl,hc,hm⟩

theorem IsObj.slotSet {o v : T} (h : IsObj o) (k : String) (hv : v.ok = true) :
    IsObj (setSlot o k v) := by
  obtain ⟨a,c,m,rfl,hc,hm⟩ := h
  let b := removeKey m (atom k)
  have hb : b.ok = true := okRemove hm _
  unfold setSlot
  dsimp only
  split
  · exact ⟨a,c,b,rfl,hc,hb⟩
  · let entries := pair (atom k) v :: b.args
    let cmp := fun (i j : T) => decide ((i.atN 0).tag ≤ (j.atN 0).tag)
    refine ⟨a,c,ls (entries.mergeSort cmp),rfl,hc,?_⟩
    have ok : entries.all T.ok = true := by simp [entries,pair,T.ok,goodAtom,hv,goodArgs hb]
    simp only [ls,T.ok,List.all_eq_true]
    exact fun y hy => List.all_eq_true.mp ok y ((List.mergeSort_perm entries cmp).mem_iff.mp hy)

theorem IsObj.slots {o : T} (h : IsObj o) (xs : List (String × T))
    (hx : xs.all (fun v => v.2.ok) = true) : IsObj (setSlots o xs) := by
  induction xs generalizing o with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hx
    exact ih (h.slotSet x.1 hx.1) hx.2

theorem newOK (p : T) {c : T} (hc : c.ok = true) : IsObj (newObject p c) := by
  unfold newObject
  exact ⟨_,_,_,rfl,hc,goodAtom _⟩

theorem builtinOK (p : T) {c : T} (hc : c.ok = true) (xs : List (String × T × Bool))
    (hx : xs.all (fun t => t.2.1.value?.isSome) = true) : IsObj (builtin p c xs) := by
  unfold builtin
  generalize he : newObject p c = obj
  have h := he ▸ newOK p hc
  clear he
  induction xs generalizing obj with
  | nil => exact h
  | cons x xs ih =>
    rcases x with ⟨k,v,b⟩
    simp only [List.all_cons,Bool.and_eq_true] at hx
    obtain ⟨hval,ht⟩ := hx
    cases v <;> simp [T.value?] at hval
    apply ih ht
    exact IsObj.modified h _

theorem nativeOK {l o : T} (b : Bool) (hl : l.ok = true) (h : IsObj o) :
    IsObj (nativeFn l b o) := by
  apply h.slots
  cases b <;> simp [present,absent,goodAtom,T.ok,hl]

theorem storeOK {s l o : T} (hs : s.ok = true) (hl : l.ok = true) (ho : o.ok = true)
    (len : 0 < s.args.length) : (store s l o).ok = true :=
  setOK 0 hs (okPut (okAt hs len) hl ho)
theorem envWriteOK {s l o : T} (hs : s.ok = true) (hl : l.ok = true) (ho : o.ok = true)
    (len : 1 < s.args.length) : (envWrite s l o).ok = true :=
  setOK 1 hs (okPut (okAt hs len) hl ho)
end JsProof.JSCert.Typed.Total
