import JPreservation

/-!
Old references survive state changes that preserve the corresponding
domains. A stronger concrete frame relation suffices for fresh allocations.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

variable {s t u c v r : T}

theorem Later.refl (s : T) : Later s s :=
  ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩

theorem Later.trans (a : Later s t) (b : Later t u) : Later s u :=
  ⟨fun i h => b.object i (a.object i h),fun k h => b.environment k (a.environment k h),
    fun i h => b.accessor i (a.accessor i h)⟩

theorem Value.later (h : Value s v) (l : Later s t) : Value t v := by
  cases h with
  | primitive p => exact .primitive p
  | object live => exact .object (l.object _ live)

theorem Reference.later (h : Reference s v) (l : Later s t) : Reference t v := by
  cases h with
  | env b hk n => exact .env b (l.environment _ hk) n
  | property b v ne n => exact .property b (v.later l) ne n

theorem Normal.later (h : Normal s v) (l : Later s t) : Normal t v := by
  cases h with
  | empty => exact .empty
  | value v => exact .value (v.later l)
  | reference r => exact .reference (r.later l)

theorem Result.later (h : Result s r) (l : Later s t) : Result t r := by
  cases h with
  | normal n => exact .normal (n.later l)
  | returned v => exact .returned (v.later l)
  | raised v => exact .raised (v.later l)
  | stopped v label => exact .stopped (v.imp_right (·.later l)) label
  | continued v label => exact .continued (v.imp_right (·.later l)) label

theorem Chain.later (h : Chain s v) (l : Later s t) : Chain t v :=
  ⟨h.list,h.unique,h.last,fun k hk => l.environment k (h.live k hk)⟩

theorem Context.later (h : Context s c) (l : Later s t) : Context t c := by
  cases h with
  | mk b lex va eq recv => exact .mk b (lex.later l) (va.later l) eq (recv.later l)

theorem Bindings.later (h : Bindings s v) (l : Later s t) : Bindings t v := by
  refine ⟨h.list,h.unique,?_⟩
  intro p mem
  obtain ⟨k,m,x,eq,n,kind,val⟩ := h.cells p mem
  exact ⟨k,m,x,eq,n,kind,val.later l⟩

theorem Environment.later (h : Environment s v) (l : Later s t) : Environment t v := by
  cases h with
  | object b live => exact .object b (l.object _ live)
  | declarative d => exact .declarative (d.later l)

theorem Later.value (l : Later s t) {x} (h : LiveValue s x) : LiveValue t x := by
  cases x with
  | object i => exact l.object i h
  | primitive => trivial
  | symbol => exact h

theorem Later.call (l : Later s t) {g} (h : LiveAccessor s g) : LiveAccessor t g := by
  cases g with
  | none => trivial
  | some i => exact l.accessor i h

theorem Later.descriptor (l : Later s t) {d} (h : LiveDescriptor s d) : LiveDescriptor t d := by
  cases d with
  | data => exact l.value h
  | accessor => exact ⟨l.call h.1,l.call h.2⟩

theorem FieldsOK.later {f} (h : FieldsOK s f) (l : Later s t) : FieldsOK t f :=
  ⟨h.valid,fun _ e => (h.value _ e).later l,
    fun _ e => l.call (h.getter _ e),fun _ e => l.call (h.setter _ e)⟩

theorem Answer.later {a} (h : Answer s a v) (l : Later s t) : Answer t a v := by
  cases h with
  | value v => exact .value (v.later l)
  | reference r => exact .reference (r.later l)
  | integer z => exact .integer z
  | string n => exact .string n
  | descriptor f => exact .descriptor (f.later l)
  | missing => exact .missing
  | own d => exact .own (l.descriptor d)
  | pair a b => exact .pair (a.later l) (b.later l)
  | list xs => exact .list (fun _ m => (xs _ m).later l)

theorem Later.body (l : Later s t) {o} (h : LiveObject s o) : LiveObject t o :=
  ⟨h.unique,fun j eq => l.object j (h.prototype j eq),fun k d eq => l.descriptor (h.own k d eq)⟩

mutual
  theorem Later.linked (l : Later s t) (v : T) (h : Linked s v) : Linked t v := by
    cases v with
    | obj o => rw [Linked] at h ⊢; exact l.body h
    | val v => rw [Linked] at h ⊢; exact l.value h
    | attr d => rw [Linked] at h ⊢; exact l.descriptor h
    | node _ xs => rw [Linked] at h ⊢; exact l.many xs h
    | z | fault | fields => rw [Linked] at h ⊢; exact h
  termination_by structural v

  theorem Later.many (l : Later s t) (xs : List T) (h : LinkedAll s xs) :
      LinkedAll t xs := by
    cases xs with
    | nil => simp only [LinkedAll]
    | cons x xs =>
      rw [LinkedAll] at h ⊢
      exact ⟨l.linked x h.1,l.many xs h.2⟩
  termination_by structural xs
end

/-- All cells in the original regions survive verbatim. -/
structure Extends (s t : T) : Prop where
  objects : ∀ k, Bound (s.atN 0) k →
    Bound (t.atN 0) k ∧ getObj t k = getObj s k
  environments : ∀ k, Bound (s.atN 1) k →
    Bound (t.atN 1) k ∧ getKey (t.atN 1) k = getKey (s.atN 1) k

theorem Extends.refl (s : T) : Extends s s :=
  ⟨fun _ h => ⟨h,rfl⟩,fun _ h => ⟨h,rfl⟩⟩

theorem Extends.trans (a : Extends s t) (b : Extends t u) : Extends s u := by
  constructor
  · intro k h
    obtain ⟨mid,same⟩ := a.objects k h
    exact (b.objects k mid).imp_right (fun eq => eq.trans same)
  · intro k h
    obtain ⟨mid,same⟩ := a.environments k h
    exact (b.environments k mid).imp_right (fun eq => eq.trans same)

theorem Extends.later (a : Extends s t) (h : StateOK s) : Later s t := by
  refine ⟨fun i live => ?_,fun k hk => (a.environments k hk).1,?_⟩
  · rw [(a.objects _ ((h.domain _).mp live)).2]
    exact live
  · intro i live
    obtain ⟨obj,f,call⟩ := live
    have eq := (a.objects _ ((h.domain _).mp obj)).2
    refine ⟨eq.symm ▸ obj,f,?_⟩
    rw [callSlot,eq]
    exact call

theorem Extends.ends (a : Extends s t) {k} (chain : Ends s k) :
    Ends t k := by
  induction chain with
  | @root k edge =>
    by_cases inStore : Bound (s.atN 0) k
    · exact .root (by rw [(a.objects _ inStore).2]; exact edge)
    · unfold getObj at edge
      rw [getKey_missing inStore] at edge
      cases edge
  | @next k i edge _ ih =>
    by_cases inStore : Bound (s.atN 0) k
    · exact .next (by rw [(a.objects _ inStore).2]; exact edge) ih
    · unfold getObj at edge
      rw [getKey_missing inStore] at edge
      cases edge

theorem Extends.objectAt (a : Extends s t) (h : StateOK s) {k} (obj : ObjectAt s k) :
    ObjectAt t k := by
  have eq := (a.objects _ ((h.domain _).mp obj.live)).2
  refine ⟨by rw [eq]; exact obj.live,by rw [eq]; exact obj.keys,by rw [eq]; exact obj.slots,
    by rw [eq]; exact obj.label,a.ends obj.chain,?_⟩
  rw [eq]
  exact obj.scope.imp_right fun ⟨lex,hit,valid⟩ => ⟨lex,hit,valid.later (a.later h)⟩

end JsProof.JSCert.Typed.Invariant
