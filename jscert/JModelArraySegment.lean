import FlowLinear

/-!
The registered array judgments are relational. Their partial runners
prove observations on success, without assuming that every derivation
is produced by the runner. A segment carries both views. Composition
uses the very state returned by the earlier operation, including when
a handled throw has already changed the heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArraySegment
open Flow Flow.Linear

structure Part (W : Type) where
  run : W → Option W
  code : Code W Unit
  seen : W → W → Prop
  agrees : ∀ s, effect code s = (run s).map (fun t => ((),t))
  reports : ∀ {s t}, run s = some t → seen s t

variable {W A : Type} {s t u : W}

def update (f : W → Option W) (r : W → W → Prop)
    (ok : ∀ {h z}, f h = some z → r h z) : Part W where
  run := f
  code := .action (fun h => (f h).map (fun z => ((),z))) "unsupported array step"
  seen := r
  agrees _ := action _ _ _
  reports := ok

def skip : Part W :=
  update some Eq (fun ok => Option.some.inj ok)

def thenNext (x y : Part W) : Part W where
  run h := x.run h >>= y.run
  code := x.code.bind fun _ => y.code
  seen h z := ∃ t, x.seen h t ∧ y.seen t z
  agrees h := by
    rw [sequence,x.agrees]
    cases x.run h with
    | none => rfl
    | some t => exact y.agrees t
  reports {h z} ok := by
    cases hit : x.run h with
    | none => rw [hit] at ok; cases ok
    | some t =>
      rw [hit] at ok
      exact ⟨t,x.reports hit,y.reports ok⟩

/-- Pass both a result and its output heap to the observer. -/
def deliver (f : W → Option (A × W)) (r : W → A → W → Prop)
    (ok : ∀ {h a z}, f h = some (a,z) → r h a z) (k : A → Part W) : Part W where
  run h := f h >>= fun p => (k p.1).run p.2
  code := (Plan.action f "unsupported array call" : Code W A).bind fun a => (k a).code
  seen h z := ∃ a t, r h a t ∧ (k a).seen t z
  agrees h := by
    rw [sequence,action]
    cases f h with
    | none => rfl
    | some p => exact (k p.1).agrees p.2
  reports {h z} ran := by
    cases hit : f h with
    | none => rw [hit] at ran; cases ran
    | some p =>
      obtain ⟨a,t⟩ := p
      rw [hit] at ran
      exact ⟨a,t,ok hit,(k a).reports ran⟩

def atState (k : W → Part W) : Part W where
  run h := (k h).run h
  code := .read fun h => (k h).code
  seen h z := (k h).seen h z
  agrees h := (k h).agrees h
  reports {h _} := (k h).reports

def inspect (b : W → Bool) (property : W → Prop)
    (ok : ∀ {h}, b h = true → property h) : Part W :=
  update (fun h => if b h then some h else none) (fun h z => property h ∧ h = z) (by
    intro h z
    cases hit : b h with
    | false => intro bad; cases bad
    | true => exact fun eq => ⟨ok hit, Option.some.inj eq⟩)

def series (op : A → Part W) : List A → Part W
  | [] => skip
  | x :: xs => thenNext (op x) (series op xs)

theorem split {op : A → Part W} {xs ys : List A} :
    (series op (xs ++ ys)).seen s t ↔
      ∃ u, (series op xs).seen s u ∧ (series op ys).seen u t := by
  induction xs generalizing s with
  | nil =>
    change (series op ys).seen s t ↔ ∃ u, s = u ∧ (series op ys).seen u t
    exact ⟨fun h => ⟨s,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  | cons x xs ih =>
    change (∃ v, (op x).seen s v ∧ (series op (xs ++ ys)).seen v t) ↔
      ∃ u, (∃ v, (op x).seen s v ∧ (series op xs).seen v u) ∧ (series op ys).seen u t
    constructor
    · rintro ⟨v,h,k⟩
      obtain ⟨u,l,r⟩ := ih.mp k
      exact ⟨u,⟨v,h,l⟩,r⟩
    · rintro ⟨u,⟨v,h,l⟩,r⟩
      exact ⟨v,h,ih.mpr ⟨u,l,r⟩⟩

def Trace (x : Part W) (s t : W) :=
  VM.Trace expansion (VM.start x.code s) (VM.start (.done ()) t)

theorem trace_iff {x : Part W} : Trace x s t ↔ x.run s = some t := by
  rw [Trace,Linear.trace_iff,x.agrees]
  cases x.run s with
  | none => constructor <;> intro bad <;> cases bad
  | some v =>
    change some ((),v) = some ((),t) ↔ _
    constructor <;> intro ok <;> cases ok <;> rfl

theorem Trace.retains {x : Part W} (tr : Trace x s t) : x.seen s t :=
  x.reports (trace_iff.mp tr)

theorem continue_iff {x y : Part W} : Trace (thenNext x y) s t ↔
    ∃ u, Trace x s u ∧ Trace y u t := by
  rw [Trace,VM.execution_iff,thenNext,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,h,k⟩
    exact ⟨u,VM.execution_iff.mpr h,VM.execution_iff.mpr k⟩
  · rintro ⟨u,h,k⟩
    exact ⟨(),u,VM.execution_iff.mp h,VM.execution_iff.mp k⟩

theorem Trace.unique {x : Part W} (a : Trace x s t) (b : Trace x s u) : t = u :=
  Option.some.inj ((trace_iff.mp a).symm.trans (trace_iff.mp b))

def gate (b : W → Bool) (property : W → Prop)
    (ok : ∀ {h}, b h = true → property h) (x : Part W) : Part W where
  run h := (guard (b h) : Option Unit) >>= fun _ => x.run h
  code := .read fun h => insist (b h) x.code
  seen h z := property h ∧ x.seen h z
  agrees h := by
    rw [effect,test,x.agrees]
    cases b h <;> rfl
  reports {h z} := by
    cases hit : b h with
    | false => intro bad; cases bad
    | true => exact fun ran => ⟨ok hit,x.reports ran⟩

theorem launched {start : Option W} {x : Part W} :
    (∃ h, start = some h ∧ Trace x h t) ↔ (start >>= x.run) = some t := by
  cases start with
  | none =>
    constructor
    · rintro ⟨_,bad,_⟩; cases bad
    · intro bad; cases bad
  | some h =>
    constructor
    · rintro ⟨_,eq,tr⟩; cases eq; exact trace_iff.mp tr
    · exact fun ok => ⟨h,rfl,trace_iff.mpr ok⟩

theorem trace_split {op : A → Part W} {xs ys : List A} :
    Trace (series op (xs ++ ys)) s t ↔
      ∃ u, Trace (series op xs) s u ∧ Trace (series op ys) u t := by
  induction xs generalizing s with
  | nil =>
    have start (v : W) : Trace skip s v ↔ s = v := trace_iff.trans ⟨Option.some.inj,congrArg some⟩
    rw [List.nil_append,series]
    constructor
    · exact fun tr => ⟨s,(start s).mpr rfl,tr⟩
    · rintro ⟨_,h,k⟩
      cases (start _).mp h
      exact k
  | cons x xs ih =>
    rw [List.cons_append,series,continue_iff,series]
    constructor
    · rintro ⟨v,h,k⟩
      obtain ⟨u,l,r⟩ := ih.mp k
      exact ⟨u,continue_iff.mpr ⟨v,h,l⟩,r⟩
    · rintro ⟨u,h,r⟩
      obtain ⟨v,k,l⟩ := continue_iff.mp h
      exact ⟨v,k,ih.mpr ⟨u,l,r⟩⟩

end JsProof.JSCert.Registered.ArraySegment
