import Test262PrototypeChainState

/-! A single traversal of the ordinary for-in iterator. Each emitted
key first updates the var binding and then runs every matching branch
in source order. These updates preserve all property descriptors. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChain
open Objects
open DescriptorScripts (Store State bindName)

def branch (k : Values.Text) : List Branch → Store → Store
  | [],h => h
  | (expected,x)::xs,h =>
    branch k xs (if k == expected then bindName h x (DescriptorScripts.boolean true) else h)

def body (index : String) (cases : List Branch) : ForIn.Body State :=
  fun k h => some (branch k cases (bindName h index (.primitive (.text k))))

theorem branch_preserves (k : Values.Text) (cases : List Branch) (h : Store) :
    (branch k cases h).nodes = h.nodes := by
  induction cases generalizing h with
  | nil => rfl
  | cons pair _ ih =>
    obtain ⟨n,x⟩ := pair
    rw [branch,ih]
    split <;> rfl

theorem frame (w : ForIn.Walk (body index cases) h cursor keys t) :
    t.nodes = h.nodes := by
  induction w with
  | done => rfl
  | skip _ _ ih => exact ih
  | emit _ update _ ih =>
    cases update
    exact ih.trans (branch_preserves ..)

theorem transfer {h t : Store} (eq : h.nodes = t.nodes)
    (one : ForIn.Step h c outcome) : ForIn.Step t c outcome := by
  apply ForIn.step_iff.mp
  have actual := ForIn.step_iff.mpr one
  rw [ForIn.step] at actual ⊢
  cases atId : c.base with
  | none => rw [atId] at actual; exact actual
  | some i =>
    rw [atId] at actual
    change (h.node i).map _ = _ at actual
    change (t.node i).map _ = _
    rw [Heap.node,← eq]
    exact actual

theorem erase {base : Store} (w : ForIn.Walk (body index cases) h c ks t)
    (same : h.nodes = base.nodes) : ForIn.Walk ForIn.still base c ks base := by
  induction w with
  | done first => exact .done (transfer same first)
  | skip first _ ih => exact .skip (transfer same first) (ih same)
  | emit first update _ ih =>
    cases update
    exact .emit (transfer same first) rfl (ih ((branch_preserves ..).trans same))

def Enumerates (h : Store) (i : ObjectId) (ks : List Values.Text) :=
  ∀ k, k ∈ ks ↔ ∃ n owner d,
    Search h i (.string k) n (some ⟨owner,d⟩) ∧ d.enumerable = true

theorem exact_keys (w : ForIn.Walk (body index cases) h (ForIn.start i) ks t) :
    Enumerates h i ks := by
  obtain ⟨_,hit⟩ := ForIn.run_iff.mpr (erase w (base := h) rfl)
  exact (ForIn.enumeration hit).2.2

inductive Bounded (f : ForIn.Body State) :
    Nat → Store → ForIn.Cursor → List Values.Text → Store → Prop where
  | done : ForIn.Step h c .done → Bounded f (n+1) h c [] h
  | skip : ForIn.Step h c (.skip next) → Bounded f n h next ks t →
    Bounded f (n+1) h c ks t
  | emit : ForIn.Step h c (.emit k next) → f k h = some u → Bounded f n u next ks t →
    Bounded f (n+1) h c (k::ks) t

theorem bounded_iff {f : ForIn.Body State} :
    ForIn.run f n h c = some (ks,t) ↔ Bounded f n h c ks t := by
  constructor
  · intro yes
    induction n generalizing h c ks with
    | zero => cases yes
    | succ n ih =>
      rw [ForIn.run] at yes
      obtain ⟨p,start,rest⟩ := ForIn.unpack yes
      cases p with
      | done => cases rest; exact .done (ForIn.step_iff.mp start)
      | skip _ => exact .skip (ForIn.step_iff.mp start) (ih rest)
      | emit k _ =>
        obtain ⟨_,body,rest⟩ := ForIn.unpack rest
        obtain ⟨⟨_,_⟩,next,done⟩ := ForIn.unpack rest
        cases done
        exact .emit (ForIn.step_iff.mp start) body (ih next)
  · intro ran
    induction ran with
    | done first => rw [ForIn.run,ForIn.step_iff.mpr first]; rfl
    | skip first _ ih => rw [ForIn.run,ForIn.step_iff.mpr first]; exact ih
    | emit first body _ ih =>
      rw [ForIn.run,ForIn.step_iff.mpr first]
      dsimp only [bind,Option.bind]
      rw [body]
      dsimp only
      rw [ih]
      rfl

def budget (h : Store) : Nat :=
  h.nodes.foldl (fun n o => n + o.properties.length + 1) 1

def walk (h : Store) (index obj : String) (cases : List Branch) : Option Store := do
  let .object i ← DescriptorScripts.lookup h obj | none
  let (_,t) ← ForIn.run (body index cases) (budget h) h (ForIn.start i)
  return t

def Iterated (h : Store) (index obj : String) (cases : List Branch) (t : Store) :=
  ∃ i names, DescriptorScripts.lookup h obj = some (.object i) ∧
    Bounded (body index cases) (budget h) h (ForIn.start i) names t ∧
    ForIn.Walk (body index cases) h (ForIn.start i) names t ∧
    names.Nodup ∧ t.nodes = h.nodes ∧ Enumerates h i names

theorem walk_iff : walk h index obj cases = some t ↔ Iterated h index obj cases t := by
  unfold walk
  constructor
  · intro ok
    obtain ⟨v,member,more⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive _ | symbol _ => cases more
    | object i =>
      obtain ⟨⟨ks,u⟩,ran,done⟩ := Assign.bind_some_iff.mp more
      change some u = some t at done
      cases done
      have observed := ForIn.sound ran
      exact ⟨i,ks,member,bounded_iff.mp ran,observed,observed.once,frame observed,exact_keys observed⟩
  · rintro ⟨_,_,hit,ran,_⟩
    exact Assign.bind_some_iff.mpr ⟨_,hit,Assign.bind_some_iff.mpr ⟨_,bounded_iff.mpr ran,rfl⟩⟩

end JsProof.Test262.PrototypeChain
